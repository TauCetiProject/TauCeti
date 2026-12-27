/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ExtendFrom
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Instances.Real.CountableCompl

/-!
# Face expansion of a function on a box

Let `D ∅` be a function on a box `[a, b]` in `ι → ℝ` and, for each set `A` of coordinates,
let `D A` be its mixed partial derivative in the coordinates of `A`. Applying the fundamental
theorem of calculus once in every coordinate writes the value of `D ∅` at a point `ξ` of the
box as a sum over `A` of the integral of `D A` over the face of the box through the lower
corner `a` spanned by the coordinates in `A`, cut off at `ξ`:
```text
D ∅ ξ = ∑ A, (∏ i ∈ A, (b i - a i)) •
  ∫ t ∈ [0, 1]^ι, 1{a i + (b i - a i) t i ≤ ξ i for i ∈ A} D A (face point of t).
```
The faces are parametrized by the unit cube, so the point `ξ` enters only through the
cut-off. For a symbol on a frequency cube this writes the localized symbol as an integral of
rectangular indicators weighted by its mixed derivatives, which is how mixed-derivative
(Mihlin) conditions are turned into multiplier bounds through rectangular projections.

The derivatives need only be strongly measurable (on `ι → ℝ`) and bounded on the box. The
fundamental theorem of calculus is assumed along coordinate segments in the box, so the
derivatives may jump across coordinate hyperplanes.

The second part of the file derives these hypotheses from pointwise ones. Suppose that `D ∅` is
continuous on the open box and that, off finitely many *cuts* `x i = γ` in each coordinate, each
`D A` is continuous and bounded and has partial derivative `D (insert i A)` in each coordinate
`i ∉ A`. At the regular points, those with no coordinate on a cut, the fundamental theorem of
calculus then holds for `D A` along every coordinate `i ∉ A`, also across the cuts in that
coordinate. This follows by induction on `A`: for `A = ∅` from the continuity of `D ∅`, and for
`insert j A` by differentiating the identity for `A` in the coordinate `j` under the integral sign.
So on the regular points `D A` is Lipschitz in the coordinates outside `A`. Its restriction to the
regular points therefore extends continuously (`extendFrom`) to every point of the closed box whose
coordinates in `A` are regular: this extension is the trace of `D A`. The face expansion holds with
these traces at every point of the open box.

## Main statements

* `TauCeti.eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral`: the face expansion, with
  the derivatives related by the fundamental theorem of calculus along coordinate segments.
* `TauCeti.eq_sum_smul_setIntegral_Icc_of_hasDerivAt`: the same expansion when each `D A` is
  continuous along coordinate segments in a coordinate `i ∉ A` and has derivative
  `D (insert i A)` there off a countable set.
* `TauCeti.tendsto_extendFrom_of_hasDerivAt`: the traces of a family of piecewise mixed
  derivatives off finitely many cuts.
* `TauCeti.norm_extendFrom_le_of_hasDerivAt`,
  `TauCeti.aestronglyMeasurable_extendFrom_piecewise_of_hasDerivAt`: the traces satisfy the
  bounds of the derivatives and are measurable on the faces.
* `TauCeti.eq_sum_smul_setIntegral_Icc_extendFrom_of_hasDerivAt`: the face expansion of such a
  family, evaluated through the traces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5, the representation of a symbol on a cube used for the
  multidimensional Mihlin multiplier theorem.
-/

public section

open MeasureTheory Set Function Filter
open scoped Topology Interval

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [DecidableEq ι]
  {a b ξ : ι → ℝ} {D : Finset ι → (ι → ℝ) → E}

/-- The point of the box `[a, b]` with coordinates `a i + (b i - a i) * t i` in `A`, the
lower corner `a i` in `S \ A`, and `ξ i` outside `S ∪ A`. -/
private noncomputable def facePoint (a b ξ : ι → ℝ) (S A : Finset ι) (t : ι → ℝ) : ι → ℝ :=
  A.piecewise (fun i ↦ a i + (b i - a i) * t i) (S.piecewise a ξ)

/-- The integrand of the face term for `A` once the coordinates in `S` have been expanded. -/
private noncomputable def faceIntegrand (D : Finset ι → (ι → ℝ) → E) (a b ξ : ι → ℝ)
    (S A : Finset ι) (t : ι → ℝ) : E :=
  if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then D A (facePoint a b ξ S A t) else 0

private theorem facePoint_mem_Icc (hξ : ξ ∈ Icc a b) (S A : Finset ι) {t : ι → ℝ}
    (ht : t ∈ Icc 0 1) : facePoint a b ξ S A t ∈ Icc a b := by
  have key (i : ι) : a i ≤ facePoint a b ξ S A t i ∧ facePoint a b ξ S A t i ≤ b i := by
    have hab : a i ≤ b i := (hξ.1 i).trans (hξ.2 i)
    have h0 : 0 ≤ t i := ht.1 i
    have h1 : t i ≤ 1 := ht.2 i
    by_cases hA : i ∈ A
    · simp only [facePoint, Finset.piecewise_eq_of_mem _ _ _ hA]
      constructor <;> nlinarith
    · by_cases hS : i ∈ S
      · simp [facePoint, hA, hS, hab]
      · simpa [facePoint, hA, hS] using And.intro (hξ.1 i) (hξ.2 i)
  exact ⟨fun i ↦ (key i).1, fun i ↦ (key i).2⟩

private theorem measurable_facePoint (S A : Finset ι) : Measurable (facePoint a b ξ S A) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  by_cases hA : i ∈ A
  · simp only [facePoint, Finset.piecewise_eq_of_mem _ _ _ hA]
    fun_prop
  · simp only [facePoint, Finset.piecewise_eq_of_notMem _ _ _ hA]
    exact measurable_const

private theorem stronglyMeasurable_faceIntegrand (hD : ∀ A, StronglyMeasurable (D A))
    (S A : Finset ι) : StronglyMeasurable (faceIntegrand D a b ξ S A) := by
  have hset : {t : ι → ℝ | ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i} =
      ⋂ i ∈ A, {t | a i + (b i - a i) * t i ≤ ξ i} := by
    ext
    simp
  refine StronglyMeasurable.ite ?_ ((hD A).comp_measurable (measurable_facePoint S A))
    stronglyMeasurable_const
  rw [hset]
  exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_le (by fun_prop) measurable_const

private theorem facePoint_insert_of_notMem {S A : Finset ι} {j : ι} (hjA : j ∉ A)
    (t : ι → ℝ) :
    facePoint a b ξ (insert j S) A t = update (facePoint a b ξ S A t) j (a j) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [facePoint, hjA]
  · by_cases hA : i ∈ A <;> simp [facePoint, hA, hij, Finset.piecewise_insert]

private theorem facePoint_insert_insert_update {S A : Finset ι} {j : ι} (t : ι → ℝ) (s : ℝ) :
    facePoint a b ξ (insert j S) (insert j A) (update t j s) =
      update (facePoint a b ξ S A t) j (a j + (b j - a j) * s) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp [facePoint]
  · by_cases hA : i ∈ A <;> simp [facePoint, hA, hij, Finset.piecewise_insert]

/-- Along a new coordinate `j`, the cut-off for `insert j A` splits off the cut-off for `A`. -/
private theorem faceIntegrand_insert_insert_update {S A : Finset ι} {j : ι} (hjA : j ∉ A)
    (t : ι → ℝ) (s : ℝ) :
    faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) =
      if (∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i) ∧ a j + (b j - a j) * s ≤ ξ j then
        D (insert j A) (update (facePoint a b ξ S A t) j (a j + (b j - a j) * s)) else 0 := by
  have hcond : (∀ i ∈ insert j A, a i + (b i - a i) * update t j s i ≤ ξ i) ↔
      (∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i) ∧ a j + (b j - a j) * s ≤ ξ j := by
    rw [Finset.forall_mem_insert, update_self, and_comm]
    refine and_congr_left' (forall₂_congr fun i hi ↦ ?_)
    rw [update_of_ne (ne_of_mem_of_not_mem hi hjA)]
  simp only [faceIntegrand, facePoint_insert_insert_update, hcond]

section Fintype

variable [Fintype ι]

private theorem integrable_faceIntegrand (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (S A : Finset ι) :
    Integrable (faceIntegrand D a b ξ S A) (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
  obtain ⟨M, hM⟩ := hbdd A
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ι → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  refine Integrable.of_bound (stronglyMeasurable_faceIntegrand hD S A).aestronglyMeasurable
    (max M 0) ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ ?_)
  unfold faceIntegrand
  split_ifs
  · exact (hM _ (facePoint_mem_Icc hξ S A ht)).trans (le_max_left _ _)
  · simp

variable [NormedSpace ℝ E]

/-- One coordinate step of the expansion: the fundamental theorem of calculus in the
coordinate `j` splits a face term into the term on the lower face `a j` and the term with
`j` added to the differentiated coordinates. The new integration variable is the coordinate
`j` of the unit cube, which the face term for `A` does not use. -/
private theorem integral_faceIntegrand_eq_add (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y))
    {S A : Finset ι} {j : ι} (hjS : j ∉ S) (hjA : j ∉ A) :
    ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ S A t =
      (∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ (insert j S) A t) +
        (b j - a j) •
          ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ (insert j S) (insert j A) t := by
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  -- The unit cube carries the product of the uniform laws on `[0, 1]`, so the coordinate `j`
  -- can be refreshed by an independent uniform variable.
  have hμ : volume.restrict (Icc (0 : ι → ℝ) 1) = Measure.pi fun _ : ι ↦ ν := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    simp only [ν, Pi.zero_apply, Pi.one_apply]
  have hG := integrable_faceIntegrand hξ hD hbdd (insert j S) (insert j A)
  rw [hμ] at hG
  have hpt : ∀ᵐ t ∂volume.restrict (Icc (0 : ι → ℝ) 1),
      faceIntegrand D a b ξ S A t = faceIntegrand D a b ξ (insert j S) A t +
        (b j - a j) • ∫ s, faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [faceIntegrand_insert_insert_update hjA]
    by_cases hA : ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i
    · have hj : facePoint a b ξ S A t j = ξ j := by
        simp [facePoint, hjA, hjS]
      simp only [faceIntegrand, eq_true hA, true_and, ite_true]
      rw [hFTC A j hjA _ (facePoint_mem_Icc hξ S A ht), hj, facePoint_insert_of_notMem hjA,
        intervalIntegral.integral_eq_smul_setIntegral_Icc_ite _ (c := b j - a j) (hξ.1 j)
          (by linarith [hξ.2 j])]
    · simp [faceIntegrand, hA]
  have hint : Integrable (fun t ↦ (b j - a j) •
      ∫ s, faceIntegrand D a b ξ (insert j S) (insert j A) (update t j s) ∂ν)
      (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
    rw [hμ]
    exact Integrable.smul (b j - a j) (integrable_comp_update_prod _ j hG).integral_prod_left
  rw [integral_congr_ae hpt, integral_add (integrable_faceIntegrand hξ hD hbdd _ _) hint,
    integral_smul, hμ, integral_integral_update_pi _ j hG]

variable [CompleteSpace E]

/-- The expansion after the coordinates in `S` have been processed. -/
private theorem eq_sum_powerset_integral_faceIntegrand (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y))
    (S : Finset ι) :
    D ∅ ξ = ∑ A ∈ S.powerset, (∏ i ∈ A, (b i - a i)) •
      ∫ t in Icc (0 : ι → ℝ) 1, faceIntegrand D a b ξ S A t := by
  induction S using Finset.induction_on with
  | empty => simp [faceIntegrand, facePoint, measureReal_def, Real.volume_Icc_pi]
  | insert j S hjS ih =>
    rw [Finset.sum_powerset_insert hjS, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hjA : j ∉ A := fun h ↦ hjS (Finset.mem_powerset.1 hA h)
    rw [integral_faceIntegrand_eq_add hξ hD hbdd hFTC hjS hjA, smul_add,
      Finset.prod_insert hjA, smul_smul, mul_comm (b j - a j)]

/-- **Face expansion of a function on a box.** Let `ξ` lie in the box `[a, b]` of `ι → ℝ`,
and let `D A` play the role of the mixed partial derivative of `D ∅` in the coordinates of
`A`: in each coordinate `i ∉ A`, `D A` is its value on the lower face `x i = a i` plus the
integral of `D (insert i A)` along the `i`-th coordinate (`hFTC`). Then `D ∅ ξ` is the sum
over all coordinate sets `A` of the integrals of `D A` over the face of the box through the
lower corner `a` spanned by the coordinates in `A`, cut off at `ξ`.

Each face is parametrized by the unit cube: its points have the coordinates
`a i + (b i - a i) * t i` for `i ∈ A` and `a i` otherwise, the coordinates of `t` outside `A`
are integrated out, and `ξ` enters only through the cut-off `a i + (b i - a i) * t i ≤ ξ i`
for `i ∈ A`. The derivatives need only be strongly measurable and bounded on the box, and
`hFTC` is only assumed along coordinate segments in the box, so they may jump across coordinate
hyperplanes. -/
theorem eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hFTC : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      D A x = D A (update x i (a i)) + ∫ y in a i..x i, D (insert i A) (update x i y)) :
    D ∅ ξ = ∑ A : Finset ι, (∏ i ∈ A, (b i - a i)) • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then
        D A (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a) else 0 := by
  rw [eq_sum_powerset_integral_faceIntegrand hξ hD hbdd hFTC Finset.univ, Finset.powerset_univ]
  simp only [faceIntegrand, facePoint, Finset.piecewise_univ]

/-- **Face expansion of a piecewise differentiable function on a box.** The form of
`TauCeti.eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral` in which, along every
coordinate segment of the box in a coordinate `i ∉ A`, `D A` is continuous and has derivative
`D (insert i A)` off a countable set of points, which may depend on the segment. -/
theorem eq_sum_smul_setIntegral_Icc_of_hasDerivAt (hξ : ξ ∈ Icc a b)
    (hD : ∀ A, StronglyMeasurable (D A)) (hbdd : ∀ A, ∃ M, ∀ x ∈ Icc a b, ‖D A x‖ ≤ M)
    (hcont : ∀ A i, i ∉ A → ∀ x ∈ Icc a b,
      ContinuousOn (fun y ↦ D A (update x i y)) (Icc (a i) (b i)))
    (hderiv : ∀ A i, i ∉ A → ∀ x ∈ Icc a b, ∃ s : Set ℝ, s.Countable ∧
      ∀ y ∈ Ioo (a i) (b i) \ s,
        HasDerivAt (fun y ↦ D A (update x i y)) (D (insert i A) (update x i y)) y) :
    D ∅ ξ = ∑ A : Finset ι, (∏ i ∈ A, (b i - a i)) • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then
        D A (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a) else 0 := by
  refine eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral hξ hD hbdd
    fun A i hi x hx ↦ ?_
  obtain ⟨s, hs, hds⟩ := hderiv A i hi x hx
  obtain ⟨M, hM⟩ := hbdd (insert i A)
  have hxi : x i ∈ Icc (a i) (b i) := ⟨hx.1 i, hx.2 i⟩
  have hsub : Icc (a i) (x i) ⊆ Icc (a i) (b i) := Icc_subset_Icc_right hxi.2
  have hupd {y : ℝ} (hy : y ∈ Icc (a i) (b i)) : update x i y ∈ Icc a b := by
    rw [← pi_univ_Icc] at hx ⊢
    exact (update_mem_pi_iff_of_mem hx).2 fun _ ↦ hy
  have hint : IntervalIntegrable (fun y ↦ D (insert i A) (update x i y)) volume (a i) (x i) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxi.1).2 <|
      IntegrableOn.of_bound measure_Icc_lt_top
        ((hD _).comp_measurable (measurable_update x)).aestronglyMeasurable M
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hM _ (hupd (hsub hy)))
  rw [integral_eq_of_hasDerivAt_off_countable_of_le _ _ hxi.1 hs ((hcont A i hi x hx).mono hsub)
    (fun y hy ↦ hds y ⟨Ioo_subset_Ioo_right hxi.2 hy.1, hy.2⟩) hint, update_eq_self,
    add_sub_cancel]

end Fintype

/-! ### Cuts -/

section Cuts

variable [NormedSpace ℝ E]

variable {c : ι → Finset ℝ}

/-- The points of the open box `(a, b)` none of whose coordinates `x i` is a cut in `c i`. -/
private def cutRegular (a b : ι → ℝ) (c : ι → Finset ℝ) : Set (ι → ℝ) :=
  univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)

/-- The points of the closed box whose coordinates in `A` are regular. -/
private def cutTraceSet (a b : ι → ℝ) (c : ι → Finset ℝ) (A : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ Icc a b ∧ ∀ i ∈ A, x i ∈ Ioo (a i) (b i) \ (c i : Set ℝ)}

omit [DecidableEq ι] in
private theorem mem_cutRegular {x : ι → ℝ} :
    x ∈ cutRegular a b c ↔ ∀ i, x i ∈ Ioo (a i) (b i) \ (c i : Set ℝ) := by
  simp [cutRegular]

private theorem update_mem_cutRegular {x : ι → ℝ} (hx : x ∈ cutRegular a b c) {i : ι} {t : ℝ}
    (ht : t ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) : update x i t ∈ cutRegular a b c :=
  (update_mem_pi_iff_of_mem hx).2 fun _ ↦ ht

omit [DecidableEq ι] in
private theorem mem_Icc_of_mem_cutRegular {x : ι → ℝ} (hx : x ∈ cutRegular a b c) (i : ι) :
    x i ∈ Icc (a i) (b i) :=
  Ioo_subset_Icc_self (mem_cutRegular.1 hx i).1

/-- A point with the coordinates of `y` in `A` and those of `q` outside `A` is regular when these
coordinates are. -/
private theorem piecewise_mem_cutRegular {A : Finset ι} {y q : ι → ℝ}
    (hy : ∀ i ∈ A, y i ∈ Ioo (a i) (b i) \ (c i : Set ℝ))
    (hq : ∀ i ∉ A, q i ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    A.piecewise y q ∈ cutRegular a b c :=
  mem_cutRegular.2 fun k ↦ by
    by_cases hk : k ∈ A
    · rw [Finset.piecewise_eq_of_mem _ _ _ hk]
      exact hy k hk
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hk]
      exact hq k hk

/-- The hypotheses of the face expansion with cuts: `D ∅` is continuous on the open box, each
`D A` is continuous and bounded at the regular points, and there `D (insert i A)` is the
partial derivative of `D A` in a coordinate `i ∉ A`. -/
private structure IsCutFamily (a b : ι → ℝ) (c : ι → Finset ℝ) (D : Finset ι → (ι → ℝ) → E) :
    Prop where
  /-- `D ∅` is continuous on the open box. -/
  continuousOn_empty : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i))
  /-- Each `D A` is continuous at the regular points. -/
  continuousOn : ∀ A, ContinuousOn (D A) (cutRegular a b c)
  /-- At the regular points, `D (insert i A)` is the partial derivative of `D A` in `i ∉ A`. -/
  hasDerivAt : ∀ A, ∀ i ∉ A, ∀ x ∈ cutRegular a b c,
    HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i)
  /-- Each `D A` is bounded at the regular points by a nonnegative constant. -/
  bdd : ∀ A, ∃ M, 0 ≤ M ∧ ∀ x ∈ cutRegular a b c, ‖D A x‖ ≤ M

/-- Slices of the family through regular points are continuous off the cuts. -/
private theorem continuousOn_update (h : IsCutFamily a b c D) (B : Finset ι) (i : ι)
    {x : ι → ℝ} (hx : x ∈ cutRegular a b c) :
    ContinuousOn (fun r ↦ D B (update x i r)) (Ioo (a i) (b i) \ (c i : Set ℝ)) :=
  (h.continuousOn B).comp
    (continuous_const.update i continuous_id : Continuous (update x i)).continuousOn
    fun _ hr ↦ update_mem_cutRegular hx hr

private theorem aestronglyMeasurable_update (h : IsCutFamily a b c D) (B : Finset ι) (i : ι)
    {x : ι → ℝ} (hx : x ∈ cutRegular a b c) {u v : ℝ} (hu : u ∈ Icc (a i) (b i))
    (hv : v ∈ Icc (a i) (b i)) :
    AEStronglyMeasurable (fun r ↦ D B (update x i r)) (volume.restrict (Ι u v)) :=
  aestronglyMeasurable_of_continuousOn_Ioo_diff (c i).countable_toSet
    (continuousOn_update h B i hx) hu hv

private theorem intervalIntegrable_update (h : IsCutFamily a b c D) (B : Finset ι) (i : ι)
    {x : ι → ℝ} (hx : x ∈ cutRegular a b c) {u v : ℝ} (hu : u ∈ Icc (a i) (b i))
    (hv : v ∈ Icc (a i) (b i)) :
    IntervalIntegrable (fun r ↦ D B (update x i r)) volume u v := by
  obtain ⟨M, -, hM⟩ := h.bdd B
  exact intervalIntegrable_of_continuousOn_Ioo_diff (c i).countable_toSet
    (continuousOn_update h B i hx) (fun r hr ↦ hM _ (update_mem_cutRegular hx hr)) hu hv

section Regular

variable [CompleteSpace E]

/-- The fundamental theorem of calculus for `D ∅` along a coordinate, across the cuts: `D ∅` is
continuous on the open box. -/
private theorem sub_eq_intervalIntegral_empty (h : IsCutFamily a b c D) (i : ι) {x : ι → ℝ}
    (hx : x ∈ cutRegular a b c) {t : ℝ} (ht : t ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    D ∅ (update x i t) - D ∅ x = ∫ r in x i..t, D (insert i ∅) (update x i r) := by
  have hsub : uIcc (x i) t ⊆ Ioo (a i) (b i) :=
    ordConnected_Ioo.uIcc_subset (mem_cutRegular.1 hx i).1 ht.1
  have hU : x ∈ univ.pi fun i ↦ Ioo (a i) (b i) := fun j _ ↦ (mem_cutRegular.1 hx j).1
  rw [integral_eq_of_hasDerivAt_off_countable (fun r ↦ D ∅ (update x i r)) _
    (c i).finite_toSet.countable
    (h.continuousOn_empty.comp
      (continuous_const.update i continuous_id : Continuous (update x i)).continuousOn
      fun r hr ↦ (update_mem_pi_iff_of_mem hU).2 fun _ ↦ hsub hr)
    (fun r hr ↦ ?_)
    (intervalIntegrable_update h _ i hx (mem_Icc_of_mem_cutRegular hx i)
      (Ioo_subset_Icc_self ht.1)), update_eq_self]
  have hr : r ∈ Ioo (a i) (b i) \ (c i : Set ℝ) :=
    ⟨hsub (by simpa [uIcc] using Ioo_subset_Icc_self hr.1), hr.2⟩
  simpa using h.hasDerivAt ∅ i (Finset.notMem_empty i) _ (update_mem_cutRegular hx hr)

omit [CompleteSpace E] in
/-- The inductive step of the fundamental theorem of calculus across the cuts: differentiating
the fundamental theorem of calculus for `D A` in a new coordinate `j` gives it for
`D (insert j A)`. The derivative of the integral is computed under the integral sign. -/
private theorem sub_eq_intervalIntegral_insert (h : IsCutFamily a b c D) {j : ι} {A : Finset ι}
    (hjA : j ∉ A) (ih : ∀ i ∉ A, ∀ x ∈ cutRegular a b c, ∀ t ∈ Ioo (a i) (b i) \ (c i : Set ℝ),
      D A (update x i t) - D A x = ∫ r in x i..t, D (insert i A) (update x i r))
    {i : ι} (hi : i ∉ insert j A) {x : ι → ℝ} (hx : x ∈ cutRegular a b c) {t : ℝ}
    (ht : t ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    D (insert j A) (update x i t) - D (insert j A) x =
      ∫ r in x i..t, D (insert i (insert j A)) (update x i r) := by
  have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
  have hjiA : j ∉ insert i A := by simp [Ne.symm hij, hjA]
  have hSj : Ioo (a j) (b j) \ (c j : Set ℝ) ∈ 𝓝 (x j) :=
    (isOpen_Ioo.sdiff (c j).finite_toSet.isClosed).mem_nhds (mem_cutRegular.1 hx j)
  have hxi := mem_Icc_of_mem_cutRegular hx i
  have htI : t ∈ Icc (a i) (b i) := Ioo_subset_Icc_self ht.1
  -- Differentiate both sides of the identity for `A` along the coordinate `j`.
  have hL : HasDerivAt (fun τ ↦ D A (update (update x j τ) i t) - D A (update x j τ))
      (D (insert j A) (update x i t) - D (insert j A) x) (x j) := by
    have h1 := h.hasDerivAt A j hjA _ (update_mem_cutRegular hx ht)
    rw [update_of_ne (Ne.symm hij)] at h1
    simp only [update_comm (Ne.symm hij)] at h1 ⊢
    exact h1.sub (h.hasDerivAt A j hjA x hx)
  obtain ⟨M, -, hM⟩ := h.bdd (insert j (insert i A))
  have hR := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ r ↦ D (insert i A) (update (update x j τ) i r))
    (F' := fun τ r ↦ D (insert j (insert i A)) (update (update x j τ) i r))
    (bound := fun _ ↦ M) hSj
    (Filter.eventually_of_mem hSj fun τ hτ ↦ aestronglyMeasurable_update h _ i
      (update_mem_cutRegular hx hτ) (by simpa [update_of_ne hij] using hxi) htI)
    (by simpa using intervalIntegrable_update h _ i hx hxi htI)
    (by simpa using aestronglyMeasurable_update h _ i hx hxi htI)
    ((ae_restrict_iff' measurableSet_uIoc).1 <|
      (ae_restrict_uIoc_mem_Ioo_diff (c i).countable_toSet hxi htI).mono
      fun r hr τ hτ ↦ hM _ (update_mem_cutRegular (update_mem_cutRegular hx hτ) hr))
    intervalIntegrable_const
    ((ae_restrict_iff' measurableSet_uIoc).1 <|
      (ae_restrict_uIoc_mem_Ioo_diff (c i).countable_toSet hxi htI).mono
      fun r hr τ hτ ↦ by
        have h := h.hasDerivAt (insert i A) j hjiA _
          (update_mem_cutRegular (update_mem_cutRegular hx hr) hτ)
        simp only [update_self, update_idem] at h
        simpa only [update_comm hij] using h)
  -- The two sides of the identity for `A` agree near `x j`.
  have heq : (fun τ ↦ D A (update (update x j τ) i t) - D A (update x j τ)) =ᶠ[𝓝 (x j)]
      fun τ ↦ ∫ r in x i..t, D (insert i A) (update (update x j τ) i r) :=
    Filter.eventually_of_mem hSj fun τ hτ ↦ by
      simpa [update_of_ne hij] using ih i (fun h ↦ hi (Finset.mem_insert_of_mem h)) _
        (update_mem_cutRegular hx hτ) t ht
  have := hL.unique (hR.2.congr_of_eventuallyEq heq)
  rw [update_eq_self, Finset.insert_comm] at this
  simpa [update_eq_self] using this

/-- **Fundamental theorem of calculus across the cuts.** Along a coordinate `i ∉ A` through a
regular point, `D A` is the integral of `D (insert i A)`, also across the cuts in the
coordinate `i`. For `A = ∅` this is the continuity of `D ∅`; for larger `A` it follows by
differentiating the identity for `A \ {j}` in a coordinate `j ∈ A`. -/
private theorem sub_eq_intervalIntegral (h : IsCutFamily a b c D) (A : Finset ι) {i : ι}
    (hi : i ∉ A) {x : ι → ℝ} (hx : x ∈ cutRegular a b c) {t : ℝ}
    (ht : t ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    D A (update x i t) - D A x = ∫ r in x i..t, D (insert i A) (update x i r) := by
  induction A using Finset.induction_on generalizing i x t with
  | empty => exact sub_eq_intervalIntegral_empty h i hx ht
  | insert j A hjA ih =>
    exact sub_eq_intervalIntegral_insert h hjA (fun i hi x hx t ht ↦ ih hi hx ht) hi hx ht

omit [DecidableEq ι] [CompleteSpace E] in
/-- The regular points accumulate at every point of the closed box. -/
private theorem nhdsWithin_cutRegular_neBot (hab : ∀ i, a i < b i) {x : ι → ℝ}
    (hx : x ∈ Icc a b) : (𝓝[cutRegular a b c] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1
    (Icc_subset_closure_pi_Ioo_diff (fun i ↦ (c i).countable_toSet) hab hx)

section Family

/-- Along a coordinate `i ∉ A`, `D A` is Lipschitz on the regular points, across the cuts. -/
private theorem norm_sub_le (h : IsCutFamily a b c D) {A : Finset ι} {i : ι} (hi : i ∉ A) {M : ℝ}
    (hM : ∀ y ∈ cutRegular a b c, ‖D (insert i A) y‖ ≤ M) {x : ι → ℝ}
    (hx : x ∈ cutRegular a b c) {t : ℝ} (ht : t ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    ‖D A (update x i t) - D A x‖ ≤ M * |t - x i| := by
  rw [sub_eq_intervalIntegral h A hi hx ht]
  exact norm_intervalIntegral_le_of_Ioo_diff (c i).countable_toSet
    (fun r hr ↦ hM _ (update_mem_cutRegular hx hr)) (mem_Icc_of_mem_cutRegular hx i)
    (Ioo_subset_Icc_self ht.1)

/-- Changing the coordinates in a set `B` disjoint from `A` changes `D A` by at most a weighted
`ℓ¹` distance of these coordinates. -/
private theorem norm_sub_le_sum (h : IsCutFamily a b c D) {A : Finset ι} (M : Finset ι → ℝ)
    (hM : ∀ B, ∀ y ∈ cutRegular a b c, ‖D B y‖ ≤ M B) (B : Finset ι) (hB : Disjoint B A) :
    ∀ x ∈ cutRegular a b c, ∀ y ∈ cutRegular a b c, (∀ j ∉ B, x j = y j) →
      ‖D A x - D A y‖ ≤ ∑ i ∈ B, M (insert i A) * |x i - y i| := by
  induction B using Finset.induction_on with
  | empty =>
    intro x _ y _ hxy
    simp [funext fun j ↦ hxy j (Finset.notMem_empty j)]
  | insert j B hjB ih =>
    intro x hx y hy hxy
    have hjA : j ∉ A := Finset.disjoint_left.1 hB (Finset.mem_insert_self j B)
    have hz : update y j (x j) ∈ cutRegular a b c :=
      update_mem_cutRegular hy (mem_cutRegular.1 hx j)
    have h1 := ih (Finset.disjoint_of_subset_left (Finset.subset_insert j B) hB) x hx _ hz
      fun k hk ↦ by
        by_cases hkj : k = j
        · subst hkj
          simp
        · simp [hkj, hxy k (by simp [hkj, hk])]
    have h2 := norm_sub_le h hjA (hM _) hy (mem_cutRegular.1 hx j)
    have hsum : ∑ i ∈ B, M (insert i A) * |x i - update y j (x j) i| =
        ∑ i ∈ B, M (insert i A) * |x i - y i| :=
      Finset.sum_congr rfl fun i hi ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hi hjB)]
    rw [Finset.sum_insert hjB, ← hsum, add_comm]
    calc ‖D A x - D A y‖
        ≤ ‖D A x - D A (update y j (x j))‖ + ‖D A (update y j (x j)) - D A y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2


/-- Replacing the coordinates outside `A` of a regular point by those of another regular point
changes `D A` by at most a weighted `ℓ¹` distance of these coordinates. -/
private theorem norm_sub_piecewise_le [Fintype ι] (h : IsCutFamily a b c D) {A : Finset ι}
    (M : Finset ι → ℝ) (hM : ∀ B, ∀ y ∈ cutRegular a b c, ‖D B y‖ ≤ M B) {y q : ι → ℝ}
    (hy : y ∈ cutRegular a b c) (hq : q ∈ cutRegular a b c) :
    ‖D A y - D A (A.piecewise y q)‖ ≤ ∑ i ∈ Finset.univ \ A, M (insert i A) * |y i - q i| := by
  have hyq : A.piecewise y q ∈ cutRegular a b c :=
    piecewise_mem_cutRegular (fun k _ ↦ mem_cutRegular.1 hy k) fun k _ ↦ mem_cutRegular.1 hq k
  refine (norm_sub_le_sum h M hM (Finset.univ \ A) Finset.sdiff_disjoint y hy _ hyq
    fun k hk ↦ ?_).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hk
    simp [hk]
  · simp [(Finset.mem_sdiff.1 hi).2]

/-- **Traces.** At a point of the closed box whose coordinates in `A` are regular, `D A` has a
limit along the regular points: it is Lipschitz in the remaining coordinates and continuous in
the coordinates of `A`. -/
private theorem exists_tendsto [Finite ι] (h : IsCutFamily a b c D) (hab : ∀ i, a i < b i)
    {A : Finset ι} {x : ι → ℝ} (hx : x ∈ cutTraceSet a b c A) :
    ∃ L, Tendsto (D A) (𝓝[cutRegular a b c] x) (𝓝 L) := by
  have := Fintype.ofFinite ι
  have := nhdsWithin_cutRegular_neBot (c := c) hab hx.1
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  choose M hM0 hM using h.bdd
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt (by positivity : 0 < ε / 4)
    (2 * ∑ i ∈ Finset.univ \ A, M (insert i A))
  -- A regular point `q` close to `x`; compare `D A y` with its value at `A.piecewise x q`.
  have hq (i : ι) : ∃ q ∈ Ioo (a i) (b i) \ (c i : Set ℝ), dist (x i) q < δ :=
    Metric.mem_closure_iff.1
      (Icc_subset_closure_Ioo_diff (c i).countable_toSet (hab i) ⟨hx.1.1 i, hx.1.2 i⟩) δ hδ
  choose q hqS hqd using hq
  have hwx : A.piecewise x q ∈ cutRegular a b c :=
    piecewise_mem_cutRegular hx.2 fun k _ ↦ hqS k
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (h.continuousOn A _ hwx) (ε / 4)
    (by positivity)
  have key {y : ι → ℝ} (hy : y ∈ cutRegular a b c ∩ Metric.ball x (min δ η)) :
      dist (D A y) (D A (A.piecewise x q)) < ε / 2 := by
    have hcoord (k : ι) : |y k - x k| < min δ η := (dist_le_pi_dist y x k).trans_lt hy.2
    have h1 : ‖D A y - D A (A.piecewise y q)‖ < ε / 4 := by
      refine (norm_sub_piecewise_le h M hM hy.1 (mem_cutRegular.2 hqS)).trans_lt
        (lt_of_le_of_lt ?_ hKδ)
      calc ∑ i ∈ Finset.univ \ A, M (insert i A) * |y i - q i|
          ≤ ∑ i ∈ Finset.univ \ A, M (insert i A) * (2 * δ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
              have := hqd i
              rw [Real.dist_eq] at this
              linarith [abs_sub_le (y i) (x i) (q i), hcoord i, min_le_left δ η]) (hM0 _)
        _ = _ := by rw [← Finset.sum_mul]; ring
    have h2 : dist (D A (A.piecewise y q)) (D A (A.piecewise x q)) < ε / 4 := by
      refine hcont (piecewise_mem_cutRegular (fun k _ ↦ mem_cutRegular.1 hy.1 k) fun k _ ↦ hqS k)
        ((dist_pi_lt_iff hη).2 fun k ↦ ?_)
      by_cases hk : k ∈ A
      · simpa [hk, Real.dist_eq] using (hcoord k).trans_le (min_le_right δ η)
      · simpa [hk] using hη
    calc dist (D A y) (D A (A.piecewise x q))
        ≤ dist (D A y) (D A (A.piecewise y q)) +
            dist (D A (A.piecewise y q)) (D A (A.piecewise x q)) := dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := by rw [dist_eq_norm]; exact add_lt_add h1 h2
      _ = ε / 2 := by ring
  refine ⟨D A '' (cutRegular a b c ∩ Metric.ball x (min δ η)),
    image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (by positivity))), ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  calc dist (D A y) (D A z) ≤ dist (D A y) (D A (A.piecewise x q)) +
        dist (D A z) (D A (A.piecewise x q)) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (key hy) (key hz)
    _ = ε := by ring

private theorem tendsto_extendFrom_cutRegular [Finite ι] (h : IsCutFamily a b c D)
    (hab : ∀ i, a i < b i)
    {A : Finset ι} {x : ι → ℝ} (hx : x ∈ cutTraceSet a b c A) :
    Tendsto (D A) (𝓝[cutRegular a b c] x) (𝓝 (extendFrom (cutRegular a b c) (D A) x)) :=
  tendsto_extendFrom (exists_tendsto h hab hx)

private theorem continuousOn_extendFrom_cutRegular [Finite ι] (h : IsCutFamily a b c D)
    (hab : ∀ i, a i < b i) (A : Finset ι) :
    ContinuousOn (extendFrom (cutRegular a b c) (D A)) (cutTraceSet a b c A) :=
  continuousOn_extendFrom
    (fun _ hx ↦ Icc_subset_closure_pi_Ioo_diff (fun i ↦ (c i).countable_toSet) hab hx.1)
    fun _ hx ↦ exists_tendsto h hab hx

private theorem norm_extendFrom_cutRegular_le [Finite ι] (h : IsCutFamily a b c D)
    (hab : ∀ i, a i < b i)
    {A : Finset ι} {M : ℝ} (hM : ∀ y ∈ cutRegular a b c, ‖D A y‖ ≤ M) {x : ι → ℝ}
    (hx : x ∈ cutTraceSet a b c A) : ‖extendFrom (cutRegular a b c) (D A) x‖ ≤ M := by
  have := nhdsWithin_cutRegular_neBot (c := c) hab hx.1
  exact le_of_tendsto (tendsto_extendFrom_cutRegular h hab hx).norm
    (eventually_nhdsWithin_of_forall hM)

/-- Replacing a coordinate `i` by a regular value is continuous along the regular points. -/
private theorem tendsto_update_cutRegular {x : ι → ℝ} {i : ι} {s : ℝ}
    (hs : s ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    Tendsto (fun y ↦ update y i s) (𝓝[cutRegular a b c] x)
      (𝓝[cutRegular a b c] (update x i s)) :=
  tendsto_nhdsWithin_iff.2 ⟨((continuous_id.update i continuous_const).tendsto x).mono_left
    nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ hy ↦ update_mem_cutRegular hy hs⟩

private theorem update_mem_cutTraceSet {A : Finset ι} {x : ι → ℝ} (hx : x ∈ cutTraceSet a b c A)
    {i : ι} (hi : i ∉ A) {s : ℝ} (hs : s ∈ Icc (a i) (b i)) :
    update x i s ∈ cutTraceSet a b c A := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hx1 := hx.1
    rw [← pi_univ_Icc] at hx1 ⊢
    exact (update_mem_pi_iff_of_mem hx1).2 fun _ ↦ hs
  · rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    exact hx.2 j hj

private theorem update_mem_cutTraceSet_insert {A : Finset ι} {x : ι → ℝ}
    (hx : x ∈ cutTraceSet a b c A) {i : ι} {s : ℝ} (hs : s ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    update x i s ∈ cutTraceSet a b c (insert i A) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hx1 := hx.1
    rw [← pi_univ_Icc] at hx1 ⊢
    exact (update_mem_pi_iff_of_mem hx1).2 fun _ ↦ Ioo_subset_Icc_self hs.1
  · by_cases hji : j = i
    · subst hji
      simpa using hs
    · rw [update_of_ne hji]
      exact hx.2 j ((Finset.mem_insert.1 hj).resolve_left hji)

/-- The fundamental theorem of calculus for the traces, from a regular base value. -/
private theorem extendFrom_eq_add_of_mem [Finite ι] (h : IsCutFamily a b c D) (hab : ∀ i, a i < b i)
    {A : Finset ι} {i : ι} (hi : i ∉ A) {x : ι → ℝ} (hx : x ∈ cutTraceSet a b c A) {s : ℝ}
    (hs : s ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    extendFrom (cutRegular a b c) (D A) x =
      extendFrom (cutRegular a b c) (D A) (update x i s) +
        ∫ r in s..x i, extendFrom (cutRegular a b c) (D (insert i A)) (update x i r) := by
  have := nhdsWithin_cutRegular_neBot (c := c) hab hx.1
  obtain ⟨M, -, hM⟩ := h.bdd (insert i A)
  have hxi : x i ∈ Icc (a i) (b i) := ⟨hx.1.1 i, hx.1.2 i⟩
  have hsI : s ∈ Icc (a i) (b i) := Ioo_subset_Icc_self hs.1
  have e1 := tendsto_extendFrom_cutRegular h hab hx
  have e2 := (tendsto_extendFrom_cutRegular h hab
    (update_mem_cutTraceSet hx hi hsI)).comp (tendsto_update_cutRegular (x := x) hs)
  have e3 : Tendsto (fun y ↦ ∫ r in s..x i, D (insert i A) (update y i r))
      (𝓝[cutRegular a b c] x)
      (𝓝 (∫ r in s..x i, extendFrom (cutRegular a b c) (D (insert i A)) (update x i r))) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (eventually_nhdsWithin_of_forall fun y hy ↦
        ((intervalIntegrable_update h _ i hy hsI hxi).def'.aestronglyMeasurable))
      (eventually_nhdsWithin_of_forall fun y hy ↦
        (ae_restrict_iff' measurableSet_uIoc).1 <|
          (ae_restrict_uIoc_mem_Ioo_diff (c i).countable_toSet hsI hxi).mono
            fun r hr ↦ hM _ (update_mem_cutRegular hy hr))
      intervalIntegrable_const
      ((ae_restrict_iff' measurableSet_uIoc).1 <|
        (ae_restrict_uIoc_mem_Ioo_diff (c i).countable_toSet hsI hxi).mono fun r hr ↦
        (tendsto_extendFrom_cutRegular h hab (update_mem_cutTraceSet_insert hx hr)).comp
          (tendsto_update_cutRegular hr))
  have e4 : Tendsto (fun y ↦ ∫ r in x i..y i, D (insert i A) (update y i r))
      (𝓝[cutRegular a b c] x) (𝓝 0) := by
    have hc : Continuous fun y : ι → ℝ ↦ M * |y i - x i| := by fun_prop
    have hlim : Tendsto (fun y : ι → ℝ ↦ M * |y i - x i|) (𝓝[cutRegular a b c] x)
        (𝓝 (M * |x i - x i|)) := hc.continuousWithinAt
    rw [sub_self, abs_zero, mul_zero] at hlim
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_) hlim
    exact norm_intervalIntegral_le_of_Ioo_diff (c i).countable_toSet
      (fun r hr ↦ hM _ (update_mem_cutRegular hy hr)) hxi (mem_Icc_of_mem_cutRegular hy i)
  refine tendsto_nhds_unique e1 ?_
  rw [← add_zero (∫ r in s..x i, _)]
  refine (e2.add (e3.add e4)).congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hyi : y i ∈ Ioo (a i) (b i) \ (c i : Set ℝ) := mem_cutRegular.1 hy i
  have := sub_eq_intervalIntegral h A hi (update_mem_cutRegular hy hs) hyi
  simp only [update_idem, update_eq_self, update_self] at this
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_update h _ i hy hsI hxi)
    (intervalIntegrable_update h _ i hy hxi (mem_Icc_of_mem_cutRegular hy i)), ← this]
  abel

/-- The fundamental theorem of calculus for the traces, from the lower face of the box. -/
private theorem extendFrom_eq_add [Finite ι] (h : IsCutFamily a b c D) (hab : ∀ i, a i < b i)
    {A : Finset ι} {i : ι} (hi : i ∉ A) {x : ι → ℝ} (hx : x ∈ cutTraceSet a b c A) :
    extendFrom (cutRegular a b c) (D A) x =
      extendFrom (cutRegular a b c) (D A) (update x i (a i)) +
        ∫ r in a i..x i, extendFrom (cutRegular a b c) (D (insert i A)) (update x i r) := by
  set T := extendFrom (cutRegular a b c) (D (insert i A))
  set S := Ioo (a i) (b i) \ (c i : Set ℝ)
  obtain ⟨M, -, hM⟩ := h.bdd (insert i A)
  have hai : a i ∈ Icc (a i) (b i) := ⟨le_rfl, (hab i).le⟩
  have hxI : x i ∈ Icc (a i) (b i) := ⟨hx.1.1 i, hx.1.2 i⟩
  have : (𝓝[S] (a i)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1
      (Icc_subset_closure_Ioo_diff (c i).countable_toSet (hab i) hai)
  -- The traces of `D (insert i A)` along the coordinate `i` through `x`.
  have hgM : ∀ r ∈ S, ‖T (update x i r)‖ ≤ M := fun r hr ↦
    norm_extendFrom_cutRegular_le h hab hM (update_mem_cutTraceSet_insert hx hr)
  have hux : Continuous (update x i) := continuous_const.update i continuous_id
  have hgc : ContinuousOn (fun r ↦ T (update x i r)) S :=
    (continuousOn_extendFrom_cutRegular h hab _).comp hux.continuousOn
      fun _ hr ↦ update_mem_cutTraceSet_insert hx hr
  have hgi {u v : ℝ} (hu : u ∈ Icc (a i) (b i)) (hv : v ∈ Icc (a i) (b i)) :=
    intervalIntegrable_of_continuousOn_Ioo_diff (c i).countable_toSet hgc hgM hu hv
  have f1 : Tendsto (fun s ↦ extendFrom (cutRegular a b c) (D A) (update x i s)) (𝓝[S] (a i))
      (𝓝 (extendFrom (cutRegular a b c) (D A) (update x i (a i)))) :=
    ((continuousOn_extendFrom_cutRegular h hab A) _ (update_mem_cutTraceSet hx hi hai)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hux.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs ↦
          update_mem_cutTraceSet hx hi (Ioo_subset_Icc_self hs.1)⟩)
  have f2 : Tendsto (fun s ↦ extendFrom (cutRegular a b c) (D A) x -
      ∫ r in s..x i, T (update x i r)) (𝓝[S] (a i))
      (𝓝 (extendFrom (cutRegular a b c) (D A) x - ∫ r in a i..x i, T (update x i r))) := by
    -- The primitive from `x i` is continuous on `[a i, b i]`.
    have hF := intervalIntegral.continuousOn_primitive_interval' (hgi hai ⟨(hab i).le, le_rfl⟩)
      (by rwa [uIcc_of_le (hab i).le])
    have hF' := ((hF (a i) left_mem_uIcc).mono fun r (hr : r ∈ S) ↦ by
      rw [uIcc_of_le (hab i).le]
      exact Ioo_subset_Icc_self hr.1).tendsto
    convert (tendsto_const_nhds (x := extendFrom (cutRegular a b c) (D A) x)).add hF' using 2 <;>
      rw [intervalIntegral.integral_symm, sub_neg_eq_add]
  have := tendsto_nhds_unique f2 (f1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
    eq_sub_of_add_eq (extendFrom_eq_add_of_mem h hab hi hx hs).symm))
  rw [← this]
  abel

omit [CompleteSpace E] [NormedSpace ℝ E] in
/-- Almost every face point of the unit cube parametrization has regular coordinates in `A`. -/
theorem ae_piecewise_mem_Icc_and_mem_Ioo_sdiff [Fintype ι] (hab : ∀ i, a i < b i) (A : Finset ι) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ι → ℝ) 1),
      A.piecewise (fun i ↦ a i + (b i - a i) * t i) a ∈ Icc a b ∧
        ∀ i ∈ A, (A.piecewise (fun j ↦ a j + (b j - a j) * t j) a) i ∈
          Ioo (a i) (b i) \ (c i : Set ℝ) := by
  set F : ι → Finset ℝ := fun i ↦ insert 0 (insert 1 ((c i).image fun γ ↦ (γ - a i) / (b i - a i)))
  have hnull (i : ι) : ∀ᵐ t : ι → ℝ, ∀ v ∈ F i, t i ≠ v := by
    refine (Finset.eventually_all (F i)).2 fun v _ ↦ ?_
    have h0 : volume {t : ι → ℝ | t i = v} = 0 := by
      rw [volume_pi]
      exact Measure.pi_hyperplane (fun _ : ι ↦ (volume : Measure ℝ)) i v
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun t ht ↦ ht
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_all_iff.2 hnull)]
    with t ht hF
  have hba (i : ι) : 0 < b i - a i := sub_pos.2 (hab i)
  have ht0 (i : ι) : 0 ≤ t i := ht.1 i
  have ht1 (i : ι) : t i ≤ 1 := ht.2 i
  refine ⟨by simpa only [facePoint, Finset.piecewise_empty] using
    facePoint_mem_Icc (ξ := a) ⟨le_rfl, fun i ↦ (hab i).le⟩ ∅ A ht, fun i hi ↦ ?_⟩
  simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
  have h0 : t i ≠ 0 := hF i 0 (by simp [F])
  have h1 : t i ≠ 1 := hF i 1 (by simp [F])
  have ht0' : 0 < t i := lt_of_le_of_ne (ht0 i) (Ne.symm h0)
  have ht1' : t i < 1 := lt_of_le_of_ne (ht1 i) h1
  refine ⟨⟨by nlinarith [hba i], by nlinarith [hba i]⟩, fun hc ↦ ?_⟩
  have hv : (a i + (b i - a i) * t i - a i) / (b i - a i) ∈ F i := by
    simp only [F, Finset.mem_insert, Finset.mem_image]
    exact Or.inr (Or.inr ⟨_, hc, rfl⟩)
  refine hF i _ hv ?_
  field_simp [(hba i).ne']
  ring

omit [DecidableEq ι] [CompleteSpace E] in
private theorem measurableSet_cutTraceSet [Finite ι] (A : Finset ι) :
    MeasurableSet (cutTraceSet a b c A) := by
  have : cutTraceSet a b c A = Icc a b ∩
      ⋂ i ∈ A, (fun x : ι → ℝ ↦ x i) ⁻¹' (Ioo (a i) (b i) \ (c i : Set ℝ)) := by
    ext x
    simp [cutTraceSet]
  rw [this]
  exact measurableSet_Icc.inter (Finset.measurableSet_biInter A fun i _ ↦
    measurable_pi_apply i (measurableSet_Ioo.diff (c i).finite_toSet.measurableSet))

/-- The traces, extended by zero off the points where they are defined, are strongly
measurable. -/
private theorem stronglyMeasurable_indicator_extendFrom [Finite ι] (h : IsCutFamily a b c D)
    (hab : ∀ i, a i < b i) (A : Finset ι) :
    StronglyMeasurable ((cutTraceSet a b c A).indicator (extendFrom (cutRegular a b c) (D A))) := by
  classical
  have hc := continuousOn_iff_continuous_domRestrict.1 (continuousOn_extendFrom_cutRegular h hab A)
  have : (cutTraceSet a b c A).indicator (extendFrom (cutRegular a b c) (D A)) =
      fun x ↦ if hx : x ∈ cutTraceSet a b c A then
        (cutTraceSet a b c A).domRestrict (extendFrom (cutRegular a b c) (D A)) ⟨x, hx⟩ else
        (fun _ : ((cutTraceSet a b c A)ᶜ : Set (ι → ℝ)) ↦ (0 : E)) ⟨x, hx⟩ := by
    ext x
    by_cases hx : x ∈ cutTraceSet a b c A <;> simp [hx]
  rw [this]
  exact hc.stronglyMeasurable.dite stronglyMeasurable_const (measurableSet_cutTraceSet A)

/-- The fundamental theorem of calculus for the traces extended by zero, at every point of the
closed box: off the points where the trace of `D A` is defined, both sides vanish. -/
private theorem indicator_extendFrom_eq_add [Finite ι] (h : IsCutFamily a b c D)
    (hab : ∀ i, a i < b i) (A : Finset ι) (i : ι) (hi : i ∉ A) (x : ι → ℝ) (hx : x ∈ Icc a b) :
    (cutTraceSet a b c A).indicator (extendFrom (cutRegular a b c) (D A)) x =
      (cutTraceSet a b c A).indicator (extendFrom (cutRegular a b c) (D A)) (update x i (a i)) +
        ∫ y in a i..x i, (cutTraceSet a b c (insert i A)).indicator
          (extendFrom (cutRegular a b c) (D (insert i A))) (update x i y) := by
  by_cases hxA : x ∈ cutTraceSet a b c A
  · rw [indicator_of_mem hxA, indicator_of_mem (update_mem_cutTraceSet hxA hi
      ⟨le_rfl, (hab i).le⟩), extendFrom_eq_add h hab hi hxA]
    congr 1
    refine intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
      ((ae_restrict_uIoc_mem_Ioo_diff (c i).countable_toSet ⟨le_rfl, (hab i).le⟩
        ⟨hx.1 i, hx.2 i⟩).mono fun r hr ↦ ?_))
    exact (indicator_of_mem (update_mem_cutTraceSet_insert hxA hr) _).symm
  · obtain ⟨j, hjA, hj⟩ : ∃ j ∈ A, x j ∉ Ioo (a j) (b j) \ (c j : Set ℝ) := by
      by_contra! hcon
      exact hxA ⟨hx, hcon⟩
    have hji : j ≠ i := ne_of_mem_of_not_mem hjA hi
    have h1 : update x i (a i) ∉ cutTraceSet a b c A := fun h' ↦
      hj (by simpa [update_of_ne hji] using h'.2 j hjA)
    have h2 (r : ℝ) : update x i r ∉ cutTraceSet a b c (insert i A) := fun h' ↦
      hj (by simpa [update_of_ne hji] using h'.2 j (Finset.mem_insert_of_mem hjA))
    simp [indicator_of_notMem hxA, indicator_of_notMem h1, indicator_of_notMem (h2 _)]

omit [CompleteSpace E] in
private theorem isCutFamily_of
    (hD0 : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i)))
    (hcont : ∀ A, ContinuousOn (D A) (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)))
    (hderiv : ∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)),
      HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i))
    (hbdd : ∀ A, ∃ M, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A x‖ ≤ M) :
    IsCutFamily a b c D :=
  ⟨hD0, hcont, hderiv, fun A ↦ (hbdd A).elim fun M hM ↦
    ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩⟩

end Family

/-- **Traces of a piecewise differentiable family on a box.** Let `D A` play the role of the
mixed partial derivative of `D ∅` in the coordinates of `A` off finitely many cuts `c i` in each
coordinate: `D ∅` is continuous on the open box `(a, b)`, and at the points of the box with no
coordinate on a cut, each `D A` is continuous and bounded and has partial derivative
`D (insert i A)` in each coordinate `i ∉ A`. Then at every point `x` of the closed box whose
coordinates in `A` are interior and off the cuts, `D A` has a limit along the regular points.
The limit is its trace `extendFrom`; the coordinates of `x` outside `A` may lie on the faces of
the box or on cuts. -/
theorem tendsto_extendFrom_of_hasDerivAt [Finite ι]
    (hD0 : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i)))
    (hcont : ∀ A, ContinuousOn (D A) (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)))
    (hderiv : ∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)),
      HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i))
    (hbdd : ∀ A, ∃ M, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A x‖ ≤ M)
    {A : Finset ι} {x : ι → ℝ} (hx : x ∈ Icc a b)
    (hxA : ∀ i ∈ A, x i ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    Tendsto (D A) (𝓝[univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)] x)
      (𝓝 (extendFrom (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)) (D A) x)) := by
  by_cases hab : ∀ i, a i < b i
  · exact tendsto_extendFrom_cutRegular (isCutFamily_of hD0 hcont hderiv hbdd) hab ⟨hx, hxA⟩
  · -- A degenerate box has no regular points.
    obtain ⟨i, hi⟩ := not_forall.1 hab
    have : (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)) = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦
        hi ((hy i (mem_univ i)).1.1.trans (hy i (mem_univ i)).1.2)
    rw [this, nhdsWithin_empty]
    exact tendsto_bot

/-- **Bound for the traces.** In the setting of `TauCeti.tendsto_extendFrom_of_hasDerivAt`, on a
nondegenerate box, a bound for `D A` at the regular points also bounds its trace at every point of
the closed box whose coordinates in `A` are interior and off the cuts. -/
theorem norm_extendFrom_le_of_hasDerivAt [Finite ι]
    (hD0 : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i)))
    (hcont : ∀ A, ContinuousOn (D A) (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)))
    (hderiv : ∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)),
      HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i))
    (hbdd : ∀ A, ∃ M, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A x‖ ≤ M)
    (hab : ∀ i, a i < b i) {A : Finset ι} {M : ℝ}
    (hM : ∀ y ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A y‖ ≤ M)
    {x : ι → ℝ} (hx : x ∈ Icc a b) (hxA : ∀ i ∈ A, x i ∈ Ioo (a i) (b i) \ (c i : Set ℝ)) :
    ‖extendFrom (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)) (D A) x‖ ≤ M :=
  norm_extendFrom_cutRegular_le (isCutFamily_of hD0 hcont hderiv hbdd) hab hM ⟨hx, hxA⟩

/-- **Measurability of the traces on the faces.** In the setting of
`TauCeti.tendsto_extendFrom_of_hasDerivAt`, on a nondegenerate box, the trace of `D A` at the
point with coordinates `a i + (b i - a i) * t i` for `i ∈ A` and `a i` otherwise is almost
everywhere strongly measurable in `t` on the unit cube. -/
theorem aestronglyMeasurable_extendFrom_piecewise_of_hasDerivAt [Fintype ι]
    (hD0 : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i)))
    (hcont : ∀ A, ContinuousOn (D A) (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)))
    (hderiv : ∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)),
      HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i))
    (hbdd : ∀ A, ∃ M, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A x‖ ≤ M)
    (hab : ∀ i, a i < b i) (A : Finset ι) :
    AEStronglyMeasurable (fun t ↦ extendFrom (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ))
      (D A) (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a))
      (volume.restrict (Icc (0 : ι → ℝ) 1)) := by
  have hφ : Measurable fun t : ι → ℝ ↦ A.piecewise (fun i ↦ a i + (b i - a i) * t i) a := by
    convert measurable_facePoint (a := a) (b := b) (ξ := a) ∅ A using 1
    ext t : 1
    simp only [facePoint, Finset.piecewise_empty]
  refine ((stronglyMeasurable_indicator_extendFrom (isCutFamily_of hD0 hcont hderiv hbdd) hab
    A).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_piecewise_mem_Icc_and_mem_Ioo_sdiff (c := c) hab A] with t ht
  exact indicator_of_mem ht _

/-- **Face expansion of a piecewise differentiable function on a box, with cuts.** Let `D A` play
the role of the mixed partial derivative of `D ∅` in the coordinates of `A`, off finitely many
cuts `c i` in each coordinate: `D ∅` is continuous on the open box `(a, b)`, and at the points of
the box with no coordinate on a cut, each `D A` is continuous and bounded and has partial
derivative `D (insert i A)` in each coordinate `i ∉ A`. Then every value of `D ∅` in the open
box has the face expansion of `TauCeti.eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral`,
in which `D A` is evaluated through its trace `extendFrom` from the regular points on the face of
the box through the lower corner `a` spanned by the coordinates in `A`
(`TauCeti.tendsto_extendFrom_of_hasDerivAt`). -/
theorem eq_sum_smul_setIntegral_Icc_extendFrom_of_hasDerivAt [Fintype ι]
    (hD0 : ContinuousOn (D ∅) (univ.pi fun i ↦ Ioo (a i) (b i)))
    (hcont : ∀ A, ContinuousOn (D A) (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)))
    (hderiv : ∀ A, ∀ i ∉ A, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)),
      HasDerivAt (fun t ↦ D A (update x i t)) (D (insert i A) x) (x i))
    (hbdd : ∀ A, ∃ M, ∀ x ∈ univ.pi (fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)), ‖D A x‖ ≤ M)
    (hξ : ξ ∈ univ.pi fun i ↦ Ioo (a i) (b i)) :
    D ∅ ξ = ∑ A : Finset ι, (∏ i ∈ A, (b i - a i)) • ∫ t in Icc (0 : ι → ℝ) 1,
      if ∀ i ∈ A, a i + (b i - a i) * t i ≤ ξ i then
        extendFrom (univ.pi fun i ↦ Ioo (a i) (b i) \ (c i : Set ℝ)) (D A)
          (A.piecewise (fun i ↦ a i + (b i - a i) * t i) a) else 0 := by
  classical
  have hab : ∀ i, a i < b i := fun i ↦ (hξ i (mem_univ i)).1.trans (hξ i (mem_univ i)).2
  have h := isCutFamily_of hD0 hcont hderiv hbdd
  -- Apply the face expansion to the traces, extended by zero off the points where they are
  -- defined.
  have hbdd' (A : Finset ι) : ∃ M, ∀ x ∈ Icc a b,
      ‖(cutTraceSet a b c A).indicator (extendFrom (cutRegular a b c) (D A)) x‖ ≤ M := by
    obtain ⟨M, hM0, hM⟩ := h.bdd A
    refine ⟨M, fun x _ ↦ ?_⟩
    by_cases hx : x ∈ cutTraceSet a b c A
    · rw [indicator_of_mem hx]
      exact norm_extendFrom_cutRegular_le h hab hM hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact hM0
  have hξI : ξ ∈ Icc a b := by
    rw [← pi_univ_Icc]
    exact fun i hi ↦ Ioo_subset_Icc_self (hξ i hi)
  have key := eq_sum_smul_setIntegral_Icc_of_eq_add_intervalIntegral hξI
    (stronglyMeasurable_indicator_extendFrom h hab) hbdd' (indicator_extendFrom_eq_add h hab)
  rw [indicator_of_mem (show ξ ∈ cutTraceSet a b c ∅ from ⟨hξI, by simp⟩),
    extendFrom_eq (A := cutRegular a b c)
      (Icc_subset_closure_pi_Ioo_diff (fun i ↦ (c i).countable_toSet) hab hξI)
      ((hD0 ξ hξ).mono fun y hy i _ ↦ (mem_cutRegular.1 hy i).1).tendsto] at key
  rw [key]
  refine Finset.sum_congr rfl fun A _ ↦ congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_piecewise_mem_Icc_and_mem_Ioo_sdiff (c := c) hab A] with t ht
  split_ifs
  · exact indicator_of_mem ht _
  · rfl

end Regular

end Cuts

end TauCeti
