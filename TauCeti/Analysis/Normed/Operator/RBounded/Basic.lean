/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Realization
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Norm.Index
public import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Probability.RandomSums.Norm.Symmetric

/-!
# Finite tests for R-bounds of operator families

For a coefficient law `ν` on the scalar field and moments `p, q`, the bound
`TauCeti.RBounded.familyBound ν p q S` of a set `S` of bounded operators `X →L[𝕜] Y` is the
supremum of the ratios of the two sides of the finite tests

`‖∑ i, zᵢ • Tᵢ xᵢ‖_{Lᵖ} ≤ C * ‖∑ i, zᵢ • xᵢ‖_{L^q}`

over all finite tuples `Tᵢ ∈ S` and `xᵢ ∈ X`, where the `zᵢ` are independent with law `ν`.
The random norms are `MeasureTheory.Measure.lawNorm`. Repetitions in the tuple of operators are
allowed. When all input moments and `familyBound` are finite, `familyBound` is the least
constant `C` passing these tests (`TauCeti.RBounded.familyBound_le_iff`). A test whose input
moment is infinite contributes nothing (its ratio is `0`, even when the output moment is also
infinite), so in general `familyBound` need not pass such tests. A test whose input and output
both vanish contributes nothing (`0 / 0 = 0`), while a test with vanishing input and nonzero
output forces `familyBound = ∞`.
For finite positive `p, q`, uniform signs over ℝ or uniform phases over ℂ give two-moment
R-bounds; standard real or circular complex Gaussians normalized by `E|g|² = 1` give two-moment
γ-bounds. The usual equal-second-moment bounds correspond to `p = q = 2`, with the phase
convention for the complex R-bound.

The main statements are:

* `TauCeti.RBounded.familyBound_le_iff`: a finite constant bounds `familyBound` exactly when it
  passes every finite test, provided the input moments are finite.
* `TauCeti.RBounded.familyBound_range_eq_iSup_finset`: the bound of an indexed family is the
  supremum of the bounds of its finite subfamilies, for every coefficient law and pair of
  moments.
* `TauCeti.RBounded.eNorm_le_familyBound` and `TauCeti.RBounded.familyBound_singleton`: testing
  one coefficient gives `‖T‖ₑ ≤ familyBound ν p p S` for `T ∈ S` whenever the scalar `p`-moment of
  `ν` is finite and nonzero, and a single operator has equal-moment bound exactly `‖T‖ₑ`.
* `TauCeti.RBounded.isBounded_of_familyBound_ne_top`: at different moments, a family with finite
  `familyBound` is still bounded in operator norm, provided the scalar `p`-moment is nonzero and
  the scalar `q`-moment is finite.
* `TauCeti.RBounded.familyBound_eq_zero_of_eLpNorm_eq_zero` and
  `TauCeti.RBounded.familyBound_eq_zero_of_eLpNorm_eq_top`: every family has `familyBound` zero if
  the scalar `p`-moment vanishes, or if the law is field-symmetric and the scalar `q`-moment is
  infinite for some `q ≥ 1`.
* `TauCeti.RBounded.familyBound_le_of_forall_injective`: for a field-symmetric law `g` (such as
  a standard Gaussian law) and an almost surely unimodular law `u` (such as signs or phases), a
  constant passing the equal-moment `u`-tests with pairwise distinct operators bounds the
  `g`-bound. Group the repeated operators, multiply each group by one independent
  `u`-coefficient and condition on the `g`-coefficients.
* `TauCeti.RBounded.familyBound_le_familyBound_of_symmetricLaw`: consequently the `g`-bound is at
  most the `u`-bound at every equal moment.
* `TauCeti.RBounded.familyBound_eq_iSup_injective` and `TauCeti.RBounded.familyBound_range_eq_iSup`:
  for an almost surely unimodular field-symmetric law, such as signs or phases, the equal-moment
  bound is the supremum of the test ratios over tuples of pairwise distinct operators, and, for
  a family enumerated by a sequence, the supremum over its initial segments. For Gaussian
  coefficients the grouping argument only compares with the unit-law tests, so their tests keep
  repeated operators.
* `TauCeti.RBounded.familyBound_rademacherMeasure_le_iff`: with real Rademacher coefficients the
  finite tests are those for `TauCeti.rademacherMoment`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 165–170; 8.1.5–8.1.6 give the reduction to distinct
  operators.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p p' q q' : ℝ≥0∞} {S S' : Set (X →L[𝕜] Y)}

variable (ν p q) in
/-- The supremum of the finite-test ratios of a family of operators, with output moment `p`
and input moment `q` of random sums with independent coefficients of law `ν`. The supremum runs
over all finite tuples of operators in `S`, repetitions allowed, and of input vectors. A test with
infinite input moment has ratio `0`; when all input moments and this supremum are finite, this
is the optimal constant in the finite tests (`familyBound_le_iff`). -/
def familyBound (S : Set (X →L[𝕜] Y)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x

/-- The supremum-of-ratios formula for `familyBound`. -/
theorem familyBound_def : familyBound ν p q S =
    ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
      lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x := (rfl)

/-- Every finite test ratio is bounded by `familyBound`. -/
theorem div_le_familyBound {k : ℕ} {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S)
    (x : Fin k → X) :
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x ≤ familyBound ν p q S := by
  rw [familyBound_def]
  exact le_iSup_of_le k <| le_iSup_of_le T <| le_iSup_of_le hT <| le_iSup_of_le x le_rfl

/-- In a finite test only the operators acting on nonzero vectors need to belong to the family:
the operators acting on zero vectors are arbitrary. -/
theorem div_le_familyBound_of_ne_zero {k : ℕ} {T : Fin k → X →L[𝕜] Y} {x : Fin k → X}
    (hT : ∀ i, x i ≠ 0 → T i ∈ S) :
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x ≤ familyBound ν p q S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
  · have hTx : (fun i ↦ T i (x i)) = 0 := funext fun i ↦ by
      rw [not_imp_comm.1 (hT i) (Set.notMem_empty _), map_zero, Pi.zero_apply]
    rw [hTx, lawNorm_zero, ENNReal.zero_div]
    exact zero_le
  have hTx : (fun i ↦ (if x i = 0 then U else T i) (x i)) = fun i ↦ T i (x i) :=
    funext fun i ↦ by split_ifs with h <;> simp [h]
  simpa only [hTx] using div_le_familyBound (ν := ν) (p := p) (q := q)
    (T := fun i ↦ if x i = 0 then U else T i)
    (fun i ↦ by split_ifs with h; exacts [hU, hT i h]) x

/-- A constant passing every finite test with finite input moment bounds `familyBound`: a test
with infinite input moment has ratio `0`. Infinite constants and vanishing input norms are
allowed. -/
theorem familyBound_le_of_forall_of_ne_top {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
      lawNorm ν q x ≠ ∞ → lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x) :
    familyBound ν p q S ≤ C := by
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  rcases eq_or_ne (lawNorm ν q x) ∞ with hx | hx
  · rw [hx, ENNReal.div_top]
    exact zero_le
  exact ENNReal.div_le_of_le_mul (h k T hT x hx)

/-- A constant passing every finite test bounds `familyBound`. Infinite constants and
vanishing input norms are allowed. -/
theorem familyBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
      lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x) :
    familyBound ν p q S ≤ C :=
  familyBound_le_of_forall_of_ne_top fun k T hT x _ ↦ h k T hT x

/-- A finite `familyBound` is an admissible constant in every finite test with finite input
moment. -/
theorem lawNorm_le_familyBound_mul (hS : familyBound ν p q S ≠ ∞) {k : ℕ}
    {T : Fin k → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) {x : Fin k → X} (hx : lawNorm ν q x ≠ ∞) :
    lawNorm ν p (fun i ↦ T i (x i)) ≤ familyBound ν p q S * lawNorm ν q x :=
  (ENNReal.div_le_iff_le_mul (.inr hS) (.inl hx)).1 (div_le_familyBound hT x)

/-- When all input moments are finite, a finite constant bounds `familyBound` exactly when it
passes every finite test. -/
theorem familyBound_le_iff {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hq : ∀ (k : ℕ) (x : Fin k → X), lawNorm ν q x ≠ ∞) :
    familyBound ν p q S ≤ C ↔
      ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
        lawNorm ν p (fun i ↦ T i (x i)) ≤ C * lawNorm ν q x := by
  refine ⟨fun h k T hT x ↦ ?_, familyBound_le_of_forall⟩
  exact (lawNorm_le_familyBound_mul (ne_top_of_le_ne_top hC h) hT (hq k x)).trans
    (mul_le_mul_left h _)

/-- Enlarging the family can only increase `familyBound`. -/
@[gcongr]
theorem familyBound_mono (h : S ⊆ S') : familyBound ν p q S ≤ familyBound ν p q S' := by
  rw [familyBound_def]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    div_le_familyBound (fun i ↦ h (hT i)) x

/-- The bound of an indexed operator family is the supremum of the bounds of its finite
subfamilies. The coefficient law and both moments are arbitrary, and tests may repeat operators. -/
theorem familyBound_range_eq_iSup_finset {ι : Type*} (f : ι → X →L[𝕜] Y) :
    familyBound ν p q (Set.range f) =
      ⨆ s : Finset ι, familyBound ν p q (f '' (s : Set ι)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun s ↦ familyBound_mono (Set.image_subset_range _ _))
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  choose σ hσ using hT
  exact le_iSup_of_le (Finset.univ.image σ)
    (div_le_familyBound (S := f '' _) (fun j ↦ ⟨σ j, by simp, hσ j⟩) x)

/-- The empty family has `familyBound` zero: only the empty tuple can be tested. -/
@[simp]
theorem familyBound_empty : familyBound ν p q (∅ : Set (X →L[𝕜] Y)) = 0 := by
  refine le_antisymm (familyBound_le_of_forall fun k T hT x ↦ ?_) bot_le
  cases k with
  | zero => simp
  | succ k => exact absurd (hT 0) (Set.notMem_empty _)

/-- On a probability space, `familyBound` increases with the output moment and decreases with
the input moment. -/
@[gcongr]
theorem familyBound_mono_exponent [IsProbabilityMeasure ν] (hp : p ≤ p') (hq : q' ≤ q) :
    familyBound ν p q S ≤ familyBound ν p' q' S := by
  rw [familyBound_def]
  exact iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    (ENNReal.div_le_div (lawNorm_mono_exponent hp _) (lawNorm_mono_exponent hq _)).trans
      (div_le_familyBound hT x)

/-- A single operator has equal-moment `familyBound` at most its operator norm: the output sum is
the operator applied to the input sum. This holds for every coefficient law and moment. -/
theorem familyBound_singleton_le (T : X →L[𝕜] Y) : familyBound ν p p {T} ≤ ‖T‖ₑ := by
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  have hF' : F = fun _ ↦ T := funext hF
  subst hF'
  simp_rw [lawNorm_def, ← map_smul, ← _root_.map_sum]
  by_cases hm : AEStronglyMeasurable (fun z : Fin k → 𝕜 ↦ ∑ i, z i • x i)
    (Measure.pi fun _ ↦ ν)
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (T.continuous.comp_aestronglyMeasurable hm)
      (.of_forall fun z ↦ T.le_opENorm _)
  -- A non-measurable input sum has infinite `eLpNorm`.
  rcases eq_or_ne ‖T‖ₑ 0 with hT | hT
  · have h0 : (fun z : Fin k → 𝕜 ↦ T (∑ i, z i • x i)) = 0 :=
      funext fun z ↦ by simpa [hT] using T.le_opENorm (∑ i, z i • x i)
    rw [h0, eLpNorm_zero]
    exact zero_le
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.mul_top hT]
    exact le_top

/-- Every finite test indexed by an arbitrary finite type, such as the entries of an array, has
ratio bounded by `familyBound`. -/
theorem div_le_familyBound_of_fintype [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
    {ι : Type*} [Fintype ι] {T : ι → X →L[𝕜] Y} (hT : ∀ i, T i ∈ S) (x : ι → X) :
    lawNorm ν p (fun i ↦ T i (x i)) / lawNorm ν q x ≤ familyBound ν p q S := by
  let e := (Fintype.equivFin ι).symm
  rw [← lawNorm_comp_equiv e (fun i ↦ T i (x i)), ← lawNorm_comp_equiv e x]
  exact div_le_familyBound (fun k ↦ hT (e k)) (x ∘ e)

/-- If the scalar output moment of the law vanishes, as it always does at `p = 0`, then every
family has `familyBound` zero. -/
theorem familyBound_eq_zero_of_eLpNorm_eq_zero (h : eLpNorm id p ν = 0) :
    familyBound ν p q S = 0 := by
  refine le_antisymm (familyBound_le_of_forall fun k T _ x ↦ ?_) bot_le
  rw [zero_mul, nonpos_iff_eq_zero]
  rcases eq_or_ne p 0 with rfl | hp
  · have hν : AEStronglyMeasurable id ν :=
      aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_ne ENNReal.zero_ne_top)
    rw [lawNorm_def, eLpNorm_exponent_zero (hν.sum_smul_pi _)]
  · exact lawNorm_eq_zero_of_eLpNorm_eq_zero hp h _

/-- Testing a single coefficient bounds the operator norm of each member of a family with finite
`familyBound` by that bound times the ratio of the scalar moments, when the output moment is
nonzero and the input moment is finite. The output moment may be infinite. -/
theorem eNorm_le_familyBound_mul_div (hp : eLpNorm id p ν ≠ 0) (hq : eLpNorm id q ν ≠ ∞)
    (hS : familyBound ν p q S ≠ ∞) {T : X →L[𝕜] Y} (hT : T ∈ S) :
    ‖T‖ₑ ≤ familyBound ν p q S * eLpNorm id q ν / eLpNorm id p ν := by
  have hν : AEStronglyMeasurable id ν := aestronglyMeasurable_of_eLpNorm_ne_top hq
  refine T.opENorm_le_bound fun x ↦ ?_
  have h := lawNorm_le_familyBound_mul hS (T := fun _ : Fin 1 ↦ T) (fun _ ↦ hT) (x := fun _ ↦ x)
    (by rw [hν.lawNorm_of_subsingleton 0]; exact ENNReal.mul_ne_top hq eNorm_ne_top)
  rw [hν.lawNorm_of_subsingleton 0, hν.lawNorm_of_subsingleton 0, ← mul_assoc, mul_comm] at h
  rw [← ENNReal.mul_div_right_comm]
  exact (ENNReal.le_div_iff_mul_le (.inl hp)
    (.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hS hq) eNorm_ne_top))).2 h

/-- A family with finite `familyBound` is bounded in operator norm, when the scalar output moment
is nonzero and the scalar input moment is finite. -/
theorem isBounded_of_familyBound_ne_top (hp : eLpNorm id p ν ≠ 0) (hq : eLpNorm id q ν ≠ ∞)
    (hS : familyBound ν p q S ≠ ∞) : Bornology.IsBounded S :=
  isBounded_iff_forall_norm_le.2 ⟨_, fun T hT ↦ by
    simpa only [toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top hS hq) hp)
        (eNorm_le_familyBound_mul_div hp hq hS hT)⟩

/-- Testing a single coefficient bounds the operator norm of each member by the
equal-moment `familyBound`, whenever the scalar moment of the law is finite and nonzero. -/
theorem eNorm_le_familyBound (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    {T : X →L[𝕜] Y} (hT : T ∈ S) : ‖T‖ₑ ≤ familyBound ν p p S := by
  rcases eq_or_ne (familyBound ν p p S) ∞ with hS | hS
  · exact hS ▸ le_top
  simpa only [ENNReal.mul_div_cancel_right h0 htop] using
    eNorm_le_familyBound_mul_div h0 htop hS hT

/-- The uniform bound of a family is at most its equal-moment `familyBound`, whenever the scalar
moment of the law is finite and nonzero. -/
theorem iSup_eNorm_le_familyBound (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞) :
    ⨆ T ∈ S, ‖T‖ₑ ≤ familyBound ν p p S :=
  iSup₂_le fun _ hT ↦ eNorm_le_familyBound h0 htop hT

/-- A single operator has equal-moment `familyBound` equal to its operator norm, whenever the
scalar moment of the law is finite and nonzero. -/
theorem familyBound_singleton (h0 : eLpNorm id p ν ≠ 0) (htop : eLpNorm id p ν ≠ ∞)
    (T : X →L[𝕜] Y) : familyBound ν p p {T} = ‖T‖ₑ :=
  (familyBound_singleton_le T).antisymm (eNorm_le_familyBound h0 htop rfl)

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g u : Measure 𝕜} [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞}

/-- If a field-symmetric law has infinite scalar input moment of order `q ≥ 1`, then every family
has `familyBound` zero: every nonzero tuple has infinite random norm, so its test ratio is zero. -/
theorem familyBound_eq_zero_of_eLpNorm_eq_top {S : Set (X →L[𝕜] Y)} (hg : SymmetricLaw 𝕜 id g)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (h : eLpNorm id q g = ∞) : familyBound g p q S = 0 := by
  refine le_antisymm (familyBound_le_of_forall_of_ne_top fun k T _ x hx ↦ ?_) bot_le
  obtain rfl : x = 0 := by_contra fun hx0 ↦ hx (lawNorm_eq_top hg hq h hx0)
  have hT : (fun i ↦ T i ((0 : Fin k → X) i)) = 0 := funext fun i ↦ map_zero (T i)
  rw [hT, lawNorm_zero]
  exact zero_le

/-- Tests with pairwise distinct operators control the bound for a field-symmetric law. Fix a
moment `p`, possibly `p = ∞`, and an almost surely unimodular law `u`, such as signs or phases. If
a constant `C` passes every finite `u`-test at moment `p` in which the operators of `S` are
pairwise distinct, then `familyBound g p p S ≤ C` for every field-symmetric law `g`, at the same
moment `p`. In particular this applies to `g = u` when `u` is field-symmetric. -/
theorem familyBound_le_of_forall_injective {S : Set (X →L[𝕜] Y)} (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), Function.Injective T → (∀ i, T i ∈ S) →
      ∀ x : Fin k → X, lawNorm u p (fun i ↦ T i (x i)) ≤ C * lawNorm u p x) :
    familyBound g p p S ≤ C := by
  classical
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  -- Enumerate the distinct operators of the tuple as `U : Fin m → X →L[𝕜] Y`, with `T = U ∘ σ`.
  set e : Set.range T ≃ Fin (Fintype.card (Set.range T)) := Fintype.equivFin _
  set U : Fin (Fintype.card (Set.range T)) → X →L[𝕜] Y := fun j ↦ (e.symm j : X →L[𝕜] Y)
  set σ : Fin k → Fin (Fintype.card (Set.range T)) := e ∘ Set.rangeFactorization T
  have hU : Function.Injective U := Subtype.val_injective.comp e.symm.injective
  have hUS (j) : U j ∈ S := Set.range_subset_iff.mpr hT (e.symm j).property
  have hTU (i : Fin k) : T i = U (σ i) := by simp [U, σ]
  -- Give one unit to each group of equal operators, and condition on the `g`-coefficients.
  rw [lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu σ, lawNorm_eq_eLpNorm_lawNorm_sum_fiber hg hu σ]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ?_ (.of_forall fun z ↦ ?_)
  · have hf : AEStronglyMeasurable (fun ω : (Fin k → 𝕜) × (Fin _ → 𝕜) ↦
        ∑ j, ω.2 j • ∑ i with σ i = j, ω.1 i • T i (x i))
        ((Measure.pi fun _ ↦ g).prod (Measure.pi fun _ ↦ u)) := by fun_prop
    simpa only [lawNorm_def] using hf.eLpNorm_prod_right (p := p)
  · have hfib : (fun j ↦ ∑ i with σ i = j, z i • T i (x i)) =
        fun j ↦ U j (∑ i with σ i = j, z i • x i) := by
      funext j
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, hTU, (Finset.mem_filter.1 hi).2]
    simp_rw [eNorm_eq_self, hfib]
    exact h _ U hU hUS _

/-- The bound for a field-symmetric coefficient law, such as a standard Gaussian law, is at most
the bound for an almost surely unimodular law, such as signs or phases, at every equal moment. -/
theorem familyBound_le_familyBound_of_symmetricLaw (hg : SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (S : Set (X →L[𝕜] Y)) :
    familyBound g p p S ≤ familyBound u p p S := by
  rcases eq_or_ne (familyBound u p p S) ∞ with hR | hR
  · exact hR ▸ le_top
  have hmem : MemLp id p u :=
    (memLp_top_of_bound aestronglyMeasurable_id 1
      (hu.mono fun c hc ↦ hc.le)).mono_exponent le_top
  exact familyBound_le_of_forall_injective hg hu fun _ _ _ hT _ ↦
    lawNorm_le_familyBound_mul hR hT (hmem.lawNorm_ne_top _)

/-- For an almost surely unimodular field-symmetric law, such as uniform signs or phases, the
equal-moment `familyBound` is the supremum of the test ratios over tuples of pairwise distinct
operators. -/
theorem familyBound_eq_iSup_injective (hu : IsUnitLaw u)
    (S : Set (X →L[𝕜] Y)) :
    familyBound u p p S =
      ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : Function.Injective T) (_ : ∀ i, T i ∈ S)
        (x : Fin k → X), lawNorm u p (fun i ↦ T i (x i)) / lawNorm u p x := by
  refine le_antisymm ?_ (iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun _ ↦ iSup_le fun hT ↦
    iSup_le fun x ↦ div_le_familyBound hT x)
  set C := ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : Function.Injective T) (_ : ∀ i, T i ∈ S)
    (x : Fin k → X), lawNorm u p (fun i ↦ T i (x i)) / lawNorm u p x
  rcases eq_or_ne C ∞ with hC | hC
  · exact hC ▸ le_top
  refine familyBound_le_of_forall_injective hu.symmetricLaw hu.ae_norm_eq_one
    fun k T hinj hT x ↦ ?_
  refine (ENNReal.div_le_iff_le_mul (.inr hC) (.inl ((hu.memLp_id p).lawNorm_ne_top x))).1 ?_
  exact le_iSup_of_le k <| le_iSup_of_le T <| le_iSup_of_le hinj <| le_iSup_of_le hT <|
    le_iSup_of_le x le_rfl

/-- For a family enumerated by a sequence `e`, possibly with repetitions, and an almost surely
unimodular field-symmetric law, the equal-moment `familyBound` is the supremum of the test ratios
over the initial segments `e 0, …, e (n - 1)`. -/
theorem familyBound_range_eq_iSup (hu : IsUnitLaw u)
    (e : ℕ → X →L[𝕜] Y) :
    familyBound u p p (Set.range e) =
      ⨆ (n : ℕ) (x : Fin n → X), lawNorm u p (fun i : Fin n ↦ e i (x i)) / lawNorm u p x := by
  refine le_antisymm ?_ (iSup_le fun n ↦ iSup_le fun x ↦
    div_le_familyBound (T := fun i : Fin n ↦ e i) (fun i ↦ Set.mem_range_self _) x)
  rw [familyBound_eq_iSup_injective hu]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hinj ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  -- Each operator of the test is `e (m i)`, with `m` injective, and all `m i` are below `N`.
  choose m hm using hT
  set N := Finset.univ.sup fun i ↦ m i + 1
  have hmN (i : Fin k) : m i < N := Nat.lt_of_succ_le (Finset.le_sup (f := fun i ↦ m i + 1)
    (Finset.mem_univ i))
  let ι : Fin k ↪ Fin N := ⟨fun i ↦ ⟨m i, hmN i⟩, fun i j hij ↦
    hinj ((hm i).symm.trans ((congrArg (fun n : Fin N ↦ e n) hij).trans (hm j)))⟩
  have hι (i : Fin k) : (ι i : ℕ) = m i := rfl
  have hout : (fun n : Fin N ↦ e n (Function.extend ι x 0 n)) =
      Function.extend ι (fun i ↦ T i (x i)) 0 := by
    funext n
    by_cases hn : ∃ i, ι i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [ι.injective.extend_apply, ι.injective.extend_apply, ← hm i, hι]
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn, Pi.zero_apply,
        Pi.zero_apply, map_zero]
  have h := le_iSup_of_le N (le_iSup_of_le (Function.extend ι x 0) le_rfl) (α := ℝ≥0∞)
    (f := fun n : ℕ ↦ ⨆ x : Fin n → X, lawNorm u p (fun i : Fin n ↦ e i (x i)) / lawNorm u p x)
  rwa [hout, lawNorm_extend_zero, lawNorm_extend_zero] at h

end RCLike

/-- With real Rademacher coefficients, a finite constant bounds `familyBound` exactly when it
bounds the finite tests for the Rademacher moments `TauCeti.rademacherMoment`. -/
theorem familyBound_rademacherMeasure_le_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set (X →L[ℝ] Y)}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A : ℝ≥0} :
    familyBound Probability.rademacherMeasure (.ofReal a) (.ofReal b) S ≤ A ↔
      ∀ (k : ℕ) (T : Fin k → X →L[ℝ] Y), (∀ i, T i ∈ S) → ∀ x : Fin k → X,
        rademacherMoment a (fun i ↦ T i (x i)) ≤ A * rademacherMoment b x := by
  rw [familyBound_le_iff ENNReal.coe_ne_top fun k x ↦ by
    simp [lawNorm_rademacherMeasure hb]]
  simp_rw [lawNorm_rademacherMeasure ha, lawNorm_rademacherMeasure hb,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul A.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg A.coe_nonneg (rademacherMoment_nonneg _ _))]

end TauCeti.RBounded
