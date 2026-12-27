/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Reachability.Basic

import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Process.FiniteDimensionalLaws

/-!
# The structure of reachable random fields

Every convergent reachability scheme has a limit field, realised as the coordinate process on
`ℝ^{C_c(ℝ^d)}`, and all its limit fields have the same law. Properties of the lattice fields that
hold exactly at every stage of the scheme and are closed under weak limits pass to the limit field:
linearity in the test function, invariance under the symmetries of the lattice, and invariance under
the spin flip when the single-site measures are even. Second moments can only decrease in the limit.

## Main results

* `ReachabilityScheme.Converges.exists_hasLimitField`: a convergent scheme has a limit field on
  `ℝ^{C_c(ℝ^d)}`. Limit fields of the same scheme are identically distributed
  (`HasLimitField.identDistrib`).
* `IsReachableField.identDistrib_neg`: if every measure of the class `C` is even, a field `T`
  reachable from `C` has the same law as `-T`, and its odd moments vanish
  (`IsReachableField.integral_prod_pow_eq_zero`). For a limit field of a scheme it is enough that
  the measures of the scheme are even (`HasLimitField.identDistrib_neg`,
  `HasLimitField.integral_prod_pow_eq_zero`).
* `IsReachableField.identDistrib_comp_linearIsometryEquiv`: for a linear isometry `g` of `ℝ^d` that
  maps `ℤ^d` into itself, `(T_{f ∘ g})_f` has the same law as `(T_f)_f`. These isometries are the
  signed permutations of the coordinates.
* `ReachabilityScheme.HasLimitField.lintegral_sq_le`: the second moment of `T_f` is at most the
  double lower limit of the second moments of the rescaled fields. In particular a uniform bound for
  these passes to the limit field (`HasLimitField.integral_sq_le`).

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Definition 1.1, footnote 2, and the paragraph after
  Definition 1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped CompactlySupported ENNReal

namespace TauCeti.LatticeFieldTheory

variable {d : ℕ} {C : Set (Measure ℝ)} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {T : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω → ℝ} {P : Measure Ω}
  {T' : C_c(EuclideanSpace ℝ (Fin d), ℝ) → Ω' → ℝ} {P' : Measure Ω'}

namespace ReachabilityScheme

variable {S : ReachabilityScheme d C}

/-! ### Existence and uniqueness of the limit field -/

/-- **Existence of reachable fields.** A convergent reachability scheme has a limit field: there is
a probability measure on `ℝ^{C_c(ℝ^d)}` under which the coordinates form a linear random field whose
finite-dimensional laws are the double limits of the scheme. -/
theorem Converges.exists_hasLimitField (hS : S.Converges) :
    ∃ μ : Measure (C_c(EuclideanSpace ℝ (Fin d), ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ S.HasLimitField (fun f ω ↦ ω f) μ := by
  choose ν hν using converges_iff.mp hS
  -- The limit laws are consistent, because restriction commutes with weak limits.
  have hproj : IsProjectiveMeasureFamily (α := fun _ : C_c(EuclideanSpace ℝ (Fin d), ℝ) ↦ ℝ)
      fun F ↦ (ν F : Measure (F → ℝ)) := fun F F' hF ↦
    congrArg ((↑) : ProbabilityMeasure (F' → ℝ) → Measure (F' → ℝ)) <|
      (hν F').unique ((hν F).comp fun f : F' ↦ (⟨f.val, hF f.property⟩ : F))
  -- They are carried by the linear relations, which are closed and hold at every stage.
  have hlin (F : Finset C_c(EuclideanSpace ℝ (Fin d), ℝ)) (f g h : F) (a b : ℝ)
      (hh : (h : C_c(EuclideanSpace ℝ (Fin d), ℝ)) = a • (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) +
        b • (g : C_c(EuclideanSpace ℝ (Fin d), ℝ))) :
      ∀ᵐ v ∂(ν F : Measure (F → ℝ)), v h = a * v f + b * v g := by
    refine (hν F).ae_mem_of_isClosed (K := {v | v h = a * v f + b * v g})
      (isClosed_eq (by fun_prop) (by fun_prop)) fun n k ↦ ae_of_all _ fun ω ↦ ?_
    simp [hh]
  obtain ⟨μ, hμ, hfield, hlaw⟩ := exists_isLinearRandomField_eval _ hproj hlin
  exact ⟨μ, hμ, hfield, fun F ↦ ⟨ν F, hν F, hlaw F⟩⟩

/-- A reachability scheme converges exactly when it has a limit field. -/
theorem converges_iff_exists_hasLimitField :
    S.Converges ↔ ∃ μ : Measure (C_c(EuclideanSpace ℝ (Fin d), ℝ) → ℝ),
      S.HasLimitField (fun f ω ↦ ω f) μ :=
  ⟨fun hS ↦ hS.exists_hasLimitField.imp fun _ h ↦ h.2, fun ⟨_, h⟩ ↦ h.converges⟩

/-- **Uniqueness of the limit field.** Two limit fields of the same reachability scheme, possibly
over different probability spaces, have the same law. -/
theorem HasLimitField.identDistrib (h : S.HasLimitField T P) (h' : S.HasLimitField T' P') :
    IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P' := by
  have := h.isProbabilityMeasure
  refine (identDistrib_iff_forall_finset_map_restrict_eq
    h.isLinearRandomField.measurable_pi.aemeasurable
    h'.isLinearRandomField.measurable_pi.aemeasurable).mpr fun F ↦ ?_
  obtain ⟨ν, hν, hP⟩ := h.exists_hasLimitLaw_finset F
  exact hP.trans (h'.map_eq hν).symm

/-! ### Symmetries at the stages of a scheme -/

/-- When the single-site measures are even, the joint law of the rescaled fields is invariant under
negation. -/
theorem fieldLaw_map_neg (n k : ℕ) (hρ : (S.ρ n).IsNegInvariant) {ι : Type*}
    (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (S.fieldLaw n k f).map (fun v ↦ -v) = S.fieldLaw n k f := by
  have := S.isProbabilityMeasure_ρ n
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [toMeasure_map_fieldLaw _ _ _ _ measurable_neg, toMeasure_fieldLaw]
  conv_rhs => rw [← Measure.map_neg_eq_self (S.gibbs n k),
    Measure.map_map (S.measurable_field_pi n k f) measurable_neg]
  congr 1
  funext ω i
  simp

/-- The joint law of the rescaled fields is invariant under the linear isometries of `ℝ^d` that map
`ℤ^d` into itself, acting on the test functions. -/
theorem fieldLaw_comp_linearIsometryEquiv (n k : ℕ)
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hg : ∀ x : Fin d → ℤ, ∃ y : Fin d → ℤ, g (latticePoint x) = latticePoint y) {ι : Type*}
    (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    S.fieldLaw n k (fun i ↦ (f i).comp g.toHomeomorph.toCocompactMap) = S.fieldLaw n k f := by
  obtain ⟨σ, ε, hσ⟩ := g.toLinearIsometry.exists_perm_units_of_forall_latticePoint hg
  -- The signed permutation of the sites by which the isometry acts on configurations.
  let e : Equiv.Perm (Fin d → ℤ) :=
    { toFun := fun x i ↦ ε (σ.symm i) * x (σ.symm i)
      invFun := fun x i ↦ ε i * x (σ i)
      left_inv := fun x ↦ by ext i; simp [← mul_assoc, ← Units.val_mul]
      right_inv := fun x ↦ by ext i; simp [← mul_assoc, ← Units.val_mul] }
  have habs (z : Fin d → ℤ) (i : Fin d) : |(ε (σ.symm i) : ℤ) * z (σ.symm i)| =
      |z (σ.symm i)| := by
    rw [abs_mul, Int.abs_eq_natAbs (ε _ : ℤ), Int.units_natAbs, Nat.cast_one, one_mul]
  have hbox (x : Fin d → ℤ) : e x ∈ Finset.Icc (-(S.R n k : Fin d → ℤ)) (S.R n k) ↔
      x ∈ Finset.Icc (-(S.R n k : Fin d → ℤ)) (S.R n k) := by
    simp only [Finset.mem_Icc_neg_iff_forall_abs_le, Pi.natCast_apply, e, Equiv.coe_fn_mk, habs]
    exact σ.symm.forall_congr_right (q := fun i ↦ |x i| ≤ S.R n k)
  have hadj (x y : Fin d → ℤ) : (latticeGraph d).Adj (e x) (e y) ↔ (latticeGraph d).Adj x y := by
    simp only [latticeGraph_adj, e, Equiv.coe_fn_mk, ← mul_sub]
    simp only [habs fun j ↦ x j - y j]
    rw [Equiv.sum_comp σ.symm fun i ↦ |x i - y i|]
  have hfield (i : ι) (ω : (Fin d → ℤ) → ℝ) :
      S.field n k ((f i).comp g.toHomeomorph.toCocompactMap) ω = S.field n k (f i) (ω ∘ e) := by
    have hcomp : ⇑((f i).comp g.toHomeomorph.toCocompactMap) =
        fun y ↦ f i (WithLp.toLp 2 fun j ↦ ((ε j : ℤ) : ℝ) * y (σ j)) :=
      funext fun y ↦ congrArg (f i) (by ext j; exact hσ y j)
    rw [hcomp]
    exact rescaledField_comp_signedPerm _ _ _ (f i) ω σ ε
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hmp : MeasurePreserving (fun ω : (Fin d → ℤ) → ℝ ↦ ω ∘ e) (S.gibbs n k) (S.gibbs n k) :=
    measurePreserving_comp_perm_finiteVolumeGibbs e (fun x _ y _ _ ↦ by
      simp only [Pi.smul_apply, nearestNeighborCoupling_mk, hadj]) hbox
  rw [toMeasure_fieldLaw, toMeasure_fieldLaw]
  conv_rhs => rw [← hmp.map_eq, Measure.map_map (S.measurable_field_pi n k f) hmp.measurable]
  congr 1
  funext ω i
  exact hfield i ω

namespace HasLimitField

/-! ### Symmetries of limit fields -/

/-- If the single-site measures of a scheme are even, a limit field `T` has the same law as `-T`. -/
theorem identDistrib_neg (h : S.HasLimitField T P) (hρ : ∀ n, (S.ρ n).IsNegInvariant) :
    IdentDistrib (fun ω f ↦ -T f ω) (fun ω f ↦ T f ω) P P := by
  have := h.isProbabilityMeasure
  have hT := h.isLinearRandomField.measurable
  refine HasLimitField.identDistrib (S := S) ⟨h.isLinearRandomField.neg, fun F ↦ ?_⟩ h
  obtain ⟨ν, hν, hP⟩ := h.exists_hasLimitLaw_finset F
  refine ⟨_, hν.map continuous_neg fun n k ↦ (fieldLaw_map_neg n k (hρ n) _).symm, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, ← hP, Measure.map_map measurable_neg (by fun_prop)]
  rfl

/-- If the single-site measures of a scheme are even, the moments of odd total degree of a limit
field vanish. For a moment that does not exist, this is the convention that the integral of a
function that is not integrable is `0`. -/
theorem integral_prod_pow_eq_zero (h : S.HasLimitField T P) (hρ : ∀ n, (S.ρ n).IsNegInvariant)
    {ι : Type*} [Fintype ι] (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) {A : ι → ℕ}
    (hA : Odd (∑ i, A i)) : ∫ ω, ∏ i, T (f i) ω ^ A i ∂P = 0 := by
  have hT := h.isLinearRandomField.measurable
  -- The joint law of the values `T (f i)` is invariant under negation.
  have hneg : (P.map fun ω i ↦ T (f i) ω).IsNegInvariant := by
    constructor
    rw [Measure.neg_def, Measure.map_map measurable_neg (by fun_prop)]
    exact ((h.identDistrib_neg hρ).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i))).map_eq
  rw [← integral_map (φ := fun ω i ↦ T (f i) ω) (f := fun v ↦ ∏ i, v i ^ A i) (by fun_prop)
    (by fun_prop : Measurable fun v : ι → ℝ ↦ ∏ i, v i ^ A i).aestronglyMeasurable]
  refine integral_eq_zero_of_odd (ae_of_all _ fun v ↦ ?_)
  simp_rw [Pi.neg_apply, neg_pow (v _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hA.neg_one_pow, neg_one_mul]

/-- Limit fields are invariant in law under the linear isometries of `ℝ^d` that map `ℤ^d` into
itself, acting on the test functions. -/
theorem identDistrib_comp_linearIsometryEquiv (h : S.HasLimitField T P)
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hg : ∀ x : Fin d → ℤ, ∃ y : Fin d → ℤ, g (latticePoint x) = latticePoint y) :
    IdentDistrib (fun ω f ↦ T (f.comp g.toHomeomorph.toCocompactMap) ω) (fun ω f ↦ T f ω) P P := by
  have := h.isProbabilityMeasure
  refine HasLimitField.identDistrib (S := S)
    ⟨h.isLinearRandomField.comp_cocompactMap _, fun F ↦ ?_⟩ h
  refine ⟨_, (h.hasLimitLaw fun f : F ↦ f.val.comp g.toHomeomorph.toCocompactMap).congr fun n k ↦
    (fieldLaw_comp_linearIsometryEquiv n k g hg _).symm, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]

/-! ### Second moments -/

/-- **Second moments.** The second moment of a value of a limit field is at most the double lower
limit of the second moments of the rescaled lattice fields. -/
theorem lintegral_sq_le (h : S.HasLimitField T P) (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (T f ω ^ 2) ∂P ≤ liminf (fun n ↦ liminf (fun k ↦
      ∫⁻ ω, ENNReal.ofReal (S.field n k f ω ^ 2) ∂S.gibbs n k) atTop) atTop := by
  have := h.isProbabilityMeasure
  have hT := h.isLinearRandomField.measurable
  have hle := (h.hasLimitLaw fun _ : Unit ↦ f).lintegral_le_liminf_liminf
    (g := fun v ↦ v () ^ 2) (by fun_prop) fun v ↦ sq_nonneg _
  rwa [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    lintegral_map (by fun_prop) (by fun_prop)] at hle

/-- A bound of the second moments of the rescaled lattice fields along a scheme gives an upper bound
of the second moment of the limit field, in the extended nonnegative reals. -/
private theorem lintegral_sq_le_ofReal (h : S.HasLimitField T P)
    {f : C_c(EuclideanSpace ℝ (Fin d), ℝ)} {c : ℝ}
    (hc : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∫ ω, S.field n k f ω ^ 2 ∂S.gibbs n k ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (T f ω ^ 2) ∂P ≤ ENNReal.ofReal c := by
  refine (h.lintegral_sq_le f).trans ?_
  refine liminf_le_of_frequently_le' (hc.mono fun n hn ↦ ?_).frequently
  refine liminf_le_of_frequently_le' (hn.mono fun k hk ↦ ?_).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal (S.memLp_two_field n k f).integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hk

/-- If the second moments of the rescaled lattice fields `T_f` stay bounded along a scheme, the
value of a limit field at `f` is square integrable. -/
theorem memLp_two (h : S.HasLimitField T P) {f : C_c(EuclideanSpace ℝ (Fin d), ℝ)} {c : ℝ}
    (hc : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∫ ω, S.field n k f ω ^ 2 ∂S.gibbs n k ≤ c) :
    MemLp (T f) 2 P := by
  have hT := h.isLinearRandomField.measurable f
  refine (memLp_two_iff_integrable_sq hT.aestronglyMeasurable).mpr
    ⟨(hT.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (h.lintegral_sq_le_ofReal hc).trans_lt ENNReal.ofReal_lt_top

/-- An eventual bound of the second moments of the rescaled lattice fields `T_f` along a scheme
bounds the second moment of the limit field at `f`. -/
theorem integral_sq_le (h : S.HasLimitField T P) {f : C_c(EuclideanSpace ℝ (Fin d), ℝ)} {c : ℝ}
    (hc : ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∫ ω, S.field n k f ω ^ 2 ∂S.gibbs n k ≤ c) :
    ∫ ω, T f ω ^ 2 ∂P ≤ c := by
  obtain ⟨n, hn⟩ := hc.exists
  obtain ⟨k, hk⟩ := hn.exists
  have hc0 : 0 ≤ c := (integral_nonneg fun _ ↦ sq_nonneg _).trans hk
  rw [← ENNReal.ofReal_le_ofReal_iff hc0, ofReal_integral_eq_lintegral_ofReal
    (h.memLp_two hc).integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact h.lintegral_sq_le_ofReal hc

end HasLimitField

end ReachabilityScheme

/-! ### Reachable fields -/

namespace IsReachableField

/-- **Evenness.** If every measure of the class `C` is even, a field `T` reachable from `C` has the
same law as `-T`. -/
theorem identDistrib_neg (h : IsReachableField C T P) (hC : ∀ ρ ∈ C, ρ.IsNegInvariant) :
    IdentDistrib (fun ω f ↦ -T f ω) (fun ω f ↦ T f ω) P P :=
  let ⟨S, hS⟩ := isReachableField_iff.mp h
  hS.identDistrib_neg fun n ↦ hC _ (S.mem n)

/-- If every measure of the class `C` is even, the moments of odd total degree of a field reachable
from `C` vanish. For a moment that does not exist, this is the convention that the integral of a
function that is not integrable is `0`. -/
theorem integral_prod_pow_eq_zero (h : IsReachableField C T P)
    (hC : ∀ ρ ∈ C, ρ.IsNegInvariant) {ι : Type*} [Fintype ι]
    (f : ι → C_c(EuclideanSpace ℝ (Fin d), ℝ)) {A : ι → ℕ} (hA : Odd (∑ i, A i)) :
    ∫ ω, ∏ i, T (f i) ω ^ A i ∂P = 0 :=
  let ⟨S, hS⟩ := isReachableField_iff.mp h
  hS.integral_prod_pow_eq_zero (fun n ↦ hC _ (S.mem n)) f hA

/-- **Invariance under the symmetries of the lattice.** For a linear isometry `g` of `ℝ^d` that maps
`ℤ^d` into itself, that is, a signed permutation of the coordinates, and a reachable field `T`,
the field `f ↦ T_{f ∘ g}` has the same law as `T`. -/
theorem identDistrib_comp_linearIsometryEquiv (h : IsReachableField C T P)
    (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hg : ∀ x : Fin d → ℤ, ∃ y : Fin d → ℤ, g (latticePoint x) = latticePoint y) :
    IdentDistrib (fun ω f ↦ T (f.comp g.toHomeomorph.toCocompactMap) ω) (fun ω f ↦ T f ω) P P :=
  let ⟨_, hS⟩ := isReachableField_iff.mp h
  hS.identDistrib_comp_linearIsometryEquiv g hg

end IsReachableField

end TauCeti.LatticeFieldTheory
