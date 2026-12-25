/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.KMS.StateSpace
public import TauCeti.Analysis.CStarAlgebra.GNS.RadonNikodym
public import TauCeti.Analysis.CStarAlgebra.GNS.VonNeumannAlgebra
public import TauCeti.Analysis.CStarAlgebra.State.Tracial
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.RadonNikodym
import TauCeti.Analysis.CStarAlgebra.Action.GaussianSmearing
import TauCeti.Analysis.CStarAlgebra.Action.KMS.Dense
import TauCeti.Analysis.CStarAlgebra.Action.KMS.Separating
import TauCeti.Analysis.CStarAlgebra.Action.KMS.TomitaCommutation
import TauCeti.Analysis.CStarAlgebra.OrderUnit
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Extreme KMS states and factor states

Let `α` be a point-norm continuous real action on a unital C⋆-algebra `A`, let `β : ℝ`, and let
`ω` be a β-KMS state of `α` with GNS representation `π_ω` and GNS von Neumann algebra
`M = ω.toPositiveLinearMap.gnsVonNeumannAlgebra`, whose centre is `Z = M ⊓ M.commutant`.

This file proves Bratteli–Robinson's characterization of the extreme points of `α.kmsStates β` in
the weak-* dual: `ω` is extreme if and only if `M` is a factor (`M.IsFactor`), i.e., `1 ≠ 0` and
`Z = ℂ · 1` (for every `β : ℝ`, including `β = 0`). Central operators produce KMS vector
functionals via the separating KMS identity on `M`; conversely, Tomita commutation
(`TomitaCommutation`) forces the GNS Radon–Nikodym operator of any dominated β-KMS functional to lie
in `Z`.

## Main statements

* `TauCeti.CStarAction.IsKMSState.gnsVectorFunctional_mul_entireExtension_mul_I`: vector functionals
  of central operators satisfy the analytic β-KMS identity.
* `TauCeti.CStarAction.IsKMSState.gnsRadonNikodym_mem_inf_commutant`: the GNS Radon–Nikodym
  operator of a dominated β-KMS functional lies in `M ⊓ M.commutant`.
* `TauCeti.CStarAction.mem_extremePoints_kmsStates_iff`: a β-KMS state is an extreme point of
  `α.kmsStates β` if and only if its GNS von Neumann algebra `M` is a factor.
* `TauCeti.mem_extremePoints_tracialStates_iff`: the case of the trivial action, for tracial
  states; in particular a unique tracial state has a factor GNS von Neumann algebra
  (`TauCeti.isFactor_gnsVonNeumannAlgebra_of_forall_eq`).

## References

* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
  second edition, Theorem 5.3.30.
-/

public section

noncomputable section

open Complex ContinuousLinearMap PositiveLinearMap Set
open scoped ComplexOrder ComplexStarModule CStarAlgebra InnerProductSpace NNReal Pointwise

namespace TauCeti.CStarAction

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {α : CStarAction (Multiplicative ℝ) A} {β : ℝ} {ω : A →P[ℂ] ℂ}

/-- **Central operators preserve the analytic KMS identity.** For a β-KMS state `ω` and an
operator `z` in the centre `M_ω ⊓ M_ω'`, the vector functional `a ↦ ⟪Ω, z π_ω(a) Ω⟫`
satisfies `φ (a α_{iβ}(b)) = φ (b a)` for every `a : A` and entire analytic `b : A`. -/
theorem IsKMSState.gnsVectorFunctional_mul_entireExtension_mul_I (hω : α.IsKMSState β ω)
    {z : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hz : z ∈ ω.toPositiveLinearMap.gnsVonNeumannAlgebra ⊓
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.commutant)
    (a : A) {b : A} (hb : α.IsEntireAnalytic b) :
    ω.toPositiveLinearMap.gnsVectorFunctional z (a * α.entireExtension b (β * I)) =
      ω.toPositiveLinearMap.gnsVectorFunctional z (b * a) := by
  let f := ω.toPositiveLinearMap; let π := f.gnsNonUnitalStarAlgHom
  obtain ⟨hzM, hzM'⟩ := VonNeumannAlgebra.mem_inf.mp hz
  have hz_comm : z ∈ Set.centralizer (Set.range π) :=
    f.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hzM'
  have hz_adj : z ∈ VonNeumannAlgebra.adjoin (Set.range f.gnsStarAlgHom) := by
    rwa [← gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom]
  calc f.gnsVectorFunctional z (a * α.entireExtension b (β * I))
      = f.gnsVectorFunctional z (star (star a) * α.entireExtension b (β * I)) := by rw [star_star]
    _ = ⟪(f.toPreGNS (star a) : f.GNS),
          z (f.toPreGNS (α.entireExtension b (β * I)) : f.GNS)⟫_ℂ := by
        rw [gnsVectorFunctional_star_mul f hz_comm, toGNS_apply, toGNS_apply]
    _ = ⟪(f.toPreGNS (star a * star b) : f.GNS), z (f.toPreGNS 1 : f.GNS)⟫_ℂ :=
        hω.inner_apply_toPreGNS_entireExtension_mul_I hz_adj (star a) hb
    _ = ⟪f.toGNS (star (b * a)), z (f.toGNS 1)⟫_ℂ := by
        rw [star_mul, ← toGNS_apply, ← toGNS_apply]
    _ = f.gnsVectorFunctional z (b * a) := by
        rw [← gnsVectorFunctional_star_mul f hz_comm (star (b * a)) 1, star_star, mul_one]

/-- If `T := f.gnsRadonNikodym φ` satisfies `B := J₀ T J₀ ∈ M_ω` and `B Ω = T Ω`, then `B`
commutes with `π_ω(α_{iβ}(b))` for every entire analytic `b`. -/
private theorem comm_entireExtension_mul_I_of_gnsRadonNikodym (hω : α.IsKMSState β ω)
    {φ : A →ₚ[ℂ] ℂ} {C : ℝ} (hφ : ∀ a, 0 ≤ a → φ a ≤ (C : ℂ) * ω a)
    (hkms : ∀ a, α.IsEntireAnalytic a → ∀ b, α.IsEntireAnalytic b →
      φ (a * α.entireExtension b (β * I)) = φ (b * a))
    (hB_vN : hω.modularConjugation.conjOperator (ω.toPositiveLinearMap.gnsRadonNikodym φ) ∈
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra)
    (hBΩ : hω.modularConjugation.conjOperator (ω.toPositiveLinearMap.gnsRadonNikodym φ)
        ω.toPositiveLinearMap.gnsVector =
      ω.toPositiveLinearMap.gnsRadonNikodym φ ω.toPositiveLinearMap.gnsVector)
    {b : A} (hb : α.IsEntireAnalytic b) :
    hω.modularConjugation.conjOperator (ω.toPositiveLinearMap.gnsRadonNikodym φ) *
        ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom (α.entireExtension b (β * I)) =
      ω.toPositiveLinearMap.gnsNonUnitalStarAlgHom (α.entireExtension b (β * I)) *
        hω.modularConjugation.conjOperator (ω.toPositiveLinearMap.gnsRadonNikodym φ) := by
  let f := ω.toPositiveLinearMap; let π := f.gnsNonUnitalStarAlgHom
  let T := f.gnsRadonNikodym φ; let B := hω.modularConjugation.conjOperator T
  let c := α.entireExtension b (β * I)
  have hT_comm : T ∈ Set.centralizer (Set.range π) := gnsRadonNikodym_mem_centralizer hφ
  have hB_adj : B ∈ VonNeumannAlgebra.adjoin (Set.range f.gnsStarAlgHom) := by
    rwa [← gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom]
  have hc_adj : π c ∈ VonNeumannAlgebra.adjoin (Set.range f.gnsStarAlgHom) := by
    rw [← gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom]
    exact f.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra c
  suffices hkill : (B * π c - π c * B) (f.toPreGNS 1) = 0 from sub_eq_zero.mp
    (hω.eq_zero_of_apply_toPreGNS_one_eq_zero (sub_mem (mul_mem hB_adj hc_adj)
      (mul_mem hc_adj hB_adj)) hkill)
  rw [sub_apply, sub_eq_zero]
  refine (denseRange_toGNS_entireAnalytic α f).eq_of_inner_right ℂ fun a => ?_
  have ha := mem_entireAnalytic.mp a.property
  calc ⟪f.toGNS (a : A), (B * π c) (f.toPreGNS 1)⟫_ℂ
      = ⟪(f.toPreGNS (a : A) : f.GNS), B (f.toPreGNS c)⟫_ℂ := by
        rw [mul_apply_eq_comp, ← f.gnsVector_def, f.gnsNonUnitalStarAlgHom_apply_gnsVector,
          f.toGNS_apply]
    _ = ⟪(f.toPreGNS ((a : A) * star b) : f.GNS), B (f.toPreGNS 1)⟫_ℂ :=
        hω.inner_apply_toPreGNS_entireExtension_mul_I hB_adj (a : A) hb
    _ = φ (b * star (a : A)) := by
        rw [← gnsVector_def, hBΩ, gnsVector_def, ← toGNS_apply, ← toGNS_apply,
          inner_gnsRadonNikodym_toGNS hφ]; simp [star_mul]
    _ = φ (star (a : A) * c) := (hkms (star (a : A)) ha.star b hb).symm
    _ = ⟪f.toGNS (a : A), (T * π c) f.gnsVector⟫_ℂ := by
        rw [mul_apply_eq_comp, f.gnsNonUnitalStarAlgHom_apply_gnsVector, ← f.toGNS_apply,
          inner_gnsRadonNikodym_toGNS hφ]
    _ = ⟪f.toGNS (a : A), (π c * B) (f.toPreGNS 1)⟫_ℂ := by
        rw [← hT_comm _ ⟨c, rfl⟩, mul_apply_eq_comp, mul_apply_eq_comp, ← gnsVector_def, hBΩ]

/-- **Dominated KMS functionals have central Radon–Nikodym operators.** If `ω` is a β-KMS state
and `φ` is a positive linear functional dominated by a scalar multiple of `ω` that satisfies the
analytic β-KMS identity, then its GNS Radon–Nikodym operator lies in the centre `M_ω ⊓ M_ω'`. -/
theorem IsKMSState.gnsRadonNikodym_mem_inf_commutant (hω : α.IsKMSState β ω) {φ : A →ₚ[ℂ] ℂ}
    {C : ℝ} (hφ : ∀ a, 0 ≤ a → φ a ≤ (C : ℂ) * ω a)
    (hkms : ∀ a, α.IsEntireAnalytic a → ∀ b, α.IsEntireAnalytic b →
      φ (a * α.entireExtension b (β * I)) = φ (b * a)) :
    ω.toPositiveLinearMap.gnsRadonNikodym φ ∈
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra ⊓
        ω.toPositiveLinearMap.gnsVonNeumannAlgebra.commutant := by
  let f := ω.toPositiveLinearMap; let π := f.gnsNonUnitalStarAlgHom; let T := f.gnsRadonNikodym φ
  have hT_comm : T ∈ f.gnsVonNeumannAlgebra.commutant :=
    f.mem_gnsVonNeumannAlgebra_commutant_iff.mpr fun a =>
      gnsRadonNikodym_mem_centralizer (f := f) hφ (π a) ⟨a, rfl⟩
  have hT_sa : IsSelfAdjoint T := f.isSelfAdjoint_gnsRadonNikodym φ
  -- 1. Show `J₀ T Ω = T Ω`.
  have hJTΩ : hω.modularConjugation (T f.gnsVector) = T f.gnsVector := by
    rcases eq_or_ne β 0 with rfl | hβ
    · rw [hω.modularConjugation_apply_gnsVector_of_zero hT_comm, hT_sa.star_eq]
    · have hinv_ω : ∀ s a, f (α s a) = f a := fun s a => hω.apply_action hβ s a
      have hUcomm (s : Multiplicative ℝ) :=
        (α.gnsImplementingGroup_commute_gnsRadonNikodym hinv_ω hφ
          (apply_action_of_analytic_kms hβ hkms) s).eq
      rw [hω.modularConjugation_apply_gnsVector_of_commute hβ hT_comm hUcomm, hT_sa.star_eq]
  -- 2. Set `B := J₀ T J₀ ∈ M_ω`, which satisfies `B Ω = T Ω`.
  let B := hω.modularConjugation.conjOperator T
  have hB_vN : B ∈ f.gnsVonNeumannAlgebra :=
    hω.conjOperator_modularConjugation_mem_gnsVonNeumannAlgebra hT_comm
  have hBΩ : B f.gnsVector = T f.gnsVector := by
    simp [B, f, LinearIsometryEquiv.conjOperator_apply, hω.modularConjugation_symm, hJTΩ]
  -- 3. Show `B` commutes with `π(A)`.
  have hB_comm : B ∈ f.gnsVonNeumannAlgebra.commutant := by
    refine f.mem_gnsVonNeumannAlgebra_commutant_iff.mpr fun a => ?_
    refine congrFun (Continuous.ext_on α.dense_entireAnalytic
      ((map_continuous π).mul continuous_const) (continuous_const.mul (map_continuous π))
      fun c hc => ?_) a
    simpa [entireExtension_entireExtension, (mem_entireAnalytic.mp hc).entireExtension_apply_zero]
      using (comm_entireExtension_mul_I_of_gnsRadonNikodym hω hφ hkms hB_vN hBΩ
        (isEntireAnalytic_entireExtension α c (-(β * I)))).symm
  -- 4. Conclude `B = T` using cyclicity of `Ω`, hence `T ∈ M_ω ⊓ M_ω'`.
  have hBT : B = T := f.eq_of_apply_gnsVector_eq
    (f.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hB_comm)
    (f.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hT_comm) hBΩ
  exact VonNeumannAlgebra.mem_inf.mpr ⟨by simpa only [f, T, ← hBT] using hB_vN, hT_comm⟩

/-- Normalizing the vector functional of a positive commutant operator yields a positive
continuous linear functional. -/
private def kmsStateOfCentralPositive {f : A →ₚ[ℂ] ℂ} {y : f.GNS →L[ℂ] f.GNS}
    (hy : y ∈ f.gnsVonNeumannAlgebra.commutant) (hy_pos : y.IsPositive) : A →P[ℂ] ℂ :=
  (f.gnsVectorPositiveFunctional
    (f.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hy)
    hy_pos).normalize

@[simp]
private theorem kmsStateOfCentralPositive_apply {f : A →ₚ[ℂ] ℂ} {y : f.GNS →L[ℂ] f.GNS}
    (hy : y ∈ f.gnsVonNeumannAlgebra.commutant) (hy_pos : y.IsPositive)
    {t : ℝ} (hyΩ : ⟪f.gnsVector, y f.gnsVector⟫_ℂ = (t : ℂ)) (a : A) :
    kmsStateOfCentralPositive hy hy_pos a = ((t⁻¹ : ℝ) : ℂ) * f.gnsVectorFunctional y a := by
  rw [kmsStateOfCentralPositive, PositiveContinuousLinearMap.normalize_apply,
    f.opNorm_gnsVectorPositiveFunctional, hyΩ, Complex.ofReal_re,
    gnsVectorPositiveFunctional_apply]

private theorem isKMSState_kmsStateOfCentralPositive (hω : α.IsKMSState β ω)
    {y : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hyZ : y ∈ ω.toPositiveLinearMap.gnsVonNeumannAlgebra ⊓
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.commutant)
    (hy_pos : y.IsPositive) {t : ℝ} (ht_pos : 0 < t)
    (hyΩ : ⟪ω.toPositiveLinearMap.gnsVector, y ω.toPositiveLinearMap.gnsVector⟫_ℂ = t) :
    α.IsKMSState β
      (kmsStateOfCentralPositive (VonNeumannAlgebra.mem_inf.mp hyZ).2 hy_pos) := by
  have hy_comm := (VonNeumannAlgebra.mem_inf.mp hyZ).2
  have hnorm : ‖(ω.toPositiveLinearMap.gnsVectorPositiveFunctional
      (ω.toPositiveLinearMap.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hy_comm)
      hy_pos : A →L[ℂ] ℂ)‖ = t := by
    rw [ω.toPositiveLinearMap.opNorm_gnsVectorPositiveFunctional, hyΩ, Complex.ofReal_re]
  have hψ_ne : ((ω.toPositiveLinearMap.gnsVectorPositiveFunctional
      (ω.toPositiveLinearMap.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp hy_comm)
      hy_pos : A →P[ℂ] ℂ) : A →L[ℂ] ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm ▸ ht_pos.ne')
  refine isKMSState_iff_forall_isEntireAnalytic.mpr
    ⟨PositiveContinuousLinearMap.opNorm_normalize _ hψ_ne, fun x _ z hz => ?_⟩
  simp only [kmsStateOfCentralPositive_apply _ _ hyΩ,
    hω.gnsVectorFunctional_mul_entireExtension_mul_I hyZ x hz]

/-- The canonical GNS vector of a KMS state has norm one. -/
private theorem IsKMSState.norm_gnsVector (hω : α.IsKMSState β ω) :
    ‖ω.toPositiveLinearMap.gnsVector‖ = 1 :=
  ω.toPositiveLinearMap.norm_gnsVector (by
    simpa using (PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ω).symm.trans
      (by rw [hω.norm_eq_one, Complex.ofReal_one]))

/-- A central operator bounded between `(1 / 4) • 1` and `(3 / 4) • 1` for an extreme β-KMS state
is a scalar multiple of the identity. -/
private theorem eq_smul_one_of_mem_extremePoints_of_bounds (hω : α.IsKMSState β ω)
    (hext : StrongDual.toWeakDual (ω : A →L[ℂ] ℂ) ∈ Set.extremePoints ℝ (α.kmsStates β))
    {y : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hyZ : y ∈ ω.toPositiveLinearMap.gnsVonNeumannAlgebra ⊓
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.commutant)
    (hy_lo : ((1 / 4 : ℝ) : ℂ) • (1 : _ →L[ℂ] _) ≤ y)
    (hy_hi : y ≤ ((3 / 4 : ℝ) : ℂ) • (1 : _ →L[ℂ] _)) :
    ∃ t : ℝ, y = (t : ℂ) • (1 : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS) := by
  -- Express `ω = t ω₁ + (1 - t) ω₂` as a proper convex combination of the KMS vector states of
  -- `y` and `1 - y`; extremality forces `ω₁ = ω`, hence `y = t • 1` by uniqueness on the commutant.
  let f := ω.toPositiveLinearMap
  let Z : VonNeumannAlgebra f.GNS := f.gnsVonNeumannAlgebra ⊓ f.gnsVonNeumannAlgebra.commutant
  have h1yZ : (1 : f.GNS →L[ℂ] f.GNS) - y ∈ Z := sub_mem (one_mem Z) hyZ
  have hy_pos : y.IsPositive :=
    ContinuousLinearMap.IsPositive.of_smul_one_le (c := 1 / 4) (by norm_num) hy_lo
  have h1y_pos : (1 - y).IsPositive :=
    ContinuousLinearMap.IsPositive.one_sub_of_le_smul_one (b := 3 / 4) (by norm_num) hy_hi
  have hΩ_norm : ‖f.gnsVector‖ = 1 := hω.norm_gnsVector
  set t : ℝ := (⟪y f.gnsVector, f.gnsVector⟫_ℂ).re
  have ht_bounds : (1 / 4 : ℝ) ≤ t ∧ t ≤ 3 / 4 := by
    have hlo := ContinuousLinearMap.mul_norm_sq_le_re_inner_of_smul_one_le hy_lo f.gnsVector
    have hhi := ContinuousLinearMap.re_inner_le_mul_norm_sq_of_le_smul_one hy_hi f.gnsVector
    rw [hΩ_norm, one_pow, mul_one, RCLike.re_to_complex] at hlo hhi
    exact ⟨hlo, hhi⟩
  have ht_pos : 0 < t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hyΩ : ⟪f.gnsVector, y f.gnsVector⟫_ℂ = (t : ℂ) := by
    rw [← hy_pos.inner_left_eq_inner_right f.gnsVector f.gnsVector]
    exact Complex.ext rfl (Complex.le_def.mp (hy_pos.inner_nonneg_left f.gnsVector)).2.symm
  have h1yΩ : ⟪f.gnsVector, ((1 : f.GNS →L[ℂ] f.GNS) - y) f.gnsVector⟫_ℂ =
      ((1 - t : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hyΩ, inner_self_eq_norm_sq_to_K, hΩ_norm]
    simp
  have hmul_state {u : f.GNS →L[ℂ] f.GNS} (hu : u ∈ f.gnsVonNeumannAlgebra.commutant)
      (hu_pos : u.IsPositive) {s : ℝ} (huΩ : ⟪f.gnsVector, u f.gnsVector⟫_ℂ = (s : ℂ))
      (hs_pos : 0 < s) (a : A) :
      (s : ℂ) * kmsStateOfCentralPositive hu hu_pos a = f.gnsVectorFunctional u a := by
    rw [kmsStateOfCentralPositive_apply hu hu_pos huΩ, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
  have hseg : StrongDual.toWeakDual (ω : A →L[ℂ] ℂ) ∈
      openSegment ℝ
        (StrongDual.toWeakDual
          (kmsStateOfCentralPositive (VonNeumannAlgebra.mem_inf.mp hyZ).2 hy_pos :
            A →L[ℂ] ℂ))
        (StrongDual.toWeakDual
          (kmsStateOfCentralPositive (VonNeumannAlgebra.mem_inf.mp h1yZ).2 h1y_pos :
            A →L[ℂ] ℂ)) := by
    refine ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, DFunLike.ext _ _ fun a => ?_⟩
    simp only [_root_.add_apply, _root_.smul_apply, StrongDual.toWeakDual_apply,
      PositiveContinuousLinearMap.coe_toContinuousLinearMap, Complex.real_smul,
      hmul_state _ hy_pos hyΩ ht_pos a, hmul_state _ h1y_pos h1yΩ h1t_pos a,
      gnsVectorFunctional_sub, sub_apply, gnsVectorFunctional_one, add_sub_cancel]
    simp [f]
  have hω₁_eq := (mem_extremePoints_iff_left.mp hext).2 _ (toWeakDual_mem_kmsStates_iff.mpr
      (isKMSState_kmsStateOfCentralPositive hω hyZ hy_pos ht_pos hyΩ)) _
    (toWeakDual_mem_kmsStates_iff.mpr
      (isKMSState_kmsStateOfCentralPositive hω h1yZ h1y_pos h1t_pos h1yΩ)) hseg
  refine ⟨t, f.eq_of_gnsVectorFunctional_eq
    (f.mem_gnsVonNeumannAlgebra_commutant_iff_mem_centralizer.mp
      (VonNeumannAlgebra.mem_inf.mp hyZ).2)
    (fun _ _ => by simp) ?_⟩
  ext a
  have heval := congrArg (fun w => (t : ℂ) * w) (DFunLike.congr_fun hω₁_eq a)
  simp only [StrongDual.toWeakDual_apply,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap] at heval
  rw [hmul_state _ hy_pos hyΩ ht_pos a] at heval
  simpa only [gnsVectorFunctional_smul, smul_apply, gnsVectorFunctional_one, smul_eq_mul,
    f, PositiveContinuousLinearMap.coe_toPositiveLinearMap] using heval

/-- Self-adjoint operators in the GNS centre of an extreme β-KMS state are scalar multiples of
the identity. -/
private theorem eq_smul_one_of_mem_extremePoints_of_isSelfAdjoint (hω : α.IsKMSState β ω)
    (hext : StrongDual.toWeakDual (ω : A →L[ℂ] ℂ) ∈ Set.extremePoints ℝ (α.kmsStates β))
    {z : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS}
    (hz : z ∈ ω.toPositiveLinearMap.gnsVonNeumannAlgebra ⊓
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.commutant)
    (hz_sa : IsSelfAdjoint z) :
    ∃ c : ℂ, z = c • (1 : ω.toPositiveLinearMap.GNS →L[ℂ] ω.toPositiveLinearMap.GNS) := by
  let f := ω.toPositiveLinearMap
  let Z : VonNeumannAlgebra f.GNS := f.gnsVonNeumannAlgebra ⊓ f.gnsVonNeumannAlgebra.commutant
  set r : ℝ := 4 * (‖z‖ + 1); have hr : 0 < r := by positivity
  let y : f.GNS →L[ℂ] f.GNS := (2⁻¹ : ℂ) • 1 + ((r⁻¹ : ℝ) : ℂ) • z
  have hyZ : y ∈ Z := add_mem (SMulMemClass.smul_mem _ (one_mem Z)) (SMulMemClass.smul_mem _ hz)
  have hr_norm : |r⁻¹| * ‖z‖ ≤ 1 / 4 := by
    rw [abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    simp only [r]
    linarith [norm_nonneg z]
  have hy_eq : y = algebraMap ℝ (f.GNS →L[ℂ] f.GNS) (1 / 2) + r⁻¹ • z := by
    simp only [y, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hy_lo : ((1 / 4 : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) ≤ y := by
    have h := hz_sa.algebraMap_sub_le_algebraMap_add_smul (1 / 2) hr_norm
    norm_num at h
    simpa only [hy_eq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] using h
  have hy_hi : y ≤ ((3 / 4 : ℝ) : ℂ) • (1 : f.GNS →L[ℂ] f.GNS) := by
    have h := hz_sa.algebraMap_add_smul_le_algebraMap_add (1 / 2) hr_norm
    norm_num at h
    simpa only [hy_eq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] using h
  obtain ⟨t, hy_smul⟩ := eq_smul_one_of_mem_extremePoints_of_bounds hω hext hyZ hy_lo hy_hi
  refine ⟨(r : ℂ) * ((t : ℂ) - 2⁻¹), ?_⟩
  have hrz : ((r⁻¹ : ℝ) : ℂ) • z = ((t : ℂ) - 2⁻¹) • (1 : f.GNS →L[ℂ] f.GNS) := by
    rw [sub_smul]; exact eq_sub_of_add_eq' hy_smul
  simpa [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')] using
    congrArg (fun S : f.GNS →L[ℂ] f.GNS => (r : ℂ) • S) hrz

/-- A β-KMS factor state is an extreme point of `α.kmsStates β`. -/
private theorem mem_extremePoints_kmsStates_of_isFactor (hω : α.IsKMSState β ω)
    (hfactor : ω.toPositiveLinearMap.gnsVonNeumannAlgebra.IsFactor) :
    StrongDual.toWeakDual (ω : A →L[ℂ] ℂ) ∈ Set.extremePoints ℝ (α.kmsStates β) := by
  let f := ω.toPositiveLinearMap
  refine mem_extremePoints_iff_left.mpr ⟨toWeakDual_mem_kmsStates_iff.mpr hω, ?_⟩
  rintro φ₁ hφ₁ φ₂ hφ₂ ⟨s, t, hs, ht, _, hcomb⟩
  obtain ⟨ω₁, hω₁, rfl⟩ := mem_kmsStates_iff.mp hφ₁
  obtain ⟨ω₂, _, rfl⟩ := mem_kmsStates_iff.mp hφ₂
  let φc : A →P[ℂ] ℂ := Real.toNNReal s • ω₁
  let φ : A →ₚ[ℂ] ℂ := φc.toPositiveLinearMap
  have hφ_apply (a : A) : φ a = (s : ℂ) * ω₁ a := by
    simp [φ, φc, NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ hs.le]
  have hcomb_apply (a : A) : (s : ℂ) * ω₁ a + (t : ℂ) * ω₂ a = ω a := by
    simpa only [_root_.add_apply, _root_.smul_apply, StrongDual.toWeakDual_apply,
      PositiveContinuousLinearMap.coe_toContinuousLinearMap, Complex.real_smul] using
      DFunLike.congr_fun hcomb a
  have hdom : ∀ a, 0 ≤ a → φ a ≤ (1 : ℂ) * ω a := fun a ha => by
    rw [one_mul, hφ_apply, ← hcomb_apply a, le_add_iff_nonneg_right]
    exact mul_nonneg (Complex.le_def.mpr ⟨ht.le, by simp⟩) (ω₂.map_nonneg ha)
  have hT_center := VonNeumannAlgebra.mem_inf.mp (hω.gnsRadonNikodym_mem_inf_commutant hdom
    fun a _ b hb => by simp only [hφ_apply, hω₁.apply_mul_entireExtension_mul_I a hb])
  obtain ⟨c, hc⟩ := hfactor.exists_eq_smul_one hT_center.1 hT_center.2
  have hval (a : A) : (s : ℂ) * ω₁ a = c * ω a := by
    simpa [f, hc, gnsVectorFunctional_smul, gnsVectorFunctional_one, hφ_apply] using
      (gnsVectorFunctional_gnsRadonNikodym (f := f) (g := φ) hdom a).symm
  have hcs : c = (s : ℂ) := by
    have h1 := hval 1
    rw [← PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ω₁,
      ← PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one ω,
      hω₁.norm_eq_one, hω.norm_eq_one, Complex.ofReal_one, mul_one, mul_one] at h1; exact h1.symm
  refine DFunLike.ext _ _ fun a => ?_
  simp only [StrongDual.toWeakDual_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') (by rw [hval a, hcs])

/-- **Extreme KMS states are factor states (Bratteli–Robinson 2, Theorem 5.3.30).** For a unital
C⋆-dynamical system `(A, α)` and any real `β` (including `β = 0`), a β-KMS state `ω` is an
extreme point of `α.kmsStates β` in the weak-* dual if and only if its GNS von Neumann algebra
`ω.toPositiveLinearMap.gnsVonNeumannAlgebra` is a factor. -/
theorem mem_extremePoints_kmsStates_iff (α : CStarAction (Multiplicative ℝ) A) (β : ℝ)
    (ω : A →P[ℂ] ℂ) (hω : α.IsKMSState β ω) :
    StrongDual.toWeakDual (ω : A →L[ℂ] ℂ) ∈ Set.extremePoints ℝ (α.kmsStates β) ↔
      ω.toPositiveLinearMap.gnsVonNeumannAlgebra.IsFactor := by
  refine ⟨fun hext => ?_, mem_extremePoints_kmsStates_of_isFactor hω⟩
  rw [VonNeumannAlgebra.isFactor_def]
  refine ⟨fun h10 => ?_, fun z hzM hzM' => ?_⟩
  · let f := ω.toPositiveLinearMap
    have hΩ : ‖f.gnsVector‖ = 1 := hω.norm_gnsVector
    have h0 : f.gnsVector = 0 := by
      simpa using congrArg (fun T : f.GNS →L[ℂ] f.GNS => T f.gnsVector) h10
    rw [h0, norm_zero] at hΩ
    exact one_ne_zero hΩ.symm
  · let f := ω.toPositiveLinearMap
    let Z : VonNeumannAlgebra f.GNS := f.gnsVonNeumannAlgebra ⊓ f.gnsVonNeumannAlgebra.commutant
    have hzZ : z ∈ Z := VonNeumannAlgebra.mem_inf.mpr ⟨hzM, hzM'⟩
    have hxZ : (ℜ z : f.GNS →L[ℂ] f.GNS) ∈ Z := by
      rw [realPart_apply_coe, ← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (add_mem hzZ (star_mem hzZ))
    have hyZ : (ℑ z : f.GNS →L[ℂ] f.GNS) ∈ Z := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
      exact SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _ (sub_mem hzZ (star_mem hzZ)))
    obtain ⟨c₁, hc₁⟩ := eq_smul_one_of_mem_extremePoints_of_isSelfAdjoint hω hext hxZ (ℜ z).property
    obtain ⟨c₂, hc₂⟩ := eq_smul_one_of_mem_extremePoints_of_isSelfAdjoint hω hext hyZ (ℑ z).property
    refine ⟨c₁ + I * c₂, ?_⟩
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart z]
    rw [hc₁, hc₂, smul_smul, ← add_smul]

end TauCeti.CStarAction

namespace TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Extreme tracial states are the factor tracial states.** A tracial state is an extreme point
of the tracial state space `T(A)` if and only if its GNS von Neumann algebra is a factor. -/
theorem mem_extremePoints_tracialStates_iff {τ : A →P[ℂ] ℂ} (hτ : τ.IsTracialState) :
    StrongDual.toWeakDual (τ : A →L[ℂ] ℂ) ∈ extremePoints ℝ (tracialStates A) ↔
      τ.toPositiveLinearMap.gnsVonNeumannAlgebra.IsFactor := by
  rw [tracialStates_eq_kmsStates 0]
  exact CStarAction.mem_extremePoints_kmsStates_iff _ 0 τ
    (CStarAction.isKMSState_trivial_iff_isTracialState.2 hτ)

/-- **A unique tracial state is a factor state.** If `τ` is the only tracial state of `A`, its GNS
von Neumann algebra is a factor. -/
theorem isFactor_gnsVonNeumannAlgebra_of_forall_eq {τ : A →P[ℂ] ℂ} (hτ : τ.IsTracialState)
    (huniq : ∀ φ : A →P[ℂ] ℂ, φ.IsTracialState → φ = τ) :
    τ.toPositiveLinearMap.gnsVonNeumannAlgebra.IsFactor := by
  refine (mem_extremePoints_tracialStates_iff hτ).1 ?_
  have h : tracialStates A = {StrongDual.toWeakDual (τ : A →L[ℂ] ℂ)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨toWeakDual_mem_tracialStates_iff.2 hτ, fun φ hφ ↦ ?_⟩
    obtain ⟨φ', hφ', rfl⟩ := mem_tracialStates_iff_exists_isTracialState.1 hφ
    rw [huniq φ' hφ']
  rw [h, extremePoints_singleton]
  exact mem_singleton _

end TauCeti
