/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.Component
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.CasimirExponent
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The quantum Casimir operator

Let `M` be a type-1 weight module over `U = QuantizedEnvelopingAlgebra D q`, for a generic
parameter `q`, on which the positive half acts locally finitely: each vector is killed by all but
finitely many multidegree components of the positive half. Let `φ : X → ℤ` satisfy
`φ(λ) - φ(λ - αᵢ) = 2⟨λ, dᵢhᵢ⟩`. The quantum Casimir operator is

`Ω v = q^(φ(λ)) ∑_γ Ω_γ v` for `v` of weight `λ`,

a finite sum over the degrees `γ ∈ Q⁺`, with `Ω_γ` the elements of `U` of `casimirComponent`. By
the telescoping identities for `Ω_γ`, the operator `S = ∑_γ Ω_γ` satisfies `Eᵢ S = S Kᵢ² Eᵢ` and
`S Fᵢ = Fᵢ S Kᵢ²`, and the factor `q^(φ(λ))` absorbs `Kᵢ²`. So `Ω` commutes with `U`. On a vector of
weight `λ` killed by every `Eᵢ`, only `Ω_0 = 1` contributes and `Ω` is `q^(φ(λ))`. No finite-type
hypothesis is made.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite`: the positive half acts locally
  finitely.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator`: the quantum Casimir operator, as a
  `U`-linear map.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator_apply_of_mem`: the formula for `Ω v`.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator_apply_of_forall_e_smul_eq_zero`: the value
  on a highest-weight vector.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §6.1.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, §4,
  arXiv:1506.00826.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

omit [DecidableEq ι] in
/-- For generic `q`, no `qᵢ²` is `1`. -/
theorem _root_.TauCeti.IsGenericQuantumParameter.pow_symmetrizer_sq_ne_one
    (hq : IsGenericQuantumParameter q) (i : ι) : (q ^ D.symmetrizer i) ^ 2 ≠ 1 := by
  rw [← pow_mul]
  exact hq.pow_ne_one (Nat.mul_pos (D.symmetrizer_pos i) two_pos)

section Defs

variable (D q) (M : Type*) [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

/-- The positive half acts **locally finitely** on `M`: each vector is killed by all but finitely
many of its multidegree components. -/
def IsPositiveLocallyFinite : Prop :=
  ∀ m : M, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
    positiveHalf D q x • m ≠ 0}.Finite

variable {D q M} in
/-- The defining property of a locally finite action of the positive half. -/
theorem isPositiveLocallyFinite_iff : IsPositiveLocallyFinite D q M ↔
    ∀ m : M, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
      positiveHalf D q x • m ≠ 0}.Finite :=
  Iff.rfl

end Defs

/-! ### Finiteness of the sums over degrees -/

section Support

variable {M : Type*} [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]
  (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

private theorem finite_component (hM : IsPositiveLocallyFinite D q M) (m : M) :
    (fun γ => casimirComponent hq hq2 γ • m).HasFiniteSupport :=
  (hM m).subset fun γ hγ => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hγ (casimirComponent_smul_eq_zero hq hq2 h)

private theorem finite_lower (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    (fun γ => casimirLower hq hq2 i γ • m).HasFiniteSupport :=
  (hM m).subset fun γ hγ => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hγ (casimirLower_smul_eq_zero hq hq2 h)

private theorem finite_raise (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    (fun γ => casimirRaise hq hq2 i γ • m).HasFiniteSupport :=
  ((hM m).preimage (add_left_injective (Finsupp.single i 1)).injOn).subset fun γ hγ => by
    by_contra h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hγ (casimirRaise_smul_eq_zero hq hq2 h)

end Support

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-! ### The sum of the components -/

section Sum

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- The operator `∑_γ Ω_γ` on a module on which the positive half acts locally finitely. -/
private noncomputable def casimirSum (hM : IsPositiveLocallyFinite D q M) : M →ₗ[K] M where
  toFun m := ∑ᶠ γ, casimirComponent hq hq2 γ • m
  map_add' a b := by
    simp only [smul_add]
    exact finsum_add_distrib (finite_component hq hq2 hM a) (finite_component hq hq2 hM b)
  map_smul' c m := by
    simp only [smul_comm _ c m, RingHom.id_apply]
    exact (smul_finsum' c (finite_component hq hq2 hM m)).symm

private theorem casimirSum_apply (hM : IsPositiveLocallyFinite D q M) (m : M) :
    casimirSum hq hq2 hM m = ∑ᶠ γ, casimirComponent hq hq2 γ • m := rfl

omit [DecidableEq ι] in
/-- If `a_γ = b_γ` for `γᵢ = 0` and `a_(γ + αᵢ) = b_(γ + αᵢ) - b_γ + c_γ`, then `∑ a = ∑ c`. -/
private theorem finsum_eq_of_telescope {A : Type*} [AddCommGroup A] (i : ι)
    {a b c : (ι →₀ ℕ) → A} (hb : b.HasFiniteSupport) (hc : c.HasFiniteSupport)
    (h₀ : ∀ γ : ι →₀ ℕ, γ i = 0 → a γ = b γ)
    (h₁ : ∀ γ, a (γ + Finsupp.single i 1) = b (γ + Finsupp.single i 1) - b γ + c γ) :
    ∑ᶠ γ, a γ = ∑ᶠ γ, c γ := by
  classical
  have hinj := add_left_injective (Finsupp.single i 1 : ι →₀ ℕ)
  have hd : (fun γ => c γ - b γ).HasFiniteSupport :=
    (hc.union hb).subset (Function.support_sub _ _)
  have hfin : (Function.extend (· + Finsupp.single i 1) (fun γ => c γ - b γ)
      0).HasFiniteSupport :=
    (hd.image (· + Finsupp.single i 1)).subset fun γ hγ => by
      by_cases h : ∃ δ, δ + Finsupp.single i 1 = γ
      · obtain ⟨δ, rfl⟩ := h
        rw [Function.mem_support, hinj.extend_apply] at hγ
        exact ⟨δ, hγ, rfl⟩
      · exact absurd (Function.extend_apply' _ _ _ h) hγ
  have hab : a = fun γ => b γ +
      Function.extend (· + Finsupp.single i 1) (fun γ => c γ - b γ) 0 γ := by
    funext γ
    by_cases h : ∃ δ, δ + Finsupp.single i 1 = γ
    · obtain ⟨δ, rfl⟩ := h
      rw [hinj.extend_apply, h₁]
      abel
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
      refine h₀ γ (by_contra fun hi => h ⟨γ - Finsupp.single i 1, ?_⟩)
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hext : ∑ᶠ γ, Function.extend (· + Finsupp.single i 1) (fun γ => c γ - b γ) 0 γ =
      ∑ᶠ γ, (c γ - b γ) := by
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ _
      (Set.range (· + (Finsupp.single i 1 : ι →₀ ℕ))) ?_, finsum_mem_range hinj]
    · exact finsum_congr fun γ => hinj.extend_apply _ _ _
    · ext γ
      simp only [Set.univ_inter, Set.mem_inter_iff, iff_and_self]
      intro hγ
      by_contra h
      exact hγ (Function.extend_apply' _ _ _ h)
  rw [hab, finsum_add_distrib hb hfin, hext, finsum_sub_distrib hc hb]
  abel

/-- `Eᵢ ∑ Ω_γ = ∑ Ω_γ Kᵢ² Eᵢ`. -/
private theorem e_smul_casimirSum (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    e D q i • casimirSum hq hq2 hM m =
      casimirSum hq hq2 hM (k D q (2 • D.simpleTorus i) • e D q i • m) := by
  rw [casimirSum_apply, casimirSum_apply, smul_finsum' _ (finite_component hq hq2 hM m)]
  refine finsum_eq_of_telescope i (finite_raise hq hq2 hM i m) (finite_component hq hq2 hM _)
    (fun γ hγ => ?_) fun γ => ?_
  · rw [← mul_smul, e_mul_casimirComponent_of_eq_zero hq hq2 hγ]
  · rw [← mul_smul, e_mul_casimirComponent, add_smul, sub_smul, mul_smul, mul_smul]

/-- `∑ Ω_γ Fᵢ = Fᵢ ∑ Ω_γ Kᵢ²`. -/
private theorem casimirSum_f_smul (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    casimirSum hq hq2 hM (f D q i • m) =
      f D q i • casimirSum hq hq2 hM (k D q (2 • D.simpleTorus i) • m) := by
  rw [casimirSum_apply, casimirSum_apply, smul_finsum' _ (finite_component hq hq2 hM _)]
  refine finsum_eq_of_telescope i (finite_lower hq hq2 hM i m)
    ((finite_component hq hq2 hM _).subset fun γ hγ h =>
      hγ ((congrArg (f D q i • ·) h).trans (smul_zero _)))
    (fun γ hγ => ?_) fun γ => ?_
  · rw [← mul_smul, casimirComponent_mul_f_of_eq_zero hq hq2 hγ]
  · rw [← mul_smul, casimirComponent_mul_f, add_smul, sub_smul, mul_smul, mul_smul]

private theorem k_smul_casimirSum (hM : IsPositiveLocallyFinite D q M) (y : Y) (m : M) :
    k D q y • casimirSum hq hq2 hM m = casimirSum hq hq2 hM (k D q y • m) := by
  rw [casimirSum_apply, casimirSum_apply, smul_finsum' _ (finite_component hq hq2 hM m)]
  exact finsum_congr fun γ => by
    rw [← mul_smul, (commute_k_casimirComponent hq hq2 y γ).eq, mul_smul]

private theorem casimirSum_mem_weightSpace (hM : IsPositiveLocallyFinite D q M) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : casimirSum hq hq2 hM m ∈ weightSpace D q M lam :=
  mem_weightSpace.mpr fun y => by
    rw [k_smul_casimirSum, mem_weightSpace.mp hm y, map_smul]

end Sum

/-! ### The operator -/

section Operator

private theorem bijective_coeLinearMap (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) [DecidableEq X] :
    Function.Bijective (DirectSum.coeLinearMap (weightSpace D q M)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace hq)
    (isTypeOneWeightModule_iff.mp hM)

/-- The operator acting on `M_λ` by `q^(φ(λ))`. -/
private noncomputable def weightScale (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) (φ : X → ℤ) : M →ₗ[K] M :=
  letI := Classical.decEq X
  DirectSum.toModule K X M (fun lam => q ^ φ lam • (weightSpace D q M lam).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace D q M))
      (bijective_coeLinearMap hq hM)).symm.toLinearMap

private theorem weightScale_of_mem (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) (φ : X → ℤ) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : weightScale hq hM φ m = q ^ φ lam • m := by
  let := Classical.decEq X
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace D q M))
      (bijective_coeLinearMap hq hM)).symm m = DirectSum.lof K X _ lam ⟨m, hm⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  rw [weightScale, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, DirectSum.toModule_lof]
  simp

variable (hq : IsGenericQuantumParameter q) (hM : IsTypeOneWeightModule D q M)
  (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- `∑ Ω_γ` followed by the scaling of the weight spaces. -/
private noncomputable def casimirAux (φ : X → ℤ) : M →ₗ[K] M :=
  weightScale hq hM φ ∘ₗ casimirSum hq.ne_zero hq.pow_symmetrizer_sq_ne_one hfin

private theorem casimirAux_of_mem {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) :
    casimirAux hq hM hfin φ m =
      q ^ φ lam • casimirSum hq.ne_zero hq.pow_symmetrizer_sq_ne_one hfin m :=
  weightScale_of_mem hq hM φ (casimirSum_mem_weightSpace _ _ hfin hm)

/-- A `K`-linear operator on a type-1 weight module is `U`-linear if it commutes with the
generators on weight vectors. -/
private theorem smul_of_generators (hM : IsTypeOneWeightModule D q M) {T : M →ₗ[K] M}
    (hk : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ y, T (k D q y • m) = k D q y • T m)
    (he : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ i, T (e D q i • m) = e D q i • T m)
    (hf : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ i, T (f D q i • m) = f D q i • T m)
    (u : U) (m : M) : T (u • m) = u • T m := by
  have key (u : U) (h : ∀ lam, ∀ m ∈ weightSpace D q M lam, T (u • m) = u • T m) (m : M) :
      T (u • m) = u • T m :=
    LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM)
      (f := T ∘ₗ DistribSMul.toLinearMap K M u) (g := DistribSMul.toLinearMap K M u ∘ₗ T) h) m
  induction u using QuantizedEnvelopingAlgebra.induction generalizing m with
  | algebraMap' c => simp only [algebraMap_smul, map_smul]
  | e i => exact key _ (fun lam m hm => he lam m hm i) m
  | f i => exact key _ (fun lam m hm => hf lam m hm i) m
  | k y => exact key _ (fun lam m hm => hk lam m hm y) m
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, mul_smul]

include hφ in
private theorem casimirAux_smul (u : U) (m : M) :
    casimirAux hq hM hfin φ (u • m) = u • casimirAux hq hM hfin φ m := by
  refine smul_of_generators hM (fun lam m hm y => ?_) (fun lam m hm i => ?_)
    (fun lam m hm i => ?_) u m
  · rw [mem_weightSpace.mp hm y, map_smul, casimirAux_of_mem hq hM hfin hm, smul_comm (k D q y),
      mem_weightSpace.mp (casimirSum_mem_weightSpace _ _ hfin hm) y, smul_comm]
  · have he := e_smul_mem_weightSpace hm i
    rw [casimirAux_of_mem hq hM hfin he, casimirAux_of_mem hq hM hfin hm, smul_comm (e D q i),
      e_smul_casimirSum, mem_weightSpace.mp he, LinearMap.map_smul, smul_smul,
      ← zpow_add₀ hq.ne_zero, hφ.add_root, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  · rw [casimirAux_of_mem hq hM hfin (f_smul_mem_weightSpace hm i),
      casimirAux_of_mem hq hM hfin hm, casimirSum_f_smul, mem_weightSpace.mp hm, LinearMap.map_smul,
      smul_comm (f D q i), smul_comm (f D q i), smul_smul,
      ← zpow_add₀ hq.ne_zero, hφ.sub_root, map_nsmul,
      nsmul_eq_mul, Nat.cast_ofNat, sub_add_cancel]

/-- The **quantum Casimir operator** `Ω v = q^(φ(λ)) ∑_γ Ω_γ v` for `v` of weight `λ`, as a
`U`-linear endomorphism of a type-1 weight module on which the positive half acts locally
finitely. -/
noncomputable def casimirOperator : M →ₗ[U] M where
  toFun := casimirAux hq hM hfin φ
  map_add' := map_add _
  map_smul' := casimirAux_smul hq hM hfin hφ

/-- `Ω v = q^(φ(λ)) ∑_γ Ω_γ v` for `v` of weight `λ`. -/
theorem casimirOperator_apply_of_mem {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) :
    casimirOperator hq hM hfin hφ m =
      q ^ φ lam •
        ∑ᶠ γ, casimirComponent hq.ne_zero (hq.pow_symmetrizer_sq_ne_one (D := D)) γ • m :=
  casimirAux_of_mem hq hM hfin hm

/-- On a vector of weight `λ` killed by every `Eᵢ`, the quantum Casimir is `q^(φ(λ))`. -/
theorem casimirOperator_apply_of_forall_e_smul_eq_zero {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (he : ∀ i, e D q i • m = 0) :
    casimirOperator hq hM hfin hφ m = q ^ φ lam • m := by
  have h (γ : ι →₀ ℕ) (hγ : γ ≠ 0) :
      casimirComponent hq.ne_zero (hq.pow_symmetrizer_sq_ne_one (D := D)) γ • m = 0 := by
    refine casimirComponent_smul_eq_zero _ _ fun x hx => ?_
    rw [positiveHalf_smul_of_forall_e_smul_eq_zero he, halfAugmentation_eq_zero_of_mem _ _ hγ hx,
      zero_smul]
  rw [casimirOperator_apply_of_mem hq hM hfin hφ hm, finsum_eq_single _ 0 h,
    casimirComponent_zero, one_smul]

/-- The quantum Casimir operators commute with `U`-linear maps. -/
theorem casimirOperator_map {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsTypeOneWeightModule D q N) (hfinN : IsPositiveLocallyFinite D q N)
    (g : M →ₗ[U] N) (m : M) :
    casimirOperator hq hN hfinN hφ (g m) = g (casimirOperator hq hM hfin hφ m) := by
  suffices h : (casimirOperator hq hN hfinN hφ).restrictScalars K ∘ₗ g.restrictScalars K =
      g.restrictScalars K ∘ₗ (casimirOperator hq hM hfin hφ).restrictScalars K from
    LinearMap.congr_fun h m
  refine Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM) fun lam u hu => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
  rw [casimirOperator_apply_of_mem hq hN hfinN hφ (map_mem_weightSpace g hu),
    casimirOperator_apply_of_mem hq hM hfin hφ hu, g.map_smul_of_tower]
  congr 1
  have h := AddMonoidHom.map_finsum (g : M →+ N)
    (finite_component hq.ne_zero (hq.pow_symmetrizer_sq_ne_one (D := D)) hfin u)
  simpa only [AddMonoidHom.coe_ofClass, map_smul] using h.symm

end Operator

end TauCeti.QuantizedEnvelopingAlgebra
