/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.Component
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.CasimirExponent
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction
import TauCeti.Algebra.BigOperators.FinsumAntidiagonal
import TauCeti.LinearAlgebra.End.DiagonalAction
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

* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator`: the quantum Casimir operator, as a
  `U`-linear map.

## Main results

* `IsPositiveLocallyFinite.hasFiniteSupport_casimirComponent_smul`: if the positive half acts
  locally finitely, then only finitely many `Ω_γ m` are nonzero. This holds for every `q ≠ 0` with
  `qᵢ² ≠ 1` for all `i`.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator_apply_of_mem`: the formula
  `Ω v = q^(φ(λ)) ∑_γ Ω_γ v` for `v` of weight `λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator_apply_of_forall_e_smul_eq_zero`:
  `Ω v = q^(φ(λ)) v` for `v` of weight `λ` killed by every `Eᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.casimirOperator_map`: `g (Ω m) = Ω (g m)` for a `U`-linear map
  `g` between type-1 weight modules on which the positive half acts locally finitely.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §6.1.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, §4,
  arXiv:1506.00826.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### Finiteness of the sums over degrees -/

section Support

variable {M : Type*} [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]
  (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- Let `q ≠ 0` and `qᵢ² ≠ 1` for all `i`. If the positive half acts locally finitely, then only
finitely many `Ω_γ` do not kill `m`, so the sum `∑_γ Ω_γ m` is finite. -/
theorem IsPositiveLocallyFinite.hasFiniteSupport_casimirComponent_smul
    (hM : IsPositiveLocallyFinite D q M) (m : M) :
    (fun γ => casimirComponent hq hq2 γ • m).HasFiniteSupport :=
  (isPositiveLocallyFinite_iff.mp hM m).subset fun γ hγ => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hγ (casimirComponent_smul_eq_zero hq hq2 h)

private theorem finite_lower (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    (fun γ => casimirLower hq hq2 i γ • m).HasFiniteSupport :=
  (isPositiveLocallyFinite_iff.mp hM m).subset fun γ hγ => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at h
    exact hγ (casimirLower_smul_eq_zero hq hq2 h)

private theorem finite_raise (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    (fun γ => casimirRaise hq hq2 i γ • m).HasFiniteSupport :=
  ((isPositiveLocallyFinite_iff.mp hM m).preimage
    (add_left_injective (Finsupp.single i 1)).injOn).subset fun γ hγ => by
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
    exact finsum_add_distrib (hM.hasFiniteSupport_casimirComponent_smul hq hq2 a)
      (hM.hasFiniteSupport_casimirComponent_smul hq hq2 b)
  map_smul' c m := by
    simp only [smul_comm _ c m, RingHom.id_apply]
    exact (smul_finsum' c (hM.hasFiniteSupport_casimirComponent_smul hq hq2 m)).symm

private theorem casimirSum_apply (hM : IsPositiveLocallyFinite D q M) (m : M) :
    casimirSum hq hq2 hM m = ∑ᶠ γ, casimirComponent hq hq2 γ • m := rfl

/-- `Eᵢ ∑ Ω_γ = ∑ Ω_γ Kᵢ² Eᵢ`. -/
private theorem e_smul_casimirSum (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    e D q i • casimirSum hq hq2 hM m =
      casimirSum hq hq2 hM (k D q (2 • D.simpleTorus i) • e D q i • m) := by
  rw [casimirSum_apply, casimirSum_apply,
    smul_finsum' _ (hM.hasFiniteSupport_casimirComponent_smul hq hq2 m)]
  refine finsum_eq_of_telescope (Finsupp.single i 1) (finite_raise hq hq2 hM i m)
    (fun γ hγ => ?_) fun γ => ?_
  · rw [← mul_smul, e_mul_casimirComponent_of_eq_zero hq hq2 (by simpa using hγ)]
  · rw [← mul_smul, e_mul_casimirComponent, add_smul, sub_smul, mul_smul, mul_smul]

/-- `∑ Ω_γ Fᵢ = Fᵢ ∑ Ω_γ Kᵢ²`. -/
private theorem casimirSum_f_smul (hM : IsPositiveLocallyFinite D q M) (i : ι) (m : M) :
    casimirSum hq hq2 hM (f D q i • m) =
      f D q i • casimirSum hq hq2 hM (k D q (2 • D.simpleTorus i) • m) := by
  rw [casimirSum_apply, casimirSum_apply,
    smul_finsum' _ (hM.hasFiniteSupport_casimirComponent_smul hq hq2 _)]
  refine finsum_eq_of_telescope (Finsupp.single i 1) (finite_lower hq hq2 hM i m)
    (fun γ hγ => ?_) fun γ => ?_
  · rw [← mul_smul, casimirComponent_mul_f_of_eq_zero hq hq2 (by simpa using hγ)]
  · rw [← mul_smul, casimirComponent_mul_f, add_smul, sub_smul, mul_smul, mul_smul]

private theorem k_smul_casimirSum (hM : IsPositiveLocallyFinite D q M) (y : Y) (m : M) :
    k D q y • casimirSum hq hq2 hM m = casimirSum hq hq2 hM (k D q y • m) := by
  rw [casimirSum_apply, casimirSum_apply,
    smul_finsum' _ (hM.hasFiniteSupport_casimirComponent_smul hq hq2 m)]
  exact finsum_congr fun γ => by
    rw [← mul_smul, (commute_k_casimirComponent hq hq2 y γ).eq, mul_smul]

private theorem casimirSum_mem_weightSpace (hM : IsPositiveLocallyFinite D q M) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : casimirSum hq hq2 hM m ∈ weightSpace D q M lam :=
  mem_weightSpace.mpr fun y => by
    rw [k_smul_casimirSum, mem_weightSpace.mp hm y, map_smul]

end Sum

/-! ### The operator -/

section Operator

/-- The operator acting on `M_λ` by `q^(φ(λ))`. -/
private noncomputable def weightScale (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) (φ : X → ℤ) : M →ₗ[K] M :=
  letI := Classical.decEq X
  (hM.isInternal_weightSpace hq).diagonalAlgHom fun lam => q ^ φ lam

private theorem weightScale_of_mem (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) (φ : X → ℤ) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : weightScale hq hM φ m = q ^ φ lam • m := by
  let := Classical.decEq X
  exact DirectSum.IsInternal.diagonalAlgHom_apply_of_mem _ _ hm

variable (hq : IsGenericQuantumParameter q) (hM : IsTypeOneWeightModule D q M)
  (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ} (hφ : D.IsCasimirExponent φ)

/-- `∑ Ω_γ` followed by the scaling of the weight spaces. -/
private noncomputable def casimirAux (φ : X → ℤ) : M →ₗ[K] M :=
  weightScale hq hM φ ∘ₗ casimirSum hq.ne_zero hq.pow_symmetrizer_sq_ne_one hfin

private theorem casimirAux_of_mem {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) :
    casimirAux hq hM hfin φ m =
      q ^ φ lam • casimirSum hq.ne_zero hq.pow_symmetrizer_sq_ne_one hfin m :=
  weightScale_of_mem hq hM φ (casimirSum_mem_weightSpace _ _ hfin hm)

include hφ in
private theorem casimirAux_smul (u : U) (m : M) :
    casimirAux hq hM hfin φ (u • m) = u • casimirAux hq hM hfin φ m := by
  refine hM.map_smul_of_generators (fun lam m hm y => ?_) (fun lam m hm i => ?_)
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
`U`-linear endomorphism of a type-1 weight module on which the positive half acts locally finitely.
Here `q` is generic and `φ(λ) - φ(λ - αᵢ) = 2⟨λ, dᵢhᵢ⟩`. -/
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

/-- The quantum Casimir operators for one `φ` commute with the `U`-linear maps between type-1 weight
modules on which the positive half acts locally finitely. -/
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
    (hfin.hasFiniteSupport_casimirComponent_smul hq.ne_zero
      (hq.pow_symmetrizer_sq_ne_one (D := D)) u)
  simpa only [AddMonoidHom.coe_ofClass, map_smul] using h.symm

end Operator

end TauCeti.QuantizedEnvelopingAlgebra
