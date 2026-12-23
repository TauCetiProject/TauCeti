/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Module.Dual
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Dual

/-!
# Contragredient duals of weight modules over the quantized enveloping algebra

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`. The antipode of `U` makes the linear
dual `M^*` a `U`-module, `BialgebraModule.Dual K U M`, on which

`(Eᵢ φ)(m) = -φ(Kᵢ⁻¹ Eᵢ m)`, `(Fᵢ φ)(m) = -φ(Fᵢ Kᵢ m)`, `(K_y φ)(m) = φ(K_(-y) m)`.

For a type-1 weight module `M`, restriction of functionals identifies the weight space
`(M^*)_(-μ)` with the dual `(M_μ)^*`. This holds for every parameter `q` and without any finiteness
hypothesis. For generic `q`, `(M^*)_(-μ)` consists of the functionals that vanish on `M_λ` for every
`λ ≠ μ`.

If `M` has only finitely many nonzero weight spaces, counted as subspaces, for example if `M` is
finite-dimensional, its dual is a type-1 weight module. Without this hypothesis it need not be: when
`q` is generic and `M` has infinitely many weights, a functional that is nonzero on every nonzero
weight space is not a finite sum of weight vectors of `M^*`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.dualWeightSpaceEquiv`: `(M^*)_(-μ) ≃ (M_μ)^*`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.dualEquiv_e_smul_apply`,
  `TauCeti.QuantizedEnvelopingAlgebra.dualEquiv_f_smul_apply`,
  `TauCeti.QuantizedEnvelopingAlgebra.dualEquiv_k_smul_apply`: the action of the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_weightSpace_dual_neg_iff`: the functionals of weight `-μ`
  are those vanishing on `M_λ` whenever `λ` and `μ` have different characters. For generic `q` these
  are the `λ ≠ μ` (`mem_weightSpace_dual_neg_iff_of_isGenericQuantumParameter`).
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_dual_neg`:
  `(M^*)_(-μ)` and `M_μ` have the same `finrank`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.dual`: the dual of a type-1 weight
  module with finitely many nonzero weight spaces, counted as subspaces, is a type-1 weight module.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 4 (the Hopf algebra structure) and Chapter 5 (finite-dimensional modules).
-/

public section

open Module TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The action of the generators -/

/-- `(Eᵢ φ)(m) = -φ(Kᵢ⁻¹ Eᵢ m)`. -/
theorem dualEquiv_e_smul_apply (i : ι) (φ : BialgebraModule.Dual K U M) (m : M) :
    dualEquiv K U M (e D q i • φ) m = -dualEquiv K U M φ (simpleKInv D q i • e D q i • m) := by
  simp [mul_smul]

/-- `(Fᵢ φ)(m) = -φ(Fᵢ Kᵢ m)`. -/
theorem dualEquiv_f_smul_apply (i : ι) (φ : BialgebraModule.Dual K U M) (m : M) :
    dualEquiv K U M (f D q i • φ) m = -dualEquiv K U M φ (f D q i • simpleK D q i • m) := by
  simp [mul_smul]

/-- `(K_y φ)(m) = φ(K_(-y) m)`. -/
theorem dualEquiv_k_smul_apply (y : Y) (φ : BialgebraModule.Dual K U M) (m : M) :
    dualEquiv K U M (k D q y • φ) m = dualEquiv K U M φ (k D q (-y) • m) := by
  simp

/-! ### Weight spaces -/

/-- `M_μ` as a joint eigenspace of the operators `K_(-y)`. -/
private theorem weightSpace_eq_iInf_eigenspace_neg (mu : X) :
    weightSpace D q M mu = ⨅ y, Module.End.eigenspace
      (DistribSMul.toLinearMap K M (k D q (-y))) (q ^ D.pairing (-mu) y) := by
  rw [weightSpace_eq_iInf_eigenspace, ← (Equiv.neg Y).iInf_comp]
  simp

/-- The weight spaces of `M^*` are the joint eigenspaces of the transposes of the `K_(-y)`. -/
private theorem weightSpace_dual_eq_comap (nu : X) :
    weightSpace D q (BialgebraModule.Dual K U M) nu =
      (⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q (-y))).dualMap
        (q ^ D.pairing nu y)).comap (dualEquiv K U M).toLinearMap := by
  ext φ
  simp only [mem_weightSpace, Submodule.mem_comap, Submodule.mem_iInf,
    Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap]
  refine forall_congr' fun y => ?_
  rw [← (dualEquiv K U M).injective.eq_iff,
    LinearEquiv.map_smul (dualEquiv K U M) (q ^ D.pairing nu y) φ, LinearMap.ext_iff,
    LinearMap.ext_iff]
  refine forall_congr' fun m => ?_
  rw [dualEquiv_k_smul_apply, LinearMap.dualMap_apply, DistribSMul.toLinearMap_apply]

/-- The joint eigenspaces of the `K_(-y)` span a type-1 weight module. -/
private theorem iSup_iInf_eigenspace_neg_eq_top (hM : IsTypeOneWeightModule D q M) :
    ⨆ χ : Y → K, ⨅ y, Module.End.eigenspace
      (DistribSMul.toLinearMap K M (k D q (-y))) (χ y) = ⊤ := by
  rw [eq_top_iff, ← isTypeOneWeightModule_iff.mp hM]
  refine iSup_le fun mu => ?_
  rw [weightSpace_eq_iInf_eigenspace_neg]
  exact le_iSup (fun χ : Y → K => ⨅ y, Module.End.eigenspace
    (DistribSMul.toLinearMap K M (k D q (-y))) (χ y)) fun y => q ^ D.pairing (-mu) y

/-- **The weight spaces of the contragredient dual**, for every `q`: for a type-1 weight module `M`,
restriction of functionals is an isomorphism `(M^*)_(-μ) ≃ (M_μ)^*`. -/
noncomputable def dualWeightSpaceEquiv (hM : IsTypeOneWeightModule D q M) (mu : X) :
    weightSpace D q (BialgebraModule.Dual K U M) (-mu) ≃ₗ[K]
      Module.Dual K (weightSpace D q M mu) :=
  ((LinearEquiv.ofEq _ _ (weightSpace_dual_eq_comap (-mu))).trans
    ((dualEquiv K U M).ofSubmodule' _)).trans <|
      (Module.End.iInfEigenspaceDualMapEquiv (iSup_iInf_eigenspace_neg_eq_top hM) _).trans
        (LinearEquiv.ofEq _ _ (weightSpace_eq_iInf_eigenspace_neg mu)).dualMap

/-- The isomorphism `(M^*)_(-μ) ≃ (M_μ)^*` is restriction of functionals. -/
@[simp]
theorem dualWeightSpaceEquiv_apply (hM : IsTypeOneWeightModule D q M) (mu : X)
    (φ : weightSpace D q (BialgebraModule.Dual K U M) (-mu)) (m : weightSpace D q M mu) :
    dualWeightSpaceEquiv hM mu φ m = dualEquiv K U M φ m := by
  simp [dualWeightSpaceEquiv]

/-- For a type-1 weight module `M`, `dim (M^*)_(-μ) = dim M_μ` when `M_μ` is finite-dimensional.
Otherwise both `finrank`s are `0`. -/
theorem finrank_weightSpace_dual_neg (hM : IsTypeOneWeightModule D q M) (mu : X) :
    finrank K (weightSpace D q (BialgebraModule.Dual K U M) (-mu)) =
      finrank K (weightSpace D q M mu) := by
  rw [(dualWeightSpaceEquiv hM mu).finrank_eq, Subspace.dual_finrank_eq]

/-- In a type-1 weight module the nonzero joint eigenspaces of the `K_(-y)` are weight spaces. -/
private theorem exists_eq_of_iInf_eigenspace_neg_ne_bot (hM : IsTypeOneWeightModule D q M)
    {χ : Y → K}
    (hχ : ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q (-y))) (χ y) ≠ ⊥) :
    ∃ mu : X, (fun y => q ^ D.pairing (-mu) y) = χ := by
  by_contra h
  exact hχ (iInf_eigenspace_eq_bot_of_iSup_eq_top
    (fun y => DistribSMul.toLinearMap K M (k D q (-y)))
    (fun mu => (weightSpace_eq_iInf_eigenspace_neg mu).le) (isTypeOneWeightModule_iff.mp hM) h)

/-- For a type-1 weight module `M`, the functionals of weight `-μ` are those that vanish on `M_λ`
for every `λ` whose character `y ↦ q^⟨λ, y⟩` differs from that of `μ`. This holds for every `q`. -/
theorem mem_weightSpace_dual_neg_iff (hM : IsTypeOneWeightModule D q M) {mu : X}
    {φ : BialgebraModule.Dual K U M} :
    φ ∈ weightSpace D q (BialgebraModule.Dual K U M) (-mu) ↔
      ∀ lam, (∃ y, q ^ D.pairing lam y ≠ q ^ D.pairing mu y) →
        ∀ m ∈ weightSpace D q M lam, dualEquiv K U M φ m = 0 := by
  rw [weightSpace_dual_eq_comap, Submodule.mem_comap,
    Module.End.iInf_eigenspace_dualMap_eq_dualAnnihilator (iSup_iInf_eigenspace_neg_eq_top hM)]
  simp only [Submodule.dualAnnihilator_iSup_eq, Submodule.mem_iInf,
    Submodule.mem_dualAnnihilator, LinearEquiv.coe_toLinearMap]
  refine ⟨fun h lam ⟨y, hy⟩ m hm => ?_, fun h ψ hψ m hm => ?_⟩
  · rw [weightSpace_eq_iInf_eigenspace_neg] at hm
    exact h _ (fun h' => hy (by simpa using congrFun h' (-y))) m
      ((Submodule.mem_iInf _).mp hm)
  · replace hm := (Submodule.mem_iInf _).mpr hm
    by_cases h0 : ⨅ y, Module.End.eigenspace
        (DistribSMul.toLinearMap K M (k D q (-y))) (ψ y) = ⊥
    · rw [h0, Submodule.mem_bot] at hm
      rw [hm, map_zero]
    · obtain ⟨lam, rfl⟩ := exists_eq_of_iInf_eigenspace_neg_ne_bot hM h0
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hψ
      exact h lam ⟨-y, by simpa using hy⟩ m ((weightSpace_eq_iInf_eigenspace_neg lam).ge hm)

/-- For a type-1 weight module `M` and generic `q`, the functionals of weight `-μ` are those that
vanish on `M_λ` for every `λ ≠ μ`. -/
theorem mem_weightSpace_dual_neg_iff_of_isGenericQuantumParameter
    (hq : IsGenericQuantumParameter q) (hM : IsTypeOneWeightModule D q M) {mu : X}
    {φ : BialgebraModule.Dual K U M} :
    φ ∈ weightSpace D q (BialgebraModule.Dual K U M) (-mu) ↔
      ∀ lam, lam ≠ mu → ∀ m ∈ weightSpace D q M lam, dualEquiv K U M φ m = 0 := by
  rw [mem_weightSpace_dual_neg_iff hM]
  exact forall_congr' fun lam => imp_congr
    (Function.ne_iff.symm.trans (injective_zpow_pairing (D := D) hq).ne_iff) Iff.rfl

/-! ### The dual as a weight module -/

/-- If a type-1 weight module has finitely many nonzero weight spaces, counted as subspaces, only
finitely many joint eigenspaces of the `K_(-y)` are nonzero. -/
private theorem finite_setOf_iInf_eigenspace_neg_ne_bot (hM : IsTypeOneWeightModule D q M)
    (hfin : (Set.range (weightSpace D q M)).Finite) :
    {χ : Y → K | ⨅ y, Module.End.eigenspace
      (DistribSMul.toLinearMap K M (k D q (-y))) (χ y) ≠ ⊥}.Finite := by
  -- The eigenvalues can be read off from a nonzero joint eigenspace.
  refine Set.Finite.of_finite_image (f := fun χ => ⨅ y, Module.End.eigenspace
    (DistribSMul.toLinearMap K M (k D q (-y))) (χ y)) (hfin.subset ?_) fun χ hχ ψ _ h => ?_
  · rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨mu, rfl⟩ := exists_eq_of_iInf_eigenspace_neg_ne_bot hM hχ
    exact ⟨mu, weightSpace_eq_iInf_eigenspace_neg mu⟩
  · exact (iSupIndep_iInf_eigenspace fun y => DistribSMul.toLinearMap K M (k D q (-y))).injOn hχ
      (by simpa [← h] using hχ) h

/-- **The dual of a type-1 weight module with finitely many nonzero weight spaces is a type-1 weight
module**, for every `q`. The hypothesis counts weight spaces as subspaces of `M`: when `q` has
finite order, different weights can have the same weight space. -/
theorem IsTypeOneWeightModule.dual (hM : IsTypeOneWeightModule D q M)
    (hfin : (Set.range (weightSpace D q M)).Finite) :
    IsTypeOneWeightModule D q (BialgebraModule.Dual K U M) := by
  have hT := iSup_iInf_eigenspace_neg_eq_top hM
  have h : ⊤ ≤ (⨆ nu, weightSpace D q (BialgebraModule.Dual K U M) nu).comap
      (dualEquiv K U M).symm.toLinearMap := by
    rw [← Module.End.iSup_iInf_eigenspace_dualMap_eq_top hT
      (finite_setOf_iInf_eigenspace_neg_ne_bot hM hfin)]
    refine iSup_le fun χ => ?_
    by_cases hχ : ⨅ y, Module.End.eigenspace
        (DistribSMul.toLinearMap K M (k D q (-y))) (χ y) = ⊥
    · rw [Module.End.iInf_eigenspace_dualMap_eq_bot hT hχ]
      exact bot_le
    · obtain ⟨mu, rfl⟩ := exists_eq_of_iInf_eigenspace_neg_ne_bot hM hχ
      refine fun ψ hψ => Submodule.mem_iSup_of_mem (-mu) ?_
      rwa [weightSpace_dual_eq_comap, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  intro φ _
  simpa using h (Submodule.mem_top (x := dualEquiv K U M φ))

/-- The dual of a finite-dimensional type-1 weight module is a type-1 weight module, for every
`q`. -/
theorem IsTypeOneWeightModule.dual_of_finite [Module.Finite K M]
    (hM : IsTypeOneWeightModule D q M) :
    IsTypeOneWeightModule D q (BialgebraModule.Dual K U M) :=
  hM.dual finite_range_weightSpace

end TauCeti.QuantizedEnvelopingAlgebra
