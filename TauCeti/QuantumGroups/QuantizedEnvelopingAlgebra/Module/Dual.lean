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
* `TauCeti.QuantizedEnvelopingAlgebra.mem_weightSpace_dual_neg_iff`: for generic `q`, the
  functionals of weight `-μ` are those vanishing on `M_λ` for `λ ≠ μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_dual_neg`:
  `(M^*)_(-μ)` and `M_μ` have the same `finrank`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.dual`: the dual of a type-1 weight
  module with finitely many nonzero weight spaces, counted as subspaces, is a type-1 weight module.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 3 and 5.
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

/-- For a type-1 weight module `M` and generic `q`, the functionals of weight `-μ` are those that
vanish on `M_λ` for every `λ ≠ μ`. -/
theorem mem_weightSpace_dual_neg_iff (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) {mu : X} {φ : BialgebraModule.Dual K U M} :
    φ ∈ weightSpace D q (BialgebraModule.Dual K U M) (-mu) ↔
      ∀ lam, lam ≠ mu → ∀ m ∈ weightSpace D q M lam, dualEquiv K U M φ m = 0 := by
  refine ⟨fun hφ lam hlam m hm => ?_, fun h => mem_weightSpace.mpr fun y => ?_⟩
  · -- `K_y` acts on `φ` and on `m` by different scalars for some `y`.
    obtain ⟨y, hy⟩ := Function.ne_iff.mp
      ((injective_zpow_pairing (D := D) hq).ne (neg_injective.ne hlam))
    have h := LinearMap.congr_fun (congrArg (dualEquiv K U M) (mem_weightSpace.mp hφ y)) m
    rw [dualEquiv_k_smul_apply, mem_weightSpace.mp hm, map_smul, map_smul, LinearMap.smul_apply,
      map_neg, ← LinearMap.neg_apply, ← map_neg, ← sub_eq_zero, ← sub_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hy)
  · refine BialgebraModule.Dual.ext fun m => ?_
    have hm : m ∈ ⨆ lam, weightSpace D q M lam := isTypeOneWeightModule_iff.mp hM ▸ trivial
    rw [dualEquiv_k_smul_apply, LinearEquiv.map_smul (dualEquiv K U M) (q ^ D.pairing (-mu) y) φ,
      LinearMap.smul_apply]
    induction hm using Submodule.iSup_induction' with
    | mem lam m hm =>
      rw [mem_weightSpace.mp hm, map_smul]
      rcases eq_or_ne lam mu with rfl | hlam
      · rw [map_neg, map_neg, LinearMap.neg_apply]
      · rw [h lam hlam m hm, smul_zero, smul_zero]
    | zero => simp
    | add m n _ _ hm hn => rw [smul_add, map_add, map_add, hm, hn, smul_add]

/-! ### The dual as a weight module -/

/-- **The dual of a type-1 weight module with finitely many nonzero weight spaces is a type-1 weight
module**, for every `q`. The hypothesis counts weight spaces as subspaces of `M`: when `q` has
finite order, different weights can have the same weight space. -/
theorem IsTypeOneWeightModule.dual (hM : IsTypeOneWeightModule D q M)
    (hfin : (Set.range fun lam : X => weightSpace D q M lam).Finite) :
    IsTypeOneWeightModule D q (BialgebraModule.Dual K U M) := by
  let T : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q (-y))
  let c : X → Y → K := fun mu y => q ^ D.pairing (-mu) y
  have hT := iSup_iInf_eigenspace_neg_eq_top hM
  have hbot {χ : Y → K} (hχ : ⨅ y, (T y).eigenspace (χ y) ≠ ⊥) : χ ∈ Set.range c := by
    by_contra h
    exact hχ (iInf_eigenspace_eq_bot_of_iSup_eq_top T
      (fun mu => (weightSpace_eq_iInf_eigenspace_neg mu).le) (isTypeOneWeightModule_iff.mp hM) h)
  -- Nonzero joint eigenspaces are weight spaces, and the eigenvalues can be read off from them.
  have hfin' : {χ : Y → K | ⨅ y, (T y).eigenspace (χ y) ≠ ⊥}.Finite := by
    refine Set.Finite.of_finite_image (f := fun χ => ⨅ y, (T y).eigenspace (χ y))
      (hfin.subset ?_) fun χ hχ ψ _ h => ?_
    · rintro _ ⟨χ, hχ, rfl⟩
      obtain ⟨mu, rfl⟩ := hbot hχ
      exact ⟨mu, weightSpace_eq_iInf_eigenspace_neg mu⟩
    · exact (iSupIndep_iInf_eigenspace T).injOn hχ (by simpa [← h] using hχ) h
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  rintro φ -
  have hφ : dualEquiv K U M φ ∈ ⨆ χ : Y → K, ⨅ y, Module.End.eigenspace (T y).dualMap (χ y) :=
    Module.End.iSup_iInf_eigenspace_dualMap_eq_top hT hfin' ▸ Submodule.mem_top
  rw [← (dualEquiv K U M).symm_apply_apply φ]
  generalize dualEquiv K U M φ = ψ at hφ ⊢
  induction hφ using Submodule.iSup_induction' with
  | mem χ ψ hψ =>
    rcases eq_or_ne ψ 0 with rfl | hψ0
    · rw [map_zero]; exact zero_mem _
    have hχ : ⨅ y, (T y).eigenspace (χ y) ≠ ⊥ := fun h0 => hψ0 <| by
      have h := (Module.End.iInfEigenspaceDualMapEquiv hT χ).injective (a₁ := ⟨ψ, hψ⟩) (a₂ := 0)
        (LinearMap.ext fun v => by
          have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp h0 v v.property)
          rw [hv, map_zero, map_zero])
      exact congrArg Subtype.val h
    obtain ⟨mu, rfl⟩ := hbot hχ
    refine Submodule.mem_iSup_of_mem (-mu) ?_
    rw [weightSpace_dual_eq_comap, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    exact hψ
  | zero => rw [map_zero]; exact zero_mem _
  | add ψ ψ' _ _ h h' => rw [map_add]; exact add_mem h h'

/-- The dual of a finite-dimensional type-1 weight module is a type-1 weight module, for every
`q`. -/
theorem IsTypeOneWeightModule.dual_of_finite [Module.Finite K M]
    (hM : IsTypeOneWeightModule D q M) :
    IsTypeOneWeightModule D q (BialgebraModule.Dual K U M) := by
  refine hM.dual ?_
  let T : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have h : {χ : Y → K | ⨅ y, (T y).eigenspace (χ y) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_iInf_eigenspace T)
  refine ((h.image fun χ => ⨅ y, (T y).eigenspace (χ y)).insert ⊥).subset ?_
  rintro _ ⟨lam, rfl⟩
  rcases eq_or_ne (weightSpace D q M lam) ⊥ with h0 | h0
  · exact Or.inl h0
  · rw [weightSpace_eq_iInf_eigenspace] at h0
    exact Or.inr ⟨_, h0, (weightSpace_eq_iInf_eigenspace lam).symm⟩

end TauCeti.QuantizedEnvelopingAlgebra
