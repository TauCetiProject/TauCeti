/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic

/-!
# Continuous induction commutes with duality

Let `H` be an open subgroup of finite index of a locally compact group `Γ` and `σ` a continuous
representation of `H` on a finite projective `A`-module `U`, with module topologies. The pairing

`⟨φ, f⟩ = ∑_{Hx ∈ H\Γ} φ(x)(f(x))`

of `Ind_H^Γ U^∨` with `Ind_H^Γ U` is well defined, since `x ↦ φ(x)(f(x))` is invariant under left
translation by `H`, and identifies the induced representation of the contragredient with the
contragredient of the induced representation:

`Ind_H^Γ (σ^∨) ≅ (Ind_H^Γ σ)^∨`

(`TauCeti.ContinuousRep.indDualIso`). It is computed as the sum over a finite right transversal `S`
of `H` (`TauCeti.ContinuousRep.indDualLinearEquiv_apply`); the sum does not depend on `S`, and
`Γ`-equivariance is the invariance of such sums under right translation of the transversal
(`Subgroup.IsComplement.finsum_comp_mul_right`). In the coordinates of `S` the map is
`LinearMap.lsum`, so it is bijective.

## Main definitions

* `TauCeti.ContinuousRep.indDualIso`: `Ind_H^Γ (σ^∨) ≅ (Ind_H^Γ σ)^∨` as an isomorphism of
  continuous representations.
-/

public section

namespace Subgroup.IsComplement

section Transversal

variable {Γ M : Type*} [Group Γ] [AddCommMonoid M] {H : Subgroup Γ} {S : Set Γ}

/-- **Sums over a right transversal are invariant under right translation.** For `c : Γ → M`
invariant under left translation by `H` and a finite right transversal `S` of `H`,
`∑_{s ∈ S} c(s g) = ∑_{s ∈ S} c(s)`: both are the sum of `c` over the right cosets `H\Γ`. -/
theorem finsum_comp_mul_right (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S]
    (c : Γ → M) (hc : ∀ h ∈ H, ∀ x, c (h * x) = c x) (g : Γ) :
    ∑ᶠ s : S, c (s * g) = ∑ᶠ s : S, c s := by
  have := Fintype.ofFinite S
  have hfin : Finite (Quotient (QuotientGroup.rightRel H)) := .of_equiv _ hS.rightQuotientEquiv.symm
  have := Fintype.ofFinite (Quotient (QuotientGroup.rightRel H))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hlift : ∀ x y, QuotientGroup.rightRel H x y → c x = c y := fun x y hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy
    rw [← hc _ hxy x, inv_mul_cancel_right]
  let cbar : Quotient (QuotientGroup.rightRel H) → M := Quotient.lift c hlift
  have hmul : ∀ x y, QuotientGroup.rightRel H x y →
      QuotientGroup.rightRel H (x * g) (y * g) := fun x y hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy
  have hmul' : ∀ x y, QuotientGroup.rightRel H x y →
      QuotientGroup.rightRel H (x * g⁻¹) (y * g⁻¹) := fun x y hxy ↦ by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    simpa [mul_assoc] using hxy
  -- Right multiplication by `g` permutes the right cosets.
  let r : Quotient (QuotientGroup.rightRel H) ≃ Quotient (QuotientGroup.rightRel H) :=
    { toFun := Quotient.map (· * g) hmul
      invFun := Quotient.map (· * g⁻¹) hmul'
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp }
  have hS' (f : Quotient (QuotientGroup.rightRel H) → M) :
      ∑ s : S, f (Quotient.mk _ (s : Γ)) = ∑ q, f q :=
    Fintype.sum_equiv hS.rightQuotientEquiv.symm _ _ fun _ ↦ (rfl)
  calc ∑ s : S, c (s * g) = ∑ s : S, cbar (r (Quotient.mk _ (s : Γ))) := (rfl)
    _ = ∑ q, cbar (r q) := hS' (cbar ∘ r)
    _ = ∑ q, cbar q := r.sum_comp cbar
    _ = ∑ s : S, c s := (hS' cbar).symm

end Transversal

end Subgroup.IsComplement

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup U] [Module A U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousSMul A U] [IsModuleTopology A U] [Module.Finite A U] [Module.Projective A U]
  [TopologicalSpace (Module.Dual A U)] [IsTopologicalAddGroup (Module.Dual A U)]
  [ContinuousSMul A (Module.Dual A U)] [IsModuleTopology A (Module.Dual A U)]
  {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) {S : Set Γ}
  (hS : Subgroup.IsComplement (H : Set Γ) S) [Finite S] (σ : ContinuousRep H A U)

/-- The linear equivalence `Ind_H^Γ U^∨ ≃ (Ind_H^Γ U)^∨` of the duality pairing
`⟨φ, f⟩ = ∑_{s ∈ S} φ(s)(f(s))`, built in the coordinates of a finite right transversal `S`. -/
noncomputable def indDualLinearEquiv : indV H σ.dual ≃ₗ[A] Module.Dual A (indV H σ) :=
  haveI := Fintype.ofFinite S
  haveI := Classical.decEq S
  (indVEquivPi σ.dual hH hS).toLinearEquiv ≪≫ₗ LinearMap.lsum A (fun _ : S ↦ U) A ≪≫ₗ
    (indVEquivPi σ hH hS).toLinearEquiv.dualMap

/-- The duality pairing is the sum over the transversal, `⟨φ, f⟩ = ∑_{s ∈ S} φ(s)(f(s))`. -/
theorem indDualLinearEquiv_apply (φ : indV H σ.dual) (f : indV H σ) :
    indDualLinearEquiv hH hS σ φ f =
      ∑ᶠ s : S, (φ : C(Γ, Module.Dual A U)) s ((f : C(Γ, U)) s) := by
  let := Fintype.ofFinite S
  rw [finsum_eq_sum_of_fintype]
  simp only [indDualLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.lsum_apply]
  simp [indVEquivPi_apply]

/-- **Continuous induction commutes with duality**: for `H` open of finite index and `U` finite
projective, `Ind_H^Γ (σ^∨) ≅ (Ind_H^Γ σ)^∨` through the pairing
`⟨φ, f⟩ = ∑_{Hx ∈ H\Γ} φ(x)(f(x))`. -/
noncomputable def indDualIso [LocallyCompactSpace Γ] [Module.Finite A (indV H σ)]
    [Module.Projective A (indV H σ)] [IsModuleTopology A (indV H σ)]
    [TopologicalSpace (Module.Dual A (indV H σ))]
    [IsModuleTopology A (Module.Dual A (indV H σ))] :
    Iso (ind H σ.dual) (ind H σ).dual :=
  haveI := isModuleTopology_indV σ.dual hH hS
  Iso.ofEquiv (Representation.Equiv.mk (indDualLinearEquiv hH hS σ) fun g ↦
    LinearMap.ext fun φ ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_toRepresentation,
        dual_apply_apply, indDualLinearEquiv_apply, ind_apply_apply]
      -- Both sides sum `y ↦ φ(y)(f(y g⁻¹))` over a right transversal, translated by `g` on the
      -- left-hand side.
      have hc : ∀ h ∈ H, ∀ y, (φ : C(Γ, Module.Dual A U)) (h * y) ((f : C(Γ, U)) (h * y * g⁻¹)) =
          (φ : C(Γ, Module.Dual A U)) y ((f : C(Γ, U)) (y * g⁻¹)) := fun h hh y ↦ by
        have hφ := (mem_indV _).1 φ.property ⟨h, hh⟩ y
        have hf := (mem_indV _).1 f.property ⟨h, hh⟩ (y * g⁻¹)
        rw [← mul_assoc] at hf
        rw [hφ, hf, dual_apply_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      have := hS.finsum_comp_mul_right
        (fun y ↦ (φ : C(Γ, Module.Dual A U)) y ((f : C(Γ, U)) (y * g⁻¹))) hc g
      simp only [mul_inv_cancel_right] at this
      exact this)

end ContinuousRep

end TauCeti
