/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import Mathlib.Tactic.Group

/-!
# Comparing homomorphisms of group extensions

For homomorphisms over the same quotient agreeing on the kernel, the ratio formula for the
difference of the induced sections holds for arbitrary kernels. The cocycle law requires the
target extension to induce the given action on its kernel. For an abelian target kernel,
`GroupExtension.InducesAction.exists_unique_cocycle_of_comp_inl_eq` identifies their difference
with a unique
multiplicative 1-cocycle when the target extension induces the given action on its abelian kernel.
Under the same action hypothesis,
`GroupExtension.InducesAction.exists_hom_of_isMulCocycle₁` constructs the
second homomorphism from the first and a cocycle.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.8.
-/

public section

open groupCohomology

namespace GroupExtension

section
variable {Γ A B E E' : Type*} [Group Γ] [Group A] [Group B] [Group E] [Group E']
  {S : GroupExtension A E Γ} {T : GroupExtension B E' Γ} (σ : S.Section)
  (φ φ' : E →* E') (hφ : ∀ a, φ (S.inl a) = φ' (S.inl a))
  (hr : T.rightHom.comp φ = S.rightHom) (hr' : T.rightHom.comp φ' = S.rightHom)

include hφ in
/-- For maps over the quotient agreeing on the kernel, the difference of the induced
sections at the image of `x` equals the ratio of the two values at `x`. -/
theorem Section.inl_sectionDiff_monoidHomComp (x : E) :
    T.inl (TauCeti.GroupExtension.sectionDiff (σ.monoidHomComp φ' hr')
      (σ.monoidHomComp φ hr) (S.rightHom x)) = φ' x * (φ x)⁻¹ := by
  rw [TauCeti.GroupExtension.inl_sectionDiff, Section.monoidHomComp_apply,
    Section.monoidHomComp_apply]
  exact S.mul_inv_eq_of_rightHom_eq (e := φ) (e' := φ') hφ (σ.rightHom_section _)

include hφ in
/-- If the target induces the action on its kernel, the difference of the induced
sections satisfies the multiplicative cocycle law. -/
theorem Section.sectionDiff_monoidHomComp_mul [MulDistribMulAction Γ B]
    (hT : T.InducesAction) (g h : Γ) :
    let u := TauCeti.GroupExtension.sectionDiff (σ.monoidHomComp φ' hr') (σ.monoidHomComp φ hr)
    u (g * h) = u g * g • u h := by
  have hd := σ.inl_sectionDiff_monoidHomComp φ φ' hφ hr hr'
  obtain ⟨x, rfl⟩ := S.rightHom_surjective g
  obtain ⟨y, rfl⟩ := S.rightHom_surjective h
  have hx : T.rightHom (φ x) = S.rightHom x := DFunLike.congr_fun hr x
  apply T.inl_injective
  rw [← map_mul, hd, map_mul T.inl, hd, ← hx, hT.inl_smul, hd, map_mul, map_mul]
  group

end

variable {Γ A B E E' : Type*} [Group Γ] [Group A] [CommGroup B] [Group E] [Group E']
  [MulDistribMulAction Γ B] {S : GroupExtension A E Γ} {T : GroupExtension B E' Γ}

/-- For a map over the quotient and a target inducing the given action, the product of two
twisted values has kernel factor given by the ordered product in the cocycle law. -/
private theorem twist_product (hT : T.InducesAction) (φ : E →* E')
    (hr : T.rightHom.comp φ = S.rightHom) (u : Γ → B) (x y : E) :
    (T.inl (u (S.rightHom x)) * φ x) * (T.inl (u (S.rightHom y)) * φ y) =
      T.inl (S.rightHom x • u (S.rightHom y) * u (S.rightHom x)) * φ (x * y) := by
  have hx : T.rightHom (φ x) = S.rightHom x := DFunLike.congr_fun hr x
  rw [mul_comm (S.rightHom x • u (S.rightHom y)), map_mul T.inl, ← hx]
  rw [← (T.inducesAction_iff.mp hT) (φ x) (u (S.rightHom y)), inl_conjAct_comm, map_mul φ]
  group

/-- Two homomorphisms over the identity of the quotient with equal kernel restrictions
differ by left multiplication by a unique 1-cocycle, if the target induces the given action. -/
theorem InducesAction.exists_unique_cocycle_of_comp_inl_eq (hT : T.InducesAction) (φ φ' : E →* E')
    (hφ : φ.comp S.inl = φ'.comp S.inl)
    (hr : T.rightHom.comp φ = S.rightHom) (hr' : T.rightHom.comp φ' = S.rightHom) :
    ∃! u : {u : Γ → B // IsMulCocycle₁ u}, ∀ e, φ' e = T.inl (u.val (S.rightHom e)) * φ e := by
  -- The section comparison, cocycle law and uniqueness use the same choice of section.
  let σ := S.surjInvRightHom
  let u := TauCeti.GroupExtension.sectionDiff (σ.monoidHomComp φ' hr') (σ.monoidHomComp φ hr)
  have he (e : E) : φ' e = T.inl (u (S.rightHom e)) * φ e := by
    exact mul_inv_eq_iff_eq_mul.mp
      (σ.inl_sectionDiff_monoidHomComp φ φ' (DFunLike.congr_fun hφ) hr hr' e).symm
  have hc : IsMulCocycle₁ u := by
    intro g h
    rw [mul_comm (g • u h)]
    exact σ.sectionDiff_monoidHomComp_mul φ φ' (DFunLike.congr_fun hφ) hr hr' hT g h
  refine ⟨⟨u, hc⟩, he, ?_⟩
  intro v hv
  apply Subtype.ext
  funext g
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  exact T.inl_injective (mul_right_cancel ((hv e).symm.trans (he e)))

/-- For an extension inducing the given action, twisting a homomorphism over the identity
of the quotient by a multiplicative 1-cocycle preserves the quotient and kernel maps. -/
theorem InducesAction.exists_hom_of_isMulCocycle₁ (hT : T.InducesAction) (φ : E →* E')
    (hr : T.rightHom.comp φ = S.rightHom)
    {u : Γ → B} (hu : IsMulCocycle₁ u) :
    ∃ φ' : E →* E', φ'.comp S.inl = φ.comp S.inl ∧ T.rightHom.comp φ' = S.rightHom ∧
      ∀ e, φ' e = T.inl (u (S.rightHom e)) * φ e := by
  let ψ : E →* E' := MonoidHom.mk' (fun e ↦ T.inl (u (S.rightHom e)) * φ e) fun x y ↦ by
    rw [map_mul S.rightHom, hu _ _]
    exact (twist_product hT φ hr u x y).symm
  refine ⟨ψ, ?_, ?_, fun _ ↦ (rfl)⟩
  · apply MonoidHom.ext
    intro a
    simp [ψ, map_one_of_isMulCocycle₁ hu]
  · apply MonoidHom.ext
    intro e
    rw [← hr]
    simp [ψ]

end GroupExtension
