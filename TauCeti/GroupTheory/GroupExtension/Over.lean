/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.GroupTheory.GroupExtension.Gauge
import TauCeti.GroupTheory.GroupExtension.KernelMap.Basic
import TauCeti.GroupTheory.GroupExtension.Lift
import Mathlib.Tactic.Group

/-!
# Comparing homomorphisms of group extensions

For two homomorphisms over the same quotient and with the same restriction to the kernel,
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
    obtain ⟨a, ha⟩ := σ.exists_eq_inl_mul_section e
    let b := S.kernelMap T φ hr a
    have hb : T.inl b = φ (S.inl a) := S.inl_kernelMap T φ hr a
    have h₂ : φ' (S.inl a) = T.inl b := (DFunLike.congr_fun hφ a).symm.trans hb.symm
    have hs' : T.inl (u (S.rightHom e)) * φ (σ (S.rightHom e)) = φ' (σ (S.rightHom e)) := by
      simpa only [u, Section.gauge_apply, Section.monoidHomComp_apply] using
        DFunLike.congr_fun (Section.gauge_sectionDiff (σ.monoidHomComp φ hr)
          (σ.monoidHomComp φ' hr')) (S.rightHom e)
    calc
      φ' e = T.inl b * φ' (σ (S.rightHom e)) := by
        rw [ha, map_mul φ', h₂]
        simp only [map_mul S.rightHom, S.rightHom_inl, Section.rightHom_section, one_mul]
      _ = T.inl b * (T.inl (u (S.rightHom e)) * φ (σ (S.rightHom e))) := by rw [hs']
      _ = T.inl (u (S.rightHom e)) * (T.inl b * φ (σ (S.rightHom e))) := by
        rw [← mul_assoc, ← map_mul T.inl, mul_comm b, map_mul T.inl, mul_assoc]
      _ = T.inl (u (S.rightHom e)) * φ e := by
        rw [ha, map_mul φ, ← hb]
        simp only [map_mul S.rightHom, S.rightHom_inl, Section.rightHom_section, one_mul]
  have hc : IsMulCocycle₁ u := by
    intro g h
    obtain ⟨x, rfl⟩ := S.rightHom_surjective g
    obtain ⟨y, rfl⟩ := S.rightHom_surjective h
    apply T.inl_injective
    apply mul_right_cancel (b := φ (x * y))
    rw [← map_mul S.rightHom, ← he, map_mul φ', he x, he y]
    exact twist_product hT φ hr u x y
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
