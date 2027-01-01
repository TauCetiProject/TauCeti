/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Global sections of the spectrum as an algebra

The affine global-sections isomorphism respects the algebra structure over the base spectrum.
-/

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
  [(Spec (.of A)).Over (Spec (.of k))]

/-- The global sections of an affine spectrum identify with its coordinate algebra over
the base. -/
noncomputable def ΓSpecAlgEquiv
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    Γ(Spec (.of A), ⊤) ≃ₐ[k] A := by
  let : Algebra k Γ(Spec (.of A), ⊤) := (Spec (.of A)).algebraOfOver k ⊤
  let e : A ≃ₐ[k] Γ(Spec (.of A), ⊤) := by
    have hc (r : k) : (ΓSpecRingEquiv A).symm (algebraMap k A r) =
        algebraMap k Γ(Spec (.of A), ⊤) r := by
      rw [ΓSpecRingEquiv_symm_apply]
      -- Express the structure algebra map by the top section map.
      change (ΓSpecIso (.of A)).inv (algebraMap k A r) =
        ((Spec (.of A)).baseRingToStructurePresheaf k).app (op ⊤) r
      refine (Spec.map_appTop_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap k A)) r).symm.trans ?_
      have ht : TopologicalSpace.Opens.leTop (⊤ : (Spec (.of A)).Opens) = 𝟙 _ :=
        Subsingleton.elim _ _
      simp [h, ht]
      -- The remaining map is the underlying ring homomorphism on sections.
      rfl
    refine { toRingEquiv := (ΓSpecRingEquiv A).symm, map_smul' := fun r x ↦ ?_ }
    -- Normalize the function projection of the underlying ring equivalence.
    change (ΓSpecRingEquiv A).symm (r • x) = r • (ΓSpecRingEquiv A).symm x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
  exact e.symm

/-- The algebra equivalence on global sections has the usual affine global-sections map
as its underlying ring homomorphism. -/
theorem ΓSpecAlgEquiv_symm_toRingHom
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    (ΓSpecAlgEquiv k A h).symm.toRingHom = (ΓSpecIso (.of A)).inv.hom :=
  by ext x; exact ΓSpecRingEquiv_symm_apply A x

end AlgebraicGeometry.Scheme
