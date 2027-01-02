/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Global sections of the spectrum as an algebra

The affine global-sections isomorphism respects the algebra structure over the base spectrum
when the structure map equals the spectrum map of the given algebra map.
-/

public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
  [(Spec (.of A)).Over (Spec (.of k))]

/-- The global sections of an affine spectrum identify with its coordinate algebra over the
base when the structure map equals the spectrum map of the given algebra map. -/
noncomputable def ΓSpecAlgEquiv
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    Γ(Spec (.of A), ⊤) ≃ₐ[k] A := by
  let : Algebra k Γ(Spec (.of A), ⊤) := (Spec (.of A)).algebraOfOver k ⊤
  have hc (r : k) : (ΓSpecRingEquiv A).symm (algebraMap k A r) =
      algebraMap k Γ(Spec (.of A), ⊤) r := by
    rw [ΓSpecRingEquiv_symm_apply, algebraMap_eq_baseRingToStructurePresheaf_app,
      baseRingToStructurePresheaf_app_eq_appLE, h]
    have htop : (Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop =
        (Spec.map (CommRingCat.ofHom (algebraMap k A))).appLE ⊤ ⊤ le_top :=
      (Spec.map (CommRingCat.ofHom (algebraMap k A))).app_eq_appLE
    rw [← htop]
    exact (Spec.map_appTop_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap k A)) r).symm
  exact (AlgEquiv.ofCommutes (ΓSpecRingEquiv A).symm hc).symm

/-- The inverse equivalence over the given structure map evaluates via the affine
global-sections isomorphism. -/
@[simp]
theorem ΓSpecAlgEquiv_symm_apply
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (a : A) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    (ΓSpecAlgEquiv k A h).symm a = (ΓSpecIso (.of A)).inv a :=
  ΓSpecRingEquiv_symm_apply A a

/-- The equivalence over the given structure map evaluates via the affine
global-sections isomorphism. -/
@[simp]
theorem ΓSpecAlgEquiv_apply
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (x : Γ(Spec (.of A), ⊤)) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    ΓSpecAlgEquiv k A h x = (ΓSpecIso (.of A)).hom x :=
  ΓSpecRingEquiv_apply A x

/-- The inverse algebra equivalence over the specified structure map has the usual affine
global-sections map as its underlying ring homomorphism -/
theorem ΓSpecAlgEquiv_symm_toRingHom
    (h : (Spec (.of A) ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    letI := (Spec (.of A)).algebraOfOver k ⊤
    (ΓSpecAlgEquiv k A h).symm.toRingHom = (ΓSpecIso (.of A)).inv.hom :=
  by
    ext x
    exact ΓSpecAlgEquiv_symm_apply k A h x

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.IsAffineOpen

/-- The structure map on an affine chart is induced by the base algebra map into its sections. -/
theorem fromSpec_comp_over_eq_specMap_algebraMap {k : Type u} [CommRing k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := X.algebraOfOver k U
    hU.fromSpec ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
  let := X.algebraOfOver k U
  rw [(X ↘ Spec (.of k)).fromSpec_toSpec hU]
  congr 1
  ext r
  rw [Scheme.Hom.algebraMap_sections, Scheme.algebraMap_eq_baseRingToStructurePresheaf_app,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE]

end AlgebraicGeometry.IsAffineOpen
