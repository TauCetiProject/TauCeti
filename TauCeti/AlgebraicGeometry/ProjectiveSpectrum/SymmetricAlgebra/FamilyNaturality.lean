/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.ParameterMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FamilyLinearAction

/-!
# Parameter naturality of projective linear families

An intertwining relation between linear automorphisms over two parameter algebras induces
a commuting square on the scheme fiber products with projective space. This lets universal
families of projective transformations specialize along arbitrary algebra maps, including
maps between nonreduced algebras.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f.
-/

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace AlgebraicGeometry.Proj

universe u

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (M : Type u) [AddCommMonoid M] [Module R M]

/-- Intertwining linear automorphisms give natural projective families over parameter change. -/
@[reassoc]
theorem symmetricAlgebraFamilyAut_naturality (φ : S →ₐ[R] T)
    (e : (S ⊗[R] M) ≃ₗ[S] (S ⊗[R] M))
    (d : (T ⊗[R] M) ≃ₗ[T] (T ⊗[R] M))
    (h : ∀ z, LinearMap.rTensor M φ.toLinearMap (e z) =
      d (LinearMap.rTensor M φ.toLinearMap z)) :
    pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
        (by simp) (by
          rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap.symm) ≫
        (symmetricAlgebraFamilyAut R S M e).asIso.hom =
      (symmetricAlgebraFamilyAut R T M d).asIso.hom ≫
        pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
          (by simp) (by
            rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap.symm) := by
  have hinv (z : S ⊗[R] M) : LinearMap.rTensor M φ.toLinearMap (e.symm z) =
      d.symm (LinearMap.rTensor M φ.toLinearMap z) := by
    apply d.injective
    simpa using (h (e.symm z)).symm
  apply (cancel_epi (symmetricAlgebraBaseChangeIso R T M).hom).mp
  rw [symmetricAlgebraFamilyAut_apply, symmetricAlgebraFamilyAut_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← symmetricAlgebraParameterMap_baseChangeIso_assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [symmetricAlgebraParameterMap_mapIso_assoc M φ e.symm d.symm hinv,
    symmetricAlgebraParameterMap_baseChangeIso]

end AlgebraicGeometry.Proj
