/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.OfEq
import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSubmodule
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-!
# Kernels of pulled-back epimorphisms over affine opens

Let `p : F ⟶ M` be an epimorphism of quasi-coherent modules on a scheme `T` and let `h : T' ⟶ T`.
Over affine opens `V` of `T` and `V' ≤ h⁻¹ V` of `T'`, the kernel of `h^* p` over `V'` is spanned by
the pullbacks of the kernel of `p` over `V`. Pullback is right exact, so no flatness is needed when
`p` is an epimorphism. For arbitrary morphisms and flat pullback see
`TauCeti.AlgebraicGeometry.Modules.Pullback.KernelSections`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_pullback_map_eq_span_image`: the kernel of `h^* p`
  over `V'` is spanned by the pullbacks of the kernel of `p` over `V`.
* `AlgebraicGeometry.Scheme.Modules.Hom.ker_appₗ_pullbackOfEq_eq_span_image`: the same for the
  pullback `AlgebraicGeometry.Scheme.Modules.Hom.pullbackOfEq` of a quotient of `g^* E`.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X T T' : Scheme.{u}} {F M : T.Modules}

/-- **The kernel of a pulled-back epimorphism over an affine open.** Let `p : F ⟶ M` be an
epimorphism of quasi-coherent modules on `T` and let `h : T' ⟶ T`. Over affine opens `V` of `T` and
`V' ≤ h⁻¹ V` of `T'`, the kernel of `h^* p` is spanned by the pullbacks of the sections in the
kernel of `p`. -/
theorem ker_appₗ_pullback_map_eq_span_image [F.IsQuasicoherent] [M.IsQuasicoherent] (p : F ⟶ M)
    [Epi p] (h : T' ⟶ T) {V : T.Opens} (hV : IsAffineOpen V) {V' : T'.Opens}
    (hV' : IsAffineOpen V') (hV'V : V' ≤ h ⁻¹ᵁ V) :
    LinearMap.ker (((pullback h).map p).appₗ V') =
      Submodule.span Γ(T', V') (h.pullbackSectionsLE F V V' hV'V '' LinearMap.ker (p.appₗ V)) := by
  -- On affine opens, the kernel of `q` is the image of `kernel.ι q`.
  have hker {Y : Scheme.{u}} {F M : Y.Modules} [F.IsQuasicoherent] [M.IsQuasicoherent] (q : F ⟶ M)
      (A : Y.affineOpens) : LinearMap.ker (q.appₗ A) = (kernel.ι q).affineRange.submodule A := by
    rw [affineRange_submodule]
    exact LinearMap.exact_iff.mp (by
      simpa only [coe_appₗ] using
        exact_app_of_isAffineOpen (ShortComplex.exact_kernel q) A A.property)
  have H := AffineSubmoduleData.IsPullbackAlong.of_ker_appₗ_eq (φ := 𝟙 ((pullback h).obj F))
    (hker p) (hker ((pullback h).map p)) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  rw [hker _ ⟨V', hV'⟩, H.submodule_eq_span (A := ⟨V, hV⟩) hV'V, hker p ⟨V, hV⟩]
  simp

variable {E : X.Modules} {g : T ⟶ X} {g' : T' ⟶ X} {h : T' ⟶ T}

/-- **The kernel of the pullback of a quotient of `g^* E` over an affine open.** Let `p : g^* E ⟶ M`
be an epi, with `g^* E` and `M` quasi-coherent, and let `h ≫ g = g'`. Over affine opens `V` of
`T` and `V' ≤ h⁻¹ V` of `T'`, the kernel of the pullback `g'^* E ⟶ h^* M` of `p` is spanned by the
pullbacks of the sections in the kernel of `p`, carried to `g'^* E` by `h^* g^* E ≅ g'^* E`. -/
theorem ker_appₗ_pullbackOfEq_eq_span_image
    [((pullback g).obj E).IsQuasicoherent] [M.IsQuasicoherent]
    (hg : h ≫ g = g') (p : (pullback g).obj E ⟶ M) [Epi p] {V : T.Opens} (hV : IsAffineOpen V)
    {V' : T'.Opens} (hV' : IsAffineOpen V') (hV'V : V' ≤ h ⁻¹ᵁ V) :
    LinearMap.ker ((p.pullbackOfEq hg).appₗ V') = Submodule.span Γ(T', V')
      ((fun s ↦ ((pullbackComp h g ≪≫ pullbackCongr hg).hom.app E).app V'
        (h.pullbackSectionsLE _ V V' hV'V s)) '' LinearMap.ker (p.appₗ V)) := by
  subst hg
  have hcomp : (pullbackComp h g).hom.app E ≫ p.pullbackOfEq rfl = (pullback h).map p := by
    rw [pullbackOfEq_rfl, Iso.hom_inv_id_app_assoc]
  have hsurj : Function.Surjective (((pullbackComp h g).hom.app E).appₗ V') := by
    rw [coe_appₗ]
    exact (ConcreteCategory.bijective_of_isIso _).surjective
  rw [← Submodule.map_comap_eq_of_surjective hsurj (LinearMap.ker _), ← LinearMap.ker_comp,
    ← appₗ_comp, hcomp]
  rw [ker_appₗ_pullback_map_eq_span_image p h hV hV' hV'V, Submodule.map_span, Set.image_image]
  simp

end AlgebraicGeometry.Scheme.Modules.Hom
