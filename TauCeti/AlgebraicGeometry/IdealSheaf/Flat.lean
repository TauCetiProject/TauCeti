/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.Flat.QuotientRegular

/-!
# Ideal sheaves and flatness

Pullback of ideal sheaves along a flat morphism preserves binary intersections, that is, unions
of closed subschemes (`AlgebraicGeometry.Scheme.IdealSheafData.comap_inf_of_flat`).

For a locally principal denominator, flatness of a closed subscheme and its intersection with
the denominator implies flatness of the colon subscheme. The ideal sheaves need not be Cartier.
The affine reduction adapts the product-flatness argument of the Tau Ceti contributors in
`TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum`.

Along a flat morphism that is surjective on stalks, such as the base change of
`Spec 𝒪_{S,s} ⟶ S`, reduced closed subschemes pull back to reduced closed subschemes, so vanishing
ideals pull back to vanishing ideals
(`Scheme.IdealSheafData.comap_vanishingIdeal_of_flat_of_surjectiveOnStalks`). Along a flat
preimmersion, the reduced closure of a point pulls back to the reduced closure of each of its
preimages
(`Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply_of_flat_of_isPreimmersion`).
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X S : Scheme.{u}}

/-- Pullback along a flat morphism preserves intersections of ideal sheaves: the inverse image of
the union `V(I ⊓ J)` of two closed subschemes is the union of their inverse images. This applies
in particular to open immersions. -/
@[simp]
theorem comap_inf_of_flat (I J : S.IdealSheafData) (f : X ⟶ S) [Flat f] :
    (I ⊓ J).comap f = I.comap f ⊓ J.comap f := by
  refine ext_of_iSup_eq_top
    (fun V : {V : X.affineOpens // ∃ U : S.affineOpens, V.val ≤ f ⁻¹ᵁ U.val} ↦ V.val)
    f.iSup_affineOpens_le_preimage_eq_top ?_
  rintro ⟨V, U, h⟩
  simp only [ideal_inf, Pi.inf_apply, ideal_comap_of_le _ f U V h]
  algebraize [(f.appLE U V h).hom]
  have : Module.Flat Γ(S, U) Γ(X, V) := f.flat_appLE U.property V.property h
  exact Module.Flat.map_algebraMap_inf (I.ideal U) (J.ideal U)

/-- The residual closed subscheme is flat when the denominator is locally principal and
both the original subscheme and its intersection with the denominator are flat over the base.
Neither regularity of the equations nor containment of the ideal sheaves is required. -/
theorem flat_colon_subschemeι_comp (D E : X.IdealSheafData) (f : X ⟶ S)
    (hE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧
      ∃ a : Γ(X, U), E.ideal U = Ideal.span {a})
    [Flat (D.subschemeι ≫ f)] [Flat ((D ⊔ E).subschemeι ≫ f)] :
    Flat ((D.colon E).subschemeι ≫ f) := by
  have := E.locallyOfFinitePresentation_subschemeι_of_locallyPrincipal hE
  apply (D.colon E).flat_subschemeι_comp_of_forall_exists f
  intro W x hxW
  obtain ⟨U, hUW, hxU, v, hEv⟩ :=
    E.exists_eq_span_singleton_le_of_locallyPrincipal hE (f ⁻¹ᵁ W.val) hxW
  refine ⟨U, hUW, hxU, ?_⟩
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  have : Module.Flat Γ(S, W) (Γ(X, U) ⧸ D.ideal U) :=
    (Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff f W U hUW _).mp
      (D.flat_appLE_comp_ofHom_quotient_mk f W.property U hUW)
  have hflat := (Scheme.Hom.flat_appLE_comp_ofHom_quotient_mk_iff f W U hUW _).mp
    ((D ⊔ E).flat_appLE_comp_ofHom_quotient_mk f W.property U hUW)
  rw [ideal_sup, Pi.sup_apply, hEv] at hflat
  have : Module.Flat Γ(S, W) (Γ(X, U) ⧸ (D.ideal U ⊔ Ideal.span {v})) := hflat
  rw [ideal_colon D E (E.fg_ideal), hEv, Ideal.colon_span]
  exact Ideal.flat_quotient_colon_span_singleton (R := Γ(S, W)) (D.ideal U) v

/-- **Vanishing ideals pull back to vanishing ideals along a flat morphism surjective on stalks.**
For such a `g : Y ⟶ Y'`, the vanishing ideal of a closed subset `Z` of `Y'` pulls back along `g`
to the vanishing ideal of `g ⁻¹' Z`. The closed subscheme it cuts out is the base change along `g`
of the reduced closed subscheme on `Z`, so it is reduced. -/
theorem comap_vanishingIdeal_of_flat_of_surjectiveOnStalks {Y Y' : Scheme.{u}} (g : Y ⟶ Y') [Flat g]
    [SurjectiveOnStalks g] (Z : Closeds Y') :
    (vanishingIdeal Z).comap g = vanishingIdeal ⟨g ⁻¹' Z, Z.isClosed'.preimage g.continuous⟩ := by
  set I := vanishingIdeal Z
  have hI := I.isPullback_comap_subschemeι g
  have : Flat (subschemeMap (I.comap g) I g (I.le_map_comap g)) :=
    MorphismProperty.of_isPullback hI inferInstance
  have : SurjectiveOnStalks (subschemeMap (I.comap g) I g (I.le_map_comap g)) :=
    MorphismProperty.of_isPullback hI inferInstance
  have : IsReduced (I.comap g).subscheme :=
    (subschemeMap (I.comap g) I g (I.le_map_comap g)).isReduced_of_flat_of_surjectiveOnStalks
  rw [← (I.comap g).vanishingIdeal_support_of_isReduced]
  congr 1
  ext z
  simp [support_comap, I]

/-- Along a flat preimmersion `g`, the vanishing ideal of the closure of `g y` pulls back to the
vanishing ideal of the closure of `y`. -/
@[simp low]
theorem comap_vanishingIdeal_closure_singleton_apply_of_flat_of_isPreimmersion {Y Y' : Scheme.{u}}
    (g : Y ⟶ Y') [Flat g] [IsPreimmersion g] (y : Y) :
    (vanishingIdeal ⟨closure {g y}, isClosed_closure⟩).comap g =
      vanishingIdeal ⟨closure {y}, isClosed_closure⟩ := by
  rw [comap_vanishingIdeal_of_flat_of_surjectiveOnStalks]
  congr 1
  ext z
  simp only [Closeds.coe_mk, g.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton]

end AlgebraicGeometry.Scheme.IdealSheafData
