/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
import TauCeti.AlgebraicGeometry.Over.Opens.Product
import TauCeti.CategoryTheory.Limits.MorphismProperty

/-!
# Ample line bundles on subschemes of finite products

Let `Y i` be finitely many schemes over an affine scheme `S`, each with an ample line bundle `L i`.
The external tensor product of the `L i` is ample on the product of the `Y i` over `S`, and so is
its restriction to every closed subscheme. This file states this for a scheme `X` with morphisms
`f i : X ⟶ Y i` over `S` whose joint morphism to the product is affine: then `⨂ᵢ (f i)^* (L i)` is
ample on `X`.

Given a point `x` of `X`, choose sections `s i` of positive powers of the `L i` that do not vanish
at `f i x`, with affine nonvanishing loci `U i`. The product of suitable powers of their pullbacks
is a section of a power of `⨂ᵢ (f i)^* (L i)` whose nonvanishing locus is the intersection of the
inverse images of the `U i`. This is the inverse image of the product of the `U i`, which is an
affine open of the product of the `Y i`.

## Main result

* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_prod_pullback`: the product of the pullbacks of
  ample classes along morphisms with affine joint morphism is ample.

## References

* [The Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS), for ample invertible
  sheaves.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- **Products of pullbacks of ample classes.** Let `f i : X ⟶ Y i` be finitely many morphisms over
an affine scheme `S` whose joint morphism `X ⟶ ∏ᶜ Y` is affine, for instance a closed immersion.
If `a i` is an ample class on `Y i` for every `i`, then the product of the
pullbacks of the `a i` is ample on `X`. -/
theorem isAmple_prod_pullback {S : Scheme.{u}} [IsAffine S] {ι : Type*} [Fintype ι]
    {X : Over S} {Y : ι → Over S} (f : ∀ i, X ⟶ Y i)
    [IsAffineHom (Pi.lift f).left] {a : ∀ i, LineBundleClass (Y i).left}
    (ha : ∀ i, (a i).IsAmple) : (∏ i, LineBundleClass.pullback (f i).left (a i)).IsAmple where
  compactSpace := by
    have (i : ι) : CompactSpace (Y i).left := (ha i).compactSpace
    have : QuasiCompact (∏ᶜ Y).hom :=
      -- Instance search does not find this for a class of morphisms such as `@QuasiCompact`.
      have := Over.isClosedUnderFiniteProducts @QuasiCompact (X := S)
      (MorphismProperty.overObj @QuasiCompact).prop_product fun i ↦
        (quasiCompact_iff_compactSpace (f := (Y i).hom)).mpr inferInstance
    have := QuasiCompact.compactSpace_of_compactSpace (∏ᶜ Y).hom
    exact QuasiCompact.compactSpace_of_compactSpace (Pi.lift f).left
  exists_isAffineOpen_nonvanishingLocus x := by
    choose n hn L hL s hx hs using fun i ↦
      (ha i).exists_isAffineOpen_nonvanishingLocus ((f i).left x)
    -- `InvertibleSheaf.pullback_obj_obj` identifies the underlying sheaves definitionally;
    -- `Scheme.Hom.preimage_top` identifies the domains of the pulled-back global sections.
    let s' (i : ι) : Γ(((InvertibleSheaf.pullback (f i).left).obj (L i)).obj, ⊤) :=
      (f i).left.pullbackSections (L i).obj ⊤ (s i)
    have hs' (i : ι) : ((InvertibleSheaf.pullback (f i).left).obj (L i)).obj.nonvanishingLocus
        (s' i) = (f i).left ⁻¹ᵁ (L i).obj.nonvanishingLocus (s i) :=
      (f i).left.nonvanishingLocus_pullbackSections (s i)
    obtain ⟨m, hm, K, hK, u, hu⟩ :=
      InvertibleSheaf.exists_nonvanishingLocus_eq_inf_iInf_of_mk_eq_pow hn
        (fun i ↦ by rw [← pullback_mk, hL, pullback_pow]) s'
    refine ⟨m, hm, K, hK, u, ?_, ?_⟩ <;> rw [hu, top_inf_eq] <;> simp only [hs']
    · rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      exact hx
    · exact IsAffineOpen.iInf_preimage f hs

end TauCeti.AlgebraicGeometry.LineBundleClass
