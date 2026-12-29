/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BasicOpen
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Flat
import TauCeti.AlgebraicGeometry.Normalization.Proper
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection

/-!
# Flatness over the base of the normalization of a projective bundle in a scheme

Let `E` be a quasi-coherent sheaf on a scheme `S`, with projective bundle `π : P(E) ⟶ S`, and let
`g : X ⟶ P(E)` be a quasi-separated and universally closed morphism such that `g ≫ π : X ⟶ S` is
quasi-compact, with its factorization

`X ⟶ X' ⟶ P(E)`

through the normalization `X'` of `P(E)` in `X` (`AlgebraicGeometry.Scheme.Hom.normalization`).
For `g` proper this is the Stein factorization of `g`, and `X' = Spec (g_* 𝒪_X)`.

The scheme `X'` is covered by the preimages of the standard opens `D₊(e)` of the bundle, for `e` a
section of `E` over an affine open `U` of `S`. These preimages are affine, and the functions on
one of them are the functions on its preimage in `X`, which is the nonvanishing locus of the
section `g^* τ(e)` of `g^* 𝒪(1)` over the preimage of `U`. So the criterion
`AlgebraicGeometry.Scheme.Modules.flat_comp_map_nonvanishingLocus` applies: `X'` is flat over `S`
as soon as, for every member `U` of a cover of `S` by affine opens, the sections over the preimage
of `U` of infinitely many powers of `g^* 𝒪(1)`, depending on `U`, are flat over `Γ(U, 𝒪_S)`.

This is the argument of the proof of Hartshorne, Theorem III.9.9 (a coherent sheaf on a projective
scheme over a Noetherian affine base is flat over the base when the modules of sections of its high
twists are), applied to the sheaf `g_* 𝒪_X` on the bundle, which here is only quasi-coherent, and
stated on `X`, where no projection formula for `g` is needed.

## Main result

* `AlgebraicGeometry.Scheme.Modules.flat_fromNormalization_comp_projection`: the flatness above.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, the proof of Theorem III.9.9.
* The Stacks Project, Tag 03H0, for the Stein factorization.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} (E : S.Modules) [E.IsQuasicoherent] {X : Scheme.{u}}
  (g : X ⟶ projectiveBundle S E) {f : X ⟶ S} (hf : g ≫ projectiveBundle.projection S E = f)
  {M : X.Modules}
  (α : (Scheme.Modules.pullback g).obj (projectiveBundle.twistingSheaf S E 1).obj ≅ M)

include hf α in
/-- The functions on the preimage in `X` of a standard open `D₊(e)` of the bundle, for `e` a
section of `E` over an open `U` of `S` whose preimage in `X` is quasi-compact and quasi-separated,
are flat over `Γ(U, 𝒪_S)` when the sections of infinitely many powers of `g^* 𝒪(1)` over the
preimage of `U` are. The morphism to `S` and the open of `X` are given up to equality. -/
private theorem flat_appLE_preimage_basicOpen {U : S.Opens} (e : Γ(E, U))
    (hc : IsCompact (f ⁻¹ᵁ U : Set X)) (hs : IsQuasiSeparated (f ⁻¹ᵁ U : Set X))
    (h : ∃ᶠ n in Filter.atTop,
      letI := Module.compHom Γ(tensorPow M n, f ⁻¹ᵁ U) (f.app U).hom
      Module.Flat Γ(S, U) Γ(tensorPow M n, f ⁻¹ᵁ U))
    {f' : X ⟶ S} (hf' : f' = f) {W : X.Opens}
    (hW : W = g ⁻¹ᵁ projectiveBundle.basicOpen S E U e) (hWU : W ≤ f' ⁻¹ᵁ U) :
    (f'.appLE U W hWU).hom.Flat := by
  subst hf hf'
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso α inferInstance
  -- The preimage of `D₊(e)` is the nonvanishing locus of the section of `M` given by `e`, over
  -- the preimage of `U`.
  have hD := (projectiveBundle.preimage_basicOpen S E g U e).trans
    (Scheme.Modules.nonvanishingLocus_hom_app α _).symm
  refine (Scheme.Hom.appLE_congr _ hWU rfl (hW.trans hD) fun φ ↦ φ.hom.Flat).mpr ?_
  rw [Scheme.Hom.appLE, CommRingCat.hom_comp]
  exact Scheme.Modules.flat_comp_map_nonvanishingLocus hc hs _ _ h

include hf α in
/-- **The normalization of a projective bundle in a scheme is flat over the base when the sections
of infinitely many powers of the pullback of `𝒪(1)` are.** Let `g : X ⟶ P(E)` be a quasi-separated
and universally closed morphism to the projective bundle of a quasi-coherent sheaf `E` on `S`, such
that `f = g ≫ π : X ⟶ S` is quasi-compact, and let `M` be a sheaf of modules on `X` isomorphic to
`g^* 𝒪(1)`. Suppose that `S` is covered by affine opens `U i` such that, for each `i`, there are
infinitely many `n` for which the sections of `Mⁿ` over `f⁻¹ (U i)` form a flat module over
`Γ(U i, 𝒪_S)`, acting through `f`. Then the normalization of `P(E)` in `X` is flat over `S`. -/
theorem flat_fromNormalization_comp_projection [QuasiCompact f] [QuasiSeparated g]
    [UniversallyClosed g]
    {ι : Sort*} (U : ι → S.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, ∃ᶠ n in Filter.atTop,
      letI := Module.compHom Γ(tensorPow M n, f ⁻¹ᵁ U i) (f.app (U i)).hom
      Module.Flat Γ(S, U i) Γ(tensorPow M n, f ⁻¹ᵁ U i)) :
    Flat (g.fromNormalization ≫ projectiveBundle.projection S E) := by
  rw [HasRingHomProperty.iff_exists_appLE (P := @Flat)
    (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.Flat.holdsForLocalizationAway).left]
  intro y
  -- The point `y` lies over some `U i`, and there over a standard open `D₊(e)` of the bundle.
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    (hcov.ge (Opens.mem_top (projectiveBundle.projection S E (g.fromNormalization y))))
  obtain ⟨e, hy⟩ := Opens.mem_iSup.mp
    ((S.iSup_projectiveBundleBasicOpen_eq_preimage E ⟨U i, hU i⟩).ge hi)
  let V := g.fromNormalization ⁻¹ᵁ projectiveBundle.basicOpen S E (U i) e
  have hV : IsAffineOpen V :=
    (projectiveBundle.isAffineOpen_basicOpen S E ⟨U i, hU i⟩ e).preimage g.fromNormalization
  have hVU : V ≤ (g.fromNormalization ≫ projectiveBundle.projection S E) ⁻¹ᵁ U i :=
    fun z hz ↦ projectiveBundle.basicOpen_le S E _ e hz
  refine ⟨⟨U i, hU i⟩, ⟨V, hV⟩, hy, hVU, ?_⟩
  -- The functions on its preimage in the normalization are the functions on its preimage in `X`.
  have := g.isIso_app_toNormalization V
  rw [← RingHom.Flat.comp_iff_of_bijective_left (g := (g.toNormalization.app V).hom)
    ((ConcreteCategory.isIso_iff_bijective _).mp this), ← CommRingCat.hom_comp,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  -- The morphism `f` is quasi-separated because the bundle is separated over `S`.
  have : QuasiSeparated f := by
    rw [← hf]
    infer_instance
  refine flat_appLE_preimage_basicOpen E g hf α e (f.isCompact_preimage (hU i).isCompact)
    (f.isQuasiSeparated_preimage (hU i).isQuasiSeparated) (h i)
    ((g.toNormalization_fromNormalization_assoc _).trans hf) ?_ _
  rw [← Scheme.Hom.comp_preimage, g.toNormalization_fromNormalization]

end AlgebraicGeometry.Scheme.Modules
