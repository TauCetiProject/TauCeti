/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Affine.Space
import TauCeti.Geometry.ComplexAnalyticSpace.Noetherian
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Completion
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Étale coordinates and analytification

Let `X` be a scheme locally of finite presentation over `ℂ`. Functions `z₁, …, zₙ` on an open
subscheme `U` of `X` are étale coordinates if the morphism `U ⟶ 𝔸ⁿ` which they define
(`TauCeti.LocallyOfFiniteTypeComplexScheme.coordinateHom`) is formally étale. As `X` is locally of
finite presentation, this morphism is then étale
(`TauCeti.LocallyOfFiniteTypeComplexScheme.etale_coordinateHom`). Composing its analytification with
the coordinates of `(𝔸ⁿ)^an` gives a morphism `U^an ⟶ ℂⁿ`, which on complex points is given by the
values of the `zᵢ`. This determines the local rings of `U^an`: a morphism from a complex manifold to
`U^an` is bijective on the stalks at a point as soon as the values of the `zᵢ` along it are a local
diffeomorphism at this point
(`TauCeti.complexSchemeAnalytification.stalkMap_bijective_of_isEtaleCoordinates`).

The stalk map of an unramified morphism need not be known to be surjective. It is enough that the
maximal ideal of its source generates that of its target, by Nakayama's lemma
(`TauCeti.complexSchemeAnalytification.stalkMap_bijective_of_comp_coordinates`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing
open TauCeti.SchemePointTopology
open scoped Manifold ContDiff

universe u

namespace TauCeti.LocallyOfFiniteTypeComplexScheme

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} {n : ℕ}

/-- Let `X` be locally of finite presentation over `ℂ`. The morphism `U ⟶ 𝔸ⁿ` given by étale
coordinates on `U`, which is formally étale by definition, is étale. -/
theorem etale_coordinateHom [LocallyOfFinitePresentation f] {U : X.Opens}
    {z : Fin n → Γ(X, U)} (hz : f.IsEtaleCoordinates U fun i : ULift.{0} (Fin n) ↦ z i.down) :
    Etale (coordinateHom f U z).hom.left := by
  rw [coordinateHom_hom_left]
  have : MorphismProperty.RespectsIso (@Etale.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (Scheme.Hom.property_coordinateMap_iff _ _ _).mpr hz.etale_homOfVector

end TauCeti.LocallyOfFiniteTypeComplexScheme

/-! ### Stalk maps in étale coordinates -/

namespace TauCeti.complexSchemeAnalytification

open ComplexAnalyticSpace LocallyOfFiniteTypeComplexScheme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω N]
  {n : ℕ} {W : LocallyOfFiniteTypeComplexScheme.{u}}
  (e : W ⟶ Ideal.specQuotient.{u} (⊥ : Ideal (MvPolynomial (Fin n) ℂ)))

/-- **The criterion for an isomorphism on stalks.** Let `g : N ⟶ W^an` be a morphism from a complex
manifold and `e : W ⟶ 𝔸ⁿ` a morphism whose stalk map at the image of `m` in `W` is formally
unramified. If the coordinates of `e^an ∘ g` are a local diffeomorphism at `m`, then the stalk map
of `g` at `m` is bijective: composed with that of `e^an` it is bijective, and that of `e^an`
generates the maximal ideal. -/
theorem stalkMap_bijective_of_comp_coordinates
    (g : ofManifold.{u} I N ⟶ complexSchemeAnalytification.obj W) {m : N}
    (he : (e.hom.left.stalkMap
      ((comparison W).left.base (g.hom.left.base (ULift.up m)))).hom.FormallyUnramified)
    {ζ : N → (Fin n → ℂ)}
    (hζ : ContMDiff I 𝓘(ℂ, Fin n → ℂ) ω ζ)
    (h : g ≫ complexSchemeAnalytification.map e ≫ affineSpaceCoordinates n = ofManifoldMap ζ hζ)
    (hloc : IsLocalDiffeomorphAt I 𝓘(ℂ, Fin n → ℂ) ω ζ m) :
    Function.Bijective (g.hom.left.stalkMap (ULift.up m)).hom := by
  let G := (complexSchemeAnalytification.map e ≫ affineSpaceCoordinates n).hom.left
  have h₁ : g.hom.left ≫ G = (ofManifoldMap ζ hζ).hom.left := congrArg (fun k ↦ k.hom.left) h
  have hb : Function.Bijective ((g.hom.left.stalkMap (ULift.up m)).hom.comp
      (G.stalkMap (g.hom.left.base (ULift.up m))).hom) := by
    refine (congrArg Function.Bijective
      (funext (LocallyRingedSpace.stalkMap_comp_apply g.hom.left G (ULift.up m)))).mp ?_
    rw [h₁]
    exact stalkMap_ofManifoldMap_bijective hζ hloc
  have hG : (maximalIdeal ((ofManifold.{u} 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).obj.left.presheaf.stalk
      (G.base (g.hom.left.base (ULift.up m))))).map
        (G.stalkMap (g.hom.left.base (ULift.up m))).hom = maximalIdeal _ :=
    LocallyRingedSpace.map_maximalIdeal_stalkMap_comp_eq (map_maximalIdeal_stalkMap_map _ e he) <|
      map_maximalIdeal_of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).mp
        (LocallyRingedSpace.IsOpenImmersion.stalk_iso _ _)).surjective
  have : IsLocalRing ((ofManifold.{u} I N).obj.left.presheaf.stalk (ULift.up m)) :=
    (ofManifold.{u} I N).obj.left.isLocalRing (ULift.up m)
  exact RingHom.bijective_of_bijective_comp_of_ker_le_map hb (I := maximalIdeal _)
    (hG.trans_le (ringJacobson_eq_maximalIdeal _).ge)
    ((le_maximalIdeal (RingHom.ker_ne_top _)).trans hG.ge) (IsNoetherian.noetherian _)

/-- **Étale coordinates detect isomorphisms on stalks.** Let `z` be étale coordinates on an open
subscheme `U` of a scheme `X` locally of finite presentation over `ℂ`, and `g : N ⟶ U^an` a morphism
from a complex manifold, given on points by `x : N → X(ℂ)`. If the values of `z` along `x` form a
holomorphic map `N → ℂⁿ` which is a local diffeomorphism at `m`, then the stalk map of `g` at `m` is
bijective. -/
theorem stalkMap_bijective_of_isEtaleCoordinates {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    [LocallyOfFinitePresentation f] {U : X.Opens} {z : Fin n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U fun i : ULift.{0} (Fin n) ↦ z i.down)
    (g : ofManifold.{0} I N ⟶ complexSchemeAnalytification.obj ((ofHom f).restrict U))
    {x : N → Points (R := ℂ) f} (hg : ∀ m, U.ι ((comparison ((ofHom f).restrict U)).left.base
      (g.hom.left.base (ULift.up m))) = (x m).val (closedPoint ℂ))
    (hζ : ContMDiff I 𝓘(ℂ, Fin n → ℂ) ω fun m i ↦ (x m).val.sectionValue (z i)) {m : N}
    (hx : IsLocalDiffeomorphAt I 𝓘(ℂ, Fin n → ℂ) ω
      (fun m i ↦ (x m).val.sectionValue (z i)) m) :
    Function.Bijective (g.hom.left.stalkMap (ULift.up m)).hom := by
  have := etale_coordinateHom hz
  refine stalkMap_bijective_of_comp_coordinates (coordinateHom f U z) g
    (FormallyUnramified.stalkMap _ _) hζ
    (ObjectProperty.hom_ext _ (holomorphicStructureSheaf.hom_ext_of_base_eq ?_)) hx
  ext ⟨m⟩ : 1
  -- the point `x m` of `X` comes from a point `y` of `U`, where the sections have the same values
  obtain ⟨y, hy⟩ := (mem_range_map_iff_closedPoint U.ι rfl (x m)).mpr <| by
    rw [U.opensRange_ι, ← hg m]
    exact Subtype.property _
  have hyz (i : Fin n) :
      y.val.sectionValue (U.topIso.inv (z i)) = (x m).val.sectionValue (z i) := by
    rw [← hy, map_val, Scheme.Hom.sectionValue_comp_ι, Scheme.Hom.sectionValue_top]
  refine (affineSpaceCoordinates_base_eq fun P hP ↦ ?_).trans
    (ofManifoldMap_hom_left_base_apply _ hζ m).symm
  have h₁ := comparison_base_map_base (coordinateHom f U z) (g.hom.left.base (ULift.up m))
  have hyx : U.ι (y.val (closedPoint ℂ)) = (x m).val (closedPoint ℂ) := by
    rw [← hy, map_val]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  rw [U.ι.injective ((hg m).trans hyx.symm), coordinateHom_hom_left] at h₁
  have h₂ := (Scheme.Hom.coordinateMap_mem_basicOpen_iff (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) y
    P).mp (h₁ ▸ hP)
  simp only [hyz] at h₂
  exact h₂

end TauCeti.complexSchemeAnalytification
