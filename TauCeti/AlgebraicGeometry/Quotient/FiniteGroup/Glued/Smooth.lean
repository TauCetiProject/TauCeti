/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.OverBase
import Mathlib.CategoryTheory.Limits.Over
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.Invariant.RegularParameter.Flat
import TauCeti.RingTheory.Smooth.CotangentRank

/-!
# Smoothness of finite quotients of smooth relative curves

Let `S` be a locally Noetherian scheme with regular local rings, `X` a smooth relative curve over
`S`, and `G` a finite group acting on `X` by automorphisms over `S`. Then the quotient `X/G` is
again a smooth relative curve over `S`. The order of `G` need not be invertible on `S`, and `G` may
have fixed points.

The projection `X ⟶ X/G` is flat, since smooth algebras of relative dimension one over a regular
ring are flat over their invariants (`TauCeti.Algebra.IsInvariant.flat_of_smooth`). It is also
finite, surjective and locally of finite presentation, and smoothness descends along such morphisms
on the source.

Regularity of the total space `X/G` and its flatness over `S` would not suffice: over a discrete
valuation ring `R` with uniformizer `π`, the spectrum of `R[x, y] ⧸ (x y - π)` is regular and flat
over `R`, and its closed fibre is singular.

## Main results

* `TauCeti.InvariantQuotient.flat_projection_of_smoothOfRelativeDimension_one`: the projection is
  flat.
* `TauCeti.InvariantQuotient.smoothOfRelativeDimension_one_desc`: the quotient is smooth of relative
  dimension one over the base.
* `TauCeti.InvariantQuotient.smoothOfRelativeDimension_one_of_isCategoricalQuotient`: the same for
  any categorical quotient over the base, if invariant affine opens cover the curve.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCategoricalQuotient`: the case of a
  smooth affine relative curve.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Notes Added in Proof, pp. 508–509.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace TauCeti

namespace InvariantQuotient

variable {X S : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}
  [IsLocallyNoetherian S] [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
  (f : X ⟶ S) [SmoothOfRelativeDimension 1 f] (hf : ∀ g : G, (σ g).asIso.hom ≫ f = f)

include f hf in
/-- `flat_projection_of_smoothOfRelativeDimension_one` on the chart of an invariant affine open `U`
lying over an affine open `V` of the base. -/
private theorem flat_affineProjection (U : InvariantAffineOpens σ) {V : S.Opens}
    (hV : IsAffineOpen V) (e : U.val ≤ f ⁻¹ᵁ V) :
    letI := Scheme.sectionsMulSemiringAction σ U.property.2
    Flat (AffineInvariantQuotient.projection Γ(X, U.val) G) := by
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  have := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsRegularRing Γ(S, V) :=
    (AlgebraicGeometry.isRegularRing_iff_isRegularLocalRing_stalk hV).2 fun _ _ ↦ inferInstance
  let := (f.appLE V U.val e).hom.toAlgebra
  let := (appLEFixedPoints f hf U.property.2 e).toAlgebra
  have := isScalarTower_appLEFixedPoints f hf U.property.2 e
  have : Algebra.Smooth Γ(S, V) Γ(X, U.val) :=
    (HasRingHomProperty.appLE @Smooth f (SmoothOfRelativeDimension.smooth 1 f)
      ⟨V, hV⟩ ⟨U, U.property.1⟩ e).toAlgebra
  have h := HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) f ‹_›
    ⟨V, hV⟩ ⟨U, U.property.1⟩ e
  have : Module.Flat (FixedPoints.subring Γ(X, U.val) G) Γ(X, U.val) :=
    Algebra.IsInvariant.flat_of_smooth Γ(S, V) G fun p ↦
      (h.rankAtStalk_kaehlerDifferential_of_isStandardSmoothOfRelativeDimension p).le
  rw [AffineInvariantQuotient.projection_def]
  exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 this)

include f hf in
/-- Let a finite group act on a smooth relative curve over a locally Noetherian scheme with regular
local rings, by automorphisms over it. Then the quotient projection is flat. -/
theorem flat_projection_of_smoothOfRelativeDimension_one (hσ : HasInvariantAffineCover σ) :
    Flat (projection σ hσ) := by
  have : IsZariskiLocalAtTarget @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Flat)
  refine projection_of_forall_exists hσ fun x ↦ ?_
  obtain ⟨U, V, hV, hx, e⟩ := exists_mem_opensRange_chartι_le_preimage f hf (projection σ hσ x)
  refine ⟨U, ?_, flat_affineProjection f hf U hV e⟩
  rwa [← Scheme.Hom.mem_preimage, projection_preimage_opensRange_chartι] at hx

/-- **Smoothness of finite quotients of curves.** Let a finite group `G` act on a smooth relative
curve `X` over a locally Noetherian scheme `S` with regular local rings, by automorphisms over `S`.
Then the glued quotient `X/G` is a smooth relative curve over `S`. The order of `G` need not be
invertible on `S`. As the charts always cover the glued quotient, the invariant affine opens need
not cover `X`. -/
theorem smoothOfRelativeDimension_one_desc : SmoothOfRelativeDimension 1 (desc σ f hf) := by
  refine desc_of_forall_le_preimage f hf fun U V hV e ↦ ?_
  let := Scheme.sectionsMulSemiringAction σ U.property.2
  let p := AffineInvariantQuotient.projection Γ(X, U.val) G
  let h := chartι σ U ≫ desc σ f hf
  have hp : p ≫ h = U.property.1.fromSpec ≫ f :=
    (congrArg (p ≫ ·) (chartι_desc f hf U)).trans
      (AffineInvariantQuotient.projection_descOfFinite _ _)
  have : IsOpenImmersion U.property.1.fromSpec := U.property.1.isOpenImmersion_fromSpec
  have : SmoothOfRelativeDimension 1 (p ≫ h) := hp ▸ IsZariskiLocalAtSource.comp ‹_› _
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth (p ≫ h) := SmoothOfRelativeDimension.smooth 1 _
  have := locallyOfFiniteType_desc f hf
  have : LocallyOfFiniteType h := inferInstance
  -- The projection `p` to the chart is flat, finite, surjective and locally finitely presented.
  have : Flat p := flat_affineProjection f hf U hV e
  have : LocallyOfFinitePresentation p := locallyOfFinitePresentation_of_comp p h
  have : IsFinite p := (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType p).2
    ⟨inferInstance, inferInstance⟩
  have := LocallyOfFinitePresentation.of_comp_isFinite_flat_surjective p h
  exact .of_comp_locallyQuasiFinite_flat_surjective p h

/-- The underlying morphism of schemes of the action of `h` on an object over `S`. -/
private lemma asIso_hom_mapAut_forget_comp {S : Scheme.{u}} {Y : Over S} {H : Type v} [Group H]
    (ρ : H →* Aut Y) (h : H) :
    (((Over.forget S).mapAut Y).comp ρ h).asIso.hom = (ρ h).asIso.hom.left := by
  rw [MonoidHom.comp_apply, Functor.mapAut_apply_asIso, Functor.mapIso_hom, Over.forget_map]

/-- **Smoothness of categorical quotients of curves.** Let `S` be a locally Noetherian scheme with
regular local rings, `Y` a smooth relative curve over `S`, and `H` a finite group acting on `Y` by
automorphisms over `S`, such that invariant affine opens cover `Y`. Then every categorical quotient
of `Y` by `H` in the category of schemes over `S` is a smooth relative curve over `S`. The order of
`H` need not be invertible on `S`. -/
theorem smoothOfRelativeDimension_one_of_isCategoricalQuotient {S Y Q : Scheme.{u}}
    [IsLocallyNoetherian S] [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    (f : Y ⟶ S) [SmoothOfRelativeDimension 1 f] (g : Q ⟶ S) {H : Type v} [Group H] [Finite H]
    (ρ : H →* Aut (Over.mk f))
    (hσ : HasInvariantAffineCover (((Over.forget S).mapAut (Over.mk f)).comp ρ))
    (q : Over.mk f ⟶ Over.mk g) (hq : CategoryTheory.IsCategoricalQuotient ρ q) :
    SmoothOfRelativeDimension 1 g := by
  have hf (h : H) : (((Over.forget S).mapAut (Over.mk f)).comp ρ h).asIso.hom ≫ f = f := by
    rw [asIso_hom_mapAut_forget_comp]
    exact Over.w (ρ h).asIso.hom
  have := smoothOfRelativeDimension_one_desc f hf
  -- The glued quotient is also a categorical quotient over `S`, hence isomorphic to `Q` over `S`.
  let π : Over.mk f ⟶ Over.mk (desc _ f hf) :=
    Over.homMk (projection _ hσ) (projection_desc hσ f hf)
  have hπ : CategoryTheory.IsCategoricalQuotient ρ π := by
    refine .of_map (Over.forget S) (fun h ↦ Over.OverMorphism.ext ?_)
      (isCategoricalQuotient_projection hσ)
    rw [Over.comp_left, show π.left = projection _ hσ from Over.homMk_left _ _,
      ← asIso_hom_mapAut_forget_comp]
    exact asIso_hom_projection hσ h
  let e : Over.mk g ≅ Over.mk (desc _ f hf) :=
    hq.nonempty_isColimit.some.coconePointUniqueUpToIso hπ.nonempty_isColimit.some
  have he : e.hom.left ≫ desc _ f hf = g := Over.w e.hom
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) _ _).2 this

end InvariantQuotient

namespace AlgebraicGeometry

open InvariantQuotient

/-- **Smoothness of finite quotients of curves** (Katz–Mazur). Let `S` be a locally Noetherian
scheme with regular local rings, `Y` a smooth affine relative curve over `S`, and `H` a finite group
acting on `Y` by automorphisms over `S`. Then every categorical quotient of `Y` by `H` in the
category of schemes over `S` is a smooth relative curve over `S`. The order of `H` need not be
invertible on `S`. -/
theorem smoothOfRelativeDimension_one_of_isCategoricalQuotient {S Y Q : Scheme.{u}}
    [IsLocallyNoetherian S] [∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)]
    (f : Y ⟶ S) [IsAffineHom f] [SmoothOfRelativeDimension 1 f] (g : Q ⟶ S)
    {H : Type v} [Group H] [Finite H] (ρ : H →* Aut (Over.mk f)) (q : Over.mk f ⟶ Over.mk g)
    (hq : CategoryTheory.IsCategoricalQuotient ρ q) : SmoothOfRelativeDimension 1 g :=
  InvariantQuotient.smoothOfRelativeDimension_one_of_isCategoricalQuotient f g ρ
    (hasInvariantAffineCover_of_isAffineHom f fun h ↦ by
      rw [asIso_hom_mapAut_forget_comp]
      exact Over.w (ρ h).asIso.hom) q hq

end AlgebraicGeometry

end TauCeti
