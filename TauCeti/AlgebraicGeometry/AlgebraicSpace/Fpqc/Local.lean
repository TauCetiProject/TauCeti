/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Proper
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Unramified
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent

/-!
# Properties of morphisms of algebraic spaces which descend along fpqc covers of schemes

A property `P` of morphisms of presheaves on schemes *descends along fpqc covers* if a morphism
`f : F ⟶ h_S` from an algebraic space to a scheme has `P` whenever its base change along an fpqc
cover `S' ⟶ S` has `P` (`TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers`). This is what is
needed for the corresponding property of morphisms of stacks representable by algebraic spaces to
descend, since such a property is defined by base change to schemes.

The étale-local extension of a property of morphisms of schemes with fpqc descent descends along
fpqc covers, so being smooth, étale, unramified or locally of finite type does. So do being
quasi-compact, separated, quasi-separated, universally closed or proper, and the conjunction of two
properties which descend.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers`: properties of morphisms which descend
  along fpqc covers of schemes.
* `TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers.of_pullback_snd`: for a property
  respecting isomorphisms, the chosen fibre products suffice.
* `TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers.etaleLocal`,
  `TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers.isProperSpace`,
  `TauCeti.AlgebraicGeometry.Spaces.DescendsAlongFpqcCovers.inf`: some of the instances.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A property `P` of morphisms of presheaves on schemes *descends along fpqc covers* if a morphism
`f : F ⟶ h_S` from an algebraic space `F` to a scheme `S` has `P` whenever its base change along
some fpqc cover `q : S' ⟶ S` has `P`. -/
class DescendsAlongFpqcCovers (P : MorphismProperty SchemePresheaf.{u}) : Prop where
  /-- A morphism from an algebraic space to a scheme has `P` if its base change along an fpqc cover
  has `P`. -/
  of_isPullback {S S' : Scheme.{u}} (q : S' ⟶ S) [IsFpqcCover q] {F F' : SchemePresheaf.{u}}
    {fst : F' ⟶ F} {snd : F' ⟶ yoneda.obj S'} {f : F ⟶ yoneda.obj S}
    (sq : IsPullback fst snd f (yoneda.map q)) (hF : IsAlgebraicSpace F) (h : P snd) : P f

namespace DescendsAlongFpqcCovers

/-- A property which respects isomorphisms descends along fpqc covers if it descends from the chosen
fibre products `F ×_S S' ⟶ S'` with morphisms `b : h_{S'} ⟶ h_S` representable by fpqc covers. -/
theorem of_pullback_snd {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso]
    (h : ∀ ⦃S S' : Scheme.{u}⦄ ⦃b : yoneda.obj S' ⟶ yoneda.obj S⦄ ⦃F : SchemePresheaf.{u}⦄
      ⦃f : F ⟶ yoneda.obj S⦄, MorphismProperty.presheaf @IsFpqcCover b → IsAlgebraicSpace F →
        P (pullback.snd f b) → P f) : DescendsAlongFpqcCovers P where
  of_isPullback q hq _ _ _ _ _ sq hF hP := h (relative_map hq) hF <| by
    rwa [← sq.isoPullback_inv_snd, P.cancel_left_of_respectsIso]

/-- For a property `Q` of morphisms of schemes which is étale local on the source and on the target,
stable under postcomposition with open immersions, and satisfies fpqc descent, having `Q` étale
locally descends along fpqc covers. -/
instance etaleLocal (Q : MorphismProperty Scheme.{u}) [Q.IsLocalAtSource Scheme.etalePrecoverage]
    [Q.IsLocalAtTarget Scheme.etalePrecoverage] [Q.RespectsRight @IsOpenImmersion]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    DescendsAlongFpqcCovers (EtaleLocal Q) :=
  ⟨fun q _ _ _ _ _ _ sq hF ↦ .of_isPullback_yoneda_of_fpqc q sq hF.exists_etaleAtlas⟩

/-- Being smooth descends along fpqc covers. -/
instance smoothSpace : DescendsAlongFpqcCovers SmoothSpace.{u} :=
  smoothSpace_def ▸ etaleLocal _

/-- Being étale descends along fpqc covers. -/
instance isEtaleSpace : DescendsAlongFpqcCovers IsEtaleSpace.{u} :=
  isEtaleSpace_def ▸ etaleLocal _

/-- Being unramified descends along fpqc covers. -/
instance unramifiedSpace : DescendsAlongFpqcCovers UnramifiedSpace.{u} :=
  unramifiedSpace_def ▸ etaleLocal _

/-- Being locally of finite type descends along fpqc covers. -/
instance locallyOfFiniteTypeSpace : DescendsAlongFpqcCovers LocallyOfFiniteTypeSpace.{u} :=
  locallyOfFiniteTypeSpace_def ▸ etaleLocal _

/-- Being quasi-compact descends along fpqc covers. -/
instance quasiCompactSpace : DescendsAlongFpqcCovers QuasiCompactSpace.{u} :=
  .of_pullback_snd fun _ _ _ _ _ hb _ ↦ .of_pullback_snd_of_isFpqcCover hb

/-- Being separated descends along fpqc covers. -/
instance isSeparatedSpace : DescendsAlongFpqcCovers IsSeparatedSpace.{u} :=
  .of_pullback_snd fun _ _ _ _ _ hb hF ↦
    (IsSeparatedSpace.iff_pullback_snd_of_isFpqcCover hF.representableDiagonal hb).2

/-- Being quasi-separated descends along fpqc covers. -/
instance isQuasiSeparatedSpace : DescendsAlongFpqcCovers IsQuasiSeparatedSpace.{u} :=
  .of_pullback_snd fun _ _ _ _ _ hb hF ↦
    (IsQuasiSeparatedSpace.iff_pullback_snd_of_isFpqcCover hF.representableDiagonal hb).2

/-- Being universally closed descends along fpqc covers. -/
instance universallyClosedSpace : DescendsAlongFpqcCovers UniversallyClosedSpace.{u} :=
  .of_pullback_snd fun _ _ _ _ _ hb _ ↦ .of_pullback_snd_of_isFpqcCover hb

/-- Being proper descends along fpqc covers. -/
instance isProperSpace : DescendsAlongFpqcCovers IsProperSpace.{u} :=
  .of_pullback_snd fun S _ _ _ _ hb hF ↦
    have hS := IsAlgebraicSpace.yoneda_obj S
    .of_pullback_snd_of_isFpqcCover hF.exists_etaleAtlas hF.representableDiagonal
      hS.exists_etaleAtlas hS.representableDiagonal hb

/-- The conjunction of two properties which descend along fpqc covers descends along fpqc covers. -/
instance inf (P Q : MorphismProperty SchemePresheaf.{u}) [DescendsAlongFpqcCovers P]
    [DescendsAlongFpqcCovers Q] : DescendsAlongFpqcCovers (P ⊓ Q) :=
  ⟨fun q _ _ _ _ _ _ sq hF h ↦ ⟨of_isPullback q sq hF h.1, of_isPullback q sq hF h.2⟩⟩

end DescendsAlongFpqcCovers

end TauCeti.AlgebraicGeometry.Spaces
