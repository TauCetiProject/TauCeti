/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.BunG.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Stabilizer
public import TauCeti.AlgebraicGeometry.Morphisms.Projective.ProjectiveOver
import TauCeti.AlgebraicGeometry.Pullback.FieldValued
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Stabilizers of field-valued bundles

Every bundle under an affine group scheme of finite type on a proper family
has a finite stabilizer at a finite-field-valued point. This applies to any
torsor in the fibre, including bundles with no global trivialization. For a
projective family, the stabilizer at any field-valued point is represented
by an affine group scheme of finite type.

See Jochen Heinloth, *Uniformization of 𝒢-bundles*, Proposition 1, for the
geometry of the stack of bundles on a smooth projective curve.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped PullbackFirstProjection FieldValuedPullback

universe u

namespace TauCeti.AlgebraicGeometry.principalBundleStack

/-- In the fibre of the bundle stack at a finite-field-valued point of a proper
family, there are finitely many isomorphisms between any two bundles under an
affine group scheme of finite type. -/
theorem finite_hom_at_finiteField {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p]
    (G : Grp (Over X)) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {k : Type u} [Field k] [Finite k] (s : Spec (.of k) ⟶ B)
    (P Q : (principalBundleStack (Over.mk p) G).obj (.mk (op (Over.mk s)))) :
    Finite (P ⟶ Q) := by
  let Gs := (Over.pullback (pullback.snd s p)).mapGrp.obj G
  have : IsAffineHom Gs.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (pullback.snd s p)) inferInstance
  have : LocallyOfFiniteType Gs.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _))
  exact GroupScheme.finite_hom_of_isProper k (G := Gs) P Q

/-- At a field-valued point of a projective family, the stabilizer of a bundle
under an affine group scheme of finite type is an affine group scheme of
finite type. Its group law represents composition of bundle automorphisms. -/
theorem exists_representableBy_stabilizer_at_field {X B : Scheme.{u}} (p : X ⟶ B) [IsProjective p]
    (G : Grp (Over X)) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {k : Type u} [Field k] (s : Spec (.of k) ⟶ B)
    (P : (principalBundleStack (Over.mk p) G).obj (.mk (op (Over.mk s)))) :
    let Gs := (Over.pullback (pullback.snd s p)).mapGrp.obj G
    let Q : ((Scheme.fppfTopology.over (pullback s p)).torsorProperty Gs).FullSubcategory := P
    ∃ (H : Grp (Over (Spec (.of k)))) (_ : IsAffineHom H.X.hom) (_ : LocallyOfFiniteType H.X.hom),
      Nonempty (yonedaGrp.obj H ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅
        GroupScheme.stabilizerFunctor (pullback.fst s p) Q) := by
  dsimp only
  let Gs := (Over.pullback (pullback.snd s p)).mapGrp.obj G
  have : IsAffineHom Gs.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (pullback.snd s p)) inferInstance
  have : LocallyOfFiniteType Gs.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _))
  have : (pullback s p).IsProjectiveOver k :=
    (Scheme.isProjective_iff_isProjectiveOver k _).mp
      (inferInstanceAs (IsProjective (pullback.fst s p)))
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k (pullback s p)
  have := Scheme.HasResolutionProperty.of_isAmple hL
  exact GroupScheme.exists_representableBy_stabilizer (pullback.fst s p) (G := Gs) P

end TauCeti.AlgebraicGeometry.principalBundleStack

namespace TauCeti.GroupScheme.bunG

open Pseudofunctor.sigmaOver

/-- Every finite-field-valued point of the bundle stack of an affine group scheme
of finite type on a proper family has a finite automorphism group. -/
theorem finite_aut {X B : Scheme.{u}} (p : X ⟶ B) [IsProper p]
    (G : Grp (Over X)) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {k : Type u} [Field k] [Finite k]
    (x : (bunG p G).toSchPseudofunctor.obj (.mk (op (Spec (.of k))))) :
    Finite (Aut x) := by
  let F := principalBundleStack (Over.mk p) G
  let : Finite (x.fiber ⟶ x.fiber) :=
    principalBundleStack.finite_hom_at_finiteField p G x.base x.fiber x.fiber
  have : Finite (Aut x.fiber) :=
    Finite.of_injective (fun a : Aut x.fiber ↦ a.asIso.hom) (fun _ _ h ↦ Aut.ext (Iso.ext h))
  exact Finite.of_equiv _ ((fullyFaithfulι F x.base).autMulEquivOfFullyFaithful x.fiber).toEquiv

end TauCeti.GroupScheme.bunG
