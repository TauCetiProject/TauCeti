/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Transition isomorphisms of relative differentials

Let `a, b : Y ⟶ X` be two morphisms that are cartesian over the same morphism of affine bases
`Spec S ⟶ Spec R`. Both `a^* Ω[X⁄R]` and `b^* Ω[X⁄R]` are canonically isomorphic to `Ω[Y⁄S]`, hence
to each other. These transition isomorphisms compose, and they are compatible with pullback along
morphisms that lie over a morphism of affine bases. For an affine group scheme `G` over `Spec R`
acting on `X`, the transition isomorphism of the action and the projection `G × X ⟶ X` is the
canonical linearisation of the differentials.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso`: the isomorphism
  `a^* Ω[X⁄R] ≅ b^* Ω[X⁄R]`.
* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso_trans`: the cocycle condition, and
  `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso_hom_comp_hom` for the morphisms.
* `TauCeti.AlgebraicGeometry.pullHom_relativeDifferentialsTransitionIso`: compatibility with
  pullback.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.AlgebraicGeometry

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
  [Z.Over (Spec (.of T))]

/-- For two morphisms `a, b : Y ⟶ X` that are cartesian over the same morphism of affine bases,
the canonical isomorphism `a^* Ω ≅ b^* Ω`: both sides are the differentials of `Y`. -/
def relativeDifferentialsTransitionIso {a b : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (pullback a).obj (X.relativeDifferentials R) ≅ (pullback b).obj (X.relativeDifferentials R) :=
  relativeDifferentialsBaseChangeIso Ha ≪≫ (relativeDifferentialsBaseChangeIso Hb).symm

/-- Composing the transition isomorphism with the comparison map of `b` gives the comparison map
of `a`. -/
@[reassoc (attr := simp)]
theorem relativeDifferentialsTransitionIso_hom_comp {a b : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentialsTransitionIso Ha Hb).hom ≫ relativeDifferentialsPullbackHom Hb.toCommSq =
      relativeDifferentialsPullbackHom Ha.toCommSq := by
  rw [relativeDifferentialsTransitionIso, Iso.trans_hom, Iso.symm_hom,
    ← relativeDifferentialsBaseChangeIso_hom Hb, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    relativeDifferentialsBaseChangeIso_hom]

/-- The transition isomorphism from a morphism to itself is the identity. -/
@[simp]
theorem relativeDifferentialsTransitionIso_self {a : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    relativeDifferentialsTransitionIso Ha Ha = Iso.refl _ := by
  rw [relativeDifferentialsTransitionIso, Iso.self_symm_id]

/-- The inverse of a transition isomorphism is the transition isomorphism in the other direction. -/
@[simp]
theorem relativeDifferentialsTransitionIso_symm {a b : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentialsTransitionIso Ha Hb).symm = relativeDifferentialsTransitionIso Hb Ha := by
  rw [relativeDifferentialsTransitionIso, relativeDifferentialsTransitionIso, Iso.trans_symm,
    Iso.symm_symm_eq]

/-- The inverse morphism of a transition isomorphism is the transition morphism in the other
direction. -/
@[simp]
theorem relativeDifferentialsTransitionIso_inv {a b : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentialsTransitionIso Ha Hb).inv =
      (relativeDifferentialsTransitionIso Hb Ha).hom := by
  rw [← relativeDifferentialsTransitionIso_symm Ha Hb, Iso.symm_hom]

/-- Transition isomorphisms compose. -/
@[simp]
theorem relativeDifferentialsTransitionIso_trans {a b c : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hc : IsPullback c (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    relativeDifferentialsTransitionIso Ha Hb ≪≫ relativeDifferentialsTransitionIso Hb Hc =
      relativeDifferentialsTransitionIso Ha Hc := by
  simp only [relativeDifferentialsTransitionIso, Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- Transition morphisms compose. -/
@[reassoc (attr := simp)]
theorem relativeDifferentialsTransitionIso_hom_comp_hom {a b c : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hc : IsPullback c (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentialsTransitionIso Ha Hb).hom ≫
        (relativeDifferentialsTransitionIso Hb Hc).hom =
      (relativeDifferentialsTransitionIso Ha Hc).hom := by
  rw [← Iso.trans_hom, relativeDifferentialsTransitionIso_trans]

/-- Transition isomorphisms are compatible with pullback along a morphism `d` that lies over a
morphism of affine bases. -/
theorem pullHom_relativeDifferentialsTransitionIso {a b : Y ⟶ X}
    (Ha : IsPullback a (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback b (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {d : Z ⟶ Y}
    (Cd : CommSq d (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S T))))
    {a' b' : Z ⟶ X} (ha : d ≫ a = a') (hb : d ≫ b = b')
    (Ha' : IsPullback a' (Z ↘ Spec (.of T)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T))))
    (Hb' : IsPullback b' (Z ↘ Spec (.of T)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))) :
    pullHom (F := modulesPseudofunctor) (X₁ := X) (X₂ := X)
        (relativeDifferentialsTransitionIso Ha Hb).hom d a' b' ha hb =
      (relativeDifferentialsTransitionIso Ha' Hb').hom := by
  subst ha hb
  refine (modulesPullHom_eq_pullHom ..).symm.trans ?_
  rw [modulesPullHom_eq_iff, ← cancel_mono (relativeDifferentialsBaseChangeIso Hb').hom]
  simp only [relativeDifferentialsBaseChangeIso_hom, Category.assoc, pullbackCongr_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, relativeDifferentialsTransitionIso_hom_comp]
  rw [relativeDifferentialsPullbackHom_comp Cd Ha.toCommSq Ha'.toCommSq,
    relativeDifferentialsPullbackHom_comp Cd Hb.toCommSq Hb'.toCommSq,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    relativeDifferentialsTransitionIso_hom_comp]

end TauCeti.AlgebraicGeometry
