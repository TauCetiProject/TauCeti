/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Transition isomorphisms of relative differentials

Let `a, b : Y ⟶ X` be two morphisms that are cartesian over the same morphism of affine bases
`Spec S ⟶ Spec R`. Both `a^* Ω[X⁄R]` and `b^* Ω[X⁄R]` are canonically isomorphic to `Ω[Y⁄S]`, hence
to each other. These transition isomorphisms compose. They are compatible with pullback along
`d : Z ⟶ Y` over `Spec T ⟶ Spec S` when both `d ≫ a` and `d ≫ b` are cartesian over
`Spec T ⟶ Spec R`. For an affine group scheme `G` over `Spec R`
acting on `X`, the transition isomorphism of the action and the projection `G × X ⟶ X` is the
canonical linearisation of the differentials.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso`: the isomorphism
  `a^* Ω[X⁄R] ≅ b^* Ω[X⁄R]`.
* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso_trans`: the cocycle condition, and
  `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso_hom_comp_hom` for the morphisms.
* `TauCeti.AlgebraicGeometry.pullHom_relativeDifferentialsTransitionIso`: compatibility with
  pullback when both composites are cartesian.
* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso.pullHom_over`: pullback along
  `B' × X ⟶ B × X` over `B' ⟶ B` for affine `B` and `B'` when both the original maps and their
  composites are cartesian.
* `TauCeti.AlgebraicGeometry.relativeDifferentialsTransitionIso.pullHom_over_eq_id`: for affine
  `B`, the transition isomorphism of two cartesian maps `B × X ⟶ X` restricts to the identity
  along a section over an `R`-point of `B` on which both maps restrict to the identity.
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
the canonical isomorphism `a^* Ω ≅ b^* Ω`, since both sides are the differentials of `Y`
over `S`. -/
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

/-- Let `a, b : Y ⟶ X` be cartesian over `Spec S ⟶ Spec R` and `d : Z ⟶ Y` lie over
`Spec T ⟶ Spec S`. If both `d ≫ a` and `d ≫ b` are cartesian over `Spec T ⟶ Spec R`, pulling
back the transition isomorphism along `d` gives the transition isomorphism of the composites. -/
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
  -- `pullHom` is computed in a fibre of `modulesPseudofunctor`, which is `Z.Modules` by definition.
  -- This step passes to `Z.Modules`, where the right side and the comparison maps are.
  refine (modulesPullHom_eq_pullHom ..).symm.trans ?_
  rw [modulesPullHom_eq_iff, ← cancel_mono (relativeDifferentialsBaseChangeIso Hb').hom]
  simp only [relativeDifferentialsBaseChangeIso_hom, Category.assoc, pullbackCongr_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, relativeDifferentialsTransitionIso_hom_comp]
  rw [relativeDifferentialsPullbackHom_comp Cd Ha.toCommSq Ha'.toCommSq,
    relativeDifferentialsPullbackHom_comp Cd Hb.toCommSq Hb'.toCommSq,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    relativeDifferentialsTransitionIso_hom_comp]

namespace relativeDifferentialsTransitionIso

open MonoidalCategory CartesianMonoidalCategory

variable {B B' : Over (Spec (.of R))} {X : Over (Spec (.of R))}

/-- The ring of functions of a scheme over `Spec R` is an `R`-algebra. -/
scoped instance functionsAlgebra (B : Over (Spec (.of R))) : Algebra R Γ(B.left, ⊤) :=
  B.hom.sectionsAlgebra ⊤

/-- The product `B × X`, as a scheme over the spectrum of the functions on `B`. -/
scoped instance tensorOver (B X : Over (Spec (.of R))) :
    (B ⊗ X).left.Over (Spec (.of Γ(B.left, ⊤))) :=
  ⟨(fst B X).left ≫ B.left.toSpecΓ⟩

-- Simplify the structure map before `Over.tensorObj_left` rewrites its domain.
/-- The structure morphism of `tensorOver`. -/
@[simp↓]
theorem tensorOver_over (B X : Over (Spec (.of R))) :
    (B ⊗ X).left ↘ Spec (.of Γ(B.left, ⊤)) = (fst B X).left ≫ B.left.toSpecΓ :=
  (rfl)

/-- For affine `B`, a morphism that is cartesian over `B ⟶ Spec R` is cartesian over the
corresponding map of spectra. -/
theorem isPullback_over [IsAffine B.left] {a : (B ⊗ X).left ⟶ X.left}
    (H : IsPullback a (fst B X).left X.hom B.hom) :
    IsPullback a ((B ⊗ X).left ↘ Spec (.of Γ(B.left, ⊤))) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(B.left, ⊤)))) := by
  rw [tensorOver_over, OverClass.fromOver_over]
  -- The algebra `functionsAlgebra B` is `B.hom.sectionsAlgebra ⊤` by definition.
  exact H.comp_toSpecΓ

/-- For affine `B` and `B'`, pulling back along a map `B' × X ⟶ B × X` over `B' ⟶ B` gives the
transition isomorphism of the composites, provided both pairs are cartesian. -/
theorem pullHom_over [IsAffine B.left] [IsAffine B'.left]
    {a b : (B ⊗ X).left ⟶ X.left} (Ha : IsPullback a (fst B X).left X.hom B.hom)
    (Hb : IsPullback b (fst B X).left X.hom B.hom) (f : B' ⟶ B)
    {d : B' ⊗ X ⟶ B ⊗ X} (hd : d ≫ fst B X = fst B' X ≫ f)
    {a' b' : (B' ⊗ X).left ⟶ X.left} (ha : d.left ≫ a = a') (hb : d.left ≫ b = b')
    (Ha' : IsPullback a' (fst B' X).left X.hom B'.hom)
    (Hb' : IsPullback b' (fst B' X).left X.hom B'.hom) :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)).hom
        d.left a' b' ha hb =
      (relativeDifferentialsTransitionIso (isPullback_over Ha') (isPullback_over Hb')).hom := by
  let _ : Algebra Γ(B.left, ⊤) Γ(B'.left, ⊤) := f.left.appTop.hom.toAlgebra
  refine pullHom_relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)
    ⟨?_⟩ ha hb _ _
  have hd' : d.left ≫ (fst B X).left = (fst B' X).left ≫ f.left := by
    rw [← Over.comp_left, hd, Over.comp_left]
  rw [tensorOver_over, tensorOver_over, reassoc_of% hd', RingHom.algebraMap_toAlgebra,
    CommRingCat.ofHom_hom, Category.assoc, Scheme.toSpecΓ_naturality]

/-- For affine `B`, the transition isomorphism of two cartesian maps `B × X ⟶ X` pulls back to
the identity along a section over an `R`-point of `B` on which both maps restrict to the identity
of `X`. -/
theorem pullHom_over_eq_id [IsAffine B.left]
    {a b : (B ⊗ X).left ⟶ X.left} (Ha : IsPullback a (fst B X).left X.hom B.hom)
    (Hb : IsPullback b (fst B X).left X.hom B.hom) (f : 𝟙_ (Over (Spec (.of R))) ⟶ B)
    {d : X.left ⟶ (B ⊗ X).left} (hd : d ≫ (fst B X).left = X.hom ≫ f.left)
    (ha : d ≫ a = 𝟙 X.left) (hb : d ≫ b = 𝟙 X.left) :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)).hom
        d (𝟙 X.left) (𝟙 X.left) ha hb = 𝟙 _ := by
  let g : Γ(B.left, ⊤) ⟶ CommRingCat.of R := f.left.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom
  let _ : Algebra Γ(B.left, ⊤) R := g.hom.toAlgebra
  have hg : Spec.map (CommRingCat.ofHom (algebraMap Γ(B.left, ⊤) R)) =
      f.left ≫ B.left.toSpecΓ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.toSpecΓ_naturality,
      Spec.map_comp, SpecMap_ΓSpecIso_hom]
    -- The unit object of `Over (Spec R)` is `Spec R`.
    rfl
  have Cd : CommSq d (X.left ↘ Spec (.of R)) ((B ⊗ X).left ↘ Spec (.of Γ(B.left, ⊤)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(B.left, ⊤) R))) :=
    ⟨by rw [tensorOver_over, reassoc_of% hd, hg, OverClass.fromOver_over]⟩
  have H := Scheme.Hom.isPullback_specMap_algebraMap_self (𝟙 X.left) R
  refine (pullHom_relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)
    Cd ha hb H H).trans ?_
  rw [relativeDifferentialsTransitionIso_self]
  -- Both sides are the identity of `𝟙^* Ω[X⁄R]`, in `X.left.Modules` and in `modulesPseudofunctor`.
  rfl

end relativeDifferentialsTransitionIso

end TauCeti.AlgebraicGeometry
