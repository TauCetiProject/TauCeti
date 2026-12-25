/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Transition
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Action

/-!
# The canonical linearisation of the relative differentials

Let an affine group scheme `G` over `Spec R` act on a scheme `X` over `Spec R`. The action `a` and
the projection `pr₂` from `G × X` to `X` are both cartesian over `G ⟶ Spec R`. Hence `a^* Ω[X⁄R]`
and `pr₂^* Ω[X⁄R]` are both the differentials of `G × X` relative to `G`. The resulting isomorphism
is a `G`-linearisation of `Ω[X⁄R]`. The cocycle condition holds since the three composites
`G × G × X ⟶ X` are cartesian over `G × G ⟶ Spec R`, so that all pullbacks are the differentials of
`G × G × X` relative to `G × G`.

## Main declarations

* `TauCeti.SchemeAction.Linearization.relativeDifferentials`: the canonical linearisation.
* `TauCeti.SchemeAction.Linearization.relativeDifferentials_iso`: it is the transition isomorphism
  for any affine model of `G`.
* `TauCeti.SchemeAction.LinearizedModules.relativeDifferentials`: the linearised sheaf of modules.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.SchemeAction

variable {R : Type u} [CommRing R]

section AffineBase

variable {B B' : Over (Spec (.of R))} {X : Over (Spec (.of R))}

/-- The ring of functions of a scheme over `Spec R` is an `R`-algebra. -/
@[implicit_reducible]
private def functionsAlgebra (B : Over (Spec (.of R))) : Algebra R Γ(B.left, ⊤) :=
  (baseRingToGlobalSections R B.left).toAlgebra

/-- The product `B × X`, as a scheme over the spectrum of the functions on `B`. -/
@[implicit_reducible]
private def tensorOver (B X : Over (Spec (.of R))) :
    (B ⊗ X).left.Over (Spec (.of Γ(B.left, ⊤))) :=
  ⟨(fst B X).left ≫ B.left.toSpecΓ⟩

attribute [local instance] functionsAlgebra tensorOver

/-- The structure morphism of `tensorOver`. -/
private theorem tensorOver_over (B X : Over (Spec (.of R))) :
    (B ⊗ X).left ↘ Spec (.of Γ(B.left, ⊤)) = (fst B X).left ≫ B.left.toSpecΓ :=
  rfl

/-- For affine `B`, a morphism that is cartesian over `B ⟶ Spec R` is cartesian over the
corresponding map of spectra. -/
private theorem isPullback_over [IsAffine B.left] {a : (B ⊗ X).left ⟶ X.left}
    (H : IsPullback a (fst B X).left X.hom B.hom) :
    IsPullback a ((B ⊗ X).left ↘ Spec (.of Γ(B.left, ⊤))) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(B.left, ⊤)))) :=
  H.of_iso (Iso.refl _) (Iso.refl _) (asIso B.left.toSpecΓ) (Iso.refl _) (by simp)
    (by rw [tensorOver_over, asIso_hom, Iso.refl_hom, Category.id_comp]) (by simp)
    (by rw [RingHom.algebraMap_toAlgebra, asIso_hom, Iso.refl_hom, Category.comp_id,
      Scheme.toSpecΓ_SpecMap_baseRingToGlobalSections, OverClass.fromOver_over])

/-- The transition isomorphism of the differentials for two morphisms `B × X ⟶ X` that are cartesian
over the affine scheme `B`. -/
private def differentialsIso [IsAffine B.left] {a b : (B ⊗ X).left ⟶ X.left}
    (Ha : IsPullback a (fst B X).left X.hom B.hom)
    (Hb : IsPullback b (fst B X).left X.hom B.hom) :
    (pullback a).obj (X.left.relativeDifferentials R) ≅
      (pullback b).obj (X.left.relativeDifferentials R) :=
  relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)

/-- The transition isomorphisms are compatible with a change of the affine scheme `B`. -/
private theorem pullHom_differentialsIso [IsAffine B.left] [IsAffine B'.left]
    {a b : (B ⊗ X).left ⟶ X.left} (Ha : IsPullback a (fst B X).left X.hom B.hom)
    (Hb : IsPullback b (fst B X).left X.hom B.hom) (f : B' ⟶ B)
    {d : B' ⊗ X ⟶ B ⊗ X} (hd : d ≫ fst B X = fst B' X ≫ f)
    {a' b' : (B' ⊗ X).left ⟶ X.left} (ha : d.left ≫ a = a') (hb : d.left ≫ b = b')
    (Ha' : IsPullback a' (fst B' X).left X.hom B'.hom)
    (Hb' : IsPullback b' (fst B' X).left X.hom B'.hom) :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (differentialsIso Ha Hb).hom d.left a' b' ha hb = (differentialsIso Ha' Hb').hom := by
  let _ : Algebra Γ(B.left, ⊤) Γ(B'.left, ⊤) := f.left.appTop.hom.toAlgebra
  refine pullHom_relativeDifferentialsTransitionIso (isPullback_over Ha) (isPullback_over Hb)
    ⟨?_⟩ ha hb _ _
  have hd' : d.left ≫ (fst B X).left = (fst B' X).left ≫ f.left := by
    rw [← Over.comp_left, hd, Over.comp_left]
  rw [tensorOver_over, tensorOver_over, reassoc_of% hd', RingHom.algebraMap_toAlgebra,
    CommRingCat.ofHom_hom, Category.assoc, Scheme.toSpecΓ_naturality]

/-- The transition isomorphism pulls back to the identity along a section over which both morphisms
restrict to the identity of `X`. -/
private theorem pullHom_differentialsIso_eq_id [IsAffine B.left]
    {a b : (B ⊗ X).left ⟶ X.left} (Ha : IsPullback a (fst B X).left X.hom B.hom)
    (Hb : IsPullback b (fst B X).left X.hom B.hom) (f : 𝟙_ (Over (Spec (.of R))) ⟶ B)
    {d : X.left ⟶ (B ⊗ X).left} (hd : d ≫ (fst B X).left = X.hom ≫ f.left)
    (ha : d ≫ a = 𝟙 X.left) (hb : d ≫ b = 𝟙 X.left) :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (differentialsIso Ha Hb).hom d (𝟙 X.left) (𝟙 X.left) ha hb = 𝟙 _ := by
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

end AffineBase

section Action

attribute [local instance] functionsAlgebra tensorOver

variable (G : Over (Spec (.of R))) [GrpObj G] [IsAffine G.left] (X : Over (Spec (.of R)))
  [ModObj G X]

/-- The isomorphism `a^* Ω[X⁄R] ≅ pr₂^* Ω[X⁄R]` for the action `a` and the projection `pr₂`. -/
private def actionDifferentialsIso :
    (pullback γ[G,X].left).obj (X.left.relativeDifferentials R) ≅
      (pullback (snd G X).left).obj (X.left.relativeDifferentials R) :=
  differentialsIso (a := γ[G,X].left) (b := (snd G X).left) (Over.isPullback_smul_left G X)
    (Over.isPullback_snd_left_fst_left G X)

omit [IsAffine G.left] in
/-- The map `(g, h, x) ↦ g h x` is cartesian over `G × G`. -/
private theorem isPullback_mul_smul :
    IsPullback ((μ ▷ X).left ≫ γ[G,X].left) (fst (G ⊗ G) X).left X.hom (G ⊗ G).hom := by
  rw [← Over.comp_left]
  exact Over.isPullback_whiskerRight_smul_left μ[G] X

omit [IsAffine G.left] in
/-- The map `(g, h, x) ↦ h x` is cartesian over `G × G`. -/
private theorem isPullback_snd_smul :
    IsPullback (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) (fst (G ⊗ G) X).left X.hom
      (G ⊗ G).hom := by
  have h : (α_ G G X).hom ≫ snd G (G ⊗ X) = snd G G ▷ X := by ext1 <;> simp
  rw [h, ← Over.comp_left]
  exact Over.isPullback_whiskerRight_smul_left (snd G G) X

omit [IsAffine G.left] [ModObj G X] in
/-- The map `(g, h, x) ↦ x` is cartesian over `G × G`. -/
private theorem isPullback_mul_snd :
    IsPullback ((μ[G] ▷ X).left ≫ (snd G X).left) (fst (G ⊗ G) X).left X.hom (G ⊗ G).hom := by
  rw [← Over.comp_left, whiskerRight_snd]
  exact Over.isPullback_snd_left_fst_left (G ⊗ G) X

/-- The unit condition: the action and the projection both restrict to the identity along the unit
section. -/
private theorem actionDifferentialsIso_unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (actionDifferentialsIso G X).hom
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _ := by
  have h : ((λ_ X).inv ≫ η[G] ▷ X) ≫ fst G X = toUnit X ≫ η[G] := by simp
  refine pullHom_differentialsIso_eq_id (a := γ[G,X].left) (b := (snd G X).left)
    (Over.isPullback_smul_left G X) (Over.isPullback_snd_left_fst_left G X) η[G] ?_ _ _
  rw [← Over.comp_left, h, Over.comp_left, Over.toUnit_left]

/-- The cocycle condition: the three composites `G × G × X ⟶ X` are cartesian over `G × G`. It is
stated exactly as the field `Linearization.cocycle`. -/
private theorem actionDifferentialsIso_cocycle :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (actionDifferentialsIso G X).hom
        ((α_ G G X).hom ≫ G ◁ γ[G,X]).left ((μ ▷ X).left ≫ γ[G,X].left)
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left)
        (mul_smul_left G X) (whiskerLeft_smul_snd_left G X) ≫
      pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
        (actionDifferentialsIso G X).hom
        ((α_ G G X).hom ≫ snd G (G ⊗ X)).left
        (((α_ G G X).hom ≫ snd G (G ⊗ X)).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left)
        rfl (associator_snd_snd_left G X) =
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (actionDifferentialsIso G X).hom (μ ▷ X).left
      ((μ ▷ X).left ≫ γ[G,X].left) ((μ ▷ X).left ≫ (snd G X).left) rfl rfl := by
  have : IsAffine (G ⊗ G).left := by
    rw [Over.tensorObj_left]
    infer_instance
  have Ha := Over.isPullback_smul_left G X
  have Hb := Over.isPullback_snd_left_fst_left G X
  exact pullHom_comp_pullHom_of_comp_eq _
    (pullHom_differentialsIso Ha Hb (fst G G) (by simp) _ _
      (isPullback_mul_smul G X) (isPullback_snd_smul G X))
    (pullHom_differentialsIso Ha Hb (snd G G) (by simp) _ _
      (isPullback_snd_smul G X) (isPullback_mul_snd G X))
    (pullHom_differentialsIso Ha Hb μ[G] (by simp) _ _
      (isPullback_mul_smul G X) (isPullback_mul_snd G X))
    (relativeDifferentialsTransitionIso_hom_comp_hom _ _ _)

/-- The canonical `G`-linearisation of the relative differentials of `X`, for an action of an affine
group scheme `G` over `Spec R`. The isomorphism `a^* Ω[X⁄R] ≅ pr₂^* Ω[X⁄R]` identifies both sides
with the differentials of `G × X` relative to `G`. -/
def Linearization.relativeDifferentials :
    Linearization G X (X.left.relativeDifferentials R) where
  iso := actionDifferentialsIso G X
  -- Both conditions are named theorems. Lean would turn a longer proof term into an auxiliary lemma
  -- with a respelled statement, which the kernel is very slow to compare with the field.
  cocycle := actionDifferentialsIso_cocycle G X
  unit := actionDifferentialsIso_unit G X

/-- The canonical linearisation is the transition isomorphism of the differentials for any affine
model of `G`: a ring `S` and a morphism `s : G ⟶ Spec S` such that the action and the projection are
cartesian over `Spec S ⟶ Spec R`. For example, `s` can be the identity if `G` is `Spec S`. -/
theorem Linearization.relativeDifferentials_iso {S : Type u} [CommRing S] [Algebra R S]
    [(G ⊗ X).left.Over (Spec (.of S))] (s : G.left ⟶ Spec (.of S))
    (hs : (G ⊗ X).left ↘ Spec (.of S) = (fst G X).left ≫ s)
    (Ha : IsPullback γ[G,X].left ((G ⊗ X).left ↘ Spec (.of S)) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback (snd G X).left ((G ⊗ X).left ↘ Spec (.of S)) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentials G X).iso = relativeDifferentialsTransitionIso Ha Hb := by
  let _ : G.left.Over (Spec (.of S)) := ⟨s⟩
  let _ : Algebra S Γ(G.left, ⊤) := (baseRingToGlobalSections S G.left).toAlgebra
  have h : G.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap S Γ(G.left, ⊤))) = s := by
    rw [RingHom.algebraMap_toAlgebra]
    exact G.left.toSpecΓ_SpecMap_baseRingToGlobalSections S
  have Cd : CommSq (𝟙 (G ⊗ X).left) ((G ⊗ X).left ↘ Spec (.of Γ(G.left, ⊤)))
      ((G ⊗ X).left ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S Γ(G.left, ⊤)))) :=
    ⟨by rw [Category.id_comp, hs, tensorOver_over, Category.assoc, h]⟩
  refine Iso.ext ?_
  refine (pullHom_relativeDifferentialsTransitionIso Ha Hb Cd (Category.id_comp _)
    (Category.id_comp _) (isPullback_over (Over.isPullback_smul_left G X))
    (isPullback_over (Over.isPullback_snd_left_fst_left G X))).symm.trans ?_
  exact pullHom_id _

/-- The relative differentials of `X`, as a `G`-linearised sheaf of modules. -/
@[expose, simps]
def LinearizedModules.relativeDifferentials : LinearizedModules G X :=
  ⟨X.left.relativeDifferentials R, .relativeDifferentials G X⟩

end Action

end TauCeti.SchemeAction
