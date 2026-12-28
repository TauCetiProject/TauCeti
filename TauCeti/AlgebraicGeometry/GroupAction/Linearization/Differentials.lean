/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Transition
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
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
  Its two components are `LinearizedModules.relativeDifferentials_obj` and
  `LinearizedModules.relativeDifferentials_linearization_iso`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.SchemeAction

variable {R : Type u} [CommRing R]

section Action

open relativeDifferentialsTransitionIso

variable (G : Over (Spec (.of R))) [GrpObj G] [IsAffine G.left] (X : Over (Spec (.of R)))
  [ModObj G X]

/-- The isomorphism `a^* Ω[X⁄R] ≅ pr₂^* Ω[X⁄R]` for the action `a` and the projection `pr₂`. -/
private def actionDifferentialsIso :
    (pullback γ[G,X].left).obj (X.left.relativeDifferentials R) ≅
      (pullback (snd G X).left).obj (X.left.relativeDifferentials R) :=
  relativeDifferentialsTransitionIso (Y := (G ⊗ X).left)
    (isPullback_over (Over.isPullback_smul_left G X))
    (isPullback_over (Over.isPullback_snd_left_fst_left G X))

/-- The unit condition: the action and the projection both restrict to the identity along the unit
section. -/
private theorem actionDifferentialsIso_unit :
    pullHom (F := modulesPseudofunctor) (X₁ := X.left) (X₂ := X.left)
      (actionDifferentialsIso G X).hom
      ((λ_ X).inv ≫ η ▷ X).left (𝟙 X.left) (𝟙 X.left) (one_smul_left G X) (one_snd_left G X) =
    𝟙 _ := by
  rw [actionDifferentialsIso]
  have h : ((λ_ X).inv ≫ η[G] ▷ X) ≫ fst G X = toUnit X ≫ η[G] := by simp
  refine pullHom_over_eq_id (a := γ[G,X].left) (b := (snd G X).left)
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
  rw [actionDifferentialsIso]
  have : IsAffine (G ⊗ G).left := by
    rw [Over.tensorObj_left]
    infer_instance
  have Ha := Over.isPullback_smul_left G X
  have Hb := Over.isPullback_snd_left_fst_left G X
  have H₁ := Over.isPullback_whiskerRight_smul_left μ[G] X
  have H₂ := Over.isPullback_associator_snd_smul_left G G X
  have H₃ := Over.isPullback_whiskerRight_snd_left μ[G] X
  have h := relativeDifferentialsTransitionIso_hom_comp_hom
    (isPullback_over H₁) (isPullback_over H₂) (isPullback_over H₃)
  have e₁ := pullHom_over Ha Hb (fst G G) (by simp) (mul_smul_left G X)
    (whiskerLeft_smul_snd_left G X) H₁ H₂
  have e₂ := pullHom_over Ha Hb (snd G G) (by simp) rfl
    (associator_snd_snd_left G X) H₂ H₃
  have e₀ := pullHom_over Ha Hb μ[G] (by simp) rfl rfl H₁ H₃
  -- The middle term is given: the composites on the left are in a fibre of `modulesPseudofunctor`,
  -- those in `h` in the category of sheaves of modules.
  exact Eq.trans (b :=
      (relativeDifferentialsTransitionIso (isPullback_over H₁) (isPullback_over H₂)).hom ≫
        (relativeDifferentialsTransitionIso (isPullback_over H₂) (isPullback_over H₃)).hom)
    (congrArg₂ (· ≫ ·) e₁ e₂) (h.trans e₀.symm)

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

/-- The isomorphism of the canonical linearisation is `actionDifferentialsIso`. -/
private theorem Linearization.relativeDifferentials_iso_eq_actionDifferentialsIso :
    (relativeDifferentials G X).iso = actionDifferentialsIso G X :=
  rfl

/-- The canonical linearisation is the transition isomorphism of the differentials for any affine
model of `G`. Given `s : G ⟶ Spec S`, suppose the structure map of `G × X` to `Spec S` is
`pr₁ ≫ s` and the action and the projection are cartesian over `Spec S ⟶ Spec R`. For example,
`s` can be the identity if `G` is `Spec S`. -/
theorem Linearization.relativeDifferentials_iso {S : Type u} [CommRing S] [Algebra R S]
    [(G ⊗ X).left.Over (Spec (.of S))] (s : G.left ⟶ Spec (.of S))
    (hs : (G ⊗ X).left ↘ Spec (.of S) = (fst G X).left ≫ s)
    (Ha : IsPullback γ[G,X].left ((G ⊗ X).left ↘ Spec (.of S)) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (Hb : IsPullback (snd G X).left ((G ⊗ X).left ↘ Spec (.of S)) (X.left ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (relativeDifferentials G X).iso = relativeDifferentialsTransitionIso Ha Hb := by
  let _ : Algebra S Γ(G.left, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ s.appTop).hom.toAlgebra
  have h : G.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap S Γ(G.left, ⊤))) = s := by
    rw [Scheme.toSpecΓ_SpecMap_eq_iff, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have Cd : CommSq (𝟙 (G ⊗ X).left) ((G ⊗ X).left ↘ Spec (.of Γ(G.left, ⊤)))
      ((G ⊗ X).left ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S Γ(G.left, ⊤)))) :=
    ⟨by rw [Category.id_comp, hs, tensorOver_over, Category.assoc, h]⟩
  rw [relativeDifferentials_iso_eq_actionDifferentialsIso, actionDifferentialsIso]
  refine Iso.ext ?_
  rw [← pullHom_relativeDifferentialsTransitionIso Ha Hb Cd (Category.id_comp _)
    (Category.id_comp _)]
  -- `pullHom_id` is stated in a fibre of `modulesPseudofunctor`, which is `(G ⊗ X).left.Modules` by
  -- definition.
  exact pullHom_id _

/-- The relative differentials of `X`, as a `G`-linearised sheaf of modules. -/
def LinearizedModules.relativeDifferentials : LinearizedModules G X :=
  ⟨X.left.relativeDifferentials R, .relativeDifferentials G X⟩

/-- The sheaf of modules underlying `LinearizedModules.relativeDifferentials` is `Ω[X⁄R]`. -/
@[simp]
lemma LinearizedModules.relativeDifferentials_obj :
    (relativeDifferentials G X).obj = X.left.relativeDifferentials R :=
  (rfl)

/-- The linearisation of `LinearizedModules.relativeDifferentials` is the canonical one, up to the
equality of the underlying sheaves of modules. -/
@[simp]
lemma LinearizedModules.relativeDifferentials_linearization_iso :
    (relativeDifferentials G X).linearization.iso =
      (pullback γ[G,X].left).mapIso (eqToIso (relativeDifferentials_obj G X)) ≪≫
        (Linearization.relativeDifferentials G X).iso ≪≫
          (pullback (snd G X).left).mapIso (eqToIso (relativeDifferentials_obj G X).symm) := by
  have h : (Linearization.relativeDifferentials G X).iso =
      (pullback γ[G,X].left).mapIso (Iso.refl _) ≪≫ (Linearization.relativeDifferentials G X).iso ≪≫
        (pullback (snd G X).left).mapIso (Iso.refl _) := by
    simp
  -- By definition the two components of `LinearizedModules.relativeDifferentials` are `Ω[X⁄R]` and
  -- its canonical linearisation, so `eqToIso` is the identity.
  exact h

end Action

end TauCeti.SchemeAction
