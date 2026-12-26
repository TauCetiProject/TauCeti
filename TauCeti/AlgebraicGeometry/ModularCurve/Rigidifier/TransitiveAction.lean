/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.FreeAction
import TauCeti.AlgebraicGeometry.Descent.Galois

/-!
# Transitive actions on a rigidifier

Let a group `G` act on a moduli problem `𝒬` over `Ell/B`. This file studies the condition that `G`
permutes transitively the `𝒬`-structures on every elliptic curve over an algebraically closed field.
For `N ≠ 0` it holds for `GL₂(ℤ/N)` acting on the naive full level problem `[Γ(N)]^naive`.

If `𝒬` is moreover étale over `Ell/B`, and `V` represents the simultaneous problem `(𝒫, 𝒬)`, then
the `𝒬`-structure can be forgotten after dividing by `G`: a `G`-invariant morphism out of `𝕄(𝒫, 𝒬)`
takes the same value at two points with the same underlying `𝒫`-structure.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.ActsTransitivelyOnGeometricPoints`: the condition on the
  action of `G` on `𝒬`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.actsTransitivelyOnGeometricPoints_gammaNaiveAction`: the
  case of `[Γ(N)]^naive`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.ActsTransitivelyOnGeometricPoints.base_comp_eq`: the
  value of a `G`-invariant morphism out of `𝕄(𝒫, 𝒬)` at a point depends only on its `𝒫`-structure.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §§4.7 and 8.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P Q : ModuliProblem B}

/-- An action `ρ` of `G` on a moduli problem `𝒬` is **transitive on geometric points** if `G`
permutes transitively the `𝒬`-structures on every elliptic curve over an algebraically closed field.
There may be no such structure at all. -/
def ActsTransitivelyOnGeometricPoints {G : Type*} [Monoid G] (ρ : G →* Aut Q) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B)
    (E : EllipticCurveGeom (Spec (.of K))) (β β' : Q.obj (op ⟨_, s, E⟩)),
    ∃ g : G, (ρ g).asIso.hom.app (op ⟨_, s, E⟩) β = β'

/-- The defining condition of `ActsTransitivelyOnGeometricPoints`. -/
theorem actsTransitivelyOnGeometricPoints_iff {G : Type*} [Monoid G] {ρ : G →* Aut Q} :
    ActsTransitivelyOnGeometricPoints ρ ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))
      (β β' : Q.obj (op ⟨_, s, E⟩)), ∃ g : G, (ρ g).asIso.hom.app (op ⟨_, s, E⟩) β = β' :=
  Iff.rfl

open Matrix.GeneralLinearGroup in
/-- For `N ≠ 0`, the group `GL₂(ℤ/N)` permutes transitively the naive full level `N` structures on
an elliptic curve over an algebraically closed field: they are the bases of its `N`-torsion if `N`
is invertible in the field, and there are none otherwise. -/
theorem actsTransitivelyOnGeometricPoints_gammaNaiveAction {N : ℕ} [NeZero N] :
    ActsTransitivelyOnGeometricPoints (gammaNaiveAction B N) := by
  intro K _ _ s E β β'
  let X : EllObj B := ⟨_, s, E⟩
  have hK : (N : K) ≠ 0 := by
    let z : Spec (.of K) := default
    exact (Spec.natCast_residueField_ne_zero_iff z).mp
      (EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero
        (naiveLevelEquiv X β).property z)
  obtain ⟨g, hg, -⟩ := EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp E hK
    (naiveLevelEquiv X β).property (naiveLevelEquiv X β').property
  refine ⟨.op (adjugateTranspose g), (naiveLevelEquiv X).injective (Subtype.ext ?_)⟩
  rw [naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op,
    adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]
  exact hg.symm

variable {G : Type*} [Group G] {ρ : G →* Aut Q}

/-- If `G` acts transitively on geometric points, then it permutes transitively the points of the
representing scheme `𝒬_{E/S}` over a geometric point of `S`. -/
theorem ActsTransitivelyOnGeometricPoints.exists_comp_schemeAction_eq
    (hρ : ActsTransitivelyOnGeometricPoints ρ) (D : Q.RelRepData) (X : EllObj B)
    {K : Type u} [Field K] [IsAlgClosed K] {x y : Spec (.of K) ⟶ (D.rep X).left}
    (hxy : x ≫ (D.rep X).hom = y ≫ (D.rep X).hom) :
    ∃ g, x ≫ (D.schemeAction ρ X g).asIso.hom = y := by
  let T : Over X.base := Over.mk (x ≫ (D.rep X).hom)
  let x' : T ⟶ D.rep X := Over.homMk x
  let y' : T ⟶ D.rep X := Over.homMk y hxy.symm
  obtain ⟨g, hg⟩ := hρ K _ _ ((D.representableBy X).homEquiv x') ((D.representableBy X).homEquiv y')
  refine ⟨g, ?_⟩
  have h : x' ≫ RelRepData.mapRep D D (ρ g).asIso.hom X = y' :=
    (D.representableBy X).homEquiv.injective ((RelRepData.homEquiv_comp_mapRep _ X x').trans hg)
  rw [RelRepData.schemeAction_asIso_hom]
  exact congrArg CommaMorphism.left h

/-- The morphism `𝒬_{E/S} ⟶ 𝕄(𝒫, 𝒬)` attached to a `𝒫`-structure on `E/S` is equivariant for `G`. -/
theorem RelRepData.schemeAction_comp_rigidification_base (D : Q.RelRepData) {V : EllObj B}
    (R : (P ⊗ Q).RepresentableBy V) {X : EllObj B} (α : P.obj (op X)) (g : G) :
    (D.schemeAction ρ X g).asIso.hom ≫ (D.rigidification R α).base =
      (D.rigidification R α).base ≫ (simultaneousAction R ρ g).asIso.hom.base := by
  have h : X.baseChangeFunctor.map (mapRep D D (ρ g).asIso.hom X) ≫ D.rigidification R α =
      D.rigidification R α ≫ (simultaneousAction R ρ g).asIso.hom := by
    refine R.homEquiv.injective ?_
    rw [homEquiv_comp_simultaneousAction_hom, homEquiv_rigidification, R.homEquiv_comp,
      homEquiv_rigidification]
    refine Prod.ext ?_ ?_
    · rw [Functor.Monoidal.tensorObj_map_apply_fst, ← Functor.map_comp_apply, ← op_comp,
        EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
    · rw [Functor.Monoidal.tensorObj_map_apply_snd, map_baseChangeFunctor_map_mapRep]
  rw [schemeAction_asIso_hom, ← EllObj.comp_base, ← h, EllObj.comp_base,
    EllObj.baseChangeFunctor_map_base]
  -- the bases of `X.baseChangeFunctor.obj T` are `T.left` by definition of `baseChangeFunctor`
  rfl

/-- **Forgetting an étale rigidifier.** Let `𝒬` be étale over `Ell/B`, let `G` act on it
transitively on geometric points, and let `V` represent `(𝒫, 𝒬)`. If two arrows `k` and `l` to `V`
classify pairs with the same `𝒫`-structure, then they have the same composite with every
`G`-invariant morphism out of `𝕄(𝒫, 𝒬) = V.base`. -/
theorem ActsTransitivelyOnGeometricPoints.base_comp_eq (hρ : ActsTransitivelyOnGeometricPoints ρ)
    (D : Q.RelRepData) (he : D.HasProperty @Etale) {V : EllObj B}
    (R : (P ⊗ Q).RepresentableBy V) {Z : Scheme.{u}} (q : V.base ⟶ Z)
    (hq : ∀ g, (simultaneousAction R ρ g).asIso.hom.base ≫ q = q) {W : EllObj B} (k l : W ⟶ V)
    (hkl : (R.homEquiv k).1 = (R.homEquiv l).1) : k.base ≫ q = l.base ≫ q := by
  have := D.hasProperty_iff.mp he W
  -- a `𝒬`-structure on `W` is a section of `𝒬_W ⟶ W`, which is therefore surjective
  have hsec (β : Q.obj (op W)) : (D.classify (𝟙 W) β).base ≫ (D.rep W).hom = 𝟙 W.base := by
    have := congrArg EllObj.Hom.base (D.classify_comp_baseChangeFunctorHom (𝟙 W) β)
    rwa [EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at this
  have : Surjective (D.rep W).hom :=
    have : Surjective ((D.classify (𝟙 W) (R.homEquiv k).2).base ≫ (D.rep W).hom) :=
      hsec _ ▸ inferInstanceAs (Surjective (𝟙 W.base))
    .of_comp (D.classify (𝟙 W) (R.homEquiv k).2).base _
  let r := D.rigidification R (R.homEquiv k).1
  -- the base of `W.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  let u : (D.rep W).left ⟶ V.base := r.base
  have hu (g : G) : (D.schemeAction ρ W g).asIso.hom ≫ u =
      u ≫ (simultaneousAction R ρ g).asIso.hom.base := D.schemeAction_comp_rigidification_base R _ g
  obtain ⟨h₀, hh₀, -⟩ := Scheme.existsUnique_comp_eq_of_etale_of_transitive (π := (D.rep W).hom)
    (fun g ↦ (D.schemeAction ρ W g).asIso.hom) (D.schemeAction_asIso_hom_comp_hom ρ W)
    (fun K _ _ x y hxy ↦ hρ.exists_comp_schemeAction_eq D W hxy) (u ≫ q) fun g ↦ by
      rw [← Category.assoc, hu, Category.assoc, hq]
  -- an arrow `m` to `V` with the given `𝒫`-structure factors through `r`
  have key (m : W ⟶ V) (hm : (R.homEquiv m).1 = (R.homEquiv k).1) : m.base ≫ q = h₀ := by
    let a := D.classify (𝟙 W) (R.homEquiv m).2
    have ha : a ≫ W.baseChangeFunctorHom (D.rep W) = 𝟙 W :=
      D.classify_comp_baseChangeFunctorHom _ _
    have har : a ≫ r = m := by
      refine R.homEquiv.injective ?_
      rw [R.homEquiv_comp, D.homEquiv_rigidification]
      refine Prod.ext ?_ ?_
      · rw [Functor.Monoidal.tensorObj_map_apply_fst, ← Functor.map_comp_apply, ← op_comp, ha,
          op_id, Functor.map_id_apply, hm]
      · rw [Functor.Monoidal.tensorObj_map_apply_snd]
        exact D.map_classify_universal _ _
    let c : W.base ⟶ (D.rep W).left := a.base
    have hb : c ≫ (D.rep W).hom = 𝟙 _ := hsec _
    have hm' : m.base = c ≫ u := (congrArg EllObj.Hom.base har).symm.trans (EllObj.comp_base _ _)
    calc
      m.base ≫ q = c ≫ u ≫ q := by rw [hm', Category.assoc]
      _ = c ≫ (D.rep W).hom ≫ h₀ := by rw [hh₀]
      _ = h₀ := by rw [reassoc_of% hb]
  rw [key k rfl, key l hkl.symm]

end TauCeti.AlgebraicGeometry.ModuliProblem
