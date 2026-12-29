/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib
public import TauCeti.CategoryTheory.Sites.GroupoidObject.MonoidAction
public import TauCeti.CategoryTheory.Sites.GroupoidObject.Restriction
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# The action groupoid of an additive group object

Let `C` be a cartesian monoidal category and `E` an additive group object of `C` acting on an object
`X`. The action groupoid of `E` on `X` is the groupoid object with objects the points of `X` and
arrows the points of `E ⊗ X`: a point `(e, x)` is an arrow from `x` to `e +ᵥ x`, and the composite
of `(e, x)` followed by `(e', e +ᵥ x)` is `(e' + e, x)`. The presheaves of objects and of arrows are
representable, so they are sheaves for every subcanonical topology.

An equivariant pair of a homomorphism `τ : E ⟶ E'` and a morphism `f : X ⟶ X'` induces a morphism of
action groupoids, compatibly with identities and composites. If a monoid object `R` acts on `E` by
additive maps and on `X`, and the action of `E` on `X` distributes over the actions of `R`
(`TauCeti.CategoryTheory.SMulVAddDistribClass`), then the presheaf of monoids of points of `R` acts
on the action groupoid by `c • (e, x) = (c • e, c • x)`.

The basic example is a vector bundle `E` acting on a cone `X` over a scheme, with `R` the affine
line; the quotient stack of the action groupoid is then the cone stack `[X/E]`.

The morphism of action groupoids given by `(τ, f)` is a restriction, which makes the induced
morphism of quotient stacks fully faithful, exactly when every point `g` of `E'` moving `f x` to
`f x'` is `τ e` for a unique point `e` of `E` moving `x` to `x'`; equivalently, when the square
```
E ⊗ X ---τ ⊗ₘ f---> E' ⊗ X'
  |                    |
  v                    v
X ⊗ X ---f ⊗ₘ f---> X' ⊗ X'
```
with vertical maps `(e, x) ↦ (x, e +ᵥ x)` is cartesian. It is moreover a local equivalence, which
makes the induced morphism of quotient stacks an equivalence, exactly when the action morphism
`E' ⊗ X ⟶ X'`, `(g, x) ↦ g +ᵥ f x`, generates a covering sieve. This is the equivalence criterion
of Behrend and Fantechi for presentations `[C/E] ⟶ [D/F]` of cone stacks (Proposition 1.7), with
the cartesian condition asked of the whole square. For actions by translation along homomorphisms
`d : E ⟶ A` and `d' : E' ⟶ A'`, as for the presentation `[E₁/E₀]` of a two-term complex of vector
bundles, the whole square is cartesian if and only if the square of `d` over `d'` is, which is the
condition of Proposition 1.7.

## Main declarations

* `TauCeti.CategoryTheory.AddModObj.actionGroupoid E X`: the action groupoid.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.hom τ f h`: the morphism of action groupoids
  given by an equivariant pair.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.monoidAction E X R hE`: the action of the
  points of `R` on the action groupoid.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isRestriction_hom_iff`,
  `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isRestriction_hom_iff_isPullback`,
  `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isLocalEquivalence_hom_iff`: the criteria.
* `TauCeti.CategoryTheory.AddModObj.actionGroupoid.isRestriction_hom_iff_isPullback_of_vadd_eq_add`:
  the cartesian condition for translation actions.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj AddMonObj

namespace TauCeti.CategoryTheory.AddModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The action groupoid of an additive group object `E` acting on `X`: objects are points of `X`,
arrows are points of `E ⊗ X`, a point `(e, x)` goes from `x` to `e +ᵥ x`, and `(e, x)` followed by
`(e', e +ᵥ x)` is `(e' + e, x)`. It is an abbreviation because its sections are, by definition,
morphisms to `X` and to `E ⊗ X`. -/
abbrev actionGroupoid (E X : C) [AddGrpObj E] [AddModObj E X] : GroupoidObject.{v} C where
  X := yoneda.obj X
  R := yoneda.obj (E ⊗ X)
  s := yoneda.map (snd E X)
  t := yoneda.map δ[E,X]
  e := yoneda.map (lift 0 (𝟙 X))
  i := yoneda.map (lift (-fst E X) δ[E,X])
  c U := fun (f g : unop U ⟶ E ⊗ X) _ ↦ lift (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X)
  -- The sections and the restriction maps of the presheaves `yoneda.obj X` and `yoneda.obj (E ⊗ X)`
  -- are morphisms and their composition by definition, so the laws are those for points of `E ⊗ X`.
  map_c U V φ := fun (f g : unop U ⟶ E ⊗ X) _ ↦ TauCeti.AddModObj.comp_actionComp φ.unop f g
  s_e U := fun (x : unop U ⟶ X) ↦ show (x ≫ lift 0 (𝟙 X)) ≫ snd E X = x by simp
  t_e U := fun (x : unop U ⟶ X) ↦ show (x ≫ lift 0 (𝟙 X)) ≫ δ[E,X] = x by
    rw [Category.assoc, TauCeti.AddModObj.actionUnit_vadd, Category.comp_id]
  s_c U := fun (f g : unop U ⟶ E ⊗ X) _ ↦ lift_snd (g ≫ fst E X + f ≫ fst E X) (f ≫ snd E X)
  t_c U := fun (f g : unop U ⟶ E ⊗ X) (h : f ≫ δ[E,X] = g ≫ snd E X) ↦
    TauCeti.AddModObj.actionComp_vadd f g h
  e_c U := fun (f : unop U ⟶ E ⊗ X) ↦ TauCeti.AddModObj.actionUnit_actionComp f
  c_e U := fun (f : unop U ⟶ E ⊗ X) ↦ TauCeti.AddModObj.actionComp_actionUnit f
  c_assoc U := fun (f g k : unop U ⟶ E ⊗ X) _ _ ↦ TauCeti.AddModObj.actionComp_assoc f g k
  s_i U := fun (f : unop U ⟶ E ⊗ X) ↦
    show (f ≫ lift (-fst E X) δ[E,X]) ≫ snd E X = f ≫ δ[E,X] by simp
  t_i U := fun (f : unop U ⟶ E ⊗ X) ↦
    show (f ≫ lift (-fst E X) δ[E,X]) ≫ δ[E,X] = f ≫ snd E X by
    rw [Category.assoc, TauCeti.AddModObj.actionInv_vadd]
  c_i U := fun (f : unop U ⟶ E ⊗ X) ↦ TauCeti.AddModObj.actionComp_actionInv f
  i_c U := fun (f : unop U ⟶ E ⊗ X) ↦ TauCeti.AddModObj.actionInv_actionComp f

namespace actionGroupoid

variable {E E' E'' X X' X'' : C} [AddGrpObj E] [AddModObj E X] [AddGrpObj E'] [AddModObj E' X']
  [AddGrpObj E''] [AddModObj E'' X'']

/-- The morphism of action groupoids given by a homomorphism `τ : E ⟶ E'` and a morphism
`f : X ⟶ X'` with `f (e +ᵥ x) = τ e +ᵥ f x`: it is `f` on objects and `(e, x) ↦ (τ e, f x)` on
arrows. -/
def hom (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) :
    GroupoidObject.Hom (actionGroupoid E X) (actionGroupoid E' X') where
  homX := yoneda.map f
  homR := yoneda.map (τ ⊗ₘ f)
  -- As for `actionGroupoid`, `show` unfolds sections of representable presheaves to morphisms.
  s_homR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show (r ≫ (τ ⊗ₘ f)) ≫ snd E' X' = (r ≫ snd E X) ≫ f by simp
  t_homR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show (r ≫ (τ ⊗ₘ f)) ≫ δ[E',X'] = (r ≫ δ[E,X]) ≫ f by simp [h]
  homR_c U := fun (r r' : unop U ⟶ E ⊗ X) _ ↦
    show lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ (τ ⊗ₘ f) =
      lift ((r' ≫ (τ ⊗ₘ f)) ≫ fst E' X' + (r ≫ (τ ⊗ₘ f)) ≫ fst E' X')
        ((r ≫ (τ ⊗ₘ f)) ≫ snd E' X') by
    ext <;> simp [AddMonObj.add_comp]

@[simp]
lemma hom_homX (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) : (hom τ f h).homX = yoneda.map f :=
  (rfl)

@[simp]
lemma hom_homR (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) : (hom τ f h).homR = yoneda.map (τ ⊗ₘ f) :=
  (rfl)

/-- The morphism of action groupoids given by identities is the identity. -/
@[simp]
lemma hom_id : hom (𝟙 E) (𝟙 X) (by simp) = GroupoidObject.Hom.id (actionGroupoid E X) := by
  ext1 <;> simp

/-- The morphism of action groupoids given by a composite is the composite. -/
lemma hom_comp (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X')
    (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X']) (τ' : E' ⟶ E'') [IsAddMonHom τ'] (f' : X' ⟶ X'')
    (h' : δ[E',X'] ≫ f' = (τ' ⊗ₘ f') ≫ δ[E'',X'']) :
    hom (τ ≫ τ') (f ≫ f') (by simp [reassoc_of% h, h']) = (hom τ f h).comp (hom τ' f' h') := by
  ext1 <;> simp [← tensorHom_comp_tensorHom]

section Action

variable (E X) (R : C) [MonObj R] [ModObj R E] [ModObj R X] [SMulVAddDistribClass R E X]

/-- If a monoid object `R` acts on `E` by additive maps and on `X`, and
`c • (e +ᵥ x) = c • e +ᵥ c • x`, then the points of `R` act on the action groupoid of `E` on `X` by
`c • x` on objects and `c • (e, x) = (c • e, c • x)` on arrows. -/
@[expose, simps]
def monoidAction
    (hE : ∀ ⦃T : C⦄ (c : T ⟶ R) (e e' : T ⟶ E), c • (e + e') = c • e + c • e') :
    GroupoidObject.MonoidAction (yonedaMonObj R) (actionGroupoid E X) where
  smulX U := fun (c : unop U ⟶ R) (x : unop U ⟶ X) ↦ c • x
  smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X))
  -- As for `actionGroupoid`, `show` unfolds sections of representable presheaves to morphisms.
  one_smulX U := fun (x : unop U ⟶ X) ↦ one_smul (unop U ⟶ R) x
  one_smulR U := fun (r : unop U ⟶ E ⊗ X) ↦
    show lift ((1 : unop U ⟶ R) • (r ≫ fst E X)) ((1 : unop U ⟶ R) • (r ≫ snd E X)) = r by
    rw [one_smul, one_smul, lift_comp_fst_snd]
  mul_smulX U := fun (a b : unop U ⟶ R) (x : unop U ⟶ X) ↦ mul_smul a b x
  mul_smulR U := fun (a b : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show lift ((a * b) • (r ≫ fst E X)) ((a * b) • (r ≫ snd E X)) =
      lift (a • (lift (b • (r ≫ fst E X)) (b • (r ≫ snd E X)) ≫ fst E X))
        (a • (lift (b • (r ≫ fst E X)) (b • (r ≫ snd E X)) ≫ snd E X)) by
    rw [lift_fst, lift_snd, mul_smul, mul_smul]
  map_smulX U V φ := fun (c : unop U ⟶ R) (x : unop U ⟶ X) ↦ ModObj.comp_smul φ.unop c x
  map_smulR U V φ := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show φ.unop ≫ lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) =
      lift ((φ.unop ≫ c) • ((φ.unop ≫ r) ≫ fst E X))
        ((φ.unop ≫ c) • ((φ.unop ≫ r) ≫ snd E X)) by
    rw [comp_lift, ModObj.comp_smul, ModObj.comp_smul, Category.assoc, Category.assoc]
  s_smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    lift_snd (c • (r ≫ fst E X)) (c • (r ≫ snd E X))
  t_smulR U := fun (c : unop U ⟶ R) (r : unop U ⟶ E ⊗ X) ↦
    show lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ δ[E,X] = c • (r ≫ δ[E,X]) by
    rw [comp_vadd_eq_fst_vadd_snd, comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, smul_vadd_distrib]
  smulR_c U := fun (c : unop U ⟶ R) (r r' : unop U ⟶ E ⊗ X) _ ↦
    show lift (c • (lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ fst E X))
        (c • (lift (r' ≫ fst E X + r ≫ fst E X) (r ≫ snd E X) ≫ snd E X)) =
      lift (lift (c • (r' ≫ fst E X)) (c • (r' ≫ snd E X)) ≫ fst E X +
          lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ fst E X)
        (lift (c • (r ≫ fst E X)) (c • (r ≫ snd E X)) ≫ snd E X) by
    simp only [lift_fst, lift_snd, hE]

end Action

section Equivalence

variable (τ : E ⟶ E') [IsAddMonHom τ] (f : X ⟶ X') (h : δ[E,X] ≫ f = (τ ⊗ₘ f) ≫ δ[E',X'])

/-- The morphism of action groupoids given by `(τ, f)` exhibits the action groupoid of `E` on `X` as
a restriction if and only if every point `g` of `E'` which moves `f x` to `f x'` is `τ e` for a
unique point `e` of `E` which moves `x` to `x'`. -/
theorem isRestriction_hom_iff :
    (hom τ f h).IsRestriction ↔ ∀ ⦃T : C⦄ (x x' : T ⟶ X) (g : T ⟶ E'),
      g +ᵥ x ≫ f = x' ≫ f → ∃! e : T ⟶ E, e ≫ τ = g ∧ e +ᵥ x = x' := by
  rw [GroupoidObject.Hom.isRestriction_iff]
  -- The sections of the presheaves of the action groupoids are morphisms, and the source, target
  -- and arrow maps are composition with `snd`, `δ` and `τ ⊗ₘ f`.
  change (∀ ⦃U : Cᵒᵖ⦄ (x x' : unop U ⟶ X) (r' : unop U ⟶ E' ⊗ X'), r' ≫ snd E' X' = x ≫ f →
      r' ≫ δ[E',X'] = x' ≫ f → ∃! r : unop U ⟶ E ⊗ X,
        r ≫ (τ ⊗ₘ f) = r' ∧ r ≫ snd E X = x ∧ r ≫ δ[E,X] = x') ↔ _
  refine ⟨fun H T x x' g hg ↦ ?_, fun H U x x' r' hs ht ↦ ?_⟩
  · obtain ⟨r, ⟨h₀, h₁, h₂⟩, hu⟩ := H (U := op T) x x' (lift g (x ≫ f)) (lift_snd _ _)
      (by rw [comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hg])
    rw [comp_vadd_eq_fst_vadd_snd, h₁] at h₂
    refine ⟨r ≫ fst E X, ⟨?_, h₂⟩, fun e ⟨he, hx⟩ ↦ ?_⟩
    · simpa using h₀ =≫ fst E' X'
    · have := hu (lift e x) ⟨by ext <;> simp [he], lift_snd _ _, by
        rw [comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hx]⟩
      rw [← this, lift_fst]
  · obtain ⟨e, ⟨he, hx⟩, hu⟩ := H x x' (r' ≫ fst E' X')
      (by rw [← hs, ← comp_vadd_eq_fst_vadd_snd, ht])
    refine ⟨lift e x, ⟨by ext <;> simp [he, hs], lift_snd _ _, by
      rw [comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hx]⟩, fun r ⟨h₀, h₁, h₂⟩ ↦ ?_⟩
    rw [comp_vadd_eq_fst_vadd_snd, h₁] at h₂
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by rw [lift_snd, h₁])
    rw [lift_fst]
    exact hu _ ⟨by simpa using h₀ =≫ fst E' X', h₂⟩

/-- **The equivalence criterion, cartesian part.** The morphism of action groupoids given by
`(τ, f)` exhibits the action groupoid of `E` on `X` as a restriction if and only if the square of
`τ ⊗ₘ f : E ⊗ X ⟶ E' ⊗ X'` over `f ⊗ₘ f : X ⊗ X ⟶ X' ⊗ X'`, along `(e, x) ↦ (x, e +ᵥ x)`, is
cartesian. -/
theorem isRestriction_hom_iff_isPullback :
    (hom τ f h).IsRestriction ↔
      IsPullback (τ ⊗ₘ f) (lift (snd E X) δ[E,X]) (lift (snd E' X') δ[E',X']) (f ⊗ₘ f) := by
  have w : (τ ⊗ₘ f) ≫ lift (snd E' X') δ[E',X'] = lift (snd E X) δ[E,X] ≫ (f ⊗ₘ f) := by
    ext <;> simp [h]
  rw [IsPullback.iff_existsUnique w, isRestriction_hom_iff]
  refine ⟨fun H T r' q hq ↦ ?_, fun H T x x' g hg ↦ ?_⟩
  · have hs : r' ≫ snd E' X' = q ≫ fst X X ≫ f := by simpa using hq =≫ fst X' X'
    have ht : r' ≫ δ[E',X'] = q ≫ snd X X ≫ f := by simpa using hq =≫ snd X' X'
    obtain ⟨e, ⟨he, hx⟩, hu⟩ := H (q ≫ fst X X) (q ≫ snd X X) (r' ≫ fst E' X')
      (by rw [Category.assoc, Category.assoc, ← hs, ← comp_vadd_eq_fst_vadd_snd, ht])
    refine ⟨lift e (q ≫ fst X X), ⟨by ext <;> simp [he, hs], by
      ext <;> simp [comp_vadd_eq_fst_vadd_snd (lift e _), hx]⟩, fun r ⟨h₀, h₁⟩ ↦ ?_⟩
    have h₁₁ : r ≫ snd E X = q ≫ fst X X := by simpa using h₁ =≫ fst X X
    have h₁₂ : r ≫ δ[E,X] = q ≫ snd X X := by simpa using h₁ =≫ snd X X
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by rw [lift_snd, h₁₁])
    rw [lift_fst]
    exact hu _ ⟨by simpa using h₀ =≫ fst E' X', by rw [← h₁₁, ← comp_vadd_eq_fst_vadd_snd, h₁₂]⟩
  · obtain ⟨r, ⟨h₀, h₁⟩, hu⟩ := H (lift g (x ≫ f)) (lift x x') (by
      ext <;> simp [comp_vadd_eq_fst_vadd_snd (lift g _), hg])
    have h₁₁ : r ≫ snd E X = x := by simpa using h₁ =≫ fst X X
    have h₁₂ : r ≫ δ[E,X] = x' := by simpa using h₁ =≫ snd X X
    refine ⟨r ≫ fst E X, ⟨by simpa using h₀ =≫ fst E' X', by
      rw [← h₁₁, ← comp_vadd_eq_fst_vadd_snd, h₁₂]⟩, fun e ⟨he, hx⟩ ↦ ?_⟩
    rw [← hu (lift e x) ⟨by ext <;> simp [he], by
      ext <;> simp [comp_vadd_eq_fst_vadd_snd (lift e x), hx]⟩, lift_fst]

/-- **The equivalence criterion for presentations by additive actions.** For a topology `J`, the
morphism of action groupoids given by `(τ, f)` is a local equivalence if and only if the square of
`τ ⊗ₘ f` over `f ⊗ₘ f` is cartesian (`isRestriction_hom_iff_isPullback`) and the action morphism
`E' ⊗ X ⟶ X'`, `(g, x) ↦ g +ᵥ f x`, generates a covering sieve of `X'`. -/
theorem isLocalEquivalence_hom_iff (J : GrothendieckTopology C) :
    (hom τ f h).IsLocalEquivalence J ↔
      IsPullback (τ ⊗ₘ f) (lift (snd E X) δ[E,X]) (lift (snd E' X') δ[E',X']) (f ⊗ₘ f) ∧
        Sieve.generate (Presieve.singleton (E' ◁ f ≫ δ[E',X'])) ∈ J X' := by
  rw [← isRestriction_hom_iff_isPullback τ f h]
  -- As in `isRestriction_hom_iff`, sections of the presheaves of the action groupoids are
  -- morphisms, and restriction is precomposition.
  refine ⟨fun hF ↦ ⟨hF.isRestriction, ?_⟩, fun ⟨hF, hJ⟩ ↦ ⟨hF, fun {U} (y : U ⟶ X') ↦
    ⟨_, J.pullback_stable y hJ, fun V φ ⟨Z, k, p, hp, hk⟩ ↦ ?_⟩⟩⟩
  · obtain ⟨S, hS, hy⟩ := hF.exists_covering (U := X') (𝟙 X')
    refine J.superset_covering (fun V φ hφ ↦ ?_) hS
    obtain ⟨x, (r : V ⟶ E' ⊗ X'), (hs : r ≫ snd E' X' = x ≫ f),
      (ht : r ≫ δ[E',X'] = φ ≫ 𝟙 X')⟩ := hy φ hφ
    refine ⟨_, lift (r ≫ fst E' X') x, _, Presieve.singleton.mk, ?_⟩
    rw [lift_whiskerLeft_assoc, ← hs, lift_comp_fst_snd, ht, Category.comp_id]
  · cases hp
    exact ⟨k ≫ snd E' X, k ≫ (E' ◁ f), (by simp : (k ≫ (E' ◁ f)) ≫ snd E' X' = (k ≫ snd E' X) ≫ f),
      (by simpa using hk : (k ≫ (E' ◁ f)) ≫ δ[E',X'] = φ ≫ y)⟩

end Equivalence

section Translation

variable {A A' : C} [AddGrpObj A] [AddGrpObj A'] [AddModObj E A] [AddModObj E' A']
  {d : E ⟶ A} {d' : E' ⟶ A'}

/-- **The equivalence criterion for translation actions.** Let `E` act on `A` and `E'` on `A'` by
translation along homomorphisms `d : E ⟶ A` and `d' : E' ⟶ A'`, and let `ψ : A ⟶ A'` be a
homomorphism equivariant along `τ`, so that `d ≫ ψ = τ ≫ d'`. Then the square of arrows of the
action groupoids is cartesian if and only if the square of `d` over `d'` is. -/
theorem isRestriction_hom_iff_isPullback_of_vadd_eq_add
    (hd : ∀ ⦃T : C⦄ (e : T ⟶ E) (a : T ⟶ A), e +ᵥ a = e ≫ d + a)
    (hd' : ∀ ⦃T : C⦄ (e : T ⟶ E') (a : T ⟶ A'), e +ᵥ a = e ≫ d' + a)
    (τ : E ⟶ E') [IsAddMonHom τ] (ψ : A ⟶ A') [IsAddMonHom ψ]
    (h : δ[E,A] ≫ ψ = (τ ⊗ₘ ψ) ≫ δ[E',A']) :
    (hom τ ψ h).IsRestriction ↔ IsPullback d τ ψ d' := by
  -- the square of `d` over `d'` commutes: evaluate `h` at the point `(𝟙 E, 0)` of `E ⊗ A`
  have hψ : d ≫ ψ = τ ≫ d' := by
    have h₀ := lift (𝟙 E) (0 : E ⟶ A) ≫= h
    rw [← Category.assoc, comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hd, ← Category.assoc,
      lift_map, comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hd', AddMonObj.zero_comp, add_zero,
      add_zero, Category.id_comp, Category.id_comp] at h₀
    exact h₀
  rw [isRestriction_hom_iff, IsPullback.iff_existsUnique hψ]
  refine ⟨fun H T a g hg ↦ ?_, fun H T x x' g hg ↦ ?_⟩
  · obtain ⟨e, ⟨he, ha⟩, hu⟩ := H 0 a g (by rw [hd', AddMonObj.zero_comp, add_zero, hg])
    rw [hd, add_zero] at ha
    exact ⟨e, ⟨ha, he⟩, fun e' ⟨ha', he'⟩ ↦ hu e' ⟨he', by rw [hd, add_zero, ha']⟩⟩
  · rw [hd'] at hg
    -- the point `x' - x` of `A`, which `g` moves to `0` after `ψ`
    have hψx : (x' + -x) ≫ ψ = g ≫ d' := by
      rw [← add_neg_eq_iff_eq_add.2 hg.symm, eq_add_neg_iff_add_eq, ← AddMonObj.add_comp,
        neg_add_cancel_right]
    obtain ⟨e, ⟨he, hg'⟩, hu⟩ := H (x' + -x) g hψx
    refine ⟨e, ⟨hg', by rw [hd, he, neg_add_cancel_right]⟩, fun e' ⟨hg'', hx⟩ ↦ hu e' ⟨?_, hg''⟩⟩
    rw [hd] at hx
    rw [← hx, add_neg_cancel_right]

end Translation

end actionGroupoid

end TauCeti.CategoryTheory.AddModObj

end
