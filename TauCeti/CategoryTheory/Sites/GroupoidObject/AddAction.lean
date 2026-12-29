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
with vertical maps `(e, x) ↦ (x, e +ᵥ x)` is cartesian. It is moreover a local equivalence, which,
when `[X/E]` is a stack, makes the induced morphism of quotient stacks an equivalence on fibres,
exactly when the action morphism `E' ⊗ X ⟶ X'`, `(g, x) ↦ g +ᵥ f x`, generates a covering sieve.
This is a form of the equivalence criterion of Behrend and Fantechi for presentations
`[C/E] ⟶ [D/F]` of cone stacks (Proposition 1.7), with two changes: the cartesian condition is asked
of the whole square, and their condition that the action morphism `F × C ⟶ D` is surjective is
replaced by the condition that it generates a covering sieve. For actions by translation along
homomorphisms `d : E ⟶ A` and `d' : E' ⟶ A'`, as for the presentation `[E₁/E₀]` of a two-term
complex of vector bundles, the whole square is cartesian if and only if the square of `d` over `d'`
is, which is the cartesian condition of Proposition 1.7.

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

/-- `GroupoidObject.Hom.isRestriction_iff` for `hom τ f h`: the sections of the presheaves of the
action groupoids are morphisms, and the source, target and arrow maps are composition with `snd`,
`δ` and `τ ⊗ₘ f`. -/
private lemma isRestriction_hom_iff_existsUnique :
    (hom τ f h).IsRestriction ↔ ∀ ⦃T : C⦄ (x x' : T ⟶ X) (r' : T ⟶ E' ⊗ X'),
      r' ≫ snd E' X' = x ≫ f → r' ≫ δ[E',X'] = x' ≫ f →
        ∃! r : T ⟶ E ⊗ X, r ≫ (τ ⊗ₘ f) = r' ∧ r ≫ snd E X = x ∧ r ≫ δ[E,X] = x' := by
  rw [GroupoidObject.Hom.isRestriction_iff]
  exact ⟨fun H T ↦ H (U := op T), fun H U ↦ H (T := unop U)⟩

/-- The morphisms `r : T ⟶ Y ⊗ Z` with `r ≫ snd Y Z = z` are the morphisms `lift y z`. -/
private lemma existsUnique_lift_iff {T Y Z : C} (z : T ⟶ Z) (P Q : (T ⟶ Y ⊗ Z) → Prop) :
    (∃! r : T ⟶ Y ⊗ Z, P r ∧ r ≫ snd Y Z = z ∧ Q r) ↔
      ∃! y : T ⟶ Y, P (lift y z) ∧ Q (lift y z) := by
  have hr {r : T ⟶ Y ⊗ Z} (hr : r ≫ snd Y Z = z) : lift (r ≫ fst Y Z) z = r := by
    rw [← hr, lift_comp_fst_snd]
  have hPQ {r : T ⟶ Y ⊗ Z} (hz : r ≫ snd Y Z = z) (hP : P r) (hQ : Q r) :
      P (lift (r ≫ fst Y Z) z) ∧ Q (lift (r ≫ fst Y Z) z) := by
    rw [hr hz]
    exact ⟨hP, hQ⟩
  refine ⟨fun ⟨r, ⟨hP, hz, hQ⟩, hu⟩ ↦ ⟨r ≫ fst Y Z, hPQ hz hP hQ, fun y hy ↦ ?_⟩,
    fun ⟨y, hy, hu⟩ ↦ ⟨lift y z, ⟨hy.1, lift_snd _ _, hy.2⟩, fun r ⟨hP, hz, hQ⟩ ↦ ?_⟩⟩
  · rw [← hu _ ⟨hy.1, lift_snd _ _, hy.2⟩, lift_fst]
  · rw [← hr hz, hu (r ≫ fst Y Z) (hPQ hz hP hQ)]

/-- The morphism of action groupoids given by `(τ, f)` exhibits the action groupoid of `E` on `X` as
a restriction if and only if every point `g` of `E'` which moves `f x` to `f x'` is `τ e` for a
unique point `e` of `E` which moves `x` to `x'`. -/
theorem isRestriction_hom_iff :
    (hom τ f h).IsRestriction ↔ ∀ ⦃T : C⦄ (x x' : T ⟶ X) (g : T ⟶ E'),
      g +ᵥ x ≫ f = x' ≫ f → ∃! e : T ⟶ E, e ≫ τ = g ∧ e +ᵥ x = x' := by
  rw [isRestriction_hom_iff_existsUnique]
  refine forall_congr' fun T ↦ forall₂_congr fun x x' ↦ ⟨fun H g hg ↦ ?_, fun H r' hs ht ↦ ?_⟩
  · refine existsUnique_congr (fun e ↦ ?_) |>.1 <| (existsUnique_lift_iff x _ _).1 <|
      H (lift g (x ≫ f)) (lift_snd _ _) (by rw [comp_vadd_eq_fst_vadd_snd, lift_fst, lift_snd, hg])
    simp [CartesianMonoidalCategory.hom_ext_iff, comp_vadd_eq_fst_vadd_snd (lift e x)]
  · refine (existsUnique_lift_iff x _ _).2 <| existsUnique_congr (fun e ↦ ?_) |>.1 <|
      H (r' ≫ fst E' X') (by rw [← hs, ← comp_vadd_eq_fst_vadd_snd, ht])
    simp [CartesianMonoidalCategory.hom_ext_iff, comp_vadd_eq_fst_vadd_snd (lift e x), hs]

/-- **The equivalence criterion, cartesian part.** The morphism of action groupoids given by
`(τ, f)` exhibits the action groupoid of `E` on `X` as a restriction if and only if the square of
`τ ⊗ₘ f : E ⊗ X ⟶ E' ⊗ X'` over `f ⊗ₘ f : X ⊗ X ⟶ X' ⊗ X'`, along `(e, x) ↦ (x, e +ᵥ x)`, is
cartesian. -/
theorem isRestriction_hom_iff_isPullback :
    (hom τ f h).IsRestriction ↔
      IsPullback (τ ⊗ₘ f) (lift (snd E X) δ[E,X]) (lift (snd E' X') δ[E',X']) (f ⊗ₘ f) := by
  have w : (τ ⊗ₘ f) ≫ lift (snd E' X') δ[E',X'] = lift (snd E X) δ[E,X] ≫ (f ⊗ₘ f) := by
    ext <;> simp [h]
  -- a point `q` of `X ⊗ X` is the pair of points `q ≫ fst X X` and `q ≫ snd X X` of `X`
  rw [IsPullback.iff_existsUnique w, isRestriction_hom_iff_existsUnique]
  refine ⟨fun H T r' q hq ↦ ?_, fun H T x x' r' hs ht ↦ ?_⟩
  · refine existsUnique_congr (fun r ↦ ?_) |>.1 <| H (q ≫ fst X X) (q ≫ snd X X) r'
      (by simpa using hq =≫ fst X' X') (by simpa using hq =≫ snd X' X')
    simp [CartesianMonoidalCategory.hom_ext_iff (Y := X)]
  · refine existsUnique_congr (fun r ↦ ?_) |>.2 <| H r' (lift x x') (by ext <;> simp [hs, ht])
    simp [CartesianMonoidalCategory.hom_ext_iff (Y := X)]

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

variable {A A' : C} [AddGrpObj A] [AddMonObj A'] [AddModObj E A] [AddModObj E' A']
  {d : E ⟶ A} {d' : E' ⟶ A'}

/-- **The equivalence criterion for translation actions.** Let `E` act on `A` and `E'` on `A'` by
translation along homomorphisms `d : E ⟶ A` and `d' : E' ⟶ A'`, and let `ψ : A ⟶ A'` be a
homomorphism equivariant along `τ`, so that `d ≫ ψ = τ ≫ d'`. Then the morphism of action groupoids
given by `(τ, ψ)` is a restriction (equivalently, by `isRestriction_hom_iff_isPullback`, the square
of arrows of the action groupoids is cartesian) if and only if the square of `d` over `d'` is
cartesian. -/
theorem isRestriction_hom_iff_isPullback_of_vadd_eq_add
    (hd : ∀ ⦃T : C⦄ (e : T ⟶ E) (a : T ⟶ A), e +ᵥ a = e ≫ d + a)
    (hd' : ∀ ⦃T : C⦄ (e : T ⟶ E') (a : T ⟶ A'), e +ᵥ a = e ≫ d' + a)
    (τ : E ⟶ E') [IsAddMonHom τ] (ψ : A ⟶ A') [IsAddMonHom ψ]
    (h : δ[E,A] ≫ ψ = (τ ⊗ₘ ψ) ≫ δ[E',A']) :
    (hom τ ψ h).IsRestriction ↔ IsPullback d τ ψ d' := by
  -- the square of `d` over `d'` commutes: evaluate `h` at the point `(𝟙 E, 0)` of `E ⊗ A`
  have hψ : d ≫ ψ = τ ≫ d' := by
    have h₀ := lift (𝟙 E) (0 : E ⟶ A) ≫= h
    simp only [← Category.assoc, comp_vadd_eq_fst_vadd_snd] at h₀
    simpa [hd, hd', AddMonObj.comp_add] using h₀
  rw [isRestriction_hom_iff, IsPullback.iff_existsUnique hψ]
  refine ⟨fun H T a g hg ↦ ?_, fun H T x x' g hg ↦ ?_⟩
  · obtain ⟨e, ⟨he, ha⟩, hu⟩ := H 0 a g (by rw [hd', AddMonObj.zero_comp, add_zero, hg])
    rw [hd, add_zero] at ha
    exact ⟨e, ⟨ha, he⟩, fun e' ⟨ha', he'⟩ ↦ hu e' ⟨he', by rw [hd, add_zero, ha']⟩⟩
  · rw [hd'] at hg
    -- the point `x' - x` of `A`, which `g` moves to `0` after `ψ`; `x ≫ ψ` is cancelled by
    -- `-x ≫ ψ`, so no negation on `A'` is needed
    have hψx : (x' + -x) ≫ ψ = g ≫ d' := by
      rw [AddMonObj.add_comp, ← hg, add_assoc, ← AddMonObj.add_comp, add_neg_cancel,
        AddMonObj.zero_comp, add_zero]
    obtain ⟨e, ⟨he, hg'⟩, hu⟩ := H (x' + -x) g hψx
    refine ⟨e, ⟨hg', by rw [hd, he, neg_add_cancel_right]⟩, fun e' ⟨hg'', hx⟩ ↦ hu e' ⟨?_, hg''⟩⟩
    rw [hd] at hx
    rw [← hx, add_neg_cancel_right]

end Translation

end actionGroupoid

end TauCeti.CategoryTheory.AddModObj

end
