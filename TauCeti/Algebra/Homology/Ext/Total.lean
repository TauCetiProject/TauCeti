/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.Algebra.DirectSum.Ring
import TauCeti.Algebra.Exact.Triangle
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Total Ext groups and the Yoneda product

For objects `X` and `Y` of an abelian category, the *total Ext group*
`CategoryTheory.Abelian.TotalExt X Y` is the direct sum `⨁ n, Extⁿ(X, Y)`. The Yoneda composition
of homogeneous classes extends biadditively to a product
`TotalExt X Y →+ TotalExt Y Z →+ TotalExt X Z` (`CategoryTheory.Abelian.TotalExt.comp`), written in
diagram order: `comp x y` is `x` followed by `y`. It is associative and unital, and a morphism
`f : X ⟶ Y` gives the class `TotalExt.mk₀ f` of degree zero, so that pull-back and push-forward
become products with classes of degree zero and degrees need no tracking.

When `X` is projective, higher Ext groups vanish and `TotalExt.mk₀` is an additive isomorphism
`(X ⟶ Y) ≃+ TotalExt X Y` (`CategoryTheory.Abelian.TotalExt.addEquivOfProjective`).

On endomorphism groups `TotalExt X X`, the Yoneda product gives `fun n : ℕ ↦ Ext X X n` a graded
ring structure (`CategoryTheory.Abelian.Ext.gRing`), inducing the `Ring` structure on
`TotalExt X X` via `DirectSum.ring`, with degree-zero ring homomorphism
`CategoryTheory.Abelian.TotalExt.mk₀RingHom`.

An exact functor `G` acts on total Ext groups (`CategoryTheory.Abelian.TotalExt.map`) compatibly
with products (`CategoryTheory.Abelian.TotalExt.map_comp`), giving a ring homomorphism
`CategoryTheory.Abelian.TotalExt.mapRingHom` on `TotalExt X X`, and compatibly with composition of
functors and natural transformations (`CategoryTheory.Abelian.TotalExt.comp_map_mk₀`). It acts
degree by degree (`CategoryTheory.Abelian.TotalExt.map_apply`), so it is bijective in each
degree when it is bijective on total Ext groups
(`CategoryTheory.Abelian.TotalExt.mapExactFunctor_bijective_of_map_bijective`), and a fully
faithful one is bijective out of a projective object that it sends to a projective object
(`CategoryTheory.Abelian.TotalExt.map_bijective_of_projective`).

The long exact sequence of a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in the first variable
becomes, in all degrees at once, an exact triangle
`TotalExt X₃ Y ⟶ TotalExt X₂ Y ⟶ TotalExt X₁ Y ⟶ TotalExt X₃ Y` of the two pull-backs and of the
product with the extension class (`CategoryTheory.Abelian.TotalExt.exact_triangle`). When two short
exact sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` meet at `I` and the composite
`P ⟶ I ⟶ W` induces a bijection on `TotalExt (-, F)`,
the Yoneda product of their extension classes also induces a bijection on `TotalExt (-, F)`
(`CategoryTheory.Abelian.TotalExt.bijective_comp_extClass_comp_extClass` and
`CategoryTheory.Abelian.TotalExt.bijective_comp_map_extClass_comp_extClass`). When the two
sequences map to short exact sequences `S` and `T` compatibly with `n : S₁ ⟶ T₃`, the product of
their classes is natural (`CategoryTheory.Abelian.TotalExt.comp_extClass_comp_extClass_mk₀`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (declarations `New.Variety.TotalH`,
  `New.Variety.TotalH.comp`, `New.Variety.TotalH.comp_assoc`, `New.Variety.TotalH.map`,
  `New.Variety.TotalH.map_comp`, `New.Variety.TotalH.naturality`,
  `New.Variety.TotalH.exact_precomp`, `New.Variety.TotalH.exact_triangle`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The definitions and results are adapted from these declarations,
  stated here for an arbitrary abelian category.
  The bijectivity of the product of two connecting classes
  (`CategoryTheory.Abelian.TotalExt.bijective_comp_extClass_comp_extClass`) is adapted from the
  coimage-splitting step of `New.Variety.exists_isTodaCancellation`, and the naturality of
  that product (`CategoryTheory.Abelian.TotalExt.comp_extClass_comp_extClass_mk₀`) from the same
  proof, in
  `src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean` of the same repository (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Section 3.4 (Yoneda Ext and its products).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' w'' v u v' u'

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The total Ext group `⨁ n, Extⁿ(X, Y)`. -/
abbrev TotalExt (X Y : C) : Type w := ⨁ n : ℕ, Ext.{w} X Y n

namespace TotalExt

variable {X Y Z T : C}

/-- The Yoneda product of total Ext groups, in diagram order: the biadditive extension of the
compositions `Extᵃ(X, Y) × Extᵇ(Y, Z) ⟶ Extᵃ⁺ᵇ(X, Z)`. -/
noncomputable def comp : TotalExt X Y →+ TotalExt Y Z →+ TotalExt X Z :=
  toAddMonoid fun a ↦ (toAddMonoid fun b ↦
    ((Ext.bilinearComp X Y Z a b (a + b) rfl).compr₂
      (of (fun n ↦ Ext.{w} X Z n) (a + b))).flip).flip

/-- On homogeneous classes the product is the Yoneda composition. -/
@[simp]
lemma comp_of_of {a b c : ℕ} (x : Ext.{w} X Y a) (y : Ext.{w} Y Z b) (h : a + b = c) :
    comp (of _ a x) (of _ b y) = of _ c (x.comp y h) := by
  subst h
  simp [comp]

/-- The Yoneda product of total Ext groups is associative. -/
lemma comp_assoc (x : TotalExt X Y) (y : TotalExt Y Z) (z : TotalExt Z T) :
    comp (comp x y) z = comp x (comp y z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp_all
  | of c z =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp_all
    | of b y =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x x' hx hx' => simp_all
      | of a x =>
        simp only [comp_of_of x y rfl, comp_of_of y z rfl, comp_of_of _ z rfl,
          comp_of_of x _ (add_assoc a b c).symm]
        exact congrArg _ (Ext.comp_assoc x y z rfl rfl rfl)

/-- The class of degree zero of a morphism. -/
noncomputable abbrev mk₀ (f : X ⟶ Y) : TotalExt X Y := of _ 0 (Ext.mk₀ f)

/-- The class of a composite is the product of the classes. -/
lemma mk₀_comp_mk₀ (f : X ⟶ Y) (g : Y ⟶ Z) : comp (mk₀ f) (mk₀ g) = mk₀ (f ≫ g) := by
  simp

/-- `TotalExt.mk₀` respects `ℕ`-scalar multiplication. -/
@[simp]
lemma mk₀_nsmul (n : ℕ) (f : X ⟶ Y) : mk₀.{w} (n • f) = n • mk₀.{w} f := by
  rw [mk₀, Ext.mk₀_nsmul, map_nsmul]

/-- `TotalExt.mk₀` takes negatives to negatives. -/
@[simp]
lemma mk₀_neg (f : X ⟶ Y) : mk₀.{w} (-f) = -mk₀.{w} f := by
  rw [mk₀, Ext.mk₀_neg, map_neg]

/-- `TotalExt.mk₀` is additive. -/
@[simp]
lemma mk₀_add (f g : X ⟶ Y) : mk₀.{w} (f + g) = mk₀.{w} f + mk₀.{w} g := by
  rw [mk₀, Ext.mk₀_add, map_add]

/-- The class of the identity is a right unit for the product. -/
@[simp]
lemma comp_mk₀_id (x : TotalExt X Y) : comp x (mk₀ (𝟙 Y)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp [Ext.comp_mk₀_id]

/-- The class of the identity is a left unit for the product. -/
@[simp]
lemma mk₀_id_comp (x : TotalExt X Y) : comp (mk₀ (𝟙 X)) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp [Ext.mk₀_id_comp]

/-- The product with the class of a morphism on the left is precomposition in every degree. -/
lemma mk₀_comp (f : X ⟶ Y) (x : TotalExt Y Z) :
    comp (mk₀ f) x = DirectSum.map (fun n ↦ (Ext.mk₀ f).precomp Z (zero_add n)) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp

/-- If `X` is a zero object, then `TotalExt X Y` is a subsingleton. -/
theorem subsingleton_of_isZero_left (hX : IsZero X) : Subsingleton (TotalExt.{w} X Y) := by
  have := TauCeti.subsingleton_ext_of_isZero_left.{w} hX Y
  infer_instance

/-- As a function, left multiplication by `mk₀ f` equals `DirectSum.map` of precomposition. -/
lemma coe_mk₀_comp (f : X ⟶ Y) :
    ⇑(comp (Z := Z) (mk₀ f)) = ⇑(DirectSum.map fun n ↦ (Ext.mk₀ f).precomp Z (zero_add n)) :=
  funext (mk₀_comp f)

/-- Left multiplication by `TotalExt.mk₀ f` is surjective on `TotalExt (-, Z)` if and only if
precomposition with `Ext.mk₀ f` is surjective on `Extⁿ(-, Z)` in every degree `n`. -/
lemma mk₀_comp_surjective_iff (f : X ⟶ Y) :
    Function.Surjective (comp (Z := Z) (mk₀ f)) ↔
      ∀ n : ℕ, Function.Surjective ((Ext.mk₀ f).precomp Z (zero_add n)) := by
  rw [coe_mk₀_comp, DirectSum.map_surjective]

/-- If `r • 𝟙 Y = 0`, then `r` annihilates `TotalExt X Y` for every `X`. -/
theorem smul_eq_zero_of_smul_id_eq_zero {R : Type*} [Ring R] [Linear R C] {r : R}
    (hY : r • 𝟙 Y = 0) (y : TotalExt.{w} X Y) : r • y = 0 := by
  ext n
  simp only [DirectSum.smul_apply, DirectSum.zero_apply]
  exact Ext.smul_eq_zero_of_smul_id_eq_zero hY (y n)

/-- If `ℓ • 𝟙 Y = 0`, then `ℓ` annihilates `TotalExt X Y` for every `X`. -/
theorem nsmul_eq_zero_of_nsmul_id_eq_zero {ℓ : ℕ} (hY : ℓ • 𝟙 Y = 0)
    (y : TotalExt.{w} X Y) : ℓ • y = 0 := by
  ext n
  simp only [DirectSum.smul_apply, DirectSum.zero_apply]
  exact Ext.nsmul_eq_zero_of_nsmul_id_eq_zero hY (y n)

/-! ### Projective source -/

/-- When `X` is projective, `TotalExt X Y` is concentrated in degree zero and is canonically
isomorphic to `X ⟶ Y` via `TotalExt.mk₀`. -/
noncomputable def addEquivOfProjective [Projective X] : (X ⟶ Y) ≃+ TotalExt.{w} X Y where
  toFun := mk₀
  invFun x := Ext.addEquiv₀ (x 0)
  left_inv f := by simp [mk₀]
  right_inv x := by
    ext n
    cases n with
    | zero => simp [mk₀]
    | succ n =>
      rw [of_eq_of_ne 0 (n + 1) _ (Nat.succ_ne_zero n)]
      exact (Ext.eq_zero_of_projective (x (n + 1))).symm
  map_add' := mk₀_add

/-- `TotalExt.addEquivOfProjective` sends a morphism `f` to `TotalExt.mk₀ f`. -/
@[simp]
lemma addEquivOfProjective_apply [Projective X] (f : X ⟶ Y) :
    addEquivOfProjective f = mk₀ f := by
  rfl

/-- The inverse of `TotalExt.addEquivOfProjective` evaluates the degree-zero component via
`Ext.addEquiv₀`. -/
lemma addEquivOfProjective_symm_apply [Projective X] (x : TotalExt.{w} X Y) :
    addEquivOfProjective.symm x = Ext.addEquiv₀ (x 0) := by
  rfl

/-- The inverse of `TotalExt.addEquivOfProjective` sends `TotalExt.mk₀ f` back to `f`. -/
@[simp]
lemma addEquivOfProjective_symm_mk₀ [Projective X] (f : X ⟶ Y) :
    addEquivOfProjective.symm (mk₀ f) = f :=
  addEquivOfProjective.symm_apply_apply f

end TotalExt

namespace Ext

variable {X Y Z : C}

/-- `GradedMonoid.mk` of a Yoneda composite `a.comp b hc` is independent of the chosen target
degree equality `hc : i + j = c`. -/
theorem gradedMonoid_mk_comp_eq {i j c c' : ℕ} (a : Ext.{w} X Y i) (b : Ext.{w} Y Z j)
    (hc : i + j = c) (hc' : i + j = c') :
    GradedMonoid.mk (A := fun n : ℕ ↦ Ext.{w} X Z n) c (a.comp b hc) =
      GradedMonoid.mk c' (a.comp b hc') := by
  subst hc hc'
  rfl

/-- The graded ring structure on `fun n : ℕ ↦ Ext.{w} X X n` under Yoneda composition, inducing
the Yoneda `Ring` structure on `TotalExt.{w} X X` via `DirectSum.ring`. -/
noncomputable instance gRing : DirectSum.GRing (fun n : ℕ ↦ Ext.{w} X X n) :=
  TauCeti.DirectSum.gRingOfMul
    (fun a b ↦ Ext.bilinearComp X X X a b _ rfl) (Ext.mk₀ (𝟙 X))
    (fun {i} e ↦ by
      simp only [Ext.bilinearComp_apply_apply]
      exact (gradedMonoid_mk_comp_eq (Ext.mk₀ (𝟙 X)) e rfl (zero_add i)).trans
        (congrArg (GradedMonoid.mk i) (Ext.mk₀_id_comp e)))
    (fun {i} e ↦ by
      simp only [Ext.bilinearComp_apply_apply]
      exact congrArg (GradedMonoid.mk _) (Ext.comp_mk₀_id e))
    (fun {i j k} a b c ↦ by
      simp only [Ext.bilinearComp_apply_apply]
      exact (gradedMonoid_mk_comp_eq (a.comp b rfl) c rfl (add_assoc i j k)).trans
        (congrArg (GradedMonoid.mk _) (Ext.comp_assoc a b c rfl rfl (add_assoc i j k))))

/-- The graded multiplication of `Ext.gRing` is Yoneda composition `Ext.comp`. -/
@[simp]
theorem gRing_gMul {i j : ℕ} (a : Ext.{w} X X i) (b : Ext.{w} X X j) :
    GradedMonoid.GMul.mul (A := fun n : ℕ ↦ Ext.{w} X X n) a b = a.comp b rfl :=
  (TauCeti.DirectSum.gRingOfMul_gMul a b).trans (Ext.bilinearComp_apply_apply ..)

/-- The graded multiplicative identity of `Ext.gRing` is `Ext.mk₀ (𝟙 X)`. -/
@[simp]
theorem gRing_gOne :
    GradedMonoid.GOne.one (A := fun n : ℕ ↦ Ext.{w} X X n) = Ext.mk₀ (𝟙 X) :=
  TauCeti.DirectSum.gRingOfMul_gOne

/-- The zeroth graded power in `Ext.gRing` is `Ext.mk₀ (𝟙 X)` (as graded monoid elements,
accounting for `0 • i = 0`). -/
theorem gRing_gnpow_zero {i : ℕ} (a : Ext.{w} X X i) :
    GradedMonoid.mk (A := fun n : ℕ ↦ Ext.{w} X X n) (0 • i)
        (GradedMonoid.GMonoid.gnpow 0 a) =
      GradedMonoid.mk 0 (Ext.mk₀ (𝟙 X)) :=
  (GradedMonoid.GMonoid.gnpow_zero' (GradedMonoid.mk (A := fun n : ℕ ↦ Ext.{w} X X n) i a)).trans
    (congrArg (GradedMonoid.mk 0) gRing_gOne)

/-- The `(n + 1)`-st graded power in `Ext.gRing` is Yoneda composition of the `n`-th graded
power with `a`. -/
@[simp]
theorem gRing_gnpow_succ (n : ℕ) {i : ℕ} (a : Ext.{w} X X i) :
    GradedMonoid.GMonoid.gnpow (A := fun n : ℕ ↦ Ext.{w} X X n) (n + 1) a =
      (GradedMonoid.GMonoid.gnpow (A := fun n : ℕ ↦ Ext.{w} X X n) n a).comp a
        (succ_nsmul i n).symm := by
  have h : GradedMonoid.mk (A := fun n : ℕ ↦ Ext.{w} X X n) ((n + 1) • i)
      (GradedMonoid.GMonoid.gnpow (n + 1) a) =
      GradedMonoid.mk ((n + 1) • i)
        ((GradedMonoid.GMonoid.gnpow (A := fun n : ℕ ↦ Ext.{w} X X n) n a).comp a
          (succ_nsmul i n).symm) := by
    refine (GradedMonoid.GMonoid.gnpow_succ' n
      (GradedMonoid.mk (A := fun n : ℕ ↦ Ext.{w} X X n) i a)).trans
        ((GradedMonoid.mk_mul_mk (A := fun n : ℕ ↦ Ext.{w} X X n) _ _).trans ?_)
    rw [gRing_gMul]
    exact gradedMonoid_mk_comp_eq _ a rfl (succ_nsmul i n).symm
  exact eq_of_heq (Sigma.ext_iff.mp h).right

end Ext

namespace TotalExt

variable {X Y Z T : C}

/-- Multiplication in `TotalExt.{w} X X` is Yoneda composition `TotalExt.comp`. -/
theorem mul_eq_comp (x y : TotalExt.{w} X X) : x * y = comp x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | of b y =>
      rw [DirectSum.of_mul_of, Ext.gRing_gMul, comp_of_of x y rfl]

/-- The multiplicative identity in `TotalExt.{w} X X` is `mk₀ (𝟙 X)`. -/
theorem one_eq_mk₀_id : (1 : TotalExt.{w} X X) = mk₀ (𝟙 X) := by
  rw [DirectSum.one_def, Ext.gRing_gOne]

/-- The degree-zero inclusion `(End X)ᵐᵒᵖ →+* TotalExt.{w} X X` sending `op f` to `mk₀ f.asHom`.
The opposite ring appears because `TotalExt.comp` composes in diagram order whereas multiplication
in `End X` composes in functional order. -/
noncomputable def mk₀RingHom (X : C) : (End X)ᵐᵒᵖ →+* TotalExt.{w} X X where
  toFun f := mk₀ f.unop.asHom
  map_one' := by simp [one_eq_mk₀_id]
  map_mul' f g := by simp [mul_eq_comp, End.mul_asHom]
  map_zero' := by simp [mk₀]
  map_add' f g := by simp [mk₀, Ext.mk₀_add]

@[simp]
theorem mk₀RingHom_apply (f : (End X)ᵐᵒᵖ) : mk₀RingHom X f = mk₀ f.unop.asHom := by rfl

/-! ### Exact functors -/

section Map

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {E : Type*} [Category* E] [Abelian E] [HasExt.{w''} E]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor acts on total Ext groups, degree by degree. The total Ext groups of the
source and of the target may live in different universes. -/
noncomputable def map : TotalExt.{w} X Y →+ TotalExt.{w'} (G.obj X) (G.obj Y) :=
  DirectSum.map (G.mapExtAddHom X Y)

/-- On homogeneous classes `map G` is the image of the class under `G`. -/
@[simp]
lemma map_of {a : ℕ} (x : Ext.{w} X Y a) : map G (of _ a x) = of _ a (x.mapExactFunctor G) := by
  simp [map]

/-- An exact functor sends the class of a morphism to the class of its image. -/
lemma map_mk₀ (f : X ⟶ Y) : map G (mk₀ f) = mk₀ (G.map f) := by
  simp [Ext.mapExactFunctor_mk₀]

/-- `TotalExt.map G` carries the degree-`1` extension class of a short exact sequence `hS` to the
extension class of `hS.map_of_exact G`. -/
lemma map_of_extClass {S : ShortComplex C} (hS : S.ShortExact) :
    map.{w, w'} G (of _ 1 hS.extClass) = of _ 1 (hS.map_of_exact G).extClass := by
  -- `ShortComplex.map_X₃` and `ShortComplex.map_X₁` are definitionally `G.obj S.X₃` and
  -- `G.obj S.X₁`.
  rw [map_of, Ext.mapExactFunctor_extClass]
  rfl

/-- An exact functor respects Yoneda products. -/
lemma map_comp (x : TotalExt X Y) (y : TotalExt Y Z) :
    map G (comp x y) = comp (map G x) (map G y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp_all
    | of b y => simp [Ext.mapExactFunctor_comp]

/-- An exact functor `G : C ⥤ D` induces a ring homomorphism on Yoneda endomorphism rings
`TotalExt.{w} X X →+* TotalExt.{w'} (G.obj X) (G.obj X)`. -/
noncomputable def mapRingHom (X : C) :
    TotalExt.{w} X X →+* TotalExt.{w'} (G.obj X) (G.obj X) where
  toFun := map G
  map_one' := by rw [one_eq_mk₀_id, one_eq_mk₀_id, map_mk₀, G.map_id]
  map_mul' x y := by rw [mul_eq_comp, mul_eq_comp, map_comp]
  map_zero' := map_zero (map G)
  map_add' := map_add (map G)

@[simp]
theorem mapRingHom_apply (x : TotalExt.{w} X X) : mapRingHom G X x = map G x := by rfl

/-- An exact functor preserves the multiplicative identity in `TotalExt.{w} X X`. -/
@[simp]
theorem map_one : map G (1 : TotalExt.{w} X X) = 1 :=
  _root_.map_one (mapRingHom G X)

/-- An exact functor preserves multiplication in `TotalExt.{w} X X`. -/
@[simp]
theorem map_mul (x y : TotalExt.{w} X X) : map G (x * y) = map G x * map G y :=
  _root_.map_mul (mapRingHom G X) x y

/-- An exact functor preserves Yoneda powers in `TotalExt.{w} X X`. -/
@[simp]
theorem map_pow (x : TotalExt.{w} X X) (n : ℕ) : map G (x ^ n) = map G x ^ n :=
  _root_.map_pow (mapRingHom G X) x n

/-- The identity functor acts trivially on total Ext groups. Not a `simp` lemma, unlike
Mathlib's `Ext.id_mapExactFunctor`: `TotalExt.map` is a bundled additive map, so `simp` first
rewrites the type of the coercion through `Functor.id_obj`, and the simpNF linter rejects the
left-hand side. -/
lemma map_id (x : TotalExt X Y) : map (𝟭 C) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x =>
    rw [map_of, Ext.id_mapExactFunctor]
    -- `(𝟭 C).obj X` and `(𝟭 C).obj Y` are `X` and `Y` by definition.
    rfl

/-- The action of a composite of exact functors is the composite of the actions. -/
lemma map_map (G' : D ⥤ E) [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
    (x : TotalExt X Y) : map G' (map G x) = map (G ⋙ G') x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp [Ext.comp_mapExactFunctor]

/-- Naturality in the functor: for a natural transformation `τ : G ⟶ G'` of exact functors,
pushing `G x` forward along `τ` equals pulling `G' x` back along `τ`. -/
lemma comp_map_mk₀ {G' : C ⥤ D} [G'.Additive] [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (τ : G ⟶ G') (x : TotalExt X Y) :
    comp (map G x) (mk₀ (τ.app Y)) = comp (mk₀ (τ.app X)) (map G' x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp_all
  | of a x => simp [Ext.mapExactFunctor_comp_mk₀_natTransApp]

/-- `TotalExt.map G` acts degree by degree. -/
@[simp]
lemma map_apply (W : TotalExt.{w} X Y) (n : ℕ) : map.{w, w'} G W n = (W n).mapExactFunctor G :=
  DirectSum.map_apply _ n W

/-- If `TotalExt.map G` is bijective on `TotalExt (X, Y)`, then `G` is bijective on `Extⁿ(X, Y)`
for every `n`. -/
lemma mapExactFunctor_bijective_of_map_bijective
    (h : Function.Bijective (map.{w, w'} G (X := X) (Y := Y))) (n : ℕ) :
    Function.Bijective (Ext.mapExactFunctor.{w, w'} G (X := X) (Y := Y) (n := n)) :=
  ⟨(DirectSum.map_injective _).1 h.1 n, (DirectSum.map_surjective _).1 h.2 n⟩

/-- A fully faithful exact functor is bijective on `TotalExt` out of an object that it sends to a
projective object; such an object is itself projective. -/
lemma map_bijective_of_projective [G.Full] [G.Faithful] [Projective (G.obj X)] :
    Function.Bijective (map.{w, w'} G (X := X) (Y := Y)) := by
  have : Projective X := G.projective_of_map_projective ‹_›
  have h : ⇑(map.{w, w'} G (X := X) (Y := Y)) =
      addEquivOfProjective ∘ G.map ∘ (addEquivOfProjective (X := X) (Y := Y)).symm := by
    refine funext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := addEquivOfProjective.surjective x
    rw [Function.comp_apply, Function.comp_apply, AddEquiv.symm_apply_apply,
      addEquivOfProjective_apply, addEquivOfProjective_apply, map_mk₀]
  rw [h]
  exact addEquivOfProjective.bijective.comp
    ((Function.Bijective.comp ⟨G.map_injective, G.map_surjective⟩
      addEquivOfProjective.symm.bijective))

end Map

/-! ### The exact triangle -/

section Triangle

variable {M N F G : C}

/-- The degree-`m` component of a product `comp (of e ξ) y` with a homogeneous class on the left
is the composite of `ξ` with the degree-`n` component of `y`, where `e + n = m`. -/
lemma comp_of_apply {e n m : ℕ} (ξ : Ext.{w} G M e) (y : TotalExt M F) (h : e + n = m) :
    comp (of _ e ξ) y m = ξ.comp (y n) h := by
  classical
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
  | of i w =>
    rw [comp_of_of ξ w rfl]
    obtain rfl | hi := eq_or_ne i n
    · subst h
      simp
    · rw [of_eq_of_ne _ _ _ (show m ≠ e + i by lia), of_eq_of_ne _ _ _ (Ne.symm hi),
        Ext.comp_zero]

/-- Exactness of products with homogeneous classes is tested degree by degree. Let `ξ` be a class
in `Extᵉ(M, N)` and `ζ` a class in `Extᵇ(G, M)` with `ζ · ξ = 0`, and suppose that every
homogeneous class `y` in `Ext(M, F)` with `ζ · y = 0` is zero or of the form `ξ · x`. Then the
product with `ξ` followed by the product with `ζ` is exact at `TotalExt M F`. -/
lemma exact_comp_of_of {e b : ℕ} {ξ : Ext.{w} M N e} {ζ : Ext.{w} G M b}
    (hξζ : ζ.comp ξ rfl = 0)
    (hker : ∀ (n m : ℕ) (hm : b + n = m) (y : Ext.{w} M F n), ζ.comp y hm = 0 →
      y = 0 ∨ ∃ (a : ℕ) (ha : e + a = n) (x : Ext.{w} N F a), ξ.comp x ha = y) :
    Function.Exact (comp (Z := F) (of _ e ξ)) (comp (of _ b ζ)) := by
  classical
  refine Function.Exact.of_comp_of_mem_range (funext fun x ↦ ?_) fun y hy ↦ ?_
  · simp [← comp_assoc, comp_of_of ζ ξ rfl, hξζ]
  rw [← sum_support_of y]
  refine (comp (of _ e ξ)).range.sum_mem fun n _ ↦ ?_
  rcases hker n _ rfl (y n) (by rw [← comp_of_apply ζ y rfl, hy]; rfl) with h | ⟨a, ha, x, hx⟩
  · exact ⟨0, by simp [h]⟩
  · exact ⟨of _ a x, by rw [← hx, comp_of_of]⟩

variable {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
include hS

/-- **The exact triangle.** For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with extension class
`e ∈ Ext¹(X₃, X₁)`, the sequence
`TotalExt X₃ Y ⟶ TotalExt X₂ Y ⟶ TotalExt X₁ Y ⟶ TotalExt X₃ Y` of the pull-backs along `X₂ ⟶ X₃`
and `X₁ ⟶ X₂` and of the product with `e` is exact at each of its three places. -/
theorem exact_triangle :
    Function.Exact (comp (Z := Y) (mk₀ S.g)) (comp (mk₀ S.f)) ∧
    Function.Exact (comp (Z := Y) (mk₀ S.f)) (comp (of _ 1 hS.extClass)) ∧
    Function.Exact (comp (Z := Y) (of _ 1 hS.extClass)) (comp (mk₀ S.g)) := by
  refine ⟨exact_comp_of_of (by simp) fun n m hm y hy ↦ ?_,
    exact_comp_of_of (by simp) fun n m hm y hy ↦ ?_,
    exact_comp_of_of (by simp) fun n m hm y hy ↦ ?_⟩
  · obtain rfl : n = m := by lia
    exact .inr ⟨n, zero_add n, Ext.contravariant_sequence_exact₂ hS Y y hy⟩
  · obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Y y hm hy
    exact .inr ⟨n, zero_add n, x, hx⟩
  · obtain rfl : n = m := by lia
    cases n with
    | zero =>
      have := hS.epi_g
      exact .inl (Ext.precomp_mk₀_injective_of_epi Y S.g (by simpa using hy))
    | succ n =>
      obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₃ hS Y y hy (add_comm 1 n)
      exact .inr ⟨n, add_comm 1 n, x, hx⟩

end Triangle

/-- If two short exact sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` meet at `I` and
precomposition with `g₂ ≫ f₁ : P ⟶ W` is bijective on `TotalExt (-, F)`, then precomposition with
the Yoneda product of their connecting classes is bijective on `TotalExt (-, F)`. -/
theorem bijective_comp_extClass_comp_extClass {ℬ : Type*} [Category* ℬ] [Abelian ℬ]
    [HasExt.{w} ℬ] {K P I W B F : ℬ} {f₁ : I ⟶ W} {g₁ : W ⟶ B} {w₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) {f₂ : K ⟶ P} {g₂ : P ⟶ I} {w₂ : f₂ ≫ g₂ = 0}
    (hS₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (h : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (g₂ ≫ f₁)))) :
    Function.Bijective (TotalExt.comp (Z := F)
      (TotalExt.comp (DirectSum.of _ 1 hS₁.extClass) (DirectSum.of _ 1 hS₂.extClass))) := by
  have h_fac : Function.Bijective
      ((TotalExt.comp (Z := F) (TotalExt.mk₀ g₂)).comp (TotalExt.comp (TotalExt.mk₀ f₁))) := by
    rw [← TotalExt.mk₀_comp_mk₀] at h
    simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using h
  obtain ⟨h₁, h₂, h₃⟩ := TotalExt.exact_triangle hS₁ F
  obtain ⟨h₄, h₅, h₆⟩ := TotalExt.exact_triangle hS₂ F
  have h_tri := Function.Exact.bijective_of_two_triangles h₁ h₂ h₃ h₄ h₅ h₆ h_fac
  simpa only [AddMonoidHom.coe_comp, Function.comp_def, ← TotalExt.comp_assoc] using h_tri

/-- Functorial form of `TotalExt.bijective_comp_extClass_comp_extClass`: for two short exact
sequences `0 → I → W → B → 0` and `0 → K → P → I → 0` in `𝒜` and an exact functor `Φ : 𝒜 ⥤ ℬ`,
if precomposition with `Φ.map (g₂ ≫ f₁)` is bijective on `TotalExt (-, F)`, then precomposition
with `TotalExt.map Φ` of the product of their connecting classes is bijective on
`TotalExt (-, F)`. -/
theorem bijective_comp_map_extClass_comp_extClass {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasExt.{w} 𝒜] {ℬ : Type*} [Category* ℬ] [Abelian ℬ] [HasExt.{w'} ℬ] {K P I W B : 𝒜}
    {f₁ : I ⟶ W} {g₁ : W ⟶ B} {w₁ : f₁ ≫ g₁ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) {f₂ : K ⟶ P} {g₂ : P ⟶ I} {w₂ : f₂ ≫ g₂ = 0}
    (hS₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (Φ : 𝒜 ⥤ ℬ) [Φ.Additive]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] {F : ℬ}
    (h : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ (Φ.map (g₂ ≫ f₁))))) :
    Function.Bijective (TotalExt.comp (Z := F)
      (TotalExt.map Φ (TotalExt.comp (DirectSum.of _ 1 hS₁.extClass)
        (DirectSum.of _ 1 hS₂.extClass)))) := by
  rw [TotalExt.map_comp, TotalExt.map_of_extClass Φ hS₁, TotalExt.map_of_extClass Φ hS₂]
  exact bijective_comp_extClass_comp_extClass (hS₁.map_of_exact Φ) (hS₂.map_of_exact Φ)
    (by rwa [← Φ.map_comp])

/-- Let `0 → I → W → B → 0` and `0 → K → P → I → 0` be short exact, mapped by `φ₁` to a short exact
`S` and by `φ₂` to a short exact `T`, where `φ₂` lies over `φ₁.τ₁ ≫ n` on `I`. Then the product of
their extension classes, followed by `φ₂.τ₁`, is `φ₁.τ₃` followed by the extension class of `S`
times that of `T` pulled back along `n`. -/
theorem comp_extClass_comp_extClass_mk₀ {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) {K P I W B : C} {f₁ : I ⟶ W} {g₁ : W ⟶ B} {w₁ : f₁ ≫ g₁ = 0}
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) {f₂ : K ⟶ P} {g₂ : P ⟶ I} {w₂ : f₂ ≫ g₂ = 0}
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (φ₁ : ShortComplex.mk f₁ g₁ w₁ ⟶ S)
    (φ₂ : ShortComplex.mk f₂ g₂ w₂ ⟶ T) (n : S.X₁ ⟶ T.X₃) (hn : φ₂.τ₃ = φ₁.τ₁ ≫ n) :
    comp (comp (of _ 1 h₁.extClass) (of _ 1 h₂.extClass)) (mk₀ φ₂.τ₁) = comp (mk₀ φ₁.τ₃) (of _ 2
      (hS.extClass.comp ((Ext.mk₀ n).comp hT.extClass (zero_add 1)) one_add_one_eq_two)) := by
  have e : h₁.extClass.comp (h₂.extClass.comp (Ext.mk₀ φ₂.τ₁) (add_zero 1)) one_add_one_eq_two =
      (Ext.mk₀ φ₁.τ₃).comp (hS.extClass.comp ((Ext.mk₀ n).comp hT.extClass (zero_add 1))
        one_add_one_eq_two) (zero_add 2) := by
    rw [h₂.extClass_naturality hT φ₂, hn, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      ← Ext.comp_assoc_of_second_deg_zero, h₁.extClass_naturality hS φ₁]
    exact Ext.comp_assoc _ _ _ _ _ (by lia)
  rw [comp_assoc, comp_of_of _ _ (add_zero 1), comp_of_of _ _ one_add_one_eq_two,
    comp_of_of _ _ (zero_add 2), e]

end TotalExt

end CategoryTheory.Abelian
