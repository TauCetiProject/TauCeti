/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Homotopy orbits of a chain complex with an involution

Let `X` be a chain complex indexed by `ℤ` with an involution `T`, a chain map with `T ∘ T = 1`.
Its homotopy orbits `X_{hC₂} = X ⊗_{ℤ[C₂]} W` are formed with the standard free resolution `W` of
`ℤ` over `ℤ[C₂]`, which has `W_s = ℤ[C₂]` for `s ≥ 0` and differential
`1 + (-1)ˢ T : W_s → W_{s - 1}`. Concretely, the term of `X_{hC₂}` in degree `n` is the coproduct
`∐_{s ≥ 0} X_{n - s}`. Writing `x ⊗ e_s` for the element `x` of `X_p` in position `s`, of degree
`p + s`, the differential is

* `d (x ⊗ e₀) = d x ⊗ e₀`, and
* `d (x ⊗ e_{s + 1}) = d x ⊗ e_{s + 1} + (-1)ᵖ (x + (-1)^(s + 1) T x) ⊗ e_s`.

This is the construction dual to the homotopy fixed points `X^{hC₂}`
(`ChainComplex.homotopyFixedPoints`), formed with a product: a chain here is a finite sum.

For a complex `C` of finitely generated projective modules, with the involution of `Hom_R(DC, C)`
transposing a map, the groups `H_n(Hom_R(DC, C)_{hC₂})` are Ranicki's groups of `n`-dimensional
quadratic structures on `C`. This file gives the construction for any complex with an involution in
a preadditive category with countable coproducts, through the inclusions `x ↦ x ⊗ e_s` and the
morphisms with prescribed restrictions, its functoriality in equivariant chain maps, and the chain
map `X ⟶ X_{hC₂}`, `x ↦ x ⊗ e₀`.

## Main definitions

* `ChainComplex.homotopyOrbits`: the complex `X_{hC₂}` of a complex with an involution.
* `ChainComplex.homotopyOrbitsIncl`: the inclusion `x ↦ x ⊗ e_s` of `X_p` in degree `p + s`.
* `ChainComplex.homotopyOrbitsDesc`: the morphism out of `X_{hC₂}` with given restrictions.
* `ChainComplex.homotopyOrbitsIsColimit`: the term of `X_{hC₂}` in degree `n` is a coproduct along
  these inclusions.
* `ChainComplex.homotopyOrbitsMap`: the chain map induced by an equivariant chain map.
* `ChainComplex.homotopyOrbitsι`: the chain map `X ⟶ X_{hC₂}`, `x ↦ x ⊗ e₀`.
* `ChainComplex.homotopyOrbitsιHomotopy`: the homotopy between `x ↦ T x ⊗ e₀` and `x ↦ x ⊗ e₀`.
* `Homotopy.homotopyOrbitsMap`: the homotopy between maps of homotopy orbits induced by a homotopy
  which commutes with the involutions up to a second homotopy.

## Main results

* `ChainComplex.homotopyOrbitsIncl_zero_d`, `ChainComplex.homotopyOrbitsIncl_succ_d`: the
  differential on the summands.
* `ChainComplex.homotopyOrbitsMap_id`, `ChainComplex.homotopyOrbitsMap_comp`: functoriality.
* `ChainComplex.isIso_homotopyOrbitsIncl`: the inclusion of the only nonzero summand is an
  isomorphism.

## Implementation notes

The degree of an element `x ⊗ e_s` with `x ∈ X_p` is any `n` with a proof of `p + s = n`, as for the
inclusions `HomologicalComplex₂.ιTotal` of the summands of a total complex. No transport between
propositionally equal degrees is then needed in the formulas for the differential.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the standard resolution `W` and the `Q`-groups).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.25.
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]

variable (X : ChainComplex C ℤ) (T : X ⟶ X)

/-- The inclusion of `X_p` in position `s` of the coproduct `∐ₛ X_{n - s}`, for `p + s = n`. -/
private def orbitsIncl (s : ℕ) {p n : ℤ} (h : p + s = n) :
    X.X p ⟶ ∐ fun s : ℕ ↦ X.X (n - s) :=
  (X.XIsoOfEq (by omega)).hom ≫ Sigma.ι (fun s : ℕ ↦ X.X (n - s)) s

/-- The morphism out of the coproduct `∐ₛ X_{n - s}` with prescribed restrictions. -/
private def orbitsDesc {n : ℤ} {Z : C} (φ : ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ Z)) :
    (∐ fun s : ℕ ↦ X.X (n - s)) ⟶ Z :=
  Sigma.desc fun s ↦ φ s (n - s) (by omega)

@[reassoc (attr := simp)]
private lemma orbitsIncl_desc {n : ℤ} {Z : C} (φ : ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ Z))
    (s : ℕ) {p : ℤ} (h : p + s = n) : orbitsIncl X s h ≫ orbitsDesc X φ = φ s p h := by
  obtain rfl : p = n - s := by omega
  simp [orbitsIncl, orbitsDesc]

variable {X} in
private lemma orbits_hom_ext {n : ℤ} {Z : C} {f g : (∐ fun s : ℕ ↦ X.X (n - s)) ⟶ Z}
    (h : ∀ (s : ℕ) (p : ℤ) (hp : p + s = n), orbitsIncl X s hp ≫ f = orbitsIncl X s hp ≫ g) :
    f = g :=
  Sigma.hom_ext _ _ fun s ↦ by simpa [orbitsIncl] using h s (n - s) (by omega)

/-- The differential of `X_{hC₂}` from degree `n` to degree `m`, on the summand `X_p` in position
`s`. -/
private def orbitsDCoeff (n m : ℤ) : ∀ (s : ℕ) (p : ℤ), p + s = n →
    (X.X p ⟶ ∐ fun s : ℕ ↦ X.X (m - s))
  | 0, p, _ => X.d p m ≫ orbitsIncl X 0 (by simp)
  | s + 1, p, _ => X.d p (m - (s + 1 : ℕ)) ≫ orbitsIncl X (s + 1) (by omega) +
      if h : p + s = m then
        p.negOnePow • (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f p) ≫ orbitsIncl X s h
      else 0

/-- The differential on the summand in position `0`. -/
private lemma orbitsIncl_zero_d {p q n m : ℤ} (h : p + (0 : ℕ) = n) (h' : q + (0 : ℕ) = m) :
    orbitsIncl X 0 h ≫ orbitsDesc X (orbitsDCoeff X T n m) = X.d p q ≫ orbitsIncl X 0 h' := by
  obtain rfl : q = m := by omega
  rw [orbitsIncl_desc, orbitsDCoeff]

/-- The differential on the summand in position `s + 1`. -/
private lemma orbitsIncl_succ_d {p q n m : ℤ} (s : ℕ) (h : p + (s + 1 : ℕ) = n)
    (h' : q + (s + 1 : ℕ) = m) (h'' : p + s = m) :
    orbitsIncl X (s + 1) h ≫ orbitsDesc X (orbitsDCoeff X T n m) =
      X.d p q ≫ orbitsIncl X (s + 1) h' +
        p.negOnePow • (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f p) ≫ orbitsIncl X s h'' := by
  obtain rfl : q = m - (s + 1 : ℕ) := by omega
  rw [orbitsIncl_desc, orbitsDCoeff, dite_eq_left h'']

/-- The differential of `X_{hC₂}` vanishes between degrees `n` and `m` unless `m + 1 = n`. -/
private lemma orbitsDesc_dCoeff_eq_zero {n m : ℤ} (h : m + 1 ≠ n) :
    orbitsDesc X (orbitsDCoeff X T n m) = 0 := by
  refine orbits_hom_ext fun s p hp ↦ ?_
  rw [orbitsIncl_desc, comp_zero]
  rcases s with _ | s
  · rw [orbitsDCoeff, X.shape _ _ (by simp; omega), zero_comp]
  · rw [orbitsDCoeff, X.shape _ _ (by simp; omega), zero_comp, zero_add,
      dite_eq_right (by push_cast at hp; omega)]

/-- The differential of `X_{hC₂}` squares to zero: in `d (d (x ⊗ e_s))` the terms in position `s`
cancel by `d² = 0`, those in position `s - 1` because the sign `(-1)ᵖ` changes with the degree `p`
of `x`, and those in position `s - 2` because consecutive factors `1 + (-1)ˢ T` compose to zero. -/
private lemma orbitsDesc_dCoeff_comp (hT : T ≫ T = 𝟙 X) (l : ℤ) :
    orbitsDesc X (orbitsDCoeff X T (l + 1 + 1) (l + 1)) ≫
      orbitsDesc X (orbitsDCoeff X T (l + 1) l) = 0 := by
  refine orbits_hom_ext fun s p hp ↦ ?_
  have hsign : (p - 1).negOnePow = -p.negOnePow := by simp [Int.negOnePow_sub]
  rw [comp_zero, ← Category.assoc]
  rcases s with _ | s
  · rw [orbitsIncl_zero_d X T hp (q := p - 1) (by omega), Category.assoc,
      orbitsIncl_zero_d X T _ (q := p - 2) (by omega), X.d_comp_d_assoc, zero_comp]
  · rw [orbitsIncl_succ_d X T s hp (q := p - 1) (by omega) (by push_cast at hp; omega),
      Preadditive.add_comp, Category.assoc, Linear.units_smul_comp, Category.assoc,
      orbitsIncl_succ_d X T s _ (q := p - 2) (by omega) (by push_cast at hp; omega)]
    rcases s with _ | s
    · rw [orbitsIncl_zero_d X T _ (q := p - 1) (by omega)]
      simp only [hsign, Preadditive.comp_add, Linear.comp_units_smul, X.d_comp_d_assoc,
        zero_comp, zero_add, HomologicalComplex.id_add_zsmul_f_comp_d_assoc, Units.neg_smul,
        Preadditive.comp_neg, neg_add_cancel]
    · have hodd : Odd (s + 1 + 1 + (s + 1)) := ⟨s + 1, by omega⟩
      rw [orbitsIncl_succ_d X T s _ (q := p - 1) (by omega) (by push_cast at hp; omega)]
      simp only [hsign, Preadditive.comp_add, Linear.comp_units_smul, X.d_comp_d_assoc,
        zero_comp, zero_add, HomologicalComplex.id_add_zsmul_f_comp_d_assoc, Units.neg_smul,
        Preadditive.comp_neg,
        HomologicalComplex.id_add_neg_one_pow_smul_f_comp_eq_zero_assoc hT hodd, smul_zero,
        add_zero, neg_add_cancel]

/-- The **homotopy orbits** `X_{hC₂} = X ⊗_{ℤ[C₂]} W` of a chain complex `X` with an involution `T`,
for the standard free resolution `W` of `ℤ` over `ℤ[C₂]`: the term in degree `n` is
`∐_{s ≥ 0} X_{n - s}`, and the differential sends `x ⊗ e₀` to `d x ⊗ e₀` and `x ⊗ e_{s + 1}`, for
`x` of degree `p`, to `d x ⊗ e_{s + 1} + (-1)ᵖ (x + (-1)^(s + 1) T x) ⊗ e_s` (Ranicki, §1). -/
def homotopyOrbits (hT : T ≫ T = 𝟙 X) : ChainComplex C ℤ where
  X n := ∐ fun s : ℕ ↦ X.X (n - s)
  d n m := orbitsDesc X (orbitsDCoeff X T n m)
  shape n m h := orbitsDesc_dCoeff_eq_zero X T h
  d_comp_d' n m l hnm hml := by
    simp only [ComplexShape.down_Rel] at hnm hml
    subst hnm hml
    exact orbitsDesc_dCoeff_comp X T hT l

variable (hT : T ≫ T = 𝟙 X)

/-- The inclusion `x ↦ x ⊗ e_s` of `X_p` in `X_{hC₂}`, in degree `n = p + s`. -/
def homotopyOrbitsIncl (s : ℕ) {p n : ℤ} (h : p + s = n) :
    X.X p ⟶ (X.homotopyOrbits T hT).X n :=
  orbitsIncl X s h

/-- The morphism out of `X_{hC₂}` in degree `n` with prescribed restrictions `φ s p` to the summands
`X_p ⊗ e_s`, for `p + s = n`. -/
def homotopyOrbitsDesc {n : ℤ} {Z : C} (φ : ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ Z)) :
    (X.homotopyOrbits T hT).X n ⟶ Z :=
  orbitsDesc X φ

/-- The restrictions of `homotopyOrbitsDesc` to the summands are the prescribed ones. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_desc {n : ℤ} {Z : C} (φ : ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ Z))
    (s : ℕ) {p : ℤ} (h : p + s = n) :
    X.homotopyOrbitsIncl T hT s h ≫ X.homotopyOrbitsDesc T hT φ = φ s p h :=
  orbitsIncl_desc X φ s h

variable {X T hT} in
/-- Morphisms out of `X_{hC₂}` agree when their restrictions to all summands agree. -/
@[ext]
lemma homotopyOrbits_hom_ext {n : ℤ} {Z : C} {f g : (X.homotopyOrbits T hT).X n ⟶ Z}
    (h : ∀ (s : ℕ) (p : ℤ) (hp : p + s = n),
      X.homotopyOrbitsIncl T hT s hp ≫ f = X.homotopyOrbitsIncl T hT s hp ≫ g) : f = g :=
  orbits_hom_ext h

/-- Postcomposing `homotopyOrbitsDesc` postcomposes each restriction. -/
@[reassoc]
lemma homotopyOrbitsDesc_comp {n : ℤ} {Z Z' : C}
    (φ : ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ Z)) (g : Z ⟶ Z') :
    X.homotopyOrbitsDesc T hT φ ≫ g = X.homotopyOrbitsDesc T hT fun s p h ↦ φ s p h ≫ g :=
  homotopyOrbits_hom_ext fun s p h ↦ by simp

/-- The term of `X_{hC₂}` in degree `n` is the coproduct of the terms `X_p` with `p + s = n`, for
`s ≥ 0`, along the inclusions `x ↦ x ⊗ e_s`. The degrees are given by a family `p`, so that they
need not be written `n - s`. -/
def homotopyOrbitsIsColimit {n : ℤ} (p : ℕ → ℤ) (h : ∀ s, p s + s = n) :
    IsColimit (Cofan.mk _ fun s ↦ X.homotopyOrbitsIncl T hT s (h s)) :=
  Cofan.IsColimit.mk _
    (fun c ↦ X.homotopyOrbitsDesc T hT fun s q hq ↦
      (X.XIsoOfEq (show q = p s by have := h s; omega)).hom ≫ c.inj s)
    (fun c s ↦ by simp)
    fun c m hm ↦ homotopyOrbits_hom_ext fun s q hq ↦ by
      obtain rfl : q = p s := by have := h s; omega
      simpa using hm s

/-- The differential of `X_{hC₂}` sends `x ⊗ e₀` to `d x ⊗ e₀`. -/
@[reassoc]
lemma homotopyOrbitsIncl_zero_d {p q n m : ℤ} (h : p + (0 : ℕ) = n) (h' : q + (0 : ℕ) = m) :
    X.homotopyOrbitsIncl T hT 0 h ≫ (X.homotopyOrbits T hT).d n m =
      X.d p q ≫ X.homotopyOrbitsIncl T hT 0 h' :=
  orbitsIncl_zero_d X T h h'

/-- The differential of `X_{hC₂}` sends `x ⊗ e_{s + 1}`, for `x` of degree `p`, to
`d x ⊗ e_{s + 1} + (-1)ᵖ (x + (-1)^(s + 1) T x) ⊗ e_s`. -/
@[reassoc]
lemma homotopyOrbitsIncl_succ_d {p q n m : ℤ} (s : ℕ) (h : p + (s + 1 : ℕ) = n)
    (h' : q + (s + 1 : ℕ) = m) (h'' : p + s = m) :
    X.homotopyOrbitsIncl T hT (s + 1) h ≫ (X.homotopyOrbits T hT).d n m =
      X.d p q ≫ X.homotopyOrbitsIncl T hT (s + 1) h' +
        p.negOnePow • (𝟙 _ + (-1 : ℤ) ^ (s + 1) • T.f p) ≫ X.homotopyOrbitsIncl T hT s h'' :=
  orbitsIncl_succ_d X T s h h' h''

/-- If all summands of `X_{hC₂}` in degree `n` except the one in position `s` vanish, then the
inclusion of that summand is an isomorphism. -/
lemma isIso_homotopyOrbitsIncl (s : ℕ) {p n : ℤ} (h : p + s = n)
    (hX : ∀ (t : ℕ) (q : ℤ), q + t = n → t ≠ s → IsZero (X.X q)) :
    IsIso (X.homotopyOrbitsIncl T hT s h) := by
  obtain rfl : p = n - s := by omega
  exact Cofan.IsColimit.isIso_inj_of_isInitial
    (X.homotopyOrbitsIsColimit T hT (fun t ↦ n - t) fun t ↦ sub_add_cancel n t) s fun t ht ↦
      (hX t _ (sub_add_cancel n t) ht).isInitial

/-! ### Functoriality -/

variable {X T hT}
variable {Y Z : ChainComplex C ℤ} {T' : Y ⟶ Y} {hT' : T' ≫ T' = 𝟙 Y} {T'' : Z ⟶ Z}
  {hT'' : T'' ≫ T'' = 𝟙 Z}

variable (hT hT') in
/-- The chain map `X_{hC₂} ⟶ Y_{hC₂}` induced by a chain map `f : X ⟶ Y` commuting with the
involutions, sending `x ⊗ e_s` to `f x ⊗ e_s`. -/
def homotopyOrbitsMap (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    X.homotopyOrbits T hT ⟶ Y.homotopyOrbits T' hT' where
  f n := X.homotopyOrbitsDesc T hT fun s p h ↦ f.f p ≫ Y.homotopyOrbitsIncl T' hT' s h
  comm' n m h := by
    simp only [ComplexShape.down_Rel] at h
    have hfp (p : ℤ) : T.f p ≫ f.f p = f.f p ≫ T'.f p := by
      rw [← HomologicalComplex.comp_f, hf, HomologicalComplex.comp_f]
    ext s p hp
    rcases s with _ | s
    · simp [homotopyOrbitsIncl_zero_d _ _ _ hp (show p - 1 + (0 : ℕ) = m by omega),
        homotopyOrbitsIncl_zero_d_assoc _ _ _ hp (show p - 1 + (0 : ℕ) = m by omega)]
    · have h' : p - 1 + (s + 1 : ℕ) = m := by omega
      have h'' : p + s = m := by push_cast at hp; omega
      simp [homotopyOrbitsIncl_succ_d _ _ _ s hp h' h'',
        homotopyOrbitsIncl_succ_d_assoc _ _ _ s hp h' h'', Preadditive.add_comp,
        Preadditive.comp_add, reassoc_of% (hfp p)]

/-- The induced chain map sends `x ⊗ e_s` to `f x ⊗ e_s`. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsIncl_homotopyOrbitsMap_f (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (s : ℕ) {p n : ℤ}
    (h : p + s = n) :
    X.homotopyOrbitsIncl T hT s h ≫ (homotopyOrbitsMap hT hT' f hf).f n =
      f.f p ≫ Y.homotopyOrbitsIncl T' hT' s h := by
  simp [homotopyOrbitsMap]

variable (hT) in
/-- The identity induces the identity of `X_{hC₂}`. -/
@[simp]
lemma homotopyOrbitsMap_id :
    homotopyOrbitsMap hT hT (𝟙 X) (by simp) = 𝟙 (X.homotopyOrbits T hT) := by
  ext n s p h
  simp

/-- The zero map induces the zero map `X_{hC₂} ⟶ Y_{hC₂}`. -/
@[simp]
lemma homotopyOrbitsMap_zero (h : T ≫ (0 : X ⟶ Y) = 0 ≫ T') :
    homotopyOrbitsMap hT hT' 0 h = 0 := by
  ext n s p h
  simp

/-- Homotopy orbits take composites of equivariant chain maps to composites. -/
@[reassoc]
lemma homotopyOrbitsMap_comp (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') (g : Y ⟶ Z)
    (hg : T' ≫ g = g ≫ T'') :
    homotopyOrbitsMap hT hT'' (f ≫ g) (by rw [reassoc_of% hf, hg, Category.assoc]) =
      homotopyOrbitsMap hT hT' f hf ≫ homotopyOrbitsMap hT' hT'' g hg := by
  ext n s p h
  simp

/-! ### The map to the homotopy orbits -/

variable (X T hT) in
/-- The chain map `X ⟶ X_{hC₂}` sending `x` to `x ⊗ e₀`. -/
def homotopyOrbitsι : X ⟶ X.homotopyOrbits T hT where
  f n := X.homotopyOrbitsIncl T hT 0 (by simp)
  comm' _ _ _ := X.homotopyOrbitsIncl_zero_d T hT _ _

/-- The chain map `X ⟶ X_{hC₂}` is the inclusion in position `0`. -/
@[simp]
lemma homotopyOrbitsι_f (n : ℤ) :
    (X.homotopyOrbitsι T hT).f n = X.homotopyOrbitsIncl T hT 0 (by simp) :=
  (rfl)

variable (X T hT) in
/-- The involution followed by the chain map `X ⟶ X_{hC₂}` is homotopic to that chain map. The
homotopy sends `x` of degree `n` to `(-1)^(n + 1) x ⊗ e₁`. -/
def homotopyOrbitsιHomotopy :
    Homotopy (T ≫ X.homotopyOrbitsι T hT) (X.homotopyOrbitsι T hT) where
  hom i j := if h : i + 1 = j then
    (i + 1).negOnePow • X.homotopyOrbitsIncl T hT 1 (by simpa using h) else 0
  zero i j hij := dite_eq_right (by simpa using hij)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    simp [homotopyOrbitsIncl_succ_d X T hT 0 (show i + (0 + 1 : ℕ) = i + 1 by simp)
        (show i - 1 + (0 + 1 : ℕ) = i by simp) (show i + (0 : ℕ) = i by simp),
      Linear.units_smul_comp, Linear.comp_units_smul, Preadditive.add_comp, Int.negOnePow_succ,
      smul_add, smul_smul]

/-- The degree-raising components of the homotopy `homotopyOrbitsιHomotopy` are the signed
inclusions in position `1`. -/
@[simp]
lemma homotopyOrbitsιHomotopy_hom (i : ℤ) :
    (X.homotopyOrbitsιHomotopy T hT).hom i (i + 1) =
      (i + 1).negOnePow • X.homotopyOrbitsIncl T hT 1 (by simp) := by
  simp [homotopyOrbitsιHomotopy]

/-- The chain map `X ⟶ X_{hC₂}` is natural in equivariant chain maps. -/
@[reassoc (attr := simp)]
lemma homotopyOrbitsι_comp_homotopyOrbitsMap (f : X ⟶ Y) (hf : T ≫ f = f ≫ T') :
    X.homotopyOrbitsι T hT ≫ homotopyOrbitsMap hT hT' f hf = f ≫ Y.homotopyOrbitsι T' hT' := by
  ext n
  simp

end ChainComplex

namespace Homotopy

/-! ### Homotopies -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]
  {X Y : ChainComplex C ℤ} {T : X ⟶ X} {T' : Y ⟶ Y} {f g : X ⟶ Y}
  {hT : T ≫ T = 𝟙 X} {hT' : T' ≫ T' = 𝟙 Y}

/-- The homotopy between maps of homotopy orbits from degree `n` to degree `m`, on the summand `X_p`
in position `s`: `H x ⊗ e₀` for `s = 0`, and `H x ⊗ e_{s + 1} + (-1)ⁿ L x ⊗ e_s` for `s + 1`, where
`L` is a family of degree `2`. -/
private def homotopyOrbitsMapCoeff (H : Homotopy f g) (L : (i j : ℤ) → (X.X i ⟶ Y.X j)) (n m : ℤ) :
    ∀ (s : ℕ) (p : ℤ), p + s = n → (X.X p ⟶ (Y.homotopyOrbits T' hT').X m)
  | 0, p, _ => H.hom p m ≫ Y.homotopyOrbitsIncl T' hT' 0 (by simp)
  | s + 1, p, _ => H.hom p (m - (s + 1 : ℕ)) ≫ Y.homotopyOrbitsIncl T' hT' (s + 1) (by omega) +
      n.negOnePow • L p (m - s) ≫ Y.homotopyOrbitsIncl T' hT' s (by omega)

@[reassoc]
private lemma homotopyOrbitsIncl_zero_desc_coeff (H : Homotopy f g)
    (L : (i j : ℤ) → (X.X i ⟶ Y.X j)) {n m p q : ℤ} (h : p + (0 : ℕ) = n) (h' : q + (0 : ℕ) = m) :
    X.homotopyOrbitsIncl T hT 0 h ≫
        X.homotopyOrbitsDesc T hT (homotopyOrbitsMapCoeff (hT' := hT') H L n m) =
      H.hom p q ≫ Y.homotopyOrbitsIncl T' hT' 0 h' := by
  obtain rfl : q = m := by simpa using h'
  rw [ChainComplex.homotopyOrbitsIncl_desc, homotopyOrbitsMapCoeff]

@[reassoc]
private lemma homotopyOrbitsIncl_succ_desc_coeff (H : Homotopy f g)
    (L : (i j : ℤ) → (X.X i ⟶ Y.X j)) {n m p q r : ℤ} (s : ℕ) (h : p + (s + 1 : ℕ) = n)
    (h' : q + (s + 1 : ℕ) = m) (h'' : r + s = m) :
    X.homotopyOrbitsIncl T hT (s + 1) h ≫
        X.homotopyOrbitsDesc T hT (homotopyOrbitsMapCoeff (hT' := hT') H L n m) =
      H.hom p q ≫ Y.homotopyOrbitsIncl T' hT' (s + 1) h' +
        n.negOnePow • L p r ≫ Y.homotopyOrbitsIncl T' hT' s h'' := by
  obtain rfl : q = m - (s + 1 : ℕ) := by omega
  obtain rfl : r = m - s := by omega
  rw [ChainComplex.homotopyOrbitsIncl_desc, homotopyOrbitsMapCoeff]

/-- The homotopy identity for `homotopyOrbitsMap`, on each summand. -/
private lemma homotopyOrbitsMap_comm (H : Homotopy f g) (hf : T ≫ f = f ≫ T')
    (hg : T ≫ g = g ≫ T') {L : (i j : ℤ) → (X.X i ⟶ Y.X j)}
    (hL : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
      H.hom i j ≫ T'.f j = T.f i ≫ H.hom i j + L i l ≫ Y.d l j - X.d i k ≫ L k j)
    (hL' : ∀ i j, i + 2 = j → L i j ≫ T'.f j = -T.f i ≫ L i j) (n : ℤ) :
    (ChainComplex.homotopyOrbitsMap hT hT' f hf).f n =
      (X.homotopyOrbits T hT).d n (n - 1) ≫
          X.homotopyOrbitsDesc T hT (homotopyOrbitsMapCoeff H L (n - 1) n) +
        X.homotopyOrbitsDesc T hT (homotopyOrbitsMapCoeff H L n (n + 1)) ≫
          (Y.homotopyOrbits T' hT').d (n + 1) n +
        (ChainComplex.homotopyOrbitsMap hT hT' g hg).f n := by
  ext s p hp
  have hc := H.comm p
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel p (p - 1) by simp),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (p + 1) p by simp)] at hc
  rcases s with _ | s
  · have h₁ : p - 1 + (0 : ℕ) = n - 1 := by omega
    have h₂ : p + 1 + (0 : ℕ) = n + 1 := by omega
    simp [ChainComplex.homotopyOrbitsIncl_zero_d_assoc _ _ _ hp h₁,
      homotopyOrbitsIncl_zero_desc_coeff_assoc H L hp h₂,
      homotopyOrbitsIncl_zero_desc_coeff H L h₁ hp,
      ChainComplex.homotopyOrbitsIncl_zero_d _ _ _ h₂ hp, hc, Preadditive.add_comp]
  have h₁ : p - 1 + (s + 1 : ℕ) = n - 1 := by omega
  have h₂ : p + 1 + (s + 1 : ℕ) = n + 1 := by omega
  have h₃ : p + s = n - 1 := by push_cast at hp; omega
  have h₄ : p + 2 + s = n + 1 := by push_cast at hp; omega
  have h₅ : p + 1 + s = n := by push_cast at hp; omega
  have hHT := hL p (p + 1) (p - 1) (p + 2) (by omega) rfl (by omega)
  have hLT := hL' p (p + 2) rfl
  -- All signs are `(-1)ᵖ` and `(-1)ˢ`; in each of the cases the terms cancel in pairs.
  rcases s with _ | s
  · obtain rfl : n = p + 1 := by omega
    simp only [Preadditive.comp_add, ChainComplex.homotopyOrbitsIncl_succ_d_assoc _ _ _ _ hp h₁ h₃,
      homotopyOrbitsIncl_succ_desc_coeff_assoc H L _ hp h₂ h₄,
      homotopyOrbitsIncl_succ_desc_coeff H L _ h₁ hp h₅,
      homotopyOrbitsIncl_zero_desc_coeff H L h₃ h₅,
      ChainComplex.homotopyOrbitsIncl_succ_d _ _ _ _ h₂ hp h₅,
      ChainComplex.homotopyOrbitsIncl_zero_d _ _ _ h₄ h₅,
      ChainComplex.homotopyOrbitsIncl_homotopyOrbitsMap_f, Preadditive.add_comp, Category.assoc,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, hc, reassoc_of% hHT,
      Preadditive.sub_comp, Units.smul_def]
    rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    · simp [h, Int.negOnePow_succ]
      abel
  · have h₆ : p + 2 + (s : ℕ) = n := by push_cast at hp; omega
    simp only [Preadditive.comp_add, ChainComplex.homotopyOrbitsIncl_succ_d_assoc _ _ _ _ hp h₁ h₃,
      homotopyOrbitsIncl_succ_desc_coeff_assoc H L _ hp h₂ h₄,
      homotopyOrbitsIncl_succ_desc_coeff H L _ h₁ hp h₅,
      homotopyOrbitsIncl_succ_desc_coeff H L _ h₃ h₅ h₆,
      ChainComplex.homotopyOrbitsIncl_succ_d _ _ _ _ h₂ hp h₅,
      ChainComplex.homotopyOrbitsIncl_succ_d _ _ _ _ h₄ h₅ h₆,
      ChainComplex.homotopyOrbitsIncl_homotopyOrbitsMap_f, Preadditive.add_comp, Category.assoc,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, hc, reassoc_of% hHT,
      reassoc_of% hLT, Preadditive.sub_comp, Units.smul_def]
    obtain rfl : n = p + 2 + s := h₆.symm
    rcases Int.units_eq_one_or p.negOnePow with h | h <;>
    rcases neg_one_pow_eq_or ℤ s with h' | h' <;>
    · simp [h, h', Int.negOnePow_add, Int.negOnePow_sub, pow_succ, Int.negOnePow_even 2 even_two,
        Int.coe_negOnePow_natCast]
      abel

variable (H : Homotopy f g) (hf : T ≫ f = f ≫ T') (hg : T ≫ g = g ≫ T')
  (G : (i j : ℤ) → (X.X i ⟶ Y.X j))
  (hG : ∀ i j k l, k + 1 = i → i + 1 = j → j + 1 = l →
    T.f i ≫ H.hom i j ≫ T'.f j - H.hom i j = G i l ≫ Y.d l j - X.d i k ≫ G k j)
  (hG' : ∀ i j, i + 2 = j → T.f i ≫ G i j ≫ T'.f j = -G i j)

/-- **Homotopies of maps of homotopy orbits.** Let `H` be a homotopy between equivariant chain maps
`f` and `g` from `X` to `Y`. It need not commute with the involutions, but suppose that its failure
to do so is the boundary `G d - d G` of a family `G` of degree `2` which is anti-invariant,
`T G T' = -G`. Then `f` and `g` induce homotopic maps `X_{hC₂} ⟶ Y_{hC₂}`: the homotopy sends
`x ⊗ e₀` to `H x ⊗ e₀`, and `x ⊗ e_{s + 1}` of degree `n` to
`H x ⊗ e_{s + 1} + (-1)ⁿ G (T x) ⊗ e_s`. The hypotheses on `H` and `G` are those of
`Homotopy.homotopyFixedPointsMap`. -/
def homotopyOrbitsMap :
    Homotopy (ChainComplex.homotopyOrbitsMap hT hT' f hf)
      (ChainComplex.homotopyOrbitsMap hT hT' g hg) where
  hom n m := if n + 1 = m then
    X.homotopyOrbitsDesc T hT (homotopyOrbitsMapCoeff H (fun i j ↦ T.f i ≫ G i j) n m) else 0
  zero n m h := ite_eq_right (by simpa using h)
  comm n := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (n + 1) n by simp),
      ite_eq_left (by omega), ite_eq_left rfl]
    refine homotopyOrbitsMap_comm H hf hg (fun i j k l hki hij hjl ↦ ?_) (fun i j hij ↦ ?_) n
    · have h := T.f i ≫= hG i j k l hki hij hjl
      rw [Preadditive.comp_sub, HomologicalComplex.f_comp_f_of_comp_eq_id_assoc hT] at h
      simp [eq_add_of_sub_eq' h, add_sub_assoc]
    · rw [Category.assoc, hG' i j hij, HomologicalComplex.f_comp_f_of_comp_eq_id_assoc hT]

/-- The homotopy between maps of homotopy orbits sends `x ⊗ e₀` to `H x ⊗ e₀`. -/
@[reassoc]
lemma homotopyOrbitsIncl_zero_homotopyOrbitsMap_hom {n m p q : ℤ} (h : p + (0 : ℕ) = n)
    (h' : q + (0 : ℕ) = m) :
    X.homotopyOrbitsIncl T hT 0 h ≫
        (H.homotopyOrbitsMap (hT := hT) (hT' := hT') hf hg G hG hG').hom n m =
      H.hom p q ≫ Y.homotopyOrbitsIncl T' hT' 0 h' := by
  by_cases hnm : n + 1 = m
  · simp [homotopyOrbitsMap, hnm, homotopyOrbitsIncl_zero_desc_coeff H _ h h']
  · rw [Homotopy.zero _ n m (by simpa using hnm), H.zero _ _ (by simp; omega), Limits.zero_comp,
      Limits.comp_zero]

/-- The homotopy between maps of homotopy orbits sends `x ⊗ e_{s + 1}`, of degree `n`, to
`H x ⊗ e_{s + 1} + (-1)ⁿ G (T x) ⊗ e_s`. -/
@[reassoc]
lemma homotopyOrbitsIncl_succ_homotopyOrbitsMap_hom {n m p q r : ℤ} (hnm : n + 1 = m) (s : ℕ)
    (h : p + (s + 1 : ℕ) = n) (h' : q + (s + 1 : ℕ) = m) (h'' : r + s = m) :
    X.homotopyOrbitsIncl T hT (s + 1) h ≫
        (H.homotopyOrbitsMap (hT := hT) (hT' := hT') hf hg G hG hG').hom n m =
      H.hom p q ≫ Y.homotopyOrbitsIncl T' hT' (s + 1) h' +
        n.negOnePow • T.f p ≫ G p r ≫ Y.homotopyOrbitsIncl T' hT' s h'' := by
  simp [homotopyOrbitsMap, hnm, homotopyOrbitsIncl_succ_desc_coeff H _ s h h' h'']

end Homotopy
