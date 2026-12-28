/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import TauCeti.Algebra.Homology.ComplexShape.Signs
import Mathlib.Tactic.Abel

/-!
# Maps of total complexes from maps of columns that commute up to homotopy

Let `K` and `L` be bicomplexes, and let `f p : K.X p ⟶ L.X p` be maps of columns which commute with
the horizontal differentials only up to homotopies `H p p'` from `f p ≫ L.d p p'` to
`K.d p p' ≫ f p'`. If the homotopies anticommute with the horizontal differentials, then the `f p`
and the `H p p'` together define a map of total complexes. Its component of bidegree `(0, 0)` is
`f`, and its component of bidegree `(1, -1)` is `H`, up to a sign.

## Main definitions

* `HomologicalComplex₂.total.mapOfHomotopy`: the map of total complexes.

## Main results

* `HomologicalComplex₂.total.ι_mapOfHomotopy_f`: its value on the summand of bidegree `(p, q)`.
* `HomologicalComplex₂.total.ι_mapOfHomotopy_flip_f`: the component formula after flipping
  compatible total-complex shapes. Its integer cochain specialization
  `HomologicalComplex₂.total.ι_mapOfHomotopy_flip_f_up_int` has coefficient `(-1)^(q-1)`.
* `HomologicalComplex₂.total.mapOfHomotopy_ofEq`: for a morphism of bicomplexes and the trivial
  homotopies it is `HomologicalComplex₂.total.map`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex₂.total

variable {C I₁ I₂ J : Type*} [Category* C] [Preadditive C]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K L : HomologicalComplex₂ C c₁ c₂}
  (f : ∀ p, K.X p ⟶ L.X p)
  (H : ∀ p p', c₁.Rel p p' → Homotopy (f p ≫ L.d p p') (K.d p p' ≫ f p'))
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J] [K.HasTotal c] [L.HasTotal c]

omit [DecidableEq J] in
/-- The sign of `mapOfHomotopy` in the form that occurs after a vertical differential of `L`. -/
private lemma sign_eq {p p' : I₁} (hp : c₁.Rel p p') {q' q : I₂} (hq : c₂.Rel q' q) :
    ComplexShape.ε₁ c₁ c₂ c (p, q') * ComplexShape.ε₂ c₁ c₂ c (p, q') =
      -(ComplexShape.ε₁ c₁ c₂ c (p, q) * ComplexShape.ε₂ c₁ c₂ c (p', q')) := by
  rw [ComplexShape.ε₁_ε₂ c hp hq, mul_comm, mul_neg]

/-- The component of bidegree `(0, 0)` of `mapOfHomotopy`. -/
private def diagonalPart (n : J) : (K.total c).X n ⟶ (L.total c).X n :=
  K.totalDesc fun p q h ↦ (f p).f q ≫ L.ιTotal c p q n h

@[reassoc]
private lemma ι_diagonalPart (p : I₁) (q : I₂) (n : J) (h : ComplexShape.π c₁ c₂ c (p, q) = n) :
    K.ιTotal c p q n h ≫ diagonalPart f c n = (f p).f q ≫ L.ιTotal c p q n h := by
  simp [diagonalPart]

open scoped Classical in
/-- The component of bidegree `(1, -1)` of `mapOfHomotopy`. -/
private def shiftedPart (n : J) : (K.total c).X n ⟶ (L.total c).X n :=
  K.totalDesc fun p q _ ↦ if hp : c₁.Rel p (c₁.next p) then
    (ComplexShape.ε₁ c₁ c₂ c (p, c₂.prev q) * ComplexShape.ε₂ c₁ c₂ c (p, c₂.prev q)) •
      ((H p _ hp).hom q (c₂.prev q) ≫ L.ιTotalOrZero c (c₁.next p) (c₂.prev q) n)
  else 0

@[reassoc]
private lemma ι_shiftedPart {p p' : I₁} (hp : c₁.Rel p p') {q' q : I₂} (hq : c₂.Rel q' q) (n : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n) :
    K.ιTotal c p q n h ≫ shiftedPart f H c n =
      (ComplexShape.ε₁ c₁ c₂ c (p, q') * ComplexShape.ε₂ c₁ c₂ c (p, q')) •
        ((H p p' hp).hom q q' ≫ L.ιTotal c p' q' n ((c.π_eq_of_rel hp hq).trans h)) := by
  obtain rfl := c₁.next_eq' hp
  obtain rfl := c₂.prev_eq' hq
  rw [shiftedPart, K.ι_totalDesc, dite_eq_left hp,
    L.ιTotalOrZero_eq c _ _ n ((c.π_eq_of_rel hp hq).trans h)]

@[reassoc]
private lemma ι_shiftedPart_eq_zero (p : I₁) (q : I₂) (n : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n)
    (hpq : ¬ (c₁.Rel p (c₁.next p) ∧ c₂.Rel (c₂.prev q) q)) :
    K.ιTotal c p q n h ≫ shiftedPart f H c n = 0 := by
  rw [shiftedPart, K.ι_totalDesc]
  split_ifs with hp
  · simp [(H p _ hp).zero _ _ fun hq ↦ hpq ⟨hp, hq⟩]
  · rfl

/-- The vertical differentials commute with the component of bidegree `(0, 0)`. -/
private lemma d₂_diagonalPart (p : I₁) (q : I₂) (n : J) :
    K.d₂ c p q n ≫ diagonalPart f c n = (f p).f q ≫ L.d₂ c p q n := by
  by_cases hq : c₂.Rel q (c₂.next q)
  · by_cases h : ComplexShape.π c₁ c₂ c (p, c₂.next q) = n
    · simp [K.d₂_eq c p hq n h, L.d₂_eq c p hq n h, ι_diagonalPart, Linear.units_smul_comp,
        Linear.comp_units_smul]
    · simp [K.d₂_eq_zero' c p hq n h, L.d₂_eq_zero' c p hq n h]
  · simp [K.d₂_eq_zero c p q n hq, L.d₂_eq_zero c p q n hq]

/-- The outgoing term of the homotopy is the vertical differential of `K` followed by the component
of bidegree `(1, -1)`. -/
private lemma d₂_shiftedPart {p p' : I₁} (hp : c₁.Rel p p') (q : I₂) (n : J)
    (h : ComplexShape.π c₁ c₂ c (p', q) = n) :
    K.d₂ c p q n ≫ shiftedPart f H c n =
      ComplexShape.ε₁ c₁ c₂ c (p, q) • (dNext q (H p p' hp).hom ≫ L.ιTotal c p' q n h) := by
  by_cases hq : c₂.Rel q (c₂.next q)
  · rw [dNext_eq _ hq, K.d₂_eq c p hq n ((c.π_eq_of_rel hp hq).symm.trans h),
      Linear.units_smul_comp, Category.assoc, ι_shiftedPart f H c hp hq]
    simp [Linear.comp_units_smul, smul_smul, mul_left_comm]
  · simp [dNext_eq_zero _ _ hq, K.d₂_eq_zero c p q n hq]

/-- The incoming term of the homotopy is, up to sign, the component of bidegree `(1, -1)` followed
by the vertical differential of `L`. -/
private lemma shiftedPart_D₂ {p p' : I₁} (hp : c₁.Rel p p') (q : I₂) (n n' : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n) (h' : ComplexShape.π c₁ c₂ c (p', q) = n') :
    K.ιTotal c p q n h ≫ shiftedPart f H c n ≫ L.D₂ c n n' =
      -(ComplexShape.ε₁ c₁ c₂ c (p, q) •
        (prevD q (H p p' hp).hom ≫ L.ιTotal c p' q n' h')) := by
  by_cases hq : c₂.Rel (c₂.prev q) q
  · rw [prevD_eq _ hq, ι_shiftedPart_assoc f H c hp hq, Linear.units_smul_comp, Category.assoc,
      ι_D₂, L.d₂_eq c p' hq n' h', sign_eq c hp hq]
    simp [Linear.comp_units_smul, smul_smul, mul_assoc]
  · rw [ι_shiftedPart_eq_zero_assoc f H c p q n h fun h ↦ hq h.2]
    simp [prevD_eq_zero _ _ hq]

/-- The horizontal differentials do not commute with the component of bidegree `(0, 0)`; the
vertical differentials of the component of bidegree `(1, -1)` are the correction. -/
private lemma d₁_diagonalPart (p : I₁) (q : I₂) (n n' : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n) (hn : c.Rel n n') :
    K.d₁ c p q n' ≫ diagonalPart f c n' + K.d₂ c p q n' ≫ shiftedPart f H c n' =
      (f p).f q ≫ L.d₁ c p q n' + K.ιTotal c p q n h ≫ shiftedPart f H c n ≫ L.D₂ c n n' := by
  by_cases hp : c₁.Rel p (c₁.next p)
  · have h' : ComplexShape.π c₁ c₂ c (c₁.next p, q) = n' := by
      rw [← ComplexShape.next_π₁ c₂ c hp, h, c.next_eq' hn]
    have hH := congr($((H p _ hp).comm q) ≫ L.ιTotal c _ q n' h')
    simp only [HomologicalComplex.comp_f, Preadditive.add_comp, Category.assoc] at hH
    rw [d₂_shiftedPart f H c hp q n' h', shiftedPart_D₂ f H c hp q n n' h h', K.d₁_eq c hp q n' h',
      L.d₁_eq c hp q n' h', Linear.units_smul_comp, Category.assoc, ι_diagonalPart,
      Linear.comp_units_smul, hH]
    simp only [smul_add]
    abel
  · have hS (n : J) (q : I₂) (h : ComplexShape.π c₁ c₂ c (p, q) = n) :
        K.ιTotal c p q n h ≫ shiftedPart f H c n = 0 :=
      ι_shiftedPart_eq_zero f H c p q n h fun h ↦ hp h.1
    have hd : K.d₂ c p q n' ≫ shiftedPart f H c n' = 0 := by
      by_cases hq : c₂.Rel q (c₂.next q)
      · by_cases h' : ComplexShape.π c₁ c₂ c (p, c₂.next q) = n'
        · simp [K.d₂_eq c p hq n' h', Linear.units_smul_comp, hS]
        · simp [K.d₂_eq_zero' c p hq n' h']
      · simp [K.d₂_eq_zero c p q n' hq]
    rw [hd, reassoc_of% (hS n q h)]
    simp [K.d₁_eq_zero c p q n' hp, L.d₁_eq_zero c p q n' hp]

variable (hH : ∀ p p' p'' (h : c₁.Rel p p') (h' : c₁.Rel p' p'') (q q' : I₂), c₂.Rel q' q →
  (K.d p p').f q ≫ (H p' p'' h').hom q q' + (H p p' h).hom q q' ≫ (L.d p' p'').f q' = 0)

include hH in
/-- The horizontal differentials commute with the component of bidegree `(1, -1)`. -/
private lemma d₁_shiftedPart (p : I₁) (q : I₂) (n n' : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n) (hn : c.Rel n n') :
    K.d₁ c p q n' ≫ shiftedPart f H c n' =
      K.ιTotal c p q n h ≫ shiftedPart f H c n ≫ L.D₁ c n n' := by
  by_cases hpq : c₁.Rel p (c₁.next p) ∧ c₂.Rel (c₂.prev q) q
  · obtain ⟨hp, hq⟩ := hpq
    have h' : ComplexShape.π c₁ c₂ c (c₁.next p, q) = n' := by
      rw [← ComplexShape.next_π₁ c₂ c hp, h, c.next_eq' hn]
    rw [K.d₁_eq c hp q n' h', ι_shiftedPart_assoc f H c hp hq, Linear.units_smul_comp,
      Category.assoc, Linear.units_smul_comp, Category.assoc, ι_D₁]
    by_cases hp' : c₁.Rel (c₁.next p) (c₁.next (c₁.next p))
    · rw [ι_shiftedPart f H c hp' hq, L.d₁_eq c hp' _ n' ((c.π_eq_of_rel hp' hq).trans h'),
        sign_eq c hp hq, Linear.comp_units_smul, Linear.comp_units_smul, smul_smul, smul_smul,
        ← Category.assoc, ← Category.assoc, eq_neg_of_add_eq_zero_left (hH _ _ _ hp hp' _ _ hq)]
      simp [mul_comm, mul_left_comm]
    · rw [ι_shiftedPart_eq_zero f H c _ q n' h' fun h ↦ hp' h.1, L.d₁_eq_zero c _ _ n' hp']
      simp
  · rw [ι_shiftedPart_eq_zero_assoc f H c p q n h hpq, zero_comp]
    by_cases hp : c₁.Rel p (c₁.next p)
    · have h' : ComplexShape.π c₁ c₂ c (c₁.next p, q) = n' := by
        rw [← ComplexShape.next_π₁ c₂ c hp, h, c.next_eq' hn]
      rw [K.d₁_eq c hp q n' h', Linear.units_smul_comp, Category.assoc,
        ι_shiftedPart_eq_zero f H c _ q n' h' fun h ↦ hpq ⟨hp, h.2⟩, comp_zero, smul_zero]
    · rw [K.d₁_eq_zero c p q n' hp, zero_comp]

/-- **A map of total complexes from maps of columns that commute up to homotopy.** The maps of
columns `f p : K.X p ⟶ L.X p` commute with the horizontal differentials up to the homotopies
`H p p'`, and these homotopies anticommute with the horizontal differentials. On the summand of
bidegree `(p, q)` the map is `f p` plus a sign times the homotopy, which lands in the summand of
bidegree `(p', q')` for `p'` after `p` and `q'` before `q`. -/
def mapOfHomotopy : K.total c ⟶ L.total c where
  f n := diagonalPart f c n + shiftedPart f H c n
  comm' n n' hn := by
    refine total.hom_ext _ fun p q h ↦ ?_
    simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, ι_diagonalPart_assoc, ι_D₁,
      ι_D₂, ι_D₁_assoc, ι_D₂_assoc, d₂_diagonalPart, ← d₁_shiftedPart f H c hH p q n n' h hn]
    have key {M : Type _} [AddCommGroup M] {a b u v : M} (x y : M) (h : a + b = u + v) :
        u + y + (x + v) = a + x + (y + b) := by
      calc u + y + (x + v) = u + v + (x + y) := by abel
        _ = a + x + (y + b) := by rw [← h]; abel
    exact key _ _ (d₁_diagonalPart f H c p q n n' h hn)

/-- The value of `mapOfHomotopy` on the summand of bidegree `(p, q)`. -/
@[reassoc]
theorem ι_mapOfHomotopy_f {p p' : I₁} (hp : c₁.Rel p p') {q' q : I₂} (hq : c₂.Rel q' q) (n : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n) (h' : ComplexShape.π c₁ c₂ c (p', q') = n) :
    K.ιTotal c p q n h ≫ (mapOfHomotopy f H c hH).f n =
      (f p).f q ≫ L.ιTotal c p q n h +
        (ComplexShape.ε₁ c₁ c₂ c (p, q') * ComplexShape.ε₂ c₁ c₂ c (p, q')) •
          ((H p p' hp).hom q q' ≫ L.ιTotal c p' q' n h') := by
  simp [mapOfHomotopy, ι_diagonalPart, ι_shiftedPart f H c hp hq]

/-- On a summand of bidegree `(p, q)` such that nothing comes after `p` or nothing comes before
`q`, the map `mapOfHomotopy` is given by `f p`. -/
@[reassoc]
theorem ι_mapOfHomotopy_f_of_not_rel (p : I₁) (q : I₂) (n : J)
    (h : ComplexShape.π c₁ c₂ c (p, q) = n)
    (hpq : ¬ (c₁.Rel p (c₁.next p) ∧ c₂.Rel (c₂.prev q) q)) :
    K.ιTotal c p q n h ≫ (mapOfHomotopy f H c hH).f n = (f p).f q ≫ L.ιTotal c p q n h := by
  simp [mapOfHomotopy, ι_diagonalPart, ι_shiftedPart_eq_zero f H c p q n h hpq]

/-- For a morphism of bicomplexes and the trivial homotopies, `mapOfHomotopy` is the map of total
complexes `HomologicalComplex₂.total.map`. -/
@[simp]
theorem mapOfHomotopy_ofEq (φ : K ⟶ L) :
    mapOfHomotopy φ.f (fun p p' _ ↦ Homotopy.ofEq (φ.comm p p')) c (by simp) = map φ c := by
  ext n : 1
  refine total.hom_ext _ fun p q h ↦ ?_
  by_cases hpq : c₁.Rel p (c₁.next p) ∧ c₂.Rel (c₂.prev q) q
  · rw [ι_mapOfHomotopy_f _ _ c _ hpq.1 hpq.2 n h ((c.π_eq_of_rel hpq.1 hpq.2).trans h)]
    simp
  · rw [ι_mapOfHomotopy_f_of_not_rel _ _ c _ p q n h hpq, ιTotal_map]

open ComplexShape in
/-- After conjugation by the signed flips, the shifted component uses the product of the
two signs for the reversed shapes at `(q', p)`. -/
@[reassoc]
theorem ι_mapOfHomotopy_flip_f [TotalComplexShape c₂ c₁ c] [TotalComplexShapeSymmetry c₁ c₂ c]
    {p p' : I₁} (hp : c₁.Rel p p') {q' q : I₂} (hq : c₂.Rel q' q) (n : J)
    (h : π c₂ c₁ c (q, p) = n) :
    K.flip.ιTotal c q p n h ≫ (K.totalFlipIso c).hom.f n ≫
      (mapOfHomotopy f H c hH).f n ≫ (L.totalFlipIso c).inv.f n =
      (f p).f q ≫ L.flip.ιTotal c q p n h +
        (ε₁ c₂ c₁ c (q', p) * ε₂ c₂ c₁ c (q', p)) •
          ((H p p' hp).hom q q' ≫
            L.flip.ιTotal c q' p' n ((c.π_eq_of_rel hq hp).symm.trans h)) := by
  -- Multiply the two symmetry laws at the common corner (p, q').
  have hs := congrArg₂ (· * ·) (σ_ε₂ c₁ c p hq) (σ_ε₁ c₂ c hp q')
  rw [mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_mul_mul_comm] at hs
  have sign : σ c₁ c₂ c p q * (ε₁ c₁ c₂ c (p, q') * ε₂ c₁ c₂ c (p, q') *
      σ c₁ c₂ c p' q') = ε₁ c₂ c₁ c (q', p) * ε₂ c₂ c₁ c (q', p) := by
    rw [← mul_assoc, mul_comm (σ c₁ c₂ c p q), mul_assoc, mul_comm (ε₁ c₁ c₂ c (p, q'))]
    rw [hs, mul_assoc, Int.units_mul_self, mul_one]
  have hn := (π_symm c₁ c₂ c p q).symm.trans h
  rw [ιTotal_totalFlipIso_f_hom_assoc, Linear.units_smul_comp,
    ι_mapOfHomotopy_f_assoc f H c hH hp hq n hn ((c.π_eq_of_rel hp hq).trans hn)]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    ιTotal_totalFlipIso_f_inv, Linear.comp_units_smul, smul_add, smul_smul,
    Int.units_mul_self, one_smul, sign]

/-- For cochain bicomplexes indexed by the integers, `mapOfHomotopy` is `f p + (-1) ^ p H` on the
summand of bidegree `(p, q)`. -/
@[reassoc (attr := simp)]
theorem ι_mapOfHomotopy_f_up_int
    {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)] (f : ∀ p, K.X p ⟶ L.X p)
    (H : ∀ p p', (ComplexShape.up ℤ).Rel p p' → Homotopy (f p ≫ L.d p p') (K.d p p' ≫ f p')) (hH)
    (p q n : ℤ) (h : p + q = n) :
    K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (mapOfHomotopy f H (ComplexShape.up ℤ) hH).f n =
      (f p).f q ≫ L.ιTotal (ComplexShape.up ℤ) p q n h +
        p.negOnePow • ((H p (p + 1) rfl).hom q (q - 1) ≫
          L.ιTotal (ComplexShape.up ℤ) (p + 1) (q - 1) n (by dsimp; omega)) := by
  rw [ι_mapOfHomotopy_f f H _ hH (p' := p + 1) rfl (q' := q - 1) (sub_add_cancel q 1) n h
    (by dsimp; omega)]
  simp [ComplexShape.ε₁_def, ComplexShape.ε₂_def]

/-- Conjugating by the signed flip changes the coefficient of the homotopy from
`(-1)^p` to `(-1)^(q-1)`. In particular a correction written using the opposite
homotopy has coefficient `(-1)^q` in the vertical-first convention. -/
theorem ι_mapOfHomotopy_flip_f_up_int
    {K L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [K.HasTotal (ComplexShape.up ℤ)] [L.HasTotal (ComplexShape.up ℤ)] (f : ∀ p, K.X p ⟶ L.X p)
    (H : ∀ p p', (ComplexShape.up ℤ).Rel p p' → Homotopy (f p ≫ L.d p p') (K.d p p' ≫ f p')) (hH)
    (p q n : ℤ) (h : p + q = n) :
    K.flip.ιTotal (ComplexShape.up ℤ) q p n (by simp [add_comm, ← h]) ≫
      (K.totalFlipIso (ComplexShape.up ℤ)).hom.f n ≫
      (mapOfHomotopy f H (ComplexShape.up ℤ) hH).f n ≫
      (L.totalFlipIso (ComplexShape.up ℤ)).inv.f n =
      (f p).f q ≫ L.flip.ιTotal (ComplexShape.up ℤ) q p n (by simp [add_comm, ← h]) +
        (q - 1).negOnePow • ((H p (p + 1) rfl).hom q (q - 1) ≫
          L.flip.ιTotal (ComplexShape.up ℤ) (q - 1) (p + 1) n (by simp; omega)) := by
  rw [ι_mapOfHomotopy_flip_f f H _ hH (p' := p + 1) rfl (q' := q - 1) (sub_add_cancel q 1) n
    (by simp [add_comm, ← h])]
  simp [ComplexShape.ε₁_def, ComplexShape.ε₂_def]

end HomologicalComplex₂.total
