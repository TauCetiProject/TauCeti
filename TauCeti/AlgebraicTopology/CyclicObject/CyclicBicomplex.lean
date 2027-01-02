/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.SBI
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone

/-!
# The cyclic bicomplex of a precyclic object

Let `X` be a precyclic object, with Hochschild boundary `b`, bar boundary `b'`, signed cyclic
operator `T` and norm `N`. Its cyclic bicomplex has the object `X_q` in every column `p ≥ 0` of row
`q`. The even columns are the Hochschild complex `(X, b)`, the odd columns are the bar complex
`(X, -b')`, and the horizontal maps from column `p + 1` to column `p` alternate between `1 - T`
(for `p` even) and `N` (for `p` odd).

The cyclic complex `CC` of the mixed cone of `X` is the direct-sum total complex of this bicomplex:
the mixed cone has the term `X_n ⊕ X_{n-1}` in degree `n`, and the column of `u ^ (-i)` in `CC` is
the sum of the columns `2 i` and `2 i + 1` of the bicomplex. This file describes `CC` in these
terms, through the inclusions of the entries of the bicomplex, and gives the maps `S` and `I` of
Connes' `SBI` sequence on them: `S` removes the first two columns, and `I` includes the first two.
This is the form in which `CC` is compared with the cyclic bicomplex of cochains.

## Main definitions

* `TauCeti.PrecyclicObject.cyclicBicomplexHorizontal`,
  `TauCeti.PrecyclicObject.cyclicBicomplexVertical`: the differentials of the cyclic bicomplex.
* `TauCeti.PrecyclicObject.cyclicBicomplexι`: the inclusion of the entry in column `p` and row `q`
  in the term of degree `p + q` of the cyclic complex of the mixed cone.
* `TauCeti.PrecyclicObject.cyclicBicomplexDesc`: the morphism out of a term of the cyclic complex
  with given restrictions to the rows.

## Main results

* `TauCeti.PrecyclicObject.cyclicBicomplexHorizontal_comp_cyclicBicomplexHorizontal`,
  `TauCeti.PrecyclicObject.cyclicBicomplexVertical_comp_cyclicBicomplexVertical`,
  `TauCeti.PrecyclicObject.cyclicBicomplexHorizontal_comp_cyclicBicomplexVertical`: the rows and
  the columns are complexes, and the squares anticommute.
* `TauCeti.PrecyclicObject.cyclic_mixedCone_hom_ext`: morphisms out of a term of the cyclic complex
  agree if they agree on the entries of the bicomplex.
* `TauCeti.PrecyclicObject.cyclicBicomplexι_succ_succ_d`,
  `TauCeti.PrecyclicObject.cyclicBicomplexι_zero_succ_d`,
  `TauCeti.PrecyclicObject.cyclicBicomplexι_succ_zero_d`: the differential of the cyclic complex is
  the sum of the horizontal and the vertical differential.
* `TauCeti.PrecyclicObject.cyclicBicomplexι_add_two_cyclicS_f`,
  `TauCeti.PrecyclicObject.inHochschild_toCyclic_f`, `TauCeti.PrecyclicObject.inBar_toCyclic_f`:
  the maps `S` and `I` on the entries of the bicomplex.
* `TauCeti.PrecyclicObject.cyclicBicomplexι_cyclicMap_mixedConeMap_f`: the inclusions are natural.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §2.1.
* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), §1.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace PrecyclicObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### The differentials of the bicomplex -/

section Differentials

variable (X : PrecyclicObject C) (p q : ℕ)

/-- The horizontal differential of the cyclic bicomplex from column `p + 1` to column `p` of row
`q`: `1 - T` if `p` is even, and the norm `N` if `p` is odd. -/
def cyclicBicomplexHorizontal : X.obj q ⟶ X.obj q :=
  if Even p then (1 - X.cyclicOperator q).asHom else (X.cyclicNorm q).asHom

/-- The vertical differential of the cyclic bicomplex from row `q + 1` to row `q` of column `p`: the
Hochschild boundary `b` if `p` is even, and `-b'` if `p` is odd. -/
def cyclicBicomplexVertical : X.obj (q + 1) ⟶ X.obj q :=
  if Even p then X.hochschildBoundary q else -X.barBoundary q

variable {p}

@[simp]
lemma cyclicBicomplexHorizontal_of_even (hp : Even p) :
    X.cyclicBicomplexHorizontal p q = (1 - X.cyclicOperator q).asHom :=
  ite_eq_left hp

@[simp]
lemma cyclicBicomplexHorizontal_of_odd (hp : Odd p) :
    X.cyclicBicomplexHorizontal p q = (X.cyclicNorm q).asHom :=
  ite_eq_right (Nat.not_even_iff_odd.2 hp)

@[simp]
lemma cyclicBicomplexVertical_of_even (hp : Even p) :
    X.cyclicBicomplexVertical p q = X.hochschildBoundary q :=
  ite_eq_left hp

@[simp]
lemma cyclicBicomplexVertical_of_odd (hp : Odd p) :
    X.cyclicBicomplexVertical p q = -X.barBoundary q :=
  ite_eq_right (Nat.not_even_iff_odd.2 hp)

variable (p)

/-- The horizontal differential of the cyclic bicomplex has period two in the column. -/
@[simp]
lemma cyclicBicomplexHorizontal_add_two :
    X.cyclicBicomplexHorizontal (p + 2) q = X.cyclicBicomplexHorizontal p q := by
  simp [cyclicBicomplexHorizontal, Nat.even_add]

/-- The vertical differential of the cyclic bicomplex has period two in the column. -/
@[simp]
lemma cyclicBicomplexVertical_add_two :
    X.cyclicBicomplexVertical (p + 2) q = X.cyclicBicomplexVertical p q := by
  simp [cyclicBicomplexVertical, Nat.even_add]

/-- Consecutive horizontal differentials of the cyclic bicomplex compose to zero. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexHorizontal_comp_cyclicBicomplexHorizontal :
    X.cyclicBicomplexHorizontal (p + 1) q ≫ X.cyclicBicomplexHorizontal p q = 0 := by
  rcases p.even_or_odd with hp | hp
  · rw [cyclicBicomplexHorizontal_of_odd _ _ hp.add_one, cyclicBicomplexHorizontal_of_even _ _ hp,
      ← End.mul_asHom, one_sub_cyclicOperator_mul_cyclicNorm, End.zero_asHom]
  · rw [cyclicBicomplexHorizontal_of_even _ _ hp.add_one, cyclicBicomplexHorizontal_of_odd _ _ hp,
      ← End.mul_asHom, cyclicNorm_mul_one_sub_cyclicOperator, End.zero_asHom]

/-- Consecutive vertical differentials of the cyclic bicomplex compose to zero. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexVertical_comp_cyclicBicomplexVertical :
    X.cyclicBicomplexVertical p (q + 1) ≫ X.cyclicBicomplexVertical p q = 0 := by
  rcases p.even_or_odd with hp | hp <;> simp [hp]

/-- The squares of the cyclic bicomplex anticommute. -/
@[reassoc]
lemma cyclicBicomplexHorizontal_comp_cyclicBicomplexVertical :
    X.cyclicBicomplexHorizontal p (q + 1) ≫ X.cyclicBicomplexVertical p q =
      -(X.cyclicBicomplexVertical (p + 1) q ≫ X.cyclicBicomplexHorizontal p q) := by
  rcases p.even_or_odd with hp | hp
  · rw [cyclicBicomplexHorizontal_of_even _ _ hp, cyclicBicomplexHorizontal_of_even _ _ hp,
      cyclicBicomplexVertical_of_even _ _ hp, cyclicBicomplexVertical_of_odd _ _ hp.add_one,
      one_sub_cyclicOperator_comp_hochschildBoundary, Preadditive.neg_comp, neg_neg]
  · simp [hp, hp.add_one, cyclicNorm_comp_barBoundary]

variable {p} {X} {Y : PrecyclicObject C} (f : X ⟶ Y)

/-- Morphisms of precyclic objects commute with the horizontal differentials of the cyclic
bicomplexes. -/
@[reassoc]
lemma cyclicBicomplexHorizontal_naturality (p q : ℕ) :
    X.cyclicBicomplexHorizontal p q ≫ f.app q = f.app q ≫ Y.cyclicBicomplexHorizontal p q := by
  rcases p.even_or_odd with hp | hp
  · simp only [cyclicBicomplexHorizontal_of_even _ _ hp, Hom.comm_one_sub_cyclicOperator]
  · simp only [cyclicBicomplexHorizontal_of_odd _ _ hp, Hom.comm_cyclicNorm]

/-- Morphisms of precyclic objects commute with the vertical differentials of the cyclic
bicomplexes. -/
@[reassoc]
lemma cyclicBicomplexVertical_naturality (p q : ℕ) :
    X.cyclicBicomplexVertical p q ≫ f.app q = f.app (q + 1) ≫ Y.cyclicBicomplexVertical p q := by
  rcases p.even_or_odd with hp | hp
  · simp only [cyclicBicomplexVertical_of_even _ _ hp, Hom.comm_hochschildBoundary]
  · simp only [cyclicBicomplexVertical_of_odd _ _ hp, Preadditive.neg_comp, Preadditive.comp_neg,
      Hom.comm_barBoundary]

end Differentials

section Transport

variable [HasZeroObject C] [HasBinaryBiproducts C] (X : PrecyclicObject C)

/-! The block formulas for the operators of the mixed cone, into a degree which is only
propositionally equal to the one in which they are stated. -/

@[reassoc]
private lemma inHochschild_d_of_eq (q : ℕ) {k : ℤ} (h : (q : ℤ) = k) :
    X.inHochschild (q + 1) ≫ X.mixedCone.complex.d (q + 1) k =
      X.hochschildBoundary q ≫ X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq h).hom := by
  subst h
  simp

@[reassoc]
private lemma inBar_zero_d_of_eq {k : ℤ} (h : ((0 : ℕ) : ℤ) = k) :
    X.inBar 0 ≫ X.mixedCone.complex.d 1 k =
      (1 - X.cyclicOperator 0).asHom ≫ X.inHochschild 0 ≫
        (X.mixedCone.complex.XIsoOfEq h).hom := by
  subst h
  simp

@[reassoc]
private lemma inBar_succ_d_of_eq (q : ℕ) {k : ℤ} (h : (q + 1 : ℤ) = k) :
    X.inBar (q + 1) ≫ X.mixedCone.complex.d (q + 1 + 1) k =
      (1 - X.cyclicOperator (q + 1)).asHom ≫ X.inHochschild (q + 1) ≫
          (X.mixedCone.complex.XIsoOfEq h).hom -
        X.barBoundary q ≫ X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq h).hom := by
  subst h
  simp

@[reassoc]
private lemma inHochschild_B_of_eq (q : ℕ) {k : ℤ} (h : (q + 1 : ℤ) = k) :
    X.inHochschild q ≫ X.mixedCone.B q k =
      (X.cyclicNorm q).asHom ≫ X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq h).hom := by
  subst h
  simp

-- The cast `((0 : ℕ) : ℤ) + 1` is `1` by definition.
@[reassoc]
private lemma inBar_zero_B (k : ℤ) : X.inBar 0 ≫ X.mixedCone.B 1 k = 0 :=
  X.inBar_B 0 k

-- The casts `((q + 1 : ℕ) : ℤ)` and `(q : ℤ) + 1` agree by definition.
@[reassoc]
private lemma inBar_succ_B (q : ℕ) (k : ℤ) :
    X.inBar (q + 1) ≫ X.mixedCone.B (q + 1 + 1) k = 0 :=
  X.inBar_B (q + 1) k

end Transport

section MixedConeDesc

variable [HasZeroObject C] [HasBinaryBiproducts C] (X : PrecyclicObject C)
  {Z : C} (φ : ∀ q, X.obj q ⟶ Z)

/-- The morphism out of the term of degree `n` of the mixed cone which is `φ n` on `X_n` and
`φ (n - 1)` on `X_{n-1}`. -/
private noncomputable def mixedConeDesc : ∀ n : ℤ, X.mixedCone.complex.X n ⟶ Z
  | .ofNat 0 => X.mixedConeXZeroIso.hom ≫ φ 0
  | .ofNat (n + 1) => (X.mixedConeXSuccIso n).hom ≫ biprod.desc (φ (n + 1)) (φ n)
  | .negSucc _ => 0

-- The degree `(q : ℤ)` is by definition `.ofNat q`, so a case of `mixedConeDesc` applies.
private lemma inHochschild_mixedConeDesc (q : ℕ) :
    X.inHochschild q ≫ X.mixedConeDesc φ q = φ q := by
  cases q with
  | zero => exact X.inHochschild_zero_mixedConeXZeroIso_hom_assoc _
  | succ q => exact (X.inHochschild_mixedConeXSuccIso_hom_assoc q _).trans (biprod.inl_desc _ _)

-- The degree `((q + 1 : ℕ) : ℤ)` is by definition `.ofNat (q + 1)`.
private lemma inBar_mixedConeDesc (q : ℕ) : X.inBar q ≫ X.mixedConeDesc φ (q + 1 : ℕ) = φ q :=
  (X.inBar_mixedConeXSuccIso_hom_assoc q _).trans (biprod.inr_desc _ _)

private lemma XIsoOfEq_hom_mixedConeDesc {n m : ℤ} (h : n = m) :
    (X.mixedCone.complex.XIsoOfEq h).hom ≫ X.mixedConeDesc φ m = X.mixedConeDesc φ n := by
  subst h
  simp

end MixedConeDesc

variable [HasZeroObject C] [HasBinaryBiproducts C] [HasCoproductsOfShape ℕ C]
  (X : PrecyclicObject C)

/-! ### The entries of the bicomplex -/

/-- The inclusion of the entry `X_q` in column `p` and row `q` of the cyclic bicomplex in the term
of degree `n = p + q` of the cyclic complex of the mixed cone. -/
noncomputable def cyclicBicomplexι (p q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.obj q ⟶ X.mixedCone.cyclic.X n :=
  if hp : Even p then
    X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq (by have := Nat.even_iff.1 hp; omega)).hom ≫
      X.mixedCone.cyclicι n (p / 2)
  else
    X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq (by have := Nat.not_even_iff.1 hp; omega)).hom ≫
      X.mixedCone.cyclicι n (p / 2)

variable {p i : ℕ}

/-- The entries of the even columns are the summands `X_q` of the terms of degree `q` of the mixed
cone. -/
lemma cyclicBicomplexι_of_eq_two_mul (hp : p = 2 * i) (q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.cyclicBicomplexι p q n h =
      X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫
        X.mixedCone.cyclicι n i := by
  obtain rfl : i = p / 2 := by omega
  rw [cyclicBicomplexι, dite_eq_left (Nat.even_iff.2 (by omega))]

/-- The entries of the odd columns are the summands `X_q` of the terms of degree `q + 1` of the
mixed cone. -/
lemma cyclicBicomplexι_of_eq_two_mul_add_one (hp : p = 2 * i + 1) (q : ℕ) (n : ℤ)
    (h : (p + q : ℤ) = n) :
    X.cyclicBicomplexι p q n h =
      X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫ X.mixedCone.cyclicι n i := by
  obtain rfl : i = p / 2 := by omega
  rw [cyclicBicomplexι, dite_eq_right (Nat.not_even_iff.2 (by omega))]

variable {X} in
/-- Morphisms out of a term of the cyclic complex of the mixed cone agree if they agree on the
entries of the cyclic bicomplex. -/
lemma cyclic_mixedCone_hom_ext {n : ℤ} {Z : C} {f g : X.mixedCone.cyclic.X n ⟶ Z}
    (h : ∀ (p q : ℕ) (hpq : (p + q : ℤ) = n),
      X.cyclicBicomplexι p q n hpq ≫ f = X.cyclicBicomplexι p q n hpq ≫ g) : f = g := by
  refine X.mixedCone.cyclic_hom_ext fun i ↦ ?_
  obtain ⟨k, hk⟩ | hi := (le_or_gt 0 (n - 2 * i)).imp_left Int.eq_ofNat_of_zero_le
  · have he := h (2 * i) k (by omega)
    rw [X.cyclicBicomplexι_of_eq_two_mul rfl] at he
    rw [← cancel_epi (X.mixedCone.complex.XIsoOfEq hk.symm).hom]
    obtain _ | k := k
    · exact X.mixedCone_X_zero_hom_ext (by simpa using he)
    · have ho := h (2 * i + 1) k (by omega)
      rw [X.cyclicBicomplexι_of_eq_two_mul_add_one rfl] at ho
      exact X.mixedCone_X_succ_hom_ext k (by simpa using he) (by simpa using ho)
  · exact (X.isZero_mixedCone_X hi).eq_of_src _ _

/-! ### The differential -/

/-- On the entry in column `0` and row `q + 1` of the cyclic bicomplex, the differential of the
cyclic complex is the vertical differential `b`. -/
@[reassoc]
lemma cyclicBicomplexι_zero_succ_d (q : ℕ) (n m : ℤ) (h : ((0 : ℕ) + (q + 1 : ℕ) : ℤ) = n)
    (h' : ((0 : ℕ) + q : ℤ) = m) :
    X.cyclicBicomplexι 0 (q + 1) n h ≫ X.mixedCone.cyclic.d n m =
      X.cyclicBicomplexVertical 0 q ≫ X.cyclicBicomplexι 0 q m h' := by
  have h0 : 0 = 2 * 0 := (Nat.mul_zero 2).symm
  rw [X.cyclicBicomplexι_of_eq_two_mul h0, X.cyclicBicomplexι_of_eq_two_mul h0,
    cyclicBicomplexVertical_of_even _ _ Even.zero]
  simpa using X.inHochschild_d_of_eq_assoc q (k := m - 2 * (0 : ℕ)) (by omega)
    (X.mixedCone.cyclicι m 0)

/-- On the entry in column `p + 1` and row `0` of the cyclic bicomplex, the differential of the
cyclic complex is the horizontal differential. -/
@[reassoc]
lemma cyclicBicomplexι_succ_zero_d (p : ℕ) (n m : ℤ) (h : ((p + 1 : ℕ) + (0 : ℕ) : ℤ) = n)
    (h' : (p + (0 : ℕ) : ℤ) = m) :
    X.cyclicBicomplexι (p + 1) 0 n h ≫ X.mixedCone.cyclic.d n m =
      X.cyclicBicomplexHorizontal p 0 ≫ X.cyclicBicomplexι p 0 m h' := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [cyclicBicomplexHorizontal_of_even _ _ (even_two_mul i),
      X.cyclicBicomplexι_of_eq_two_mul rfl, X.cyclicBicomplexι_of_eq_two_mul_add_one rfl]
    have hd := X.inBar_zero_d_of_eq_assoc (k := m - 2 * i) (by omega) (X.mixedCone.cyclicι m i)
    obtain _ | i := i
    · simpa using hd
    · simpa [inBar_zero_B_assoc] using hd
  · rw [cyclicBicomplexHorizontal_of_odd _ _ (odd_two_mul_add_one i),
      X.cyclicBicomplexι_of_eq_two_mul_add_one rfl,
      X.cyclicBicomplexι_of_eq_two_mul (i := i + 1) (by omega)]
    have hz : IsZero (X.mixedCone.complex.X (m - 2 * (i + 1))) := X.isZero_mixedCone_X (by omega)
    have hB := X.inHochschild_B_of_eq_assoc 0 (k := m - 2 * i) (by omega)
      (X.mixedCone.cyclicι m i)
    simpa [hz.eq_zero_of_tgt (X.mixedCone.complex.d _ _)] using hB

/-- On the entry in column `p + 1` and row `q + 1` of the cyclic bicomplex, the differential of the
cyclic complex is the sum of the horizontal and the vertical differential. -/
@[reassoc]
lemma cyclicBicomplexι_succ_succ_d (p q : ℕ) (n m : ℤ) (h : ((p + 1 : ℕ) + (q + 1 : ℕ) : ℤ) = n)
    (h₁ : (p + (q + 1 : ℕ) : ℤ) = m) (h₂ : ((p + 1 : ℕ) + q : ℤ) = m) :
    X.cyclicBicomplexι (p + 1) (q + 1) n h ≫ X.mixedCone.cyclic.d n m =
      X.cyclicBicomplexHorizontal p (q + 1) ≫ X.cyclicBicomplexι p (q + 1) m h₁ +
        X.cyclicBicomplexVertical (p + 1) q ≫ X.cyclicBicomplexι (p + 1) q m h₂ := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [cyclicBicomplexHorizontal_of_even _ _ (even_two_mul i),
      cyclicBicomplexVertical_of_odd _ _ (odd_two_mul_add_one i),
      X.cyclicBicomplexι_of_eq_two_mul rfl, X.cyclicBicomplexι_of_eq_two_mul_add_one rfl,
      X.cyclicBicomplexι_of_eq_two_mul_add_one rfl]
    have hd := X.inBar_succ_d_of_eq_assoc q (k := m - 2 * i) (by omega) (X.mixedCone.cyclicι m i)
    obtain _ | i := i
    · simpa [Preadditive.sub_comp, sub_eq_add_neg] using hd
    · simpa [Preadditive.sub_comp, sub_eq_add_neg, inBar_succ_B_assoc] using hd
  · have hi : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
    rw [cyclicBicomplexHorizontal_of_odd _ _ (odd_two_mul_add_one i),
      cyclicBicomplexVertical_of_even _ _ (hi ▸ even_two_mul (i + 1)),
      X.cyclicBicomplexι_of_eq_two_mul_add_one rfl, X.cyclicBicomplexι_of_eq_two_mul hi,
      X.cyclicBicomplexι_of_eq_two_mul hi]
    have hB := X.inHochschild_B_of_eq_assoc (q + 1) (k := m - 2 * i) (by omega)
      (X.mixedCone.cyclicι m i)
    have hd := X.inHochschild_d_of_eq_assoc q (k := m - 2 * (i + 1 : ℕ)) (by omega)
      (X.mixedCone.cyclicι m (i + 1))
    rw [← hB, ← hd]
    simp [add_comm]

/-! ### Morphisms out of the cyclic complex -/

variable {Z : C} (φ : ∀ q, X.obj q ⟶ Z)

/-- The morphism out of the term of degree `n` of the cyclic complex of the mixed cone which is
`φ q` on the entry in column `p` and row `q` of the cyclic bicomplex, whenever `p + q = n`. -/
noncomputable def cyclicBicomplexDesc (n : ℤ) : X.mixedCone.cyclic.X n ⟶ Z :=
  X.mixedCone.cyclicDesc n fun i ↦ X.mixedConeDesc φ (n - 2 * i)

/-- On an entry in row `q` of the cyclic bicomplex, `cyclicBicomplexDesc φ` is `φ q`. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_cyclicBicomplexDesc (p q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.cyclicBicomplexι p q n h ≫ X.cyclicBicomplexDesc φ n = φ q := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [X.cyclicBicomplexι_of_eq_two_mul rfl, cyclicBicomplexDesc, Category.assoc, Category.assoc,
      MixedComplex.cyclicι_cyclicDesc, XIsoOfEq_hom_mixedConeDesc, inHochschild_mixedConeDesc]
  · rw [X.cyclicBicomplexι_of_eq_two_mul_add_one rfl, cyclicBicomplexDesc, Category.assoc,
      Category.assoc, MixedComplex.cyclicι_cyclicDesc, XIsoOfEq_hom_mixedConeDesc,
      inBar_mixedConeDesc]

variable {X} in
/-- The map of cyclic complexes induced by a morphism `f` of precyclic objects applies `f` to each
entry of the cyclic bicomplex. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_cyclicMap_mixedConeMap_f {Y : PrecyclicObject C} (f : X ⟶ Y) (p q : ℕ)
    (n : ℤ) (h : (p + q : ℤ) = n) :
    X.cyclicBicomplexι p q n h ≫ (MixedComplex.cyclicMap (mixedConeMap f)).f n =
      f.app q ≫ Y.cyclicBicomplexι p q n h := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · simp [cyclicBicomplexι_of_eq_two_mul _ rfl, ← HomologicalComplex.XIsoOfEq_hom_naturality_assoc]
  · simp [cyclicBicomplexι_of_eq_two_mul_add_one _ rfl,
      ← HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

/-! ### The maps `S` and `I` of Connes' sequence -/

/-- The map `S` of Connes' sequence moves the entry in column `p + 2` of the cyclic bicomplex to
column `p`. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_add_two_cyclicS_f (p q : ℕ) (n : ℤ) (h : ((p + 2 : ℕ) + q : ℤ) = n) :
    X.cyclicBicomplexι (p + 2) q n h ≫ X.mixedCone.cyclicS.f n =
      X.cyclicBicomplexι p q (n - 2) (by omega) := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [X.cyclicBicomplexι_of_eq_two_mul (i := i + 1) (by omega),
      X.cyclicBicomplexι_of_eq_two_mul rfl]
    simp
  · rw [X.cyclicBicomplexι_of_eq_two_mul_add_one (i := i + 1) (by omega),
      X.cyclicBicomplexι_of_eq_two_mul_add_one rfl]
    simp

/-- The map `S` of Connes' sequence vanishes on the first two columns of the cyclic bicomplex. -/
@[reassoc]
lemma cyclicBicomplexι_cyclicS_f_of_lt_two {p : ℕ} (hp : p < 2) (q : ℕ) (n : ℤ)
    (h : (p + q : ℤ) = n) :
    X.cyclicBicomplexι p q n h ≫ X.mixedCone.cyclicS.f n = 0 := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd' <;> obtain rfl : i = 0 := by omega
  · rw [X.cyclicBicomplexι_of_eq_two_mul rfl]
    simp
  · rw [X.cyclicBicomplexι_of_eq_two_mul_add_one rfl]
    simp

/-- The map `I` of Connes' sequence includes the summand `X_n` of the term of degree `n` of the
mixed cone as column `0` of the cyclic bicomplex. -/
@[reassoc]
lemma inHochschild_toCyclic_f (n : ℕ) :
    X.inHochschild n ≫ X.mixedCone.toCyclic.f n = X.cyclicBicomplexι 0 n n (by simp) := by
  rw [X.cyclicBicomplexι_of_eq_two_mul (i := 0) (by omega), MixedComplex.toCyclic_f]

/-- The map `I` of Connes' sequence includes the summand `X_n` of the term of degree `n + 1` of the
mixed cone as column `1` of the cyclic bicomplex. -/
@[reassoc]
lemma inBar_toCyclic_f (n : ℕ) :
    X.inBar n ≫ X.mixedCone.toCyclic.f (n + 1) =
      X.cyclicBicomplexι 1 n (n + 1) (by simp; ring) := by
  rw [X.cyclicBicomplexι_of_eq_two_mul_add_one (i := 0) (by omega), MixedComplex.toCyclic_f]

/-- The projection of `CC` to its first two columns is the inclusion of `X_n` in the mixed cone on
column `0`. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_zero_cyclicπZero (n : ℕ) :
    X.cyclicBicomplexι 0 n n (by simp) ≫ X.mixedCone.cyclicπZero n = X.inHochschild n := by
  rw [← inHochschild_toCyclic_f, Category.assoc, MixedComplex.toCyclic_f_cyclicπZero,
    Category.comp_id]

/-- The projection of `CC` to its first two columns is the inclusion of `X_n` in the mixed cone on
column `1`. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_one_cyclicπZero (n : ℕ) :
    X.cyclicBicomplexι 1 n (n + 1) (by simp; ring) ≫ X.mixedCone.cyclicπZero (n + 1) =
      X.inBar n := by
  rw [← inBar_toCyclic_f, Category.assoc, MixedComplex.toCyclic_f_cyclicπZero]
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  exact Category.comp_id _

/-- The projection of `CC` to its first two columns vanishes on the other columns. -/
@[reassoc (attr := simp)]
lemma cyclicBicomplexι_add_two_cyclicπZero (p q : ℕ) (n : ℤ) (h : ((p + 2 : ℕ) + q : ℤ) = n) :
    X.cyclicBicomplexι (p + 2) q n h ≫ X.mixedCone.cyclicπZero n = 0 := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [X.cyclicBicomplexι_of_eq_two_mul (i := i + 1) (by omega)]
    simp
  · rw [X.cyclicBicomplexι_of_eq_two_mul_add_one (i := i + 1) (by omega)]
    simp

end PrecyclicObject

end TauCeti
