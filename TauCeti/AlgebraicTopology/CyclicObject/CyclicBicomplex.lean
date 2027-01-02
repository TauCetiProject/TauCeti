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

* `TauCeti.PrecyclicObject.bicomplexHorizontal`, `TauCeti.PrecyclicObject.bicomplexVertical`: the
  differentials of the cyclic bicomplex.
* `TauCeti.PrecyclicObject.bicomplexι`: the inclusion of the entry in column `p` and row `q` in the
  term of degree `p + q` of the cyclic complex of the mixed cone.
* `TauCeti.PrecyclicObject.bicomplexDesc`: the morphism out of a term of the cyclic complex with
  given restrictions to the rows.

## Main results

* `TauCeti.PrecyclicObject.cyclic_mixedCone_hom_ext`: morphisms out of a term of the cyclic complex
  agree if they agree on the entries of the bicomplex.
* `TauCeti.PrecyclicObject.bicomplexι_succ_succ_d`,
  `TauCeti.PrecyclicObject.bicomplexι_zero_succ_d`,
  `TauCeti.PrecyclicObject.bicomplexι_succ_zero_d`: the differential of the cyclic complex is the
  sum of the horizontal and the vertical differential.
* `TauCeti.PrecyclicObject.bicomplexι_add_two_cyclicS_f`,
  `TauCeti.PrecyclicObject.inHochschild_toCyclic_f`, `TauCeti.PrecyclicObject.inBar_toCyclic_f`:
  the maps `S` and `I` on the entries of the bicomplex.
* `TauCeti.PrecyclicObject.bicomplexι_cyclicMap_mixedConeMap_f`: the inclusions are natural.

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
def bicomplexHorizontal : X.obj q ⟶ X.obj q :=
  if Even p then (1 - X.cyclicOperator q).asHom else (X.cyclicNorm q).asHom

/-- The vertical differential of the cyclic bicomplex from row `q + 1` to row `q` of column `p`: the
Hochschild boundary `b` if `p` is even, and `-b'` if `p` is odd. -/
def bicomplexVertical : X.obj (q + 1) ⟶ X.obj q :=
  if Even p then X.hochschildBoundary q else -X.barBoundary q

variable {p}

lemma bicomplexHorizontal_of_even (hp : Even p) :
    X.bicomplexHorizontal p q = (1 - X.cyclicOperator q).asHom :=
  ite_eq_left hp

lemma bicomplexHorizontal_of_odd (hp : Odd p) :
    X.bicomplexHorizontal p q = (X.cyclicNorm q).asHom :=
  ite_eq_right (Nat.not_even_iff_odd.2 hp)

lemma bicomplexVertical_of_even (hp : Even p) :
    X.bicomplexVertical p q = X.hochschildBoundary q :=
  ite_eq_left hp

lemma bicomplexVertical_of_odd (hp : Odd p) :
    X.bicomplexVertical p q = -X.barBoundary q :=
  ite_eq_right (Nat.not_even_iff_odd.2 hp)

variable {X} {Y : PrecyclicObject C} (f : X ⟶ Y)

/-- Morphisms of precyclic objects commute with the horizontal differentials of the cyclic
bicomplexes. -/
@[reassoc]
lemma bicomplexHorizontal_naturality (p q : ℕ) :
    X.bicomplexHorizontal p q ≫ f.app q = f.app q ≫ Y.bicomplexHorizontal p q := by
  rcases p.even_or_odd with hp | hp
  · simp only [bicomplexHorizontal_of_even _ _ hp, Hom.comm_one_sub_cyclicOperator]
  · simp only [bicomplexHorizontal_of_odd _ _ hp, Hom.comm_cyclicNorm]

/-- Morphisms of precyclic objects commute with the vertical differentials of the cyclic
bicomplexes. -/
@[reassoc]
lemma bicomplexVertical_naturality (p q : ℕ) :
    X.bicomplexVertical p q ≫ f.app q = f.app (q + 1) ≫ Y.bicomplexVertical p q := by
  rcases p.even_or_odd with hp | hp
  · simp only [bicomplexVertical_of_even _ _ hp, Hom.comm_hochschildBoundary]
  · simp only [bicomplexVertical_of_odd _ _ hp, Preadditive.neg_comp, Preadditive.comp_neg,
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

@[reassoc]
private lemma inBar_zero_B (k : ℤ) : X.inBar 0 ≫ X.mixedCone.B 1 k = 0 :=
  X.inBar_B 0 k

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

private lemma inHochschild_mixedConeDesc (q : ℕ) :
    X.inHochschild q ≫ X.mixedConeDesc φ q = φ q := by
  cases q with
  | zero => exact X.inHochschild_zero_mixedConeXZeroIso_hom_assoc _
  | succ q => exact (X.inHochschild_mixedConeXSuccIso_hom_assoc q _).trans (biprod.inl_desc _ _)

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
noncomputable def bicomplexι (p q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.obj q ⟶ X.mixedCone.cyclic.X n :=
  if hp : Even p then
    X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq (by have := Nat.even_iff.1 hp; omega)).hom ≫
      X.mixedCone.cyclicι n (p / 2)
  else
    X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq (by have := Nat.not_even_iff.1 hp; omega)).hom ≫
      X.mixedCone.cyclicι n (p / 2)

/-- The entries of the even columns are the summands `X_q` of the terms of degree `q` of the mixed
cone. -/
lemma bicomplexι_two_mul (i q : ℕ) (n : ℤ) (h : ((2 * i : ℕ) + q : ℤ) = n) :
    X.bicomplexι (2 * i) q n h =
      X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫
        X.mixedCone.cyclicι n i := by
  have key (j : ℕ) (hj : j = i) (hk : (q : ℤ) = n - 2 * j) :
      X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq hk).hom ≫ X.mixedCone.cyclicι n j =
        X.inHochschild q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫
          X.mixedCone.cyclicι n i := by
    subst hj
    rfl
  rw [bicomplexι, dite_eq_left (even_two_mul i)]
  exact key _ (by omega) _

/-- The entries of the odd columns are the summands `X_q` of the terms of degree `q + 1` of the
mixed cone. -/
lemma bicomplexι_two_mul_add_one (i q : ℕ) (n : ℤ) (h : ((2 * i + 1 : ℕ) + q : ℤ) = n) :
    X.bicomplexι (2 * i + 1) q n h =
      X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫ X.mixedCone.cyclicι n i := by
  have key (j : ℕ) (hj : j = i) (hk : (q + 1 : ℤ) = n - 2 * j) :
      X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq hk).hom ≫ X.mixedCone.cyclicι n j =
        X.inBar q ≫ (X.mixedCone.complex.XIsoOfEq (by omega)).hom ≫ X.mixedCone.cyclicι n i := by
    subst hj
    rfl
  rw [bicomplexι, dite_eq_right (by simp)]
  exact key _ (by omega) _

variable {X} in
/-- Morphisms out of a term of the cyclic complex of the mixed cone agree if they agree on the
entries of the cyclic bicomplex. -/
lemma cyclic_mixedCone_hom_ext {n : ℤ} {Z : C} {f g : X.mixedCone.cyclic.X n ⟶ Z}
    (h : ∀ (p q : ℕ) (hpq : (p + q : ℤ) = n),
      X.bicomplexι p q n hpq ≫ f = X.bicomplexι p q n hpq ≫ g) : f = g := by
  refine X.mixedCone.cyclic_hom_ext fun i ↦ ?_
  obtain ⟨k, hk⟩ | hi := (le_or_gt 0 (n - 2 * i)).imp_left Int.eq_ofNat_of_zero_le
  · have he := h (2 * i) k (by omega)
    rw [bicomplexι_two_mul] at he
    rw [← cancel_epi (X.mixedCone.complex.XIsoOfEq hk.symm).hom]
    obtain _ | k := k
    · exact X.mixedCone_X_zero_hom_ext (by simpa using he)
    · have ho := h (2 * i + 1) k (by omega)
      rw [bicomplexι_two_mul_add_one] at ho
      exact X.mixedCone_X_succ_hom_ext k (by simpa using he) (by simpa using ho)
  · exact (X.isZero_mixedCone_X hi).eq_of_src _ _

/-! ### The differential -/


/-- On the entry in column `0` and row `q + 1` of the cyclic bicomplex, the differential of the
cyclic complex is the vertical differential `b`. -/
@[reassoc]
lemma bicomplexι_zero_succ_d (q : ℕ) (n m : ℤ) (h : ((0 : ℕ) + (q + 1 : ℕ) : ℤ) = n)
    (h' : ((0 : ℕ) + q : ℤ) = m) :
    X.bicomplexι 0 (q + 1) n h ≫ X.mixedCone.cyclic.d n m =
      X.bicomplexVertical 0 q ≫ X.bicomplexι 0 q m h' := by
  have h₁ : X.bicomplexι 0 (q + 1) n h = _ := X.bicomplexι_two_mul 0 (q + 1) n h
  have h₂ : X.bicomplexι 0 q m h' = _ := X.bicomplexι_two_mul 0 q m h'
  rw [h₁, h₂, bicomplexVertical_of_even _ _ Even.zero]
  simpa using X.inHochschild_d_of_eq_assoc q (k := m - 2 * (0 : ℕ)) (by omega)
    (X.mixedCone.cyclicι m 0)

/-- On the entry in column `p + 1` and row `0` of the cyclic bicomplex, the differential of the
cyclic complex is the horizontal differential. -/
@[reassoc]
lemma bicomplexι_succ_zero_d (p : ℕ) (n m : ℤ) (h : ((p + 1 : ℕ) + (0 : ℕ) : ℤ) = n)
    (h' : (p + (0 : ℕ) : ℤ) = m) :
    X.bicomplexι (p + 1) 0 n h ≫ X.mixedCone.cyclic.d n m =
      X.bicomplexHorizontal p 0 ≫ X.bicomplexι p 0 m h' := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [bicomplexHorizontal_of_even _ _ (even_two_mul i), bicomplexι_two_mul,
      bicomplexι_two_mul_add_one]
    have hd := X.inBar_zero_d_of_eq_assoc (k := m - 2 * i) (by omega) (X.mixedCone.cyclicι m i)
    obtain _ | i := i
    · simpa using hd
    · simpa [inBar_zero_B_assoc] using hd
  · rw [bicomplexHorizontal_of_odd _ _ (odd_two_mul_add_one i), bicomplexι_two_mul_add_one]
    have h₁ : X.bicomplexι (2 * i + 1 + 1) 0 n h = _ := X.bicomplexι_two_mul (i + 1) 0 n h
    have hz : IsZero (X.mixedCone.complex.X (m - 2 * (i + 1))) := X.isZero_mixedCone_X (by omega)
    have hB := X.inHochschild_B_of_eq_assoc 0 (k := m - 2 * i) (by omega)
      (X.mixedCone.cyclicι m i)
    simpa [h₁, hz.eq_zero_of_tgt (X.mixedCone.complex.d _ _)] using hB

/-- On the entry in column `p + 1` and row `q + 1` of the cyclic bicomplex, the differential of the
cyclic complex is the sum of the horizontal and the vertical differential. -/
@[reassoc]
lemma bicomplexι_succ_succ_d (p q : ℕ) (n m : ℤ) (h : ((p + 1 : ℕ) + (q + 1 : ℕ) : ℤ) = n)
    (h₁ : (p + (q + 1 : ℕ) : ℤ) = m) (h₂ : ((p + 1 : ℕ) + q : ℤ) = m) :
    X.bicomplexι (p + 1) (q + 1) n h ≫ X.mixedCone.cyclic.d n m =
      X.bicomplexHorizontal p (q + 1) ≫ X.bicomplexι p (q + 1) m h₁ +
        X.bicomplexVertical (p + 1) q ≫ X.bicomplexι (p + 1) q m h₂ := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [bicomplexHorizontal_of_even _ _ (even_two_mul i),
      bicomplexVertical_of_odd _ _ (odd_two_mul_add_one i), bicomplexι_two_mul,
      bicomplexι_two_mul_add_one, bicomplexι_two_mul_add_one]
    have hd := X.inBar_succ_d_of_eq_assoc q (k := m - 2 * i) (by omega) (X.mixedCone.cyclicι m i)
    obtain _ | i := i
    · simpa [Preadditive.sub_comp, sub_eq_add_neg] using hd
    · simpa [Preadditive.sub_comp, sub_eq_add_neg, inBar_succ_B_assoc] using hd
  · have hp : Even (2 * i + 1 + 1) := even_two_mul (i + 1)
    rw [bicomplexHorizontal_of_odd _ _ (odd_two_mul_add_one i), bicomplexVertical_of_even _ _ hp,
      bicomplexι_two_mul_add_one]
    have h₁ : X.bicomplexι (2 * i + 1 + 1) (q + 1) n h = _ :=
      X.bicomplexι_two_mul (i + 1) (q + 1) n h
    have h₂ : X.bicomplexι (2 * i + 1 + 1) q m h₂ = _ := X.bicomplexι_two_mul (i + 1) q m h₂
    have hB := X.inHochschild_B_of_eq_assoc (q + 1) (k := m - 2 * i) (by omega)
      (X.mixedCone.cyclicι m i)
    have hd := X.inHochschild_d_of_eq_assoc q (k := m - 2 * (i + 1 : ℕ)) (by omega)
      (X.mixedCone.cyclicι m (i + 1))
    rw [h₁, h₂, ← hB, ← hd]
    simp [add_comm]

/-! ### Morphisms out of the cyclic complex -/

variable {Z : C} (φ : ∀ q, X.obj q ⟶ Z)

/-- The morphism out of the term of degree `n` of the cyclic complex of the mixed cone which is
`φ q` on the entry in column `p` and row `q` of the cyclic bicomplex, whenever `p + q = n`. -/
noncomputable def bicomplexDesc (n : ℤ) : X.mixedCone.cyclic.X n ⟶ Z :=
  X.mixedCone.cyclicDesc n fun i ↦ X.mixedConeDesc φ (n - 2 * i)

/-- On an entry in row `q` of the cyclic bicomplex, `bicomplexDesc φ` is `φ q`. -/
@[reassoc (attr := simp)]
lemma bicomplexι_bicomplexDesc (p q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.bicomplexι p q n h ≫ X.bicomplexDesc φ n = φ q := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [bicomplexι_two_mul, bicomplexDesc, Category.assoc, Category.assoc,
      MixedComplex.cyclicι_cyclicDesc, XIsoOfEq_hom_mixedConeDesc, inHochschild_mixedConeDesc]
  · rw [bicomplexι_two_mul_add_one, bicomplexDesc, Category.assoc, Category.assoc,
      MixedComplex.cyclicι_cyclicDesc, XIsoOfEq_hom_mixedConeDesc, inBar_mixedConeDesc]

variable {X} in
/-- The map of cyclic complexes induced by a morphism `f` of precyclic objects applies `f` to each
entry of the cyclic bicomplex. -/
@[reassoc (attr := simp)]
lemma bicomplexι_cyclicMap_mixedConeMap_f {Y : PrecyclicObject C} (f : X ⟶ Y) (p q : ℕ) (n : ℤ)
    (h : (p + q : ℤ) = n) :
    X.bicomplexι p q n h ≫ (MixedComplex.cyclicMap (mixedConeMap f)).f n =
      f.app q ≫ Y.bicomplexι p q n h := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · simp [bicomplexι_two_mul, ← HomologicalComplex.XIsoOfEq_hom_naturality_assoc]
  · simp [bicomplexι_two_mul_add_one, ← HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

/-! ### The maps `S` and `I` of Connes' sequence -/

/-- The map `S` of Connes' sequence moves the entry in column `p + 2` of the cyclic bicomplex to
column `p`. -/
@[reassoc (attr := simp)]
lemma bicomplexι_add_two_cyclicS_f (p q : ℕ) (n : ℤ) (h : ((p + 2 : ℕ) + q : ℤ) = n) :
    X.bicomplexι (p + 2) q n h ≫ X.mixedCone.cyclicS.f n =
      X.bicomplexι p q (n - 2) (by omega) := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · have h₁ : X.bicomplexι (2 * i + 2) q n h = _ := X.bicomplexι_two_mul (i + 1) q n h
    rw [h₁, bicomplexι_two_mul]
    simp
  · have h₁ : X.bicomplexι (2 * i + 1 + 2) q n h = _ := X.bicomplexι_two_mul_add_one (i + 1) q n h
    rw [h₁, bicomplexι_two_mul_add_one]
    simp

/-- The map `S` of Connes' sequence vanishes on the first two columns of the cyclic bicomplex. -/
@[reassoc]
lemma bicomplexι_cyclicS_f_of_lt_two {p : ℕ} (hp : p < 2) (q : ℕ) (n : ℤ) (h : (p + q : ℤ) = n) :
    X.bicomplexι p q n h ≫ X.mixedCone.cyclicS.f n = 0 := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd' <;> obtain rfl : i = 0 := by omega
  · rw [bicomplexι_two_mul]
    simp
  · rw [bicomplexι_two_mul_add_one]
    simp

/-- The map `I` of Connes' sequence includes the summand `X_n` of the term of degree `n` of the
mixed cone as column `0` of the cyclic bicomplex. -/
@[reassoc]
lemma inHochschild_toCyclic_f (n : ℕ) :
    X.inHochschild n ≫ X.mixedCone.toCyclic.f n = X.bicomplexι 0 n n (by simp) := by
  have h : X.bicomplexι 0 n n (by simp) = _ := X.bicomplexι_two_mul 0 n n (by simp)
  rw [h, MixedComplex.toCyclic_f]

/-- The map `I` of Connes' sequence includes the summand `X_n` of the term of degree `n + 1` of the
mixed cone as column `1` of the cyclic bicomplex. -/
@[reassoc]
lemma inBar_toCyclic_f (n : ℕ) :
    X.inBar n ≫ X.mixedCone.toCyclic.f (n + 1) = X.bicomplexι 1 n (n + 1) (by simp; ring) := by
  have h : X.bicomplexι 1 n (n + 1) (by simp; ring) = _ :=
    X.bicomplexι_two_mul_add_one 0 n (n + 1) (by simp; ring)
  rw [h, MixedComplex.toCyclic_f]

/-- The projection of `CC` to its first two columns is the inclusion of `X_n` in the mixed cone on
column `0`. -/
@[reassoc (attr := simp)]
lemma bicomplexι_zero_cyclicπZero (n : ℕ) :
    X.bicomplexι 0 n n (by simp) ≫ X.mixedCone.cyclicπZero n = X.inHochschild n := by
  rw [← inHochschild_toCyclic_f, Category.assoc, MixedComplex.toCyclic_f_cyclicπZero,
    Category.comp_id]

/-- The projection of `CC` to its first two columns is the inclusion of `X_n` in the mixed cone on
column `1`. -/
@[reassoc (attr := simp)]
lemma bicomplexι_one_cyclicπZero (n : ℕ) :
    X.bicomplexι 1 n (n + 1) (by simp; ring) ≫ X.mixedCone.cyclicπZero (n + 1) = X.inBar n := by
  rw [← inBar_toCyclic_f, Category.assoc, MixedComplex.toCyclic_f_cyclicπZero]
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  exact Category.comp_id _

/-- The projection of `CC` to its first two columns vanishes on the other columns. -/
@[reassoc (attr := simp)]
lemma bicomplexι_add_two_cyclicπZero (p q : ℕ) (n : ℤ) (h : ((p + 2 : ℕ) + q : ℤ) = n) :
    X.bicomplexι (p + 2) q n h ≫ X.mixedCone.cyclicπZero n = 0 := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · have h₁ : X.bicomplexι (2 * i + 2) q n h = _ := X.bicomplexι_two_mul (i + 1) q n h
    rw [h₁]
    simp
  · have h₁ : X.bicomplexι (2 * i + 1 + 2) q n h = _ := X.bicomplexι_two_mul_add_one (i + 1) q n h
    rw [h₁]
    simp

end PrecyclicObject

end TauCeti
