/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import TauCeti.AlgebraicTopology.CyclicObject.Basic
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Ring.GeomSum

/-!
# Precyclic objects and their operators

A precyclic object is a cyclic object without degeneracies: objects `X_n` with faces
`δᵢ : X_{n+1} ⟶ X_n` and rotations `t_n : X_n ⟶ X_n` satisfying the cyclic identities. The tensor
powers of an algebra without unit form a precyclic module, and an algebra map which does not
preserve units, such as a corner inclusion `A → M_r(A)`, still induces a map of precyclic modules.

In a preadditive category, put `T = (-1)ⁿ t_n` and `N = 1 + T + ⋯ + Tⁿ` in degree `n`, and let `b`
be the alternating sum of all the faces and `b'` that of all the faces but the last. Then
`b² = b'² = 0`, and, with composition of operators written from right to left,

```text
b (1 - T) = (1 - T) b',    b' N = N b,    N (1 - T) = (1 - T) N = 0.
```

So `1 - T : (X, b') ⟶ (X, b)` and `N : (X, b) ⟶ (X, b')` are chain maps with zero composites. For
a cyclic object the extra degeneracy `s = t_{n+1} s_n` satisfies `b' s + s b' = 1`, so the complex
`(X, b')` is contractible.

These are the chain-level identities for arbitrary precyclic objects; for cochains on an algebra
see `TauCeti.cyclicOperator`, `TauCeti.cyclicNorm` and `TauCeti.barCoboundary`.

## Main definitions

* `TauCeti.PrecyclicObject`: precyclic objects, with their category structure.
* `TauCeti.CyclicObject.toPrecyclic`, `TauCeti.CyclicObject.toPrecyclicFunctor`: the precyclic
  object underlying a cyclic object, and the forgetful functor.
* `TauCeti.PrecyclicObject.cyclicOperator`, `TauCeti.PrecyclicObject.cyclicNorm`: the signed
  operator `T` and the norm `N`.
* `TauCeti.PrecyclicObject.hochschildComplex`, `TauCeti.PrecyclicObject.barComplex`: the chain
  complexes `(X, b)` and `(X, b')`.
* `TauCeti.PrecyclicObject.oneSubCyclicOperatorHom`, `TauCeti.PrecyclicObject.cyclicNormHom`: the
  chain maps `1 - T` and `N`.
* `TauCeti.CyclicObject.hochschildComplexIso`: for a cyclic object, `(X, b)` is the alternating face
  map complex of the underlying simplicial object.
* `TauCeti.CyclicObject.barContraction`: the contraction of `(X, b')` for a cyclic object `X`.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.1, 2.1.
* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), 223-273, §2.1.
-/

public section

open CategoryTheory Simplicial

universe v u

namespace TauCeti

/-- A precyclic object: a family of objects with faces and with cyclic operators, satisfying the
identities of a cyclic object that do not involve degeneracies. The convention is that of
`TauCeti.CyclicObject`. -/
structure PrecyclicObject (C : Type u) [Category.{v} C] where
  /-- The object in degree `n`. -/
  obj : ℕ → C
  /-- The `i`-th face. -/
  δ {n : ℕ} (i : Fin (n + 2)) : obj (n + 1) ⟶ obj n
  /-- The cyclic operator in degree `n`. -/
  t (n : ℕ) : End (obj n)
  /-- The simplicial identity between faces. -/
  δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) : δ j.succ ≫ δ i = δ i.castSucc ≫ δ j
  /-- In degree `n`, the `(n + 1)`-st power of the cyclic operator is the identity. -/
  t_pow (n : ℕ) : t n ^ (n + 1) = 1
  /-- Rotating before taking face `0` gives the last face. -/
  t_comp_δ_zero (n : ℕ) : (t (n + 1)).asHom ≫ δ 0 = δ (Fin.last (n + 1))
  /-- Taking a nonzero face after rotating lowers the face index and rotates the result. -/
  t_comp_δ_succ {n : ℕ} (i : Fin (n + 1)) :
    (t (n + 1)).asHom ≫ δ i.succ = δ i.castSucc ≫ (t n).asHom

namespace PrecyclicObject

section Category

variable {C : Type u} [Category.{v} C]

/-- A morphism of precyclic objects: morphisms in every degree commuting with the faces and with
the cyclic operators. -/
@[ext]
structure Hom (X Y : PrecyclicObject C) where
  /-- The component in degree `n`. -/
  app (n : ℕ) : X.obj n ⟶ Y.obj n
  comm_δ {n : ℕ} (i : Fin (n + 2)) : X.δ i ≫ app n = app (n + 1) ≫ Y.δ i := by cat_disch
  comm_t (n : ℕ) : (X.t n).asHom ≫ app n = app n ≫ (Y.t n).asHom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_δ Hom.comm_t

instance : Category (PrecyclicObject C) where
  Hom := Hom
  id X := { app n := 𝟙 (X.obj n) }
  comp f g := { app n := f.app n ≫ g.app n }

/-- Morphisms of precyclic objects are equal if their components are. -/
@[ext]
lemma hom_ext {X Y : PrecyclicObject C} {f g : X ⟶ Y} (h : ∀ n, f.app n = g.app n) : f = g :=
  Hom.ext (funext h)

@[simp]
lemma id_app (X : PrecyclicObject C) (n : ℕ) : Hom.app (𝟙 X) n = 𝟙 (X.obj n) := (rfl)

@[simp, reassoc]
lemma comp_app {X Y Z : PrecyclicObject C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := (rfl)

/-- An isomorphism of precyclic objects from isomorphisms in every degree commuting with the faces
and with the cyclic operators. -/
def isoMk {X Y : PrecyclicObject C} (e : ∀ n, X.obj n ≅ Y.obj n)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), X.δ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.δ i)
    (ht : ∀ n, (X.t n).asHom ≫ (e n).hom = (e n).hom ≫ (Y.t n).asHom) : X ≅ Y where
  hom := { app n := (e n).hom, comm_δ := hδ _, comm_t := ht }
  inv :=
    { app n := (e n).inv
      comm_δ i := by rw [Iso.eq_inv_comp, ← reassoc_of% hδ, Iso.hom_inv_id, Category.comp_id]
      comm_t n := by rw [Iso.eq_inv_comp, ← reassoc_of% ht, Iso.hom_inv_id, Category.comp_id] }

@[simp]
lemma isoMk_hom_app {X Y : PrecyclicObject C} (e : ∀ n, X.obj n ≅ Y.obj n)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), X.δ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.δ i)
    (ht : ∀ n, (X.t n).asHom ≫ (e n).hom = (e n).hom ≫ (Y.t n).asHom) (n : ℕ) :
    (isoMk e hδ ht).hom.app n = (e n).hom :=
  (rfl)

@[simp]
lemma isoMk_inv_app {X Y : PrecyclicObject C} (e : ∀ n, X.obj n ≅ Y.obj n)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)), X.δ i ≫ (e n).hom = (e (n + 1)).hom ≫ Y.δ i)
    (ht : ∀ n, (X.t n).asHom ≫ (e n).hom = (e n).hom ≫ (Y.t n).asHom) (n : ℕ) :
    (isoMk e hδ ht).inv.app n = (e n).inv :=
  (rfl)

end Category

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] (X : PrecyclicObject C) (n : ℕ)

/-! ### The signed cyclic operator and the norm -/

/-- The signed cyclic operator `T = (-1)ⁿ t_n` in degree `n`. -/
def cyclicOperator : End (X.obj n) := (-1 : ℤ) ^ n • X.t n

/-- The signed cyclic operator is `(-1)ⁿ` times the cyclic operator, as a morphism. -/
lemma cyclicOperator_asHom : (X.cyclicOperator n).asHom = (-1 : ℤ) ^ n • (X.t n).asHom := by
  rcases Nat.even_or_odd n with h | h <;> simp [cyclicOperator, h.neg_one_pow]

/-- The powers of the signed cyclic operator are those of the cyclic operator, up to sign. -/
lemma cyclicOperator_pow_asHom (j : ℕ) :
    (X.cyclicOperator n ^ j).asHom = (-1 : ℤ) ^ (n * j) • (X.t n ^ j).asHom := by
  rw [cyclicOperator, smul_pow, ← pow_mul]
  rcases Nat.even_or_odd (n * j) with h | h <;> simp [h.neg_one_pow]

/-- In degree `n`, the signed cyclic operator has order dividing `n + 1`. -/
@[simp]
lemma cyclicOperator_pow_eq_one : X.cyclicOperator n ^ (n + 1) = 1 := by
  rw [cyclicOperator, smul_pow, X.t_pow, ← pow_mul, (Nat.even_mul_succ_self n).neg_one_pow,
    one_smul]

/-- The cyclic norm `N = 1 + T + ⋯ + Tⁿ` in degree `n`. -/
def cyclicNorm : End (X.obj n) := ∑ i ∈ Finset.range (n + 1), X.cyclicOperator n ^ i

/-- The cyclic norm is the sum of the powers `Tⁱ`, `i ≤ n`. -/
lemma cyclicNorm_def : X.cyclicNorm n = ∑ i ∈ Finset.range (n + 1), X.cyclicOperator n ^ i :=
  (rfl)

/-- `N (1 - T) = 0`. -/
@[simp]
lemma cyclicNorm_mul_one_sub_cyclicOperator :
    X.cyclicNorm n * (1 - X.cyclicOperator n) = 0 := by
  rw [cyclicNorm, geom_sum_mul_neg, cyclicOperator_pow_eq_one, sub_self]

/-- `(1 - T) N = 0`. -/
@[simp]
lemma one_sub_cyclicOperator_mul_cyclicNorm :
    (1 - X.cyclicOperator n) * X.cyclicNorm n = 0 := by
  rw [cyclicNorm, mul_neg_geom_sum, cyclicOperator_pow_eq_one, sub_self]

/-- The cyclic norm absorbs the powers of the signed cyclic operator on the left: `Tᵏ N = N`. -/
@[simp]
lemma cyclicOperator_pow_mul_cyclicNorm (k : ℕ) :
    X.cyclicOperator n ^ k * X.cyclicNorm n = X.cyclicNorm n := by
  rw [cyclicNorm]
  exact pow_mul_geom_sum_of_pow_eq_one (X.cyclicOperator_pow_eq_one n) k

/-- The cyclic norm absorbs the powers of the signed cyclic operator on the right: `N Tᵏ = N`. -/
@[simp]
lemma cyclicNorm_mul_cyclicOperator_pow (k : ℕ) :
    X.cyclicNorm n * X.cyclicOperator n ^ k = X.cyclicNorm n := by
  rw [cyclicNorm]
  exact geom_sum_mul_pow_of_pow_eq_one (X.cyclicOperator_pow_eq_one n) k

/-- `T N = N`. -/
@[simp]
lemma cyclicOperator_mul_cyclicNorm :
    X.cyclicOperator n * X.cyclicNorm n = X.cyclicNorm n := by
  simpa only [pow_one] using X.cyclicOperator_pow_mul_cyclicNorm n 1

/-- `N T = N`. -/
@[simp]
lemma cyclicNorm_mul_cyclicOperator :
    X.cyclicNorm n * X.cyclicOperator n = X.cyclicNorm n := by
  simpa only [pow_one] using X.cyclicNorm_mul_cyclicOperator_pow n 1

/-- The zeroth face after the signed rotation is the last face, up to sign. -/
@[reassoc]
lemma cyclicOperator_comp_δ_zero :
    (X.cyclicOperator (n + 1)).asHom ≫ X.δ 0 = (-1 : ℤ) ^ (n + 1) • X.δ (Fin.last (n + 1)) := by
  rw [cyclicOperator_asHom, Preadditive.zsmul_comp, X.t_comp_δ_zero]

variable {n} in
/-- A nonzero face after the signed rotation is minus the signed rotation of the previous face. -/
@[reassoc]
lemma cyclicOperator_comp_δ_succ (i : Fin (n + 1)) :
    (X.cyclicOperator (n + 1)).asHom ≫ X.δ i.succ =
      -(X.δ i.castSucc ≫ (X.cyclicOperator n).asHom) := by
  rw [cyclicOperator_asHom, cyclicOperator_asHom, Preadditive.zsmul_comp, X.t_comp_δ_succ,
    Preadditive.comp_zsmul, pow_succ, mul_neg_one, neg_smul]

variable {n} in
/-- The `i`-th face after `i` signed rotations is `(-1)ⁱ` times the zeroth face followed by `i`
signed rotations. -/
lemma cyclicOperator_pow_comp_δ (i : Fin (n + 2)) :
    (X.cyclicOperator (n + 1) ^ (i : ℕ)).asHom ≫ X.δ i =
      (-1 : ℤ) ^ (i : ℕ) • X.δ 0 ≫ (X.cyclicOperator n ^ (i : ℕ)).asHom := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ', End.mul_asHom, Category.assoc, cyclicOperator_comp_δ_succ,
      Preadditive.comp_neg, reassoc_of% ih, pow_succ' (X.cyclicOperator n), End.mul_asHom,
      Preadditive.zsmul_comp, Category.assoc, pow_succ, mul_neg_one, neg_smul]

variable {n} in
/-- The signed `i`-th face after `i` signed rotations is the zeroth face followed by `i` signed
rotations. -/
private lemma cyclicOperator_pow_comp_signed_δ (i : Fin (n + 2)) :
    (X.cyclicOperator (n + 1) ^ (i : ℕ)).asHom ≫ ((-1 : ℤ) ^ (i : ℕ) • X.δ i) =
      X.δ 0 ≫ (X.cyclicOperator n ^ (i : ℕ)).asHom := by
  rw [Preadditive.comp_zsmul, cyclicOperator_pow_comp_δ, smul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

/-! ### The two boundaries -/

/-- The Hochschild boundary `b`, the alternating sum of all the faces. -/
def hochschildBoundary : X.obj (n + 1) ⟶ X.obj n := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i

/-- The bar boundary `b'`, the alternating sum of all the faces but the last. -/
def barBoundary : X.obj (n + 1) ⟶ X.obj n :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • X.δ i.castSucc

/-- Defining formula for the Hochschild boundary. -/
lemma hochschildBoundary_def :
    X.hochschildBoundary n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i := (rfl)

/-- Defining formula for the bar boundary. -/
lemma barBoundary_def :
    X.barBoundary n = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • X.δ i.castSucc := (rfl)

/-- The Hochschild boundary is the bar boundary plus the signed last face. -/
lemma hochschildBoundary_eq_barBoundary_add :
    X.hochschildBoundary n = X.barBoundary n + (-1 : ℤ) ^ (n + 1) • X.δ (Fin.last (n + 1)) := by
  simp [hochschildBoundary, barBoundary, Fin.sum_univ_castSucc (n := n + 1)]

/-- `b² = 0`. -/
@[reassoc (attr := simp)]
lemma hochschildBoundary_comp_hochschildBoundary :
    X.hochschildBoundary (n + 1) ≫ X.hochschildBoundary n = 0 := by
  simp only [hochschildBoundary, Preadditive.sum_comp, Preadditive.zsmul_comp]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero (fun i j ↦ X.δ i ≫ X.δ j)
    fun i j hij ↦ X.δ_comp_δ hij

/-- `b'² = 0`. -/
@[reassoc (attr := simp)]
lemma barBoundary_comp_barBoundary : X.barBoundary (n + 1) ≫ X.barBoundary n = 0 := by
  simp only [barBoundary, Preadditive.sum_comp, Preadditive.zsmul_comp]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
  exact sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ X.δ i.castSucc ≫ X.δ j.castSucc)
    fun i j hij ↦ X.δ_comp_δ (Fin.castSucc_le_castSucc_iff.2 hij)

/-- `b (1 - T) = (1 - T) b'`. -/
@[reassoc]
lemma one_sub_cyclicOperator_comp_hochschildBoundary :
    (1 - X.cyclicOperator (n + 1)).asHom ≫ X.hochschildBoundary n =
      X.barBoundary n ≫ (1 - X.cyclicOperator n).asHom := by
  have h : (X.cyclicOperator (n + 1)).asHom ≫ X.hochschildBoundary n =
      (-1 : ℤ) ^ (n + 1) • X.δ (Fin.last (n + 1)) +
        X.barBoundary n ≫ (X.cyclicOperator n).asHom := by
    rw [hochschildBoundary, Fin.sum_univ_succ, Preadditive.comp_add, Preadditive.comp_sum,
      barBoundary, Preadditive.sum_comp]
    simp [cyclicOperator_comp_δ_zero, cyclicOperator_comp_δ_succ, pow_succ]
  simp only [End.sub_asHom, End.one_asHom, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, h]
  rw [hochschildBoundary_eq_barBoundary_add]
  abel

/-- `b' N = N d₀ N`: after the norm, every face becomes the zeroth one. -/
private lemma cyclicNorm_comp_barBoundary_eq :
    (X.cyclicNorm (n + 1)).asHom ≫ X.barBoundary n =
      (X.cyclicNorm (n + 1)).asHom ≫ X.δ 0 ≫ (X.cyclicNorm n).asHom := by
  have h (i : Fin (n + 1)) :
      (X.cyclicNorm (n + 1)).asHom ≫ ((-1 : ℤ) ^ (i : ℕ) • X.δ i.castSucc) =
        (X.cyclicNorm (n + 1)).asHom ≫ X.δ 0 ≫ (X.cyclicOperator n ^ (i : ℕ)).asHom := by
    conv_lhs => rw [← X.cyclicOperator_pow_mul_cyclicNorm (n + 1) i, End.mul_asHom]
    rw [Category.assoc, ← Fin.val_castSucc i, cyclicOperator_pow_comp_signed_δ]
  rw [barBoundary, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ ↦ h i, cyclicNorm_def _ n,
    End.sum_asHom, Preadditive.comp_sum, Preadditive.comp_sum,
    Fin.sum_univ_eq_sum_range fun i ↦
      (X.cyclicNorm (n + 1)).asHom ≫ X.δ 0 ≫ (X.cyclicOperator n ^ i).asHom]

/-- `N b = N d₀ N`: before the norm, every face becomes the zeroth one. -/
private lemma hochschildBoundary_comp_cyclicNorm_eq :
    X.hochschildBoundary n ≫ (X.cyclicNorm n).asHom =
      (X.cyclicNorm (n + 1)).asHom ≫ X.δ 0 ≫ (X.cyclicNorm n).asHom := by
  have h (i : Fin (n + 2)) : ((-1 : ℤ) ^ (i : ℕ) • X.δ i) ≫ (X.cyclicNorm n).asHom =
      (X.cyclicOperator (n + 1) * X.cyclicOperator (n + 1) ^ (n + 1 - i)).asHom ≫ X.δ 0 ≫
        (X.cyclicNorm n).asHom := by
    have hi : X.cyclicOperator (n + 1) ^ (i : ℕ) *
        (X.cyclicOperator (n + 1) * X.cyclicOperator (n + 1) ^ (n + 1 - i)) = 1 := by
      rw [← pow_succ', ← pow_add, ← X.cyclicOperator_pow_eq_one (n + 1)]
      congr 1
      omega
    calc
      _ = (X.cyclicOperator (n + 1) * X.cyclicOperator (n + 1) ^ (n + 1 - i)).asHom ≫
          ((X.cyclicOperator (n + 1) ^ (i : ℕ)).asHom ≫ ((-1 : ℤ) ^ (i : ℕ) • X.δ i)) ≫
            (X.cyclicNorm n).asHom := by
        rw [Category.assoc, ← Category.assoc, ← End.mul_asHom, hi, End.one_asHom,
          Category.id_comp]
      _ = _ := by
        rw [cyclicOperator_pow_comp_signed_δ, Category.assoc, ← End.mul_asHom,
          cyclicNorm_mul_cyclicOperator_pow]
  rw [hochschildBoundary, Preadditive.sum_comp, Finset.sum_congr rfl fun i _ ↦ h i,
    ← Preadditive.sum_comp, ← End.sum_asHom, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range fun i ↦ X.cyclicOperator (n + 1) ^ (n + 1 - i)]
  congr 2
  rw [← X.cyclicOperator_mul_cyclicNorm (n + 1), cyclicNorm_def]
  congr 1
  exact Finset.sum_range_reflect (fun i ↦ X.cyclicOperator (n + 1) ^ i) (n + 2)

/-- `b' N = N b`. -/
@[reassoc]
lemma cyclicNorm_comp_barBoundary :
    (X.cyclicNorm (n + 1)).asHom ≫ X.barBoundary n =
      X.hochschildBoundary n ≫ (X.cyclicNorm n).asHom :=
  (X.cyclicNorm_comp_barBoundary_eq n).trans (X.hochschildBoundary_comp_cyclicNorm_eq n).symm

/-! ### The two complexes -/

/-- The Hochschild complex `(X, b)` of a precyclic object. -/
-- The bodies of the two complexes are exposed so that their terms compute.
@[expose, implicit_reducible]
def hochschildComplex : ChainComplex C ℕ :=
  ChainComplex.of X.obj X.hochschildBoundary X.hochschildBoundary_comp_hochschildBoundary

/-- The bar complex `(X, b')` of a precyclic object. -/
@[expose, implicit_reducible]
def barComplex : ChainComplex C ℕ :=
  ChainComplex.of X.obj X.barBoundary X.barBoundary_comp_barBoundary

@[simp]
lemma hochschildComplex_X : X.hochschildComplex.X n = X.obj n := rfl

@[simp]
lemma barComplex_X : X.barComplex.X n = X.obj n := rfl

@[simp]
lemma hochschildComplex_d : X.hochschildComplex.d (n + 1) n = X.hochschildBoundary n :=
  ChainComplex.of_d ..

@[simp]
lemma barComplex_d : X.barComplex.d (n + 1) n = X.barBoundary n :=
  ChainComplex.of_d ..

/-- The chain map `1 - T` from the bar complex to the Hochschild complex. -/
def oneSubCyclicOperatorHom : X.barComplex ⟶ X.hochschildComplex where
  f n := (1 - X.cyclicOperator n).asHom
  comm' := by
    rintro _ n rfl
    simpa using X.one_sub_cyclicOperator_comp_hochschildBoundary n

/-- The chain map `N` from the Hochschild complex to the bar complex. -/
def cyclicNormHom : X.hochschildComplex ⟶ X.barComplex where
  f n := (X.cyclicNorm n).asHom
  comm' := by
    rintro _ n rfl
    simpa using X.cyclicNorm_comp_barBoundary n

@[simp]
lemma oneSubCyclicOperatorHom_f :
    X.oneSubCyclicOperatorHom.f n = (1 - X.cyclicOperator n).asHom := (rfl)

@[simp]
lemma cyclicNormHom_f : X.cyclicNormHom.f n = (X.cyclicNorm n).asHom := (rfl)

/-- `N (1 - T) = 0`, as chain maps. -/
@[reassoc (attr := simp)]
lemma oneSubCyclicOperatorHom_comp_cyclicNormHom :
    X.oneSubCyclicOperatorHom ≫ X.cyclicNormHom = 0 := by
  ext n
  rw [HomologicalComplex.comp_f, oneSubCyclicOperatorHom_f, cyclicNormHom_f, ← End.mul_asHom,
    cyclicNorm_mul_one_sub_cyclicOperator, End.zero_asHom, HomologicalComplex.zero_f]

/-- `(1 - T) N = 0`, as chain maps. -/
@[reassoc (attr := simp)]
lemma cyclicNormHom_comp_oneSubCyclicOperatorHom :
    X.cyclicNormHom ≫ X.oneSubCyclicOperatorHom = 0 := by
  ext n
  rw [HomologicalComplex.comp_f, oneSubCyclicOperatorHom_f, cyclicNormHom_f, ← End.mul_asHom,
    one_sub_cyclicOperator_mul_cyclicNorm, End.zero_asHom, HomologicalComplex.zero_f]

/-! ### Functoriality -/

variable {X} {Y Z : PrecyclicObject C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Morphisms of precyclic objects commute with the signed cyclic operators. -/
@[reassoc (attr := simp)]
lemma Hom.comm_cyclicOperator :
    (X.cyclicOperator n).asHom ≫ f.app n = f.app n ≫ (Y.cyclicOperator n).asHom := by
  simp [cyclicOperator_asHom]

/-- Morphisms of precyclic objects commute with `1 - T`. -/
@[reassoc]
lemma Hom.comm_one_sub_cyclicOperator :
    (1 - X.cyclicOperator n).asHom ≫ f.app n = f.app n ≫ (1 - Y.cyclicOperator n).asHom := by
  simp only [End.sub_asHom, End.one_asHom, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Hom.comm_cyclicOperator]

/-- Morphisms of precyclic objects commute with the cyclic norms. -/
@[reassoc (attr := simp)]
lemma Hom.comm_cyclicNorm :
    (X.cyclicNorm n).asHom ≫ f.app n = f.app n ≫ (Y.cyclicNorm n).asHom := by
  have h (i : ℕ) : (X.cyclicOperator n ^ i).asHom ≫ f.app n =
      f.app n ≫ (Y.cyclicOperator n ^ i).asHom := by
    induction i with
    | zero => simp
    | succ i ih => simp [pow_succ, ih]
  simp [cyclicNorm, Preadditive.sum_comp, Preadditive.comp_sum, h]

/-- Morphisms of precyclic objects commute with the Hochschild boundaries. -/
@[reassoc (attr := simp)]
lemma Hom.comm_hochschildBoundary :
    X.hochschildBoundary n ≫ f.app n = f.app (n + 1) ≫ Y.hochschildBoundary n := by
  simp [hochschildBoundary, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Morphisms of precyclic objects commute with the bar boundaries. -/
@[reassoc (attr := simp)]
lemma Hom.comm_barBoundary :
    X.barBoundary n ≫ f.app n = f.app (n + 1) ≫ Y.barBoundary n := by
  simp [barBoundary, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The map of Hochschild complexes induced by a morphism of precyclic objects. -/
def hochschildComplexMap : X.hochschildComplex ⟶ Y.hochschildComplex where
  f n := f.app n
  comm' := by rintro _ n rfl; simp

/-- The map of bar complexes induced by a morphism of precyclic objects. -/
def barComplexMap : X.barComplex ⟶ Y.barComplex where
  f n := f.app n
  comm' := by rintro _ n rfl; simp

@[simp]
lemma hochschildComplexMap_f : (hochschildComplexMap f).f n = f.app n := (rfl)

@[simp]
lemma barComplexMap_f : (barComplexMap f).f n = f.app n := (rfl)

@[simp]
lemma hochschildComplexMap_id : hochschildComplexMap (𝟙 X) = 𝟙 _ := by
  ext n
  simp

@[simp]
lemma barComplexMap_id : barComplexMap (𝟙 X) = 𝟙 _ := by
  ext n
  simp

@[reassoc]
lemma hochschildComplexMap_comp :
    hochschildComplexMap (f ≫ g) = hochschildComplexMap f ≫ hochschildComplexMap g := by
  ext n
  simp

@[reassoc]
lemma barComplexMap_comp : barComplexMap (f ≫ g) = barComplexMap f ≫ barComplexMap g := by
  ext n
  simp

/-- The chain map `1 - T` is natural. -/
@[reassoc]
lemma barComplexMap_comp_oneSubCyclicOperatorHom :
    barComplexMap f ≫ Y.oneSubCyclicOperatorHom =
      X.oneSubCyclicOperatorHom ≫ hochschildComplexMap f := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, barComplexMap_f,
    oneSubCyclicOperatorHom_f, oneSubCyclicOperatorHom_f, hochschildComplexMap_f,
    Hom.comm_one_sub_cyclicOperator]

/-- The chain map `N` is natural. -/
@[reassoc]
lemma hochschildComplexMap_comp_cyclicNormHom :
    hochschildComplexMap f ≫ Y.cyclicNormHom = X.cyclicNormHom ≫ barComplexMap f := by
  ext n
  simp

end Preadditive

section ModuleCat

variable {R : Type*} [Ring R] (X : PrecyclicObject (ModuleCat.{v} R)) (n : ℕ)

/-- The operator `1 - T` of a precyclic module, as a linear map. -/
lemma one_sub_cyclicOperator_asHom_hom :
    (1 - X.cyclicOperator n).asHom.hom = 1 - (X.cyclicOperator n).asHom.hom :=
  -- The identity and the difference in `End` are those of linear maps by definition.
  (rfl)

/-- The norm of a precyclic module is the sum of the powers of the signed cyclic operator, as
linear maps. -/
lemma cyclicNorm_asHom_hom :
    (X.cyclicNorm n).asHom.hom =
      ∑ j ∈ Finset.range (n + 1),
        ((X.cyclicOperator n).asHom.hom ^ j : Module.End R (X.obj n)) := by
  -- The equivalence `ModuleCat.endRingEquiv` sends an endomorphism to its linear map by definition.
  refine (congrArg (ModuleCat.endRingEquiv _) (X.cyclicNorm_def n)).trans ?_
  simp only [map_sum, map_pow]
  rfl

end ModuleCat

end PrecyclicObject

/-! ### Cyclic objects -/

namespace CyclicObject

section ToPrecyclic

variable {C : Type u} [Category.{v} C]

/-- The precyclic object underlying a cyclic object, forgetting the degeneracies. -/
@[expose, implicit_reducible, simps]
def toPrecyclic (X : CyclicObject C) : PrecyclicObject C where
  obj n := X.toSimplicial _⦋n⦌
  δ i := X.toSimplicial.δ i
  t := X.t
  δ_comp_δ h := X.toSimplicial.δ_comp_δ h
  t_pow := X.t_pow
  t_comp_δ_zero := X.t_comp_δ_zero
  t_comp_δ_succ := X.t_comp_δ_succ

/-- The map of underlying precyclic objects induced by a morphism of cyclic objects. -/
def toPrecyclicMap {X Y : CyclicObject C} (f : X ⟶ Y) : X.toPrecyclic ⟶ Y.toPrecyclic where
  app n := f.toSimplicial.app (.op ⦋n⦌)
  comm_δ i := SimplicialObject.δ_naturality f.toSimplicial i
  comm_t := f.t_comp_app

/-- The components of `toPrecyclicMap` are those of the map of simplicial objects. -/
@[simp]
lemma toPrecyclicMap_app {X Y : CyclicObject C} (f : X ⟶ Y) (n : ℕ) :
    (toPrecyclicMap f).app n = f.toSimplicial.app (.op ⦋n⦌) :=
  (rfl)

@[simp]
lemma toPrecyclicMap_id (X : CyclicObject C) : toPrecyclicMap (𝟙 X) = 𝟙 X.toPrecyclic := by
  ext n
  simp

@[reassoc]
lemma toPrecyclicMap_comp {X Y Z : CyclicObject C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toPrecyclicMap (f ≫ g) = toPrecyclicMap f ≫ toPrecyclicMap g := by
  ext n
  simp

variable (C) in
/-- The functor from cyclic objects to precyclic objects which forgets the degeneracies. -/
@[expose, simps]
def toPrecyclicFunctor : CyclicObject C ⥤ PrecyclicObject C where
  obj X := X.toPrecyclic
  map f := toPrecyclicMap f
  map_comp := toPrecyclicMap_comp

/-! ### The extra degeneracy -/

variable (X : CyclicObject C) (n : ℕ)

/-- The extra degeneracy `s = t_{n+1} s_n` of a cyclic object: the last degeneracy followed by a
rotation. On the cyclic bar construction of an algebra it inserts a unit in front. -/
def extraDegeneracy : X.toPrecyclic.obj n ⟶ X.toPrecyclic.obj (n + 1) :=
  X.toSimplicial.σ (Fin.last n) ≫ (X.t (n + 1)).asHom

/-- Defining formula for the extra degeneracy. -/
lemma extraDegeneracy_def :
    X.extraDegeneracy n = X.toSimplicial.σ (Fin.last n) ≫ (X.t (n + 1)).asHom := (rfl)

/-- The zeroth face of the extra degeneracy is the identity. -/
@[reassoc (attr := simp)]
lemma extraDegeneracy_comp_δ_zero : X.extraDegeneracy n ≫ X.toSimplicial.δ 0 =
    𝟙 (X.toSimplicial _⦋n⦌) := by
  rw [extraDegeneracy, Category.assoc, t_comp_δ_zero, ← Fin.succ_last,
    SimplicialObject.δ_comp_σ_succ]

/-- The extra degeneracy is a split monomorphism, with retraction the zeroth face. -/
instance : IsSplitMono (X.extraDegeneracy n) :=
  ⟨⟨X.toSimplicial.δ 0, X.extraDegeneracy_comp_δ_zero n⟩⟩

/-- The extra degeneracy commutes with the inner faces, up to a shift of the index. -/
@[reassoc]
lemma extraDegeneracy_comp_δ_castSucc_succ (i : Fin (n + 1)) :
    X.extraDegeneracy (n + 1) ≫ X.toSimplicial.δ i.castSucc.succ =
      X.toSimplicial.δ i.castSucc ≫ X.extraDegeneracy n := by
  rw [extraDegeneracy, Category.assoc, t_comp_δ_succ, ← Fin.succ_last,
    SimplicialObject.δ_comp_σ_of_le_assoc _ (Fin.castSucc_le_castSucc_iff.2 i.le_last),
    extraDegeneracy]

/-- The last face of the extra degeneracy is the rotation. -/
@[reassoc (attr := simp)]
lemma extraDegeneracy_comp_δ_last :
    X.extraDegeneracy n ≫ X.toSimplicial.δ (Fin.last (n + 1)) = (X.t n).asHom := by
  rw [extraDegeneracy, Category.assoc, ← Fin.succ_last, t_comp_δ_succ,
    SimplicialObject.δ_comp_σ_self_assoc]

/-- Rotating the extra degeneracy gives the zeroth degeneracy of the rotation: `t s = s₀ t`. -/
@[reassoc]
lemma extraDegeneracy_comp_t :
    X.extraDegeneracy n ≫ (X.t (n + 1)).asHom = (X.t n).asHom ≫ X.toSimplicial.σ 0 := by
  rw [extraDegeneracy, Category.assoc, ← End.mul_asHom, ← pow_two, t_comp_σ_zero]

/-- A degeneracy followed by the extra degeneracy is the extra degeneracy followed by the next
degeneracy. -/
@[reassoc]
lemma σ_comp_extraDegeneracy (i : Fin (n + 1)) :
    X.toSimplicial.σ i ≫ X.extraDegeneracy (n + 1) =
      X.extraDegeneracy n ≫ X.toSimplicial.σ i.succ := by
  rw [extraDegeneracy, extraDegeneracy, Category.assoc, t_comp_σ_succ, ← Fin.succ_last,
    SimplicialObject.σ_comp_σ_assoc _ (Fin.le_last i)]

/-- The extra degeneracy applied twice is the extra degeneracy followed by the zeroth degeneracy. -/
@[reassoc]
lemma extraDegeneracy_comp_extraDegeneracy :
    X.extraDegeneracy n ≫ X.extraDegeneracy (n + 1) =
      X.extraDegeneracy n ≫ X.toSimplicial.σ 0 := by
  rw [extraDegeneracy, extraDegeneracy, Category.assoc, Category.assoc, t_comp_σ_zero,
    ← Fin.succ_last, reassoc_of% (X.t_comp_σ_succ (Fin.last n)),
    SimplicialObject.σ_comp_σ_assoc _ le_rfl, pow_two, End.mul_asHom]

/-- A morphism of cyclic objects commutes with the extra degeneracies. -/
@[reassoc]
lemma extraDegeneracy_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    X.extraDegeneracy n ≫ f.toSimplicial.app (.op ⦋n + 1⦌) =
      f.toSimplicial.app (.op ⦋n⦌) ≫ Y.extraDegeneracy n := by
  rw [extraDegeneracy, extraDegeneracy, Category.assoc, f.t_comp_app,
    SimplicialObject.σ_naturality_assoc]

/-- Postcomposition with a functor sends the extra degeneracy to the extra degeneracy. -/
@[simp]
lemma map_extraDegeneracy {D : Type*} [Category* D] (F : C ⥤ D) :
    (X.map F).extraDegeneracy n = F.map (X.extraDegeneracy n) := by
  rw [extraDegeneracy, extraDegeneracy, F.map_comp]
  -- The degeneracies and rotations of `X.map F` are the images of those of `X` by definition.
  rfl

end ToPrecyclic

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] (X : CyclicObject C) (n : ℕ)

/-- The Hochschild complex of a cyclic object is the alternating face map complex of its underlying
simplicial object. -/
lemma toPrecyclic_hochschildComplex :
    X.toPrecyclic.hochschildComplex =
      (AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial :=
  -- Both are `ChainComplex.of` for the alternating sums of the faces.
  (rfl)

/-- The identification of the Hochschild complex of a cyclic object with the alternating face map
complex of its underlying simplicial object, the identity in every degree. -/
def hochschildComplexIso : X.toPrecyclic.hochschildComplex ≅
    (AlgebraicTopology.alternatingFaceMapComplex C).obj X.toSimplicial :=
  -- The two complexes agree by definition, see `toPrecyclic_hochschildComplex`.
  Iso.refl _

@[simp]
lemma hochschildComplexIso_hom_f :
    X.hochschildComplexIso.hom.f n = 𝟙 (X.toSimplicial _⦋n⦌) := (rfl)

@[simp]
lemma hochschildComplexIso_inv_f :
    X.hochschildComplexIso.inv.f n = 𝟙 (X.toSimplicial _⦋n⦌) := (rfl)

/-- The identification of the Hochschild complex with the alternating face map complex is
natural. -/
@[reassoc]
lemma hochschildComplexIso_hom_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    PrecyclicObject.hochschildComplexMap (toPrecyclicMap f) ≫ Y.hochschildComplexIso.hom =
      X.hochschildComplexIso.hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex C).map f.toSimplicial := by
  ext n
  simp only [HomologicalComplex.comp_f, hochschildComplexIso_hom_f,
    PrecyclicObject.hochschildComplexMap_f, toPrecyclicMap_app,
    AlgebraicTopology.alternatingFaceMapComplex_map_f]
  -- The term of degree `n` of the Hochschild complex is `X.toSimplicial _⦋n⦌` by definition.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The extra degeneracy followed by the signed cyclic operator is, up to sign, the rotation
followed by the zeroth degeneracy: `T s = (-1)ⁿ⁺¹ s₀ t`. -/
@[reassoc]
lemma extraDegeneracy_comp_cyclicOperator_asHom :
    X.extraDegeneracy n ≫ (X.toPrecyclic.cyclicOperator (n + 1)).asHom =
      (-1 : ℤ) ^ (n + 1) • ((X.t n).asHom ≫ X.toSimplicial.σ 0) := by
  rw [PrecyclicObject.cyclicOperator_asHom, Preadditive.comp_zsmul, toPrecyclic_t,
    extraDegeneracy_comp_t]

/-- As `T s` has degenerate values, `(1 - T) s` agrees with the extra degeneracy `s` before a
morphism which vanishes on the degeneracies. -/
lemma extraDegeneracy_comp_one_sub_cyclicOperator_asHom_comp {n : ℕ} {T : C}
    {f : X.toSimplicial _⦋n + 1⦌ ⟶ T}
    (hf : AlgebraicTopology.DoldKan.DegeneraciesVanish (X := X.toSimplicial) f) :
    X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫ f =
      X.extraDegeneracy n ≫ f := by
  have h : X.extraDegeneracy n ≫ (X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫ f = 0 := by
    rw [X.extraDegeneracy_comp_cyclicOperator_asHom_assoc, Preadditive.zsmul_comp, Category.assoc,
      hf.σ_comp, Limits.comp_zero, smul_zero]
  rw [End.sub_asHom, End.one_asHom, Preadditive.sub_comp, Preadditive.comp_sub, h, sub_zero,
    Category.id_comp]

/-- `b' s = 1` in degree zero. -/
@[reassoc]
lemma extraDegeneracy_zero_comp_barBoundary :
    X.extraDegeneracy 0 ≫ X.toPrecyclic.barBoundary 0 = 𝟙 _ := by
  simp [PrecyclicObject.barBoundary_def]

/-- `b' s + s b' = 1` in positive degrees. -/
lemma extraDegeneracy_comp_barBoundary_add :
    X.extraDegeneracy (n + 1) ≫ X.toPrecyclic.barBoundary (n + 1) +
      X.toPrecyclic.barBoundary n ≫ X.extraDegeneracy n = 𝟙 _ := by
  rw [PrecyclicObject.barBoundary_def, PrecyclicObject.barBoundary_def, Fin.sum_univ_succ,
    Preadditive.comp_add, Preadditive.comp_sum, Preadditive.sum_comp, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  · simp
  · intro i _
    simp [extraDegeneracy_comp_δ_castSucc_succ, pow_succ]

/-- The bar complex of a cyclic object is contractible, through the extra degeneracy. -/
def barContraction : Homotopy (𝟙 X.toPrecyclic.barComplex) 0 where
  hom i := Pi.single (i + 1) (X.extraDegeneracy i)
  zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
      simpa using (X.extraDegeneracy_zero_comp_barBoundary).symm
    | succ i =>
      rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]
      simpa [add_comm] using (X.extraDegeneracy_comp_barBoundary_add i).symm

/-- The components of the contraction of the bar complex are the extra degeneracies. -/
@[simp]
lemma barContraction_hom : X.barContraction.hom n (n + 1) = X.extraDegeneracy n :=
  Pi.single_eq_same _ _

end Preadditive

end CyclicObject

end TauCeti
