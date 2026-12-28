/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Basic

/-!
# The tensor product of the model category of F-symbols

For pre-F-symbols `P` over a commutative semiring `R`, this file equips the model category
`TauCeti.FSymbols.Model P` with a tensor product, a unit object, an associator and unitors, as a
`MonoidalCategoryStruct`, and proves every axiom of a monoidal category except the pentagon.
Over a commutative ring, it also describes morphisms from a tensor product of simple objects to
another simple object by a basis indexed by fusion channels.

* The tensor product of `X` and `Y` has, in grade `c`, the basis `Σ a b, X_a × Y_b × Fin N_{ab}^c`:
  a basis vector of each factor together with a fusion channel `a ⊗ b → c`. The tensor product of
  morphisms is block diagonal in the grades `a, b` of the two factors, with Kronecker products as
  blocks (`TauCeti.FSymbols.Model.tensorHom_apply`).
* The unit object is the simple object of the unit index, and the unitors are the bijections of
  bases removing it (`TauCeti.FSymbols.Model.leftUnitorEquiv`,
  `TauCeti.FSymbols.Model.rightUnitorEquiv`).
* The associator is read off from the F-matrices. In grade `d`, regroup the bases of
  `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)` by the grades `a, b, c` of the three factors
  (`TauCeti.FSymbols.Model.leftEquiv`, `TauCeti.FSymbols.Model.rightEquiv`). Then
  `(α_ X Y Z).inv` is block diagonal, and its entry in the row of `(x, (y, z, k), l)` and the
  column of `((x, y, i), z, j)` is `F^{abc}_d[(e,i,j),(f,k,l)]`; `(α_ X Y Z).hom` is built from
  `(F^{abc}_d)⁻¹` in the same way (`TauCeti.FSymbols.Model.associator_hom_apply`,
  `TauCeti.FSymbols.Model.associator_inv_apply`).

## Main results

* `TauCeti.FSymbols.Model.id_tensorHom_id` and `TauCeti.FSymbols.Model.tensorHom_comp_tensorHom`:
  the tensor product is functorial.
* `TauCeti.FSymbols.Model.associator_naturality`, `TauCeti.FSymbols.Model.leftUnitor_naturality`
  and `TauCeti.FSymbols.Model.rightUnitor_naturality`: the associator and unitors are natural.
* `TauCeti.FSymbols.Model.associator_naturality_left`,
  `TauCeti.FSymbols.Model.associator_naturality_middle` and
  `TauCeti.FSymbols.Model.associator_naturality_right`: naturality of the associator in one factor.
* `TauCeti.FSymbols.Model.triangle`: the triangle axiom, from the triangle equation of the
  F-matrices.

These are the hypotheses of `CategoryTheory.MonoidalCategory.ofTensorHom` other than the pentagon.
None of them uses the pentagon equation, only the inverse laws and the triangle equation of the
F-matrices, so `P` is any `TauCeti.PreFSymbols R N`.

## Simple tensor multiplicity spaces

`TauCeti.FSymbols.Model.simpleTensorIndexEquiv` identifies the native simple tensor indices with
fusion channels, so `simple a ⊗ simple b` has a basis vector in grade `c` if `N_{ab}^c ≠ 0`
(`TauCeti.FSymbols.Model.nonempty_tensor_basis`). With `[CommRing R]`,
`TauCeti.FSymbols.Model.simpleTensorBasis` gives the basis of morphisms from a tensor product of two
simple objects to a simple object, with its coordinate formula and unit specializations. These
retain the chosen finite carriers and need no pentagon.

## Implementation notes

`TauCeti.FSymbols.Model.tensorObj` is reducible, so that the basis of `X ⊗ Y` unfolds to its
`Σ`-type and morphisms between tensor products are matrices over it. The matrix of the tensor
product of morphisms is built from `Matrix.blockDiagonal'` and the Kronecker product, so that its
functoriality is `Matrix.blockDiagonal'_mul` and `Matrix.mul_kronecker_mul`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.7.2, eqs. (259)–(261): the tensor product and associator of the category of
  graded vector spaces with chosen bases defined by F-symbols.
-/
public section

noncomputable section

open CategoryTheory Matrix

open scoped MonoidalCategory

open scoped Kronecker

namespace TauCeti

namespace FSymbols

namespace Model

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : PreFSymbols R N}

/-- The tensor product of objects of the model: in grade `c`, a basis vector is a basis vector of
`X` in some grade `a`, one of `Y` in some grade `b`, and a fusion channel `i : Fin N_{ab}^c`. -/
abbrev tensorObj (X Y : Model P) : Model P :=
  ⟨fun c ↦ Σ a b, X.basis a × Y.basis b × Fin (N.N a b c)⟩

/-- The tensor product of morphisms of the model: in grade `c`, it is block diagonal in the grades
`a, b` of the two factors, with block the Kronecker product of `f a`, `g b` and the identity of the
fusion channels `Fin N_{ab}^c`. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : Model P} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ := fun c ↦
  blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
    f a ⊗ₖ (g b ⊗ₖ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R))

/-- The basis of `(X ⊗ Y) ⊗ Z` in grade `d`, regrouped by the grades `a, b, c` of the three
factors: a basis vector of each factor and a row index `(e, i, j)` of `F^{abc}_d`. The domain is
the `Σ`-type that `(tensorObj (tensorObj X Y) Z).basis d` unfolds to, spelled out so that `simp`
lemmas about this bijection apply to basis vectors of `(X ⊗ Y) ⊗ Z`. -/
def leftEquiv (X Y Z : Model P) (d : ι) :
    (Σ e c, (Σ a b, X.basis a × Y.basis b × Fin (N.N a b e)) × Z.basis c × Fin (N.N e c d)) ≃
      Σ t : ι × ι × ι, (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) × N.Left t.1 t.2.1 t.2.2 d
      where
  toFun := fun ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩ ↦ ⟨(a, b, c), (x, y, z), ⟨e, i, j⟩⟩
  invFun := fun ⟨(a, b, c), (x, y, z), ⟨e, i, j⟩⟩ ↦ ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩
  left_inv := fun ⟨_, _, ⟨_, _, _, _, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨(_, _, _), (_, _, _), ⟨_, _, _⟩⟩ ↦ rfl

/-- The basis of `X ⊗ (Y ⊗ Z)` in grade `d`, regrouped by the grades `a, b, c` of the three
factors: a basis vector of each factor and a column index `(f, k, l)` of `F^{abc}_d`. As for
`TauCeti.FSymbols.Model.leftEquiv`, the domain is spelled out as a `Σ`-type. -/
def rightEquiv (X Y Z : Model P) (d : ι) :
    (Σ a f, X.basis a × (Σ b c, Y.basis b × Z.basis c × Fin (N.N b c f)) × Fin (N.N a f d)) ≃
      Σ t : ι × ι × ι, (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) × N.Right t.1 t.2.1 t.2.2 d
      where
  toFun := fun ⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩ ↦ ⟨(a, b, c), (x, y, z), ⟨f, k, l⟩⟩
  invFun := fun ⟨(a, b, c), (x, y, z), ⟨f, k, l⟩⟩ ↦ ⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩
  left_inv := fun ⟨_, _, _, ⟨_, _, _, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨(_, _, _), (_, _, _), ⟨_, _, _⟩⟩ ↦ rfl

/-- The associator of the model. In grade `d`, after regrouping the bases by
`TauCeti.FSymbols.Model.leftEquiv` and `TauCeti.FSymbols.Model.rightEquiv`, it is block diagonal
in the grades `a, b, c` of the three factors, with block the transpose of the inverse F-matrix
`(F^{abc}_d)⁻¹` on each triple of basis vectors. Its inverse uses `F^{abc}_d` in the same way. -/
def associator (X Y Z : Model P) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) where
  hom d := (blockDiagonal' fun t : ι × ι × ι ↦
      (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
        (P.Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix (leftEquiv X Y Z d) (rightEquiv X Y Z d)
  inv d := (blockDiagonal' fun t : ι × ι × ι ↦
      (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
        (P.F t.1 t.2.1 t.2.2 d)ᵀ).submatrix (rightEquiv X Y Z d) (leftEquiv X Y Z d)
  hom_inv_id := by
    ext1 d
    simp [← blockDiagonal'_mul, ← mul_kronecker_mul, ← transpose_mul, P.F_mul_Finv, ← Pi.one_def]
  inv_hom_id := by
    ext1 d
    simp [← blockDiagonal'_mul, ← mul_kronecker_mul, ← transpose_mul, P.Finv_mul_F, ← Pi.one_def]

/-- A basis vector of `𝟙 ⊗ X` in grade `c` has its `X`-component in grade `c`. -/
private theorem eq_of_tensorObj_simple_unit_left {X : Model P} {c : ι}
    (p : (tensorObj (simple P N.unit) X).basis c) : p.2.1 = c := by
  obtain ⟨a, b, s, x, i⟩ := p
  obtain rfl := eq_of_simple_basis s
  exact N.eq_of_unit_left i

/-- A basis vector of `X ⊗ 𝟙` in grade `c` has its `X`-component in grade `c`. -/
private theorem eq_of_tensorObj_simple_unit_right {X : Model P} {c : ι}
    (p : (tensorObj X (simple P N.unit)).basis c) : p.1 = c := by
  obtain ⟨a, b, x, s, i⟩ := p
  obtain rfl := eq_of_simple_basis s
  exact N.eq_of_unit_right i

/-- The basis of `𝟙 ⊗ X` in grade `c` is that of `X`: its basis vectors are the triples of the basis
vector of the unit object, a basis vector of `X` in grade `c` and the only fusion channel
`u ⊗ c → c`. The domain is the `Σ`-type that `(tensorObj (simple P N.unit) X).basis c` unfolds to,
spelled out so that `simp` lemmas about this bijection apply to basis vectors of `𝟙_ (Model P) ⊗ X`.
-/
def leftUnitorEquiv (X : Model P) (c : ι) :
    (Σ a b, (simple P N.unit).basis a × X.basis b × Fin (N.N a b c)) ≃ X.basis c where
  toFun p := cast (congrArg X.basis (eq_of_tensorObj_simple_unit_left p)) p.2.2.2.1
  invFun x := ⟨N.unit, c, default, x, N.unitLeft c⟩
  left_inv := by
    rintro ⟨a, b, s, x, i⟩
    obtain rfl := eq_of_simple_basis s
    obtain rfl := N.eq_of_unit_left i
    rw [Subsingleton.elim s default, Subsingleton.elim i (N.unitLeft b)]
    rfl
  right_inv _ := rfl

/-- The basis of `X ⊗ 𝟙` in grade `c` is that of `X`: its basis vectors are the triples of a basis
vector of `X` in grade `c`, the basis vector of the unit object and the only fusion channel
`c ⊗ u → c`. As for `TauCeti.FSymbols.Model.leftUnitorEquiv`, the domain is spelled out as a
`Σ`-type. -/
def rightUnitorEquiv (X : Model P) (c : ι) :
    (Σ a b, X.basis a × (simple P N.unit).basis b × Fin (N.N a b c)) ≃ X.basis c where
  toFun p := cast (congrArg X.basis (eq_of_tensorObj_simple_unit_right p)) p.2.2.1
  invFun x := ⟨c, N.unit, x, default, N.unitRight c⟩
  left_inv := by
    rintro ⟨a, b, x, s, i⟩
    obtain rfl := eq_of_simple_basis s
    obtain rfl := N.eq_of_unit_right i
    rw [Subsingleton.elim s default, Subsingleton.elim i (N.unitRight a)]
    rfl
  right_inv _ := rfl

/-- The tensor product, unit object, associator and unitors of the model. The unit object is the
simple object of the unit index, the unitors are the bijections of bases
`TauCeti.FSymbols.Model.leftUnitorEquiv` and `TauCeti.FSymbols.Model.rightUnitorEquiv`, and the
associator is read off from the F-matrices (`TauCeti.FSymbols.Model.associator_hom_apply`). -/
instance : MonoidalCategoryStruct (Model P) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := simple P N.unit
  associator := associator
  leftUnitor X := isoOfEquiv (leftUnitorEquiv X)
  rightUnitor X := isoOfEquiv (rightUnitorEquiv X)

variable {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ : Model P}

/-! The bijections of bases evaluated on basis vectors, stated at the types `((X ⊗ Y) ⊗ Z).basis d`,
`(X ⊗ (Y ⊗ Z)).basis d`, `(𝟙_ (Model P) ⊗ X).basis c` and `(X ⊗ 𝟙_ (Model P)).basis c`, so that
`simp` uses them on basis vectors of tensor products. -/

@[simp]
theorem leftEquiv_apply (X Y Z : Model P) {a b c d e : ι} (x : X.basis a) (y : Y.basis b)
    (z : Z.basis c) (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) :
    leftEquiv X Y Z d (⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩ : ((X ⊗ Y) ⊗ Z).basis d) =
      ⟨(a, b, c), (x, y, z), ⟨e, i, j⟩⟩ :=
  (rfl)

@[simp]
theorem rightEquiv_apply (X Y Z : Model P) {a b c d f : ι} (x : X.basis a) (y : Y.basis b)
    (z : Z.basis c) (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    rightEquiv X Y Z d (⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩ : (X ⊗ (Y ⊗ Z)).basis d) =
      ⟨(a, b, c), (x, y, z), ⟨f, k, l⟩⟩ :=
  (rfl)

@[simp]
theorem leftEquiv_symm_apply (X Y Z : Model P) {a b c d e : ι} (x : X.basis a) (y : Y.basis b)
    (z : Z.basis c) (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) :
    (leftEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), ⟨e, i, j⟩⟩ =
      (⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩ : ((X ⊗ Y) ⊗ Z).basis d) :=
  (rfl)

@[simp]
theorem rightEquiv_symm_apply (X Y Z : Model P) {a b c d f : ι} (x : X.basis a) (y : Y.basis b)
    (z : Z.basis c) (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    (rightEquiv X Y Z d).symm ⟨(a, b, c), (x, y, z), ⟨f, k, l⟩⟩ =
      (⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩ : (X ⊗ (Y ⊗ Z)).basis d) :=
  (rfl)

@[simp]
theorem leftUnitorEquiv_apply (X : Model P) {c : ι} (s : (𝟙_ (Model P)).basis N.unit)
    (x : X.basis c) (i : Fin (N.N N.unit c c)) :
    leftUnitorEquiv X c (⟨N.unit, c, s, x, i⟩ : (𝟙_ (Model P) ⊗ X).basis c) = x :=
  (rfl)

@[simp]
theorem rightUnitorEquiv_apply (X : Model P) {c : ι} (x : X.basis c)
    (s : (𝟙_ (Model P)).basis N.unit) (i : Fin (N.N c N.unit c)) :
    rightUnitorEquiv X c (⟨c, N.unit, x, s, i⟩ : (X ⊗ 𝟙_ (Model P)).basis c) = x :=
  (rfl)

@[simp]
theorem leftUnitorEquiv_symm_apply (X : Model P) (c : ι) (x : X.basis c) :
    (leftUnitorEquiv X c).symm x = (⟨N.unit, c, (default : (simple P N.unit).basis N.unit), x,
      N.unitLeft c⟩ : (𝟙_ (Model P) ⊗ X).basis c) :=
  (rfl)

@[simp]
theorem rightUnitorEquiv_symm_apply (X : Model P) (c : ι) (x : X.basis c) :
    (rightUnitorEquiv X c).symm x = (⟨c, N.unit, x, (default : (simple P N.unit).basis N.unit),
      N.unitRight c⟩ : (X ⊗ 𝟙_ (Model P)).basis c) :=
  (rfl)

section Basis

/-! The regroupings of bases depend only on the bases of the objects: neither on the F-matrices nor
on the coefficients. The model of `Q`, over a second semiring, has the object `⟨X.basis⟩` with the
same bases as the object `X` of the model of `P`. -/

variable {S : Type w} [CommSemiring S] (Q : PreFSymbols S N) (X Y Z : Model P)

/-- The regrouping of the basis of `(X ⊗ Y) ⊗ Z` depends only on the bases of `X`, `Y` and `Z`. -/
theorem leftEquiv_mk_basis (d : ι) :
    leftEquiv (⟨X.basis⟩ : Model Q) ⟨Y.basis⟩ ⟨Z.basis⟩ d = leftEquiv X Y Z d :=
  -- The definition of `leftEquiv` mentions only the bases.
  (rfl)

/-- The regrouping of the basis of `X ⊗ (Y ⊗ Z)` depends only on the bases of `X`, `Y` and `Z`. -/
theorem rightEquiv_mk_basis (d : ι) :
    rightEquiv (⟨X.basis⟩ : Model Q) ⟨Y.basis⟩ ⟨Z.basis⟩ d = rightEquiv X Y Z d :=
  -- The definition of `rightEquiv` mentions only the bases.
  (rfl)

/-- The bijection removing the unit from `𝟙 ⊗ X` depends only on the bases of `X`. -/
theorem leftUnitorEquiv_mk_basis (c : ι) :
    leftUnitorEquiv (⟨X.basis⟩ : Model Q) c = leftUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (leftUnitorEquiv_symm_apply (⟨X.basis⟩ : Model Q) c x).trans
    (Eq.trans ?_ (leftUnitorEquiv_symm_apply X c x).symm)
  -- The unit objects of the two models have the same bases by definition.
  exact congrArg (fun s ↦ (⟨N.unit, c, s, x, N.unitLeft c⟩ : (𝟙_ (Model P) ⊗ X).basis c))
    (Subsingleton.elim (α := (simple P N.unit).basis N.unit) _ _)

/-- The bijection removing the unit from `X ⊗ 𝟙` depends only on the bases of `X`. -/
theorem rightUnitorEquiv_mk_basis (c : ι) :
    rightUnitorEquiv (⟨X.basis⟩ : Model Q) c = rightUnitorEquiv X c := by
  refine Equiv.symm_bijective.injective (Equiv.ext fun x ↦ ?_)
  refine (rightUnitorEquiv_symm_apply (⟨X.basis⟩ : Model Q) c x).trans
    (Eq.trans ?_ (rightUnitorEquiv_symm_apply X c x).symm)
  -- The unit objects of the two models have the same bases by definition.
  exact congrArg (fun s ↦ (⟨c, N.unit, x, s, N.unitRight c⟩ : (X ⊗ 𝟙_ (Model P)).basis c))
    (Subsingleton.elim (α := (simple P N.unit).basis N.unit) _ _)

end Basis

@[simp]
theorem tensorHom_apply (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (c : ι) :
    (f ⊗ₘ g) c = blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      f a ⊗ₖ (g b ⊗ₖ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) :=
  (rfl)

@[simp]
theorem whiskerLeft_apply (X : Model P) (g : X₂ ⟶ Y₂) (c : ι) :
    (X ◁ g) c = blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      (1 : Matrix (X.basis a) (X.basis a) R) ⊗ₖ
        (g b ⊗ₖ (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) :=
  (rfl)

@[simp]
theorem whiskerRight_apply (f : X₁ ⟶ Y₁) (Y : Model P) (c : ι) :
    (f ▷ Y) c = blockDiagonal' fun a ↦ blockDiagonal' fun b ↦
      f a ⊗ₖ ((1 : Matrix (Y.basis b) (Y.basis b) R) ⊗ₖ
        (1 : Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)) :=
  (rfl)

/-- Expand a sum over the native tensor basis into factor bases and fusion channels. -/
theorem sum_tensorObj_basis {M : Type*} [AddCommMonoid M]
    (X Y : Model P) (c : ι) (f : (X ⊗ Y).basis c → M) :
    (∑ u, f u) = ∑ a, ∑ b, ∑ x : X.basis a, ∑ y : Y.basis b,
      ∑ i : Fin (N.N a b c), f ⟨a, b, x, y, i⟩ := by
  -- tensorObj's basis is the dependent sum of the factor bases and fusion channels.
  change (∑ u : Σ a b, X.basis a × Y.basis b × Fin (N.N a b c), f u) = _
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- A right-whiskering entry keeps the spectator basis vector and fusion channel fixed. -/
public theorem whiskerRight_entry_delta {U V : Model P}
    (f : U ⟶ V) (Y : Model P) (a b a' b' d : ι)
    (x : U.basis a) (x' : V.basis a') (y : Y.basis b) (y' : Y.basis b')
    (i : Fin (N.N a b d)) (i' : Fin (N.N a' b' d)) :
    (f ▷ Y) d ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a' ∧ b = b')
        (fun h => match h with
          | ⟨rfl, rfl⟩ => if y = y' ∧ i = i' then f a x x' else 0)
        (fun _ => 0) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hy : y = y' <;> by_cases hi : i = i' <;>
        simp [whiskerRight_apply, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, hy, hi]
    · simp [whiskerRight_apply, Matrix.blockDiagonal'_apply, hb]
  · simp [whiskerRight_apply, Matrix.blockDiagonal'_apply, ha]

/-- A left-whiskering entry keeps the spectator basis vector and fusion channel fixed. -/
public theorem whiskerLeft_entry_delta (X : Model P)
    {U V : Model P} (g : U ⟶ V) (a b a' b' d : ι)
    (x : X.basis a) (x' : X.basis a') (y : U.basis b) (y' : V.basis b')
    (i : Fin (N.N a b d)) (i' : Fin (N.N a' b' d)) :
    (X ◁ g) d ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a' ∧ b = b')
        (fun h => match h with
          | ⟨rfl, rfl⟩ => if x = x' ∧ i = i' then g b y y' else 0)
        (fun _ => 0) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hx : x = x' <;> by_cases hi : i = i' <;>
        simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, hx, hi]
    · simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply, hb]
  · simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply, ha]

/-- Contract the spectator basis and channel in a right-whiskering product sum. -/
public theorem sum_whiskerRight_mul {U V : Model P}
    (g : U ⟶ V) (Z : Model P) (q D E : ι)
    (u : U.basis q) (v : V.basis q) (z : Z.basis D) (i : Fin (N.N q D E))
    (f : (V ⊗ Z).basis E → R) :
    (∑ z₀ : Z.basis D, ∑ j : Fin (N.N q D E),
      (g ▷ Z) E ⟨q, D, u, z, i⟩ ⟨q, D, v, z₀, j⟩ *
        f ⟨q, D, v, z₀, j⟩) = g q u v * f ⟨q, D, v, z, i⟩ := by
  rw [Fintype.sum_eq_single z]
  · rw [Fintype.sum_eq_single i]
    · rw [whiskerRight_entry_delta]
      simp only [and_self, dite_true, ite_true]
    · intro j hj
      rw [whiskerRight_entry_delta]
      simp only [and_self, dite_true, Ne.symm hj, and_false, ite_false, zero_mul]
  · intro z₀ hz
    apply Finset.sum_eq_zero; intro j _
    rw [whiskerRight_entry_delta]
    simp only [and_self, dite_true, Ne.symm hz, false_and, ite_false, zero_mul]

/-- Contract a left-whiskered target while keeping the preceding factor opaque. -/
public theorem sum_mul_whiskerLeft (W : Model P)
    {U V : Model P} (g : U ⟶ V) (A s E : ι)
    (w : W.basis A) (y : V.basis s) (n : Fin (N.N A s E))
    (f : (W ⊗ U).basis E → R) :
    (∑ v : (W ⊗ U).basis E, f v * (W ◁ g) E v ⟨A, s, w, y, n⟩) =
    ∑ u : U.basis s, f ⟨A, s, w, u, n⟩ * g s u y := by
  conv_lhs => rw [sum_tensorObj_basis]
  rw [Fintype.sum_eq_single A]
  · rw [Fintype.sum_eq_single s]
    · rw [Fintype.sum_eq_single w]
      · apply Finset.sum_congr rfl; intro u _
        rw [Fintype.sum_eq_single n]
        · rw [whiskerLeft_entry_delta]
          simp only [and_self, dite_true, ite_true]
        · intro n₀ hn
          rw [whiskerLeft_entry_delta]
          simp only [and_self, dite_true, hn, and_false, ite_false, mul_zero]
      · intro w₀ hw
        repeat' (apply Finset.sum_eq_zero; intro _ _)
        rw [whiskerLeft_entry_delta]
        simp only [and_self, dite_true, hw, false_and, ite_false, mul_zero]
    · intro s₀ hs
      repeat' (apply Finset.sum_eq_zero; intro _ _)
      rw [whiskerLeft_entry_delta]
      simp only [hs, and_false, dite_false, mul_zero]
  · intro A₀ hA
    repeat' (apply Finset.sum_eq_zero; intro _ _)
    rw [whiskerLeft_entry_delta]
    simp only [hA, false_and, dite_false, mul_zero]

/-- The entry of `f ⊗ₘ g` is the product of the two factor entries on matching grades
and fusion channels, and zero otherwise. The nested grade tests also support finite sum simp. -/
public theorem tensorHom_entry_delta {X X' Y Y' : Model P} (f : X ⟶ X') (g : Y ⟶ Y')
    (a b a' b' c : ι) (x : X.basis a) (y : Y.basis b)
    (x' : X'.basis a') (y' : Y'.basis b')
    (i : Fin (N.N a b c)) (i' : Fin (N.N a' b' c)) :
    (f ⊗ₘ g) c ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a')
        (fun ha => match ha with
          | rfl => dite (b = b')
            (fun hb => match hb with
              | rfl => if i = i' then f a x x' * g b y y' else 0)
            (fun _ => 0))
        (fun _ => 0) := by
  classical
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      simp [tensorHom_apply, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply,
        Matrix.one_apply, mul_ite]
    · simp [tensorHom_apply, Matrix.blockDiagonal'_apply, hb]
  · simp [tensorHom_apply, Matrix.blockDiagonal'_apply, ha]

/-- Two basis vectors of `X ⊗ Y` are equal when their grades, their basis vectors of `X` and `Y`
and their fusion channels are. The equation is stated at the type `(X ⊗ Y).basis c`, rather than
the `Σ`-type it unfolds to, so that `simp` uses it on basis vectors of tensor products. -/
@[simp]
theorem tensorObj_mk_eq_mk_iff {X Y : Model P} {a b a' b' c : ι} (x : X.basis a)
    (y : Y.basis b) (i : Fin (N.N a b c)) (x' : X.basis a') (y' : Y.basis b')
    (i' : Fin (N.N a' b' c)) :
    @Eq ((X ⊗ Y).basis c) ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ ↔
      a = a' ∧ b = b' ∧ x ≍ x' ∧ y ≍ y' ∧ i ≍ i' := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl, .rfl, .rfl, .rfl⟩
  · rintro ⟨rfl, rfl, ⟨⟩, ⟨⟩, ⟨⟩⟩
    rfl

/-- Left whiskering is the tensor product with an identity. -/
theorem id_tensorHom (X : Model P) (g : X₂ ⟶ Y₂) : 𝟙 X ⊗ₘ g = X ◁ g :=
  (rfl)

/-- Right whiskering is the tensor product with an identity. -/
theorem tensorHom_id (f : X₁ ⟶ Y₁) (Y : Model P) : f ⊗ₘ 𝟙 Y = f ▷ Y :=
  (rfl)

/-- The unit object is the simple object of the unit index. -/
theorem tensorUnit_eq : 𝟙_ (Model P) = simple P N.unit :=
  (rfl)

/-- The unit object has a basis vector in the grade of the unit index. -/
theorem nonempty_tensorUnit_basis : Nonempty ((𝟙_ (Model P)).basis N.unit) :=
  ⟨(default : (simple P N.unit).basis N.unit)⟩

/-- The left unitor is given by the bijection `TauCeti.FSymbols.Model.leftUnitorEquiv`. -/
theorem leftUnitor_eq (X : Model P) : λ_ X = isoOfEquiv (leftUnitorEquiv X) :=
  (rfl)

/-- The right unitor is given by the bijection `TauCeti.FSymbols.Model.rightUnitorEquiv`. -/
theorem rightUnitor_eq (X : Model P) : ρ_ X = isoOfEquiv (rightUnitorEquiv X) :=
  (rfl)

@[simp]
theorem leftUnitor_hom_apply (X : Model P) (c : ι) :
    (λ_ X).hom c = (leftUnitorEquiv X c).toPEquiv.toMatrix :=
  isoOfEquiv_hom_apply (X := 𝟙_ (Model P) ⊗ X) (leftUnitorEquiv X) c

@[simp]
theorem leftUnitor_inv_apply (X : Model P) (c : ι) :
    (λ_ X).inv c = (leftUnitorEquiv X c).symm.toPEquiv.toMatrix :=
  isoOfEquiv_inv_apply (X := 𝟙_ (Model P) ⊗ X) (leftUnitorEquiv X) c

@[simp]
theorem rightUnitor_hom_apply (X : Model P) (c : ι) :
    (ρ_ X).hom c = (rightUnitorEquiv X c).toPEquiv.toMatrix :=
  isoOfEquiv_hom_apply (X := X ⊗ 𝟙_ (Model P)) (rightUnitorEquiv X) c

@[simp]
theorem rightUnitor_inv_apply (X : Model P) (c : ι) :
    (ρ_ X).inv c = (rightUnitorEquiv X c).symm.toPEquiv.toMatrix :=
  isoOfEquiv_inv_apply (X := X ⊗ 𝟙_ (Model P)) (rightUnitorEquiv X) c

@[simp]
theorem associator_hom_apply (X Y Z : Model P) (d : ι) :
    (α_ X Y Z).hom d = (blockDiagonal' fun t : ι × ι × ι ↦
      (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
        (P.Finv t.1 t.2.1 t.2.2 d)ᵀ).submatrix (leftEquiv X Y Z d) (rightEquiv X Y Z d) :=
  (rfl)

@[simp]
theorem associator_inv_apply (X Y Z : Model P) (d : ι) :
    (α_ X Y Z).inv d = (blockDiagonal' fun t : ι × ι × ι ↦
      (1 : Matrix (X.basis t.1 × Y.basis t.2.1 × Z.basis t.2.2) _ R) ⊗ₖ
        (P.F t.1 t.2.1 t.2.2 d)ᵀ).submatrix (rightEquiv X Y Z d) (leftEquiv X Y Z d) :=
  (rfl)

/-- The tensor product of identities is the identity. -/
theorem id_tensorHom_id (X Y : Model P) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  ext1 c
  simp only [tensorHom_apply, id_apply, one_kronecker_one, ← Pi.one_def, blockDiagonal'_one]

/-- The tensor product is functorial. -/
theorem tensorHom_comp_tensorHom (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁)
    (g₂ : Y₂ ⟶ Z₂) : (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  ext1 c
  rw [comp_apply, tensorHom_apply, tensorHom_apply, tensorHom_apply, ← blockDiagonal'_mul]
  congr 1
  funext a
  rw [← blockDiagonal'_mul]
  congr 1
  funext b
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, comp_apply, comp_apply]

/-- After regrouping the bases by the grades of the three factors, `(f ⊗ g) ⊗ h` is block diagonal,
with the Kronecker product of `f`, `g`, `h` and the identity of the row indices of the F-matrices
as blocks. -/
theorem tensorHom_tensorHom_left (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) (d : ι) :
    ((f ⊗ₘ g) ⊗ₘ h) d =
      (blockDiagonal' fun t : ι × ι × ι ↦ (f t.1 ⊗ₖ (g t.2.1 ⊗ₖ h t.2.2)) ⊗ₖ
        (1 : Matrix (N.Left t.1 t.2.1 t.2.2 d) (N.Left t.1 t.2.1 t.2.2 d) R)).submatrix
        (leftEquiv X₁ X₂ X₃ d) (leftEquiv Y₁ Y₂ Y₃ d) := by
  ext ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩ ⟨e', c', ⟨a', b', x', y', i'⟩, z', j'⟩
  obtain rfl | he := eq_or_ne e e' <;> obtain rfl | hc := eq_or_ne c c' <;>
    obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b'
  -- The first goal is the diagonal block, where `e = e'`, `c = c'`, `a = a'` and `b = b'`.
  · simp [tensorHom_apply, leftEquiv, kroneckerMap_apply, Matrix.one_apply, mul_assoc, ← ite_and,
      and_comm]
  -- In the other fifteen goals some pair of grades differs, and both sides vanish.
  all_goals simp [tensorHom_apply, leftEquiv, blockDiagonal'_apply_ne, *]

/-- After regrouping the bases by the grades of the three factors, `f ⊗ (g ⊗ h)` is block
diagonal, with the Kronecker product of `f`, `g`, `h` and the identity of the column indices of
the F-matrices as blocks. -/
theorem tensorHom_tensorHom_right (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : X₃ ⟶ Y₃) (d : ι) :
    (f ⊗ₘ (g ⊗ₘ h)) d =
      (blockDiagonal' fun t : ι × ι × ι ↦ (f t.1 ⊗ₖ (g t.2.1 ⊗ₖ h t.2.2)) ⊗ₖ
        (1 : Matrix (N.Right t.1 t.2.1 t.2.2 d) (N.Right t.1 t.2.1 t.2.2 d) R)).submatrix
        (rightEquiv X₁ X₂ X₃ d) (rightEquiv Y₁ Y₂ Y₃ d) := by
  ext ⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩ ⟨a', f', x', ⟨b', c', y', z', k'⟩, l'⟩
  obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hf := eq_or_ne f f' <;>
    obtain rfl | hb := eq_or_ne b b' <;> obtain rfl | hc := eq_or_ne c c'
  -- The first goal is the diagonal block, where `a = a'`, `f = f'`, `b = b'` and `c = c'`.
  · simp [tensorHom_apply, rightEquiv, kroneckerMap_apply, Matrix.one_apply, ← ite_and, and_comm]
  -- In the other fifteen goals some pair of grades differs, and both sides vanish.
  all_goals simp [tensorHom_apply, rightEquiv, blockDiagonal'_apply_ne, *]

/-- The associator is natural. -/
theorem associator_naturality (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  ext1 d
  simp only [comp_apply, tensorHom_tensorHom_left, tensorHom_tensorHom_right,
    associator_hom_apply, submatrix_mul_equiv, ← blockDiagonal'_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The associator is natural in the first factor. -/
theorem associator_naturality_left (f : X₁ ⟶ Y₁) (Y Z : Model P) :
    (f ▷ Y) ▷ Z ≫ (α_ Y₁ Y Z).hom = (α_ X₁ Y Z).hom ≫ f ▷ (Y ⊗ Z) := by
  have h := associator_naturality f (𝟙 Y) (𝟙 Z)
  rwa [id_tensorHom_id, tensorHom_id, tensorHom_id, tensorHom_id] at h

/-- The associator is natural in the second factor. -/
theorem associator_naturality_middle (X : Model P) (g : X₂ ⟶ Y₂) (Z : Model P) :
    (X ◁ g) ▷ Z ≫ (α_ X Y₂ Z).hom = (α_ X X₂ Z).hom ≫ X ◁ (g ▷ Z) := by
  have h := associator_naturality (𝟙 X) g (𝟙 Z)
  rwa [id_tensorHom, tensorHom_id, tensorHom_id, id_tensorHom] at h

/-- The associator is natural in the third factor. -/
theorem associator_naturality_right (X Y : Model P) (h : X₃ ⟶ Y₃) :
    (X ⊗ Y) ◁ h ≫ (α_ X Y Y₃).hom = (α_ X Y X₃).hom ≫ X ◁ (Y ◁ h) := by
  have h' := associator_naturality (𝟙 X) (𝟙 Y) h
  rwa [id_tensorHom_id, id_tensorHom, id_tensorHom, id_tensorHom] at h'

/-- The left unitor is natural. -/
theorem leftUnitor_naturality (f : X₁ ⟶ Y₁) :
    (𝟙 (𝟙_ (Model P)) ⊗ₘ f) ≫ (λ_ Y₁).hom = (λ_ X₁).hom ≫ f := by
  ext c p y
  obtain ⟨x, rfl⟩ := (leftUnitorEquiv X₁ c).symm.surjective p
  simp only [comp_apply, leftUnitor_hom_apply, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, leftUnitorEquiv_symm_apply]
  -- `PEquiv.mul_toMatrix_toPEquiv` types the bijection of the column index at
  -- `(𝟙_ (Model P) ⊗ Y₁).basis c ≃ Y₁.basis c` rather than at its own type, which `simp` does not
  -- match against `leftUnitorEquiv_symm_apply`.
  rw [leftUnitorEquiv_symm_apply]
  simp [tensorHom_apply, kroneckerMap_apply]

/-- The right unitor is natural. -/
theorem rightUnitor_naturality (f : X₁ ⟶ Y₁) :
    (f ⊗ₘ 𝟙 (𝟙_ (Model P))) ≫ (ρ_ Y₁).hom = (ρ_ X₁).hom ≫ f := by
  ext c p y
  obtain ⟨x, rfl⟩ := (rightUnitorEquiv X₁ c).symm.surjective p
  simp only [comp_apply, rightUnitor_hom_apply, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id, rightUnitorEquiv_symm_apply]
  -- `PEquiv.mul_toMatrix_toPEquiv` types the bijection of the column index at
  -- `(Y₁ ⊗ 𝟙_ (Model P)).basis c ≃ Y₁.basis c` rather than at its own type, which `simp` does not
  -- match against `rightUnitorEquiv_symm_apply`.
  rw [rightUnitorEquiv_symm_apply]
  simp [tensorHom_apply, kroneckerMap_apply]

/-- Bijections of the bases of two objects in each grade give a bijection of the bases of their
tensor product in each grade, keeping the fusion channel. -/
def tensorEquiv (e₁ : ∀ a, X₁.basis a ≃ Y₁.basis a) (e₂ : ∀ a, X₂.basis a ≃ Y₂.basis a)
    (c : ι) : (X₁ ⊗ X₂).basis c ≃ (Y₁ ⊗ Y₂).basis c :=
  Equiv.sigmaCongrRight fun a ↦ Equiv.sigmaCongrRight fun b ↦
    (e₁ a).prodCongr ((e₂ b).prodCongr (Equiv.refl _))

@[simp]
theorem tensorEquiv_apply (e₁ : ∀ a, X₁.basis a ≃ Y₁.basis a)
    (e₂ : ∀ a, X₂.basis a ≃ Y₂.basis a) {a b c : ι} (x : X₁.basis a) (y : X₂.basis b)
    (i : Fin (N.N a b c)) : tensorEquiv e₁ e₂ c ⟨a, b, x, y, i⟩ = ⟨a, b, e₁ a x, e₂ b y, i⟩ :=
  (rfl)

@[simp]
theorem tensorEquiv_symm_apply (e₁ : ∀ a, X₁.basis a ≃ Y₁.basis a)
    (e₂ : ∀ a, X₂.basis a ≃ Y₂.basis a) {a b c : ι} (x : Y₁.basis a) (y : Y₂.basis b)
    (i : Fin (N.N a b c)) :
    (tensorEquiv e₁ e₂ c).symm ⟨a, b, x, y, i⟩ = ⟨a, b, (e₁ a).symm x, (e₂ b).symm y, i⟩ :=
  (rfl)

/-- The bijection `TauCeti.FSymbols.Model.tensorEquiv` of the bases of tensor products gives the
tensor product of the isomorphisms given by bijections of the bases of the factors. -/
theorem isoOfEquiv_tensorEquiv_hom (e₁ : ∀ a, X₁.basis a ≃ Y₁.basis a)
    (e₂ : ∀ a, X₂.basis a ≃ Y₂.basis a) :
    (isoOfEquiv (tensorEquiv e₁ e₂)).hom = (isoOfEquiv e₁).hom ⊗ₘ (isoOfEquiv e₂).hom := by
  symm
  ext c ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩
  rw [tensorHom_apply, isoOfEquiv_hom_apply, PEquiv.toMatrix_toPEquiv_apply, tensorEquiv_apply,
    Pi.single_apply]
  obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hb := eq_or_ne b b' <;>
    simp [blockDiagonal'_apply_ne, kroneckerMap_apply, PEquiv.toMatrix_apply, Matrix.one_apply,
      *] <;>
    grind

/-- With the unit object in the middle, the associator is the bijection of bases removing the
unit from `X ⊗ 𝟙` and inserting it into `𝟙 ⊗ Y`: this is the triangle equation of the
F-matrices, in the form `TauCeti.PreFSymbols.Finv_triangle`. -/
private theorem associator_hom_tensorUnit (X Y : Model P) :
    (α_ X (𝟙_ (Model P)) Y).hom = (isoOfEquiv fun d ↦
      (tensorEquiv (rightUnitorEquiv X) (fun a ↦ Equiv.refl (Y.basis a)) d).trans
        (tensorEquiv (X₂ := 𝟙_ (Model P) ⊗ Y) (fun a ↦ Equiv.refl (X.basis a))
          (leftUnitorEquiv Y) d).symm).hom := by
  ext d ⟨e, c, ⟨a, b, x, s, i⟩, y, j⟩ ⟨a', f, x', ⟨b', c', s', y', k⟩, l⟩
  obtain rfl := eq_of_simple_basis s
  obtain rfl := N.eq_of_unit_right i
  obtain rfl := eq_of_simple_basis s'
  obtain rfl := N.eq_of_unit_left k
  rw [Subsingleton.elim (α := (simple P N.unit).basis N.unit) s default,
    Subsingleton.elim (α := (simple P N.unit).basis N.unit) s' default,
    Subsingleton.elim i (N.unitRight a), Subsingleton.elim k (N.unitLeft c')]
  simp only [associator_hom_apply, submatrix_apply, isoOfEquiv_hom_apply,
    PEquiv.toMatrix_toPEquiv_apply, Equiv.trans_apply, Pi.single_apply, leftEquiv_apply,
    rightEquiv_apply]
  -- `simp` does not match the `tensorEquiv` terms here against their evaluation lemmas, and
  -- `tensorEquiv` types the unitor bijections at `(X ⊗ 𝟙_ (Model P)).basis a ≃ X.basis a` and
  -- `(𝟙_ (Model P) ⊗ Y).basis c' ≃ Y.basis c'` rather than at their own types, which `simp` does
  -- not match against `rightUnitorEquiv_apply` and `leftUnitorEquiv_symm_apply` either.
  rw [tensorEquiv_apply, rightUnitorEquiv_apply, tensorEquiv_symm_apply, leftUnitorEquiv_symm_apply]
  obtain rfl | ha := eq_or_ne a a' <;> obtain rfl | hc := eq_or_ne c c' <;>
    simp [blockDiagonal'_apply_ne, kroneckerMap_apply, Matrix.one_apply, P.Finv_triangle, *] <;>
    grind

/-- The triangle equation of the model, from the triangle equation of the F-matrices. -/
theorem triangle (X Y : Model P) :
    (α_ X (𝟙_ (Model P)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  rw [associator_hom_tensorUnit, leftUnitor_eq, rightUnitor_eq, ← Iso.refl_hom X,
    ← Iso.refl_hom Y, ← isoOfEquiv_refl X, ← isoOfEquiv_refl Y,
    ← isoOfEquiv_tensorEquiv_hom, ← isoOfEquiv_tensorEquiv_hom,
    ← Iso.trans_hom, isoOfEquiv_trans]
  simp only [Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

end Model

end FSymbols

end TauCeti

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
namespace TauCeti.FSymbols.Model
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {R : Type v}

section Index
variable [CommSemiring R] {N : FusionRules ι} {P : PreFSymbols R N}

/-- Fusion channels are the native tensor basis vectors of two simple objects. -/
def simpleTensorIndexEquiv (a b c : ι) :
    Fin (N.N a b c) ≃ (tensorObj (simple P a) (simple P b)).basis c where
  toFun i := ⟨a, b, default, default, i⟩
  invFun x := by
    rcases x with ⟨a', b', x, y, i⟩
    obtain rfl := eq_of_simple_basis x
    obtain rfl := eq_of_simple_basis y
    exact i
  left_inv i := by rfl
  right_inv x := by
    rcases x with ⟨a', b', x, y, i⟩
    obtain rfl := eq_of_simple_basis x
    obtain rfl := eq_of_simple_basis y
    simp only [Subsingleton.elim x default, Subsingleton.elim y default]

/-- A fusion channel is the native tensor vector with the two chosen simple basis vectors. -/
@[simp]
theorem simpleTensorIndexEquiv_apply (a b c : ι) (i : Fin (N.N a b c)) :
    simpleTensorIndexEquiv (P := P) a b c i = ⟨a, b, default, default, i⟩ := by
  simp only [simpleTensorIndexEquiv]
  -- The toFun sigma constructor inserts the two default subtype-PUnit simple basis vectors.
  rfl

/-- The inverse recovers the fusion channel for arbitrary simple basis vectors. -/
@[simp]
theorem simpleTensorIndexEquiv_symm_apply (a b c : ι)
    {x : (simple P a).basis a} {y : (simple P b).basis b} (i : Fin (N.N a b c)) :
    (simpleTensorIndexEquiv (P := P) a b c).symm ⟨a, b, x, y, i⟩ = i := by
  have h : simpleTensorIndexEquiv (P := P) a b c i = ⟨a, b, x, y, i⟩ := by
    simpa only [Subsingleton.elim x default, Subsingleton.elim y default] using
      (simpleTensorIndexEquiv_apply (P := P) a b c i)
  rw [← h]
  exact (simpleTensorIndexEquiv (P := P) a b c).symm_apply_apply i

/-- The tensor product of two simple objects has a basis vector in every grade that admits a fusion
channel. -/
theorem nonempty_tensor_basis {a b c : ι} (h : N.N a b c ≠ 0) :
    Nonempty ((simple P a ⊗ simple P b).basis c) :=
  ⟨simpleTensorIndexEquiv a b c ⟨0, Nat.pos_of_ne_zero h⟩⟩

end Index

variable [CommRing R] {N : FusionRules ι} {P : PreFSymbols R N}

/-- Native tensor pairs of model summands resolve the tensor identity, without the pentagon. -/
public theorem sum_tensorHom_proj_comp_tensorHom_incl (X Y : Model P) :
    ∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
      (Model.proj X p ⊗ₘ Model.proj Y q) ≫ (Model.incl X p ⊗ₘ Model.incl Y q) =
        𝟙 (Model.tensorObj X Y) := by
  classical
  have h : (∑ p : Σ a, X.basis a, ∑ q : Σ b, Y.basis b,
      (Model.proj X p ⊗ₘ Model.proj Y q) ≫ (Model.incl X p ⊗ₘ Model.incl Y q)) =
    (∑ p : Σ a, X.basis a, Model.proj X p ≫ Model.incl X p) ⊗ₘ
      (∑ q : Σ b, Y.basis b, Model.proj Y q ≫ Model.incl Y q) := by
    ext c t t'
    rcases t with ⟨a, b, x, y, i⟩
    rcases t' with ⟨a', b', x', y', i'⟩
    simp only [Model.sum_apply, Matrix.sum_apply, Model.tensorHom_comp_tensorHom,
      tensorHom_entry_delta]
    by_cases ha : a = a'
    · subst a'
      by_cases hb : b = b'
      · subst b'
        simp only [dite_true]
        by_cases hi : i = i'
        · simp only [hi, ite_true, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        · simp only [hi, ite_false, Finset.sum_const_zero]
      · simp only [hb, dite_true, dite_false, Finset.sum_const_zero]
    · simp only [ha, dite_false, Finset.sum_const_zero]
  rw [Model.sum_proj_comp_incl, Model.sum_proj_comp_incl, Model.id_tensorHom_id] at h
  exact h

/-- The canonical fusion-channel basis of morphisms from a simple tensor to a simple object. -/
def simpleTensorBasis (a b c : ι) :
    Module.Basis (Fin (N.N a b c)) R (tensorObj (simple P a) (simple P b) ⟶ simple P c) :=
  ((Pi.basisFun R ((tensorObj (simple P a) (simple P b)).basis c)).reindex
    (simpleTensorIndexEquiv a b c).symm).map
      (homSimpleEquiv (tensorObj (simple P a) (simple P b)) c).symm

/-- A canonical simple tensor basis vector is a native coordinate vector. -/
@[simp↓]
theorem homSimpleEquiv_simpleTensorBasis (a b c : ι) (i : Fin (N.N a b c)) :
    homSimpleEquiv (tensorObj (simple P a) (simple P b)) c (simpleTensorBasis a b c i) =
      Pi.single (simpleTensorIndexEquiv a b c i) (1 : R) := by
  simp only [simpleTensorBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]

/-- The entries of a standard fusion vector `simple a ⊗ simple b ⟶ simple c`: the entry at the basis
vector of the fusion channel `i` is `1` for the vector of `i`, and the others vanish. -/
@[simp]
theorem simpleTensorBasis_apply_default (a b c : ι) (i : Fin (N.N a b c))
    (w : (simple P a ⊗ simple P b).basis c) :
    simpleTensorBasis (P := P) a b c i c w default =
      if w = ⟨a, b, default, default, i⟩ then 1 else 0 := by
  have h := congrFun (homSimpleEquiv_simpleTensorBasis (P := P) a b c i) w
  rwa [homSimpleEquiv_apply, simpleTensorIndexEquiv_apply, Pi.single_apply] at h

/-- The left unit fusion channel is precisely the canonical model left unitor. -/
theorem simpleTensorBasis_unitLeft (a : ι) :
    simpleTensorBasis N.unit a a (N.unitLeft a) = (λ_ (simple P a)).hom := by
  apply (homSimpleEquiv (tensorObj (simple P N.unit) (simple P a)) a).injective
  rw [homSimpleEquiv_simpleTensorBasis]
  ext x
  rw [homSimpleEquiv_apply]
  rcases x with ⟨b, c, x, y, i⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  simp only [Subsingleton.elim x default, Subsingleton.elim y default,
    Subsingleton.elim i (N.unitLeft c)]
  have h : leftUnitorEquiv (simple P c) c
      ⟨N.unit, c, default, default, N.unitLeft c⟩ = default := Subsingleton.elim _ _
  simp [simpleTensorIndexEquiv, leftUnitor_hom_apply, h]

/-- The right unit fusion channel is precisely the canonical model right unitor. -/
theorem simpleTensorBasis_unitRight (a : ι) :
    simpleTensorBasis a N.unit a (N.unitRight a) = (ρ_ (simple P a)).hom := by
  apply (homSimpleEquiv (tensorObj (simple P a) (simple P N.unit)) a).injective
  rw [homSimpleEquiv_simpleTensorBasis]
  ext x
  rw [homSimpleEquiv_apply]
  rcases x with ⟨b, c, x, y, i⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  simp only [Subsingleton.elim x default, Subsingleton.elim y default,
    Subsingleton.elim i (N.unitRight b)]
  have h : rightUnitorEquiv (simple P b) b
      ⟨b, N.unit, default, default, N.unitRight b⟩ = default := Subsingleton.elim _ _
  simp [simpleTensorIndexEquiv, rightUnitor_hom_apply, h]

end TauCeti.FSymbols.Model
