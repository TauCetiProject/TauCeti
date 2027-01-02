/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.GeneralLinearGroup.TensorProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

import Mathlib.LinearAlgebra.TensorProduct.Matrix
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Kronecker products of invertible matrices

The Kronecker product gives the homomorphism from a product of general linear groups to the
one indexed by pairs (`Matrix.GeneralLinearGroup.kroneckerHom`), together with the induced
coordinate action on `m × n → R` (`Matrix.GeneralLinearGroup.kroneckerDistribMulAction`), where
`(g, h)` acts as `y ↦ g y hᵀ` on `m × n` matrices
(`Matrix.GeneralLinearGroup.of_curry_kroneckerHom_smul`); read along equivalences of the rows and
of the columns, the factors act through their reindexings
(`Matrix.GeneralLinearGroup.kroneckerHom_smul_equiv`).
For nonempty index types its kernel consists of the pairs of scalars `(z, z⁻¹)`
(`Matrix.GeneralLinearGroup.kroneckerHom_eq_one_iff`, `Matrix.GeneralLinearGroup.ker_kroneckerHom`),
since already for square matrices `A ⊗ₖ B = 1` forces `A` and `B` to be inverse scalars
(`Matrix.kronecker_eq_one_iff`). The kernel consists of the pairs acting trivially by `y ↦ g y hᵀ`
(`Matrix.GeneralLinearGroup.kroneckerHom_eq_one_iff_forall`).
It expresses the action on a tensor product in product-basis coordinates: under
`Matrix.GeneralLinearGroup.toLin`, `kroneckerHom` is the tensor product of automorphisms
(`Matrix.GeneralLinearGroup.toLin_kroneckerHom`).
Entrywise ring homomorphisms commute with it (`RingHom.map_kroneckerHom`), and its determinant is
`(det g₁)^|n| (det g₂)^|m|` (`Matrix.GeneralLinearGroup.det_kroneckerHom`).
If one factor is block diagonal, so is the product, along the induced splitting of the pairs
(`Matrix.GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_left`,
`Matrix.GeneralLinearGroup.kroneckerHom_reindexGL_fromBlocksGL_right`).
Exchanging the two factors of the index set exchanges the two arguments of `kroneckerHom`
(`Matrix.GeneralLinearGroup.kroneckerHom_smul_comp_swap`).
The Kronecker product of a finite family of invertible matrices is
`Matrix.GeneralLinearGroup.kroneckerPiHom`; for two factors it is `kroneckerHom`
(`Matrix.GeneralLinearGroup.reindexGL_kroneckerPiHom_finTwo`).
-/

public section

open scoped Kronecker

namespace Matrix.GeneralLinearGroup

section

variable {R S a b c d e : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype a] [Fintype c] (f : R →+* S)

/-- The transposed change of basis cancels on the identity factor of a mapped product. -/
theorem kronecker_transpose_mul_map_kronecker_one_mul_inv_transpose
    [Fintype b] [DecidableEq c]
    (P : Matrix d a S) (X : Matrix a b R) (Q : GL c S) (Z : Matrix b e S) :
    (P ⊗ₖ (Q : Matrix c c S)ᵀ) *
      ((X ⊗ₖ (1 : Matrix c c R)).map f * (Z ⊗ₖ (Q⁻¹ : GL c S).valᵀ)) =
      (P * (X.map f * Z)) ⊗ₖ 1 := by
  rw [← Matrix.mul_assoc, kronecker_transpose_mul_map_kronecker, transpose_one,
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, ← mul_kronecker_mul, ← transpose_mul, Units.inv_mul, transpose_one,
    Matrix.mul_assoc]

end

section

variable {R m n : Type*} [CommSemiring R] [DecidableEq m] [DecidableEq n] [Nonempty m]
  [Nonempty n]

/-- **Kronecker factorisations of the identity**: for nonempty `m` and `n`, the Kronecker product
`A ⊗ₖ B` of square matrices is the identity exactly when `A` is a scalar `z` and `B` is the
scalar `z⁻¹`, for a unit `z`. -/
theorem _root_.Matrix.kronecker_eq_one_iff {A : Matrix m m R} {B : Matrix n n R} :
    A ⊗ₖ B = 1 ↔ ∃ z : Rˣ, A = (z : R) • 1 ∧ B = ((z⁻¹ : Rˣ) : R) • 1 := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · -- the entries of `A ⊗ₖ B = 1` are the products `A k i * B l j = δ_{(k, l), (i, j)}`
    have H (k i : m) (l j : n) : A k i * B l j = if k = i ∧ l = j then 1 else 0 := by
      simpa [Matrix.one_apply, Prod.mk.injEq] using congrFun (congrFun h1 (k, l)) (i, j)
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨j₀⟩ := ‹Nonempty n›
    -- the entry `w = B j₀ j₀` is a unit, inverse to every diagonal entry of `A`
    have hw (i : m) : A i i * B j₀ j₀ = 1 := by simpa using H i i j₀ j₀
    set u : Rˣ := (IsUnit.of_mul_eq_one_right _ (hw i₀)).unit
    have hu : (u : R) = B j₀ j₀ := IsUnit.unit_spec _
    have hA (k i : m) : A k i = if k = i then ((u⁻¹ : Rˣ) : R) else 0 := by
      have hki : A k i = A k i * u * (u⁻¹ : Rˣ) := by rw [mul_assoc, Units.mul_inv, mul_one]
      rw [hki, hu, H k i j₀ j₀]
      split_ifs <;> simp_all
    have hB (l j : n) : B l j = if l = j then (u : R) else 0 := by
      have hlj : B l j = u * (A i₀ i₀ * B l j) := by
        rw [hA, ite_eq_left rfl, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hlj, H i₀ i₀ l j]
      split_ifs <;> simp_all
    refine ⟨u⁻¹, ?_, ?_⟩
    · ext k i
      rw [hA, smul_one_eq_diagonal, diagonal_apply]
    · ext l j
      rw [hB, smul_one_eq_diagonal, diagonal_apply, inv_inv]
  · rintro ⟨z, rfl, rfl⟩
    ext ⟨k, l⟩ ⟨i, j⟩
    simp only [kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj]

end

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- The Kronecker product of two invertible matrices, as a group homomorphism. -/
def kroneckerHom : GL m R × GL n R →* GL (m × n) R :=
  { toFun := fun g ↦ g.1.kronecker g.2
    map_one' := Units.ext one_kronecker_one
    map_mul' := fun g h ↦ Units.ext <|
      mul_kronecker_mul (g.1 : Matrix m m R) (h.1 : Matrix m m R)
        (g.2 : Matrix n n R) (h.2 : Matrix n n R) }

/-- The underlying matrix of `kroneckerHom` is the Kronecker product of the underlying matrices. -/
@[simp]
theorem coe_kroneckerHom (g : GL m R × GL n R) :
    (kroneckerHom g : Matrix (m × n) (m × n) R) =
      (g.1 : Matrix m m R) ⊗ₖ (g.2 : Matrix n n R) := (rfl)

/-- The action of `(g, h)` on families indexed by `m × n` is `y ↦ g y hᵀ` on the `m × n`
matrices. -/
theorem of_curry_kroneckerHom_smul (g : GL m R) (h : GL n R) (y : m × n → R) :
    of (Function.curry (kroneckerHom (g, h) • y)) =
      (g : Matrix m m R) * of (Function.curry y) * (h : Matrix n n R)ᵀ := by
  rw [Units.smul_def, smul_eq_mulVec, coe_kroneckerHom]
  -- `y` is `uncurry (of (curry y))` and `of (curry (uncurry Z))` is `Z` by definition
  -- (`Function.uncurry_curry`, `Function.curry_uncurry`, and `of` is the identity on functions).
  exact congrArg (fun v ↦ of (Function.curry v))
    (kronecker_mulVec_uncurry (g : Matrix m m R) (of (Function.curry y)) (h : Matrix n n R))

/-- **The kernel of the Kronecker product**: for nonempty `m` and `n`, the Kronecker product
`g ⊗ₖ h` is the identity exactly when `g` is a scalar `z` and `h` is the scalar `z⁻¹`
(`Matrix.kronecker_eq_one_iff`). Thus the pairs acting trivially on the `m × n` matrices by
`y ↦ g y hᵀ` (`Matrix.GeneralLinearGroup.of_curry_kroneckerHom_smul`) are the pairs `(z, z⁻¹)`. -/
theorem kroneckerHom_eq_one_iff [Nonempty m] [Nonempty n] {g : GL m R × GL n R} :
    kroneckerHom g = 1 ↔ ∃ z : Rˣ, g = (scalar m z, scalar n z⁻¹) := by
  rw [← Units.val_eq_one, coe_kroneckerHom, kronecker_eq_one_iff]
  refine exists_congr fun z ↦ ?_
  rw [Prod.ext_iff, ← Units.val_inj, ← Units.val_inj, coe_scalar, coe_scalar, scalar_apply,
    scalar_apply, smul_one_eq_diagonal, smul_one_eq_diagonal]

/-- The Kronecker product `g ⊗ₖ h` is the identity exactly when `(g, h)` acts trivially on the
`m × n` matrices by `X ↦ g X hᵀ` (`Matrix.GeneralLinearGroup.of_curry_kroneckerHom_smul`). -/
theorem kroneckerHom_eq_one_iff_forall {g : GL m R × GL n R} :
    kroneckerHom g = 1 ↔
      ∀ X : Matrix m n R, (g.1 : Matrix m m R) * X * (g.2 : Matrix n n R)ᵀ = X := by
  obtain ⟨g₁, g₂⟩ := g
  rw [← Units.val_eq_one, ext_iff_mulVec]
  refine ⟨fun h X ↦ ?_, fun h y ↦ ?_⟩
  · have := of_curry_kroneckerHom_smul g₁ g₂ (Function.uncurry X)
    rw [Units.smul_def, smul_eq_mulVec, h, one_mulVec] at this
    exact this.symm
  · have := of_curry_kroneckerHom_smul g₁ g₂ y
    rw [Units.smul_def, smul_eq_mulVec, h] at this
    rw [one_mulVec]
    exact congrArg Function.uncurry this

/-- **The kernel of the Kronecker product** is the group of pairs `(z, z⁻¹)` of scalars, for
nonempty `m` and `n`. -/
theorem ker_kroneckerHom [Nonempty m] [Nonempty n] :
    (kroneckerHom : GL m R × GL n R →* GL (m × n) R).ker =
      ((scalar m).prod ((scalar n).comp invMonoidHom)).range := by
  ext g
  rw [MonoidHom.mem_ker, kroneckerHom_eq_one_iff, MonoidHom.mem_range]
  exact exists_congr fun z ↦ eq_comm

section Block

open TauCeti

variable {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Kronecker products are block diagonal in the first factor**: along a splitting
`e : m₁ ⊕ m₂ ≃ m`, `diag(a₁, a₂) ⊗ b` is `diag(a₁ ⊗ b, a₂ ⊗ b)`, reindexed along the splitting
`(m₁ × n) ⊕ (m₂ × n) ≃ m × n`. -/
theorem kroneckerHom_reindexGL_fromBlocksGL_left (e : m₁ ⊕ m₂ ≃ m) (a₁ : GL m₁ R) (a₂ : GL m₂ R)
    (b : GL n R) :
    kroneckerHom (e.reindexGL R (fromBlocksGL (a₁, a₂)), b) =
      ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).reindexGL R
        (fromBlocksGL (kroneckerHom (a₁, b), kroneckerHom (a₂, b))) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  obtain ⟨i | i, rfl⟩ :=
    ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).surjective i <;>
  obtain ⟨j | j, rfl⟩ :=
    ((Equiv.sumProdDistrib m₁ m₂ n).symm.trans (e.prodCongr (.refl n))).surjective j <;>
  simp

/-- **Kronecker products are block diagonal in the second factor**: along a splitting
`e : m₁ ⊕ m₂ ≃ m`, `b ⊗ diag(a₁, a₂)` is `diag(b ⊗ a₁, b ⊗ a₂)`, reindexed along the splitting
`(n × m₁) ⊕ (n × m₂) ≃ n × m`. -/
theorem kroneckerHom_reindexGL_fromBlocksGL_right (e : m₁ ⊕ m₂ ≃ m) (a₁ : GL m₁ R) (a₂ : GL m₂ R)
    (b : GL n R) :
    kroneckerHom (b, e.reindexGL R (fromBlocksGL (a₁, a₂))) =
      ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).reindexGL R
        (fromBlocksGL (kroneckerHom (b, a₁), kroneckerHom (b, a₂))) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  obtain ⟨i | i, rfl⟩ :=
    ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).surjective i <;>
  obtain ⟨j | j, rfl⟩ :=
    ((Equiv.prodSumDistrib n m₁ m₂).symm.trans ((Equiv.refl n).prodCongr e)).surjective j <;>
  simp

end Block

/-- The distributive action of a monoid `G` on `m × n → R` induced by a pair of matrix
representations `σ : G →* GL m R` and `ρ : G →* GL n R` via `kroneckerHom`. -/
@[instance_reducible]
def kroneckerDistribMulAction {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R) :
    DistribMulAction G (m × n → R) :=
  DistribMulAction.compHom (m × n → R)
    (Matrix.mulVecModuleEnd.comp
      ((Units.coeHom (Matrix (m × n) (m × n) R)).comp (kroneckerHom.comp (σ.prod ρ))))

/-- Evaluating `kroneckerDistribMulAction` applies the Kronecker product matrix by `mulVec`. -/
@[simp]
theorem kroneckerDistribMulAction_smul {G : Type*} [Monoid G] (σ : G →* GL m R) (ρ : G →* GL n R)
    (g : G) (w : m × n → R) :
    letI := kroneckerDistribMulAction σ ρ
    g • w = ((σ g : Matrix m m R) ⊗ₖ (ρ g : Matrix n n R)) *ᵥ w := by
  simp [MulAction.compHom_smul_def, Matrix.mulVecModuleEnd]

/-- The coordinate action `kroneckerDistribMulAction` commutes with scalar multiplication by
`R`. -/
theorem kroneckerDistribMulAction_smulCommClass {G : Type*} [Monoid G] (σ : G →* GL m R)
    (ρ : G →* GL n R) :
    letI := kroneckerDistribMulAction σ ρ
    SMulCommClass R G (m × n → R) := by
  let := kroneckerDistribMulAction σ ρ
  exact ⟨fun _ _ _ ↦ by simp [Matrix.mulVec_smul]⟩

/-- Exchanging the factors of the index set carries `(g, h)` to `(h, g)`. -/
theorem kroneckerHom_smul_comp_swap (g : GL m R) (h : GL n R) (x : n × m → R) :
    (kroneckerHom (h, g) • x) ∘ Prod.swap = kroneckerHom (g, h) • (x ∘ Prod.swap) := by
  ext ⟨i, j⟩
  simp only [Function.comp_apply, Units.smul_def, Matrix.smul_eq_mulVec, coe_kroneckerHom,
    mulVec, dotProduct, Prod.swap_prod_mk]
  exact Fintype.sum_equiv (Equiv.prodComm n m) _ _ fun p ↦ by simp [mul_comm]

section Pi

variable {R S : Type*} [CommSemiring R] [Fintype S] [DecidableEq S] {m : S → Type*}
  [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)]

variable (R m) in
/-- **The Kronecker product of a finite family of invertible matrices**, as a group homomorphism. -/
def kroneckerPiHom : (∀ s, GL (m s) R) →* GL (∀ s, m s) R :=
  (Matrix.kroneckerPiHom fun s ↦
    (Units.coeHom (Matrix (m s) (m s) R)).comp (Pi.evalMonoidHom (fun s ↦ GL (m s) R) s)).toHomUnits

/-- The underlying matrix of `kroneckerPiHom` is the Kronecker product of the underlying
matrices. -/
@[simp]
theorem coe_kroneckerPiHom (g : ∀ s, GL (m s) R) :
    (kroneckerPiHom R m g : Matrix (∀ s, m s) (∀ s, m s) R) =
      kroneckerPi fun s ↦ (g s : Matrix (m s) (m s) R) := by
  simp [kroneckerPiHom]

/-- For two factors, `kroneckerPiHom` is `kroneckerHom`, up to the bijection of the index sets. -/
theorem reindexGL_kroneckerPiHom_finTwo {m : Fin 2 → Type*} [∀ s, Fintype (m s)]
    [∀ s, DecidableEq (m s)] (g : ∀ s, GL (m s) R) :
    (piFinTwoEquiv m).reindexGL R (kroneckerPiHom R m g) = kroneckerHom (g 0, g 1) :=
  Units.ext <| by
    rw [Equiv.coe_reindexGL, coe_kroneckerPiHom, coe_kroneckerHom, ← Matrix.reindex_apply,
      reindex_kroneckerPi_finTwo]

end Pi

section CommRing

variable {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under `Matrix.GeneralLinearGroup.toLin`, a Kronecker product of invertible matrices is the
tensor product automorphism, transported along the identification of the tensor product of the
standard bases with the standard basis of `m × n → R`. -/
theorem toLin_kroneckerHom (g : GL m R) (h : GL n R) :
    toLin (kroneckerHom (g, h)) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        ((Pi.basisFun R m).tensorProduct (Pi.basisFun R n)).equivFun
        (LinearMap.GeneralLinearGroup.tensorProduct (toLin g) (toLin h)) := by
  let b := (Pi.basisFun R m).tensorProduct (Pi.basisFun R n)
  apply Units.ext
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  have hcoord (A : Matrix (m × n) (m × n) R) :
      A.mulVecLin (b.equivFun x) = b.equivFun (Matrix.toLin b b A x) := by
    simpa only [Matrix.mulVecLin_apply, Module.Basis.equivFun_apply] using
      (Matrix.repr_toLin b b A x).symm
  rw [coe_toLin, coe_kroneckerHom, hcoord]
  rw [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  simp [b, LinearMap.GeneralLinearGroup.coe_tensorProduct, Matrix.toLin_kronecker,
    Matrix.toLin_eq_toLin', Matrix.toLin'_apply', coe_toLin]

end CommRing

/-- The determinant of the Kronecker product of `g₁ ∈ GL_m(R)` and `g₂ ∈ GL_n(R)` is
`(det g₁)^|n| (det g₂)^|m|`. -/
@[simp] theorem det_kroneckerHom {R : Type*} [CommRing R] (g : GL m R × GL n R) :
    GeneralLinearGroup.det (kroneckerHom g) =
      GeneralLinearGroup.det g.1 ^ Fintype.card n * GeneralLinearGroup.det g.2 ^ Fintype.card m :=
  Units.ext (by simp [val_det_apply, det_kronecker])

end Matrix.GeneralLinearGroup

namespace RingHom

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Entrywise application of a ring homomorphism commutes with Kronecker products of invertible
matrices. -/
@[simp]
theorem map_kroneckerHom {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (g : GL m A × GL n A) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := m × n))) (GeneralLinearGroup.kroneckerHom g) =
      GeneralLinearGroup.kroneckerHom (Units.map (MonoidHom.ofClass (f.mapMatrix (m := m))) g.1,
        Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) g.2) :=
  Units.ext <| by simp [map_kronecker]

/-- Entrywise application of a ring homomorphism commutes with Kronecker products of finite families
of invertible matrices. -/
@[simp]
theorem map_kroneckerPiHom {A B S : Type*} [CommSemiring A] [CommSemiring B] [Fintype S]
    [DecidableEq S] {m : S → Type*} [∀ s, Fintype (m s)] [∀ s, DecidableEq (m s)] (f : A →+* B)
    (g : ∀ s, GL (m s) A) :
    Units.map (MonoidHom.ofClass (f.mapMatrix (m := ∀ s, m s)))
        (GeneralLinearGroup.kroneckerPiHom A m g) =
      GeneralLinearGroup.kroneckerPiHom B m fun s ↦
        Units.map (MonoidHom.ofClass (f.mapMatrix (m := m s))) (g s) :=
  Units.ext <| by simp [map_kroneckerPi]

end RingHom

namespace Matrix.GeneralLinearGroup

variable {R S m n : Type*} [CommRing R] [CommRing S] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- With the rows read along `e : l ≃ m` and the columns along `e' : l' ≃ n`, the action of `(g, h)`
on `m × n` vectors is `y ↦ g y hᵀ` on `l × l'` matrices, for `g` and `h` reindexed by `e` and
`e'`. -/
theorem kroneckerHom_smul_equiv {l l' : Type*} [Fintype l] [DecidableEq l] [Fintype l']
    [DecidableEq l'] (e : l ≃ m) (e' : l' ≃ n) (g : GL m R) (h : GL n R) (y : Matrix l l' R) :
    kroneckerHom (g, h) • (fun p ↦ y (e.symm p.1) (e'.symm p.2) : m × n → R) =
      fun p ↦ ((GeneralLinearGroup.reindex R e.symm g).val * y *
        (GeneralLinearGroup.reindex R e'.symm h).valᵀ) (e.symm p.1) (e'.symm p.2) := by
  have key := of_curry_kroneckerHom_smul g h fun p : m × n ↦ y (e.symm p.1) (e'.symm p.2)
  have hy : of (Function.curry fun p : m × n ↦ y (e.symm p.1) (e'.symm p.2)) =
      y.submatrix e.symm e'.symm := by
    ext
    simp
  have hg : g.val = (GeneralLinearGroup.reindex R e.symm g).val.submatrix e.symm e.symm := by
    simp
  have hh : h.valᵀ = (GeneralLinearGroup.reindex R e'.symm h).valᵀ.submatrix e'.symm e'.symm := by
    simp
  rw [hy, hg, hh, submatrix_mul_equiv, submatrix_mul_equiv] at key
  funext p
  simpa using congrFun₂ key p.1 p.2

/-- The general linear group map takes a Kronecker product to the Kronecker product of the
mapped factors. -/
@[simp] theorem map_kroneckerHom (f : R →+* S) (P : GL m R × GL n R) :
    map f (kroneckerHom P) = kroneckerHom (map f P.1, map f P.2) := by
  simp only [map_eq_unitsMap, RingHom.map_kroneckerHom]

/-- The general linear group map takes the Kronecker product of a finite family to the Kronecker
product of the mapped factors. -/
@[simp] theorem map_kroneckerPiHom {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (f : R →+* S) (g : ∀ i, GL (m i) R) :
    map f (kroneckerPiHom R m g) = kroneckerPiHom S m fun i ↦ map f (g i) := by
  simp only [map_eq_unitsMap, RingHom.map_kroneckerPiHom]

end Matrix.GeneralLinearGroup
