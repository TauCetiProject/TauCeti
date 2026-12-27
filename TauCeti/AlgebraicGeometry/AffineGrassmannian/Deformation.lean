/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# First-order deformations of Laurent-series lattices

Let `R` be a commutative ring, `A` a commutative `R`-algebra and `Λ ⊆ A⸨X⸩ⁿ` a lattice. For a matrix
`N` over `A⸨X⸩`, the matrix `1 + εN` over the Laurent series of the dual numbers `A[ε]` is
invertible, with inverse `1 - εN`. This file studies the lattice `(1 + εN) Λ` over `A[ε]`, a
first-order deformation of `Λ`: its base change along `ε ↦ 0` is `Λ`.

Every Laurent series over `A[ε]` is `x + ε y` for unique series `x` and `y` over `A`. In these
coordinates `(1 + εN) Λ` consists of the vectors `u + ε v` with `u ∈ Λ` and `v - N u ∈ Λ`. Therefore
`N` and `N'` give the same deformation exactly when `N - N'` maps `Λ` to itself. Because lattices
are projective, all lattices over `A[ε]` with reduction `Λ` are of this form. This describes the
tangent space of the lattice functor at `Λ` as the quotient of the matrices over `A⸨X⸩` by those
which preserve `Λ`.

The dual numbers enter as the object `TauCeti.AffineGrassmannian.dualNumber A` of the category of
commutative `R`-algebras, on which the lattice functor is defined.

## Main definitions

* `TauCeti.AffineGrassmannian.oneAddLoop φ he N`: the matrix `1 + eN` for a ring homomorphism
  `φ : A → B` and an element `e` of `B` with `e * e = 0`.
* `TauCeti.AffineGrassmannian.dualSeries x y`: the Laurent series `x + ε y`.
* `TauCeti.AffineGrassmannian.latticeDeformation Λ N`: the deformation `(1 + εN) Λ`.

## Main results

* `TauCeti.AffineGrassmannian.dualSeries_mem_latticeDeformation_iff`: the vectors of `(1 + εN) Λ`.
* `TauCeti.AffineGrassmannian.latticeDeformation_eq_latticeDeformation_iff`: when two matrices give
  the same deformation.
* `TauCeti.AffineGrassmannian.exists_latticeDeformation_eq`: every lattice over the dual
  numbers is of the form `(1 + εN) Λ` for its reduction `Λ`.
* `TauCeti.AffineGrassmannian.latticeDeformation_smul`: translation by `g` conjugates `N` by `g`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.2, where tangent vectors of affine
  Grassmannians are written in this way.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017), §1.1.
-/

public section

open CategoryTheory Matrix TauCeti.ProjectiveLattice
open TauCeti.LaurentSeries (lattice)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

/-! ### The loops `1 + eN` -/

section Loop

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {e : B} {n : ℕ}

/-- The constant series `e` has square zero if `e` has. -/
private theorem single_zero_mul_single_zero_eq_zero (he : e * e = 0) :
    (HahnSeries.single 0 e * HahnSeries.single 0 e : B⸨X⸩) = 0 := by
  rw [HahnSeries.single_mul_single, he, map_zero]

/-- The product of two matrices divisible by `e` vanishes if `e` has square zero. -/
private theorem single_smul_mul_single_smul (he : e * e = 0) (M M' : Matrix (Fin n) (Fin n) B⸨X⸩) :
    ((HahnSeries.single 0 e : B⸨X⸩) • M) * ((HahnSeries.single 0 e : B⸨X⸩) • M') = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, single_zero_mul_single_zero_eq_zero he,
    zero_smul]

/-- The invertible matrix `1 + eN` over `B⸨X⸩`, for a ring homomorphism `φ : A → B`, a matrix `N`
over `A⸨X⸩` and an element `e` of `B` with `e * e = 0`. Its inverse is `1 - eN`. -/
noncomputable def oneAddLoop (he : e * e = 0) (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    GL (Fin n) B⸨X⸩ where
  val := 1 + (HahnSeries.single 0 e : B⸨X⸩) • N.map (HahnSeries.mapRingHom φ)
  inv := 1 - (HahnSeries.single 0 e : B⸨X⸩) • N.map (HahnSeries.mapRingHom φ)
  val_inv := by
    rw [add_mul, mul_sub, mul_sub, single_smul_mul_single_smul he]
    simp
  inv_val := by
    rw [sub_mul, mul_add, mul_add, single_smul_mul_single_smul he]
    simp

variable (he : e * e = 0)

/-- The underlying matrix of `oneAddLoop φ he N` is `1 + eN`. -/
theorem coe_oneAddLoop (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    (oneAddLoop φ he N : Matrix (Fin n) (Fin n) B⸨X⸩) =
      1 + (HahnSeries.single 0 e : B⸨X⸩) • N.map (HahnSeries.mapRingHom φ) :=
  (rfl)

/-- The matrix `N = 0` gives the identity. -/
@[simp]
theorem oneAddLoop_zero : oneAddLoop φ he (0 : Matrix (Fin n) (Fin n) A⸨X⸩) = 1 := by
  ext1
  simp [coe_oneAddLoop]

/-- `1 + e(N + N')` is the product of `1 + eN` and `1 + eN'`. -/
theorem oneAddLoop_add (N N' : Matrix (Fin n) (Fin n) A⸨X⸩) :
    oneAddLoop φ he (N + N') = oneAddLoop φ he N * oneAddLoop φ he N' := by
  ext1
  rw [Units.val_mul, coe_oneAddLoop, coe_oneAddLoop, coe_oneAddLoop,
    Matrix.map_add _ (map_add _), smul_add, add_mul, mul_add, mul_add,
    single_smul_mul_single_smul he, one_mul, mul_one, one_mul, add_zero, add_comm (_ • _),
    add_assoc]

/-- `1 - eN` is the inverse of `1 + eN`. -/
theorem oneAddLoop_neg (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    oneAddLoop φ he (-N) = (oneAddLoop φ he N)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← oneAddLoop_add, neg_add_cancel, oneAddLoop_zero]

/-- The determinant of `1 + eN` is `1 + e tr N`. -/
theorem det_oneAddLoop (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    (oneAddLoop φ he N : Matrix (Fin n) (Fin n) B⸨X⸩).det =
      1 + HahnSeries.single 0 e * HahnSeries.mapRingHom φ N.trace := by
  rw [coe_oneAddLoop, det_one_add_smul, sq, single_zero_mul_single_zero_eq_zero he, mul_zero,
    add_zero, mul_comm, AddMonoidHom.map_trace]

/-- A ring homomorphism which kills `e` maps `1 + eN` to the identity. -/
theorem map_oneAddLoop_eq_one {C : Type*} [CommRing C] (ψ : B →+* C) (hψ : ψ e = 0)
    (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    GeneralLinearGroup.map (HahnSeries.mapRingHom ψ) (oneAddLoop φ he N) = 1 := by
  ext i j : 2
  rw [GeneralLinearGroup.map_apply, coe_oneAddLoop]
  have hψ' : HahnSeries.mapRingHom ψ (HahnSeries.single (0 : ℤ) e) = 0 := by ext; simp [hψ]
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hψ', zero_mul, add_zero,
    Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `1 + e g N g⁻¹` is the conjugate of `1 + eN` by the image of `g`. -/
theorem oneAddLoop_conj (g : GL (Fin n) A⸨X⸩) (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    oneAddLoop φ he ((g : Matrix (Fin n) (Fin n) A⸨X⸩) * N *
        ((g⁻¹ : GL (Fin n) A⸨X⸩) : Matrix (Fin n) (Fin n) A⸨X⸩)) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom φ) g * oneAddLoop φ he N *
        (GeneralLinearGroup.map (HahnSeries.mapRingHom φ) g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  ext1
  have h (M : GL (Fin n) A⸨X⸩) : (GeneralLinearGroup.map
      (HahnSeries.mapRingHom (Γ := ℤ) φ) M : Matrix (Fin n) (Fin n) B⸨X⸩) =
        (M : Matrix (Fin n) (Fin n) A⸨X⸩).map (HahnSeries.mapRingHom φ) := by
    ext1 i j
    simp
  rw [Units.val_mul, Units.val_mul, coe_oneAddLoop, coe_oneAddLoop, h, add_mul, one_mul,
    mul_add, mul_one, Matrix.smul_mul, ← Matrix.map_mul, mul_assoc, Units.inv_mul, mul_one,
    Matrix.mul_smul, ← Matrix.map_mul]

/-- The matrix `1 + eN` maps the vector `v + e w` to `v + e (w + N v)`. -/
theorem oneAddLoop_mulVec (N : Matrix (Fin n) (Fin n) A⸨X⸩) (v w : Fin n → A⸨X⸩) :
    (oneAddLoop φ he N : Matrix (Fin n) (Fin n) B⸨X⸩) *ᵥ
        (fun i ↦ HahnSeries.mapRingHom φ (v i) +
          HahnSeries.single 0 e * HahnSeries.mapRingHom φ (w i)) =
      fun i ↦ HahnSeries.mapRingHom φ (v i) +
        HahnSeries.single 0 e * HahnSeries.mapRingHom φ (w i + (N *ᵥ v) i) := by
  have hv (v : Fin n → A⸨X⸩) (i : Fin n) : (N.map (HahnSeries.mapRingHom φ) *ᵥ
      fun i ↦ HahnSeries.mapRingHom φ (v i)) i = HahnSeries.mapRingHom φ ((N *ᵥ v) i) :=
    (RingHom.map_mulVec _ N v i).symm
  have hvw : (fun i ↦ HahnSeries.mapRingHom φ (v i) +
      HahnSeries.single 0 e * HahnSeries.mapRingHom φ (w i)) =
        (fun i ↦ HahnSeries.mapRingHom φ (v i)) +
          (HahnSeries.single 0 e : B⸨X⸩) • fun i ↦ HahnSeries.mapRingHom φ (w i) := by
    ext1 i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hvw]
  ext1 i
  rw [coe_oneAddLoop, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, hv, smul_eq_mul, map_add]
  linear_combination (HahnSeries.mapRingHom φ ((N *ᵥ w) i)) *
    single_zero_mul_single_zero_eq_zero he

end Loop

/-! ### Dual numbers as an object of the category of algebras -/

variable {R : Type u} [CommRing R] {n : ℕ} {A : CommAlgCat.{u} R}

/-- The dual numbers `A[ε]` over a commutative `R`-algebra `A`, as an object of the category of
commutative `R`-algebras. This is `CommAlgCat.sqZeroExt A A`. It is not reducible, so that Laurent
series over `A[ε]` are treated like Laurent series over any other algebra and elaboration does not
unfold the dual numbers. -/
@[expose] def dualNumber (A : CommAlgCat.{u} R) : CommAlgCat.{u} R :=
  CommAlgCat.sqZeroExt A A

variable (A) in
/-- The inclusion of `A` in its dual numbers, as a morphism of algebras. -/
def toDualNumber : A ⟶ dualNumber A :=
  CommAlgCat.sqZeroExtInl A A

variable (A) in
/-- The reduction of the dual numbers modulo `ε`, as a morphism of algebras. -/
def ofDualNumber : dualNumber A ⟶ A :=
  CommAlgCat.sqZeroExtFst A A

/-- The inclusion of `A` in its dual numbers is a section of the reduction modulo `ε`. -/
@[reassoc (attr := simp)]
theorem toDualNumber_comp_ofDualNumber : toDualNumber A ≫ ofDualNumber A = 𝟙 A :=
  CommAlgCat.sqZeroExtInl_fst

variable (R) in
/-- Over the base ring itself, the inclusion in the dual numbers is the structure map. -/
theorem toDualNumber_hom_toRingHom_eq_algebraMap :
    (toDualNumber (.of R R)).hom.toRingHom = algebraMap R (dualNumber (.of R R)) := (rfl)

/-- The element `ε` of the dual numbers. -/
def eps (A : CommAlgCat.{u} R) : dualNumber A :=
  (DualNumber.eps : DualNumber A)

/-- `ε` has square zero. -/
theorem eps_mul_eps : eps A * eps A = 0 := DualNumber.eps_mul_eps

/-- The reduction modulo `ε` of an element of `A` is this element. -/
@[simp]
theorem ofDualNumber_toDualNumber (a : A) :
    (ofDualNumber A).hom ((toDualNumber A).hom a) = a := (rfl)

/-- The reduction modulo `ε` kills `ε`. -/
@[simp]
theorem ofDualNumber_eps : (ofDualNumber A).hom (eps A) = 0 := (rfl)

/-- The elements `a` and `b` of `A` are determined by the dual number `a + ε b`. -/
theorem toDualNumber_add_eps_mul_inj {a b a' b' : A} :
    (toDualNumber A).hom a + eps A * (toDualNumber A).hom b =
      (toDualNumber A).hom a' + eps A * (toDualNumber A).hom b' ↔ a = a' ∧ b = b' := by
  have h : (TrivSqZeroExt.inl a + DualNumber.eps * TrivSqZeroExt.inl b : DualNumber A) =
      TrivSqZeroExt.inl a' + DualNumber.eps * TrivSqZeroExt.inl b' ↔ a = a' ∧ b = b' := by
    simp [TrivSqZeroExt.ext_iff]
  -- The two morphisms and `eps` are by definition given by `inl` and `DualNumber.eps`.
  exact h

/-- The coefficient of `ε` of a dual number. -/
private def sndDualNumber (A : CommAlgCat.{u} R) : dualNumber A →+ A :=
  (TrivSqZeroExt.sndHom A A).toAddMonoidHom

/-- A dual number is the sum of its reduction and `ε` times its coefficient of `ε`. -/
private theorem toDualNumber_ofDualNumber_add (z : dualNumber A) :
    (toDualNumber A).hom ((ofDualNumber A).hom z) +
      eps A * (toDualNumber A).hom (sndDualNumber A z) = z := by
  have h (z : DualNumber A) : (TrivSqZeroExt.inl z.fst + DualNumber.eps * TrivSqZeroExt.inl z.snd :
      DualNumber A) = z := by
    ext <;> simp
  -- The morphisms and `eps` are by definition given by `inl`, `fst` and `DualNumber.eps`.
  exact h z

/-! ### Laurent series over the dual numbers -/

/-- The Laurent series `x + ε y` over the dual numbers. -/
noncomputable def dualSeries (x y : A⸨X⸩) : (dualNumber A)⸨X⸩ :=
  HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom x +
    HahnSeries.single 0 (eps A) * HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom y

/-- The definition of the Laurent series `x + ε y`. -/
theorem dualSeries_def (x y : A⸨X⸩) : dualSeries x y =
    HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom x +
      HahnSeries.single 0 (eps A) * HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom y :=
  (rfl)

/-- The coefficients of `x + ε y`. -/
@[simp]
theorem coeff_dualSeries (x y : A⸨X⸩) (l : ℤ) : (dualSeries x y).coeff l =
    (toDualNumber A).hom (x.coeff l) + eps A * (toDualNumber A).hom (y.coeff l) := by
  rw [dualSeries, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul]
  simp

/-- Every Laurent series over the dual numbers is of the form `x + ε y`. -/
theorem exists_dualSeries_eq (z : (dualNumber A)⸨X⸩) : ∃ x y : A⸨X⸩, dualSeries x y = z := by
  refine ⟨HahnSeries.mapRingHom (ofDualNumber A).hom.toRingHom z, z.map (sndDualNumber A), ?_⟩
  ext l
  simpa using toDualNumber_ofDualNumber_add (z.coeff l)

/-- The series `x` and `y` are determined by `x + ε y`. -/
theorem dualSeries_inj {x y x' y' : A⸨X⸩} :
    dualSeries x y = dualSeries x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have h (l : ℤ) := congrArg (HahnSeries.coeff · l) h
  simp only [coeff_dualSeries, toDualNumber_add_eps_mul_inj] at h
  exact ⟨by ext l; exact (h l).1, by ext l; exact (h l).2⟩

/-- `x + ε y` lies in `X^m A[ε]⟦X⟧` exactly when `x` and `y` lie in `X^m A⟦X⟧`. -/
@[simp]
theorem dualSeries_mem_lattice_iff {x y : A⸨X⸩} {m : ℤ} :
    dualSeries x y ∈ lattice (dualNumber A) (dualNumber A) m ↔
      x ∈ lattice A A m ∧ y ∈ lattice A A m := by
  simp only [LaurentSeries.mem_lattice_iff, coeff_dualSeries, ← forall₂_and]
  refine forall₂_congr fun l _ ↦ ?_
  simpa using toDualNumber_add_eps_mul_inj (a := x.coeff l) (b := y.coeff l) (a' := 0) (b' := 0)

variable {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} {N N' : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- The product of `x + ε y` and `x' + ε y'`. -/
theorem dualSeries_mul (x y x' y' : A⸨X⸩) :
    dualSeries x y * dualSeries x' y' = dualSeries (x * x') (x * y' + y * x') := by
  simp only [dualSeries, map_mul, map_add]
  linear_combination HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom y *
    HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom y' *
      single_zero_mul_single_zero_eq_zero (eps_mul_eps (A := A))

/-- The sum of `x + ε y` and `x' + ε y'`. -/
theorem dualSeries_add (x y x' y' : A⸨X⸩) :
    dualSeries x y + dualSeries x' y' = dualSeries (x + x') (y + y') := by
  simp only [dualSeries, map_add]
  ring

/-- **The determinant of a matrix `P + εQ`.** The coefficient of `ε` is the sum over the rows `a` of
the determinants of `P` with the row `a` replaced by the row `a` of `Q`. -/
theorem det_dualSeries {r : ℕ} (P Q : Matrix (Fin r) (Fin r) A⸨X⸩) :
    (of fun a b ↦ dualSeries (P a b) (Q a b)).det =
      dualSeries P.det (∑ a, (P.updateRow a (Q a)).det) := by
  let φ := HahnSeries.mapRingHom (Γ := ℤ) (toDualNumber A).hom.toRingHom
  have hM : (of fun a b ↦ dualSeries (P a b) (Q a b)) =
      φ.mapMatrix P + (HahnSeries.single 0 (eps A) : (dualNumber A)⸨X⸩) • φ.mapMatrix Q := by
    ext1 a b
    simp [dualSeries_def, φ]
  rw [hM, det_add_smul_of_mul_self_eq_zero
    (single_zero_mul_single_zero_eq_zero eps_mul_eps), dualSeries_def, RingHom.map_det, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RingHom.map_det]
  congr 1
  ext i j : 2
  by_cases h : i = a <;> simp [h, φ]

/-- Multiplication of `u + ε v` by `ε`. -/
private theorem C_eps_smul_dualSeries (u v : Fin n → A⸨X⸩) :
    PowerSeries.C (eps A) • (fun i ↦ dualSeries (u i) (v i)) = fun i ↦ dualSeries 0 (u i) := by
  ext1 i
  have he : (HahnSeries.single 0 (eps A) : (dualNumber A)⸨X⸩) = dualSeries 0 1 := by
    simp [dualSeries]
  rw [Pi.smul_apply, Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, he, dualSeries_mul]
  simp

/-- Lattices over the dual numbers are stable under multiplication by power series over `A`. -/
private theorem dualSeries_smul_mem {Λ' : (latticeFunctor R n).obj (dualNumber A)} (p : A⟦X⟧)
    {u v : Fin n → A⸨X⸩} (h : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ') :
    (fun i ↦ dualSeries ((p • u) i) ((p • v) i)) ∈ Λ' := by
  convert SMulMemClass.smul_mem (PowerSeries.map (toDualNumber A).hom.toRingHom p) h using 1
  ext1 i
  have hp : HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (toDualNumber A).hom.toRingHom p) =
      dualSeries (HahnSeries.ofPowerSeries ℤ _ p) 0 := by
    rw [dualSeries, map_zero, mul_zero, add_zero]
    exact (DFunLike.congr_fun (LaurentSeries.mapRingHom_comp_algebraMap _) p).symm
  simp only [Pi.smul_apply, Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap, hp,
    dualSeries_mul, zero_mul, add_zero]

/-- Addition of vectors of the form `u + ε v` in a lattice. -/
private theorem dualSeries_add_mem {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u v u' v' : Fin n → A⸨X⸩} (h : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ')
    (h' : (fun i ↦ dualSeries (u' i) (v' i)) ∈ Λ') :
    (fun i ↦ dualSeries ((u + u') i) ((v + v') i)) ∈ Λ' := by
  convert add_mem h h' using 1
  exact funext fun i ↦ (dualSeries_add _ _ _ _).symm

/-- The reduction modulo `ε` of a vector `u + ε v` of a lattice lies in the reduction of the
lattice. -/
theorem mem_latticeMap_ofDualNumber {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u v : Fin n → A⸨X⸩} (h : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ') :
    u ∈ latticeMap n (ofDualNumber A) Λ' := by
  convert mapRingHom_mem_latticeMap n (ofDualNumber A) h using 1
  ext i l
  simp

/-- Every vector of the reduction modulo `ε` of a lattice lifts to a vector of the lattice. -/
theorem exists_dualSeries_mem_of_mem_latticeMap {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u : Fin n → A⸨X⸩} (hu : u ∈ latticeMap n (ofDualNumber A) Λ') :
    ∃ v : Fin n → A⸨X⸩, (fun i ↦ dualSeries (u i) (v i)) ∈ Λ' := by
  rw [← mem_toSubmodule, toSubmodule_latticeMap] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    choose x y hxy using fun i ↦ exists_dualSeries_eq (A := A) (w i)
    obtain rfl : _ = w := funext hxy
    refine ⟨y, ?_⟩
    convert SetLike.mem_coe.mp hw using 3
    ext l
    simp
  | zero => exact ⟨0, by convert zero_mem Λ' using 1; ext1 i; simp [dualSeries]⟩
  | add u u' _ _ h h' =>
    obtain ⟨v, hv⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨v + v', dualSeries_add_mem hv hv'⟩
  | smul p u _ h =>
    obtain ⟨v, hv⟩ := h
    exact ⟨p • v, dualSeries_smul_mem p hv⟩

/-- A vector `ε w` lies in a lattice over the dual numbers exactly when `w` lies in the reduction of
the lattice modulo `ε`. This uses that the lattice is projective. -/
theorem dualSeries_zero_mem_iff {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {w : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries 0 (w i)) ∈ Λ' ↔ w ∈ latticeMap n (ofDualNumber A) Λ' := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  swap
  · obtain ⟨v, hv⟩ := exists_dualSeries_mem_of_mem_latticeMap hw
    exact C_eps_smul_dualSeries w v ▸ SMulMemClass.smul_mem (PowerSeries.C (eps A)) hv
  -- A power series killed by `ε` is a multiple of `ε`.
  have hdiv (c : (dualNumber A)⟦X⟧) (hc : PowerSeries.C (eps A) * c = 0) :
      ∃ d, PowerSeries.C (eps A) * d = c := by
    have h (l : ℕ) : ∃ b, eps A * b = PowerSeries.coeff l c := by
      have h0 := congrArg (PowerSeries.coeff l) hc
      rw [PowerSeries.coeff_C_mul, map_zero,
        ← toDualNumber_ofDualNumber_add (PowerSeries.coeff l c), mul_add,
        ← mul_assoc, eps_mul_eps, zero_mul, add_zero] at h0
      have h1 := (toDualNumber_add_eps_mul_inj (A := A) (a := 0) (a' := 0) (b' := 0)).mp
        (by simpa using h0)
      exact ⟨_, by simpa [h1.2] using toDualNumber_ofDualNumber_add (PowerSeries.coeff l c)⟩
    choose b hb using h
    exact ⟨.mk b, by ext l; simp [hb]⟩
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective (dualNumber A)⟦X⟧ Λ'.toSubmodule).out
  let x : Λ'.toSubmodule := ⟨_, hw⟩
  have hx : PowerSeries.C (eps A) • x = 0 := by
    ext1
    exact (C_eps_smul_dualSeries _ _).trans (by ext1 i; simp [dualSeries])
  choose d hd using fun l ↦ hdiv (s x l) (by
    rw [← smul_eq_mul, ← smul_apply, ← map_smul, hx, map_zero, zero_apply])
  let z : Λ'.toSubmodule := ∑ l ∈ (s x).support, d l • l
  have hz : PowerSeries.C (eps A) • z = x := by
    conv_rhs => rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [z, Finset.smul_sum, smul_smul, hd, id]
  choose u v huv using fun i ↦ exists_dualSeries_eq (A := A) (z.val i)
  have hz' : (fun i ↦ dualSeries 0 (u i)) = fun i ↦ dualSeries 0 (w i) := by
    rw [← C_eps_smul_dualSeries u v, funext huv]
    exact congrArg Subtype.val hz
  have huw : u = w := funext fun i ↦ (dualSeries_inj.mp (congrFun hz' i)).2
  exact huw ▸ mem_latticeMap_ofDualNumber (v := v) (funext huv ▸ z.property)

/-- A vector `u + ε v` lies in the constant deformation of `Λ` exactly when `u` and `v` lie in
`Λ`. -/
theorem dualSeries_mem_latticeMap_iff {u v : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries (u i) (v i)) ∈ latticeMap n (toDualNumber A) Λ ↔ u ∈ Λ ∧ v ∈ Λ := by
  have hΛ : latticeMap n (ofDualNumber A) (latticeMap n (toDualNumber A) Λ) = Λ := by
    rw [← latticeMap_comp, toDualNumber_comp_ofDualNumber, latticeMap_id]
  have h0 {u : Fin n → A⸨X⸩} (hu : u ∈ Λ) :
      (fun i ↦ dualSeries (u i) 0) ∈ latticeMap n (toDualNumber A) Λ := by
    simpa [dualSeries] using mapRingHom_mem_latticeMap n (toDualNumber A) hu
  have hsub (hu : u ∈ Λ) : (fun i ↦ dualSeries (u i) (v i)) ∈ latticeMap n (toDualNumber A) Λ ↔
      v ∈ Λ := by
    have h : (fun i ↦ dualSeries (u i) (v i)) =
        (fun i ↦ dualSeries 0 (v i)) + fun i ↦ dualSeries (u i) 0 := by
      ext1 i
      simp [dualSeries_add]
    rw [h, add_mem_cancel_right (h0 hu), dualSeries_zero_mem_iff, hΛ]
  refine ⟨fun h ↦ ?_, fun h ↦ (hsub h.1).mpr h.2⟩
  have hu : u ∈ Λ := hΛ ▸ mem_latticeMap_ofDualNumber h
  exact ⟨hu, (hsub hu).mp h⟩

/-! ### Deformations of lattices -/

/-- **The first-order deformation** `(1 + εN) Λ` of a lattice `Λ` over `A` in the direction of a
matrix `N` over `A⸨X⸩`, as a lattice over the dual numbers. -/
noncomputable def latticeDeformation (Λ : (latticeFunctor R n).obj A)
    (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    (latticeFunctor R n).obj (dualNumber A) :=
  oneAddLoop (toDualNumber A).hom.toRingHom eps_mul_eps N • latticeMap n (toDualNumber A) Λ

/-- The definition of the deformation `(1 + εN) Λ`. -/
theorem latticeDeformation_def (Λ : (latticeFunctor R n).obj A)
    (N : Matrix (Fin n) (Fin n) A⸨X⸩) : latticeDeformation Λ N =
      oneAddLoop (toDualNumber A).hom.toRingHom eps_mul_eps N • latticeMap n (toDualNumber A) Λ :=
  (rfl)

/-- A vector `u + ε v` lies in `(1 + εN) Λ` exactly when `u` and `v - N u` lie in `Λ`. -/
theorem dualSeries_mem_latticeDeformation_iff {u v : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries (u i) (v i)) ∈ latticeDeformation (R := R) Λ N ↔
      u ∈ Λ ∧ v - N *ᵥ u ∈ Λ := by
  rw [latticeDeformation, mem_GL_smul, ← oneAddLoop_neg]
  simp only [dualSeries, oneAddLoop_mulVec]
  refine Iff.trans ?_ (dualSeries_mem_latticeMap_iff (v := v - N *ᵥ u))
  simp [dualSeries, neg_mulVec, sub_eq_add_neg]

/-- The vectors `v + ε N v`, for `v` in `Λ`, lie in the deformation. -/
theorem dualSeries_mem_latticeDeformation {v : Fin n → A⸨X⸩} (hv : v ∈ Λ) :
    (fun i ↦ dualSeries (v i) ((N *ᵥ v) i)) ∈ latticeDeformation Λ N :=
  dualSeries_mem_latticeDeformation_iff.mpr ⟨hv, by simp⟩

/-- The deformation is generated by the vectors `v + ε N v`. -/
theorem toSubmodule_latticeDeformation : (latticeDeformation Λ N).toSubmodule =
    Submodule.span (dualNumber A)⟦X⟧
      ((fun v i ↦ dualSeries (v i) ((N *ᵥ v) i)) '' (Λ : Set (Fin n → A⸨X⸩))) := by
  refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.mpr ?_)
  · choose u v huv using fun i ↦ exists_dualSeries_eq (A := A) (w i)
    obtain rfl : _ = w := funext huv
    obtain ⟨hu, hv⟩ := dualSeries_mem_latticeDeformation_iff.mp hw
    let S := Submodule.span (dualNumber A)⟦X⟧
      ((fun v i ↦ dualSeries (v i) ((N *ᵥ v) i)) '' (Λ : Set (Fin n → A⸨X⸩)))
    have hS {v : Fin n → A⸨X⸩} (hv : v ∈ Λ) : (fun i ↦ dualSeries (v i) ((N *ᵥ v) i)) ∈ S :=
      Submodule.subset_span ⟨v, hv, rfl⟩
    convert add_mem (hS hu) (S.smul_mem (PowerSeries.C (eps A)) (hS hv)) using 1
    rw [C_eps_smul_dualSeries]
    ext1 i
    simp [dualSeries_add]
  · rintro _ ⟨v, hv, rfl⟩
    exact dualSeries_mem_latticeDeformation hv

/-- Two matrices give the same deformation of `Λ` exactly when their difference maps `Λ` to itself.
-/
theorem latticeDeformation_eq_latticeDeformation_iff :
    latticeDeformation (R := R) Λ N = latticeDeformation Λ N' ↔
      ∀ v ∈ Λ, (N - N') *ᵥ v ∈ Λ := by
  constructor
  · intro h v hv
    have h1 := dualSeries_mem_latticeDeformation (R := R) (N := N) hv
    rw [h] at h1
    simpa [sub_mulVec] using (dualSeries_mem_latticeDeformation_iff.mp h1).2
  · intro h
    ext w
    choose u v huv using fun i ↦ exists_dualSeries_eq (A := A) (w i)
    obtain rfl : _ = w := funext huv
    rw [dualSeries_mem_latticeDeformation_iff, dualSeries_mem_latticeDeformation_iff]
    refine and_congr_right fun hu ↦ ?_
    rw [← add_mem_cancel_right (h u hu)]
    simp [sub_mulVec]

/-- The deformation of `g Λ` in the direction `g N g⁻¹` is the translate by `g` of the deformation
of `Λ` in the direction `N`. -/
theorem latticeDeformation_smul (g : GL (Fin n) A⸨X⸩)
    (Λ : (latticeFunctor R n).obj A) (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    latticeDeformation (R := R) (n := n) (g • Λ) (g.val * N * (g⁻¹ : GL (Fin n) A⸨X⸩).val) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (toDualNumber A).hom.toRingHom) g •
        latticeDeformation Λ N := by
  rw [latticeDeformation_def, latticeDeformation_def, oneAddLoop_conj, latticeMap_smul, smul_smul,
    smul_smul]
  simp

/-- The reduction modulo `ε` of a deformation of `Λ` is `Λ`. -/
@[simp]
theorem latticeMap_latticeDeformation :
    latticeMap n (ofDualNumber A) (latticeDeformation (R := R) Λ N) = Λ := by
  rw [latticeDeformation, latticeMap_smul, ← latticeMap_comp, toDualNumber_comp_ofDualNumber,
    latticeMap_id, map_oneAddLoop_eq_one _ _ _ ofDualNumber_eps, one_smul]

/-- **Every first-order deformation is of the form `(1 + εN) Λ`**: a lattice over the dual numbers
is the deformation of its reduction modulo `ε` in the direction of some matrix `N`. -/
theorem exists_latticeDeformation_eq (Λ' : (latticeFunctor R n).obj (dualNumber A)) :
    ∃ N : Matrix (Fin n) (Fin n) A⸨X⸩,
      latticeDeformation (latticeMap n (ofDualNumber A) Λ') N = Λ' := by
  set Λ := latticeMap n (ofDualNumber A) Λ'
  -- The pairs `(u, v)` with `u + ε v` in the lattice form a module that maps onto `Λ`.
  let P : Submodule A⟦X⟧ ((Fin n → A⸨X⸩) × (Fin n → A⸨X⸩)) :=
    { carrier := {p | (fun i ↦ dualSeries (p.1 i) (p.2 i)) ∈ Λ'}
      add_mem' := dualSeries_add_mem
      zero_mem' := by
        rw [Set.mem_ofPred_eq]
        convert zero_mem Λ' using 1
        ext1 i
        simp [dualSeries]
      smul_mem' := fun q p hp ↦ dualSeries_smul_mem q hp }
  have hP {p} : p ∈ P ↔ (fun i ↦ dualSeries (p.1 i) (p.2 i)) ∈ Λ' := Iff.rfl
  let π : P →ₗ[A⟦X⟧] Λ.toSubmodule := (LinearMap.fst _ _ _ ∘ₗ P.subtype).codRestrict _
    fun p ↦ mem_latticeMap_ofDualNumber p.property
  have hπ : Function.Surjective π := fun u ↦ by
    obtain ⟨v, hv⟩ := exists_dualSeries_mem_of_mem_latticeMap u.property
    exact ⟨⟨(u, v), hv⟩, rfl⟩
  -- A section gives a linear map on `Λ`, which extends to the ambient space.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let N := (Submodule.isBaseChange_subtype_of_span_eq_top Λ.toSubmodule
    (Submonoid.powers (PowerSeries.X : A⟦X⟧)) Λ.span_coe_eq_top).lift
      (LinearMap.snd _ _ _ ∘ₗ P.subtype ∘ₗ σ)
  have hN {u : Fin n → A⸨X⸩} (hu : u ∈ Λ) :
      (fun i ↦ dualSeries (u i) ((N.toMatrix' *ᵥ u) i)) ∈ Λ' := by
    have h1 : (σ ⟨u, hu⟩).val.1 = u := congrArg Subtype.val (LinearMap.congr_fun hσ ⟨u, hu⟩)
    have h2 : N u = (σ ⟨u, hu⟩).val.2 := IsBaseChange.lift_eq _ _ (⟨u, hu⟩ : Λ.toSubmodule)
    have h3 := hP.mp (σ ⟨u, hu⟩).property
    rwa [h1, ← h2, ← LinearMap.toMatrix'_mulVec] at h3
  refine ⟨N.toMatrix', ?_⟩
  ext w
  choose u v huv using fun i ↦ exists_dualSeries_eq (A := A) (w i)
  obtain rfl : _ = w := funext huv
  rw [dualSeries_mem_latticeDeformation_iff]
  have hsub (hu : u ∈ Λ) : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ' ↔
      (fun i ↦ dualSeries 0 ((v - N.toMatrix' *ᵥ u) i)) ∈ Λ' := by
    have h : (fun i ↦ dualSeries (u i) (v i)) =
        (fun i ↦ dualSeries 0 ((v - N.toMatrix' *ᵥ u) i)) +
          fun i ↦ dualSeries (u i) ((N.toMatrix' *ᵥ u) i) := by
      ext1 i
      simp [dualSeries_add]
    rw [h, add_mem_cancel_right (hN hu)]
  refine ⟨fun ⟨hu, hv⟩ ↦ (hsub hu).mpr (dualSeries_zero_mem_iff.mpr hv), fun h ↦ ?_⟩
  have hu := mem_latticeMap_ofDualNumber h
  exact ⟨hu, dualSeries_zero_mem_iff.mp ((hsub hu).mp h)⟩

end TauCeti.AffineGrassmannian
