/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber
public import TauCeti.RingTheory.HahnSeries.DualNumber
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RingTheory.PowerSeries.Dvd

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

The dual numbers enter as the object `CommAlgCat.dualNumber A` of the category of commutative
`R`-algebras, on which the lattice functor is defined. The coordinates `x` and `y` come from the
isomorphism `HahnSeries.dualNumberEquiv` between Laurent series over `A[ε]` and dual numbers over
`A⸨X⸩`, and `1 + εN` from the matrix `TauCeti.firstOrderMatrix 1 N` over these dual numbers.

## Main definitions

* `TauCeti.AffineGrassmannian.dualSeries x y`: the Laurent series `x + ε y`.
* `TauCeti.AffineGrassmannian.oneAddLoop N`: the invertible matrix `1 + εN`.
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

open CategoryTheory CommAlgCat Matrix TrivSqZeroExt TauCeti.ProjectiveLattice
open TauCeti.LaurentSeries (lattice)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {A B : CommAlgCat.{u} R}

/-! ### Laurent series over the dual numbers -/

variable (A) in
/-- Laurent series over the dual numbers `A[ε]` are dual numbers over the Laurent series `A⸨X⸩`: the
isomorphism `HahnSeries.dualNumberEquiv` for the object `CommAlgCat.dualNumber A`. -/
noncomputable def dualSeriesEquiv : (dualNumber A)⸨X⸩ ≃+* DualNumber A⸨X⸩ :=
  (HahnSeries.mapRingEquiv (CommAlgCat.dualNumberEquiv A).toRingEquiv).trans
    (HahnSeries.dualNumberEquiv R).toRingEquiv

/-- The Laurent series `x + ε y` over the dual numbers. -/
noncomputable def dualSeries (x y : A⸨X⸩) : (dualNumber A)⸨X⸩ :=
  (dualSeriesEquiv A).symm (inl x + inr y)

/-- The Laurent series `x + ε y` corresponds to the dual number `x + ε y`. -/
@[simp]
theorem dualSeriesEquiv_dualSeries (x y : A⸨X⸩) :
    dualSeriesEquiv A (dualSeries x y) = inl x + inr y :=
  (dualSeriesEquiv A).apply_symm_apply _

/-- The dual number `x + ε y` corresponds to the Laurent series `x + ε y`. -/
theorem dualSeriesEquiv_symm_apply (z : DualNumber A⸨X⸩) :
    (dualSeriesEquiv A).symm z = dualSeries z.fst z.snd := by
  rw [dualSeries, inl_fst_add_inr_snd_eq]

/-- The coefficients of `x + ε y`. -/
@[simp]
theorem coeff_dualSeries (x y : A⸨X⸩) (l : ℤ) : (dualSeries x y).coeff l =
    (dualNumberInl A).hom (x.coeff l) + dualNumberEps A * (dualNumberInl A).hom (y.coeff l) := by
  apply (CommAlgCat.dualNumberEquiv A).injective
  have h : CommAlgCat.dualNumberEquiv A ((dualSeries x y).coeff l) =
      inl (x.coeff l) + inr (y.coeff l) := by
    simp [dualSeries, dualSeriesEquiv]
  rw [h]
  ext <;> simp

/-- The Laurent series `x + ε y` as a sum of images of `x` and `y`. -/
theorem dualSeries_eq_add_single_mul (x y : A⸨X⸩) : dualSeries x y =
    HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom x +
      HahnSeries.single 0 (dualNumberEps A) *
        HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom y := by
  ext l
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul]
  simp

/-- The series `x + ε 0` is the image of `x`. -/
@[simp]
theorem dualSeries_zero_right (x : A⸨X⸩) :
    dualSeries x 0 = HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom x := by
  simp [dualSeries_eq_add_single_mul]

/-- The series `0 + ε 1` is the constant series `ε`. -/
@[simp]
theorem dualSeries_zero_one :
    dualSeries (A := A) 0 1 = HahnSeries.single 0 (dualNumberEps A) := by
  simp [dualSeries_eq_add_single_mul]

/-- The reduction of `x + ε y` modulo `ε` is `x`. -/
@[simp]
theorem mapRingHom_dualNumberFst_dualSeries (x y : A⸨X⸩) :
    HahnSeries.mapRingHom ((dualNumberFst A).hom : dualNumber A →+* A) (dualSeries x y) = x := by
  ext l
  simp

/-- Base change of `x + ε y` along the map of dual numbers induced by `φ`. -/
theorem mapRingHom_dualNumberMap_dualSeries (φ : A ⟶ B) (x y : A⸨X⸩) :
    HahnSeries.mapRingHom (dualNumberMap φ).hom.toRingHom (dualSeries x y) =
      dualSeries (HahnSeries.mapRingHom φ.hom.toRingHom x)
        (HahnSeries.mapRingHom φ.hom.toRingHom y) := by
  ext l
  simp

/-- Every Laurent series over the dual numbers is of the form `x + ε y`. -/
theorem exists_dualSeries_eq (z : (dualNumber A)⸨X⸩) : ∃ x y : A⸨X⸩, dualSeries x y = z :=
  ⟨_, _, by rw [← dualSeriesEquiv_symm_apply, RingEquiv.symm_apply_apply]⟩

/-- The series `x` and `y` are determined by `x + ε y`. -/
@[simp]
theorem dualSeries_inj {x y x' y' : A⸨X⸩} :
    dualSeries x y = dualSeries x' y' ↔ x = x' ∧ y = y' := by
  rw [← (dualSeriesEquiv A).injective.eq_iff, dualSeriesEquiv_dualSeries,
    dualSeriesEquiv_dualSeries, TrivSqZeroExt.ext_iff]
  simp

/-- The product of `x + ε y` and `x' + ε y'`. -/
theorem dualSeries_mul (x y x' y' : A⸨X⸩) :
    dualSeries x y * dualSeries x' y' = dualSeries (x * x') (x * y' + y * x') := by
  rw [dualSeries, dualSeries, ← map_mul, dualSeriesEquiv_symm_apply]
  simp

/-- The sum of `x + ε y` and `x' + ε y'`. -/
theorem dualSeries_add (x y x' y' : A⸨X⸩) :
    dualSeries x y + dualSeries x' y' = dualSeries (x + x') (y + y') := by
  rw [dualSeries, dualSeries, ← map_add, dualSeriesEquiv_symm_apply]
  simp

/-- A finite sum of series `x + ε y`. -/
theorem sum_dualSeries {ι : Type*} (s : Finset ι) (x y : ι → A⸨X⸩) :
    ∑ i ∈ s, dualSeries (x i) (y i) = dualSeries (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [dualSeries, ← map_sum, Finset.sum_add_distrib, inl_sum, inr_sum]

/-- `x + ε y` lies in `X^m A[ε]⟦X⟧` exactly when `x` and `y` lie in `X^m A⟦X⟧`. -/
@[simp]
theorem dualSeries_mem_lattice_iff {x y : A⸨X⸩} {m : ℤ} :
    dualSeries x y ∈ lattice (dualNumber A) (dualNumber A) m ↔
      x ∈ lattice A A m ∧ y ∈ lattice A A m := by
  simp only [LaurentSeries.mem_lattice_iff, coeff_dualSeries, ← forall₂_and]
  refine forall₂_congr fun l _ ↦ ?_
  simpa using dualNumberInl_add_dualNumberEps_mul_inj (a := x.coeff l) (b := y.coeff l)
    (a' := 0) (b' := 0)

/-- **The determinant of a matrix `P + εQ`.** The coefficient of `ε` is the sum over the rows `a` of
the determinants of `P` with the row `a` replaced by the row `a` of `Q`. -/
theorem det_dualSeries {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι A⸨X⸩) :
    (of fun a b ↦ dualSeries (P a b) (Q a b)).det =
      dualSeries P.det (∑ a, (P.updateRow a (Q a)).det) := by
  let φ := HahnSeries.mapRingHom (Γ := ℤ) (dualNumberInl A).hom.toRingHom
  have hM : (of fun a b ↦ dualSeries (P a b) (Q a b)) =
      φ.mapMatrix P + (HahnSeries.single 0 (dualNumberEps A) : (dualNumber A)⸨X⸩) •
        φ.mapMatrix Q := by
    ext1 a b
    simp [dualSeries_eq_add_single_mul, φ]
  rw [hM, det_add_smul_of_mul_self_eq_zero (by simp), dualSeries_eq_add_single_mul,
    RingHom.map_det, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    map_updateRow]
  exact congrArg (fun q ↦ det (updateRow _ a q)) (funext fun _ ↦ map_apply)

/-! ### The loops `1 + εN` -/

section OneAddLoop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The invertible matrix `1 + εN` over `A[ε]⸨X⸩`, for a matrix `N` over `A⸨X⸩`: the image of
`TauCeti.firstOrderMatrix 1 N`. Its inverse is `1 - εN`. -/
noncomputable def oneAddLoop (N : Matrix ι ι A⸨X⸩) : GL ι (dualNumber A)⸨X⸩ :=
  GeneralLinearGroup.map (dualSeriesEquiv A).symm.toRingHom (firstOrderMatrix 1 N)

/-- The entries of `1 + εN`. -/
theorem oneAddLoop_apply (N : Matrix ι ι A⸨X⸩) (i j : ι) :
    oneAddLoop N i j = dualSeries ((1 : Matrix ι ι A⸨X⸩) i j) (N i j) := by
  simp [oneAddLoop, dualSeriesEquiv_symm_apply]

/-- The matrix `N = 0` gives the identity. -/
@[simp]
theorem oneAddLoop_zero : oneAddLoop (0 : Matrix ι ι A⸨X⸩) = 1 := by
  rw [oneAddLoop, firstOrderMatrix_one_zero, map_one]

/-- The matrix `N` is determined by `1 + εN`. -/
@[simp]
theorem oneAddLoop_inj {N N' : Matrix ι ι A⸨X⸩} :
    oneAddLoop N = oneAddLoop N' ↔ N = N' := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  ext1 i j
  have hij := congrArg (fun g : GL ι (dualNumber A)⸨X⸩ ↦ g i j) h
  simp only [oneAddLoop_apply, dualSeries_inj] at hij
  exact hij.2

/-- `1 + ε(N + N')` is the product of `1 + εN` and `1 + εN'`. -/
theorem oneAddLoop_add (N N' : Matrix ι ι A⸨X⸩) :
    oneAddLoop (N + N') = oneAddLoop N * oneAddLoop N' := by
  simp [oneAddLoop, ← map_mul, firstOrderMatrix_mul]

/-- `1 - εN` is the inverse of `1 + εN`. -/
theorem oneAddLoop_neg (N : Matrix ι ι A⸨X⸩) :
    oneAddLoop (-N) = (oneAddLoop N)⁻¹ := by
  rw [oneAddLoop, oneAddLoop, ← map_inv, firstOrderMatrix_one_inv]

/-- The determinant of `1 + εN` is `1 + ε tr N`. -/
theorem det_oneAddLoop (N : Matrix ι ι A⸨X⸩) :
    (oneAddLoop N : Matrix ι ι (dualNumber A)⸨X⸩).det = dualSeries 1 N.trace := by
  rw [← GeneralLinearGroup.val_det_apply, oneAddLoop, GeneralLinearGroup.map_det, Units.coe_map,
    GeneralLinearGroup.val_det_apply, det_firstOrderMatrix]
  simp [dualSeriesEquiv_symm_apply]

/-- The reduction of `1 + εN` modulo `ε` is the identity. -/
@[simp]
theorem map_dualNumberFst_oneAddLoop (N : Matrix ι ι A⸨X⸩) :
    GeneralLinearGroup.map (HahnSeries.mapRingHom ((dualNumberFst A).hom : dualNumber A →+* A))
      (oneAddLoop N) = 1 := by
  ext i j : 2
  rw [GeneralLinearGroup.map_apply, oneAddLoop_apply, mapRingHom_dualNumberFst_dualSeries,
    Units.val_one]

/-- Base change of `1 + εN` along the map of dual numbers induced by `φ`. -/
theorem map_dualNumberMap_oneAddLoop (φ : A ⟶ B) (N : Matrix ι ι A⸨X⸩) :
    GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberMap φ).hom.toRingHom)
      (oneAddLoop N) = oneAddLoop (N.map (HahnSeries.mapRingHom φ.hom.toRingHom)) := by
  ext i j : 2
  rw [GeneralLinearGroup.map_apply, oneAddLoop_apply, oneAddLoop_apply,
    mapRingHom_dualNumberMap_dualSeries, map_apply, Matrix.one_apply, Matrix.one_apply,
    apply_ite (HahnSeries.mapRingHom φ.hom.toRingHom), map_one, map_zero]

/-- `1 + ε g N g⁻¹` is the conjugate of `1 + εN` by the image of `g`. -/
theorem oneAddLoop_conj (g : GL ι A⸨X⸩) (N : Matrix ι ι A⸨X⸩) :
    oneAddLoop ((g : Matrix ι ι A⸨X⸩) * N *
        ((g⁻¹ : GL ι A⸨X⸩) : Matrix ι ι A⸨X⸩)) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom) g *
        oneAddLoop N *
          (GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom) g)⁻¹ := by
  have hg : GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom) g =
      GeneralLinearGroup.map (dualSeriesEquiv A).symm.toRingHom
        (GeneralLinearGroup.map (inlHom A⸨X⸩ A⸨X⸩) g) := by
    ext i j : 2
    simp [dualSeriesEquiv_symm_apply]
  have h := firstOrderMatrix_conj g 1 N
  rw [map_one, GeneralLinearGroup.innerAut_apply, MulAut.conj_apply] at h
  rw [oneAddLoop, h, hg, map_mul, map_mul, map_inv, oneAddLoop]

/-- The matrix `1 + εN` maps the vector `v + ε w` to `v + ε (w + N v)`. -/
theorem oneAddLoop_mulVec (N : Matrix ι ι A⸨X⸩) (v w : ι → A⸨X⸩) :
    (oneAddLoop N : Matrix ι ι (dualNumber A)⸨X⸩) *ᵥ
      (fun i ↦ dualSeries (v i) (w i)) = fun i ↦ dualSeries (v i) (w i + (N *ᵥ v) i) := by
  ext1 i
  simp [mulVec, dotProduct, oneAddLoop_apply, dualSeries_mul, sum_dualSeries,
    Finset.sum_add_distrib, Matrix.one_apply]

end OneAddLoop

/-! ### Lattices over the dual numbers -/

variable {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} {N N' : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- Multiplication of `u + ε v` by `ε`. -/
private theorem C_dualNumberEps_smul_dualSeries (u v : Fin n → A⸨X⸩) :
    PowerSeries.C (dualNumberEps A) • (fun i ↦ dualSeries (u i) (v i)) =
      fun i ↦ dualSeries 0 (u i) := by
  ext1 i
  rw [Pi.smul_apply, Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, ← dualSeries_zero_one, dualSeries_mul]
  simp

/-- Lattices over the dual numbers are stable under multiplication by power series over `A`. -/
private theorem dualSeries_smul_mem {Λ' : (latticeFunctor R n).obj (dualNumber A)} (p : A⟦X⟧)
    {u v : Fin n → A⸨X⸩} (h : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ') :
    (fun i ↦ dualSeries ((p • u) i) ((p • v) i)) ∈ Λ' := by
  convert SMulMemClass.smul_mem (PowerSeries.map (dualNumberInl A).hom.toRingHom p) h using 1
  ext1 i
  have hp : HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map (dualNumberInl A).hom.toRingHom p) =
      dualSeries (HahnSeries.ofPowerSeries ℤ _ p) 0 := by
    rw [dualSeries_zero_right]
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
theorem mem_latticeMap_dualNumberFst {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u v : Fin n → A⸨X⸩} (h : (fun i ↦ dualSeries (u i) (v i)) ∈ Λ') :
    u ∈ latticeMap n (dualNumberFst A) Λ' := by
  simpa using mapRingHom_mem_latticeMap n (dualNumberFst A) h

/-- Every vector of the reduction modulo `ε` of a lattice lifts to a vector of the lattice. -/
theorem exists_dualSeries_mem_of_mem_latticeMap {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u : Fin n → A⸨X⸩} (hu : u ∈ latticeMap n (dualNumberFst A) Λ') :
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
  | zero => exact ⟨0, by convert zero_mem Λ' using 1; ext1 i; simp⟩
  | add u u' _ _ h h' =>
    obtain ⟨v, hv⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨v + v', dualSeries_add_mem hv hv'⟩
  | smul p u _ h =>
    obtain ⟨v, hv⟩ := h
    exact ⟨p • v, dualSeries_smul_mem p hv⟩

/-- A vector `ε w` lies in a lattice over the dual numbers exactly when `w` lies in the reduction of
the lattice modulo `ε`. -/
theorem dualSeries_zero_mem_iff {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {w : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries 0 (w i)) ∈ Λ' ↔ w ∈ latticeMap n (dualNumberFst A) Λ' := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  swap
  · obtain ⟨v, hv⟩ := exists_dualSeries_mem_of_mem_latticeMap hw
    exact C_dualNumberEps_smul_dualSeries w v ▸
      SMulMemClass.smul_mem (PowerSeries.C (dualNumberEps A)) hv
  -- A power series killed by `ε` is a multiple of `ε`.
  have hdiv (c : (dualNumber A)⟦X⟧) (hc : PowerSeries.C (dualNumberEps A) * c = 0) :
      PowerSeries.C (dualNumberEps A) ∣ c :=
    (PowerSeries.C_dvd_iff_dvd_coeff _ _).mpr fun l ↦ dualNumberEps_mul_eq_zero_iff.mp <| by
      rw [← PowerSeries.coeff_C_mul, hc, map_zero]
  -- The lattice is projective, so its coordinates in a free module can be divided by `ε`.
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective (dualNumber A)⟦X⟧ Λ'.toSubmodule).out
  let x : Λ'.toSubmodule := ⟨_, hw⟩
  have hx : PowerSeries.C (dualNumberEps A) • x = 0 := by
    ext1
    exact (C_dualNumberEps_smul_dualSeries _ _).trans (by ext1 i; simp)
  choose d hd using fun l ↦ hdiv (s x l) (by
    rw [← smul_eq_mul, ← smul_apply, ← map_smul, hx, map_zero, zero_apply])
  let z : Λ'.toSubmodule := ∑ l ∈ (s x).support, d l • l
  have hz : PowerSeries.C (dualNumberEps A) • z = x := by
    conv_rhs => rw [← hs x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [z, Finset.smul_sum, smul_smul, ← hd, id]
  choose u v huv using fun i ↦ exists_dualSeries_eq (A := A) (z.val i)
  have hz' : (fun i ↦ dualSeries 0 (u i)) = fun i ↦ dualSeries 0 (w i) := by
    rw [← C_dualNumberEps_smul_dualSeries u v, funext huv]
    exact congrArg Subtype.val hz
  have huw : u = w := funext fun i ↦ (dualSeries_inj.mp (congrFun hz' i)).2
  exact huw ▸ mem_latticeMap_dualNumberFst (v := v) (funext huv ▸ z.property)

/-- Let `u + ε w` lie in a lattice over the dual numbers. Then `u + ε v` lies in this lattice
exactly when `v - w` lies in its reduction modulo `ε`. -/
theorem dualSeries_mem_iff_sub_mem {Λ' : (latticeFunctor R n).obj (dualNumber A)}
    {u v w : Fin n → A⸨X⸩} (hw : (fun i ↦ dualSeries (u i) (w i)) ∈ Λ') :
    (fun i ↦ dualSeries (u i) (v i)) ∈ Λ' ↔ v - w ∈ latticeMap n (dualNumberFst A) Λ' := by
  have h : (fun i ↦ dualSeries (u i) (v i)) =
      (fun i ↦ dualSeries 0 ((v - w) i)) + fun i ↦ dualSeries (u i) (w i) := by
    ext1 i
    simp [dualSeries_add]
  rw [h, add_mem_cancel_right hw, dualSeries_zero_mem_iff]

/-- A vector `u + ε v` lies in the constant deformation of `Λ` exactly when `u` and `v` lie in
`Λ`. -/
theorem dualSeries_mem_latticeMap_iff {u v : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries (u i) (v i)) ∈ latticeMap n (dualNumberInl A) Λ ↔ u ∈ Λ ∧ v ∈ Λ := by
  have hΛ : latticeMap n (dualNumberFst A) (latticeMap n (dualNumberInl A) Λ) = Λ := by
    rw [← latticeMap_comp, dualNumberInl_comp_dualNumberFst, latticeMap_id]
  have hsub (hu : u ∈ Λ) : (fun i ↦ dualSeries (u i) (v i)) ∈ latticeMap n (dualNumberInl A) Λ ↔
      v ∈ Λ := by
    have h0 : (fun i ↦ dualSeries (u i) ((0 : Fin n → A⸨X⸩) i)) ∈
        latticeMap n (dualNumberInl A) Λ := by
      simpa using mapRingHom_mem_latticeMap n (dualNumberInl A) hu
    rw [dualSeries_mem_iff_sub_mem h0, hΛ, sub_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ (hsub h.1).mpr h.2⟩
  have hu : u ∈ Λ := hΛ ▸ mem_latticeMap_dualNumberFst h
  exact ⟨hu, (hsub hu).mp h⟩

/-! ### Deformations of lattices -/

/-- **The first-order deformation** `(1 + εN) Λ` of a lattice `Λ` over `A` in the direction of a
matrix `N` over `A⸨X⸩`, as a lattice over the dual numbers. -/
noncomputable def latticeDeformation (Λ : (latticeFunctor R n).obj A)
    (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    (latticeFunctor R n).obj (dualNumber A) :=
  oneAddLoop N • latticeMap n (dualNumberInl A) Λ

/-- The definition of the deformation `(1 + εN) Λ`. -/
theorem latticeDeformation_def (Λ : (latticeFunctor R n).obj A)
    (N : Matrix (Fin n) (Fin n) A⸨X⸩) : latticeDeformation Λ N =
      oneAddLoop N • latticeMap n (dualNumberInl A) Λ :=
  (rfl)

/-- The matrix `N = 0` gives the constant deformation. -/
@[simp]
theorem latticeDeformation_zero (Λ : (latticeFunctor R n).obj A) :
    latticeDeformation Λ 0 = latticeMap n (dualNumberInl A) Λ := by
  rw [latticeDeformation, oneAddLoop_zero, one_smul]

/-- A vector `u + ε v` lies in `(1 + εN) Λ` exactly when `u` and `v - N u` lie in `Λ`. -/
theorem dualSeries_mem_latticeDeformation_iff {u v : Fin n → A⸨X⸩} :
    (fun i ↦ dualSeries (u i) (v i)) ∈ latticeDeformation (R := R) Λ N ↔
      u ∈ Λ ∧ v - N *ᵥ u ∈ Λ := by
  rw [latticeDeformation, mem_GL_smul, ← oneAddLoop_neg]
  rw [oneAddLoop_mulVec, neg_mulVec, ← dualSeries_mem_latticeMap_iff (v := v - N *ᵥ u)]
  simp only [Pi.neg_apply, Pi.sub_apply, sub_eq_add_neg]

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
    convert add_mem (hS hu) (S.smul_mem (PowerSeries.C (dualNumberEps A)) (hS hv)) using 1
    rw [C_dualNumberEps_smul_dualSeries]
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
      GeneralLinearGroup.map (HahnSeries.mapRingHom (dualNumberInl A).hom.toRingHom) g •
        latticeDeformation Λ N := by
  rw [latticeDeformation_def, latticeDeformation_def, oneAddLoop_conj, latticeMap_smul, smul_smul,
    smul_smul]
  simp

/-- The reduction modulo `ε` of a deformation of `Λ` is `Λ`. -/
@[simp]
theorem latticeMap_latticeDeformation :
    latticeMap n (dualNumberFst A) (latticeDeformation (R := R) Λ N) = Λ := by
  rw [latticeDeformation, latticeMap_smul, ← latticeMap_comp, dualNumberInl_comp_dualNumberFst,
    latticeMap_id, AlgHom.toRingHom_eq_coe, map_dualNumberFst_oneAddLoop, one_smul]

/-- Base change of the deformation `(1 + εN) Λ` along the map of dual numbers induced by `φ` is the
deformation of the base change of `Λ` in the direction of the image of `N`. -/
@[simp]
theorem latticeMap_dualNumberMap_latticeDeformation (φ : A ⟶ B)
    (Λ : (latticeFunctor R n).obj A) (N : Matrix (Fin n) (Fin n) A⸨X⸩) :
    latticeMap n (dualNumberMap φ) (latticeDeformation Λ N) =
      latticeDeformation (latticeMap n φ Λ) (N.map (HahnSeries.mapRingHom φ.hom.toRingHom)) := by
  rw [latticeDeformation_def, latticeDeformation_def, latticeMap_smul,
    map_dualNumberMap_oneAddLoop, ← latticeMap_comp, ← latticeMap_comp,
    dualNumberInl_comp_dualNumberMap]

/-- **Every first-order deformation is of the form `(1 + εN) Λ`**: a lattice over the dual numbers
is the deformation of its reduction modulo `ε` in the direction of some matrix `N`. -/
theorem exists_latticeDeformation_eq (Λ' : (latticeFunctor R n).obj (dualNumber A)) :
    ∃ N : Matrix (Fin n) (Fin n) A⸨X⸩,
      latticeDeformation (latticeMap n (dualNumberFst A) Λ') N = Λ' := by
  set Λ := latticeMap n (dualNumberFst A) Λ'
  -- The pairs `(u, v)` with `u + ε v` in the lattice form a module that maps onto `Λ`.
  let P : Submodule A⟦X⟧ ((Fin n → A⸨X⸩) × (Fin n → A⸨X⸩)) :=
    { carrier := {p | (fun i ↦ dualSeries (p.1 i) (p.2 i)) ∈ Λ'}
      add_mem' := dualSeries_add_mem
      zero_mem' := by
        rw [Set.mem_ofPred_eq]
        convert zero_mem Λ' using 1
        ext1 i
        simp
      smul_mem' := fun q p hp ↦ dualSeries_smul_mem q hp }
  have hP {p} : p ∈ P ↔ (fun i ↦ dualSeries (p.1 i) (p.2 i)) ∈ Λ' := Iff.rfl
  let π : P →ₗ[A⟦X⟧] Λ.toSubmodule := (LinearMap.fst _ _ _ ∘ₗ P.subtype).codRestrict _
    fun p ↦ mem_latticeMap_dualNumberFst p.property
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
  refine ⟨fun ⟨hu, hv⟩ ↦ (dualSeries_mem_iff_sub_mem (hN hu)).mpr hv, fun h ↦ ?_⟩
  have hu := mem_latticeMap_dualNumberFst h
  exact ⟨hu, (dualSeries_mem_iff_sub_mem (hN hu)).mp h⟩

end TauCeti.AffineGrassmannian
