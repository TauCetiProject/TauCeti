/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Generator norms for Lusztig's form

A choice of scalars `c i` changes the simple-generator norms of the half algebra pairing.
On words this multiplies the original pairing by the product of `c i` over the letters in
one word, so on the component of multidegree `ν` the form is multiplied by `∏ᵢ cᵢ^(νᵢ)`. When the
norms are units, the radical is independent of this choice and the descended
form is nondegenerate, also on each multidegree component. In particular one can use Lusztig's
norms `(1 - qᵢ⁻²)⁻¹` on the same algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra

section Free

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R) (c : I → R)

/-- The free pairing with generator norms `c i`, obtained by weighting the first argument
by the diagonal scaling attached to `c`. -/
def freePairingWithNorms : LinearMap.BilinForm R (FreeAlgebra R I) :=
  (freePairing χ).compLeft (diagScale c).toLinearMap

/-- The new norms act by diagonal scaling on the first argument of the free pairing. -/
theorem freePairingWithNorms_apply (x y : FreeAlgebra R I) :
    freePairingWithNorms χ c x y = freePairing χ (diagScale c x) y :=
  LinearMap.BilinForm.compLeft_apply ..

/-- Assigning norm one to every generator recovers the original free pairing. -/
@[simp]
theorem freePairingWithNorms_one : freePairingWithNorms χ (1 : I → R) = freePairing χ :=
  LinearMap.ext₂ fun x y => by simp [freePairingWithNorms_apply]

/-- Pairing with the unit computes the constant term. -/
@[simp]
theorem freePairingWithNorms_one_left (y : FreeAlgebra R I) :
    freePairingWithNorms χ c 1 y = algebraMapInv y := by
  simp [freePairingWithNorms_apply]

/-- Pairing on the right with the unit computes the constant term. -/
@[simp]
theorem freePairingWithNorms_one_right (x : FreeAlgebra R I) :
    freePairingWithNorms χ c x 1 = algebraMapInv x := by
  simp [freePairingWithNorms_apply]

/-- Pairing with a scalar on the left multiplies the constant term by that scalar. -/
@[simp]
theorem freePairingWithNorms_algebraMap_left (r : R) (y : FreeAlgebra R I) :
    freePairingWithNorms χ c (algebraMap R (FreeAlgebra R I) r) y = r * algebraMapInv y := by
  simp [freePairingWithNorms_apply]

/-- Left multiplication by a generator is adjoint to its skew derivative times its norm. -/
@[simp]
theorem freePairingWithNorms_ι_mul_left (i : I) (x y : FreeAlgebra R I) :
    freePairingWithNorms χ c (ι R i * x) y =
      c i * freePairingWithNorms χ c x (freeRemove χ i y) := by
  simp [freePairingWithNorms_apply]

/-- Pairing with a generator gives its norm times the constant term of the skew derivative. -/
@[simp]
theorem freePairingWithNorms_ι_left (i : I) (y : FreeAlgebra R I) :
    freePairingWithNorms χ c (ι R i) y = c i * algebraMapInv (freeRemove χ i y) := by
  simp [freePairingWithNorms_apply]

/-- For a braiding symmetric at `i`, right multiplication by generator `i` is adjoint to its
right skew derivative times its norm. -/
theorem freePairingWithNorms_mul_ι_left {i : I} (hχ : ∀ j, χ i j = χ j i)
    (x y : FreeAlgebra R I) :
    freePairingWithNorms χ c (x * ι R i) y =
      c i * freePairingWithNorms χ c x (freeRemoveRight χ i y) := by
  simp [freePairingWithNorms_apply, freePairing_mul_ι_left χ hχ]

/-- The free generators are orthogonal with norms `c i`. -/
theorem freePairingWithNorms_ι_ι (i j : I) :
    freePairingWithNorms χ c (ι R i) (ι R j) = if i = j then c i else 0 := by
  simp

/-- Changing the generator norms preserves symmetry of the free pairing. -/
theorem isSymm_freePairingWithNorms (hχ : ∀ i j, χ i j = χ j i) :
    (freePairingWithNorms χ c).IsSymm := by
  constructor
  intro x y
  simp only [freePairingWithNorms_apply]
  rw [freePairing_diagScale_left, (isSymm_freePairing χ hχ).eq x]

/-- The form with generator norms is invariant under word reversal, for a symmetric braiding. -/
theorem freePairingWithNorms_star_star (hχ : ∀ i j, χ i j = χ j i) (x y : FreeAlgebra R I) :
    freePairingWithNorms χ c (star x) (star y) = freePairingWithNorms χ c x y := by
  rw [freePairingWithNorms_apply, freePairingWithNorms_apply, ← star_diagScale,
    freePairing_star_star χ hχ]

/-- The weighted free pairing is uniquely determined by the unit and left-skew-derivative rules. -/
theorem eq_freePairingWithNorms_iff {B : LinearMap.BilinForm R (FreeAlgebra R I)} :
    B = freePairingWithNorms χ c ↔ (∀ y, B 1 y = algebraMapInv y) ∧
      ∀ i x y, B (ι R i * x) y = c i * B x (freeRemove χ i y) := by
  refine ⟨by rintro rfl; simp, fun ⟨hone, hmul⟩ => LinearMap.ext₂ fun x y => ?_⟩
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp [hone]
  | smul a x hx => simp [hx]
  | add x z hx hz => simp [hx, hz]
  | ι_mul i x hx => simp [hmul, hx]

/-- Unit generator norms leave the radical of the free pairing unchanged. -/
theorem ker_freePairingWithNorms (hc : ∀ i, IsUnit (c i)) :
    LinearMap.ker (freePairingWithNorms χ c) = halfRadical χ := by
  choose d hd using fun i => isUnit_iff_exists_inv'.mp (hc i)
  have hdc : d * c = 1 := funext hd
  ext x
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [freePairingWithNorms_apply, LinearMap.zero_apply, ← mem_halfRadical]
  refine ⟨fun hx => ?_, diagScale_mem_halfRadical c⟩
  simpa [hdc] using diagScale_mem_halfRadical d hx

end Free

section Half

variable {R I : Type*} [CommRing R] [DecidableEq I]
  (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i) (c : I → R)

/-- The form on the half algebra with simple-generator norms `c i`. -/
def halfPairingWithNorms : LinearMap.BilinForm R (Half χ hχ) :=
  (halfPairing χ hχ).compLeft (halfScale χ hχ c).toLinearMap

/-- The descended diagonal scaling computes the pairing with the new norms. -/
theorem halfPairingWithNorms_apply (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c x y = halfPairing χ hχ (halfScale χ hχ c x) y :=
  LinearMap.BilinForm.compLeft_apply ..

/-- Assigning norm one to every generator recovers the original pairing on the half algebra. -/
@[simp]
theorem halfPairingWithNorms_one :
    halfPairingWithNorms χ hχ (1 : I → R) = halfPairing χ hχ :=
  LinearMap.ext₂ fun x y => by simp [halfPairingWithNorms_apply]

/-- The form on the half algebra agrees with the weighted free pairing on representatives. -/
@[simp↓]
theorem halfPairingWithNorms_halfMk (x y : FreeAlgebra R I) :
    halfPairingWithNorms χ hχ c (halfMk χ hχ x) (halfMk χ hχ y) = freePairingWithNorms χ c x y := by
  simp [halfPairingWithNorms_apply, freePairingWithNorms_apply]

/-- The form with generator norms `c i` is symmetric. -/
theorem isSymm_halfPairingWithNorms : (halfPairingWithNorms χ hχ c).IsSymm := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simpa only [halfPairingWithNorms_halfMk] using (isSymm_freePairingWithNorms χ c hχ).eq x y

/-- Pairing with the unit computes the augmentation for every choice of norms. -/
@[simp]
theorem halfPairingWithNorms_one_left (y : Half χ hχ) :
    halfPairingWithNorms χ hχ c 1 y = halfAugmentation χ hχ y := by
  simp [halfPairingWithNorms_apply]

/-- Pairing on the right with the unit computes the augmentation. -/
@[simp]
theorem halfPairingWithNorms_one_right (x : Half χ hχ) :
    halfPairingWithNorms χ hχ c x 1 = halfAugmentation χ hχ x := by
  simp [halfPairingWithNorms_apply]

/-- The simple generators are orthogonal with norms `c i`. -/
@[simp]
theorem halfPairingWithNorms_generator_generator (i j : I) :
    halfPairingWithNorms χ hχ c (halfGenerator χ hχ i) (halfGenerator χ hχ j) =
      if i = j then c i else 0 := by
  simp only [← halfMk_ι, halfPairingWithNorms_halfMk, freePairingWithNorms_ι_ι]

/-- For `i ≠ j` the norm of `α θᵢ θⱼ + β θⱼ θᵢ`, for the form with generator norms `c`, is
`cᵢ cⱼ (α² + β² + 2 α β χ i j)`. -/
theorem halfPairingWithNorms_smul_add_smul_self {i j : I} (h : i ≠ j) (α β : R) :
    halfPairingWithNorms χ hχ c
        (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
          β • (halfGenerator χ hχ j * halfGenerator χ hχ i))
        (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
          β • (halfGenerator χ hχ j * halfGenerator χ hχ i)) =
      c i * c j * (α ^ 2 + β ^ 2 + 2 * α * β * χ i j) := by
  have hs : halfScale χ hχ c (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
      β • (halfGenerator χ hχ j * halfGenerator χ hχ i)) =
        (c i * c j) • (α • (halfGenerator χ hχ i * halfGenerator χ hχ j) +
          β • (halfGenerator χ hχ j * halfGenerator χ hχ i)) := by
    simp only [map_add, map_smul, map_mul, halfScale_generator, smul_mul_smul_comm, smul_add]
    rw [mul_comm (c j), smul_comm α, smul_comm β]
  rw [halfPairingWithNorms_apply, hs, map_smul, LinearMap.smul_apply, smul_eq_mul,
    halfPairing_smul_add_smul_self χ hχ h]

/-- The left skew derivative times the generator norm is adjoint to left multiplication. -/
@[simp]
theorem halfPairingWithNorms_generator_mul_left (i : I) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (halfGenerator χ hχ i * x) y =
      c i * halfPairingWithNorms χ hχ c x (halfRemove χ hχ i y) := by
  simp [halfPairingWithNorms_apply, halfPairing_generator_mul_left]

/-- The right skew derivative times the generator norm is adjoint to right multiplication. -/
theorem halfPairingWithNorms_mul_generator_left (i : I) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (x * halfGenerator χ hχ i) y =
      c i * halfPairingWithNorms χ hχ c x (halfRemoveRight χ hχ i y) := by
  simp [halfPairingWithNorms_apply, halfPairing_mul_generator_left]

/-- Left multiplication by `θᵢᵐ` is adjoint to the `m`-th power of the left skew derivative, times
the `m`-th power of the generator norm. -/
theorem halfPairingWithNorms_generator_pow_mul_left (i : I) (m : ℕ) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (halfGenerator χ hχ i ^ m * x) y =
      c i ^ m * halfPairingWithNorms χ hχ c x ((halfRemove χ hχ i)^[m] y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, halfPairingWithNorms_generator_mul_left, ih,
      Function.iterate_succ_apply, pow_succ', mul_assoc]

/-- Diagonal scalings are self-adjoint for every choice of norms. -/
theorem halfPairingWithNorms_halfScale_left (d : I → R) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (halfScale χ hχ d x) y =
      halfPairingWithNorms χ hχ c x (halfScale χ hχ d y) := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨y, rfl⟩ := halfMk_surjective χ hχ y
  simp only [halfScale_halfMk, halfPairingWithNorms_halfMk, freePairingWithNorms_apply,
    diagScale_comm c d, freePairing_diagScale_left χ d]

/-- The adjoint of the skew commutator `x ↦ θᵢ x - σᵢ(x) θᵢ`, where `σᵢ` is the scaling
`θⱼ ↦ χᵢⱼ θⱼ`: `(θᵢ x - σᵢ(x) θᵢ, y) = cᵢ ((x, Lᵢ y) - (σᵢ(x), Rᵢ y))`. -/
theorem halfPairingWithNorms_halfAd_left (i : I) (x y : Half χ hχ) :
    halfPairingWithNorms χ hχ c (halfAd χ hχ i x) y =
      c i * (halfPairingWithNorms χ hχ c x (halfRemove χ hχ i y) -
        halfPairingWithNorms χ hχ c (halfScale χ hχ (χ i) x) (halfRemoveRight χ hχ i y)) := by
  rw [halfAd_apply, map_sub, LinearMap.sub_apply, halfPairingWithNorms_generator_mul_left,
    halfPairingWithNorms_mul_generator_left, mul_sub]

/-- **Changing the generator norms**: on the component of multidegree `ν`, the form with generator
norms `c i` is `∏ᵢ cᵢ^(νᵢ)` times the form for which the generators have norm one. -/
theorem halfPairingWithNorms_eq_mul_of_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) (y : Half χ hχ) :
    halfPairingWithNorms χ hχ c x y = (ν.prod fun i n => c i ^ n) * halfPairing χ hχ x y := by
  rw [halfPairingWithNorms_apply, halfScale_eq_smul_of_mem_halfGradedPiece χ hχ c hx, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- If the form with generator norms `1` is perfect on a multidegree component, then so is the form
with any generator norms that are units. -/
theorem isPerfPair_halfPairingWithNorms_restrict {c : I → R} (hc : ∀ i, IsUnit (c i)) (ν : I →₀ ℕ)
    [((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).IsPerfPair] :
    ((halfPairingWithNorms χ hχ c).restrict (halfGradedPiece χ hχ ν)).IsPerfPair := by
  obtain ⟨u, hu⟩ : IsUnit (ν.prod fun i n => c i ^ n) :=
    IsUnit.prod_iff.mpr fun i _ => (hc i).pow _
  have h : (halfPairingWithNorms χ hχ c).restrict (halfGradedPiece χ hχ ν) =
      ((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).compl₁₂
        (LinearEquiv.smulOfUnit u).toLinearMap (LinearEquiv.refl R _).toLinearMap :=
    LinearMap.ext₂ fun x y => by
      simpa [← hu] using
        halfPairingWithNorms_eq_mul_of_mem_halfGradedPiece χ hχ c x.property y
  rw [h]
  infer_instance

/-- The form with generator norms pairs distinct multidegree components to zero. -/
theorem halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : Half χ hχ} (hx : x ∈ halfGradedPiece χ hχ μ) (hy : y ∈ halfGradedPiece χ hχ ν) :
    halfPairingWithNorms χ hχ c x y = 0 := by
  rw [halfPairingWithNorms_apply]
  exact halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ h
    (halfScale_mem_halfGradedPiece χ hχ c hx) hy

/-- The form on the half algebra is nondegenerate when every generator norm is a unit. -/
theorem halfPairingWithNorms_nondegenerate (hc : ∀ i, IsUnit (c i)) :
    (halfPairingWithNorms χ hχ c).Nondegenerate := by
  apply (isSymm_halfPairingWithNorms χ hχ c).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  apply (halfMk_eq_zero_iff χ hχ x).mpr
  rw [← ker_freePairingWithNorms χ c hc, LinearMap.mem_ker, LinearMap.ext_iff]
  intro y
  simpa only [halfPairingWithNorms_halfMk, LinearMap.zero_apply] using hx (halfMk χ hχ y)

/-- When every generator norm is a unit, the form restricted to one multidegree component is
nondegenerate. -/
theorem halfPairingWithNorms_restrict_nondegenerate (hc : ∀ i, IsUnit (c i)) (ν : I →₀ ℕ) :
    ((halfPairingWithNorms χ hχ c).restrict (halfGradedPiece χ hχ ν)).Nondegenerate :=
  (halfPairingWithNorms_nondegenerate χ hχ c hc).restrict_of_orthogonal (halfGradedPiece χ hχ)
    (fun _ _ h _ hx _ hy ↦ halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ c h hx hy)
    ν

end Half

namespace CartanDatum

variable {K I X Y : Type*} [Field K] [DecidableEq I] [AddCommGroup X] [AddCommGroup Y]
  (D : CartanDatum I X Y) (q : K)

/-- Lusztig's form on the Cartan half algebra, with simple-generator norms `(1 - qᵢ⁻²)⁻¹`. -/
def lusztigHalfPairing :
    LinearMap.BilinForm K (Half (cartanBraiding D q) (cartanBraiding_symm D q)) :=
  halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q)
    (fun i => (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹)

/-- Lusztig's form is the weighted half pairing with norms `(1 - qᵢ⁻²)⁻¹`. -/
theorem lusztigHalfPairing_def : D.lusztigHalfPairing q =
    halfPairingWithNorms (cartanBraiding D q) (cartanBraiding_symm D q)
      (fun i => (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹) := (rfl)

/-- On the component of multidegree `ν`, Lusztig's form is `∏ᵢ (1 - qᵢ⁻²)^(-νᵢ)` times the form for
which the generators have norm one. For `q = v⁻¹` the latter is Kashiwara's form for the parameter
`v`, and the factor is `∏ᵢ (1 - vᵢ²)^(-νᵢ)`. -/
theorem lusztigHalfPairing_eq_mul_of_mem_halfGradedPiece {ν : I →₀ ℕ}
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) ν)
    (y : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    D.lusztigHalfPairing q x y =
      (ν.prod fun i n => (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ ^ n) *
        halfPairing (cartanBraiding D q) (cartanBraiding_symm D q) x y := by
  rw [lusztigHalfPairing_def, halfPairingWithNorms_eq_mul_of_mem_halfGradedPiece _ _ _ hx]

section Adjunctions

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "L" => halfRemove (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "R" => halfRemoveRight (cartanBraiding D q) (cartanBraiding_symm D q)

/-- Lusztig's form is symmetric. -/
theorem isSymm_lusztigHalfPairing : (D.lusztigHalfPairing q).IsSymm :=
  isSymm_halfPairingWithNorms _ _ _

/-- Pairing with the unit for Lusztig's form computes the augmentation. -/
@[simp]
theorem lusztigHalfPairing_one_left (y : H) :
    D.lusztigHalfPairing q 1 y = halfAugmentation _ _ y :=
  halfPairingWithNorms_one_left _ _ _ y

/-- Pairing on the right with the unit for Lusztig's form computes the augmentation. -/
@[simp]
theorem lusztigHalfPairing_one_right (x : H) :
    D.lusztigHalfPairing q x 1 = halfAugmentation _ _ x :=
  halfPairingWithNorms_one_right _ _ _ x

/-- For Lusztig's form, left multiplication by `θᵢ` is adjoint to `(1 - qᵢ⁻²)⁻¹ Lᵢ`. -/
@[simp]
theorem lusztigHalfPairing_generator_mul_left (i : I) (x y : H) :
    D.lusztigHalfPairing q (θ i * x) y =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ * D.lusztigHalfPairing q x (L i y) :=
  halfPairingWithNorms_generator_mul_left _ _ _ i x y

/-- For Lusztig's form, right multiplication by `θᵢ` is adjoint to `(1 - qᵢ⁻²)⁻¹ Rᵢ`. -/
theorem lusztigHalfPairing_mul_generator_left (i : I) (x y : H) :
    D.lusztigHalfPairing q (x * θ i) y =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ * D.lusztigHalfPairing q x (R i y) :=
  halfPairingWithNorms_mul_generator_left _ _ _ i x y

/-- For Lusztig's form, left multiplication by `θᵢᵐ` is adjoint to `(1 - qᵢ⁻²)^(-m) Lᵢᵐ`. -/
theorem lusztigHalfPairing_generator_pow_mul_left (i : I) (m : ℕ) (x y : H) :
    D.lusztigHalfPairing q (θ i ^ m * x) y =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ ^ m * D.lusztigHalfPairing q x ((L i)^[m] y) :=
  halfPairingWithNorms_generator_pow_mul_left _ _ _ i m x y

/-- Diagonal scalings are self-adjoint for Lusztig's form. -/
theorem lusztigHalfPairing_halfScale_left (d : I → K) (x y : H) :
    D.lusztigHalfPairing q (halfScale _ _ d x) y = D.lusztigHalfPairing q x (halfScale _ _ d y) :=
  halfPairingWithNorms_halfScale_left _ _ _ d x y

/-- The adjoint of the skew commutator `x ↦ θᵢ x - σᵢ(x) θᵢ` for Lusztig's form. -/
theorem lusztigHalfPairing_halfAd_left (i : I) (x y : H) :
    D.lusztigHalfPairing q (halfAd _ _ i x) y = (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ *
      (D.lusztigHalfPairing q x (L i y) -
        D.lusztigHalfPairing q (halfScale _ _ (cartanBraiding D q i) x) (R i y)) :=
  halfPairingWithNorms_halfAd_left _ _ _ i x y

end Adjunctions

/-- The simple generators are orthogonal for Lusztig's form, with norms `(1 - qᵢ⁻²)⁻¹`. -/
@[simp]
theorem lusztigHalfPairing_generator_generator (i j : I) :
    D.lusztigHalfPairing q (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i)
      (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) j) =
      if i = j then (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ else 0 := by
  simp only [lusztigHalfPairing_def, halfPairingWithNorms_generator_generator]

/-- For `i ≠ j` the norm of `α θᵢ θⱼ + β θⱼ θᵢ` for Lusztig's form is
`(1 - qᵢ⁻²)⁻¹ (1 - qⱼ⁻²)⁻¹ (α² + β² + 2 α β qᵢ^(aᵢⱼ))`. -/
theorem lusztigHalfPairing_smul_add_smul_self {i j : I} (h : i ≠ j) (α β : K) :
    let θ := halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)
    D.lusztigHalfPairing q (α • (θ i * θ j) + β • (θ j * θ i))
        (α • (θ i * θ j) + β • (θ j * θ i)) =
      (1 - ((q ^ D.symmetrizer i) ^ 2)⁻¹)⁻¹ * (1 - ((q ^ D.symmetrizer j) ^ 2)⁻¹)⁻¹ *
        (α ^ 2 + β ^ 2 + 2 * α * β * (q ^ D.symmetrizer i) ^ D.cartan i j) := by
  intro θ
  rw [lusztigHalfPairing_def, halfPairingWithNorms_smul_add_smul_self _ _ _ h, cartanBraiding_apply]

variable {q} in
/-- Lusztig's form is nondegenerate when every `qᵢ²` differs from one. -/
theorem lusztigHalfPairing_nondegenerate (hq : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) :
    (D.lusztigHalfPairing q).Nondegenerate := by
  rw [lusztigHalfPairing_def]
  apply halfPairingWithNorms_nondegenerate
  intro i
  exact (inv_ne_zero (sub_ne_zero.mpr (by simpa [eq_comm] using hq i))).isUnit

end CartanDatum

end TauCeti
