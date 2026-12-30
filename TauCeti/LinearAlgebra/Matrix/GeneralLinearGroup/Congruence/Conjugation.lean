/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Integral conjugates of congruence subgroups

Let `f : R →+* K` be a homomorphism of commutative rings and `g ∈ GL_ι(K)`. The conjugate
`g⁻¹ γ g` of an element `γ` of `GL_ι(R)` need not come from `GL_ι(R)`, but its determinant is that
of `γ`. So, when `f` is injective, it comes from `GL_ι(R)` as soon as its entries come from `R`.

This applies to the elements of a deep enough congruence subgroup. If `K` is an `R`-algebra and
`b g = A` and `c g⁻¹ = B` are integral, then the conjugate of `γ = 1 + b c C` is the integral matrix
`g⁻¹ γ g = 1 + B C A`.

## Main results

* `Matrix.GeneralLinearGroup.mem_range_map_of_map_eq`: along an injective `f`, an invertible matrix
  with entries in `R` and determinant a unit of `R` comes from `GL_ι(R)`.
* `Matrix.GeneralLinearGroup.det_inv_mul_map_mul`: the determinant of `g⁻¹ γ g` is that of `γ`.
* `Matrix.GeneralLinearGroup.inv_mul_map_mul_mem_range_map_of_map_eq`: along an injective `f`, a
  conjugate `g⁻¹ γ g` with entries in `R` comes from `GL_ι(R)`.
* `Matrix.GeneralLinearGroup.inv_mul_map_mul_mem_range_map_algebraMap_of_eq_one_add_smul`: the
  conjugation step for `γ = 1 + b c C`.
* `Matrix.GeneralLinearGroup.inv_mul_map_mul_mem_range_map_algebraMap_of_mem_ker`: the same step for
  `γ` in the kernel of reduction modulo `b c`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R K ι : Type*} [CommRing R] [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Along an injective ring homomorphism `f : R →+* K`, an invertible matrix over `K` whose
determinant is the image of a unit of `R` comes from `GL_ι(R)` as soon as its entries come from
`R`. -/
theorem mem_range_map_of_map_eq {f : R →+* K} (hf : Function.Injective f) {g : GL ι K}
    {A : Matrix ι ι R} (hA : A.map f = g) {u : Rˣ} (hdet : (g : Matrix ι ι K).det = f u) :
    g ∈ (map (n := ι) f).range := by
  have h : f A.det = f u := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, hdet]
  exact ⟨mk'' A (hf h ▸ u.isUnit), Units.ext hA⟩

/-- The determinant of a conjugate `g⁻¹ γ g` of an element `γ` of `GL_ι(R)` by `g ∈ GL_ι(K)` is
the image of the determinant of `γ`. -/
theorem det_inv_mul_map_mul (f : R →+* K) (g : GL ι K) (γ : GL ι R) :
    ((g⁻¹ * map f γ * g : GL ι K) : Matrix ι ι K).det = f (det γ : R) := by
  rw [Units.val_mul, Units.val_mul, det_units_conj', val_det_apply, RingHom.map_det,
    RingHom.mapMatrix_apply, val_map_apply]

/-- Along an injective ring homomorphism `f : R →+* K`, a conjugate `g⁻¹ γ g` of an element `γ` of
`GL_ι(R)` comes from `GL_ι(R)` as soon as its entries come from `R`. -/
theorem inv_mul_map_mul_mem_range_map_of_map_eq {f : R →+* K} (hf : Function.Injective f)
    {g : GL ι K} {γ : GL ι R} {A : Matrix ι ι R} (hA : A.map f = ↑(g⁻¹ * map f γ * g)) :
    g⁻¹ * map f γ * g ∈ (map (n := ι) f).range :=
  mem_range_map_of_map_eq hf hA (det_inv_mul_map_mul f g γ)

variable [Algebra R K]

/-- **The conjugation step of the congruence argument.** Let `algebraMap R K` be injective. If
`b g = A` and `c g⁻¹ = B` are integral and `γ = 1 + b c C` for a matrix `C` over `R`, then the
conjugate `g⁻¹ γ g`, which is the integral matrix `1 + B C A`, lies in `GL_ι(R)`. -/
theorem inv_mul_map_mul_mem_range_map_algebraMap_of_eq_one_add_smul
    (hinj : Function.Injective (algebraMap R K)) {g : GL ι K} {b c : R} {A B C : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : (γ : Matrix ι ι R) = 1 + (b * c) • C) :
    g⁻¹ * map (algebraMap R K) γ * g ∈ (map (n := ι) (algebraMap R K)).range := by
  refine inv_mul_map_mul_mem_range_map_of_map_eq hinj (A := 1 + B * C * A) ?_
  rw [Matrix.map_one_add_mul_mul_eq hA hB g.inv_mul, Units.val_mul, Units.val_mul, val_map_apply,
    hγ]

/-- **Conjugating a congruence subgroup.** Let `algebraMap R K` be injective. If `b g` and `c g⁻¹`
are integral and `γ ∈ GL_ι(R)` lies in the kernel of reduction modulo `b c`, then `g⁻¹ γ g` lies in
`GL_ι(R)`. -/
theorem inv_mul_map_mul_mem_range_map_algebraMap_of_mem_ker
    (hinj : Function.Injective (algebraMap R K)) {g : GL ι K} {b c : R} {A B : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : γ ∈ (map (n := ι) (Ideal.Quotient.mk (Ideal.span {b * c}))).ker) :
    g⁻¹ * map (algebraMap R K) γ * g ∈ (map (n := ι) (algebraMap R K)).range := by
  -- the entries of `γ - 1` are multiples of `b c`
  choose C hC using fun i j ↦ Ideal.mem_span_singleton'.mp
    ((mem_ker_map_quotientMk_iff _).mp hγ i j)
  have hγC : (γ : Matrix ι ι R) = 1 + (b * c) • Matrix.of C := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm, hC,
      add_sub_cancel]
  exact inv_mul_map_mul_mem_range_map_algebraMap_of_eq_one_add_smul hinj hA hB hγC

end Matrix.GeneralLinearGroup
