/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates.CMType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import TauCeti.Algebra.Star.Pi

/-!
# Rational unitary transvections on framed hermitian spaces

For a framed hermitian space `V` over a CM field `E` with CM type `Φ`, a rational isotropic vector
`y : ι → E` and a purely imaginary scalar `p ∈ E` (`star p = -p`) define a rational unitary
transvection in `U(V.gram)(E)`. This file computes the finite and archimedean images of this
transvection under `V.finiteRationalEmbedding` and `V.infiniteRationalEmbedding`:

* `FramedHermitianSpace.finiteRationalEmbedding_unitaryTransvection_mem_principalUnitaryLevel`:
  for `y ∈ V.lattice` and `p ∈ 𝓞_E`, the finite component lies in the principal congruence subgroup
  `K(p)`.
* `FramedHermitianSpace.coe_fockUnitaryAt_infiniteRationalEmbedding_unitaryTransvection`:
  for arbitrary `p ∈ E` with `star p = -p`, the archimedean component at `w` (read through `Φ`) is
  the complex unitary transvection along `V.cmArchCoordsAt Φ w y` with parameter `-Φ_w(p)`.

## Attribution

Ported and refactored from `src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit `6286ac860`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). Here the
rational transvection is constructed directly via `Matrix.unitaryGroupOf.unitaryTransvection` on
`V.gram` and transported through `V.finiteRationalEmbedding` and `V.infiniteRationalEmbedding`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

private theorem inv_mul_map_unitaryTransvection_mul {R : Type*} [CommRing R] [StarRing R]
    (f : E →+* R) (hf : ∀ x : E, f (star x) = star (f x)) {y : ι → E} {p : E}
    (hp : star p = -p) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0)
    (P : GL ι R) (D : Matrix ι ι R)
    (hPD : star (↑P⁻¹ : Matrix ι ι R) * D = V.gram.map f * (↑P : Matrix ι ι R)) :
    (↑P⁻¹ : Matrix ι ι R) *
        ((GeneralLinearGroup.map f
          (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-p)
            (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso) :
            GL ι E)) : Matrix ι ι R) *
        (↑P : Matrix ι ι R) =
      1 + (-f p) •
        vecMulVec ((↑P⁻¹ : Matrix ι ι R) *ᵥ (f ∘ y))
          (star ((↑P⁻¹ : Matrix ι ι R) *ᵥ (f ∘ y)) ᵥ* D) := by
  have hgl : ((GeneralLinearGroup.map f
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-p)
        (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso) :
        GL ι E)) : Matrix ι ι R) =
      1 + (-f p) • vecMulVec (f ∘ y) (star (f ∘ y) ᵥ* V.gram.map f) := by
    rw [GeneralLinearGroup.val_map_apply, unitaryGroupOf.val_unitaryTransvection,
      Matrix.map_unitaryTransvection_starRingEnd f hf, map_neg, unitaryTransvection_def,
      TauCeti.starRingEnd_comp_eq_star]
  have hvec : star (f ∘ y) ᵥ* (V.gram.map f * (↑P : Matrix ι ι R)) =
      star ((↑P⁻¹ : Matrix ι ι R) *ᵥ (f ∘ y)) ᵥ* D := by
    rw [← hPD, ← Matrix.vecMul_vecMul, Matrix.star_eq_conjTranspose, ← star_mulVec]
  have hinv : (↑P⁻¹ : Matrix ι ι R) * (↑P : Matrix ι ι R) = 1 := P.inv_mul
  simp only [hgl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_vecMul, hvec]

/-- The **finite component of a rational transvection along an isotropic lattice vector** lies in
the principal congruence level `K(p)`. -/
theorem finiteRationalEmbedding_unitaryTransvection_mem_principalUnitaryLevel
    {y : ι → E} {p : 𝓞 E} (hp : star (p : E) = -(p : E))
    (hy : y ∈ V.lattice) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0) :
    V.finiteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso)) ∈
      principalUnitaryLevel E ι (Ideal.span {p}) := by
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  let u : ι → 𝔸ᶠ[E] := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)
  let z : ι → O := fun i ↦ ⟨u i, V.mem_lattice_iff.1 hy i⟩
  let a : O := -algebraMap (𝓞 E) O p
  have ha_coe : (a : 𝔸ᶠ[E]) = -(algebraMap E 𝔸ᶠ[E] (p : E)) := by
    rw [NegMemClass.coe_neg, FiniteAdeleRing.coe_algebraMap_integralAdeles]
  have hmat : ((V.finiteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso)) :
      GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      1 + (-(algebraMap E 𝔸ᶠ[E] (p : E))) • vecMulVec u (star u) := by
    rw [V.coe_finiteRationalEmbedding, Units.val_mul, Units.val_mul]
    simpa only [Matrix.vecMul_one] using V.inv_mul_map_unitaryTransvection_mul (algebraMap E 𝔸ᶠ[E])
      (fun x ↦ algebraMap_star_comm x) hp hy_iso V.frame.2 1
      (by rw [Matrix.mul_one]; exact V.star_inv_frame_snd)
  refine mem_principalUnitaryLevel_of_sub_eq (M := a • vecMulVec z (star z)) (fun i j ↦ ?_)
    (fun i j ↦ ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _
      (neg_mem (FiniteAdeleRing.algebraMap_mem_completedIdeal (Ideal.mem_span_singleton_self p)))
  · have hstar_z : ((star (z j) : O) : 𝔸ᶠ[E]) = star (u j) := coe_star_integralAdeles (z j)
    rw [hmat, Matrix.add_apply, add_sub_cancel_left]
    simp [ha_coe, hstar_z, z, vecMulVec_apply, -algebraMap_smul]

/-- The archimedean component at `w` (read through `Φ`) of the rational unitary transvection along
an isotropic vector `y` with purely imaginary parameter `-p` (`p ∈ E`) is the complex unitary
transvection along `V.cmArchCoordsAt Φ w y` with parameter `-Φ_w(p)`. -/
theorem coe_fockUnitaryAt_infiniteRationalEmbedding_unitaryTransvection
    (Φ : CMType E) (w : InfinitePlace E) {y : ι → E} {p : E}
    (hp : star p = -p) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0) :
    ((fockUnitaryAt Φ w s (V.infiniteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-p)
        (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso))) : GL ι ℂ) :
      Matrix ι ι ℂ) =
      (Fock.signMatrix s).unitaryTransvection (starRingEnd ℂ) (V.cmArchCoordsAt Φ w y)
        (-(Φ.embedding w p)) := by
  let u : ι → InfiniteAdeleRing E :=
    (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ y)
  have hinf : ((V.infiniteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-p)
        (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso)) :
      GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) =
      (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)).unitaryTransvection
        (starRingEnd (InfiniteAdeleRing E)) u (-(algebraMap E (InfiniteAdeleRing E) p)) := by
    rw [V.coe_infiniteRationalEmbedding, unitaryTransvection_def, TauCeti.starRingEnd_comp_eq_star,
      Units.val_mul, Units.val_mul]
    exact V.inv_mul_map_unitaryTransvection_mul (algebraMap E (InfiniteAdeleRing E))
      (fun x ↦ algebraMap_star_comm x) hp hy_iso V.frame.1
      (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) V.star_inv_frame_fst_mul_diagonal
  have hu : Φ.infiniteAdeleToComplex w ∘ u = V.cmArchCoordsAt Φ w y :=
    funext fun i ↦ (V.cmArchCoordsAt_apply Φ w y i).symm
  rw [coe_fockUnitaryAt, CMType.coe_unitaryAt, hinf,
    Matrix.map_unitaryTransvection_starRingEnd (Φ.infiniteAdeleToComplex w)
      (Φ.infiniteAdeleToComplex_star w), map_neg, Φ.infiniteAdeleToComplex_algebraMap]
  simp [Fock.signMatrix_eq_diagonal, diagonal_map, hu]

end TauCeti.FramedHermitianSpace
