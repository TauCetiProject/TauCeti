/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import Mathlib.Algebra.FiniteSupport.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.InnerProductSpace.NormDet.Frobenius
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.Height.Arakelov.Extension
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# The archimedean part of the Euclidean height

Let `K` be a number field and `f` a finite family of elements of `K`, for instance the entries of
a tensor or a matrix over `K`. At an infinite place `w`, the Euclidean norm `‖f‖_w` is the norm of
the image of `f` under an embedding `K → ℂ` inducing `w`
(`NumberField.InfinitePlace.archNorm`). Its weighted logarithm

`arch f = ∑_w n_w log₂ ‖f‖_w`, with the local weights `n_w = mult w / [K : ℚ]`,

is the archimedean part of the logarithmic Euclidean height (`TauCeti.arch`). The finite part is
the sum over the finite places of `log₂ max_i |f i|_v`, where `|·|_v` is the degree-normalized
absolute value `TauCeti.GlobalNumberFields.normAbs`, so that

`log₂ height2 f = arch f + ∑_{v finite} log₂ max_i |f i|_v`

(`TauCeti.logb_height2`). Since `height2 f ≥ 1` for `f ≠ 0` (`TauCeti.one_le_height2_of_ne_zero`)
and `height2` is invariant under scaling by `K^×` (`TauCeti.height2_smul`), the right side is
nonnegative and invariant under scaling; `TauCeti.absoluteHeight2_eq` identifies `height2` with
the absolute Euclidean height `TauCeti.absoluteHeight2`.

If `f` is integral at every finite place outside a finite set `S`, the finite terms outside `S` are
at most zero. So `arch f` plus the finite terms at the places of `S` bounds `log₂ height2 f` from
above (`TauCeti.logb_height2_le_arch_add_sum`). In particular `arch f ≥ 0` for a family of
algebraic integers (`TauCeti.arch_nonneg`). These are the forms in which the archimedean size of
an integral tensor enters bounds proved with the product formula, whose logarithmic form is
`TauCeti.GlobalNumberFields.finsum_log_normAbs`.

For a matrix `B` over `K`, `‖B‖_w` is the Frobenius norm of the image of `B` under `w.embedding`
(`NumberField.InfinitePlace.archNorm_eq_frobenius_norm_map`). So the determinant bounds for complex
matrices hold at every infinite place: Hadamard's inequality `w (det B) ≤ (‖B‖_w / √N) ^ N` for
`B` of size `N`, and `w (det B) ≤ ‖B‖_w ^ k ‖B - Z‖_w ^ (N - k)` when `Z` has rank at most `k ≤ N`.

Neither part depends on the number field in which `f` is read. For a finite extension `L / K`, the
infinite places of `L` above an infinite place `v` of `K` restrict `‖·‖_w` to `‖·‖_v`, and their
multiplicities add up to `mult v · [L : K]`, so `arch` is unchanged under `K → L`
(`TauCeti.arch_algebraMap`). As `height2` is unchanged too (`TauCeti.height2_algebraMap`), so is
the sum of the finite terms (`TauCeti.finsum_logb_iSup_normAbs_algebraMap`).

## Main definitions

* `NumberField.InfinitePlace.archNorm`: the Euclidean norm `‖f‖_w` of a finite family at an
  infinite place.
* `TauCeti.arch`: the weighted sum `∑_w n_w log₂ ‖f‖_w` over the infinite places.

## Main results

* `NumberField.InfinitePlace.apply_det_le_archNorm_div_sqrt_pow`: Hadamard's inequality at an
  infinite place.
* `NumberField.InfinitePlace.apply_det_le_archNorm_pow_mul_archNorm_sub_pow`: the determinant
  near a matrix of low rank, at an infinite place.
* `NumberField.InfinitePlace.sum_archNorm_map_intCast_mulVec_sq`: integer matrices whose Gram
  matrices add up to `N` times the identity multiply the sum of the squared Euclidean norms by `N`.
* `TauCeti.height2_eq_prod_archNorm_rpow_mul_finprod`: `height2` as a product over the places,
  in terms of `archNorm` and `normAbs`.
* `TauCeti.logb_height2`: `log₂ height2 f = arch f + ∑_{v finite} log₂ max_i |f i|_v`.
* `TauCeti.arch_comp_le`: the archimedean size of a nonzero subfamily is at most that of the
  family.
* `TauCeti.arch_smul`: `arch (c • f) = ∑_w log₂ |c|_w + arch f`.
* `TauCeti.sum_logb_normAbs_inr_le_mul_arch_add`: bounds `log₂ w (x) ≤ C log₂ ‖f‖_w + D` at all
  infinite places `w` give `∑_w log₂ |x|_w ≤ C arch f + D`.
* `TauCeti.sum_logb_normAbs_inr_det_le`: Hadamard's inequality at all infinite places gives
  `∑_w log₂ |det B|_w ≤ N arch f - N (1/2) log₂ N` for `B` of size `N` with `‖B‖_w ≤ ‖f‖_w`.
* `TauCeti.sum_logb_normAbs_inr_prod_le`: the inequality of arithmetic and geometric means at all
  infinite places, `∑_w log₂ |∏ i, d i|_w ≤ N arch f - N (1/2) log₂ N` for a family `d` of size
  `N` with `‖d‖_w ≤ ‖f‖_w`.
* `TauCeti.logb_height2_le_arch_add_sum`: for a family that is integral at every finite place
  outside a finite set `S`, `log₂ height2 f ≤ arch f + ∑_{v ∈ S} log₂ max_i |f i|_v`.
* `TauCeti.arch_nonneg`: `arch f ≥ 0` for a family of algebraic integers.
* `TauCeti.arch_algebraMap` and `TauCeti.finsum_logb_iSup_normAbs_algebraMap`: the archimedean
  size and the sum of the finite terms do not change under a finite extension of number fields.

## References

* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §6.1 (the local factors of the Euclidean height).
-/

public noncomputable section

open Finset Module NumberField Real
open IsDedekindDomain (HeightOneSpectrum)
open TauCeti.GlobalNumberFields (normAbs normAbs_nonneg normAbs_pos normAbs_inr
  normalizedAbsValue)

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] {κ : Type*} [Fintype κ]

/-- The Euclidean norm `‖f‖_w = √(∑ x, w (f x) ^ 2)` of a finite family `f` of elements of a
number field at an infinite place `w`: the Euclidean norm of the image of `f` under an embedding
into `ℂ` inducing `w` (`NumberField.InfinitePlace.archNorm_eq_norm`). -/
def archNorm (w : InfinitePlace K) (f : κ → K) : ℝ :=
  √(∑ x, w (f x) ^ 2)

theorem archNorm_def (w : InfinitePlace K) (f : κ → K) :
    w.archNorm f = √(∑ x, w (f x) ^ 2) := (rfl)

/-- `archNorm` is the Euclidean norm of the image of the family under `w.embedding`. -/
theorem archNorm_eq_norm (w : InfinitePlace K) (f : κ → K) :
    w.archNorm f = ‖WithLp.toLp 2 (fun x ↦ w.embedding (f x))‖ := by
  simp [archNorm_def, EuclideanSpace.norm_eq, norm_embedding_eq]

theorem archNorm_nonneg (w : InfinitePlace K) (f : κ → K) : 0 ≤ w.archNorm f :=
  sqrt_nonneg _

@[simp]
theorem archNorm_zero (w : InfinitePlace K) : w.archNorm (0 : κ → K) = 0 := by
  simp [archNorm_def]

@[simp]
theorem archNorm_eq_zero_iff {w : InfinitePlace K} {f : κ → K} : w.archNorm f = 0 ↔ f = 0 := by
  rw [archNorm_eq_norm, norm_eq_zero, WithLp.toLp_eq_zero, funext_iff, funext_iff]
  simp

@[simp]
theorem archNorm_pos_iff {w : InfinitePlace K} {f : κ → K} : 0 < w.archNorm f ↔ f ≠ 0 := by
  rw [(archNorm_nonneg w f).lt_iff_ne', Ne, archNorm_eq_zero_iff]

/-- Each entry of a family is bounded at `w` by the Euclidean norm of the family. -/
theorem apply_le_archNorm (w : InfinitePlace K) (f : κ → K) (x : κ) : w (f x) ≤ w.archNorm f :=
  le_sqrt_of_sq_le <| single_le_sum (fun y _ ↦ sq_nonneg (w (f y))) (mem_univ x)

@[simp]
theorem archNorm_smul (w : InfinitePlace K) (c : K) (f : κ → K) :
    w.archNorm (c • f) = w c * w.archNorm f := by
  simp_rw [archNorm_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow, ← mul_sum,
    sqrt_mul (sq_nonneg _), sqrt_sq (apply_nonneg w c)]

@[simp]
theorem archNorm_neg (w : InfinitePlace K) (f : κ → K) : w.archNorm (-f) = w.archNorm f := by
  simp [archNorm_def, ← norm_embedding_eq]

/-- The triangle inequality for the Euclidean norm at `w`. -/
theorem archNorm_add_le (w : InfinitePlace K) (f g : κ → K) :
    w.archNorm (f + g) ≤ w.archNorm f + w.archNorm g := by
  simpa [archNorm_eq_norm, ← WithLp.toLp_add, Pi.add_def] using
    norm_add_le (WithLp.toLp 2 fun x ↦ w.embedding (f x)) (WithLp.toLp 2 fun x ↦ w.embedding (g x))

/-- The Euclidean norm at `w` is unchanged by a bijective reindexing of the family. -/
@[simp]
theorem archNorm_comp_equiv {ι : Type*} [Fintype ι] (w : InfinitePlace K) (e : ι ≃ κ)
    (f : κ → K) : w.archNorm (f ∘ e) = w.archNorm f := by
  simp_rw [archNorm_def, Function.comp_apply, e.sum_comp fun x ↦ w (f x) ^ 2]

/-- The Euclidean norm at `w` of a subfamily is at most that of the family. -/
theorem archNorm_comp_le {ι : Type*} [Fintype ι] (w : InfinitePlace K) {e : ι → κ}
    (he : Function.Injective e) (f : κ → K) : w.archNorm (f ∘ e) ≤ w.archNorm f := by
  rw [archNorm_def, archNorm_def]
  refine sqrt_le_sqrt ?_
  simpa using sum_le_univ_sum_of_nonneg (s := univ.map ⟨e, he⟩) fun x ↦ sq_nonneg (w (f x))

/-- The Euclidean norm at the restriction `w.comap φ` of an infinite place `w` of `L` along
`φ : K →+* L` is the Euclidean norm at `w` of the image of the family under `φ`. -/
@[simp]
theorem archNorm_comap {L : Type*} [Field L] (w : InfinitePlace L) (φ : K →+* L) (f : κ → K) :
    (w.comap φ).archNorm f = w.archNorm (φ ∘ f) := by
  simp [archNorm_def]

section Matrix

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm at `w` of the entries of a matrix `B` over `K` is the Frobenius norm of the
image of `B` under `w.embedding`. -/
theorem archNorm_eq_frobenius_norm_map (w : InfinitePlace K) (B : Matrix ι κ K) :
    w.archNorm (fun p : ι × κ ↦ B p.1 p.2) =
      (open scoped Matrix.Norms.Frobenius in ‖B.map w.embedding‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [archNorm_def, ← sqrt_sq (norm_nonneg (B.map w.embedding)),
    Matrix.frobenius_norm_sq_eq_sum_norm_sq, Fintype.sum_prod_type]
  simp [norm_embedding_eq]

open scoped Matrix in
/-- **Averaging the Euclidean norm over a family of integer matrices.** Let `M e`, for `e` in a
finite type, be integer matrices whose Gram matrices `(M e)ᵀ * M e` add up to `N` times the
identity. Then the squared Euclidean norms at `w` of the images of any family `f` over `K` add up
to `N ‖f‖_w²`. -/
theorem sum_archNorm_map_intCast_mulVec_sq (w : InfinitePlace K) {Ξ : Type*} [Fintype Ξ]
    [DecidableEq κ] (M : Ξ → Matrix ι κ ℤ) {N : ℕ}
    (hM : ∑ e, (M e)ᵀ * M e = (N : Matrix κ κ ℤ)) (f : κ → K) :
    ∑ e, w.archNorm ((M e).map (Int.castRingHom K) *ᵥ f) ^ 2 = N * w.archNorm f ^ 2 := by
  set v : κ → ℂ := fun x => w.embedding (f x)
  set A : Ξ → Matrix ι κ ℂ := fun e => (M e).map (Int.castRingHom ℂ)
  -- The image in `ℂ` of `M e *ᵥ f` is `A e *ᵥ v`.
  have hmap (e : Ξ) :
      (fun y => w.embedding (((M e).map (Int.castRingHom K) *ᵥ f) y)) = A e *ᵥ v := by
    ext y
    simp [A, v, Matrix.mulVec, dotProduct]
  -- The Gram identity, read in `ℂ`.
  have hA : ∑ e, (A e)ᴴ * A e = (N : Matrix κ κ ℂ) := by
    have hAA (e : Ξ) : (A e)ᴴ * A e = (Int.castRingHom ℂ).mapMatrix ((M e)ᵀ * M e) := by
      have hAH : (A e)ᴴ = (M e)ᵀ.map (Int.castRingHom ℂ) := by
        ext x y
        simp [A]
      rw [hAH, RingHom.mapMatrix_apply, Matrix.map_mul]
    rw [sum_congr rfl fun e _ => hAA e, ← map_sum, hM, map_natCast]
  -- The squared norms are the Hermitian squares `star u ⬝ᵥ u` in `ℂ`.
  have key : ((∑ e, w.archNorm ((M e).map (Int.castRingHom K) *ᵥ f) ^ 2 : ℝ) : ℂ) =
      ((N * w.archNorm f ^ 2 : ℝ) : ℂ) :=
    calc ((∑ e, w.archNorm ((M e).map (Int.castRingHom K) *ᵥ f) ^ 2 : ℝ) : ℂ)
        = ∑ e, star (A e *ᵥ v) ⬝ᵥ (A e *ᵥ v) := by
          rw [Complex.ofReal_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [archNorm_eq_norm, hmap]
          exact (EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 (A e *ᵥ v))).symm
      _ = ∑ e, star v ⬝ᵥ (((A e)ᴴ * A e) *ᵥ v) :=
          sum_congr rfl fun e _ =>
            (Matrix.star_dotProduct_conjTranspose_mul_mulVec (A e) (A e) v v).symm
      _ = star v ⬝ᵥ ((N : Matrix κ κ ℂ) *ᵥ v) := by
          rw [← dotProduct_sum, ← Matrix.sum_mulVec, hA]
      _ = ((N * w.archNorm f ^ 2 : ℝ) : ℂ) := by
          rw [Matrix.natCast_mulVec, dotProduct_smul, smul_eq_mul, archNorm_eq_norm,
            Complex.ofReal_mul, Complex.ofReal_natCast]
          exact congrArg _ (EuclideanSpace.star_dotProduct_self_eq_norm_sq (WithLp.toLp 2 v))
  exact_mod_cast key

variable [DecidableEq ι]

/-- The Euclidean norm at `w` of the entries of a diagonal matrix is that of its diagonal
(`Matrix.frobenius_norm_diagonal`). -/
theorem archNorm_diagonal (w : InfinitePlace K) (d : ι → K) :
    w.archNorm (fun p : ι × ι ↦ Matrix.diagonal d p.1 p.2) = w.archNorm d := by
  open scoped Matrix.Norms.Frobenius in
  rw [archNorm_eq_frobenius_norm_map, Matrix.diagonal_map (map_zero _),
    Matrix.frobenius_norm_diagonal, archNorm_eq_norm]

/-- **Hadamard's inequality at an infinite place.** For a square matrix `B` of size `N` over `K`,
`w (det B) ≤ (‖B‖_w / √N) ^ N`, where `‖B‖_w` is the Euclidean norm at `w` of the entries of
`B`. -/
theorem apply_det_le_archNorm_div_sqrt_pow (w : InfinitePlace K) (B : Matrix ι ι K) :
    w B.det ≤ (w.archNorm (fun p : ι × ι ↦ B p.1 p.2) / √(Fintype.card ι : ℝ)) ^
      Fintype.card ι := by
  rw [archNorm_eq_frobenius_norm_map, ← norm_embedding_eq, RingHom.map_det,
    RingHom.mapMatrix_apply]
  exact Matrix.norm_det_le_frobenius_norm_div_sqrt_pow (B.map w.embedding)

/-- **The determinant near a matrix of low rank, at an infinite place.** For square matrices `B`
and `Z` of size `N` over `K` with `Z` of rank at most `k ≤ N`,
`w (det B) ≤ ‖B‖_w ^ k * ‖B - Z‖_w ^ (N - k)`, where `‖·‖_w` is the Euclidean norm at `w` of the
entries. -/
theorem apply_det_le_archNorm_pow_mul_archNorm_sub_pow (w : InfinitePlace K)
    (B Z : Matrix ι ι K) {k : ℕ} (hZ : Z.rank ≤ k) (hk : k ≤ Fintype.card ι) :
    w B.det ≤ w.archNorm (fun p : ι × ι ↦ B p.1 p.2) ^ k *
      w.archNorm (fun p : ι × ι ↦ (B - Z) p.1 p.2) ^ (Fintype.card ι - k) := by
  open scoped Matrix.Norms.L2Operator in
  rw [archNorm_eq_frobenius_norm_map, archNorm_eq_frobenius_norm_map, ← norm_embedding_eq,
    RingHom.map_det]
  refine (Matrix.norm_det_le_l2_opNorm_pow_mul_l2_opNorm_sub_pow _ (Z.map w.embedding)
    ((Z.rank_map _).trans_le hZ) hk).trans ?_
  -- The `ℓ²` operator norm is at most the Frobenius norm.
  rw [RingHom.mapMatrix_apply, ← Matrix.map_sub _ (map_sub w.embedding)]
  exact mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_le_frobenius_norm (B.map w.embedding)) _)
    (pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.l2_opNorm_le_frobenius_norm ((B - Z).map w.embedding)) _)
    (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg ((norm_nonneg _).trans (Matrix.l2_opNorm_le_frobenius_norm (B.map w.embedding))) _)

end Matrix

end NumberField.InfinitePlace

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K] {κ : Type*} [Fintype κ]

/-- The archimedean size `arch f = ∑_w n_w log₂ ‖f‖_w` of a finite family `f` of elements of a
number field, summed over the infinite places `w` with the weights `n_w = mult w / [K : ℚ]`,
where `‖f‖_w` is `NumberField.InfinitePlace.archNorm`. It is the archimedean part of the
logarithmic Euclidean height (`TauCeti.logb_height2`), and is `0` at the zero family. -/
def arch (f : κ → K) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * logb 2 (w.archNorm f)

theorem arch_def (f : κ → K) :
    arch f = ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * logb 2 (w.archNorm f) := (rfl)

@[simp]
theorem arch_zero : arch (0 : κ → K) = 0 := by
  simp [arch_def]

/-- The archimedean size is unchanged by a bijective reindexing of the family. -/
@[simp]
theorem arch_comp_equiv {ι : Type*} [Fintype ι] (e : ι ≃ κ) (f : κ → K) :
    arch (f ∘ e) = arch f := by
  simp [arch_def]

/-- The archimedean size of a nonzero subfamily is at most that of the family: at every infinite
place the Euclidean norm of a subfamily is at most that of the family
(`NumberField.InfinitePlace.archNorm_comp_le`). -/
theorem arch_comp_le {ι : Type*} [Fintype ι] {e : ι → κ} (he : Function.Injective e) {f : κ → K}
    (hf : f ∘ e ≠ 0) : arch (f ∘ e) ≤ arch f :=
  Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
    (logb_le_logb_of_le one_lt_two (InfinitePlace.archNorm_pos_iff.2 hf)
      (InfinitePlace.archNorm_comp_le w he f))
    (by positivity)

/-- Scaling a nonzero family by `c ≠ 0` adds `∑_w log₂ |c|_w` to its archimedean size, where
`|c|_w = w c ^ (mult w / [K : ℚ])` is the degree-normalized absolute value
`TauCeti.GlobalNumberFields.normAbs`. -/
theorem arch_smul {c : K} (hc : c ≠ 0) {f : κ → K} (hf : f ≠ 0) :
    arch (c • f) = ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) c) + arch f := by
  simp_rw [arch_def, ← sum_add_distrib, InfinitePlace.archNorm_smul,
    logb_mul (InfinitePlace.pos_iff.mpr hc).ne' (InfinitePlace.archNorm_pos_iff.mpr hf).ne',
    normAbs_inr, logb_rpow_eq_mul_logb_of_pos (InfinitePlace.pos_iff.mpr hc), mul_add]

/-- A bound `log₂ w (x) ≤ C log₂ ‖f‖_w + D` at every infinite place `w`, with constants `C` and `D`
not depending on `w`, gives the bound `C * arch f + D` on the sum of the logarithms `log₂ |x|_w` of
the degree-normalized absolute values: the weights `n_w = mult w / [K : ℚ]` sum to `1`. -/
theorem sum_logb_normAbs_inr_le_mul_arch_add {x : K} (f : κ → K) (C D : ℝ)
    (h : ∀ w : InfinitePlace K, logb 2 (w x) ≤ C * logb 2 (w.archNorm f) + D) :
    ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) x) ≤ C * arch f + D := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have hn : ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K = 1 := by
    rw [← sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hd.ne']
  calc ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) x)
      = ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * logb 2 (w x) := by
        refine sum_congr rfl fun w _ ↦ ?_
        rw [logb, GlobalNumberFields.log_normAbs_inr, mul_div_assoc, ← logb]
    _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * (C * logb 2 (w.archNorm f) + D) :=
        sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (by positivity)
    _ = C * arch f + D := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, hn, one_mul, arch_def, mul_sum]
        congr 1
        exact sum_congr rfl fun w _ ↦ by ring

/-- **Hadamard's inequality over all infinite places.** If `B` is a square matrix of size `N` with
nonzero determinant, and the Euclidean norm of its entries at every infinite place `w` is at most
`‖f‖_w`, then the logarithms `log₂ |det B|_w` of the degree-normalized absolute values sum to at
most `N arch f - N (1/2) log₂ N`. -/
theorem sum_logb_normAbs_inr_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K}
    (hB : B.det ≠ 0) (f : κ → K)
    (hBf : ∀ w : InfinitePlace K, w.archNorm (fun p : ι × ι ↦ B p.1 p.2) ≤ w.archNorm f) :
    ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) B.det) ≤
      Fintype.card ι * arch f - Fintype.card ι * (1 / 2 * logb 2 (Fintype.card ι)) := by
  obtain hN | hN := (Fintype.card ι).eq_zero_or_pos
  · have := Fintype.card_eq_zero_iff.1 hN
    simp
  have hN0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  rw [sub_eq_add_neg]
  refine sum_logb_normAbs_inr_le_mul_arch_add f _ _ fun w ↦ ?_
  -- `B ≠ 0`, so `‖f‖_w ≥ ‖B‖_w > 0`.
  have := Fintype.card_pos_iff.1 hN
  have hB0 : (fun p : ι × ι ↦ B p.1 p.2) ≠ 0 := fun h0 ↦
    Matrix.ne_zero_of_det_ne_zero hB (Matrix.ext fun i j ↦ congrFun h0 (i, j))
  have hf0 : 0 < w.archNorm f :=
    (InfinitePlace.archNorm_pos_iff.2 hB0).trans_le (hBf w)
  refine (logb_le_logb_of_le one_lt_two (InfinitePlace.pos_iff.2 hB)
    ((InfinitePlace.apply_det_le_archNorm_div_sqrt_pow w B).trans (pow_le_pow_left₀
      (div_nonneg (InfinitePlace.archNorm_nonneg _ _) (sqrt_nonneg _))
      (div_le_div_of_nonneg_right (hBf w) (sqrt_nonneg _)) _))).trans_eq ?_
  rw [logb_pow, logb_div hf0.ne' (sqrt_pos.2 hN0).ne', sqrt_eq_rpow,
    logb_rpow_eq_mul_logb_of_pos hN0]
  ring

/-- **The inequality of arithmetic and geometric means over all infinite places.** If a family `d`
indexed by a finite type of cardinality `N` has a nonzero product, and its Euclidean norm at every
infinite place `w` is at most `‖f‖_w`, then the logarithms `log₂ |∏ i, d i|_w` of the
degree-normalized absolute values sum to at most `N arch f - N (1/2) log₂ N`. This is Hadamard's
inequality (`TauCeti.sum_logb_normAbs_inr_det_le`) for the diagonal matrix of `d`. -/
theorem sum_logb_normAbs_inr_prod_le {ι : Type*} [Fintype ι] {d : ι → K} (hd : ∏ i, d i ≠ 0)
    (f : κ → K) (hdf : ∀ w : InfinitePlace K, w.archNorm d ≤ w.archNorm f) :
    ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) (∏ i, d i)) ≤
      Fintype.card ι * arch f - Fintype.card ι * (1 / 2 * logb 2 (Fintype.card ι)) := by
  classical
  have h := sum_logb_normAbs_inr_det_le (B := Matrix.diagonal d) (by rwa [Matrix.det_diagonal]) f
    fun w ↦ (InfinitePlace.archNorm_diagonal w d).trans_le (hdf w)
  rwa [Matrix.det_diagonal] at h

/-- The Euclidean height as a product over the places: the infinite factors are
`‖f‖_w ^ (mult w / [K : ℚ])`, and the finite factors are the largest degree-normalized absolute
values `max_i |f i|_v`. -/
theorem height2_eq_prod_archNorm_rpow_mul_finprod (f : κ → K) :
    height2 f = (∏ w : InfinitePlace K, w.archNorm f ^ ((w.mult : ℝ) / finrank ℚ K)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, normAbs (.inl v) (f i) := by
  rw [height2_eq, ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  congr 1
  · refine prod_congr rfl fun w _ ↦ ?_
    rw [InfinitePlace.archNorm_def, sqrt_eq_rpow, ← rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [InfinitePlace.norm_embedding_eq]
    congr 1
    · -- `height2` sums over the `Fintype` instance `Fintype.ofFinite κ`.
      convert rfl
    · ring
  · refine finprod_congr fun v ↦ ?_
    conv_rhs => rw [← pow_rpow_inv_natCast (Real.iSup_nonneg fun i ↦ normAbs_nonneg _ (f i))
      (finrank_pos (R := ℚ) (M := K)).ne', GlobalNumberFields.iSup_normAbs_pow_finrank]
    simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      GlobalNumberFields.normalizedAbsValue_inl]

/-- The logarithmic Euclidean height is the sum of the archimedean size `arch f` and of the
logarithms `log₂ max_i |f i|_v` of the largest degree-normalized absolute values at the finite
places. Both sides are `0` for the zero family. -/
theorem logb_height2 (f : κ → K) :
    logb 2 (height2 f) =
      arch f + ∑ᶠ v : HeightOneSpectrum (𝓞 K), logb 2 (⨆ i, normAbs (.inl v) (f i)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [height2_zero, logb_zero, arch_zero, Pi.zero_apply, map_zero, Real.iSup_const_zero,
      finsum_zero, add_zero]
  have harch (w : InfinitePlace K) : 0 < w.archNorm f := InfinitePlace.archNorm_pos_iff.mpr hf
  have hsup (v : HeightOneSpectrum (𝓞 K)) : 0 < ⨆ i, normAbs (.inl v) (f i) := by
    obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
    exact (normAbs_pos _ hi).trans_le
      (le_ciSup (f := fun i ↦ normAbs (.inl v) (f i)) (Set.finite_range _).bddAbove i)
  rw [height2_eq_prod_archNorm_rpow_mul_finprod,
    logb_mul (prod_pos fun w _ ↦ rpow_pos_of_pos (harch w) _).ne'
      (finprod_ne_zero fun v ↦ (hsup v).ne'),
    logb_prod _ _ fun w _ ↦ (rpow_pos_of_pos (harch w) _).ne',
    ← log_div_log, log_finprod hsup, div_eq_mul_inv, finsum_mul, arch_def]
  simp_rw [logb_rpow_eq_mul_logb_of_pos (harch _), ← div_eq_mul_inv, log_div_log]

/-- If `|f i|_v ≤ 1` for all `i` at every finite place `v` outside a finite set `S`, for instance if
`f` is a family of algebraic integers
(`TauCeti.GlobalNumberFields.normAbs_inl_le_one_of_isIntegral`), then the logarithmic Euclidean
height is at most `arch f + ∑_{v ∈ S} log₂ max_i |f i|_v`: the terms at the finite places outside
`S` are at most `0`. -/
theorem logb_height2_le_arch_add_sum {f : κ → K} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hf : ∀ v ∉ S, ∀ i, normAbs (.inl v) (f i) ≤ 1) :
    logb 2 (height2 f) ≤ arch f + ∑ v ∈ S, logb 2 (⨆ i, normAbs (.inl v) (f i)) := by
  classical
  rcases eq_or_ne f 0 with rfl | hne
  · simp only [height2_zero, logb_zero, arch_zero, Pi.zero_apply, map_zero,
      Real.iSup_const_zero, sum_const_zero, add_zero, le_refl]
  -- The finite terms vanish outside a finite set of places, and are at most `0` outside `S`.
  have hfin : Function.HasFiniteSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      logb 2 (⨆ i, normAbs (.inl v) (f i)) := by
    refine ((GlobalNumberFields.hasFiniteMulSupport_iSup_normAbs hne).comp_of_injective
      Sum.inl_injective).subset fun v hv h ↦ hv ?_
    simp only [Function.comp_apply] at h
    simp only [h, logb_one]
  rw [logb_height2, finsum_eq_finsetSum_of_support_subset _ (s := S ∪ hfin.toFinset)
    fun v hv ↦ mem_union_right S (hfin.mem_toFinset.mpr hv)]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonpos subset_union_left fun v _ hv ↦
    logb_nonpos one_lt_two (Real.iSup_nonneg fun i ↦ normAbs_nonneg _ _)
      (Real.iSup_le (hf v hv) zero_le_one)) _

/-- The archimedean size of a family of algebraic integers is nonnegative. For a nonzero family it
is at least the logarithmic Euclidean height (`TauCeti.logb_height2_le_arch_add_sum` with no finite
places), which is nonnegative. -/
theorem arch_nonneg {f : κ → K} (hf : ∀ i, IsIntegral ℤ (f i)) : 0 ≤ arch f := by
  rcases eq_or_ne f 0 with rfl | hne
  · exact arch_zero.ge
  · simpa using (logb_nonneg one_lt_two (one_le_height2_of_ne_zero hne)).trans
      (logb_height2_le_arch_add_sum (S := ∅) fun v _ i ↦
        GlobalNumberFields.normAbs_inl_le_one_of_isIntegral v (hf i))

section Extension

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- **The archimedean size does not depend on the field.** For a finite extension `L / K` of
number fields, the family `f` over `K` and its image over `L` have the same archimedean size. -/
@[simp]
theorem arch_algebraMap (f : κ → K) : arch (algebraMap K L ∘ f) = arch f := by
  -- Group the infinite places of `L` by their restrictions to `K`: the multiplicities of the
  -- places above `v` add up to `mult v · [L : K]`.
  calc arch (algebraMap K L ∘ f)
      = ∑ w : InfinitePlace L, w.mult •
          (logb 2 ((w.comap (algebraMap K L)).archNorm f) / finrank ℚ L) := by
        simp [arch_def, div_mul_eq_mul_div, mul_div_assoc]
    _ = ∑ v : InfinitePlace K, (v.mult * finrank K L) • (logb 2 (v.archNorm f) / finrank ℚ L) :=
        InfinitePlace.sum_comap_nsmul_mult fun v ↦ logb 2 (v.archNorm f) / finrank ℚ L
    _ = arch f := by
        have hd : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
        rw [arch_def, ← finrank_mul_finrank ℚ K L]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [nsmul_eq_mul]
        push_cast
        field_simp

omit [Fintype κ] in
/-- **The finite part of the Euclidean height does not depend on the field.** For a finite
extension `L / K` of number fields, the sums over the finite places of the logarithms of the
largest degree-normalized absolute values of `f` and of its image over `L` agree. -/
theorem finsum_logb_iSup_normAbs_algebraMap [Finite κ] (f : κ → K) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), logb 2 (⨆ i, normAbs (.inl w) (algebraMap K L (f i))) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), logb 2 (⨆ i, normAbs (.inl v) (f i)) := by
  have := Fintype.ofFinite κ
  have h := logb_height2 (algebraMap K L ∘ f)
  rw [height2_algebraMap, logb_height2, arch_algebraMap] at h
  simpa using h.symm

end Extension

end TauCeti
