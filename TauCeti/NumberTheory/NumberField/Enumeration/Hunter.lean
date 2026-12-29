/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.Gram.Projection
import TauCeti.Data.Int.Round
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.Trace.RingHom

/-!
# Hunter's theorem

Let `K` be a number field of degree `n`. The **`T₂` form** of `K` is the positive definite real
quadratic form `T₂(x) = ∑_σ ‖σ x‖ ^ 2`, the sum over the `n` complex embeddings `σ : K →+* ℂ`.
We realise it as the squared norm of the canonical embedding `t2Vector K x = (σ x)_σ`, placed in
the Euclidean space indexed by the complex embeddings; the real inner product of `t2Vector K 1`
with `t2Vector K x` is the trace `Tr x`, and `‖t2Vector K 1‖ ^ 2 = n`.

The Gram determinant of the `T₂` vectors of any `ℤ`-basis of the ring of integers is `|discr K|`
(`TauCeti.NumberField.det_gram_t2Vector`): it is `‖det M‖ ^ 2` for the complex embedding matrix
`M`, the coordinate matrix of these vectors in the standard orthonormal basis, and `det M` squares
to the discriminant.

**Hunter's theorem** (`TauCeti.NumberField.hunter`) bounds the smallest `T₂` of a non-rational
algebraic integer. Let `Γ` be admissible in rank `n - 1`: every positive definite real symmetric
matrix `A` of size `n - 1` has a nonzero integer vector `x` with `xᵀ A x ≤ Γ (det A) ^ (1/(n-1))`.
Then `K` has an algebraic integer `θ ∉ ℚ` with `0 ≤ Tr θ ≤ n / 2` and
`T₂(θ) ≤ (Tr θ) ^ 2 / n + Γ (|discr K| / n) ^ (1/(n-1))`.

It is the case `F = ℚ` of **Martinet's relative form** (`TauCeti.NumberField.hunter_relative`),
for a subfield `F` of `K` with `m = [F : ℚ]` and `m' = [K : F]`. Let `Γ` be admissible in rank
`n - m` and let `R ⊆ 𝓞 F` meet every class of `𝓞 F` modulo `m'`. Then `K` has an algebraic
integer `θ ∉ F` with `Tr_{K/F} θ ∈ R` and
`T₂(θ) ≤ T₂_F (Tr_{K/F} θ) / m' + Γ (|discr K| / (m' ^ m |discr F|)) ^ (1/(n-m))`.
For `F = ℚ`, take for `R` the integers `r` with `2 |r| ≤ n`, and replace `θ` by `-θ` if its trace
is negative.

The proof works in the lattice `𝓞 K / 𝓞 F`, of rank `n - m`. On `F` the `T₂` form of `K` is `m'`
times that of `F`, and the projection of `t2Vector K x` to the real span of `F` is the vector of
`Tr_{K/F} x / m'` (`TauCeti.NumberField.inner_t2Vector_algebraMap`). So the quadratic form
`Q(x) = T₂(x) - T₂_F (Tr_{K/F} x) / m'` is the squared norm of the projection of `t2Vector K x` away
from `F`; it vanishes on `𝓞 F` and descends to `𝓞 K / 𝓞 F`. Since `𝓞 K ∩ F = 𝓞 F`, every `ℤ`-basis
of `𝓞 F` extends to one of `𝓞 K` (`NumberField.RingOfIntegers.exists_basis_sum_algebraMap`). The
`T₂` Gram determinant of `𝓞 F` inside `K` is `m' ^ m |discr F|`, so the Gram matrix `A` of `Q` on
the complementary basis vectors has determinant `|discr K| / (m' ^ m |discr F|)`
(`Matrix.det_gram_sumElim_eq_mul_det_gram_starProjection`), and `A` is positive definite.
Admissibility gives `x ≠ 0` with `xᵀ A x ≤ Γ (det A) ^ (1/(n-m))`. Finally `θ ↦ θ - c` with
`c ∈ 𝓞 F` changes `Tr_{K/F} θ` by `m' c` and leaves `Q` unchanged, which puts the trace in `R`.

The hypothesis on `Γ` is written out rather than named. For `K = F` it cannot hold: the empty
matrix is positive definite and has no nonzero integer vector. So the theorems need no separate
hypothesis `2 ≤ [K : F]`.

## Main definitions

* `TauCeti.NumberField.t2Vector`: the canonical embedding `(σ x)_σ` of `x`, as a vector of the
  Euclidean space indexed by the complex embeddings.

## Main results

* `TauCeti.NumberField.norm_t2Vector_sq`: `‖t2Vector K x‖ ^ 2 = ∑_σ ‖σ x‖ ^ 2`.
* `TauCeti.NumberField.inner_t2Vector_one`: `⟪t2Vector K 1, t2Vector K x⟫ = Tr x`.
* `TauCeti.NumberField.ofReal_inner_t2Vector`: `⟪t2Vector K x, t2Vector K y⟫ = ∑_σ conj (σ x) σ y`.
* `TauCeti.NumberField.det_gram_t2Vector`: the `T₂` Gram determinant of a `ℤ`-basis of `𝓞 K` is
  `|discr K|`.
* `TauCeti.NumberField.inner_t2Vector_algebraMap`: for `a ∈ F ⊆ K` and `x ∈ K`,
  `⟪t2Vector K a, t2Vector K x⟫ = ⟪t2Vector F a, t2Vector F (Tr_{K/F} x)⟫`.
* `TauCeti.NumberField.inner_t2Vector_algebraMap_algebraMap`: on `F`, the `T₂` form of `K` is
  `[K : F]` times that of `F`.
* `TauCeti.NumberField.hunter_relative`: Martinet's relative form of Hunter's theorem.
* `TauCeti.NumberField.hunter`: Hunter's theorem.

## References

* J. Martinet, *Méthodes géométriques dans la recherche des petits discriminants*, Séminaire de
  Théorie des Nombres, Paris 1983–84, Progr. Math. 59, Birkhäuser 1985, 147–179; corrected author
  version, Proposition 2.3, Theorem 2.6, Theorem 2.8 and Corollary 2.9, and the trace reduction on
  p. 9.
* J. Hunter, *The minimum discriminants of quintic fields*, Proc. Glasgow Math. Assoc. 3 (1957),
  57–67, Theorem 1.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer 1993, §6.4.1.
-/

public section

open Module Matrix NumberField
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The **`T₂` vector** of `x : K`: the canonical embedding `(σ x)_σ` of `x`, over the complex
embeddings `σ : K →+* ℂ`, viewed in the Euclidean space indexed by those embeddings. Its squared
norm is `T₂(x) = ∑_σ ‖σ x‖ ^ 2`, and the real inner product of two such vectors is the `T₂` form
`Re ∑_σ σ y * conj (σ x)`. -/
noncomputable def t2Vector : K →+ EuclideanSpace ℂ (K →+* ℂ) where
  toFun x := WithLp.toLp 2 (canonicalEmbedding K x)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {K}

@[simp]
theorem t2Vector_apply (x : K) (σ : K →+* ℂ) : t2Vector K x σ = σ x :=
  (rfl)

/-- The squared norm of the `T₂` vector of `x` is `T₂(x) = ∑_σ ‖σ x‖ ^ 2`. -/
theorem norm_t2Vector_sq (x : K) : ‖t2Vector K x‖ ^ 2 = ∑ σ : K →+* ℂ, ‖σ x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- The real inner product of the `T₂` vectors of `1` and `x` is the trace of `x`. -/
theorem inner_t2Vector_one (x : K) :
    ⟪t2Vector K 1, t2Vector K x⟫_ℝ = Algebra.trace ℚ K x := by
  simp [PiLp.inner_apply, sum_re_embeddings_eq_trace]

/-- The squared norm of the `T₂` vector of `1` is the degree `[K : ℚ]`. -/
theorem norm_t2Vector_one_sq : ‖t2Vector K 1‖ ^ 2 = finrank ℚ K := by
  simp [norm_t2Vector_sq, NumberField.Embeddings.card]

/-- The `T₂` form is the complex sum `∑_σ conj (σ x) * σ y`, which is real because complex
conjugation permutes the embeddings. -/
theorem ofReal_inner_t2Vector (x y : K) :
    (⟪t2Vector K x, t2Vector K y⟫_ℝ : ℂ) = ∑ σ : K →+* ℂ, conj (σ x) * σ y := by
  set S := ∑ σ : K →+* ℂ, conj (σ x) * σ y
  have hS : conj S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_conj]
    exact Fintype.sum_equiv (ComplexEmbedding.involutive_conjugate K).toPerm _ _
      fun σ ↦ by simp
  have hre : ⟪t2Vector K x, t2Vector K y⟫_ℝ = S.re := by
    simp [S, PiLp.inner_apply, Complex.re_sum, mul_comm]
  rw [hre]
  exact Complex.conj_eq_iff_re.mp hS

/-- **The `T₂` Gram determinant.** For every `ℤ`-basis `b` of the ring of integers, the Gram
determinant of the `T₂` vectors of the `b i` is `|discr K|`. -/
theorem det_gram_t2Vector {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) :
    (gram ℝ fun i ↦ t2Vector K (b i)).det = |(discr K : ℝ)| := by
  have hcard : Fintype.card ι = Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card, ← RingOfIntegers.rank K, finrank_eq_card_basis b]
  -- Enumerate the complex embeddings by `ι`, and let `M i k = e k (b i)`.
  let e : ι ≃ (K →+* ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix ι ι ℂ := of fun i k ↦ e k (b i)
  -- The determinant of the embedding matrix squares to the discriminant.
  have hM : M.det ^ 2 = (discr K : ℂ) := by
    classical
    have hMt : Mᵀ = ((algebraMap (𝓞 ℂ) ℂ).mapMatrix
        (of fun σ τ : K →+* ℂ ↦ RingOfIntegers.mapRingHom σ (b (e.symm τ)))).submatrix e e := by
      ext i k
      simp [M]
    rw [← det_transpose, hMt, det_submatrix_equiv_self, ← RingHom.map_det, ← map_pow,
      sq_det_mapRingHom_basis_eq_discr (NumberField.Embeddings.card K ℂ) b e.symm, map_intCast]
  -- Over `ℂ`, the Gram determinant is `‖det M‖ ^ 2`: read the `T₂` vectors in the standard
  -- orthonormal basis of the Euclidean space, enumerated by `ι` through `e`.
  have hG : Complex.ofRealHom.mapMatrix (gram ℝ fun i ↦ t2Vector K (b i)) =
      gram ℂ fun i ↦ t2Vector K (b i) := by
    ext i j
    rw [RingHom.mapMatrix_apply, map_apply, gram_apply, gram_apply, Complex.ofRealHom_eq_coe,
      ofReal_inner_t2Vector]
    simp [PiLp.inner_apply, mul_comm]
  classical
  have hdet : ((EuclideanSpace.basisFun (K →+* ℂ) ℂ).reindex e.symm).toBasis.det
      (fun i ↦ t2Vector K (b i)) = M.det := by
    rw [OrthonormalBasis.reindex_toBasis, Basis.det_reindex, ← det_submatrix_equiv_self e.symm M,
      ← basisFun_toBasis_det_toLp]
    congr with σ τ
    simp [M]
  have h := congr_arg det hG
  rw [← RingHom.map_det,
    ((EuclideanSpace.basisFun (K →+* ℂ) ℂ).reindex e.symm).det_gram_eq_norm_det_sq, hdet] at h
  have hnorm : ‖M.det‖ ^ 2 = |(discr K : ℝ)| := by
    rw [← norm_pow, hM, Complex.norm_intCast]
  rw [← hnorm]
  exact Complex.ofReal_injective (by simpa using h)

end TauCeti.NumberField

/-! ### Martinet's relative form -/

namespace TauCeti.NumberField

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

/-- The `T₂` form of `K` pairs the image of `a ∈ F` with `x ∈ K` as the `T₂` form of `F` pairs `a`
with the relative trace `Tr_{K/F} x`: each `τ (Tr_{K/F} x)` is the sum of the `σ x` over the
embeddings `σ` of `K` above `τ : F →+* ℂ`. -/
theorem inner_t2Vector_algebraMap (a : F) (x : K) :
    ⟪t2Vector K (algebraMap F K a), t2Vector K x⟫_ℝ =
      ⟪t2Vector F a, t2Vector F (Algebra.trace F K x)⟫_ℝ := by
  classical
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  apply Complex.ofReal_injective
  rw [ofReal_inner_t2Vector, ofReal_inner_t2Vector]
  have hfib (τ : F →+* ℂ) : τ (Algebra.trace F K x) =
      ∑ σ : K →+* ℂ with σ.comp (algebraMap F K) = τ, σ x := by
    simp only [τ.apply_trace_eq_finsum, ← finsum_mem_coe_finset, Finset.coe_filter,
      Finset.mem_univ, true_and]
  simp_rw [hfib, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ ↦ σ.comp (algebraMap F K))
    (fun σ ↦ conj (σ (algebraMap F K a)) * σ x)]
  refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← (Finset.mem_filter.1 hσ).2, RingHom.comp_apply]

/-- The real scalar action on the `T₂` space, which is `WithLp`'s, comes out of the `T₂` form. It is
not reducibly the action of the inner product space, so `rw [real_inner_smul_right]` does not
apply. -/
private theorem inner_t2Vector_smul_right (x y : K) (c : ℝ) :
    ⟪t2Vector K x, c • t2Vector K y⟫_ℝ = c * ⟪t2Vector K x, t2Vector K y⟫_ℝ := by
  simp [PiLp.inner_apply, Finset.mul_sum, mul_assoc]

/-- On `F`, the `T₂` form of `K` is `[K : F]` times the `T₂` form of `F`. -/
theorem inner_t2Vector_algebraMap_algebraMap (a b : F) :
    ⟪t2Vector K (algebraMap F K a), t2Vector K (algebraMap F K b)⟫_ℝ =
      finrank F K * ⟪t2Vector F a, t2Vector F b⟫_ℝ := by
  rw [inner_t2Vector_algebraMap, Algebra.trace_algebraMap, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    inner_t2Vector_smul_right]

variable (F K) in
/-- The real span of the `T₂` vectors of the algebraic integers of `F`, inside the `T₂` space
of `K`. -/
private noncomputable def spanT2 : Submodule ℝ (EuclideanSpace ℂ (K →+* ℂ)) :=
  Submodule.span ℝ (Set.range fun a : 𝓞 F ↦ t2Vector K (algebraMap F K a))

omit [NumberField F] in
private theorem t2Vector_algebraMap_mem_spanT2 (a : 𝓞 F) :
    t2Vector K (algebraMap F K a) ∈ spanT2 F K :=
  Submodule.subset_span (Set.mem_range_self a)

/-- `t2Vector K x - t2Vector K (Tr_{K/F} x) / [K : F]` is orthogonal to `spanT2 F K`. -/
private theorem t2Vector_sub_mem_orthogonal_spanT2 (x : K) :
    t2Vector K x - (1 / (finrank F K : ℝ)) • t2Vector K (algebraMap F K (Algebra.trace F K x)) ∈
      (spanT2 F K)ᗮ := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have hm : (finrank F K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [inner_sub_right, sub_eq_zero, inner_t2Vector_smul_right, inner_t2Vector_algebraMap,
      inner_t2Vector_algebraMap_algebraMap]
    field_simp
  | zero => exact inner_zero_left _
  | add w w' _ _ h h' => rw [inner_add_left, h, h', add_zero]
  | smul c w _ h => rw [real_inner_smul_left, h, mul_zero]

/-- `T₂(y) = Q(y) + T₂_F (Tr_{K/F} y) / [K : F]`, where `Q(y)` is the squared norm of the
projection of `t2Vector K y` away from `F`. -/
private theorem sum_norm_sq_eq_norm_starProjection_sq_add (y : 𝓞 K) :
    ∑ σ : K →+* ℂ, ‖σ y‖ ^ 2 = ‖(spanT2 F K)ᗮ.starProjection (t2Vector K y)‖ ^ 2 +
      (1 / finrank F K : ℝ) * ∑ τ : F →+* ℂ, ‖τ (Algebra.trace F K (y : K))‖ ^ 2 := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have hm : (finrank F K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  set v := (1 / (finrank F K : ℝ)) • t2Vector K (algebraMap F K (Algebra.trace F K (y : K)))
  have horth := t2Vector_sub_mem_orthogonal_spanT2 (F := F) (y : K)
  have hv : v ∈ spanT2 F K := by
    have ht := t2Vector_algebraMap_mem_spanT2 (K := K) (Algebra.intTrace (𝓞 F) (𝓞 K) y)
    rw [RingOfIntegers.coe_eq_algebraMap, Algebra.algebraMap_intTrace (L := K)] at ht
    exact Submodule.smul_mem _ _ ht
  have hproj : (spanT2 F K)ᗮ.starProjection (t2Vector K y) = t2Vector K y - v :=
    Submodule.eq_starProjection_of_mem_orthogonal' horth
      (Submodule.le_orthogonal_orthogonal _ hv) (by abel)
  have hsplit := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_left_of_mem_orthogonal hv horth)
  rw [sub_add_cancel, ← sq, ← sq, ← sq] at hsplit
  have hvn : ‖v‖ ^ 2 =
      (1 / finrank F K : ℝ) * ∑ τ : F →+* ℂ, ‖τ (Algebra.trace F K (y : K))‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      inner_t2Vector_algebraMap_algebraMap, real_inner_self_eq_norm_sq, norm_t2Vector_sq]
    field_simp
  rw [hproj, ← norm_t2Vector_sq, hsplit, hvn]

/-- The Gram matrix of `Q` in the basis `e (inr j)` of `𝓞 K / 𝓞 F` has determinant
`|discr K| / ([K : F] ^ [F : ℚ] · |discr F|)`: the `T₂` Gram determinant of `𝓞 K` is that of
`𝓞 F` inside `K`, which is `[K : F] ^ [F : ℚ] · |discr F|`, times that of the projections. -/
private theorem det_gram_starProjection_spanT2 {b : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
    {e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ K - finrank ℚ F)) ℤ (𝓞 K)}
    (he : ∀ i, e (.inl i) = algebraMap (𝓞 F) (𝓞 K) (b i)) :
    (gram ℝ fun j ↦ (spanT2 F K)ᗮ.starProjection (t2Vector K (e (.inr j)))).det =
      |(discr K : ℝ)| / ((finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)|) := by
  set u := fun i ↦ t2Vector K (algebraMap F K (b i))
  -- The `T₂` vectors of the `b i` span the same real subspace as those of all of `𝓞 F`.
  have hspan : Submodule.span ℝ (Set.range u) = spanT2 F K := by
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ⟨b i, rfl⟩))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun a ↦ ?_))
    rw [SetLike.mem_coe, ← b.sum_repr a]
    simp only [map_sum, map_zsmul]
    exact Submodule.sum_mem _ fun i _ ↦
      zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hgu : gram ℝ u = (finrank F K : ℝ) • gram ℝ fun i ↦ t2Vector F (b i) := by
    ext i j
    simp only [u, Matrix.smul_apply, smul_eq_mul, gram_apply, inner_t2Vector_algebraMap_algebraMap]
  have hfam : (fun i ↦ t2Vector K (e i : K)) =
      Sum.elim u fun j ↦ t2Vector K (e (.inr j) : K) := by
    funext i
    rcases i with i | j
    · simp [u, he, ← IsScalarTower.algebraMap_apply]
    · rw [Sum.elim_inr]
  have hdet := det_gram_t2Vector e
  rw [hfam, det_gram_sumElim_eq_mul_det_gram_starProjection _ _ hspan, hgu, det_smul,
    Fintype.card_fin, det_gram_t2Vector b] at hdet
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have := discr_ne_zero F
  have : 0 < finrank F K := finrank_pos
  rw [eq_div_iff (by positivity), mul_comm, ← hdet]

/-- **The trace reduction.** Let `R` meet every class of `𝓞 F` modulo `[K : F]`. Replacing `θ₀` by
`θ₀ - c` for a suitable `c ∈ 𝓞 F` changes `Tr_{K/F} θ₀` by `[K : F] c`, which puts it in `R`, and
changes neither the projection away from `F` nor whether `θ₀` lies in `F`. -/
private theorem exists_trace_mem_and_starProjection_eq {R : Set (𝓞 F)}
    (hR : ∀ a : 𝓞 F, ∃ r ∈ R, a - r ∈ Ideal.span {(finrank F K : 𝓞 F)}) (θ₀ : 𝓞 K) :
    ∃ θ : 𝓞 K, (∃ r ∈ R, Algebra.trace F K (θ : K) = r) ∧
      (spanT2 F K)ᗮ.starProjection (t2Vector K θ) =
        (spanT2 F K)ᗮ.starProjection (t2Vector K θ₀) ∧
      ((θ : K) ∈ Set.range (algebraMap F K) → (θ₀ : K) ∈ Set.range (algebraMap F K)) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  obtain ⟨r, hr, hdiv⟩ := hR (Algebra.intTrace (𝓞 F) (𝓞 K) θ₀)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hdiv
  have hc' := congrArg (algebraMap (𝓞 F) F) hc
  rw [map_mul, map_sub, map_natCast, Algebra.algebraMap_intTrace (L := K)] at hc'
  have hθ : ((θ₀ - algebraMap (𝓞 F) (𝓞 K) c : 𝓞 K) : K) = θ₀ - algebraMap F K c := by
    simp [← IsScalarTower.algebraMap_apply]
  refine ⟨θ₀ - algebraMap (𝓞 F) (𝓞 K) c, ⟨r, hr, ?_⟩, ?_, fun ⟨a, ha⟩ ↦ ⟨a + c, ?_⟩⟩
  · rw [hθ, map_sub, Algebra.trace_algebraMap, nsmul_eq_mul]
    linear_combination -hc'
  · rw [hθ, map_sub, map_sub, (Submodule.starProjection_apply_eq_zero_iff (spanT2 F K)ᗮ).2
      (Submodule.le_orthogonal_orthogonal _ (t2Vector_algebraMap_mem_spanT2 c)), sub_zero]
  · rw [map_add, ha, hθ, sub_add_cancel]

variable (F K) in
/-- **The relative Hunter theorem** (Martinet). Let `m = [F : ℚ]` and `n = [K : ℚ]`, and let `Γ`
be admissible in rank `n - m`: every positive definite real symmetric matrix `A` of that size has a
nonzero integer vector `x` with `xᵀ A x ≤ Γ (det A) ^ (1/(n-m))`. Let `R ⊆ 𝓞 F` meet every class
of `𝓞 F` modulo `[K : F]`. Then `K` has an algebraic integer `θ ∉ F` with `Tr_{K/F} θ ∈ R` and
`∑_σ ‖σ θ‖ ^ 2 ≤ (1/[K : F]) ∑_τ ‖τ (Tr_{K/F} θ)‖ ^ 2 +
  Γ (|discr K| / ([K : F] ^ m |discr F|)) ^ (1/(n-m))`,
with `σ` running over the complex embeddings of `K` and `τ` over those of `F`.

For `K = F` the hypothesis on `Γ` fails (the empty matrix is positive definite and has no nonzero
integer vector), so the statement needs no hypothesis `2 ≤ [K : F]`. -/
theorem hunter_relative {Γ : ℝ}
    (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - finrank ℚ F)) (Fin (finrank ℚ K - finrank ℚ F)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - finrank ℚ F) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - finrank ℚ F)))
    {R : Set (𝓞 F)} (hR : ∀ a : 𝓞 F, ∃ r ∈ R, a - r ∈ Ideal.span {(finrank F K : 𝓞 F)}) :
    ∃ θ : 𝓞 K, (θ : K) ∉ Set.range (algebraMap F K) ∧
      (∃ r ∈ R, Algebra.trace F K (θ : K) = r) ∧
      ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 ≤
        (1 / finrank F K : ℝ) * ∑ τ : F →+* ℂ, ‖τ (Algebra.trace F K (θ : K))‖ ^ 2 +
          Γ * (|(discr K : ℝ)| / ((finrank F K : ℝ) ^ finrank ℚ F * |(discr F : ℝ)|)) ^
            (1 / ((finrank ℚ K : ℝ) - finrank ℚ F)) := by
  -- In a basis `e` of `𝓞 K` adapted to `𝓞 F`, the `e (inr j)` form a basis of `𝓞 K / 𝓞 F`, in
  -- which `Q` has a positive definite Gram matrix `A`.
  obtain ⟨e, he, hrepr⟩ := RingOfIntegers.exists_basis_sum_algebraMap K
    (finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F))
  set A := gram ℝ fun j ↦ (spanT2 F K)ᗮ.starProjection (t2Vector K (e (.inr j)))
  have hA := det_gram_starProjection_spanT2 he
  have hApos : A.PosDef := by
    rw [(posSemidef_gram ℝ _).posDef_iff_det_ne_zero, hA]
    have := discr_ne_zero K
    have := discr_ne_zero F
    have : 0 < finrank F K := finrank_pos (R := F) (M := K)
    positivity
  obtain ⟨x, hx0, hxA⟩ := hΓ A hApos
  -- The lattice vector `θ₀ = ∑ x j • e (inr j)` has `Q(θ₀) = xᵀ A x`.
  set θ₀ : 𝓞 K := ∑ j, x j • e (.inr j)
  have hQ : ‖(spanT2 F K)ᗮ.starProjection (t2Vector K θ₀)‖ ^ 2 =
      (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) := by
    have h := star_dotProduct_gram_mulVec (𝕜 := ℝ)
      (fun j ↦ (spanT2 F K)ᗮ.starProjection (t2Vector K (e (.inr j)))) (fun i ↦ (x i : ℝ))
      (fun i ↦ (x i : ℝ))
    rw [star_trivial, real_inner_self_eq_norm_sq] at h
    rw [h]
    simp only [θ₀, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  -- Shift `θ₀` by an element of `𝓞 F` to put its trace in `R`.
  obtain ⟨θ, htr, hQθ, hmem⟩ := exists_trace_mem_and_starProjection_eq hR θ₀
  refine ⟨θ, fun hθ ↦ hx0 (funext fun j ↦ ?_), htr, ?_⟩
  · -- `θ₀` is not in `F`, since its coordinates `x` off `𝓞 F` do not vanish.
    have h1 := hrepr θ₀ ((RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range θ₀).2 (hmem hθ)) j
    simp only [θ₀, map_sum, map_zsmul, Basis.repr_self] at h1
    simpa [Finsupp.single_apply] using h1
  · rw [sum_norm_sq_eq_norm_starProjection_sq_add (F := F), hQθ, hQ, ← hA]
    linarith

/-! ### Hunter's theorem -/

variable (K) in
/-- **Hunter's theorem.** Let `Γ` be admissible in rank `n - 1`, where `n = [K : ℚ]`: every
positive definite real symmetric matrix `A` of size `n - 1` has a nonzero integer vector `x` with
`xᵀ A x ≤ Γ (det A) ^ (1/(n-1))`. Then `K` has an algebraic integer `θ ∉ ℚ` with
`0 ≤ Tr θ ≤ n / 2` and `∑_σ ‖σ θ‖ ^ 2 ≤ (Tr θ) ^ 2 / n + Γ (|discr K| / n) ^ (1/(n-1))`.

It is the case `F = ℚ` of `hunter_relative`. In degree one the hypothesis on `Γ` fails (the empty
matrix is positive definite and has no nonzero integer vector), so the statement needs no hypothesis
`2 ≤ n`. -/
theorem hunter {Γ : ℝ} (hΓ : ∀ A : Matrix (Fin (finrank ℚ K - 1)) (Fin (finrank ℚ K - 1)) ℝ,
      A.PosDef → ∃ x : Fin (finrank ℚ K - 1) → ℤ, x ≠ 0 ∧
        (fun i ↦ (x i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (x i : ℝ)) ≤
          Γ * A.det ^ (1 / ((finrank ℚ K : ℝ) - 1))) :
    ∃ θ : 𝓞 K, (θ : K) ∉ Set.range (algebraMap ℚ K) ∧
      0 ≤ Algebra.trace ℚ K (θ : K) ∧ Algebra.trace ℚ K (θ : K) ≤ (finrank ℚ K : ℚ) / 2 ∧
      ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 ≤ (Algebra.trace ℚ K (θ : K) : ℝ) ^ 2 / finrank ℚ K +
        Γ * (|(discr K : ℝ)| / finrank ℚ K) ^ (1 / ((finrank ℚ K : ℝ) - 1)) := by
  have hn : (0 : ℤ) < finrank ℚ K := mod_cast finrank_pos
  -- The integers `r` with `2 |r| ≤ n` meet every class of `ℤ` modulo `n`.
  have hR (a : 𝓞 ℚ) : ∃ r ∈ {r : 𝓞 ℚ | 2 * |(r : ℚ)| ≤ finrank ℚ K},
      a - r ∈ Ideal.span {(finrank ℚ K : 𝓞 ℚ)} := by
    obtain ⟨k, rfl⟩ := RingOfIntegers.exists_intCast_eq_of_coe_mem_range (y := a)
      ⟨(a : ℚ), Algebra.algebraMap_self_apply _⟩
    obtain ⟨c, hc⟩ := Int.exists_two_mul_abs_sub_mul_le k hn.ne'
    rw [abs_of_pos hn] at hc
    refine ⟨((k - c * finrank ℚ K : ℤ) : 𝓞 ℚ), ?_,
      Ideal.mem_span_singleton'.2 ⟨c, by push_cast; ring⟩⟩
    rw [Set.mem_ofPred_eq, RingOfIntegers.coe_eq_algebraMap, map_intCast]
    exact_mod_cast hc
  obtain ⟨θ, hθ, ⟨r, hr, htr⟩, hsum⟩ :=
    hunter_relative ℚ K (by rw [finrank_self, Nat.cast_one]; exact hΓ) hR
  -- Over `ℚ` the trace term is `(Tr θ) ^ 2 / n`, and `[K : ℚ] ^ 1 · |discr ℚ| = n`.
  simp only [eq_ratCast, Complex.norm_ratCast, sq_abs, Finset.sum_const, Finset.card_univ,
    Embeddings.card, finrank_self, one_smul, pow_one, Rat.numberField_discr, Int.cast_one,
    abs_one, mul_one, Nat.cast_one, one_div_mul_eq_div] at hsum
  have hle : 2 * |Algebra.trace ℚ K (θ : K)| ≤ finrank ℚ K := by
    rw [htr]
    exact Set.mem_ofPred_eq.mp hr
  rcases le_total 0 (Algebra.trace ℚ K (θ : K)) with h0 | h0
  · refine ⟨θ, hθ, h0, by rw [abs_of_nonneg h0] at hle; linarith, hsum⟩
  · -- Replace `θ` by `-θ`: this negates the trace and leaves `T₂` unchanged.
    have hneg : ((-θ : 𝓞 K) : K) = -(θ : K) := by simp only [map_neg]
    refine ⟨-θ, fun ⟨q, hq⟩ ↦ hθ ⟨-q, by rw [map_neg, hq, hneg, neg_neg]⟩, ?_, ?_, ?_⟩
    · rw [hneg, map_neg]
      linarith
    · rw [hneg, map_neg]
      rw [abs_of_nonpos h0] at hle
      linarith
    · simp only [hneg, map_neg, norm_neg, Rat.cast_neg, neg_sq]
      exact hsum

end TauCeti.NumberField
