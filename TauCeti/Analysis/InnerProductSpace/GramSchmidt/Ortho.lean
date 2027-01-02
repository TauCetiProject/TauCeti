/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# The Gram-Schmidt process: coefficients, regularity, and projections

Mathlib's `InnerProductSpace.gramSchmidt_triangular` records that, in the basis `b` it is fed,
`gramSchmidt 𝕜 b i` has no component along `b j` for `i < j`.  This file supplies the diagonal
companion: the component along `b i` itself is `1`, because the Gram-Schmidt step subtracts from
`b i` only vectors spanned by the earlier basis vectors.  Together the two say that the matrix of
the Gram-Schmidt process is lower unitriangular.

The file also proves that the Gram-Schmidt process, normalized or not, depends continuously on its
input at every linearly independent family. Only an initial segment of the input has to be
linearly independent: for the `n`-th Gram-Schmidt vector, the inputs strictly before `n`; for the
`n`-th normalized one, the inputs up to and including `n`, as in Mathlib's
`InnerProductSpace.gramSchmidt_ne_zero_coe`. Likewise only the inputs up to and including `n`
have to vary continuously, since the `n`-th vector does not depend on later inputs. This
independence keeps every denominator `‖gramSchmidt 𝕜 f i‖ ^ 2`, `i < n`, of the recursive formula
`gramSchmidt_def''` away from zero, so continuity follows by well-founded induction on the index.
This is what makes orthonormalization a continuous retraction of linearly independent frames onto
orthonormal ones.
The induction is the fixed-space form of the sectionwise argument of Patrick Massot and Michael
Rothgang in Mathlib PR [#26221](https://github.com/leanprover-community/mathlib4/pull/26221), which
`ContinuousWithinAt.gramSchmidt_bundle` adapts to continuous Riemannian vector bundles.

The same recursion preserves real smoothness under the same hypotheses: the norm
is smooth away from zero, and each denominator stays nonzero. This also applies to complex
inner-product spaces, with smoothness taken over `ℝ`.

Projection onto the span of a finite family is the sum of the rank-one operators of its
normalized Gram-Schmidt vectors, including any zero vectors. This gives a formula that
continues to hold when the input family loses rank.

Linear isometries commute with the Gram-Schmidt process, normalized or not.

## Main results

* `Module.Basis.repr_gramSchmidt_self_eq_one` — the Gram-Schmidt process leaves the coefficient of a
  basis vector along itself equal to `1`.
* `InnerProductSpace.gramSchmidt_eq_self_of_inner_eq_zero`,
  `InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero` — the process fixes an input
  (unit) vector orthogonal to all earlier inputs, so it fixes an orthonormal initial segment.
* `InnerProductSpace.gramSchmidtNormed_eq_of_mem_span` — a unit vector in the span of the inputs up
  to `j`, orthogonal to the earlier inputs and pairing positively with the `j`-th input, is the
  `j`-th normalized Gram–Schmidt vector.
* `ContinuousWithinAt.gramSchmidt`, `ContinuousWithinAt.gramSchmidtNormed` — Gram-Schmidt applied to
  a family of vectors depending continuously on a parameter, up to the index, is continuous at
  every parameter where the relevant initial segment of the family is linearly independent, with
  `ContinuousAt`, `ContinuousOn` and `Continuous` variants for the normalized process.
* `TauCeti.inner_gramSchmidt_eq_inner_of_inner_eq_zero`, `TauCeti.norm_gramSchmidt_le_norm`,
  `TauCeti.norm_gramSchmidt_mem_Icc_of_inner_eq_zero` — pairing with a vector orthogonal to the
  earlier inputs is unchanged by Gram-Schmidt, giving a lower norm bound; the original input
  always gives an upper norm bound.
* `TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul` — if `k ∈ t` and the coefficients `a i`
  of a combination `∑ i ∈ t, a i • f i` of a family `f` vanish for all `i > k`, then the `k`-th
  Gram–Schmidt residual bounds it from below:
  `‖gramSchmidt 𝕜 f k‖ * ‖a k‖ ≤ ‖∑ i ∈ t, a i • f i‖`.
* `InnerProductSpace.exists_norm_gramSchmidt_le_norm_of_mem_span_int` — a nonzero integer
  combination of a family is at least as long as one of its Gram–Schmidt residuals, so the
  shortest residual of a lattice basis bounds the lattice's minimum from below.
* `InnerProductSpace.inner_gramSchmidt_eq_norm_sq`,
  `InnerProductSpace.inner_gramSchmidtNormed_eq_norm`,
  `InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_norm`,
  `InnerProductSpace.gramSchmidtOrthonormalBasis_det_eq_prod_norm` — pairing the residual,
  normalized vector, or `gramSchmidtOrthonormalBasis` vector with its original input gives its
  squared norm or its residual norm, and the coordinate determinant in
  `gramSchmidtOrthonormalBasis` is the product of the residual norms.
* `ContDiffWithinAt.gramSchmidt`, `ContDiffWithinAt.gramSchmidtNormed` — the corresponding real
  smoothness statements, with at-point, on-set and global versions for the normalized process.
* `LinearIsometry.map_gramSchmidt`, `LinearIsometry.map_gramSchmidtNormed` — a linear isometry
  maps the (normalized) Gram-Schmidt frame of a family to that of its image.
* `InitialSeg.gramSchmidt_comp` — restricting a family to an initial segment
  restricts its Gram–Schmidt residuals.
* `InnerProductSpace.span_gramSchmidtNormed_ne_zero_eq_span` — the nonzero normalized Gram-Schmidt
  vectors, which are orthonormal, span the same subspace as the input family.
* `InnerProductSpace.gramSchmidt_comp_orderIso` — reindexing a family along an order isomorphism
  commutes with `gramSchmidt`.
-/

public section

open Finset InnerProductSpace Module Topology

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The Gram-Schmidt process does not change the coefficient of a basis vector along itself:
`gramSchmidt 𝕜 b i` differs from `b i` by a combination of the strictly earlier `gramSchmidt`
vectors, each of which has no component along `b i`. -/
@[simp]
theorem _root_.Module.Basis.repr_gramSchmidt_self_eq_one (b : Basis ι 𝕜 E) (i : ι) :
    b.repr (gramSchmidt 𝕜 b i) i = 1 := by
  have h := congrArg (fun x ↦ b.repr x i) (gramSchmidt_def'' 𝕜 (b : ι → E) i)
  simp only [Basis.repr_self, Finsupp.single_eq_same, map_add, map_sum, map_smul,
    add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul] at h
  rw [Finset.sum_eq_zero (fun j hj ↦ ?_), add_zero] at h
  · exact h.symm
  · rw [gramSchmidt_triangular (Finset.mem_Iio.mp hj) b, mul_zero]

/-- Pairing with a vector orthogonal to the earlier inputs is unchanged by Gram–Schmidt. -/
theorem inner_gramSchmidt_eq_inner_of_inner_eq_zero {f : ι → E} {i : ι} {u : E}
    (hu : ∀ j < i, inner 𝕜 u (f j) = 0) :
    inner 𝕜 u (gramSchmidt 𝕜 f i) = inner 𝕜 u (f i) := by
  have hspan : (Submodule.span 𝕜 (f '' Set.Iio i)) ⟂ Submodule.span 𝕜 {u} := by
    rw [Submodule.isOrtho_span]
    rintro _ ⟨j, hj, rfl⟩ _ rfl
    exact inner_eq_zero_symm.mp (hu j hj)
  have h (j : ι) (hj : j ∈ Finset.Iio i) : inner 𝕜 u (gramSchmidt 𝕜 f j) = 0 := by
    refine hspan ?_ u (Submodule.mem_span_singleton_self u)
    rw [← span_gramSchmidt_Iio 𝕜 f i]
    exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
  have he := congrArg (inner 𝕜 u) (gramSchmidt_def'' 𝕜 f i)
  simp only [inner_add_right, inner_sum, inner_smul_right] at he
  rw [Finset.sum_eq_zero (fun j hj ↦ by rw [h j hj, mul_zero]), add_zero] at he
  exact he.symm

open InnerProductSpace in
/-- Two linearly independent vectors admit an orthonormal normalization by a shear of the
second vector and nonzero scalings of both vectors. -/
theorem _root_.LinearIndependent.exists_orthonormal_normalization
    {u v : E} (h : LinearIndependent 𝕜 ![u, v]) :
    ∃ a b c : 𝕜, a ≠ 0 ∧ b ≠ 0 ∧ Orthonormal 𝕜 ![a • u, b • (v + c • u)] := by
  let f : Fin 2 → E := ![u, v]
  have h0 : gramSchmidt 𝕜 f 0 = u := gramSchmidt_bot 𝕜 f
  have hi : Finset.Iio (1 : Fin 2) = {0} := by decide
  let c : 𝕜 := -(inner 𝕜 u v / (‖u‖ : 𝕜) ^ 2)
  have h1 : gramSchmidt 𝕜 f 1 = v + c • u := by
    rw [gramSchmidt_def, hi, Finset.sum_singleton, h0, Submodule.starProjection_singleton]
    simp [f, c, sub_eq_add_neg, neg_smul]
  refine ⟨((‖u‖⁻¹ : ℝ) : 𝕜), ((‖gramSchmidt 𝕜 f 1‖⁻¹ : ℝ) : 𝕜), c,
    RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (h.ne_zero 0))),
    RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero 1 h))), ?_⟩
  convert gramSchmidtNormed_orthonormal h using 1
  funext i
  fin_cases i
  · -- Evaluate the first entry of the pair at the unchanged Gram–Schmidt direction.
    change ((‖u‖⁻¹ : ℝ) : 𝕜) • u = gramSchmidtNormed 𝕜 f 0
    rw [gramSchmidtNormed, h0, RCLike.ofReal_inv]
  · -- Evaluate the second entry of the pair at the sheared Gram–Schmidt direction.
    change ((‖gramSchmidt 𝕜 f 1‖⁻¹ : ℝ) : 𝕜) • (v + c • u) = gramSchmidtNormed 𝕜 f 1
    rw [gramSchmidtNormed, ← h1, RCLike.ofReal_inv]

end TauCeti

namespace LinearIsometry

open InnerProductSpace Finset

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Applying a linear isometry to a family commutes with its Gram-Schmidt process. -/
@[simp]
theorem map_gramSchmidt (L : E →ₗᵢ[𝕜] F) (v : ι → E) (i : ι) :
    L (gramSchmidt 𝕜 v i) = gramSchmidt 𝕜 (L ∘ v) i := by
  symm
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [gramSchmidt_def 𝕜 (L ∘ v) i, gramSchmidt_def 𝕜 v i, Function.comp_apply,
      Submodule.starProjection_singleton, map_sub, map_sum, map_smul]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [ih j (mem_Iio.mp hj), L.norm_map, L.inner_map_map]

/-- Linear isometries also commute with the normalized Gram-Schmidt process. -/
@[simp]
theorem map_gramSchmidtNormed (L : E →ₗᵢ[𝕜] F) (v : ι → E) (i : ι) :
    L (gramSchmidtNormed 𝕜 v i) = gramSchmidtNormed 𝕜 (L ∘ v) i := by
  simp only [gramSchmidtNormed, ← L.map_gramSchmidt, L.norm_map, map_smul]

end LinearIsometry

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Gram–Schmidt commutes with restriction to an initial segment: the residuals of `f ∘ e` are those
of `f` at the indices in the range of `e`. -/
@[simp]
theorem _root_.InitialSeg.gramSchmidt_comp {ι' : Type*} [LinearOrder ι'] [LocallyFiniteOrderBot ι']
    (e : ι ≤i ι') (f : ι' → E) (i : ι) :
    gramSchmidt 𝕜 (f ∘ e) i = gramSchmidt 𝕜 f (e i) := by
  rw [eq_comm, eq_gramSchmidt_iff, Function.comp_apply, Set.image_comp, e.image_Iio,
    ← eq_gramSchmidt_iff]

/-- Reindexing a family along an order isomorphism commutes with Gram–Schmidt. -/
@[simp]
theorem gramSchmidt_comp_orderIso {ι' : Type*} [LinearOrder ι'] [LocallyFiniteOrderBot ι']
    (e : ι ≃o ι') (f : ι' → E) (i : ι) :
    gramSchmidt 𝕜 (f ∘ e) i = gramSchmidt 𝕜 f (e i) := by
  have he : ⇑e.toInitialSeg = e := rfl
  simpa only [he] using e.toInitialSeg.gramSchmidt_comp (𝕜 := 𝕜) f i

/-- The Gram–Schmidt residual paired with its original input has squared norm. -/
@[simp]
theorem inner_gramSchmidt_eq_norm_sq (f : ι → E) (j : ι) :
    inner 𝕜 (gramSchmidt 𝕜 f j) (f j) = (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2 := by
  simpa only [inner_self_eq_norm_sq_to_K] using
    (TauCeti.inner_gramSchmidt_eq_inner_of_inner_eq_zero
      (u := gramSchmidt 𝕜 f j) (fun i hi ↦ gramSchmidt_inv_triangular 𝕜 f hi)).symm

/-- The length of a Gram–Schmidt residual is at most the length of its original input. -/
theorem _root_.TauCeti.norm_gramSchmidt_le_norm {f : ι → E} {i : ι} :
    ‖gramSchmidt 𝕜 f i‖ ≤ ‖f i‖ := by
  by_cases h : gramSchmidt 𝕜 f i = 0
  · simp [h]
  · have hb := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) (f i)
    rw [inner_gramSchmidt_eq_norm_sq, norm_pow, RCLike.norm_of_nonneg (norm_nonneg _),
      sq] at hb
    exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr h)

/-- A triangular test pairing bounds a Gram–Schmidt residual from below, while the original
input bounds it from above. The lower bound is zero for the zero test vector. -/
theorem _root_.TauCeti.norm_gramSchmidt_mem_Icc_of_inner_eq_zero {f : ι → E} {i : ι} {u : E}
    (hu : ∀ j < i, inner 𝕜 u (f j) = 0) :
    ‖gramSchmidt 𝕜 f i‖ ∈ Set.Icc (‖inner 𝕜 u (f i)‖ / ‖u‖) ‖f i‖ := by
  refine ⟨?_, TauCeti.norm_gramSchmidt_le_norm⟩
  rw [← TauCeti.inner_gramSchmidt_eq_inner_of_inner_eq_zero hu]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (by
    simpa only [mul_comm] using norm_inner_le_norm (𝕜 := 𝕜) u (gramSchmidt 𝕜 f i))

/-- If `k ∈ t` and the coefficients `a i` with `i ∈ t` vanish for all `i > k`, then the
Gram–Schmidt vector `c*ₖ` bounds the combination `∑ i ∈ t, a i • c i` from below:
`‖c*ₖ‖ ‖a k‖ ≤ ‖∑ i ∈ t, a i • c i‖`. The family `c` need not be linearly independent. -/
theorem _root_.TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul (c : ι → E) {t : Finset ι}
    {a : ι → 𝕜} {k : ι} (hk : k ∈ t) (ha : ∀ i ∈ t, k < i → a i = 0) :
    ‖gramSchmidt 𝕜 c k‖ * ‖a k‖ ≤ ‖∑ i ∈ t, a i • c i‖ := by
  set g := gramSchmidt 𝕜 c k
  -- Only the `k`-th term contributes to the `g`-coordinate, and `⟪g, c k⟫ = ‖g‖²`.
  have hinner : inner 𝕜 g (∑ i ∈ t, a i • c i) = a k * (‖g‖ : 𝕜) ^ 2 := by
    rw [inner_sum, Finset.sum_eq_single_of_mem k hk fun i hi hik ↦ ?_, inner_smul_right,
      inner_gramSchmidt_eq_norm_sq]
    rcases hik.lt_or_gt with h | h
    · rw [inner_smul_right, gramSchmidt_inv_triangular 𝕜 c h, mul_zero]
    · rw [ha i hi h, zero_smul, inner_zero_right]
  have h := norm_inner_le_norm (𝕜 := 𝕜) g (∑ i ∈ t, a i • c i)
  rw [hinner, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  rcases (norm_nonneg g).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by linarith) hpos

/-- A nonzero integer combination of a family is at least as long as one of the family's
Gram–Schmidt residuals. In particular, when the residuals of a basis of a lattice all have length
at least `r`, so does every nonzero lattice vector. The family need not be linearly independent. -/
theorem exists_norm_gramSchmidt_le_norm_of_mem_span_int {f : ι → E} {x : E}
    (hx : x ∈ Submodule.span ℤ (Set.range f)) (hx0 : x ≠ 0) :
    ∃ k, ‖gramSchmidt 𝕜 f k‖ ≤ ‖x‖ := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hc : c.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at hx0
  -- Use the residual at the largest index `k` with a nonzero coefficient.
  set k := c.support.max' hc
  have hk : c k ≠ 0 := Finsupp.mem_support_iff.mp (c.support.max'_mem hc)
  have h1 : (1 : ℝ) ≤ ‖(c k : 𝕜)‖ := by
    rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact_mod_cast Int.one_le_abs hk
  refine ⟨k, (le_mul_of_one_le_right (norm_nonneg (gramSchmidt 𝕜 f k)) h1).trans ?_⟩
  simp_rw [Finsupp.sum, ← Int.cast_smul_eq_zsmul 𝕜]
  exact TauCeti.norm_gramSchmidt_mul_norm_le_norm_sum_smul f (a := fun i ↦ (c i : 𝕜))
    (c.support.max'_mem hc) fun i hi hik ↦ absurd (c.support.le_max' i hi) hik.not_ge

/-- The normalized Gram–Schmidt vector paired with its original input has residual norm. -/
@[simp]
theorem inner_gramSchmidtNormed_eq_norm (f : ι → E) (j : ι) :
    inner 𝕜 (gramSchmidtNormed 𝕜 f j) (f j) = (‖gramSchmidt 𝕜 f j‖ : 𝕜) := by
  by_cases h : gramSchmidt 𝕜 f j = 0
  · simp [gramSchmidtNormed, h]
  · simp [gramSchmidtNormed, inner_smul_left, h, sq]

/-- Every vector of `gramSchmidtOrthonormalBasis` paired with its original input gives the
corresponding Gram–Schmidt residual norm, even when the residual vanishes. -/
@[simp]
theorem inner_gramSchmidtOrthonormalBasis_eq_norm [Fintype ι] [FiniteDimensional 𝕜 E]
    (h : finrank 𝕜 E = Fintype.card ι) (f : ι → E) (i : ι) :
    inner 𝕜 (gramSchmidtOrthonormalBasis h f i) (f i) = (‖gramSchmidt 𝕜 f i‖ : 𝕜) := by
  by_cases hi : gramSchmidtNormed 𝕜 f i = 0
  · rw [inner_gramSchmidtOrthonormalBasis_eq_zero h hi]
    have hg : gramSchmidt 𝕜 f i = 0 := by simpa [gramSchmidtNormed] using hi
    simp [hg]
  · rw [gramSchmidtOrthonormalBasis_apply h hi, inner_gramSchmidtNormed_eq_norm]

/-- The determinant of a family `f` in the coordinates of its `gramSchmidtOrthonormalBasis` is the
product of its Gram–Schmidt residual norms. -/
theorem gramSchmidtOrthonormalBasis_det_eq_prod_norm [Fintype ι] [DecidableEq ι]
    [FiniteDimensional 𝕜 E] (h : finrank 𝕜 E = Fintype.card ι) (f : ι → E) :
    (gramSchmidtOrthonormalBasis h f).toBasis.det f = ∏ i, (‖gramSchmidt 𝕜 f i‖ : 𝕜) := by
  rw [gramSchmidtOrthonormalBasis_det]
  simp only [inner_gramSchmidtOrthonormalBasis_eq_norm]

/-- The Gram–Schmidt process fixes an input vector orthogonal to all earlier inputs. This is the
pointwise form of Mathlib's `InnerProductSpace.gramSchmidt_of_orthogonal`: every earlier
Gram–Schmidt vector lies in the span of earlier inputs, so its projection of `f i` vanishes. -/
theorem gramSchmidt_eq_self_of_inner_eq_zero {f : ι → E} {i : ι}
    (hf : ∀ j < i, inner 𝕜 (f j) (f i) = 0) : gramSchmidt 𝕜 f i = f i := by
  rw [gramSchmidt_def, sub_eq_self]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
  suffices Submodule.span 𝕜 (f '' Set.Iic j) ⟂ Submodule.span 𝕜 {f i} by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact this (gramSchmidt_mem_span 𝕜 f (le_refl j))
  rw [Submodule.isOrtho_span]
  rintro u ⟨k, hk, rfl⟩ v (rfl : v = f i)
  exact hf k (lt_of_le_of_lt hk (Finset.mem_Iio.mp hj))

/-- The normalized Gram–Schmidt process fixes an input unit vector orthogonal to all earlier
inputs. -/
theorem gramSchmidtNormed_eq_self_of_inner_eq_zero {f : ι → E} {i : ι}
    (hf : ∀ j < i, inner 𝕜 (f j) (f i) = 0) (hi : ‖f i‖ = 1) : gramSchmidtNormed 𝕜 f i = f i := by
  simp [gramSchmidtNormed, gramSchmidt_eq_self_of_inner_eq_zero hf, hi]

open Submodule in
open scoped ComplexOrder in
/-- **Characterization of the normalized Gram–Schmidt vectors.** A unit vector in the span of the
inputs `f i`, `i ≤ j`, that is orthogonal to the inputs `f i`, `i < j`, and pairs positively with
`f j` is the normalized Gram–Schmidt vector `gramSchmidtNormed 𝕜 f j`. -/
theorem gramSchmidtNormed_eq_of_mem_span {f : ι → E} {j : ι} {v : E}
    (hv : v ∈ span 𝕜 (f '' Set.Iic j)) (horth : ∀ i < j, inner 𝕜 (f i) v = 0)
    (hpos : 0 < inner 𝕜 (f j) v) (hnorm : ‖v‖ = 1) : gramSchmidtNormed 𝕜 f j = v := by
  set g := gramSchmidt 𝕜 f j
  set S := span 𝕜 (f '' Set.Iio j)
  -- `v` is orthogonal to `S` and lies in `S ⊔ 𝕜 ∙ g`, so it is a multiple `a • g` of `g`.
  have hS : S ≤ (𝕜 ∙ v)ᗮ := span_le.2 <| by
    rintro _ ⟨i, hi, rfl⟩
    exact mem_orthogonal_singleton_iff_inner_left.2 (horth i hi)
  have hvS : v ∈ Sᗮ := (mem_orthogonal _ _).2 fun u hu ↦
    mem_orthogonal_singleton_iff_inner_left.1 (hS hu)
  rw [← Set.insert_Iio, Set.image_insert_eq, mem_span_insert] at hv
  obtain ⟨a, z, hz, rfl⟩ := hv
  have hag : a • f j + z = a • g := by
    have hw : a • f j + z - a • g ∈ S := by
      rw [add_sub_right_comm, ← smul_sub]
      exact add_mem (smul_mem _ _ (sub_gramSchmidt_mem_span_Iio f j)) hz
    have hw' : a • f j + z - a • g ∈ Sᗮ :=
      sub_mem hvS (smul_mem _ _ (gramSchmidt_mem_orthogonal_span_Iio f j))
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (inner_right_of_mem_orthogonal hw hw'))
  rw [hag] at hpos hnorm ⊢
  -- Pairing with `f j` gives `a ‖g‖²`, so `a` is a positive real, and `‖a • g‖ = 1`.
  rw [inner_smul_right, ← inner_conj_symm, inner_gramSchmidt_eq_norm_sq, ← RCLike.ofReal_pow,
    RCLike.conj_ofReal] at hpos
  obtain ⟨r, hr, rfl⟩ := RCLike.pos_iff_exists_ofReal.1
    (pos_of_mul_pos_left hpos (RCLike.ofReal_nonneg.2 (sq_nonneg _)))
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr] at hnorm
  rw [gramSchmidtNormed, eq_inv_of_mul_eq_one_right hnorm, RCLike.ofReal_inv, inv_inv]

end InnerProductSpace

section Continuity

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
variable {X : Type*} [TopologicalSpace X] {v : ι → X → E} {s : Set X} {x : X}

attribute [local instance] IsWellOrder.toHasWellFounded

/-- The Gram-Schmidt process is continuous at every parameter where the input vectors up to and
including the index are continuous and those strictly before the index are linearly independent.
The input vector at the index itself may lie in their span. -/
theorem ContinuousWithinAt.gramSchmidt (n : ι) (hv : ∀ i ≤ n, ContinuousWithinAt (v i) s x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iio n)) :
    ContinuousWithinAt (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n) s x := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    -- Unfold one step of the recursion `gramSchmidt_def''`.
    have hformula (y : X) : InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n =
        v n y - ∑ i ∈ Iio n,
          (⟪InnerProductSpace.gramSchmidt 𝕜 (fun j ↦ v j y) i, v n y⟫_𝕜 /
            (‖InnerProductSpace.gramSchmidt 𝕜 (fun j ↦ v j y) i‖ : 𝕜) ^ 2) •
              InnerProductSpace.gramSchmidt 𝕜 (fun j ↦ v j y) i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' 𝕜 (fun i ↦ v i y) n).symm
    simp only [hformula]
    refine (hv n le_rfl).sub <| tendsto_finsetSum _ fun i hi ↦ ?_
    have hi := mem_Iio.mp hi
    have hgi := ih i hi (fun k hk ↦ hv k (hk.trans hi.le)) (hli.mono (Set.Iio_subset_Iio hi.le))
    have hnorm : ContinuousWithinAt
        (fun y ↦ ((‖InnerProductSpace.gramSchmidt 𝕜 (fun j ↦ v j y) i‖ : ℝ) : 𝕜)) s x :=
      RCLike.continuous_ofReal.continuousAt.comp_continuousWithinAt hgi.norm
    exact ((hgi.inner (hv n le_rfl)).div (hnorm.pow 2) (pow_ne_zero 2 <| RCLike.ofReal_ne_zero.2 <|
      norm_ne_zero_iff.2 <| InnerProductSpace.gramSchmidt_ne_zero_coe i
        (hli.mono (Set.Iic_subset_Iio.2 hi)).linearIndependent)).smul hgi

/-- The Gram-Schmidt residual at an index is continuous at a parameter where the inputs through
that index are continuous and the strictly earlier inputs are linearly independent. -/
theorem ContinuousAt.gramSchmidt (n : ι) (hv : ∀ i ≤ n, ContinuousAt (v i) x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iio n)) :
    ContinuousAt (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n) x := by
  simp only [← continuousWithinAt_univ] at hv ⊢
  exact ContinuousWithinAt.gramSchmidt n hv hli

/-- The Gram-Schmidt residual at an index is continuous on a set where the inputs through that
index are continuous and the strictly earlier inputs are pointwise linearly independent. -/
theorem ContinuousOn.gramSchmidt (n : ι) (hv : ∀ i ≤ n, ContinuousOn (v i) s)
    (hli : ∀ y ∈ s, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iio n)) :
    ContinuousOn (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n) s :=
  fun y hy ↦ ContinuousWithinAt.gramSchmidt n (fun i hi ↦ hv i hi y hy) (hli y hy)

/-- The Gram-Schmidt residual at an index is continuous when the inputs through that index are
continuous and the strictly earlier inputs are pointwise linearly independent. -/
theorem Continuous.gramSchmidt (n : ι) (hv : ∀ i ≤ n, Continuous (v i))
    (hli : ∀ y, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iio n)) :
    Continuous (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n) := by
  simp only [← continuousOn_univ] at hv ⊢
  exact ContinuousOn.gramSchmidt n hv (fun y _ ↦ hli y)

/-- The normalized Gram-Schmidt process is continuous at every parameter where the input vectors
up to and including the index are continuous and linearly independent. -/
theorem ContinuousWithinAt.gramSchmidtNormed (n : ι) (hv : ∀ i ≤ n, ContinuousWithinAt (v i) s x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iic n)) :
    ContinuousWithinAt (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) n) s x := by
  have hg := ContinuousWithinAt.gramSchmidt n hv (hli.mono Set.Iio_subset_Iic_self)
  have hnorm : ContinuousWithinAt
      (fun y ↦ ((‖InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) n‖ : ℝ) : 𝕜)) s x :=
    RCLike.continuous_ofReal.continuousAt.comp_continuousWithinAt hg.norm
  exact (hnorm.inv₀ <| RCLike.ofReal_ne_zero.2 <| norm_ne_zero_iff.2 <|
    InnerProductSpace.gramSchmidt_ne_zero_coe n hli.linearIndependent).smul hg

/-- The normalized Gram-Schmidt process is continuous at every parameter where the input vectors
up to and including the index are continuous and linearly independent. -/
theorem ContinuousAt.gramSchmidtNormed (n : ι) (hv : ∀ i ≤ n, ContinuousAt (v i) x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iic n)) :
    ContinuousAt (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) n) x := by
  simp only [← continuousWithinAt_univ] at hv ⊢
  exact ContinuousWithinAt.gramSchmidtNormed n hv hli

/-- The normalized Gram-Schmidt process is continuous on a set on which the input vectors up to
and including the index are continuous and, at each point, linearly independent. -/
theorem ContinuousOn.gramSchmidtNormed (n : ι) (hv : ∀ i ≤ n, ContinuousOn (v i) s)
    (hli : ∀ y ∈ s, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iic n)) :
    ContinuousOn (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) n) s :=
  fun y hy ↦ ContinuousWithinAt.gramSchmidtNormed n (fun i hi ↦ hv i hi y hy) (hli y hy)

/-- The normalized Gram-Schmidt process is continuous when the input vectors up to and including
the index are continuous and linearly independent at every parameter. -/
theorem Continuous.gramSchmidtNormed (n : ι) (hv : ∀ i ≤ n, Continuous (v i))
    (hli : ∀ y, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iic n)) :
    Continuous (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) n) := by
  simp only [← continuousOn_univ] at hv ⊢
  exact ContinuousOn.gramSchmidtNormed n hv (fun y _ ↦ hli y)

end Continuity

section Smoothness

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {v : ι → F → E} {s : Set F} {x : F} {n : WithTop ℕ∞}

attribute [local instance] IsWellOrder.toHasWellFounded

private theorem gramSchmidt_norm_smooth
    (i : ι)
    (hg : ContDiffWithinAt ℝ n
      (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k y) i) s x)
    (hli : LinearIndepOn 𝕜 (fun k ↦ v k x) (Set.Iic i)) :
    ContDiffWithinAt ℝ n
        (fun y ↦ (‖InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k y) i‖ : 𝕜)) s x ∧
      (‖InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k x) i‖ : 𝕜) ≠ 0 := by
  have hne := gramSchmidt_ne_zero_coe (f := fun k ↦ v k x) i hli.linearIndependent
  exact ⟨(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).contDiff.contDiffAt.comp_contDiffWithinAt x
    (hg.norm 𝕜 hne), RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)⟩

/-- Gram–Schmidt is real smooth at every parameter where the input vectors up to and including the
index are real smooth and those strictly before the index are linearly independent. The input
vector at the index itself may lie in their span. -/
theorem ContDiffWithinAt.gramSchmidt (j : ι) (hv : ∀ i ≤ j, ContDiffWithinAt ℝ n (v i) s x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iio j)) :
    ContDiffWithinAt ℝ n (fun y ↦ InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) j) s x := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hformula (y : F) : InnerProductSpace.gramSchmidt 𝕜 (fun i ↦ v i y) j =
        v j y - ∑ i ∈ Iio j,
          (⟪InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k y) i, v j y⟫_𝕜 /
            (‖InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k y) i‖ : 𝕜) ^ 2) •
              InnerProductSpace.gramSchmidt 𝕜 (fun k ↦ v k y) i :=
      eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 (fun i ↦ v i y) j).symm
    simp only [hformula]
    refine (hv j le_rfl).sub <| ContDiffWithinAt.sum fun i hi ↦ ?_
    have hi := mem_Iio.mp hi
    have hgi := ih i hi (fun k hk ↦ hv k (hk.trans hi.le)) (hli.mono (Set.Iio_subset_Iio hi.le))
    obtain ⟨hn, hne⟩ := gramSchmidt_norm_smooth i hgi (hli.mono (Set.Iic_subset_Iio.2 hi))
    have hc := (hgi.inner 𝕜 (hv j le_rfl)).mul ((hn.pow 2).inv (pow_ne_zero 2 hne))
    simpa only [div_eq_mul_inv, Pi.smul_def', Pi.inv_apply] using hc.smul hgi

/-- Normalized Gram–Schmidt is real smooth at every parameter where the input vectors up to and
including the index are real smooth and linearly independent. -/
theorem ContDiffWithinAt.gramSchmidtNormed (j : ι) (hv : ∀ i ≤ j, ContDiffWithinAt ℝ n (v i) s x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iic j)) :
    ContDiffWithinAt ℝ n (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) j) s x := by
  have hg := ContDiffWithinAt.gramSchmidt j hv (hli.mono Set.Iio_subset_Iic_self)
  obtain ⟨hn, hne⟩ := gramSchmidt_norm_smooth j hg hli
  exact (hn.inv hne).smul hg

/-- Normalized Gram–Schmidt is real smooth at every parameter where the input vectors up to and
including the index are real smooth and linearly independent. -/
theorem ContDiffAt.gramSchmidtNormed (j : ι) (hv : ∀ i ≤ j, ContDiffAt ℝ n (v i) x)
    (hli : LinearIndepOn 𝕜 (fun i ↦ v i x) (Set.Iic j)) :
    ContDiffAt ℝ n (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) j) x := by
  simp only [← contDiffWithinAt_univ] at hv ⊢
  exact ContDiffWithinAt.gramSchmidtNormed j hv hli

/-- Normalized Gram–Schmidt is real smooth on a set on which the input vectors up to and including
the index are real smooth and, at each point, linearly independent. -/
theorem ContDiffOn.gramSchmidtNormed (j : ι) (hv : ∀ i ≤ j, ContDiffOn ℝ n (v i) s)
    (hli : ∀ y ∈ s, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iic j)) :
    ContDiffOn ℝ n (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) j) s := by
  intro y hy
  exact ContDiffWithinAt.gramSchmidtNormed j (fun i hi ↦ hv i hi y hy) (hli y hy)

/-- Normalized Gram–Schmidt is real smooth when the input vectors up to and including the index
are real smooth and linearly independent at every parameter. -/
theorem ContDiff.gramSchmidtNormed (j : ι) (hv : ∀ i ≤ j, ContDiff ℝ n (v i))
    (hli : ∀ y, LinearIndepOn 𝕜 (fun i ↦ v i y) (Set.Iic j)) :
    ContDiff ℝ n (fun y ↦ InnerProductSpace.gramSchmidtNormed 𝕜 (fun i ↦ v i y) j) := by
  simp only [← contDiffOn_univ] at hv ⊢
  exact ContDiffOn.gramSchmidtNormed j hv (fun y _ ↦ hli y)

end Smoothness

section Projection

open InnerProductSpace Set

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

variable (𝕜) in
/-- The nonzero normalized Gram–Schmidt vectors span the same subspace as the original family. -/
theorem InnerProductSpace.span_gramSchmidtNormed_ne_zero_eq_span (v : ι → E) :
    Submodule.span 𝕜
      (range fun i : {i | gramSchmidtNormed 𝕜 v i ≠ 0} ↦ gramSchmidtNormed 𝕜 v i) =
      Submodule.span 𝕜 (range v) := by
  rw [← image_eq_range (gramSchmidtNormed 𝕜 v), ← span_gramSchmidt 𝕜 v,
    ← span_gramSchmidtNormed_range,
    ← Submodule.span_sdiff_singleton_zero (s := range (gramSchmidtNormed 𝕜 v)),
    ← image_compl_preimage]
  simp only [Set.preimage, mem_singleton_iff, compl_ofPred, ne_eq]

/-- Projection onto the span of a finite family is the sum of the rank-one operators
associated to its normalized Gram–Schmidt vectors, including the zero vectors. -/
theorem InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed [Fintype ι] (v : ι → E)
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : Submodule.span 𝕜 (range v) = U) :
    U.starProjection =
      ∑ i, rankOne 𝕜 (gramSchmidtNormed 𝕜 v i) (gramSchmidtNormed 𝕜 v i) := by
  classical
  subst hU
  ext x
  rw [(gramSchmidtNormed_orthonormal' (𝕜 := 𝕜) v).starProjection_apply_eq_sum
    (span_gramSchmidtNormed_ne_zero_eq_span 𝕜 v)]
  simp only [_root_.sum_apply, rankOne_apply]
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ gramSchmidtNormed 𝕜 v i ≠ 0)
    (by simp) (fun i ↦ inner 𝕜 (gramSchmidtNormed 𝕜 v i) x • gramSchmidtNormed 𝕜 v i)]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
    have hzero : gramSchmidtNormed 𝕜 v i = 0 := by simpa using hi
    simp [hzero]

end Projection
