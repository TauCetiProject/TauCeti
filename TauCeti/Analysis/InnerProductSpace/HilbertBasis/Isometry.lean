/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Linear isometries out of a Hilbert basis

A Hilbert basis `b` of `E` and an orthonormal family `v` in a complete space `F`, indexed by the
same type, determine a linear isometry `E →ₗᵢ F` sending `b i` to `v i`: identify `E` with `ℓ²`
through `b` and sum the coordinates against `v`. It is the only continuous linear map with these
values on the basis, and its range is the closed linear span of `v`.

Taking for `v` a second Hilbert basis `c` reindexed along an injection `f` of the index types
gives the isometries `b i ↦ c (f i)`, such as the unilateral shift `b n ↦ b (n + 1)` of a Hilbert
basis indexed by `ℕ`. The range of such an isometry is the orthogonal complement of the vectors
`c j` with `j` outside the range of `f`. In particular, every infinite-dimensional Hilbert space,
separable or not, has a linear isometry into the orthogonal complement of a nonzero vector.

A family `v`, orthonormal or not, has dense span when Parseval's identity holds in `v` for the
vectors of some Hilbert basis of `F`; for orthonormal `v` the isometry `b i ↦ v i` is then onto.

## Main declarations

* `HilbertBasis.linearIsometryOfOrthonormal`: the linear isometry `b i ↦ v i`.
* `HilbertBasis.hasSum_linearIsometryOfOrthonormal`: its value is `∑ᵢ ⟪b i, x⟫ • v i`.
* `HilbertBasis.eq_linearIsometryOfOrthonormal`: uniqueness among continuous linear maps.
* `HilbertBasis.range_linearIsometryOfOrthonormal`: its range is the closed span of `v`.
* `HilbertBasis.range_linearIsometryOfOrthonormal_comp`: the range of `b i ↦ c (f i)` is the
  orthogonal complement of the basis vectors `c j` with `j ∉ Set.range f`.
* `Orthonormal.exists_linearIsometry_apply_eq`: for orthonormal families `v : ι → E` and
  `w : ι ⊕ ℕ → F`, an isometry `v i ↦ w (.inl i)` of the whole separable space `E`.
* `HilbertBasis.top_le_topologicalClosure_span_of_hasSum`: a family `v` has dense span when
  Parseval's identity
  `∑ₖ ⟪c i, v k⟫ ⟪v k, c j⟫ = ⟪c i, c j⟫` holds for a Hilbert basis `c`.
* `TauCeti.exists_linearIsometry_forall_inner_eq_zero`: an infinite-dimensional Hilbert space has a
  linear isometry into the orthogonal complement of a nonzero vector.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (b : HilbertBasis ι 𝕜 E) {v : ι → F} (hv : Orthonormal 𝕜 v)

/-- The linear isometry sending each vector `b i` of a Hilbert basis to the vector `v i` of an
orthonormal family in a complete space: `x ↦ ∑ᵢ ⟪b i, x⟫ • v i`. -/
protected def linearIsometryOfOrthonormal : E →ₗᵢ[𝕜] F :=
  hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

/-- The isometry `b i ↦ v i` takes the `ℓ²` coordinates of `x` in `b` and sums them against `v`. -/
theorem linearIsometryOfOrthonormal_apply (x : E) :
    b.linearIsometryOfOrthonormal hv x = hv.orthogonalFamily.linearIsometry (b.repr x) := by
  rw [HilbertBasis.linearIsometryOfOrthonormal]
  rfl

/-- The isometry `b i ↦ v i` is the sum `∑ᵢ ⟪b i, x⟫ • v i`. -/
theorem hasSum_linearIsometryOfOrthonormal (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • v i) (b.linearIsometryOfOrthonormal hv x) := by
  simpa [linearIsometryOfOrthonormal_apply, b.repr_apply_apply] using
    hv.orthogonalFamily.hasSum_linearIsometry (b.repr x)

/-- The isometry `b i ↦ v i` sends `b i` to `v i`. -/
@[simp]
theorem linearIsometryOfOrthonormal_apply_self (i : ι) :
    b.linearIsometryOfOrthonormal hv (b i) = v i := by
  classical
  simp [linearIsometryOfOrthonormal_apply, b.repr_self]

/-- A continuous linear map sending each `b i` to `v i` is the isometry `b i ↦ v i`. -/
theorem eq_linearIsometryOfOrthonormal {T : E →L[𝕜] F} (hT : ∀ i, T (b i) = v i) :
    T = (b.linearIsometryOfOrthonormal hv).toContinuousLinearMap :=
  b.ext_continuousLinearMap fun i ↦ by simp [hT]

/-- The range of the isometry `b i ↦ v i` is the closed linear span of `v`. -/
theorem range_linearIsometryOfOrthonormal :
    LinearMap.range (b.linearIsometryOfOrthonormal hv).toLinearMap =
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  have hrange : LinearMap.range (b.linearIsometryOfOrthonormal hv).toLinearMap =
      LinearMap.range hv.orthogonalFamily.linearIsometry.toLinearMap :=
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 b.repr.surjective)
  rw [hrange, hv.orthogonalFamily.range_linearIsometry]
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

/-- For Hilbert bases `b` of `E` and `c` of `F` and an injection `f` of their index types, the
range of the isometry `b i ↦ c (f i)` is the orthogonal complement of the basis vectors `c j` with
`j` outside the range of `f`. -/
theorem range_linearIsometryOfOrthonormal_comp {κ : Type*} (c : HilbertBasis κ 𝕜 F) {f : ι → κ}
    (hf : Function.Injective f) :
    LinearMap.range (b.linearIsometryOfOrthonormal (c.orthonormal.comp f hf)).toLinearMap =
      (Submodule.span 𝕜 (c '' (Set.range f)ᶜ))ᗮ := by
  rw [range_linearIsometryOfOrthonormal, orthogonal_span_image, compl_compl, Set.range_comp]

/-- **Isometries with prescribed values on an orthonormal family.** Let `v : ι → E` be an
orthonormal family in a separable inner product space, complete or not, and `w : ι ⊕ ℕ → F` one in
a complete space. Some linear isometry `E → F` maps `v i` to `w (.inl i)` for all `i`. The
infinitely many vectors `w (.inr n)` make room for the orthogonal complement of `v`. -/
theorem _root_.Orthonormal.exists_linearIsometry_apply_eq
    [TopologicalSpace.SeparableSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) {w : ι ⊕ ℕ → F}
    (hw : Orthonormal 𝕜 w) : ∃ U : E →ₗᵢ[𝕜] F, ∀ i, U (v i) = w (.inl i) := by
  classical
  -- Extend the image of `v` in the completion of `E` to a Hilbert basis.
  let c : E →ₗᵢ[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have hcv : Orthonormal 𝕜 (c ∘ v) := hv.comp_linearIsometry c
  obtain ⟨u, b, hu, hb⟩ := hcv.toSubtypeRange.exists_hilbertBasis_extension
  have : Countable u := b.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := exists_injective_nat u
  -- Number the basis vectors: `v i` gets the number `.inl i`, the others get distinct `.inr n`.
  let σ (x : u) : ι ⊕ ℕ := if hx : ∃ i, c (v i) = x then .inl hx.choose else .inr (f x)
  have hσ : Function.Injective σ := by
    intro x y hxy
    simp only [σ] at hxy
    split_ifs at hxy with hx hy hy
    · exact Subtype.ext (hx.choose_spec.symm.trans
        ((congrArg (c ∘ v) (Sum.inl_injective hxy)).trans hy.choose_spec))
    · exact hf (Sum.inr_injective hxy)
  refine ⟨(b.linearIsometryOfOrthonormal (hw.comp σ hσ)).comp c, fun i ↦ ?_⟩
  obtain ⟨x, hx, hσx⟩ : ∃ x, b x = c (v i) ∧ σ x = .inl i := by
    have h : ∃ j, c (v j) = c (v i) := ⟨i, rfl⟩
    refine ⟨⟨c (v i), hu ⟨i, rfl⟩⟩, congrFun hb _, ?_⟩
    simp only [σ, h, dite_true, hcv.linearIndependent.injective h.choose_spec]
  rw [LinearIsometry.coe_comp, Function.comp_apply, ← hx, ← hσx]
  rw [linearIsometryOfOrthonormal_apply_self, Function.comp_apply]

omit [CompleteSpace F] in
/-- **Completeness from Parseval's identity.** A family `v` in `F` has dense span as soon as
Parseval's identity `∑ₖ ⟪c i, v k⟫ ⟪v k, c j⟫ = ⟪c i, c j⟫` holds for the vectors of a Hilbert
basis `c` of `F`. -/
theorem top_le_topologicalClosure_span_of_hasSum {κ : Type*} (c : HilbertBasis κ 𝕜 F) (v : ι → F)
    (h : ∀ i j, HasSum (fun k ↦ ⟪c i, v k⟫_𝕜 * ⟪v k, c j⟫_𝕜) ⟪c i, c j⟫_𝕜) :
    ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  classical
  have := c.completeSpace
  -- the columns `k ↦ ⟪v k, c i⟫` of the matrix of `v` are orthonormal in `ℓ²(ι, 𝕜)`
  have hmem (i : κ) : Memℓp (fun k ↦ ⟪v k, c i⟫_𝕜) 2 := by
    refine memℓp_gen ((RCLike.summable_ofReal 𝕜).1 ((h i i).summable.congr fun k ↦ ?_))
    rw [← inner_conj_symm (c i) (v k), RCLike.conj_mul]
    norm_num
  let u (i : κ) : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, hmem i⟩
  have hu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_eq_tsum, ← orthonormal_iff_ite.1 c.orthonormal, ← (h i j).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [u, inner_conj_symm, mul_comm]
  -- the isometry `c i ↦ u i` sends `x` to the family of its inner products with `v`
  have hL (x : F) (k : ι) : c.linearIsometryOfOrthonormal hu x k = ⟪v k, x⟫_𝕜 := by
    have h1 := (c.hasSum_linearIsometryOfOrthonormal hu x).mapL (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) 2 k)
    have h2 := (c.hasSum_repr x).mapL (innerSL 𝕜 (v k))
    refine h1.unique (h2.congr_fun fun i ↦ ?_)
    simp [u, c.repr_apply_apply, lp.evalCLM, mul_comm]
  refine (Submodule.topologicalClosure_eq_top_iff.2 <| (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_).ge
  refine (c.linearIsometryOfOrthonormal hu).injective ?_
  rw [map_zero]
  exact lp.ext <| funext fun k ↦ by
    rw [hL, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k))
      hx, FunLike.coe_zero, Pi.zero_apply]

end HilbertBasis

/-- An infinite-dimensional Hilbert space, separable or not, has a linear isometry into the
orthogonal complement of a nonzero vector. In particular this isometry is not surjective. -/
theorem TauCeti.exists_linearIsometry_forall_inner_eq_zero {𝕜 F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (hF : ¬ FiniteDimensional 𝕜 F) :
    ∃ (S : F →ₗᵢ[𝕜] F) (e : F), e ≠ 0 ∧ ∀ v, ⟪e, S v⟫_𝕜 = 0 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 F
  have : Infinite w := b.infinite_iff_not_finiteDimensional.2 hF
  -- Renumber the basis `b` by `w` and one further index `none`, and leave out `b (f none)`.
  obtain ⟨f⟩ : Nonempty (Option w ≃ w) :=
    Cardinal.eq.1 (Cardinal.mk_option.trans Cardinal.mk_add_one_eq)
  have hf : Function.Injective fun i ↦ f (some i) := f.injective.comp (Option.some_injective w)
  let S := b.linearIsometryOfOrthonormal (b.orthonormal.comp _ hf)
  refine ⟨S, b (f none), b.orthonormal.ne_zero _, fun v ↦ ?_⟩
  have hv := LinearMap.mem_range_self S.toLinearMap v
  rw [b.range_linearIsometryOfOrthonormal_comp b hf] at hv
  exact Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_image_of_mem _ (by simp))) hv
