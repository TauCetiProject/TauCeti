/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Algebra.Star.PartialIsometry
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap

import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Partial isometries between Hilbert spaces

A map `u : E → F` between Hilbert spaces is a *partial isometry* when `u u† u = u`. Unlike the
star-monoid predicate `IsStarPartialIsometry`, this makes sense for maps between two different
spaces, as needed for the polar factor of a rectangular operator. This file develops the predicate
for bounded operators between complete inner product spaces and for linear maps between
finite-dimensional ones, and proves its geometric characterization: `u` is a partial isometry
exactly when it preserves norms on its initial space `(ker u)ᗮ`. Equivalently, `u† u` is the
orthogonal projection onto `(ker u)ᗮ`, or merely some star projection.

## Main definitions

* `ContinuousLinearMap.IsPartialIsometry u`: the bounded operator `u` satisfies `u u† u = u`.
* `LinearMap.IsPartialIsometry u`: the finite-dimensional linear map `u` satisfies `u u† u = u`.

## Main statements

* `ContinuousLinearMap.isPartialIsometry_iff_norm_map`,
  `LinearMap.isPartialIsometry_iff_norm_map`: a map is a partial isometry iff it preserves norms on
  the orthogonal complement of its kernel.
* `ContinuousLinearMap.IsPartialIsometry.norm_apply_eq_norm_adjoint_comp_self_apply`: a bounded
  partial isometry has the pointwise norms of its initial projection, so it is a contraction
  (`ContinuousLinearMap.IsPartialIsometry.norm_apply_le`,
  `ContinuousLinearMap.IsPartialIsometry.opNorm_le_one`).
* `ContinuousLinearMap.exists_tendsto_apply_of_extends`: a directed family of bounded partial
  isometries, each extending the earlier ones, whose initial projections converge pointwise,
  converges pointwise.
* `ContinuousLinearMap.IsPartialIsometry.adjoint_comp_self_eq_starProjection`: the initial
  projection `u† u` of a bounded partial isometry is the orthogonal projection onto `(ker u)ᗮ`.
* `ContinuousLinearMap.IsPartialIsometry.comp_adjoint_eq_starProjection`: the final projection
  `u u†` is the orthogonal projection onto the closure of the range of `u`, and
  `ContinuousLinearMap.IsPartialIsometry.isClosed_range`: that range is closed.
* `ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self`,
  `LinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self`: a map is a partial isometry
  iff `u† u` is a star projection.
* `ContinuousLinearMap.isPartialIsometry_adjoint_iff`, `LinearMap.isPartialIsometry_adjoint_iff`:
  the adjoint of a partial isometry is a partial isometry.
* `LinearMap.adjointIsometryOfCompAdjointEqId`: the adjoint of a finite-dimensional co-isometry
  `u u† = 1` is a linear isometry.
* `ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry`,
  `LinearMap.isPartialIsometry_iff_isStarPartialIsometry`: on endomorphisms the rectangular
  predicate agrees with Mathlib's star-monoid predicate `IsStarPartialIsometry`.
* `ContinuousLinearMap.IsPartialIsometry.adjoint_comp_comp_comp_of_mapsTo`: compression
  `u† T u` along a bounded partial isometry is multiplicative when the right factor preserves the
  range of `u`.
* `LinearIsometry.isPartialIsometry_toContinuousLinearMap`,
  `LinearIsometry.isPartialIsometry_toLinearMap`: linear isometries are partial isometries, and
  `LinearIsometry.apply_adjoint_apply_of_mem_range`: `f f†` fixes the range of `f`.
* `ContinuousLinearMap.compression_mul_of_mapsTo`: compression along a linear isometry is
  multiplicative when the right factor preserves its range, and
  `ContinuousLinearMap.compression_mem_unitary`: compressing a unitary which, together with its
  adjoint, preserves the range gives a unitary.
* `LinearMap.IsPartialIsometry.singularValues_eq`: the singular values of a finite-dimensional
  partial isometry are `1`, repeated as often as its rank, followed by zeros, and
  `LinearIsometry.singularValues_toLinearMap`: those of a linear isometry are `1`, repeated
  `dim E` times.
* `LinearMap.adjoint_comp_eq_zero_of_comp_adjoint_add_eq_id`: complementary final operators
  have orthogonal cross blocks if one block is a partial isometry.
* `Submodule.exists_star_mul_self_eq_starProjection_and_starProjection_mul_eq_zero`: if `Kᗮ` is at
  least as large as the finite-dimensional subspace `K`, some operator `u` maps `K` isometrically
  into `Kᗮ` and vanishes on `Kᗮ`, so that its initial projection is `P_K` and `P_K * u = 0`.

## Provenance

The complementary-block orthogonality lemma is adapted from
`ForTauCeti/Analysis/InnerProductSpace/DoubleAngle/Gram.lean` in the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
released under Apache 2.0.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), the treatment of
  partial isometries and the polar decomposition.
-/

public section

open scoped InnerProduct InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace ContinuousLinearMap

section Complete

variable [CompleteSpace E] [CompleteSpace F] {u : E →L[𝕜] F}

/-- A bounded operator `u : E →L[𝕜] F` is a **partial isometry** when `u u† u = u`. -/
def IsPartialIsometry (u : E →L[𝕜] F) : Prop :=
  u ∘L u† ∘L u = u

/-- Unfold the definition of a bounded partial isometry. -/
theorem isPartialIsometry_iff : u.IsPartialIsometry ↔ u ∘L u† ∘L u = u :=
  Iff.rfl

/-- The defining equation `u u† u = u` of a bounded partial isometry. -/
theorem IsPartialIsometry.comp_adjoint_comp (hu : u.IsPartialIsometry) : u ∘L u† ∘L u = u :=
  hu

/-- The defining equation `u u† u = u` of a bounded partial isometry, applied to a vector. -/
@[simp]
theorem IsPartialIsometry.apply_adjoint_apply (hu : u.IsPartialIsometry) (x : E) :
    u ((u†) (u x)) = u x :=
  congr($hu x)

/-- A bounded partial isometry `u` satisfies `u u† y = y` on its range. -/
theorem IsPartialIsometry.apply_adjoint_apply_of_mem_range (hu : u.IsPartialIsometry) {y : F}
    (hy : y ∈ Set.range u) : u ((u†) y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact hu.apply_adjoint_apply x

/-- Compression `u† T u` along a bounded partial isometry `u` is multiplicative when the right
factor preserves the range of `u`. -/
theorem IsPartialIsometry.adjoint_comp_comp_comp_of_mapsTo (hu : u.IsPartialIsometry)
    (S : F →L[𝕜] F) {T : F →L[𝕜] F} (hT : Set.MapsTo T (Set.range u) (Set.range u)) :
    u† ∘L (S ∘L T) ∘L u = (u† ∘L S ∘L u) ∘L (u† ∘L T ∘L u) := by
  ext x
  simp only [comp_apply, hu.apply_adjoint_apply_of_mem_range (hT ⟨x, rfl⟩)]

/-- A bounded partial isometry is a partial isometry in the star monoid of endomorphisms. -/
theorem isPartialIsometry_iff_isStarPartialIsometry {u : E →L[𝕜] E} :
    u.IsPartialIsometry ↔ IsStarPartialIsometry u := by
  rw [isPartialIsometry_iff, isStarPartialIsometry_iff, star_eq_adjoint, mul_def, mul_def,
    comp_assoc]

/-- The adjoint of a bounded partial isometry is a partial isometry. -/
theorem IsPartialIsometry.adjoint (hu : u.IsPartialIsometry) : (u†).IsPartialIsometry := by
  rw [isPartialIsometry_iff, adjoint_adjoint, ← comp_assoc]
  simpa only [adjoint_comp, adjoint_adjoint, comp_assoc] using
    congrArg ContinuousLinearMap.adjoint hu.comp_adjoint_comp

/-- A bounded operator is a partial isometry iff its adjoint is. -/
@[simp]
theorem isPartialIsometry_adjoint_iff : (u†).IsPartialIsometry ↔ u.IsPartialIsometry :=
  ⟨fun h => by simpa only [adjoint_adjoint] using h.adjoint, IsPartialIsometry.adjoint⟩

/-- A bounded operator is a partial isometry iff `u† u` restricts to the identity on the initial
space `(ker u)ᗮ`. -/
theorem isPartialIsometry_iff_adjoint_apply_apply :
    u.IsPartialIsometry ↔ ∀ x ∈ u.kerᗮ, (u†) (u x) = x := by
  refine ⟨fun hu x hx => ?_, fun h => ?_⟩
  · -- `(u†) (u x) - x` lies both in `(ker u)ᗮ` and in `ker u`.
    have hmem : (u†) (u x) - x ∈ u.kerᗮ :=
      sub_mem (adjoint_apply_mem_orthogonal_ker u _) hx
    have hker : (u†) (u x) - x ∈ u.ker := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, hu.apply_adjoint_apply, sub_self]
    exact sub_eq_zero.mp <| (Submodule.mem_bot 𝕜).mp <|
      u.ker.inf_orthogonal_eq_bot ▸ ⟨hker, hmem⟩
  · ext x
    rw [comp_apply, comp_apply,
      ← DFunLike.congr_fun u.comp_starProjection_orthogonal_ker x, comp_apply,
      h _ (Submodule.starProjection_apply_mem _ x)]

/-- A bounded partial isometry `u` satisfies `u† u x = x` on its initial space `(ker u)ᗮ`. -/
theorem IsPartialIsometry.adjoint_apply_apply (hu : u.IsPartialIsometry) {x : E}
    (hx : x ∈ u.kerᗮ) : (u†) (u x) = x :=
  isPartialIsometry_iff_adjoint_apply_apply.mp hu x hx

/-- The initial projection `u† u` of a bounded partial isometry is the orthogonal projection onto
its initial space `(ker u)ᗮ`. -/
theorem IsPartialIsometry.adjoint_comp_self_eq_starProjection (hu : u.IsPartialIsometry) :
    u† ∘L u = u.kerᗮ.starProjection := by
  ext x
  rw [comp_apply, ← DFunLike.congr_fun u.comp_starProjection_orthogonal_ker x, comp_apply,
    hu.adjoint_apply_apply (Submodule.starProjection_apply_mem _ x)]

/-- A bounded operator is a partial isometry iff `u† u` is a star projection. -/
theorem isPartialIsometry_iff_isStarProjection_adjoint_comp_self :
    u.IsPartialIsometry ↔ IsStarProjection (u† ∘L u) := by
  refine ⟨fun hu => hu.adjoint_comp_self_eq_starProjection ▸ isStarProjection_starProjection,
    fun hp => ?_⟩
  -- For every `x`, the vector `y = u† u x - x` satisfies `u† u y = 0`, hence `u y = 0`.
  ext x
  set y := (u†) (u x) - x with hy
  have hPy : (u†) (u y) = 0 := by
    have := congr($hp.isIdempotentElem.eq x)
    simp only [mul_def, comp_apply] at this
    rw [hy, map_sub, map_sub, this, sub_self]
  have huy : u y = 0 := by
    rw [← inner_self_eq_zero (𝕜 := 𝕜), ← adjoint_inner_right, hPy, inner_zero_right]
  rw [hy, map_sub, sub_eq_zero] at huy
  simpa only [comp_apply] using huy

/-- The initial projection `u† u` of a bounded partial isometry is a star projection. -/
theorem IsPartialIsometry.isStarProjection_adjoint_comp_self (hu : u.IsPartialIsometry) :
    IsStarProjection (u† ∘L u) :=
  isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mp hu

/-- The final projection `u u†` of a bounded partial isometry is a star projection. -/
theorem IsPartialIsometry.isStarProjection_comp_adjoint (hu : u.IsPartialIsometry) :
    IsStarProjection (u ∘L u†) := by
  simpa only [adjoint_adjoint] using hu.adjoint.isStarProjection_adjoint_comp_self

/-- **Geometric characterization of partial isometries.** A bounded operator is a partial
isometry iff it preserves norms on the orthogonal complement of its kernel. -/
theorem isPartialIsometry_iff_norm_map :
    u.IsPartialIsometry ↔ ∀ x ∈ u.kerᗮ, ‖u x‖ = ‖x‖ := by
  rw [isPartialIsometry_iff_adjoint_apply_apply]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) x,
      ← adjoint_inner_right, h x hx]
  · -- Polarization on `(ker u)ᗮ` shows that `u† u x - x` is orthogonal to `(ker u)ᗮ`.
    have hinner : ∀ y ∈ u.kerᗮ, ⟪u y, u x⟫_𝕜 = ⟪y, x⟫_𝕜 := fun y hy =>
      (LinearMap.norm_map_iff_inner_map_map (u ∘L u.kerᗮ.subtypeL)).mp
        (fun z => h z z.property) ⟨y, hy⟩ ⟨x, hx⟩
    have hperp : (u†) (u x) - x ∈ u.kerᗮᗮ := fun y hy => by
      rw [inner_sub_right, adjoint_inner_right, hinner y hy, sub_self]
    exact sub_eq_zero.mp <| (Submodule.mem_bot 𝕜).mp <|
      u.kerᗮ.inf_orthogonal_eq_bot ▸
        ⟨sub_mem (adjoint_apply_mem_orthogonal_ker u _) hx, hperp⟩

/-- A bounded partial isometry preserves norms on its initial space `(ker u)ᗮ`. -/
theorem IsPartialIsometry.norm_map (hu : u.IsPartialIsometry) {x : E} (hx : x ∈ u.kerᗮ) :
    ‖u x‖ = ‖x‖ :=
  isPartialIsometry_iff_norm_map.mp hu x hx

/-- A bounded partial isometry has the pointwise norms of its initial projection:
`‖u x‖ = ‖u† u x‖`. -/
theorem IsPartialIsometry.norm_apply_eq_norm_adjoint_comp_self_apply (hu : u.IsPartialIsometry)
    (x : E) : ‖u x‖ = ‖(u† ∘L u) x‖ := by
  rw [hu.adjoint_comp_self_eq_starProjection,
    ← hu.norm_map (Submodule.starProjection_apply_mem _ x), ← comp_apply,
    u.comp_starProjection_orthogonal_ker]

/-- A bounded partial isometry is a contraction: `‖u x‖ ≤ ‖x‖`. -/
theorem IsPartialIsometry.norm_apply_le (hu : u.IsPartialIsometry) (x : E) : ‖u x‖ ≤ ‖x‖ := by
  rw [hu.norm_apply_eq_norm_adjoint_comp_self_apply, hu.adjoint_comp_self_eq_starProjection]
  exact Submodule.norm_starProjection_apply_le _ x

/-- A bounded partial isometry has operator norm at most `1`. -/
theorem IsPartialIsometry.opNorm_le_one (hu : u.IsPartialIsometry) : ‖u‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by simpa only [one_mul] using hu.norm_apply_le x

open Filter Topology in
/-- Let `v i` be a directed family of bounded partial isometries, each extending the earlier ones
(`v j ∘L ((v i)† ∘L v i) = v i` for `i ≤ j`), whose initial projections converge pointwise to an
operator `P` with `v i ∘L P = v i`. Then every net `v i x` converges. -/
theorem exists_tendsto_apply_of_extends {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {v : ι → E →L[𝕜] F} (hv : ∀ i, (v i).IsPartialIsometry)
    (hext : ∀ ⦃i j⦄, i ≤ j → v j ∘L ((v i)† ∘L v i) = v i) {P : E →L[𝕜] E}
    (hlim : ∀ x, Tendsto (fun i => ((v i)† ∘L v i) x) atTop (𝓝 (P x)))
    (hvP : ∀ i, v i ∘L P = v i) (x : E) : ∃ y, Tendsto (fun i => v i x) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨N, hN⟩ := ((hlim x).eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  -- For `N ≤ n`, `v n x - v N x = v n (P x - (v N)† v N x)`, and `v n` is a contraction.
  have hball : ∀ n, N ≤ n → dist (v n x) (v N x) < ε / 2 := fun n hn => by
    have hsub : v n x - v N x = v n (P x - ((v N)† ∘L v N) x) := by
      rw [map_sub, ← comp_apply, hvP, ← comp_apply, hext hn]
    rw [dist_eq_norm, hsub]
    refine ((hv n).norm_apply_le _).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hN
  refine ⟨(fun i => v i x) '' Set.Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
  calc dist (v n x) (v m x) ≤ dist (v n x) (v N x) + dist (v m x) (v N x) :=
        dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hball n hn) (hball m hm)
    _ = ε := add_halves ε

/-- The final projection `u u†` of a bounded partial isometry is the orthogonal projection onto
its final space, the closure of its range. -/
theorem IsPartialIsometry.comp_adjoint_eq_starProjection (hu : u.IsPartialIsometry) :
    u ∘L u† = u.range.topologicalClosure.starProjection := by
  have hK : (u†).kerᗮ = u.range.topologicalClosure := by rw [orthogonal_ker, adjoint_adjoint]
  simpa only [adjoint_adjoint, hK] using hu.adjoint.adjoint_comp_self_eq_starProjection

/-- A bounded partial isometry has closed range. -/
theorem IsPartialIsometry.isClosed_range (hu : u.IsPartialIsometry) :
    IsClosed (u.range : Set F) := by
  -- The closure of the range is the range of the final projection `u u†`, hence lies in the
  -- range of `u`.
  rw [← closure_subset_iff_isClosed, ← Submodule.topologicalClosure_coe]
  intro y hy
  rw [SetLike.mem_coe, ← Submodule.range_starProjection u.range.topologicalClosure,
    ← hu.comp_adjoint_eq_starProjection] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨(u†) z, rfl⟩

end Complete

end ContinuousLinearMap

/-- A linear isometry between complete inner product spaces is a bounded partial isometry. -/
theorem LinearIsometry.isPartialIsometry_toContinuousLinearMap [CompleteSpace E] [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) : f.toContinuousLinearMap.IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, f.adjoint_comp_self,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- A linear isometry `f` between complete inner product spaces satisfies `f f† y = y` on its
range. -/
theorem LinearIsometry.apply_adjoint_apply_of_mem_range [CompleteSpace E] [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) {y : F} (hy : y ∈ Set.range f) :
    f (ContinuousLinearMap.adjoint f.toContinuousLinearMap y) = y :=
  f.isPartialIsometry_toContinuousLinearMap.apply_adjoint_apply_of_mem_range hy

/-- Conjugation by the adjoint of a linear isometry `f` between complete inner product spaces undoes
conjugation by `f`: `f† (f T f†) f = T`. -/
theorem LinearIsometry.adjoint_comp_comp_comp_adjoint_comp [CompleteSpace E] [CompleteSpace F]
    (f : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    f.toContinuousLinearMap† ∘L (f.toContinuousLinearMap ∘L T ∘L f.toContinuousLinearMap†) ∘L
      f.toContinuousLinearMap = T := by
  simp only [← ContinuousLinearMap.comp_assoc, f.adjoint_comp_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]
  simp only [ContinuousLinearMap.comp_assoc, f.adjoint_comp_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id]

namespace ContinuousLinearMap

variable [CompleteSpace E] [CompleteSpace F] (V : F →ₗᵢ[𝕜] E)

/-- Compression along a linear isometry `V` is multiplicative when the right factor preserves the
range of `V`. -/
theorem compression_mul_of_mapsTo (S : E →L[𝕜] E) {T : E →L[𝕜] E}
    (hT : Set.MapsTo T (Set.range V) (Set.range V)) :
    (S * T).compression V.toContinuousLinearMap =
      S.compression V.toContinuousLinearMap * T.compression V.toContinuousLinearMap := by
  simp only [mul_def, compression_def]
  exact V.isPartialIsometry_toContinuousLinearMap.adjoint_comp_comp_comp_of_mapsTo _ hT

/-- Compressing a unitary along a linear isometry `V` gives a unitary when both the unitary and its
adjoint preserve the range of `V`. -/
theorem compression_mem_unitary {T : E →L[𝕜] E} (hT : T ∈ unitary (E →L[𝕜] E))
    (hTV : Set.MapsTo T (Set.range V) (Set.range V))
    (hTV' : Set.MapsTo ⇑(star T) (Set.range V) (Set.range V)) :
    T.compression V.toContinuousLinearMap ∈ unitary (F →L[𝕜] F) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_compression, ← compression_mul_of_mapsTo _ _ hTV, Unitary.star_mul_self_of_mem hT,
      compression_one]
  · rw [star_compression, ← compression_mul_of_mapsTo _ _ hTV', Unitary.mul_star_self_of_mem hT,
      compression_one]

end ContinuousLinearMap

namespace LinearMap

section FiniteDimensional

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] {u : E →ₗ[𝕜] F}

/-- A linear map `u : E →ₗ[𝕜] F` between finite-dimensional inner product spaces is a
**partial isometry** when `u u† u = u`. -/
def IsPartialIsometry (u : E →ₗ[𝕜] F) : Prop :=
  u ∘ₗ u.adjoint ∘ₗ u = u

/-- Unfold the definition of a finite-dimensional partial isometry. -/
theorem isPartialIsometry_iff : u.IsPartialIsometry ↔ u ∘ₗ u.adjoint ∘ₗ u = u :=
  Iff.rfl

/-- The defining equation `u u† u = u` of a finite-dimensional partial isometry. -/
theorem IsPartialIsometry.comp_adjoint_comp (hu : u.IsPartialIsometry) :
    u ∘ₗ u.adjoint ∘ₗ u = u :=
  hu

/-- **Complementary partial-isometry blocks have orthogonal ranges.** If `F₁` is a
partial isometry and `F₀F₀⋆ + F₁F₁⋆ = 1`, then `F₀⋆F₁ = 0`.
No isometry or injectivity hypothesis is needed for `F₀`. -/
theorem adjoint_comp_eq_zero_of_comp_adjoint_add_eq_id
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    [FiniteDimensional 𝕜 L]
    (F₀ : L →ₗ[𝕜] F) (F₁ : E →ₗ[𝕜] F) (hF₁ : F₁.IsPartialIsometry)
    (hF : F₀ ∘ₗ LinearMap.adjoint F₀ +
        F₁ ∘ₗ LinearMap.adjoint F₁ = LinearMap.id) :
    LinearMap.adjoint F₀ ∘ₗ F₁ = 0 := by
  ext y
  have h0 : F₀ (LinearMap.adjoint F₀ (F₁ y)) = 0 := by
    have hy := LinearMap.congr_fun hF (F₁ y)
    have hpi := LinearMap.congr_fun hF₁.comp_adjoint_comp y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hy hpi
    rw [hpi] at hy
    exact add_eq_right.mp hy
  have hker : F₁ y ∈ (F₀ ∘ₗ LinearMap.adjoint F₀).ker := by
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply] using h0
  rw [F₀.ker_self_comp_adjoint] at hker
  simpa only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.zero_apply] using hker

/-- A finite-dimensional linear map is a partial isometry iff the corresponding bounded operator
is one. -/
theorem isPartialIsometry_toContinuousLinearMap_iff :
    have := FiniteDimensional.completeSpace 𝕜 E
    have := FiniteDimensional.completeSpace 𝕜 F
    (toContinuousLinearMap u).IsPartialIsometry ↔ u.IsPartialIsometry := by
  intro _ _
  rw [ContinuousLinearMap.isPartialIsometry_iff, isPartialIsometry_iff,
    ← ContinuousLinearMap.coe_inj]
  simp [adjoint_eq_toCLM_adjoint]

/-- A finite-dimensional partial isometry is a partial isometry in the star monoid of
endomorphisms. -/
theorem isPartialIsometry_iff_isStarPartialIsometry {u : E →ₗ[𝕜] E} :
    u.IsPartialIsometry ↔ IsStarPartialIsometry u := by
  rw [isPartialIsometry_iff, isStarPartialIsometry_iff, star_eq_adjoint,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, comp_assoc]

/-- The adjoint of a finite-dimensional partial isometry is a partial isometry. -/
theorem IsPartialIsometry.adjoint (hu : u.IsPartialIsometry) : u.adjoint.IsPartialIsometry := by
  rw [isPartialIsometry_iff, adjoint_adjoint, ← comp_assoc]
  simpa only [adjoint_comp, adjoint_adjoint, comp_assoc] using
    congrArg LinearMap.adjoint hu.comp_adjoint_comp

/-- A finite-dimensional linear map is a partial isometry iff its adjoint is. -/
@[simp]
theorem isPartialIsometry_adjoint_iff : u.adjoint.IsPartialIsometry ↔ u.IsPartialIsometry :=
  ⟨fun h => by simpa only [adjoint_adjoint] using h.adjoint, IsPartialIsometry.adjoint⟩

/-- The adjoint of a co-isometry `u` (that is, `u u† = 1`), as a linear isometry. -/
noncomputable def adjointIsometryOfCompAdjointEqId (hu : u ∘ₗ u.adjoint = LinearMap.id) :
    F →ₗᵢ[𝕜] E :=
  u.adjoint.isometryOfInner fun x y ↦ by
    rw [adjoint_inner_left, ← comp_apply u u.adjoint, hu, id_apply]

/-- The underlying linear map of `LinearMap.adjointIsometryOfCompAdjointEqId` is the adjoint. -/
@[simp]
theorem adjointIsometryOfCompAdjointEqId_toLinearMap (hu : u ∘ₗ u.adjoint = LinearMap.id) :
    (adjointIsometryOfCompAdjointEqId hu).toLinearMap = u.adjoint :=
  isometryOfInner_toLinearMap _ _

/-- As a function, `LinearMap.adjointIsometryOfCompAdjointEqId` is the adjoint. -/
@[simp]
theorem coe_adjointIsometryOfCompAdjointEqId (hu : u ∘ₗ u.adjoint = LinearMap.id) :
    ⇑(adjointIsometryOfCompAdjointEqId hu) = u.adjoint :=
  coe_isometryOfInner _ _

/-- A finite-dimensional linear map is a partial isometry iff `u† u` is a star projection. -/
theorem isPartialIsometry_iff_isStarProjection_adjoint_comp_self :
    u.IsPartialIsometry ↔ IsStarProjection (u.adjoint ∘ₗ u) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have h : toContinuousLinearMap (u.adjoint ∘ₗ u) =
      (toContinuousLinearMap u)† ∘L toContinuousLinearMap u := by
    rw [← ContinuousLinearMap.coe_inj]
    simp [adjoint_eq_toCLM_adjoint]
  simp only [← isPartialIsometry_toContinuousLinearMap_iff,
    ContinuousLinearMap.isPartialIsometry_iff_isStarProjection_adjoint_comp_self, h,
    ← isStarProjection_toContinuousLinearMap_iff]

/-- The initial projection `u† u` of a finite-dimensional partial isometry is a star
projection. -/
theorem IsPartialIsometry.isStarProjection_adjoint_comp_self (hu : u.IsPartialIsometry) :
    IsStarProjection (u.adjoint ∘ₗ u) :=
  isPartialIsometry_iff_isStarProjection_adjoint_comp_self.mp hu

/-- **Geometric characterization of partial isometries.** A linear map between
finite-dimensional inner product spaces is a partial isometry iff it preserves norms on the
orthogonal complement of its kernel. -/
theorem isPartialIsometry_iff_norm_map :
    u.IsPartialIsometry ↔ ∀ x ∈ u.kerᗮ, ‖u x‖ = ‖x‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  simp [← isPartialIsometry_toContinuousLinearMap_iff,
    ContinuousLinearMap.isPartialIsometry_iff_norm_map]

/-- The singular values of a finite-dimensional partial isometry are `1`, repeated as often as
the rank, followed by zeros. -/
theorem IsPartialIsometry.singularValues_eq (hu : u.IsPartialIsometry) (i : ℕ) :
    u.singularValues i = if i < Module.finrank 𝕜 u.range then 1 else 0 := by
  split_ifs with hi
  · -- `σᵢ²` is a nonzero eigenvalue of the projection `u† u`, so it is `1`.
    have hpos := u.singularValues_pos_iff_lt_finrank_range.2 hi
    have hμ := (u.hasEigenvalue_adjoint_comp_self_sq_singularValues
      (hi.trans_le u.finrank_range_le)).mem_spectrum
    have h01 := hu.isStarProjection_adjoint_comp_self.isIdempotentElem.spectrum_subset 𝕜 hμ
    have hsq : u.singularValues i ^ 2 = 1 := by
      rcases h01 with h | h
      · exact absurd h (by simpa using hpos.ne')
      · exact_mod_cast Set.mem_singleton_iff.1 h
    exact (pow_eq_one_iff_of_nonneg (u.singularValues_nonneg i) two_ne_zero).1 hsq
  · exact u.singularValues_eq_zero_iff_le_finrank_range.2 (not_lt.1 hi)

end FiniteDimensional

end LinearMap

/-- A linear isometry between finite-dimensional inner product spaces is a partial isometry. -/
theorem LinearIsometry.isPartialIsometry_toLinearMap [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗᵢ[𝕜] F) : f.toLinearMap.IsPartialIsometry := by
  rw [LinearMap.isPartialIsometry_iff, f.adjoint_comp_self', LinearMap.comp_id]

/-- The singular values of a linear isometry between finite-dimensional inner product spaces are
`1`, repeated `dim E` times, followed by zeros. -/
theorem LinearIsometry.singularValues_toLinearMap [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗᵢ[𝕜] F) (i : ℕ) :
    f.toLinearMap.singularValues i = if i < Module.finrank 𝕜 E then 1 else 0 := by
  rw [f.isPartialIsometry_toLinearMap.singularValues_eq,
    LinearMap.finrank_range_of_inj f.injective]

namespace Submodule

variable [CompleteSpace E]

/-- If the orthogonal complement of a finite-dimensional subspace `K` has dimension at least
`Module.finrank 𝕜 K`, some operator `u` maps `K` isometrically into `Kᗮ` and vanishes on `Kᗮ`:
`star u * u = K.starProjection` and `K.starProjection * u = 0`. -/
theorem exists_star_mul_self_eq_starProjection_and_starProjection_mul_eq_zero
    (K : Submodule 𝕜 E) [FiniteDimensional 𝕜 K]
    (hK : (Module.finrank 𝕜 K : Cardinal) ≤ Module.rank 𝕜 Kᗮ) :
    ∃ u : E →L[𝕜] E, star u * u = K.starProjection ∧ K.starProjection * u = 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hK
  let W : Submodule 𝕜 Kᗮ := span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hW : Module.finrank 𝕜 K = Module.finrank 𝕜 W := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  -- An isometry from `K` onto the subspace `W` of `Kᗮ`, which has the same dimension.
  let e : K ≃ₗᵢ[𝕜] W := (stdOrthonormalBasis 𝕜 K).equiv (stdOrthonormalBasis 𝕜 W) (finCongr hW)
  let L : K →ₗᵢ[𝕜] E := Kᗮ.subtypeₗᵢ.comp (W.subtypeₗᵢ.comp e.toLinearIsometry)
  have hLK : ∀ x, L x ∈ Kᗮ := fun x => ((e x : W) : Kᗮ).property
  have hKK : ∀ z, K.starProjection (K.starProjection z) = K.starProjection z :=
    fun z => starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto z).property
  refine ⟨L.toContinuousLinearMap ∘L K.orthogonalProjectionOnto, ?_, ?_⟩
  · ext x
    refine ext_inner_left 𝕜 fun y => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.inner_map_map, coe_inner, coe_orthogonalProjectionOnto_apply,
      inner_starProjection_left_eq_right, hKK]
  · ext x
    exact starProjection_apply_eq_zero_iff K |>.mpr (hLK _)

end Submodule
