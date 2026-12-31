/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5,
  OpenAI GPT-6, Giada Franz
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Reflections in inner product spaces

For a submodule `K` admitting an orthogonal projection, `Submodule.coe_reflection` expresses the
reflection across `K`, as a bounded operator, as `2 P_K - 1`, and a linear isometry fixing `K`
pointwise commutes with that reflection (`Submodule.reflection_apply_of_eqOn`).
Reflecting either of two points gives the same distance (`Submodule.norm_sub_reflection`).
Equal-norm vectors are related by a linear isometry
(`TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq`), and when they share the same inner
product against a fixed vector the isometry can be chosen to fix that vector
(`TauCeti.exists_linearIsometryEquiv_apply_eq_self_and_apply_eq`).
This fixed-vector isometry theorem is adapted from Giada Franz's local formalization and builds on
`Submodule.reflection_sub_of_inner_comm` and `Submodule.orthogonalDecomposition`. Two vectors of
the same norm with a real inner product are exchanged by the reflection in the hyperplane
orthogonal to their difference (`Submodule.reflection_sub_of_inner_comm`). In Euclidean
space, the reflection in the axis spanned by a basis vector `eᵢ` keeps the `i`-th coordinate and
negates the others (`EuclideanSpace.reflection_singleton_single_apply`), and the reflection in the
hyperplane orthogonal to `eᵢ` negates the `i`-th coordinate and keeps the others
(`EuclideanSpace.reflection_orthogonal_singleton_single_apply`).

Reflecting `x` across `K` changes its squared distance to `y` by `4 re ⟪P x, y⟫`, where `P` is the
orthogonal projection onto `Kᗮ` (`Submodule.norm_reflection_sub_sq`). A real linear map preserving
the inner product whose fixed vectors form a hyperplane admitting an orthogonal projection (for
instance in finite dimension) is the reflection in that hyperplane
(`LinearMap.reflection_fixedSubmodule_apply`).

The remaining lemmas describe reflection across the hyperplane perpendicular to a vector; the
half-space comparisons among them need a real inner product space. They supply the reflection
identities used by the half-space Green kernel, and the splitting of the squared distance from a
point of the hyperplane into the squared distance to the foot of a point and its squared height
(`TauCeti.norm_sub_sq_eq_of_inner_eq_zero`). For a
linear isometry `ι : ℂ → F`, the reflection in the hyperplane perpendicular to `ι i` is complex
conjugation on the plane `ι ℂ` (`LinearIsometry.reflection_orthogonal_singleton_map_I`). In
dimension at least three, for `v ≠ 0` orthogonal to `u`, some such `ι` takes values in `u^⊥` and
intertwines conjugation with the reflection in the hyperplane perpendicular to `v`
(`TauCeti.exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero`).

In dimension at least two, every vector `v` is sent to `-v` by a linear isometry of determinant
`1` (`TauCeti.exists_det_eq_one_apply_eq_neg`). For nonzero `v`, this is the composition of the
reflections in the hyperplanes orthogonal to `v` and to a nonzero vector orthogonal to `v`.
The second reflection alone is a linear isometry of determinant `-1` fixing `v`
(`TauCeti.exists_det_eq_neg_one_apply_eq_self`).
In every nonzero finite dimension, the reflection in the hyperplane orthogonal to a nonzero vector
is a linear isometry of determinant `-1` (`TauCeti.exists_det_eq_neg_one`), so, over `ℝ`, of
negative determinant as a continuous linear map (`TauCeti.exists_det_neg`).

`LinearIsometry.exists_contDiff_path_reflection_orthogonal_range` gives a smooth path from the
identity to a half-turn in any distinguished complex plane, by composing two hyperplane
reflections. It supplies the sphere motion which interchanges the two halves of a connected sum.

In the same way, two unit vectors `a` and `b` with `a ≠ -b` are joined by a rotation in the plane
they span: reflecting in the hyperplane orthogonal to `a` and then in the one orthogonal to `a + b`
(`TauCeti.pairRotation`) sends `a` to `b` and fixes every vector orthogonal to both. Away from
`b = -a` this rotation depends continuously on `b` (`ContinuousOn.pairRotation_apply`), so it
moves a fixed point of a sphere continuously to every point of the complement of its antipode, as
local trivializations of bundles of frames over the sphere need. Moving the second normal from `a`
to `a + b` connects this rotation to the identity by an analytic path of linear isometries
(`TauCeti.exists_contDiff_path_apply_eq`).

In every dimension other than one, linear isometries of determinant `1` act transitively on each
sphere (`TauCeti.exists_det_eq_one_apply_eq`). In finite dimension at least two, the rotation
carrying `x` to `y` has determinant `1` when `y ≠ -x`, and `-x` is reached by
`TauCeti.exists_det_eq_one_apply_eq_neg`. In dimension
zero, which includes infinite dimension, every determinant is `1`, so the reflection in the
hyperplane orthogonal to `x - y` alone sends `x` to `y`.

Composing four such reflections rotates a whole `C^k` path `u` of unit vectors orthogonal to a
vector `v` back to its value `u s₀`, by a `C^k` family of linear isometries fixing `v`, as soon as
the orthogonal complement of `v` has dimension at least three
(`TauCeti.exists_contDiff_linearIsometryEquiv_apply_eq`). The rotations pass through an auxiliary
unit vector `p` orthogonal to `v` with `u s + p ≠ 0` for every `s`
(`TauCeti.exists_forall_add_ne_zero`), which exists because the cone `(s, r) ↦ -r • u s` is the
image of a plane and so misses a point of the orthogonal complement.

More generally, every linear isometry of determinant `1` of a finite-dimensional real inner product
space is the time-one map of an analytic path of linear isometries starting at the identity
(`LinearIsometryEquiv.exists_contDiff_path_of_det_eq_one`). By the Cartan–Dieudonné theorem
(`LinearIsometryEquiv.reflections_generate_dim`) such an isometry is a product of hyperplane
reflections, an even number of them nontrivial, since each hyperplane reflection has determinant
`-1` (`TauCeti.linearEquiv_det_reflection_orthogonal_singleton`). The product of the reflections in
the hyperplanes orthogonal to unit vectors `a` and `b` is joined to the identity by moving the
normal of the reflection applied second from `a` to `b` along the segment between them, which
avoids `0` unless `b = -a`; the remaining reflections are absorbed by conjugation.

A bounded operator exchanging a subspace `K` with its orthogonal complement anticommutes with the
reflection in `K` (`Submodule.reflection_mul_eq_neg_mul_of_maps_orthogonal`). In finite dimension,
when `K` has half the dimension of `E`, a linear map `A` with `A² = -1` mapping `K` into `Kᗮ`
already maps `Kᗮ` into `K`, so `reflection K (A v) = -A (reflection K v)`
(`Submodule.reflection_apply_eq_neg_apply_reflection`). For a complex structure compatible with the
inner product this says that a Lagrangian subspace, such as `ℝⁿ ⊆ ℂⁿ` for multiplication by `i`,
has a reflection anticommuting with it; total reality, `A K ∩ K = 0`, alone does not suffice. This
is the form in which elliptic estimates up to a totally real boundary condition, which reflect a
solution across the boundary, take the boundary condition. The reflections in two disjoint such
subspaces agree only at `0` (`Submodule.eq_zero_of_reflection_eq_of_disjoint`).
-/

public section

noncomputable section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The reflection across `K`, as a bounded operator, is `2 P_K - 1`. -/
theorem coe_reflection (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    (K.reflection : E →L[𝕜] E) = 2 • K.starProjection - 1 := by
  ext x
  simp [reflection_apply]

/-- The sum of a vector and its reflection across `K` lies in `K`. -/
theorem add_reflection_mem (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    x + K.reflection x ∈ K :=
  (K.reflection_eq_self_iff _).1 (by rw [map_add, K.reflection_reflection, add_comm])

/-- A linear isometry equivalence fixing `K` pointwise commutes with reflection across `K`. -/
theorem reflection_apply_of_eqOn (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    {e : E ≃ₗᵢ[𝕜] E} (he : Set.EqOn e id K) (x : E) :
    K.reflection (e x) = e (K.reflection x) := by
  have hK : K.map (e.toLinearEquiv : E →ₗ[𝕜] E) = K :=
    SetLike.coe_injective (by simpa using he.image_eq_self)
  simpa [hK] using reflection_map_apply e K (e x)

/-- A linear isometry equivalence fixing `K` pointwise commutes with reflection across `Kᗮ`. -/
theorem reflection_orthogonal_apply_of_eqOn (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    {e : E ≃ₗᵢ[𝕜] E} (he : Set.EqOn e id K) (x : E) :
    Kᗮ.reflection (e x) = e (Kᗮ.reflection x) := by
  rw [reflection_orthogonal_apply, reflection_apply_of_eqOn K he,
    reflection_orthogonal_apply, map_neg]

/-- Reflection across `Kᗮ` negates the inner product with any vector in `K`. -/
theorem inner_reflection_orthogonal_of_mem (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (x : E) {v : E} (hv : v ∈ K) :
    inner 𝕜 (Kᗮ.reflection x) v = -inner 𝕜 x v := by
  conv_lhs => rw [← neg_neg v,
    ← reflection_mem_subspace_orthogonal_precomplement_eq_neg hv, inner_neg_right,
    LinearIsometryEquiv.inner_map_map]

/-- Reflecting the second point gives the same distance as reflecting the first. -/
theorem norm_sub_reflection (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x y : E) :
    ‖y - K.reflection x‖ = ‖K.reflection y - x‖ := by
  rw [← K.reflection.norm_map, map_sub, reflection_reflection]

/-- The reflection in the hyperplane orthogonal to `v - w` sends `v` to `w` when `v` and `w` have
the same norm and a real inner product. This generalizes Mathlib's `Submodule.reflection_sub` from
real inner product spaces to inner product spaces over `ℝ` or `ℂ`. -/
theorem reflection_sub_of_inner_comm {v w : E} (h : ‖v‖ = ‖w‖)
    (hvw : inner 𝕜 v w = inner 𝕜 w v) : (𝕜 ∙ (v - w))ᗮ.reflection v = w := by
  set R : E ≃ₗᵢ[𝕜] E := (𝕜 ∙ (v - w))ᗮ.reflection
  suffices R v + R v = w + w by
    apply smul_right_injective E (by simp : (2 : 𝕜) ≠ 0)
    simpa [two_smul] using this
  have h₁ : R (v - w) = -(v - w) := reflection_orthogonalComplement_singleton_eq_neg _
  have h₂ : R (v + w) = v + w := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right]
    simp [inner_add_right, inner_sub_left, inner_self_eq_norm_sq_to_K, h, hvw]
  convert! congr($h₂ + $h₁) using 1
  · simp
  · abel

/-- Reflecting `x` across `K` changes its squared distance to `y` by four times the real part of
the inner product of the `Kᗮ`-component of `x` with `y`, so the reflection brings `x` nearer to `y`
exactly when that real part is negative. -/
theorem norm_reflection_sub_sq (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x y : E) :
    ‖K.reflection x - y‖ ^ 2 =
      ‖x - y‖ ^ 2 + 4 * RCLike.re (inner 𝕜 (Kᗮ.starProjection x) y) := by
  have hx : K.reflection x = x - (Kᗮ.starProjection x + Kᗮ.starProjection x) := by
    rw [reflection_apply, starProjection_orthogonal_val]
    module
  -- The reflection preserves the norm of `x`, so only the cross term `re ⟪·, y⟫` changes.
  rw [norm_sub_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), K.reflection.norm_map, hx]
  simp only [inner_sub_left, inner_add_left, map_sub, map_add]
  ring

end Submodule

namespace LinearMap

open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear map preserving the inner product whose fixed vectors form a hyperplane admitting an
orthogonal projection is the orthogonal reflection in that hyperplane. -/
theorem reflection_fixedSubmodule_apply {f : F →ₗ[ℝ] F} [f.fixedSubmodule.HasOrthogonalProjection]
    (hf : ∀ v w, ⟪f v, f w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hfix : Module.finrank ℝ (F ⧸ f.fixedSubmodule) = 1) (x : F) :
    f.fixedSubmodule.reflection x = f x := by
  set H := f.fixedSubmodule
  have hrank : Module.finrank ℝ Hᗮ = 1 := H.finrank_orthogonal_eq_finrank_quotient.trans hfix
  -- `f` preserves the line `Hᗮ` and the length of its vectors, and fixes none of them but `0`.
  have hneg : ∀ q ∈ Hᗮ, f q = -q := by
    intro q hq
    have hfq : f q ∈ Hᗮ := fun h hh ↦
      calc ⟪h, f q⟫_ℝ = ⟪f h, f q⟫_ℝ := by rw [mem_fixedSubmodule_iff.1 hh]
        _ = 0 := (hf h q).trans (hq h hh)
    by_cases hq0 : q = 0
    · simp [hq0]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hrank (x := (⟨q, hq⟩ : Hᗮ))
      (by simpa using hq0) ⟨f q, hfq⟩
    have hc' : f q = c • q := by simpa using congrArg Subtype.val hc.symm
    have hcc : c * c = 1 := by
      have h := hf q q
      rw [hc', real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
      exact mul_right_cancel₀ (by simpa using hq0) (h.trans (one_mul _).symm)
    rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
    · have hqH : q ∈ H := mem_fixedSubmodule_iff.2 (by rw [hc', one_smul])
      simpa [H.inf_orthogonal_eq_bot, hq0] using Submodule.mem_inf.2 ⟨hqH, hq⟩
    · rw [hc', neg_one_smul]
  have hx := H.starProjection_add_starProjection_orthogonal x
  conv_rhs => rw [← hx]
  rw [map_add, mem_fixedSubmodule_iff.1 (H.starProjection_apply_mem x),
    hneg _ (Hᗮ.starProjection_apply_mem x), Submodule.reflection_apply]
  linear_combination (norm := module) hx

end LinearMap

namespace EuclideanSpace

/-- The reflection of Euclidean space in the coordinate axis spanned by the basis vector `eᵢ`
keeps the `i`-th coordinate and negates all the others. -/
@[simp]
theorem reflection_singleton_single_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (i : ι) (w : EuclideanSpace 𝕜 ι) (j : ι) :
    (𝕜 ∙ EuclideanSpace.single i (1 : 𝕜)).reflection w j = if j = i then w j else -w j := by
  rw [Submodule.reflection_singleton_apply]
  by_cases h : j = i
  · subst h
    simp [EuclideanSpace.inner_single_left]
    ring
  · simp [EuclideanSpace.inner_single_left, h]

/-- The reflection of Euclidean space in the coordinate hyperplane orthogonal to the basis vector
`eᵢ` negates the `i`-th coordinate and keeps all the others. -/
@[simp]
theorem reflection_orthogonal_singleton_single_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (i : ι) (w : EuclideanSpace 𝕜 ι) (j : ι) :
    (𝕜 ∙ EuclideanSpace.single i (1 : 𝕜))ᗮ.reflection w j = if j = i then -w j else w j := by
  rw [Submodule.reflection_orthogonal_apply, PiLp.neg_apply, reflection_singleton_single_apply]
  split_ifs <;> simp

end EuclideanSpace

namespace TauCeti

open InnerProductSpace

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Reflection through the hyperplane perpendicular to a unit normal `v` has this explicit
formula. -/
theorem reflection_orthogonal_singleton_apply {v : E} (hv : ‖v‖ = 1) (x : E) :
    (𝕜 ∙ v)ᗮ.reflection x = x - (2 * ⟪v, x⟫_𝕜) • v := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hv]
  simp only [RCLike.ofReal_one, one_pow, div_one, neg_sub, two_smul, two_mul, add_smul]

/-- Reflection negates the component in the normal direction. -/
@[simp] theorem inner_reflection_orthogonal_singleton {v : E} (x : E) :
    ⟪v, (𝕜 ∙ v)ᗮ.reflection x⟫_𝕜 = -⟪v, x⟫_𝕜 := by
  rw [← LinearIsometryEquiv.inner_map_map (𝕜 ∙ v)ᗮ.reflection,
    Submodule.reflection_reflection,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left]

/-- A point is fixed by the reflection in the hyperplane perpendicular to `v` exactly when it lies
on that hyperplane. -/
theorem reflection_orthogonal_singleton_eq_self_iff {v x : E} :
    (𝕜 ∙ v)ᗮ.reflection x = x ↔ ⟪v, x⟫_𝕜 = 0 := by
  rw [Submodule.reflection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- At the boundary, the pole and its image are equidistant from the variable point. -/
theorem norm_sub_reflection_orthogonal_singleton_eq_of_inner_eq_zero {v : E}
    (x : E) {y : E} (hy : ⟪v, y⟫_𝕜 = 0) :
    ‖y - (𝕜 ∙ v)ᗮ.reflection x‖ = ‖y - x‖ := by
  rw [Submodule.norm_sub_reflection, reflection_orthogonal_singleton_eq_self_iff.2 hy]

/-- A point whose normal component differs from the negated component of `x` is not its
reflection. -/
theorem ne_reflection_orthogonal_singleton_of_inner_ne_neg {v x y : E}
    (hinner : ⟪v, y⟫_𝕜 ≠ -⟪v, x⟫_𝕜) :
    y ≠ (𝕜 ∙ v)ᗮ.reflection x := by
  rintro rfl
  exact hinner (inner_reflection_orthogonal_singleton x)

/-- Reflection in the hyperplane orthogonal to a nonzero vector has determinant `-1`. -/
theorem linearEquiv_det_reflection_orthogonal_singleton [FiniteDimensional 𝕜 E] {v : E}
    (hv : v ≠ 0) : (LinearEquiv.det (𝕜 ∙ v)ᗮ.reflection.toLinearEquiv : 𝕜) = -1 := by
  rw [Submodule.linearEquiv_det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv]
  simp

/-- In dimension at least two, every vector `v` is sent to `-v` by a linear isometry of
determinant `1`. For nonzero `v`, take the product of the reflections in the hyperplanes
orthogonal to `v` and to a nonzero vector orthogonal to `v`. -/
theorem exists_det_eq_one_apply_eq_neg (hE : 2 ≤ Module.finrank 𝕜 E) (v : E) :
    ∃ r : E ≃ₗᵢ[𝕜] E, (LinearEquiv.det r.toLinearEquiv : 𝕜) = 1 ∧ r v = -v := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (by omega)
  by_cases hv : v = 0
  · exact ⟨LinearIsometryEquiv.refl 𝕜 E, by simp, by simp [hv]⟩
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_mem_orthogonal_singleton hE v
  refine ⟨(𝕜 ∙ v)ᗮ.reflection.trans (𝕜 ∙ w)ᗮ.reflection, ?_, ?_⟩
  · rw [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.det_trans, Units.val_mul,
      linearEquiv_det_reflection_orthogonal_singleton hw0,
      linearEquiv_det_reflection_orthogonal_singleton hv]
    norm_num
  · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
      map_neg, reflection_orthogonal_singleton_eq_self_iff.2
        (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw)]

/-- In dimension at least two, every vector `v` is fixed by a linear isometry of determinant
`-1`: the reflection in the hyperplane orthogonal to a nonzero vector orthogonal to `v`. -/
theorem exists_det_eq_neg_one_apply_eq_self (hE : 2 ≤ Module.finrank 𝕜 E) (v : E) :
    ∃ r : E ≃ₗᵢ[𝕜] E, (LinearEquiv.det r.toLinearEquiv : 𝕜) = -1 ∧ r v = v := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_mem_orthogonal_singleton hE v
  exact ⟨(𝕜 ∙ w)ᗮ.reflection, linearEquiv_det_reflection_orthogonal_singleton hw0,
    reflection_orthogonal_singleton_eq_self_iff.2
      (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hw)⟩

variable (𝕜 E) in
/-- A nontrivial finite-dimensional inner product space has a linear isometry of determinant `-1`:
the reflection in the hyperplane orthogonal to a nonzero vector. -/
theorem exists_det_eq_neg_one [Nontrivial E] [FiniteDimensional 𝕜 E] :
    ∃ r : E ≃ₗᵢ[𝕜] E, (LinearEquiv.det r.toLinearEquiv : 𝕜) = -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨(𝕜 ∙ v)ᗮ.reflection, linearEquiv_det_reflection_orthogonal_singleton hv⟩

variable (𝕜) in
/-- In an inner product space over `ℝ` or `ℂ`, two vectors of equal norm are related by a linear
isometry equivalence. -/
theorem exists_linearIsometryEquiv_apply_eq_of_norm_eq {v w : E} (hnorm : ‖v‖ = ‖w‖) :
    ∃ e : E ≃ₗᵢ[𝕜] E, e v = w := by
  -- Choose a unit scalar `α` making the inner product of `α • v` with `w` real.
  obtain ⟨α, hα⟩ : ∃ α : unitary 𝕜,
      starRingEnd 𝕜 (α : 𝕜) * ⟪v, w⟫_𝕜 = (α : 𝕜) * starRingEnd 𝕜 ⟪v, w⟫_𝕜 := by
    by_cases ha : ⟪v, w⟫_𝕜 = 0
    · exact ⟨1, by simp [ha]⟩
    have hn : (‖⟪v, w⟫_𝕜‖ : 𝕜) ≠ 0 := by simpa using ha
    have hu : star (⟪v, w⟫_𝕜 / ‖⟪v, w⟫_𝕜‖) * (⟪v, w⟫_𝕜 / ‖⟪v, w⟫_𝕜‖) = 1 := by
      rw [RCLike.star_def, map_div₀, RCLike.conj_ofReal, div_mul_div_comm, RCLike.conj_mul]
      field_simp
    refine ⟨⟨_, Unitary.mem_iff_star_mul_self.2 hu⟩, ?_⟩
    simp only [map_div₀, RCLike.conj_ofReal]
    ring
  refine ⟨α • (𝕜 ∙ ((α : 𝕜) • v - w))ᗮ.reflection, ?_⟩
  rw [LinearIsometryEquiv.smul_apply, ← map_smul]
  refine Submodule.reflection_sub_of_inner_comm
    (by rw [norm_smul, CStarRing.norm_coe_unitary, one_mul, hnorm]) ?_
  rw [inner_smul_left, inner_smul_right, hα, ← inner_conj_symm w v]

/-- Equal-norm vectors with the same inner product against `x` are related by an ambient
linear isometry fixing `x`. -/
theorem exists_linearIsometryEquiv_apply_eq_self_and_apply_eq (x v w : E)
    (hnorm : ‖v‖ = ‖w‖) (hinner : ⟪x, v⟫_𝕜 = ⟪x, w⟫_𝕜) :
    ∃ e : E ≃ₗᵢ[𝕜] E, e x = x ∧ e v = w := by
  set K := 𝕜 ∙ x
  have hproj : K.orthogonalProjectionOnto v = K.orthogonalProjectionOnto w :=
    Subtype.ext (by simp [K, Submodule.starProjection_singleton, hinner])
  set v' := Kᗮ.orthogonalProjectionOnto v
  set w' := Kᗮ.orthogonalProjectionOnto w
  have hnorm' : ‖v'‖ = ‖w'‖ := by
    have hv := K.norm_sq_eq_add_norm_sq_projection v
    have hw := K.norm_sq_eq_add_norm_sq_projection w
    rw [hnorm, hproj] at hv
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  obtain ⟨e₀, he₀⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜 hnorm'
  refine ⟨K.orthogonalDecomposition.trans
    (((LinearIsometryEquiv.refl 𝕜 K).withLpProdCongr 2 e₀).trans
      K.orthogonalDecomposition.symm), ?_, ?_⟩
  · have hx : Kᗮ.orthogonalProjectionOnto x = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (K.le_orthogonal_orthogonal (Submodule.mem_span_singleton_self x))
    have hK : K.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self x)
    simp [hx, hK]
  · simp [hproj, he₀, v', w']

end RCLike

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Reflection through the hyperplane perpendicular to an arbitrary normal `u` has this explicit
formula; for `u = 0` both sides are `x`. -/
theorem reflection_orthogonal_singleton_apply_div_norm_sq (u x : F) :
    (ℝ ∙ u)ᗮ.reflection x = x - (2 * (⟪u, x⟫_ℝ / ‖u‖ ^ 2)) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, two_smul, neg_sub, two_mul, add_smul]

/-- The squared distance to the image pole exceeds the squared distance to the pole by
four times the product of the two signed distances to the boundary. -/
theorem norm_sub_reflection_orthogonal_singleton_sq {v : F} (hv : ‖v‖ = 1) (x y : F) :
    ‖y - (ℝ ∙ v)ᗮ.reflection x‖ ^ 2 =
      ‖y - x‖ ^ 2 + 4 * ⟪v, x⟫_ℝ * ⟪v, y⟫_ℝ := by
  rw [norm_sub_rev y, norm_sub_rev y, (ℝ ∙ v)ᗮ.norm_reflection_sub_sq]
  simp only [Submodule.orthogonal_orthogonal, Submodule.starProjection_singleton, hv,
    real_inner_smul_left, RCLike.ofReal_real_eq_id, RCLike.re_to_real, id_eq, one_pow, div_one]
  ring

/-- For a point `y` of the hyperplane perpendicular to a unit vector `v`, the squared distance
from `y` to `x` splits into the squared distance from `y` to the foot `x - ⟪v, x⟫ v` of `x` and
the squared height of `x`. -/
theorem norm_sub_sq_eq_of_inner_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) (x : E) {y : E} (hy : ⟪v, y⟫_ℝ = 0) :
    ‖y - x‖ ^ 2 = ‖y - (x - ⟪v, x⟫_ℝ • v)‖ ^ 2 + ⟪v, x⟫_ℝ ^ 2 := by
  have hy' : ⟪y, v⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp only [norm_sub_sq_real, inner_sub_right, inner_smul_right, norm_smul, hv,
    mul_one, Real.norm_eq_abs, sq_abs, hy', mul_zero, sub_zero]
  rw [real_inner_comm x v]
  ring

/-- For a linear isometry `ι : ℂ → F`, the reflection in the hyperplane perpendicular to `ι i`
acts on the plane `ι ℂ` by complex conjugation. -/
theorem _root_.LinearIsometry.reflection_orthogonal_singleton_map_I (ι : ℂ →ₗᵢ[ℝ] F) (w : ℂ) :
    (ℝ ∙ ι Complex.I)ᗮ.reflection (ι w) = ι ((starRingEnd ℂ) w) := by
  rw [reflection_orthogonal_singleton_apply (by simp), ι.inner_map_map, ← ι.map_smul, ← map_sub]
  congr 1
  apply Complex.ext <;> simp [Complex.inner]
  ring

/-- **A plane isometry intertwining conjugation with a reflection.** In dimension at least three,
if `v ≠ 0` is orthogonal to `u`, some linear isometry `j : ℂ → F` with values in `u^⊥` satisfies
`ρ ∘ j = j ∘ conj` for the reflection `ρ` across `v^⊥`: it sends `1` to a unit vector orthogonal to
`u` and `v`, and `i` to `v / ‖v‖`. -/
theorem exists_linearIsometry_reflection_apply_eq_and_inner_eq_zero
    (hF : 3 ≤ Module.finrank ℝ F) {u v : F} (hv : v ≠ 0) (huv : ⟪v, u⟫_ℝ = 0) :
    ∃ j : ℂ →ₗᵢ[ℝ] F,
      (∀ z, (ℝ ∙ v)ᗮ.reflection (j z) = j (starRingEnd ℂ z)) ∧ ∀ z, ⟪j z, u⟫_ℝ = 0 := by
  -- A nonzero vector `w₀` orthogonal to `u` and `v`.
  obtain ⟨w₀, hw₀, hw₀0⟩ := exists_ne_zero_mem_orthogonal_pair hF u v
  have hw₀u : ⟪u, w₀⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hw₀
  have hw₀v : ⟪v, w₀⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hw₀
  -- The images `w` of `1` and `v'` of `i` form an orthonormal pair.
  set w := ‖w₀‖⁻¹ • w₀
  set v' := ‖v‖⁻¹ • v
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; simp [w, inner_smul_right, hw₀u]
  have hv'u : ⟪v', u⟫_ℝ = 0 := by simp [v', inner_smul_left, huv]
  have hwv' : ⟪w, v'⟫_ℝ = 0 := by
    simp [w, v', inner_smul_left, inner_smul_right, real_inner_comm, hw₀v]
  have hon : Orthonormal ℝ ![w, v'] := by
    refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
    · fin_cases i
      exacts [norm_smul_inv_norm hw₀0, norm_smul_inv_norm hv]
    · fin_cases i <;> fin_cases k <;> simp_all [real_inner_comm v' w]
  -- `ρ` is the reflection across `(j i)^⊥`, as `j i = v'` spans the line `ℝ ∙ v`.
  have hspan : ℝ ∙ v' = ℝ ∙ v := Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hv))) v
  let j : ℂ →ₗᵢ[ℝ] F :=
    (Complex.reLm.smulRight w + Complex.imLm.smulRight v').isometryOfOrthonormal
      (v := Complex.orthonormalBasisOneI.toBasis) (by simp)
      (by convert hon; ext i; fin_cases i <;> simp)
  have hjI : j Complex.I = v' := by simp [j]
  refine ⟨j, fun z ↦ ?_, fun z ↦ ?_⟩
  · simpa only [hjI, hspan] using j.reflection_orthogonal_singleton_map_I z
  · simp [j, inner_add_left, inner_smul_left, hwu, hv'u]

/-- Both points in the positive half-space are closer to each other than to the image pole. -/
theorem norm_sub_lt_norm_sub_reflection_orthogonal_singleton {v x y : F}
    (hx : 0 < ⟪v, x⟫_ℝ) (hy : 0 < ⟪v, y⟫_ℝ) :
    ‖y - x‖ < ‖y - (ℝ ∙ v)ᗮ.reflection x‖ := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hx
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set w : F := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn.ne']
  have hspan : ℝ ∙ w = ℝ ∙ v := Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2
    (inv_ne_zero hn.ne')) v
  have hsq := norm_sub_reflection_orthogonal_singleton_sq hw x y
  have hrefl : (ℝ ∙ w)ᗮ.reflection x = (ℝ ∙ v)ᗮ.reflection x := by
    congr! 2
    rw [hspan]
  rw [hrefl] at hsq
  have hxw : 0 < ⟪w, x⟫_ℝ := by simpa [w, inner_smul_left] using mul_pos (inv_pos.2 hn) hx
  have hyw : 0 < ⟪w, y⟫_ℝ := by simpa [w, inner_smul_left] using mul_pos (inv_pos.2 hn) hy
  nlinarith [norm_nonneg (y - x), norm_nonneg (y - (ℝ ∙ v)ᗮ.reflection x),
    mul_pos hxw hyw]

/-- If `x` and `y` both lie in the closed half-space `⟪v, ·⟫ ≥ 0`, then `y` is at least as close
to `x` as to the reflection of `x` in the hyperplane `⟪v, ·⟫ = 0`. -/
theorem norm_sub_le_norm_sub_reflection_orthogonal_singleton {v x y : F}
    (hx : 0 ≤ ⟪v, x⟫_ℝ) (hy : 0 ≤ ⟪v, y⟫_ℝ) :
    ‖y - x‖ ≤ ‖y - (ℝ ∙ v)ᗮ.reflection x‖ := by
  rcases hx.eq_or_lt with hx | hx
  · rw [reflection_orthogonal_singleton_eq_self_iff.2 hx.symm]
  rcases hy.eq_or_lt with hy | hy
  · rw [norm_sub_reflection_orthogonal_singleton_eq_of_inner_eq_zero x hy.symm]
  · exact (norm_sub_lt_norm_sub_reflection_orthogonal_singleton hx hy).le

/-- A nontrivial finite-dimensional real inner product space has a linear isometry whose
underlying continuous linear map has negative determinant, the form taken by the
orientation-reversal lemmas for linear automorphisms. -/
theorem exists_det_neg [Nontrivial F] [FiniteDimensional ℝ F] :
    ∃ r : F ≃ₗᵢ[ℝ] F, LinearMap.det (r.toContinuousLinearEquiv : F →ₗ[ℝ] F) < 0 := by
  obtain ⟨r, hr⟩ := exists_det_eq_neg_one ℝ F
  refine ⟨r, ?_⟩
  rw [← LinearEquiv.coe_det]
  exact hr.trans_lt (by norm_num)

end TauCeti

end

noncomputable section

namespace LinearIsometry

open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ι : ℂ →ₗᵢ[ℝ] E)

/-- Reflection across the orthogonal complement of the range negates every vector in the
isometrically embedded complex plane. -/
@[simp]
theorem reflection_orthogonal_range_apply (w : ℂ) : ι.rangeᗮ.reflection (ι w) = -ι w :=
  Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg
    (K := ι.range) (LinearMap.mem_range_self _ w)

/-- The path of normals in the distinguished plane used to factor a half-turn as two
hyperplane reflections. -/
private def turningNormal (t : ℝ) : E := ι (Circle.exp (Real.pi / 2 * t) : ℂ)

private theorem norm_turningNormal (t : ℝ) : ‖turningNormal ι t‖ = 1 := by
  rw [turningNormal, ι.norm_map]
  exact Circle.norm_coe _

private theorem turningNormal_zero : turningNormal ι 0 = ι 1 := by
  simp [turningNormal]

private theorem turningNormal_one : turningNormal ι 1 = ι Complex.I := by
  simp only [turningNormal, mul_one, Circle.coe_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- The two-reflection rotation of the ambient space. This is the usual factorization of a rotation
as two hyperplane reflections, with one normal moving along a quarter of the unit circle. -/
private def turningIsometry (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ ι 1)ᗮ.reflection.trans (ℝ ∙ turningNormal ι t)ᗮ.reflection

private theorem turningIsometry_zero (x : E) : turningIsometry ι 0 x = x := by
  simp [turningIsometry, turningNormal_zero]

private theorem turningIsometry_one (x : E) :
    turningIsometry ι 1 x = (LinearMap.range ι.toLinearMap)ᗮ.reflection x := by
  let K := LinearMap.range ι.toLinearMap
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  obtain ⟨w, rfl⟩ := hy
  have hz1 : ⟪ι 1, z⟫ = 0 :=
    ((K.mem_orthogonal z).mp hz) _ (LinearMap.mem_range_self _ _)
  have hzi : ⟪ι Complex.I, z⟫ = 0 :=
    ((K.mem_orthogonal z).mp hz) _ (LinearMap.mem_range_self _ _)
  have hw : ι w = w.re • ι 1 + w.im • ι Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul]
  have h1i : ⟪ι 1, ι Complex.I⟫ = 0 := by simp [ι.inner_map_map, Complex.inner]
  have hi1 : ⟪ι Complex.I, ι 1⟫ = 0 := by rw [real_inner_comm, h1i]
  simp only [turningIsometry, LinearIsometryEquiv.trans_apply, turningNormal_one,
    LinearIsometry.coe_toLinearMap]
  rw [map_add, map_add, map_add,
    TauCeti.reflection_orthogonal_singleton_eq_self_iff.2 hz1,
    TauCeti.reflection_orthogonal_singleton_eq_self_iff.2 hzi,
    Submodule.reflection_mem_subspace_eq_self hz, ι.reflection_orthogonal_range_apply, hw]
  simp only [map_add, map_smul, map_neg, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
    TauCeti.reflection_orthogonal_singleton_eq_self_iff.2 h1i,
    TauCeti.reflection_orthogonal_singleton_eq_self_iff.2 hi1]
  module

private theorem contDiff_turningIsometry :
    ContDiff ℝ ∞ (fun p : ℝ × E => turningIsometry ι p.1 p.2) := by
  have hu : ContDiff ℝ ∞ (fun p : ℝ × E => turningNormal ι p.1) := by
    exact ι.contDiff.comp
      ((Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)))
  have hv : ContDiff ℝ ∞ (fun p : ℝ × E => (ℝ ∙ ι 1)ᗮ.reflection p.2) :=
    (ℝ ∙ ι 1)ᗮ.reflection.contDiff.comp contDiff_snd
  have hformula (p : ℝ × E) : turningIsometry ι p.1 p.2 =
      (ℝ ∙ ι 1)ᗮ.reflection p.2 -
        (2 * ⟪turningNormal ι p.1, (ℝ ∙ ι 1)ᗮ.reflection p.2⟫) •
          turningNormal ι p.1 := by
    exact TauCeti.reflection_orthogonal_singleton_apply (norm_turningNormal ι p.1) _
  simp_rw [hformula]
  exact hv.sub ((contDiff_const.mul (hu.inner ℝ hv)).smul hu)

/-- A half-turn in an isometrically embedded complex plane is connected to the identity by a
smooth family of linear isometries. The parameter runs over all real numbers; times zero and
one give the identity and reflection across the orthogonal complement of the plane. -/
theorem exists_contDiff_path_reflection_orthogonal_range :
    ∃ R : ℝ → E ≃ₗᵢ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => R p.1 p.2) ∧
      (∀ x, R 0 x = x) ∧ ∀ x, R 1 x = ι.rangeᗮ.reflection x :=
  ⟨turningIsometry ι, contDiff_turningIsometry ι, turningIsometry_zero ι,
    turningIsometry_one ι⟩

end LinearIsometry

namespace TauCeti

open scoped RealInnerProductSpace ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Reflecting in the hyperplane orthogonal to `a + b`, for vectors `a` and `b` of the same norm,
sends `-a` to `b`. This is `Submodule.reflection_sub` for `-a` and `b`. -/
theorem reflection_orthogonal_singleton_add_apply_neg {a b : F} (h : ‖a‖ = ‖b‖) :
    (ℝ ∙ (a + b))ᗮ.reflection (-a) = b := by
  have hspan : (ℝ ∙ (-a - b)) = ℝ ∙ (a + b) := by
    rw [← neg_add', ← Set.neg_singleton, Submodule.span_neg]
  have h' := Submodule.reflection_sub (v := -a) (w := b) (by rw [norm_neg, h])
  simpa only [hspan] using h'

/-- Reflection in the hyperplane orthogonal to a nonvanishing `C^k` normal `c p`, applied to a
`C^k` vector `y p`, depends `C^k` on the parameter `p`. -/
theorem contDiff_reflection_orthogonal_singleton_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {k : ℕ∞ω} {c y : X → F} (hc : ContDiff ℝ k c) (hy : ContDiff ℝ k y)
    (hc₀ : ∀ p, c p ≠ 0) :
    ContDiff ℝ k fun p => (ℝ ∙ c p)ᗮ.reflection (y p) := by
  have h : (fun p => (ℝ ∙ c p)ᗮ.reflection (y p)) = fun p =>
      y p - (2 * (⟪c p, y p⟫ / ‖c p‖ ^ 2)) • c p :=
    funext fun p => reflection_orthogonal_singleton_apply_div_norm_sq _ _
  rw [h]
  exact hy.sub ((contDiff_const.mul ((hc.inner ℝ hy).div ((contDiff_norm_sq ℝ).comp hc)
    fun p => pow_ne_zero 2 (norm_ne_zero_iff.2 (hc₀ p)))).smul hc)

/-- Reflection in the hyperplane orthogonal to a normal `c x`, applied to a vector `y x`, depends
continuously on a parameter `x` wherever the normal does not vanish. -/
theorem _root_.ContinuousOn.reflection_orthogonal_singleton_apply {X : Type*} [TopologicalSpace X]
    {s : Set X} {c y : X → F} (hc : ContinuousOn c s) (hy : ContinuousOn y s)
    (hc₀ : ∀ x ∈ s, c x ≠ 0) : ContinuousOn (fun x => (ℝ ∙ c x)ᗮ.reflection (y x)) s := by
  simp only [reflection_orthogonal_singleton_apply_div_norm_sq]
  exact hy.sub ((continuousOn_const.mul ((hc.inner hy).div (hc.norm.pow 2)
    fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 (hc₀ x hx)))).smul hc)

/-- Reflecting in the hyperplane orthogonal to `a` and then in the hyperplane orthogonal to a
nonvanishing `C^k` normal `c t` is `C^k` jointly in the time and the vector. -/
private theorem contDiff_reflection_trans_reflection {k : ℕ∞ω} {a : F} {c : ℝ → F}
    (hc : ContDiff ℝ k c) (hc₀ : ∀ t, c t ≠ 0) :
    ContDiff ℝ k fun p : ℝ × F => ((ℝ ∙ a)ᗮ.reflection.trans (ℝ ∙ c p.1)ᗮ.reflection) p.2 :=
  contDiff_reflection_orthogonal_singleton_apply (hc.comp contDiff_fst)
    ((ℝ ∙ a)ᗮ.reflection.toContinuousLinearEquiv.contDiff.comp contDiff_snd) fun p => hc₀ p.1

/-- **The rotation carrying `a` to `b`**: the reflection in the hyperplane orthogonal to `a`,
followed by the reflection in the hyperplane orthogonal to `a + b`. When `a` and `b` have the same
norm it sends `a` to `b` (`TauCeti.pairRotation_apply_self`), and it fixes every vector
orthogonal to both (`TauCeti.pairRotation_apply_of_inner_eq_zero`). It depends continuously on `b`
away from `b = -a` (`ContinuousOn.pairRotation_apply`), where the second hyperplane degenerates. -/
def pairRotation (a b : F) : F ≃ₗᵢ[ℝ] F :=
  (ℝ ∙ a)ᗮ.reflection.trans (ℝ ∙ (a + b))ᗮ.reflection

theorem pairRotation_apply (a b x : F) :
    pairRotation a b x = (ℝ ∙ (a + b))ᗮ.reflection ((ℝ ∙ a)ᗮ.reflection x) :=
  (rfl)

/-- The rotation carrying `a` to `b` is the product of its two reflections, the reflection in
the hyperplane orthogonal to `a` acting first. -/
theorem pairRotation_eq_mul (a b : F) :
    pairRotation a b = (ℝ ∙ (a + b))ᗮ.reflection * (ℝ ∙ a)ᗮ.reflection :=
  (LinearIsometryEquiv.mul_def _ _).symm

theorem pairRotation_symm_apply (a b x : F) :
    (pairRotation a b).symm x = (ℝ ∙ a)ᗮ.reflection ((ℝ ∙ (a + b))ᗮ.reflection x) :=
  (rfl)

/-- The rotation carrying `a` to a vector `b` of the same norm sends `a` to `b`. -/
theorem pairRotation_apply_self {a b : F} (h : ‖a‖ = ‖b‖) : pairRotation a b a = b := by
  rw [pairRotation_apply, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  exact reflection_orthogonal_singleton_add_apply_neg h

/-- The rotation carrying `a` to `b` fixes every vector orthogonal to both `a` and `b`. -/
theorem pairRotation_apply_of_inner_eq_zero {a b x : F} (hax : ⟪a, x⟫ = 0) (hbx : ⟪b, x⟫ = 0) :
    pairRotation a b x = x := by
  rw [pairRotation_apply, reflection_orthogonal_singleton_eq_self_iff.2 hax,
    reflection_orthogonal_singleton_eq_self_iff.2 (by rw [inner_add_left, hax, hbx,
      add_zero])]

/-- The rotation carrying `a` to itself is the identity. -/
@[simp]
theorem pairRotation_self (a : F) : pairRotation a a = LinearIsometryEquiv.refl ℝ F := by
  have hspan : (ℝ ∙ (a + a)) = ℝ ∙ a := by
    rw [← two_smul ℝ a, Submodule.span_singleton_smul_eq (isUnit_of_invertible (2 : ℝ))]
  simp only [pairRotation, hspan, Submodule.reflection_trans_reflection]

/-- **Linear isometries of determinant `1` act transitively on spheres.** Unless `F` has
dimension one, a linear isometry of determinant `1` carries any vector `x` to any vector `y` of
the same norm. This includes infinite-dimensional spaces, where every linear endomorphism has
determinant `1`. In dimension one the statement fails: `1` and `-1` have the same norm, but the
only linear isometry of determinant `1` is the identity. -/
theorem exists_det_eq_one_apply_eq (hF : Module.finrank ℝ F ≠ 1) {x y : F} (h : ‖x‖ = ‖y‖) :
    ∃ r : F ≃ₗᵢ[ℝ] F, (LinearEquiv.det r.toLinearEquiv : ℝ) = 1 ∧ r x = y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨LinearIsometryEquiv.refl ℝ F, by simp, rfl⟩
  rcases Nat.lt_or_ge (Module.finrank ℝ F) 2 with hF₂ | hF₂
  · refine ⟨(ℝ ∙ (x - y))ᗮ.reflection, ?_, Submodule.reflection_sub h⟩
    rw [LinearEquiv.coe_det, LinearMap.det_eq_one_of_finrank_eq_zero (by omega)]
  rcases eq_or_ne y (-x) with rfl | hxy'
  · exact exists_det_eq_one_apply_eq_neg hF₂ x
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hxy (norm_eq_zero.1 (h.symm.trans norm_zero)).symm
  have hxy₀ : x + y ≠ 0 := fun h₀ => hxy' (eq_neg_of_add_eq_zero_right h₀)
  refine ⟨pairRotation x y, ?_, pairRotation_apply_self h⟩
  rw [pairRotation_eq_mul, LinearIsometryEquiv.det_toLinearEquiv_mul, Units.val_mul,
    linearEquiv_det_reflection_orthogonal_singleton hxy₀,
    linearEquiv_det_reflection_orthogonal_singleton hx]
  norm_num

/-- The rotation carrying `a` to `b x`, applied to `y x`, depends continuously on a parameter `x`
wherever `a + b x ≠ 0`. -/
theorem _root_.ContinuousOn.pairRotation_apply {X : Type*} [TopologicalSpace X] {s : Set X}
    {a : F} {b y : X → F} (hb : ContinuousOn b s) (hy : ContinuousOn y s)
    (h : ∀ x ∈ s, a + b x ≠ 0) : ContinuousOn (fun x => pairRotation a (b x) (y x)) s := by
  simp only [TauCeti.pairRotation_apply]
  exact (continuousOn_const.add hb).reflection_orthogonal_singleton_apply
    ((ℝ ∙ a)ᗮ.reflection.continuous.comp_continuousOn hy) h

/-- The inverse of the rotation carrying `a` to `b x`, applied to `y x`, depends continuously on a
parameter `x` wherever `a + b x ≠ 0`. -/
theorem _root_.ContinuousOn.pairRotation_symm_apply {X : Type*} [TopologicalSpace X] {s : Set X}
    {a : F} {b y : X → F} (hb : ContinuousOn b s) (hy : ContinuousOn y s)
    (h : ∀ x ∈ s, a + b x ≠ 0) : ContinuousOn (fun x => (pairRotation a (b x)).symm (y x)) s := by
  simp only [TauCeti.pairRotation_symm_apply]
  exact (ℝ ∙ a)ᗮ.reflection.continuous.comp_continuousOn
    ((continuousOn_const.add hb).reflection_orthogonal_singleton_apply hy h)

/-- **Rotating one unit vector to another.** Two unit vectors `a` and `b` with `a ≠ -b` are
joined by an analytic path of linear isometries, starting at the identity, whose time-one map
sends `a` to `b` and fixes every vector orthogonal to both `a` and `b`. -/
theorem exists_contDiff_path_apply_eq {a b : F} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ -b) :
    ∃ R : ℝ → F ≃ₗᵢ[ℝ] F, ContDiff ℝ ω (fun p : ℝ × F => R p.1 p.2) ∧ (∀ x, R 0 x = x) ∧
      R 1 a = b ∧ ∀ x, ⟪a, x⟫ = 0 → ⟪b, x⟫ = 0 → R 1 x = x := by
  -- The moving normal `a + t² b` never vanishes, since `‖a‖ = ‖b‖` and `a ≠ -b`.
  have hu (t : ℝ) : a + t ^ 2 • b ≠ 0 := by
    refine fun h => hab ?_
    have h₁ : a = -(t ^ 2 • b) := eq_neg_of_add_eq_zero_left h
    have hs : t ^ 2 = 1 := by
      have := congrArg norm h₁
      rwa [norm_neg, norm_smul, ha, hb, mul_one, Real.norm_of_nonneg (sq_nonneg t), eq_comm]
        at this
    rw [h₁, hs, one_smul]
  -- At time `t`, rotate `a` toward `t² b`; at time `1` this is the rotation carrying `a` to `b`.
  refine ⟨fun t => pairRotation a (t ^ 2 • b), ?_, fun x => ?_, ?_, fun x hax hbx => ?_⟩
  · exact contDiff_reflection_trans_reflection (c := fun t => a + t ^ 2 • b)
      (contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)) hu
  · simp [pairRotation_apply]
  · simpa only [one_pow, one_smul] using pairRotation_apply_self (ha.trans hb.symm)
  · simpa only [one_pow, one_smul] using pairRotation_apply_of_inner_eq_zero hax hbx

/-- A differentiable path `u`, in a space where the orthogonal complement of `v` has dimension at
least three, avoids the antipode of some unit vector `p` orthogonal to `v`: `u s + p ≠ 0` for
every `s`. This auxiliary vector supplies an intermediate direction for smoothly rotating a path
of unit vectors. -/
theorem exists_forall_add_ne_zero {v : F}
    (hF : 2 < Module.finrank ℝ (ℝ ∙ v)ᗮ) {u : ℝ → F} (hu : Differentiable ℝ u) :
    ∃ p : F, ‖p‖ = 1 ∧ ⟪p, v⟫ = 0 ∧ ∀ s, u s + p ≠ 0 := by
  set K := (ℝ ∙ v)ᗮ
  let g : ℝ × ℝ → K := fun q => q.2 • K.orthogonalProjectionOnto (-u q.1)
  have hP : Differentiable ℝ fun q : ℝ × ℝ => K.orthogonalProjectionOnto (-u q.1) :=
    K.orthogonalProjectionOnto.differentiable.comp (hu.comp differentiable_fst).neg
  have hg : Differentiable ℝ g := differentiable_snd.smul hP
  obtain ⟨q, hq⟩ := (hg.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_self]
    omega)).nonempty
  have hq0 : (q : F) ≠ 0 := by
    intro h
    exact hq ⟨(0, 0), Subtype.ext (by simp [g, h])⟩
  refine ⟨‖(q : F)‖⁻¹ • (q : F), norm_smul_inv_norm hq0, ?_, fun s hs => hq ⟨(s, ‖(q : F)‖), ?_⟩⟩
  · rw [real_inner_smul_left, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 q.property, mul_zero]
  · -- From `u s + ‖q‖⁻¹ • q = 0`, the point `q` is `‖q‖ • (-u s)`.
    have hqs : (q : F) = ‖(q : F)‖ • -u s := by
      rw [← eq_neg_of_add_eq_zero_right hs, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]
    have hmem : -u s ∈ K := by
      rw [← eq_neg_of_add_eq_zero_right hs]
      exact K.smul_mem _ q.property
    refine Subtype.ext ?_
    simp only [g, Submodule.coe_smul,
      K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨-u s, hmem⟩]
    exact hqs.symm

/-- **Rotating a path of unit vectors back to its base value.** Let `u` be a `C^k` path, `k ≠ 0`,
of unit vectors orthogonal to `v`, in a real inner product space where the orthogonal complement
of `v` has dimension at least three. Then a `C^k` family `Q` of linear isometries, each fixing
`v`, carries `u s` to `u s₀` for every `s`, and `Q s` is the identity whenever `u s = u s₀`.

`Q s` composes four hyperplane reflections: a rotation in the plane of `u s` and an auxiliary unit
vector `p` (`TauCeti.exists_forall_add_ne_zero`), sending `u s` to `p`, followed by the inverse of
the rotation sending `u s₀` to `p`. -/
theorem exists_contDiff_linearIsometryEquiv_apply_eq {k : ℕ∞ω}
    (hk : k ≠ 0) {v : F} (hF : 2 < Module.finrank ℝ (ℝ ∙ v)ᗮ) {u : ℝ → F}
    (hu : ContDiff ℝ k u) (hu₁ : ∀ s, ‖u s‖ = 1) (hv : ∀ s, ⟪u s, v⟫ = 0) (s₀ : ℝ) :
    ∃ Q : ℝ → F ≃ₗᵢ[ℝ] F, ContDiff ℝ k (fun p : ℝ × F => Q p.1 p.2) ∧ (∀ s, Q s v = v) ∧
      (∀ s, Q s (u s) = u s₀) ∧ ∀ s, u s = u s₀ → ∀ x, Q s x = x := by
  obtain ⟨p, hp₁, hpv, hup⟩ := exists_forall_add_ne_zero hF (hu.differentiable hk)
  have hu₀ (s : ℝ) : u s ≠ 0 := fun h => by simpa [h] using hu₁ s
  let ρ : F → F ≃ₗᵢ[ℝ] F := fun c => (ℝ ∙ c)ᗮ.reflection
  refine ⟨fun s => ((ρ (u s)).trans (ρ (u s + p))).trans ((ρ (u s₀ + p)).trans (ρ (u s₀))),
    ?_, fun s => ?_, fun s => ?_, fun s hs x => ?_⟩
  · have h₁ := contDiff_reflection_orthogonal_singleton_apply (hu.comp contDiff_fst) contDiff_snd
      fun q : ℝ × F => hu₀ q.1
    have h₂ := contDiff_reflection_orthogonal_singleton_apply
      ((hu.comp contDiff_fst).add contDiff_const) h₁ fun q : ℝ × F => hup q.1
    have h₃ := contDiff_reflection_orthogonal_singleton_apply contDiff_const h₂ fun _ => hup s₀
    exact contDiff_reflection_orthogonal_singleton_apply contDiff_const h₃ fun _ => hu₀ s₀
  · have hfix {c : F} (hc : ⟪c, v⟫ = 0) : ρ c v = v :=
      reflection_orthogonal_singleton_eq_self_iff.2 hc
    have hadd (s' : ℝ) : ⟪u s' + p, v⟫ = 0 := by rw [inner_add_left, hv, hpv, add_zero]
    simp only [LinearIsometryEquiv.trans_apply, hfix (hv s), hfix (hadd s), hfix (hadd s₀),
      hfix (hv s₀)]
  · simp only [LinearIsometryEquiv.trans_apply, ρ,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg,
      reflection_orthogonal_singleton_add_apply_neg ((hu₁ s).trans hp₁.symm)]
    have h₃ := reflection_orthogonal_singleton_add_apply_neg (hp₁.trans (hu₁ s₀).symm)
    rw [add_comm p, map_neg] at h₃
    rw [neg_eq_iff_eq_neg.1 h₃, map_neg,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg]
  · simp only [LinearIsometryEquiv.trans_apply, hs, ρ, Submodule.reflection_reflection]

end TauCeti

namespace LinearIsometryEquiv

open scoped RealInnerProductSpace ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `e` is the time-one map of an analytic path of linear isometries starting at the identity. -/
private def IsJoinedToOne (e : F ≃ₗᵢ[ℝ] F) : Prop :=
  ∃ R : ℝ → F ≃ₗᵢ[ℝ] F, ContDiff ℝ ω (fun p : ℝ × F => R p.1 p.2) ∧ (∀ x, R 0 x = x) ∧
    ∀ x, R 1 x = e x

/-- The identity is joined to itself by the constant path. -/
private theorem isJoinedToOne_one : IsJoinedToOne (1 : F ≃ₗᵢ[ℝ] F) :=
  ⟨fun _ => 1, by simpa using contDiff_snd, fun _ => rfl, fun _ => rfl⟩

/-- Paths from the identity multiply pointwise. -/
private theorem IsJoinedToOne.mul {e f : F ≃ₗᵢ[ℝ] F} (he : IsJoinedToOne e)
    (hf : IsJoinedToOne f) : IsJoinedToOne (e * f) := by
  obtain ⟨R, hR, hR₀, hR₁⟩ := he
  obtain ⟨S, hS, hS₀, hS₁⟩ := hf
  refine ⟨fun t => R t * S t, ?_, fun x => ?_, fun x => ?_⟩
  · simp only [coe_mul, Function.comp_apply]
    exact hR.comp (contDiff_fst.prodMk hS)
  · simp [hR₀, hS₀]
  · simp [hR₁, hS₁]

/-- A path from the identity can be conjugated by any linear isometry. -/
private theorem IsJoinedToOne.conj {e : F ≃ₗᵢ[ℝ] F} (he : IsJoinedToOne e) (g : F ≃ₗᵢ[ℝ] F) :
    IsJoinedToOne (g * e * g⁻¹) := by
  obtain ⟨R, hR, hR₀, hR₁⟩ := he
  refine ⟨fun t => g * R t * g⁻¹, ?_, fun x => ?_, fun x => ?_⟩
  · simp only [coe_mul, coe_inv, Function.comp_apply]
    exact g.toContinuousLinearEquiv.contDiff.comp
      (hR.comp (contDiff_fst.prodMk (g.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)))
  · simp [hR₀]
  · simp [hR₁]

/-- The product of the reflections in the hyperplanes orthogonal to two unit vectors `a` and `b`
is joined to the identity, by moving the normal of the second reflection from `a` to `b` along the
segment between them. That segment avoids `0` unless `b = -a`, when the product is the
identity. -/
private theorem isJoinedToOne_reflection_mul_reflection_of_norm_eq_one {a b : F} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : IsJoinedToOne ((ℝ ∙ b)ᗮ.reflection * (ℝ ∙ a)ᗮ.reflection) := by
  by_cases hab : b = -a
  · have hspan : (ℝ ∙ b) = ℝ ∙ a := by
      rw [hab, ← neg_one_smul ℝ a, Submodule.span_singleton_smul_eq isUnit_one.neg]
    simp only [hspan, Submodule.reflection_mul_reflection]
    exact isJoinedToOne_one
  set c : ℝ → F := fun t => (1 - t) • a + t • b
  have hc (t : ℝ) : c t ≠ 0 := by
    intro h
    -- Then `t • b = (t - 1) • a`, so `|t| = |t - 1|`, which forces `t = 1 / 2` and `b = -a`.
    have h' : t • b = (t - 1) • a := by
      simp only [c] at h
      linear_combination (norm := module) h
    have hn := congrArg norm h'
    rw [norm_smul, norm_smul, ha, hb, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    have ht : t = 1 / 2 := by
      rcases abs_eq_abs.mp (by simpa using hn) with h | h <;> linarith
    subst ht
    exact hab (by linear_combination (norm := module) (2 : ℝ) • h')
  refine ⟨fun t => (ℝ ∙ a)ᗮ.reflection.trans (ℝ ∙ c t)ᗮ.reflection, ?_, fun x => ?_, fun x => ?_⟩
  · exact TauCeti.contDiff_reflection_trans_reflection (c := c)
      (((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const))
      hc
  · simp [c]
  · simp [c]

/-- The product of the reflections in the hyperplanes orthogonal to two nonzero vectors is joined
to the identity. -/
private theorem isJoinedToOne_reflection_mul_reflection {u w : F} (hu : u ≠ 0) (hw : w ≠ 0) :
    IsJoinedToOne ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ w)ᗮ.reflection) := by
  -- Both reflections only depend on the lines spanned by `u` and `w`, so normalize them.
  have hspan {v : F} (hv : v ≠ 0) : ∃ a, ‖a‖ = 1 ∧ (ℝ ∙ v) = ℝ ∙ a :=
    ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv,
      (Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.2 hv)).isUnit v).symm⟩
  obtain ⟨a, ha, hua⟩ := hspan hu
  obtain ⟨b, hb, hwb⟩ := hspan hw
  simp only [hua, hwb]
  exact isJoinedToOne_reflection_mul_reflection_of_norm_eq_one hb ha

/-- A product of hyperplane reflections of determinant `1` is joined to the identity, and one of
determinant `-1` is joined to the identity after multiplying by any further hyperplane
reflection. -/
private theorem isJoinedToOne_list_prod [FiniteDimensional ℝ F] (l : List F) :
    ((LinearEquiv.det (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv : ℝ) = 1 →
        IsJoinedToOne (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod) ∧
      ((LinearEquiv.det (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv : ℝ) = -1 →
        ∀ a : F, a ≠ 0 →
          IsJoinedToOne ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod * (ℝ ∙ a)ᗮ.reflection)) := by
  induction l with
  | nil =>
    refine ⟨fun _ => isJoinedToOne_one, fun h => ?_⟩
    simp [one_def] at h
    linarith
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons]
    set φ := (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod
    set g := (ℝ ∙ v)ᗮ.reflection
    by_cases hv : v = 0
    · have hg : g = 1 := by
        ext x
        simp only [g]
        rw [TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq, hv]
        simp
      simpa [hg] using ih
    have hdet : (LinearEquiv.det (g * φ).toLinearEquiv : ℝ) =
        -LinearEquiv.det φ.toLinearEquiv := by
      rw [det_toLinearEquiv_mul, Units.val_mul,
        TauCeti.linearEquiv_det_reflection_orthogonal_singleton hv, neg_one_mul]
    rw [hdet]
    refine ⟨fun h => ?_, fun h a ha => ?_⟩
    · -- `g * φ` is the conjugate of `φ * g` by `g`.
      have := (ih.2 (by linarith) v hv).conj g
      rwa [show g * (φ * g) * g⁻¹ = g * φ by group] at this
    · -- `g * φ * r_a` is the conjugate of `φ` by `g`, times `g * r_a`.
      have := ((ih.1 (by linarith)).conj g).mul (isJoinedToOne_reflection_mul_reflection hv ha)
      rwa [show g * φ * g⁻¹ * (g * (ℝ ∙ a)ᗮ.reflection) = g * φ * (ℝ ∙ a)ᗮ.reflection by group]
        at this

/-- **Linear isometries of determinant `1` are joined to the identity.** A linear isometry of a
finite-dimensional real inner product space of determinant `1` is the time-one map of an analytic
path of linear isometries starting at the identity. -/
theorem exists_contDiff_path_of_det_eq_one [FiniteDimensional ℝ F] (e : F ≃ₗᵢ[ℝ] F)
    (he : (LinearEquiv.det e.toLinearEquiv : ℝ) = 1) :
    ∃ R : ℝ → F ≃ₗᵢ[ℝ] F, ContDiff ℝ ω (fun p : ℝ × F => R p.1 p.2) ∧ (∀ x, R 0 x = x) ∧
      ∀ x, R 1 x = e x := by
  obtain ⟨l, -, rfl⟩ := e.reflections_generate_dim
  exact (isJoinedToOne_list_prod l).1 he

end LinearIsometryEquiv

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A subspace reflection, viewed as a bounded operator, squares to the identity. -/
@[simp] theorem reflection_mul_self (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    (U.reflection : E →L[𝕜] E) * (U.reflection : E →L[𝕜] E) = 1 := by
  ext x
  simpa only [mul_apply_eq_comp, one_apply_eq_self, LinearIsometryEquiv.coe_coe''] using
    U.reflection_reflection x

/-- A subspace reflection is self-adjoint as a bounded operator. -/
theorem isSelfAdjoint_reflection [CompleteSpace E]
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    IsSelfAdjoint (U.reflection : E →L[𝕜] E) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', LinearIsometryEquiv.adjoint_eq_symm,
    reflection_symm]

/-- A subspace reflection is a unitary bounded operator. -/
theorem reflection_mem_unitary [CompleteSpace E]
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] :
    (U.reflection : E →L[𝕜] E) ∈ unitary (E →L[𝕜] E) := by
  simpa only [Unitary.coe_symm_linearIsometryEquiv_apply] using
    (Unitary.linearIsometryEquiv.symm U.reflection).property

/-- Full off-diagonality is anticommutation with the source reflection.

Adapted from `reflection_anticommutes_of_maps_orthogonal` in
`DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`, Kitware DKPS
(Jon Crall, OpenAI GPT-5.6 Thinking and Claude Opus 5; Apache-2.0). -/
theorem reflection_mul_eq_neg_mul_of_maps_orthogonal
    (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (H : E →L[𝕜] E)
    (hHU : ∀ x ∈ U, H x ∈ Uᗮ)
    (hHUperp : ∀ x ∈ Uᗮ, H x ∈ U) :
    (U.reflection : E →L[𝕜] E) * H = -(H * (U.reflection : E →L[𝕜] E)) := by
  apply ContinuousLinearMap.ext
  intro x
  let p : E := U.starProjection x
  let m : E := x - U.starProjection x
  have hp : p ∈ U := U.starProjection_apply_mem x
  have hm : m ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
  have hxpm : x = p + m := by
    simpa only [p, m, starProjection_orthogonal_val] using
      (U.starProjection_add_starProjection_orthogonal x).symm
  have hHp : H p ∈ Uᗮ := hHU p hp
  have hHm : H m ∈ U := hHUperp m hm
  have hJp : (U.reflection : E →L[𝕜] E) p = p := by
    simpa only [LinearIsometryEquiv.coe_coe''] using U.reflection_mem_subspace_eq_self hp
  have hJm : (U.reflection : E →L[𝕜] E) m = -m := by
    simpa only [LinearIsometryEquiv.coe_coe''] using
      U.reflection_mem_subspace_orthogonalComplement_eq_neg hm
  have hJHp : (U.reflection : E →L[𝕜] E) (H p) = -H p := by
    simpa only [LinearIsometryEquiv.coe_coe''] using
      U.reflection_mem_subspace_orthogonalComplement_eq_neg hHp
  have hJHm : (U.reflection : E →L[𝕜] E) (H m) = H m := by
    simpa only [LinearIsometryEquiv.coe_coe''] using U.reflection_mem_subspace_eq_self hHm
  simp only [mul_apply_eq_comp, neg_apply]
  calc
    (U.reflection : E →L[𝕜] E) (H x) = (U.reflection : E →L[𝕜] E) (H p + H m) := by
      rw [hxpm, map_add]
    _ = (U.reflection : E →L[𝕜] E) (H p) + (U.reflection : E →L[𝕜] E) (H m) := map_add _ _ _
    _ = -(H p) + H m := by rw [hJHp, hJHm]
    _ = -(H (p - m)) := by
      have hmap : H (p - m) = H p - H m := map_sub H p m
      rw [hmap]
      abel
    _ = -(H ((U.reflection : E →L[𝕜] E) x)) := by
      have hJx : (U.reflection : E →L[𝕜] E) x = p - m := by
        rw [hxpm, map_add, hJp, hJm]
        module
      rw [hJx]

/-- **A complex structure exchanging a half-dimensional subspace with its orthogonal complement
anticommutes with the reflection in it.** Let `K` be a subspace of half the dimension of `E` and
`A` a linear map with `A (A v) = -v` mapping `K` into `Kᗮ`. Then `A` maps `K` onto `Kᗮ`, hence
`Kᗮ` into `K`, and so `reflection K (A v) = -A (reflection K v)` for every `v`. -/
theorem reflection_apply_eq_neg_apply_reflection [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E)
    {A : E →ₗ[𝕜] E} (hA : ∀ v, A (A v) = -v) (hAK : ∀ v ∈ K, A v ∈ Kᗮ)
    (hK : Module.finrank 𝕜 E = 2 * Module.finrank 𝕜 K) (v : E) :
    K.reflection (A v) = -A (K.reflection v) := by
  have hinj : Function.Injective A := fun x y h ↦ by
    simpa [hA] using congrArg (fun w ↦ -A w) h
  -- `A` maps `K` onto `Kᗮ`, which has the same dimension, and therefore `Kᗮ` back into `K`.
  have hmap : K.map A = Kᗮ := by
    refine eq_of_le_of_finrank_eq (map_le_iff_le_comap.2 hAK) ?_
    rw [← (K.equivMapOfInjective A hinj).finrank_eq]
    have := K.finrank_add_finrank_orthogonal
    omega
  have hAKo (w : E) (hw : w ∈ Kᗮ) : A w ∈ K := by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (hmap ▸ hw)
    simpa [hA] using K.neg_mem hx
  simpa using congrArg (fun T ↦ T v)
    (K.reflection_mul_eq_neg_mul_of_maps_orthogonal (LinearMap.toContinuousLinearMap A) hAK hAKo)

/-- **Reflections in disjoint subspaces anticommuting with the same injective map agree only at
`0`.** For a complex structure `A` this applies to the reflections in two transverse Lagrangian
subspaces, by `Submodule.reflection_apply_eq_neg_apply_reflection`. -/
theorem eq_zero_of_reflection_eq_of_disjoint {K L : Submodule 𝕜 E} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] {A : E →ₗ[𝕜] E} (hA : Function.Injective A)
    (hK : ∀ v, K.reflection (A v) = -A (K.reflection v))
    (hL : ∀ v, L.reflection (A v) = -A (L.reflection v)) (hKL : Disjoint K L) {v : E}
    (hv : K.reflection v = L.reflection v) : v = 0 := by
  -- `v + R v` and `A v + R (A v) = A (v - R v)` lie in `K ⊓ L`, where `R` is either reflection.
  have h₁ : v + K.reflection v = 0 :=
    disjoint_def.1 hKL _ (K.add_reflection_mem v) (hv ▸ L.add_reflection_mem v)
  have h₂ : A v + K.reflection (A v) = 0 :=
    disjoint_def.1 hKL _ (K.add_reflection_mem _)
      (by rw [hK, hv, ← hL]; exact L.add_reflection_mem _)
  have h₃ : v - K.reflection v = 0 := hA <| by
    rw [map_sub, map_zero, sub_eq_add_neg, ← hK, h₂]
  have h₄ : (2 : 𝕜) • v = (v + K.reflection v) + (v - K.reflection v) := by module
  rw [h₁, h₃, add_zero] at h₄
  exact (smul_eq_zero.1 h₄).resolve_left two_ne_zero

/-- The symmetric product of two subspace reflections is
`R_V R_U + R_U R_V = 2 I - 4 (P_U - P_V)²`.

Extracted from the reflection-product calculation in
`DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`, Kitware DKPS
(Jon Crall, OpenAI GPT-5.6 Thinking and Claude Opus 5; Apache-2.0). -/
theorem reflection_mul_add_mul_reflection
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    (V.reflection : E →L[𝕜] E) * (U.reflection : E →L[𝕜] E) +
        (U.reflection : E →L[𝕜] E) * (V.reflection : E →L[𝕜] E) =
      (2 : 𝕜) • (1 : E →L[𝕜] E) -
        (4 : 𝕜) • ((U.starProjection - V.starProjection) *
          (U.starProjection - V.starProjection)) := by
  simp only [coe_reflection, show (4 : 𝕜) = 2 + 2 by norm_num, add_smul, two_smul]
  noncomm_ring [U.isIdempotentElem_starProjection.eq, V.isIdempotentElem_starProjection.eq]

end Submodule
