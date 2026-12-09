/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Orbit

/-!
# `SO(n)` on the unit sphere

The special orthogonal group `SO(n) = Matrix.specialOrthogonalGroup ι ℝ`, with `n` the cardinality
of `ι`, acts on `EuclideanSpace ℝ ι` by its linear isometries, `g • x = Matrix.toEuclideanLin g x`.
For `n ≥ 2` it acts transitively on each sphere about the origin, and for `n ≥ 3` the stabilizer
`K_η` of a vector `η` acts transitively on the vectors of a given norm and a given inner product
with `η`. Hence the double cosets `K_η g K_η` are classified by the single number `⟪η, g η⟫`,
which on the unit sphere is the cosine of the angle between `η` and `g η`.

## Main results

* `Matrix.SpecialOrthogonalGroup.inner_smul_smul`, `Matrix.SpecialOrthogonalGroup.norm_smul`:
  `SO(n)` acts by linear isometries.
* `Matrix.SpecialOrthogonalGroup.exists_smul_eq`: for `n ≥ 2`, two vectors of the same norm are
  related by a rotation.
* `Matrix.SpecialOrthogonalGroup.isClosed_stabilizer`: the stabilizer `K_η` is closed.
* `Matrix.SpecialOrthogonalGroup.exists_mul_mul_eq_iff_inner`: for `n ≥ 3`,
  `h ∈ K_η g K_η` exactly when `⟪η, g η⟫ = ⟪η, h η⟫`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, AMS, 1980, §7.

The proofs are adapted from lean-SFVK (https://github.com/bjbraams/lean-SFVK),
`SFVK/Spheres/SphereMeasure.lean`.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Matrix.SpecialOrthogonalGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A special orthogonal matrix acts on `EuclideanSpace ℝ ι` as the linear isometry of its
orthogonal matrix. -/
theorem smul_eq_toLinearIsometryEquiv (g : specialOrthogonalGroup ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    g • x = UnitaryGroup.toLinearIsometryEquiv
      (⟨g.val, (mem_specialOrthogonalGroup_iff.mp g.property).1⟩ : orthogonalGroup ι ℝ) x := by
  rw [UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

/-- `SO(n)` preserves the inner product of `EuclideanSpace ℝ ι`. -/
@[simp]
theorem inner_smul_smul (g : specialOrthogonalGroup ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪g • x, g • y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [smul_eq_toLinearIsometryEquiv, LinearIsometryEquiv.inner_map_map]

/-- `SO(n)` preserves the norm of `EuclideanSpace ℝ ι`. -/
@[simp]
protected theorem norm_smul (g : specialOrthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖g • x‖ = ‖x‖ := by
  rw [smul_eq_toLinearIsometryEquiv, LinearIsometryEquiv.norm_map]

/-- The action of `SO(n)` on `EuclideanSpace ℝ ι` is jointly continuous. -/
instance : ContinuousSMul (specialOrthogonalGroup ι ℝ) (EuclideanSpace ℝ ι) where
  continuous_smul := by
    have h : (fun p : specialOrthogonalGroup ι ℝ × EuclideanSpace ℝ ι ↦ p.1 • p.2) =
        fun p ↦ toEuclideanCLM (n := ι) (𝕜 := ℝ) p.1.val p.2 := by
      funext p
      rw [toEuclideanCLM_apply]
      -- the action of a matrix on `EuclideanSpace` is `Matrix.toEuclideanLin`
      exact (rfl : p.1 • p.2 = toEuclideanLin p.1.val p.2)
    rw [h]
    exact (continuous_toEuclideanCLM.comp (continuous_subtypeVal.comp continuous_fst)).clm_apply
      continuous_snd

/-! ### The action on the unit sphere -/

/-- `SO(n)` acts on the unit sphere of `EuclideanSpace ℝ ι`. -/
noncomputable instance instMulActionSphere : MulAction (specialOrthogonalGroup ι ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) where
  smul g x := ⟨g • (x : EuclideanSpace ℝ ι), by simp⟩
  one_smul x := Subtype.ext (one_smul _ (x : EuclideanSpace ℝ ι))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : EuclideanSpace ℝ ι))

/-- The action on the unit sphere is the action on `EuclideanSpace ℝ ι`. -/
@[simp, norm_cast]
theorem coe_smul_sphere (g : specialOrthogonalGroup ι ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    ((g • x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) : EuclideanSpace ℝ ι) =
      g • (x : EuclideanSpace ℝ ι) :=
  (rfl)

/-- The action of `SO(n)` on the unit sphere is jointly continuous. -/
instance : ContinuousSMul (specialOrthogonalGroup ι ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) where
  continuous_smul := continuous_induced_rng.2 <|
    continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))

/-- The standard quadratic form of `ι → ℝ` is the squared Euclidean norm. -/
private theorem toQuadraticForm'_one_ofLp (x : EuclideanSpace ℝ ι) :
    toQuadraticForm' (1 : Matrix ι ι ℝ) x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, TauCeti.toQuadraticForm'_one_apply]
  simp only [dotProduct, pow_two]

/-- Orthogonality for the standard quadratic form is Euclidean orthogonality. -/
private theorem isOrtho_toQuadraticForm'_one_iff (x y : EuclideanSpace ℝ ι) :
    (toQuadraticForm' (1 : Matrix ι ι ℝ)).IsOrtho x.ofLp y.ofLp ↔ ⟪x, y⟫_ℝ = 0 := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply,
    TauCeti.polar_toQuadraticForm'_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  simp

/-- The standard quadratic form of `ι → ℝ` is nondegenerate. -/
private theorem nondegenerate_toQuadraticForm'_one :
    (toQuadraticForm' (1 : Matrix ι ι ℝ)).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin]
  refine le_antisymm (fun v hv ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  have h (i : ι) := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (Pi.single i 1)
  ext i
  simpa [QuadraticMap.polarBilin_apply_apply, TauCeti.polar_toQuadraticForm'_one,
    dotProduct_single_one] using h i

/-- The special orthogonal matrix of a special orthogonal map of the standard quadratic form. -/
private noncomputable def ofQuadraticForm
    (e : TauCeti.QuadraticMap.specialOrthogonalGroup (toQuadraticForm' (1 : Matrix ι ι ℝ))) :
    specialOrthogonalGroup ι ℝ :=
  ⟨_, (TauCeti.toMatrix_mem_specialOrthogonalGroup_iff ℝ ι
    ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ) e.val).mpr e.property⟩

private theorem ofQuadraticForm_smul
    (e : TauCeti.QuadraticMap.specialOrthogonalGroup (toQuadraticForm' (1 : Matrix ι ι ℝ)))
    {x y : EuclideanSpace ℝ ι} (h : (e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) x.ofLp = y.ofLp) :
    ofQuadraticForm e • x = y := by
  apply WithLp.ofLp_injective 2
  -- the action of a matrix on `EuclideanSpace` is `mulVec` on the underlying vector
  change (LinearMap.toMatrix' (e.val : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)).toLinearMap).mulVec x.ofLp = y.ofLp
  rw [LinearMap.toMatrix'_mulVec]
  exact h

/-- **Transitivity.** For `n ≥ 2`, `SO(n)` carries every vector to every vector of the same
norm. -/
theorem exists_smul_eq (hn : 2 ≤ Fintype.card ι) {η ξ : EuclideanSpace ℝ ι} (h : ‖η‖ = ‖ξ‖) :
    ∃ g : specialOrthogonalGroup ι ℝ, g • η = ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact ⟨1, by rw [norm_zero, norm_eq_zero] at h; rw [h, smul_zero]⟩
  obtain ⟨e, he⟩ := QuadraticMap.exists_specialOrthogonal_map_eq_of_nondegenerate
    (toQuadraticForm' (1 : Matrix ι ι ℝ)) nondegenerate_toQuadraticForm'_one
    (by simpa using hn) (x := η.ofLp) (y := ξ.ofLp)
    (by rw [toQuadraticForm'_one_ofLp, toQuadraticForm'_one_ofLp, h])
    (by rw [toQuadraticForm'_one_ofLp]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hξ))
  exact ⟨ofQuadraticForm e, ofQuadraticForm_smul e he⟩

/-- For `n ≥ 2`, `SO(n)` acts transitively on the unit sphere. -/
theorem isPretransitive_sphere (hn : 2 ≤ Fintype.card ι) :
    MulAction.IsPretransitive (specialOrthogonalGroup ι ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := exists_smul_eq hn (η := x) (ξ := y)
      (by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y])
    exact ⟨g, Subtype.ext hg⟩

/-- The stabilizer `K_η` of a vector is a closed subgroup of `SO(n)`. -/
theorem isClosed_stabilizer (η : EuclideanSpace ℝ ι) :
    IsClosed (MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η :
      Set (specialOrthogonalGroup ι ℝ)) :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

/-- For `n ≥ 3`, the stabilizer of `η` carries a vector `p` to every vector `q` of the same norm
and the same inner product with `η`. -/
theorem exists_mem_stabilizer_smul_eq (hn : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    {p q : EuclideanSpace ℝ ι} (hnorm : ‖p‖ = ‖q‖) (hinner : ⟪η, p⟫_ℝ = ⟪η, q⟫_ℝ) :
    ∃ k ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η, k • p = q := by
  by_cases hpq : p = q
  · exact ⟨1, Subgroup.one_mem _, by rw [hpq, one_smul]⟩
  let E := EuclideanSpace ℝ ι
  -- a nonzero vector `z` orthogonal to `η` and `q`
  let K := Submodule.span ℝ ({η, q} : Set E)
  have hK : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_le_card _).trans (by simpa using Finset.card_le_two (a := η) (b := q))
  have hdim := K.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ ↥Kᗮ := by
    rw [finrank_euclideanSpace] at hdim
    omega
  have : Nontrivial ↥Kᗮ := Module.finrank_pos_iff.mp hpos
  obtain ⟨z, hz⟩ := exists_ne (0 : Kᗮ)
  have hz₀ : (z : E) ≠ 0 := by exact_mod_cast hz
  have hzη : ⟪(z : E), η⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) z.property
  have hzq : ⟪(z : E), q⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) z.property
  have hdη : ⟪p - q, η⟫_ℝ = 0 := by rw [real_inner_comm, inner_sub_right, hinner, sub_self]
  -- the product of the reflections in `z` and in `p - q`
  let Q := toQuadraticForm' (1 : Matrix ι ι ℝ)
  have hzQ : Q z.val.ofLp ≠ 0 := by
    rw [toQuadraticForm'_one_ofLp]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz₀)
  have hdQ : Q (p.ofLp - q.ofLp) ≠ 0 := by
    rw [← WithLp.ofLp_sub, toQuadraticForm'_one_ofLp]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  let : Invertible (Q z.val.ofLp) := (isUnit_iff_ne_zero.mpr hzQ).invertible
  let : Invertible (Q (p.ofLp - q.ofLp)) := (isUnit_iff_ne_zero.mpr hdQ).invertible
  let e := QuadraticMap.reflectionPairSpecialOrthogonal Q z.val.ofLp (p.ofLp - q.ofLp)
  have hQ : Q p.ofLp = Q q.ofLp := by rw [toQuadraticForm'_one_ofLp, toQuadraticForm'_one_ofLp,
    hnorm]
  have hdη' : Q.IsOrtho (p.ofLp - q.ofLp) η.ofLp :=
    (isOrtho_toQuadraticForm'_one_iff (p - q) η).mpr hdη
  refine ⟨ofQuadraticForm e, MulAction.mem_stabilizer_iff.mpr (ofQuadraticForm_smul e ?_),
    ofQuadraticForm_smul e ?_⟩
  · rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply,
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _ hdη',
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _
        ((isOrtho_toQuadraticForm'_one_iff _ _).mpr hzη)]
  · rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply,
      TauCeti.QuadraticMap.reflection_sub_apply_eq_of_map_eq Q _ _ hQ,
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _
        ((isOrtho_toQuadraticForm'_one_iff _ _).mpr hzq)]

/-- **Double cosets.** For `n ≥ 3` and any vector `η`, `h ∈ K_η g K_η` exactly when
`⟪η, g η⟫ = ⟪η, h η⟫`, where `K_η` is the stabilizer of `η`. -/
theorem exists_mul_mul_eq_iff_inner (hn : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    (g h : specialOrthogonalGroup ι ℝ) :
    (∃ k₁ ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η,
        ∃ k₂ ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η, h = k₁ * g * k₂) ↔
      ⟪η, g • η⟫_ℝ = ⟪η, h • η⟫_ℝ := by
  constructor
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    rw [MulAction.mem_stabilizer_iff] at hk₁ hk₂
    rw [mul_smul, mul_smul, hk₂, ← inner_smul_smul k₁, hk₁]
  · intro hinner
    obtain ⟨k₁, hk₁, heq⟩ := exists_mem_stabilizer_smul_eq hn η
      ((SpecialOrthogonalGroup.norm_smul g η).trans (SpecialOrthogonalGroup.norm_smul h η).symm)
      hinner
    refine ⟨k₁, hk₁, (k₁ * g)⁻¹ * h, MulAction.mem_stabilizer_iff.mpr ?_, by group⟩
    rw [mul_smul, ← heq, ← mul_smul k₁, inv_smul_smul]

end Matrix.SpecialOrthogonalGroup
