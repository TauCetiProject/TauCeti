/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Spherical
public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Eigenfunction
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The spherical functions of the Euclidean motion group

Let `K` be the subgroup of rotations `(0, k)` of the motion group `M(n) = ℝⁿ ⋊ SO(n)`, `n ≥ 2`,
with a left invariant probability measure. The spherical functions of the pair `(M(n), K)`, in the
sense of `Subgroup.IsSphericalFunction`, are exactly the functions
`φ_λ(a, k) = Ω_n(λ, |a|)`, `λ ∈ ℂ`, with `Ω_n` the zonal Bessel function
(`TauCeti.isSphericalFunction_motion_iff`). Boundedness is not assumed. For `n = 1` the group `K`
is trivial and `φ_λ(a, 1) = cos (λ a)` is not a character of `ℝ` for `λ ≠ 0`, so the condition
`n ≥ 2` is needed.

A spherical function is determined by the radial function `F(a) = φ(a, 1)`, which satisfies
`∫ F (a + k b) dk = F a * F b`. By this equation convolution with a radial function of compact
support multiplies `F` by a constant, and the functions `Ω_n(λ, |a|)` are the only continuous radial
functions with this property and `F(0) = 1`
(`TauCeti.exists_eq_mul_besselZonal_of_integral_smul_eq_mul`). Conversely, `Ω_n(λ, |c|)` is the mean
of the plane wave `e^{iλ⟨c, ξ⟩}` over the unit sphere, and the mean of `e^{iλ⟨k b, ξ⟩}` over `k ∈ K`
does not depend on `ξ`, since `SO(n)` acts transitively on the sphere. Fubini's theorem gives the
functional equation.

The topology of `M(n)` is the product topology, in the scope `SemidirectProduct`.

## Main definitions

* `TauCeti.MotionGroup.rotationSubgroup n`: the subgroup of rotations of `M(n)`.

## Main results

* `TauCeti.MotionGroup.isTopologicalGroup`: `M(n)` is a topological group.
* `TauCeti.isSphericalFunction_motionSphericalFunction`: `φ_λ` is spherical for `n ≥ 2`.
* `TauCeti.isSphericalFunction_motion_iff`: the classification.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS 42, AMS, 1980,
  §16, pp. 55–57.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.3.2, p. 48.

The statement of the classification is adapted from B. Braams, `lean-SFVK`, file
`SFVK/MotionGroups/Spherical.lean` (`isSphericalFunction_motion_iff`, stated there without proof)
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace SemidirectProduct

namespace TauCeti

variable {n : ℕ}

namespace MotionGroup

/-- The subgroup of rotations `(0, k)` of the motion group. -/
noncomputable def rotationSubgroup (n : ℕ) : Subgroup (MotionGroup n) :=
  (SemidirectProduct.inr : _ →* MotionGroup n).range

/-- A motion is a rotation exactly when its translation part vanishes. -/
@[simp]
theorem mem_rotationSubgroup_iff {g : MotionGroup n} :
    g ∈ rotationSubgroup n ↔ g.left.toAdd = 0 := by
  rw [rotationSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · exact fun h ↦ ⟨g.right, SemidirectProduct.ext
      (Multiplicative.toAdd.injective (by simpa using h.symm)) (by simp)⟩

/-- The pure rotations belong to the rotation subgroup. -/
theorem inr_mem_rotationSubgroup (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (SemidirectProduct.inr k : MotionGroup n) ∈ rotationSubgroup n := by
  simp

/-- The rotation part of a motion, as a linear isometry of `ℝⁿ`. -/
private noncomputable def rot : MotionGroup n →*
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom.comp
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)).comp
    SemidirectProduct.rightHom

/-- `rot g` acts by the matrix of the rotation part of `g`. -/
private theorem rot_apply (g : MotionGroup n) (x : EuclideanSpace ℝ (Fin n)) :
    rot g x = (g.right : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x := by
  rw [Matrix.toLpLin_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply _ x

/-- The action of the rotation parts is jointly continuous. -/
private theorem continuous_rot :
    Continuous fun p : MotionGroup n × EuclideanSpace ℝ (Fin n) ↦ rot p.1 p.2 := by
  simp only [rot_apply, Matrix.toLpLin_apply]
  refine (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec ?_ ?_)
  · exact continuous_subtypeVal.comp (SemidirectProduct.continuous_right.comp continuous_fst)
  · exact (PiLp.continuous_ofLp 2 _).comp continuous_snd

/-- The translation part of a product. -/
private theorem mul_left_eq (g h : MotionGroup n) :
    (g * h).left.toAdd = g.left.toAdd + rot g h.left.toAdd := by
  rw [mul_left_toAdd, rot_apply]

/-- The motion group is a topological group. -/
theorem isTopologicalGroup (n : ℕ) : IsTopologicalGroup (MotionGroup n) := by
  refine SemidirectProduct.isTopologicalGroup_of_continuous_action ?_
  have h : Continuous fun p : Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Multiplicative (EuclideanSpace ℝ (Fin n)) ↦
        rot (SemidirectProduct.inr p.1 : MotionGroup n) p.2.toAdd :=
    continuous_rot.comp ((SemidirectProduct.continuous_inr.comp continuous_fst).prodMk
      (continuous_toAdd.comp continuous_snd))
  refine (continuous_ofAdd.comp h).congr fun p ↦ ?_
  rw [Function.comp_apply, rot_apply, SemidirectProduct.right_inr, rotationAction_apply]

/-- For `n ≠ 1` two vectors of `ℝⁿ` of the same length are related by a rotation. -/
private theorem exists_rot_eq (hn : n ≠ 1) {a b : EuclideanSpace ℝ (Fin n)} (h : ‖a‖ = ‖b‖) :
    ∃ k ∈ rotationSubgroup n, rot k a = b := by
  obtain ⟨r, hr, hab⟩ := exists_det_eq_one_apply_eq (by simpa using hn) h
  set A := Matrix.UnitaryGroup.toLinearIsometryEquiv.symm r
  have hA : Matrix.UnitaryGroup.toLinearIsometryEquiv A = r := MulEquiv.apply_symm_apply _ _
  have hdet : (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [← Matrix.UnitaryGroup.det_toLinearIsometryEquiv, hA, ← hr, LinearEquiv.coe_det]
    -- Both sides are the determinant of `r` as a linear map.
    rfl
  refine ⟨SemidirectProduct.inr ⟨A, Matrix.mem_specialUnitaryGroup_iff.2 ⟨A.property, hdet⟩⟩,
    inr_mem_rotationSubgroup _, ?_⟩
  rw [rot_apply, SemidirectProduct.right_inr, Matrix.toLpLin_apply, ← hab, ← hA,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

/-- For `n ≠ 1` and vectors `ξ`, `ξ'` of the same length, the function `k ↦ ⟪k b, ξ⟫` is a translate
of `k ↦ ⟪k b, ξ'⟫` by a rotation. -/
private theorem exists_inner_rot_mul_eq (hn : n ≠ 1) (b : EuclideanSpace ℝ (Fin n))
    {ξ ξ' : EuclideanSpace ℝ (Fin n)} (h : ‖ξ‖ = ‖ξ'‖) :
    ∃ l : rotationSubgroup n, ∀ k : MotionGroup n,
      ⟪rot ((l : MotionGroup n) * k) b, ξ'⟫ = ⟪rot k b, ξ⟫ := by
  obtain ⟨l, hl, rfl⟩ := exists_rot_eq hn h
  refine ⟨⟨l, hl⟩, fun k ↦ ?_⟩
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.inner_map_map]

end MotionGroup

open MotionGroup Probability

section Spherical

variable [MeasurableSpace (MotionGroup n)] [BorelSpace (MotionGroup n)]
  {ν : Measure (rotationSubgroup n)} [IsProbabilityMeasure ν]

/-- **The product formula of the zonal Bessel functions**: for `n ≠ 1` the mean of
`Ω_n(λ, |a + k b|)` over the rotations `k` is `Ω_n(λ, |a|) Ω_n(λ, |b|)`. -/
private theorem integral_besselZonal_norm_add [ν.IsMulLeftInvariant] (hn : n ≠ 1) (lam : ℂ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ∫ k : rotationSubgroup n, besselZonal n lam ‖a + rot k b‖ ∂ν =
      besselZonal n lam ‖a‖ * besselZonal n lam ‖b‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hpos)
  let E := EuclideanSpace ℝ (Fin n)
  let σ := uniformSphereMeasure E
  let e (c ξ : E) : ℂ := Complex.exp (Complex.I * lam * (⟪c, ξ⟫ : ℝ))
  have he_add (c c' ξ : E) : e (c + c') ξ = e c ξ * e c' ξ := by
    simp only [e, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  have he_cont : Continuous fun p : E × E ↦ e p.1 p.2 := by fun_prop
  have hΩ (c : E) : besselZonal n lam ‖c‖ = ∫ ξ : Metric.sphere (0 : E) 1, e c ξ ∂σ := by
    have h := besselZonal_finrank_eq_integral_uniformSphereMeasure lam c
    rwa [finrank_euclideanSpace_fin] at h
  -- The mean of a plane wave over the rotations does not depend on the direction.
  let A (ξ : E) : ℂ := ∫ k : rotationSubgroup n, e (rot k b) ξ ∂ν
  have : IsTopologicalGroup (MotionGroup n) := MotionGroup.isTopologicalGroup n
  have hA (ξ ξ' : Metric.sphere (0 : E) 1) : A ξ = A ξ' := by
    obtain ⟨l, hl⟩ := exists_inner_rot_mul_eq hn b (ξ := (ξ' : E)) (ξ' := (ξ : E)) (by simp)
    simp only [A, e]
    rw [← integral_mul_left_eq_self (μ := ν) _ l]
    simp only [Subgroup.coe_mul, hl]
  obtain ⟨ξ₀⟩ : Nonempty (Metric.sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have key (a : E) : ∫ k : rotationSubgroup n, besselZonal n lam ‖a + rot k b‖ ∂ν =
      besselZonal n lam ‖a‖ * A ξ₀ := by
    have hcont : Continuous fun p : rotationSubgroup n × Metric.sphere (0 : E) 1 ↦
        e (a + rot p.1 b) p.2 :=
      he_cont.comp ((continuous_const.add (continuous_rot.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_const))).prodMk
        (continuous_subtypeVal.comp continuous_snd))
    have hint : Integrable (fun p : rotationSubgroup n × Metric.sphere (0 : E) 1 ↦
        e (a + rot p.1 b) p.2) (ν.prod σ) := by
      refine .of_bound hcont.measurable.aestronglyMeasurable (Real.exp (‖lam‖ * (‖a‖ + ‖b‖)))
        (Filter.Eventually.of_forall fun p ↦ ?_)
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
      rw [norm_eq_of_mem_sphere, mul_one]
      exact (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    simp_rw [hΩ]
    rw [integral_integral_swap hint, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [he_add]
    rw [integral_const_mul, ← hA ξ ξ₀]
  -- The constant is found at `a = 0`.
  have h0 := key 0
  simp only [zero_add, LinearIsometryEquiv.norm_map, integral_const, probReal_univ, one_smul,
    norm_zero, besselZonal_zero_right hpos, one_mul] at h0
  rw [key, h0]

/-- **The functions `φ_λ` are spherical** for `n ≥ 2` and a left invariant probability measure on
the rotation subgroup. -/
theorem isSphericalFunction_motionSphericalFunction [ν.IsMulLeftInvariant] (hn : 2 ≤ n)
    (lam : ℂ) :
    (rotationSubgroup n).IsSphericalFunction ν (motionSphericalFunction n lam) where
  continuous := by
    simp only [funext (motionSphericalFunction_def n lam)]
    exact (contDiff_besselZonal n lam).continuous.comp
      (continuous_toAdd.comp SemidirectProduct.continuous_left).norm
  biInvariant := by
    refine Subgroup.biInvariant_iff_forall_mul_eq.2 fun u hu g ↦ ?_
    rw [mem_rotationSubgroup_iff] at hu
    simp only [motionSphericalFunction_def]
    rw [mul_left_eq, mul_left_eq, hu, map_zero, zero_add, add_zero, LinearIsometryEquiv.norm_map]
    exact ⟨rfl, rfl⟩
  map_one := motionSphericalFunction_one (by omega) lam
  integral_eq_mul x y := by
    have h (k : rotationSubgroup n) : motionSphericalFunction n lam (x * k * y) =
        besselZonal n lam ‖(rot x).symm x.left.toAdd + rot k y.left.toAdd‖ := by
      rw [motionSphericalFunction_def, mul_left_eq, mul_left_eq,
        mem_rotationSubgroup_iff.1 k.property, map_zero, add_zero, map_mul,
        LinearIsometryEquiv.coe_mul, Function.comp_apply,
        ← (rot x).norm_map ((rot x).symm _ + _), map_add, LinearIsometryEquiv.apply_symm_apply]
    simp_rw [h]
    rw [integral_besselZonal_norm_add (by omega), LinearIsometryEquiv.norm_map,
      motionSphericalFunction_def, motionSphericalFunction_def]

/-- **Convolution with a radial function.** Averaging `F (a + k b)` over the rotations `k` does not
change the convolution of a continuous function `F` with a continuous radial function `g` of compact
support. -/
private theorem integral_smul_integral_rot {F : EuclideanSpace ℝ (Fin n) → ℂ} (hF : Continuous F)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgrad : g.IsRadial) (a : EuclideanSpace ℝ (Fin n)) :
    ∫ b, g b • ∫ k : rotationSubgroup n, F (a + rot k b) ∂ν = ∫ b, g b • F (a + b) := by
  -- The integral over the translates by `k b` does not depend on `k`.
  have hk (k : rotationSubgroup n) : ∫ b, g b • F (a + rot k b) = ∫ b, g b • F (a + b) := by
    rw [← (rot k).measurePreserving.integral_comp
      (rot (k : MotionGroup n)).toHomeomorph.measurableEmbedding fun b ↦ g b • F (a + b)]
    simp only [hgrad ((rot (k : MotionGroup n)).norm_map _)]
  have hcont : Continuous fun p : rotationSubgroup n × EuclideanSpace ℝ (Fin n) ↦
      g p.2 • F (a + rot p.1 p.2) :=
    (hg.comp continuous_snd).smul (hF.comp (continuous_const.add
      (continuous_rot.comp (continuous_subtypeVal.prodMap continuous_id))))
  have hint : Integrable (fun p : rotationSubgroup n × EuclideanSpace ℝ (Fin n) ↦
      g p.2 • F (a + rot p.1 p.2)) (ν.prod volume) := by
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (‖a‖ + R)).exists_bound_of_continuousOn hF.continuousOn
    refine .mono' (((hg.integrable_of_hasCompactSupport hgc).norm.mul_const C).comp_snd ν)
      hcont.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_smul]
    by_cases hp : g p.2 = 0
    · simp [hp]
    refine mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _)
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact hR _ (subset_tsupport _ hp)
  calc ∫ b, g b • ∫ k : rotationSubgroup n, F (a + rot k b) ∂ν
      = ∫ b, (∫ k : rotationSubgroup n, g b • F (a + rot k b) ∂ν) := by simp only [integral_smul]
    _ = ∫ k : rotationSubgroup n, (∫ b, g b • F (a + rot k b)) ∂ν :=
        (integral_integral_swap hint).symm
    _ = ∫ b, g b • F (a + b) := by simp only [hk, integral_const, probReal_univ, one_smul]

/-- **Classification of the spherical functions of `(M(n), SO(n))`**, `n ≥ 2`: for a left invariant
probability measure on the rotation subgroup, `φ` is spherical exactly when it is `φ_λ` for some
`λ ∈ ℂ`. -/
theorem isSphericalFunction_motion_iff (hn : 2 ≤ n) (ν : Measure (rotationSubgroup n))
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (φ : MotionGroup n → ℂ) :
    (rotationSubgroup n).IsSphericalFunction ν φ ↔
      ∃ lam : ℂ, φ = motionSphericalFunction n lam := by
  refine ⟨fun hφ ↦ ?_, ?_⟩
  swap
  · rintro ⟨lam, rfl⟩
    exact isSphericalFunction_motionSphericalFunction hn lam
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let ι (a : EuclideanSpace ℝ (Fin n)) : MotionGroup n :=
    SemidirectProduct.inl (Multiplicative.ofAdd a)
  have hι (a) : (ι a).left.toAdd = a := by simp [ι]
  have hrι (a) : rot (ι a) = 1 := by simp [ι, rot]
  -- A spherical function depends only on the translation part.
  have hφι (g : MotionGroup n) : φ g = φ (ι g.left.toAdd) := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
    rw [hφ.biInvariant.mul_right _ (inr_mem_rotationSubgroup _)]
    simp [ι]
  have hfe (a b : EuclideanSpace ℝ (Fin n)) :
      ∫ k : rotationSubgroup n, φ (ι (a + rot k b)) ∂ν = φ (ι a) * φ (ι b) := by
    rw [← hφ.integral_eq_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [hφι (ι a * k * ι b), mul_left_eq, mul_left_eq, mem_rotationSubgroup_iff.1 k.property,
      map_zero, add_zero, map_mul, hrι, one_mul, hι, hι]
  have hF : Continuous fun a ↦ φ (ι a) :=
    hφ.continuous.comp (SemidirectProduct.continuous_inl.comp continuous_ofAdd)
  obtain ⟨lam, hlam⟩ := exists_eq_mul_besselZonal_of_integral_smul_eq_mul hF
    (fun {a b} hab ↦ by
      obtain ⟨k, hk, hkab⟩ := exists_rot_eq (by omega) hab
      rw [← hφ.biInvariant.mul_left (ι a) hk, hφι (k * ι a), mul_left_eq,
        mem_rotationSubgroup_iff.1 hk, zero_add, hι, hkab])
    fun g hg hgc hgrad ↦ ⟨∫ b, g b • φ (ι b), fun a ↦ by
      rw [← integral_smul_integral_rot (ν := ν) hF hg.continuous hgc hgrad, ← integral_mul_const]
      simp only [hfe, smul_mul_assoc, mul_comm (φ (ι a))]⟩
  have h0 : φ (ι 0) = 1 := by simp [ι, hφ.map_one]
  refine ⟨lam, funext fun g ↦ ?_⟩
  rw [hφι, hlam, h0, one_mul, finrank_euclideanSpace_fin, motionSphericalFunction_def]

end Spherical

end TauCeti
