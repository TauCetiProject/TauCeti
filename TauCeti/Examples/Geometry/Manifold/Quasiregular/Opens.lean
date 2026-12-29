/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Opens
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Examples
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Riemannian.Orientation.LinearDistortion
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Examples of restriction and locality for quasiregular maps

**The constant has to be uniform.** The shear `f(x, y) = (x, y + x³/3)` of the Euclidean plane has
differential `[[1, 0], [x², 1]]`, whose oriented Jacobian is `1` and whose outer distortion is
`((x² + √(x⁴ + 4)) / 2)²`. So

    K_O(f|_{|x| < R}) = ((R² + √(R⁴ + 4)) / 2)²,     K_O(f) = ∞

(`TauCeti.QuasiregularOpensExamples.outerDistortion_strip`,
`TauCeti.QuasiregularOpensExamples.outerDistortion_shear`): the shear is quasiregular near every
point, but not quasiregular. The constant in the local criterion
`TauCeti.isKQuasiregularMap_iff_forall_exists_opens` therefore has to be uniform.

**The square on a half-plane.** On `{Re z > 0}` the map `z ↦ z²` is injective and `1`-quasiregular
(`TauCeti.QuasiregularOpensExamples.injOn_sq_rightHalfPlane`,
`TauCeti.QuasiregularOpensExamples.isKQuasiregularMap_sq_rightHalfPlane`).

**The empty cover.** For the empty cover of an empty manifold the supremum of the outer distortions
of the restrictions is `0`, whereas the outer distortion is `1`
(`TauCeti.QuasiregularOpensExamples.outerDistortion_ne_iSup_of_isEmpty`). This is why
`TauCeti.Manifold.Orientation.outerDistortion_eq_max_one_iSup_of_iSup_eq_top` has a maximum with
one.
-/

public section

noncomputable section

open Bundle MeasureTheory Module TopologicalSpace Filter
open scoped ENNReal Manifold TauCeti Topology

namespace TauCeti.QuasiregularOpensExamples

/-! ### The cubic shear -/

section Shear

/-- The Euclidean plane. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-- The shear `(x, y) ↦ (x, y + x³/3)` of the Euclidean plane. -/
def shear (p : 𝔼²) : 𝔼² := !₂[p 0, p 1 + p 0 ^ 3 / 3]

@[simp]
theorem shear_apply_zero (p : 𝔼²) : shear p 0 = p 0 := by simp [shear]

@[simp]
theorem shear_apply_one (p : 𝔼²) : shear p 1 = p 1 + p 0 ^ 3 / 3 := by simp [shear]

/-- The strip `{|x| < R}` of the Euclidean plane. -/
def strip (R : ℝ) : Opens 𝔼² := ⟨{p | |p 0| < R}, isOpen_lt (by fun_prop) continuous_const⟩

@[simp]
theorem mem_strip {R : ℝ} {p : 𝔼²} : p ∈ strip R ↔ |p 0| < R := Iff.rfl

/-- The orthonormal basis `(e₂, e₁)`, in which the differential of the shear is upper triangular. -/
private def swappedBasis : OrthonormalBasis (Fin 2) ℝ 𝔼² :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).reindex (Equiv.swap 0 1)

/-- The differential of the shear at `p`. -/
private def shearDeriv (p : 𝔼²) : 𝔼² →L[ℝ] 𝔼² :=
  (Matrix.toLin swappedBasis.toBasis swappedBasis.toBasis
    !![1, p 0 ^ 2; 0, 1]).toContinuousLinearMap

private theorem shearDeriv_apply (p v : 𝔼²) : shearDeriv p v = !₂[v 0, p 0 ^ 2 * v 0 + v 1] := by
  ext i
  fin_cases i <;>
  simp [shearDeriv, swappedBasis, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    add_comm]

private theorem hasFDerivAt_shear (p : 𝔼²) : HasFDerivAt shear (shearDeriv p) p := by
  refine ((hasStrictFDerivAt_piLp 2).2 fun i ↦ ?_).hasFDerivAt
  have h (i : Fin 2) := PiLp.hasStrictFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 p i
  fin_cases i
  · refine (h 0).congr_of_eventuallyEq (.of_forall fun q ↦ by simp) |>.congr_fderiv ?_
    ext v
    simp [shearDeriv_apply]
  · refine ((h 1).add (((h 0).pow 3).mul_const (1 / 3))).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp [div_eq_mul_inv]) |>.congr_fderiv ?_
    ext v
    simp [shearDeriv_apply]
    ring

theorem contMDiff_shear : ContMDiff 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) 1 shear := by
  rw [contMDiff_iff_contDiff, contDiff_piLp]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, shear_apply_zero]; fun_prop
  · simp only [Fin.mk_one, shear_apply_one]; fun_prop

variable (o : Orientation ℝ 𝔼² (Fin 2)) (hn : Fintype.card (Fin 2) = finrank ℝ 𝔼²)

/-- The pointwise outer distortion of the shear, as a function of the first coordinate. -/
def distortion (x : ℝ) : ℝ := ((x ^ 2 + √(x ^ 4 + 4)) / 2) ^ 2

private theorem distortion_eq (x : ℝ) :
    distortion x = (2 + (x ^ 2) ^ 2 + |x ^ 2| * √((x ^ 2) ^ 2 + 4)) / 2 := by
  have h : √(x ^ 4 + 4) ^ 2 = x ^ 4 + 4 := Real.sq_sqrt (by positivity)
  rw [distortion, abs_of_nonneg (sq_nonneg x), show (x ^ 2) ^ 2 = x ^ 4 by ring]
  linear_combination h / 4

/-- At `(x, y)`, the differential of the shear has outer distortion `((x² + √(x⁴ + 4)) / 2)²`. -/
theorem outerDistortion_mfderiv_shear (p : 𝔼²) :
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).fact_finrank_tangentSpace p
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).fact_finrank_tangentSpace (shear p)
    ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).orientationAt p).outerDistortion
      ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).orientationAt (shear p))
      (mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) shear p).toLinearMap = ENNReal.ofReal (distortion (p 0)) := by
  have : Fact (finrank ℝ 𝔼² = 2) := ⟨by simp⟩
  have hD : mfderiv 𝓘(ℝ, 𝔼²) 𝓘(ℝ, 𝔼²) shear p = shearDeriv p :=
    (hasFDerivAt_shear p).hasMFDerivAt.mfderiv
  rw [hD, distortion_eq, ← LinearDistortionExamples.outerDistortion_shear o swappedBasis (p 0 ^ 2)]
  exact Manifold.Orientation.outerDistortion_orientationAt_model o o hn hn p (shear p) _

/-- The outer distortion of the shear on an open set is the least bound of its pointwise outer
distortion there. -/
theorem outerDistortion_shear_restrict_le_iff (U : Opens 𝔼²) {C : ℝ≥0∞} :
    ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).restrict U).outerDistortion
        (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) (shear ∘ ((↑) : U → 𝔼²)) ≤ C ↔
      1 ≤ C ∧ ∀ p ∈ U, ENNReal.ofReal (distortion (p 0)) ≤ C := by
  have : IsContinuousRiemannianBundle 𝔼² (fun x : 𝔼² ↦ TangentSpace 𝓘(ℝ, 𝔼²) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, 𝔼²)) (n := 1)
  rw [contMDiff_shear.contMDiffOn.outerDistortion_comp_subtypeVal_le_iff]
  simp only [outerDistortion_mfderiv_shear]

private theorem continuous_distortion : Continuous distortion := by
  unfold distortion
  fun_prop

private theorem distortion_mono {x y : ℝ} (h : |x| ≤ |y|) : distortion x ≤ distortion y := by
  have h2 : x ^ 2 ≤ y ^ 2 := sq_le_sq.2 h
  have h4 : x ^ 4 ≤ y ^ 4 := by
    simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg x) h2 2
  unfold distortion
  gcongr

private theorem one_le_distortion (x : ℝ) : 1 ≤ distortion x := by
  refine le_trans (le_of_eq ?_) (distortion_mono (x := 0) (by simp))
  rw [distortion, show ((0 : ℝ) ^ 4 + 4) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

private theorem pow_four_le_distortion (x : ℝ) : x ^ 4 ≤ distortion x := by
  have h : x ^ 2 ≤ √(x ^ 4 + 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  calc x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ ≤ distortion x := pow_le_pow_left₀ (sq_nonneg x) (by linarith) 2

/-- **The outer distortion of the shear on a strip.** On `{|x| < R}`, `R > 0`, the shear
`(x, y) ↦ (x, y + x³/3)` has outer distortion `((R² + √(R⁴ + 4)) / 2)²`. The value is not attained
in the strip. -/
theorem outerDistortion_strip {R : ℝ} (hR : 0 < R) :
    ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).restrict (strip R)).outerDistortion
        (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) (shear ∘ ((↑) : strip R → 𝔼²)) =
      ENNReal.ofReal (((R ^ 2 + √(R ^ 4 + 4)) / 2) ^ 2) := by
  change _ = ENNReal.ofReal (distortion R)
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rw [outerDistortion_shear_restrict_le_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · -- The bound extends to `x = R` by continuity.
    refine le_of_tendsto (x := 𝓝[<] R) (((ENNReal.continuous_ofReal.comp
      continuous_distortion).tendsto R).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with x hx
    have hp : !₂[x, 0] ∈ strip R := by simpa [abs_of_pos hx.1] using hx.2
    simpa using h _ hp
  · exact (ENNReal.one_le_ofReal.2 (one_le_distortion R)).trans h
  · exact (ENNReal.ofReal_le_ofReal (distortion_mono
      ((mem_strip.1 hp).le.trans (le_abs_self R)))).trans h

/-- The shear is quasiregular on every strip `{|x| < R}`. -/
theorem isQuasiregularMap_strip (R : ℝ) :
    IsQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).restrict (strip R))
      (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) (shear ∘ ((↑) : strip R → 𝔼²)) := by
  refine isQuasiregularMap_iff_outerDistortion_lt_top.2 (lt_of_le_of_lt
    ((outerDistortion_shear_restrict_le_iff o hn _).2 ⟨?_, fun p hp ↦ ?_⟩)
      (ENNReal.ofReal_lt_top (r := distortion R)))
  · exact ENNReal.one_le_ofReal.2 (one_le_distortion R)
  · exact ENNReal.ofReal_le_ofReal (distortion_mono ((mem_strip.1 hp).le.trans (le_abs_self R)))

/-- The outer distortion of the shear on the whole plane is infinite. -/
theorem outerDistortion_shear :
    (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).outerDistortion
      (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) shear = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  refine le_trans ?_ (((outerDistortion_shear_restrict_le_iff o hn ⊤).1
    (Manifold.Orientation.outerDistortion_comp_subtypeVal_le ⊤)).2 !₂[r + 1, 0]
      (Opens.mem_top _))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (pow_four_le_distortion _))
  have hr : (1 : ℝ) ≤ r + 1 := by simp
  simpa using (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hr four_ne_zero)

/-- **The shear is not quasiregular**, although it is quasiregular near every point
(`TauCeti.QuasiregularOpensExamples.exists_opens_isQuasiregularMap`). -/
theorem not_isQuasiregularMap_shear :
    ¬ IsQuasiregularMap (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn)
      (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) shear := by
  rw [isQuasiregularMap_iff_outerDistortion_lt_top, outerDistortion_shear]
  exact lt_irrefl _

/-- Every point of the plane has an open neighbourhood on which the shear is quasiregular. -/
theorem exists_opens_isQuasiregularMap (p : 𝔼²) :
    ∃ U : Opens 𝔼², p ∈ U ∧
      IsQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn).restrict U)
        (Manifold.Orientation.model (I := 𝓘(ℝ, 𝔼²)) o hn) (shear ∘ ((↑) : U → 𝔼²)) :=
  ⟨strip (|p 0| + 1), by simp, isQuasiregularMap_strip o hn _⟩

end Shear

/-! ### The square on a half-plane -/

section Square

/-- The right half-plane `{Re z > 0}`. -/
def rightHalfPlane : Opens ℂ := ⟨{z | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

@[simp]
theorem mem_rightHalfPlane {z : ℂ} : z ∈ rightHalfPlane ↔ 0 < z.re := Iff.rfl

/-- The map `z ↦ z²` is injective on `{Re z > 0}`. -/
theorem injOn_sq_rightHalfPlane : Set.InjOn (fun z : ℂ ↦ z ^ 2) rightHalfPlane := by
  intro z hz w hw h
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right fun hzw ↦ ?_
  have hz' : 0 < z.re := hz
  have hw' : 0 < w.re := hw
  rw [hzw, Complex.neg_re] at hz'
  linarith

/-- The map `z ↦ z²` is `1`-quasiregular on `{Re z > 0}`, for either orientation of `ℂ` used on
both sides. -/
theorem isKQuasiregularMap_sq_rightHalfPlane (o : Orientation ℝ ℂ (Fin 2))
    (hn : Fintype.card (Fin 2) = finrank ℝ ℂ) :
    IsKQuasiregularMap ((Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o hn).restrict rightHalfPlane)
      (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) o hn) 1
      ((fun z : ℂ ↦ z ^ 2) ∘ ((↑) : rightHalfPlane → ℂ)) := by
  have : IsContinuousRiemannianBundle ℂ (fun x : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := 1)
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun z : ℂ ↦ z ^ 2 :=
    contMDiff_iff_contDiff.2 (contDiff_id.pow 2)
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal,
    hf.contMDiffOn.outerDistortion_comp_subtypeVal_le_iff, ENNReal.one_le_ofReal]
  refine ⟨le_rfl, fun z _ ↦ ?_⟩
  -- The differential at `z` is multiplication by `2 z`.
  have hD : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ ↦ z ^ 2) z = wirtingerPartsCLM (2 * z) 0 := by
    refine HasMFDerivAt.mfderiv (HasFDerivAt.hasMFDerivAt ?_)
    refine ((hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext; simp
  have := Complex.finrank_real_complex_fact
  rw [hD]
  refine (Manifold.Orientation.outerDistortion_orientationAt_model
    o o hn hn z (z ^ 2) _).trans_le ?_
  simpa using (Orientation.outerDistortion_wirtingerPartsCLM_le_iff o zero_lt_one (2 * z) 0).2
    (by simp)

end Square

/-! ### The empty cover -/

section Empty

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)} {f : M → N}

/-- The empty family of open sets covers an empty manifold, but the supremum over it of the outer
distortions of the restrictions is not the outer distortion. -/
theorem outerDistortion_ne_iSup_of_isEmpty [IsEmpty M] (U : Empty → Opens M) :
    iSup U = ⊤ ∧ oM.outerDistortion oN f ≠
      ⨆ i, (oM.restrict (U i)).outerDistortion oN (f ∘ ((↑) : U i → M)) := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  rw [Manifold.Orientation.outerDistortion_of_isEmpty, iSup_of_empty]
  exact one_ne_zero

end Empty

end TauCeti.QuasiregularOpensExamples
