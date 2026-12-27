/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.EventuallyConst
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback.Operator
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.BranchPoint
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Puncture
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic

/-!
# Descent of the kernel of a pulled-back Cauchy–Riemann operator across branch values

Let `φ : M → N` be a surjective holomorphic map of Riemann surfaces, nowhere locally constant, with
`N` compact, such as a branched cover of closed surfaces. Let `D` be a smooth real Cauchy–Riemann
operator on a complex vector bundle `V → N`. If `t` is a section of `V` such that `t ∘ φ` is a
smooth section of `φ*V` in the kernel of `φ*D`, then `t` is smooth and `D t = 0`
(`TauCeti.IsRealCauchyRiemannOperator.contMDiff_and_eq_zero_of_sectionPullback`).

Nothing is assumed of `t` itself. Off the branch values `φ` has a holomorphic local inverse, so `t`
is `C¹` there and in the kernel of `D`. At a branch value `φ` reads as `z ↦ z ^ d` in holomorphic
charts, so in a trivialization `t (z ^ d)` is a smooth function of `z`. The derivative of `t` then
has a singularity in `Lᵖ` with `p = 2 + 2 / d > 2`, the Cauchy–Riemann equation holds weakly across
the point, and elliptic regularity applies.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Proposition
  2.5.1 and its proof.
-/

public section

noncomputable section

open Bundle Filter Metric Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-! ### The equation in the plane -/

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- The equation `∂bar w + Z w = 0`, as an identity of antilinear maps `ℂ → F`, is its value on the
tangent vector `1`. -/
private theorem complexAntilinearPartL_add_eq_zero_iff {L B : ℂ →L[ℝ] F}
    (hB : B Complex.I = -(Complex.I • B 1)) :
    complexAntilinearPartL L + B = 0 ↔
      L 1 + ContinuousLinearMap.lsmul ℝ ℂ Complex.I (L Complex.I) = -((2 : ℝ) • B 1) := by
  have h₁ : (complexAntilinearPartL L + B) 1 = 0 ↔
      L 1 + ContinuousLinearMap.lsmul ℝ ℂ Complex.I (L Complex.I) = -((2 : ℝ) • B 1) := by
    rw [add_apply, ContinuousLinearMap.complexAntilinearPartL_apply_one,
      ← smul_eq_zero_iff_right (two_ne_zero (α := ℝ)), smul_add, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, add_eq_zero_iff_eq_neg]
  rw [← h₁]
  refine ⟨fun h ↦ by rw [h, zero_apply], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hI : (complexAntilinearPartL L + B) Complex.I = 0 := by
    have := ContinuousLinearMap.complexAntilinearPartL_apply_I_smul L 1
    rw [smul_eq_mul, mul_one] at this
    rw [add_apply, this, hB, ← neg_add, ← smul_add, ← add_apply, h, smul_zero, neg_zero]
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  rw [hv, map_add, map_smul, map_smul, h, hI, smul_zero, smul_zero, add_zero, zero_apply]

/-- **The linear Cauchy–Riemann equation across a branch point.** Let `w (z₀ + ζᵈ) = U ζ` for a `C¹`
map `U` near `0`, and let `w` be a `C¹` solution of `∂bar w + Z w = 0` on a punctured disc about
`z₀`, for a smooth zeroth-order term `Z` near `z₀`. Then `w` is a smooth solution near `z₀`. -/
private theorem exists_ball_contDiffOn_of_add_pow [FiniteDimensional ℝ F] {z₀ : ℂ} {d : ℕ}
    (hd : d ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {U w : ℂ → F} (hU : ContDiffOn ℝ 1 U (ball 0 ρ))
    (hw : ∀ ζ ∈ ball 0 ρ, w (z₀ + ζ ^ d) = U ζ) {Z : ℂ → F →L[ℝ] ℂ →L[ℝ] F} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hZ : ContDiffOn ℝ ∞ Z Ω)
    (hZI : ∀ z ∈ Ω, ∀ v, Z z v Complex.I = -(Complex.I • Z z v 1))
    (hw₁ : ∀ ζ ∈ ball 0 ρ, ζ ≠ 0 → ContDiffAt ℝ 1 w (z₀ + ζ ^ d))
    (hcr : ∀ ζ ∈ ball 0 ρ, ζ ≠ 0 → complexAntilinearPartL (fderiv ℝ w (z₀ + ζ ^ d)) +
      Z (z₀ + ζ ^ d) (w (z₀ + ζ ^ d)) = 0) :
    ContDiffAt ℝ ∞ w z₀ ∧ complexAntilinearPartL (fderiv ℝ w z₀) + Z z₀ (w z₀) = 0 := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  -- Choose a radius `r` with `r ^ d ≤ ε`.
  set r := min (ρ / 2) (min 1 ε)
  have hr : 0 < r := lt_min (half_pos hρ) (lt_min one_pos hε)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hrε : r ^ d ≤ ε := (pow_le_of_le_one hr.le ((min_le_right _ _).trans (min_le_left _ _))
    hd).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbΩ : ball z₀ (r ^ d) ⊆ Ω := (ball_subset_ball hrε).trans hεΩ
  let J : ℂ → F → F →L[ℝ] F := fun _ _ ↦ ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let η : ℂ → F → F := fun z v ↦ -((2 : ℝ) • Z z v 1)
  -- Every point of the punctured disc is `z₀ + ζᵈ` for some `ζ ≠ 0`.
  have hsub : ∀ z ∈ ball z₀ (r ^ d) \ {z₀}, ∃ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 ∧ z₀ + ζ ^ d = z := by
    intro z hz
    have h := hz.1
    rw [← image_add_pow_ball hd z₀ hr.le] at h
    obtain ⟨ζ, hζ, rfl⟩ := h
    exact ⟨ζ, ball_subset_ball hrρ.le hζ, fun h0 ↦ hz.2 (by simp [h0, hd]), rfl⟩
  have hc : ContDiffOn ℝ 1 w (ball z₀ (r ^ d) \ {z₀}) := fun z hz ↦ by
    obtain ⟨ζ, hζ, h0, rfl⟩ := hsub z hz
    exact (hw₁ ζ hζ h0).contDiffWithinAt
  have heq : ∀ z ∈ ball z₀ (r ^ d) \ {z₀},
      fderiv ℝ w z 1 + J z (w z) (fderiv ℝ w z Complex.I) = η z (w z) := fun z hz ↦ by
    have hzΩ := hbΩ hz.1
    obtain ⟨ζ, hζ, h0, rfl⟩ := hsub z hz
    exact (complexAntilinearPartL_add_eq_zero_iff (hZI _ hzΩ _)).1 (hcr ζ hζ h0)
  have hη : ContDiffOn ℝ ∞ (fun x : ℂ × F ↦ η x.1 x.2) (Ω ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun x : ℂ × F ↦ Z x.1) (Ω ×ˢ univ) :=
      hZ.comp contDiffOn_fst fun x hx ↦ hx.1
    exact (((h.clm_apply contDiffOn_snd).clm_apply contDiffOn_const).const_smul (2 : ℝ)).neg
  have hweak := isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq hd hr hrρ hU hw
    (isWeakCauchyRiemannOn_of_contDiffOn (p := 2)
      (Ω := ⟨ball z₀ (r ^ d) \ {z₀}, isOpen_ball.sdiff isClosed_singleton⟩) hc heq)
  have hp : (2 : ENNReal) < ENNReal.ofReal (2 + 2 / d) := by
    have h : (0 : ℝ) < 2 / d := div_pos two_pos hd₀
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (add_pos two_pos h)]
    exact lt_add_of_pos_right 2 h
  have hrd : 0 < r ^ d := pow_pos hr d
  obtain ⟨hs, he⟩ := contDiffOn_ball_and_fderiv_apply_one_add_eq_of_isWeakCauchyRiemannOn
    (ℓ := ⊤) (J := J) (η := η) le_top hp hrd le_rfl (hΩ.prod isOpen_univ) contDiffOn_const hη
    (fun z hz ↦ ⟨hbΩ hz, mem_univ _⟩)
    (fun z _ v ↦ by simp [J, smul_smul]) hc heq hweak
  exact ⟨hs.contDiffAt (ball_mem_nhds _ hrd),
    (complexAntilinearPartL_add_eq_zero_iff (hZI _ hz₀ _)).2 (he z₀ (mem_ball_self hrd))⟩

end Plane

/-! ### Descent -/

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [∀ y, ContinuousSMul ℂ (V y)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealDescent : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] {φ : C^∞⟮𝓘(ℝ, ℂ), M; 𝓘(ℝ, ℂ), N⟯}
  {D : (Π y : N, V y) → Π y : N, TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y}

/-- **Descent at a point where the cover is unbranched.** If `φ` is a local biholomorphism at `x`
and `t ∘ φ` is a smooth section of `φ*V` in the kernel of `φ*D`, then `t` is `C¹` at `φ x` and
`D t = 0` there. -/
private theorem contMDiffAt_one_and_eq_zero_of_isLocalDiffeomorphAt
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
    {t : ∀ y, V y}
    (ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (φ x) (t (φ x)))
    (h0 : cauchyRiemannOperatorPullback F (ofComplexManifold ℂ M) φ D (sectionPullback φ t) = 0)
    {x : M} (hx : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 φ x) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y)) (φ x) ∧
      D t (φ x) = 0 := by
  have hxR : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ x := hx.restrictScalars ℝ
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y))
      (φ x) := by
    refine (((ht _).of_le (by simp)).comp _ hxR.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [hxR.localInverse_eventuallyEq_right] with y hy
    simp only [Function.comp_apply, id_eq] at hy ⊢
    rw [hy]
  refine ⟨hc, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have h := hD.cauchyRiemannOperatorPullback_sectionPullback (hφ.isPseudoholomorphicAt x)
    (hc.mdifferentiableAt one_ne_zero)
  -- The differential of `φ` at `x` is onto.
  obtain ⟨v, rfl⟩ := (hxR.isInvertible_mfderiv one_ne_zero).surjective w
  have hv := congrArg (fun T ↦ T v) ((congrFun h0 x).symm.trans h)
  exact (formPullback_apply (D t) x v).symm.trans hv.symm

/-- **The kernel of a pulled-back Cauchy–Riemann operator descends.** Let `φ : M → N` be a
surjective holomorphic map of Riemann surfaces, nowhere locally constant, with `N` compact, and let
`D` be a smooth real Cauchy–Riemann operator on `V → N`. If the pullback `t ∘ φ` of a section `t` of
`V`, not assumed to be continuous, is a smooth section of `φ*V` with `φ*D (t ∘ φ) = 0`, then `t` is
smooth and `D t = 0`, also at the branch values of `φ`. -/
theorem IsRealCauchyRiemannOperator.contMDiff_and_eq_zero_of_sectionPullback [CompactSpace N]
    [T2Space N] (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ N) D)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hφ : IsPseudoholomorphic (ofComplexManifold ℂ M) (ofComplexManifold ℂ N) φ)
    (hφs : Function.Surjective φ) (hne : ∀ x, ¬ EventuallyConst φ (𝓝 x)) {t : ∀ y, V y}
    (ht : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (E := (φ : M → N) *ᵖ V) x (sectionPullback φ t x))
    (h0 : cauchyRiemannOperatorPullback F (ofComplexManifold ℂ M) φ D (sectionPullback φ t) = 0) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (t y)) ∧ D t = 0 := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := N) (F := F) (V := V)
  have hhol := isPseudoholomorphic_ofComplexManifold_iff.1 hφ
  have ht' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun x ↦
      TotalSpace.mk' F (φ x) (t (φ x)) := by
    simpa only [sectionPullback_apply] using (Pullback.contMDiff_mk_iff φ φ.contMDiff).1 ht
  have hreg (x : M) (hx : RiemannSurface.localMultiplicity φ x = 1) :=
    contMDiffAt_one_and_eq_zero_of_isLocalDiffeomorphAt hD hφ ht' h0
      ((RiemannSurface.localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall hhol)).1 hx)
  -- In each chart `t` is a smooth solution of the coordinate equation.
  have key (i : Fin A.n) (z₀ : ℂ) (hz₀ : z₀ ∈ A.image i) : ContDiffAt ℝ ∞ (A.coord i t) z₀ ∧
      complexAntilinearPartL (fderiv ℝ (A.coord i t) z₀) +
        A.chartZeroOrder D i z₀ (A.coord i t z₀) = 0 := by
    have hy₀ := A.symm_mem_dom hz₀
    obtain ⟨x₀, hx₀⟩ := hφs ((A.chart i).symm z₀)
    have hxi : φ x₀ ∈ A.dom i := hx₀ ▸ hy₀
    have hzt := A.image_subset_target_inter_preimage_baseSet i hz₀
    -- A chart `e` centred at `x₀` in which `φ` is `ζ ↦ z₀ + ζᵈ`.
    have hW : {x | x ≠ x₀ → RiemannSurface.localMultiplicity φ x = 1} ∩ φ ⁻¹' A.dom i ∈ 𝓝 x₀ :=
      inter_mem (eventually_nhdsWithin_iff.1
        (RiemannSurface.eventually_localMultiplicity_eq_one (.of_forall hhol) (hne x₀)))
        (φ.contMDiff.continuous.continuousAt ((A.isOpen_dom i).mem_nhds hxi))
    obtain ⟨e, he, hxe, he0, heW, hpow⟩ :=
      RiemannSurface.exists_chart_eq_pow_localMultiplicity (.of_forall hhol) (hne x₀)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (A.center i))
        (A.dom_subset_chart_source i hxi) hW
    set d := RiemannSurface.localMultiplicity φ x₀
    have hd : d ≠ 0 :=
      ((RiemannSurface.localMultiplicity_pos_iff (.of_forall hhol)).2 (hne x₀)).ne'
    obtain ⟨ρ, hρ, hρe⟩ := Metric.isOpen_iff.1 e.open_target 0 (he0 ▸ e.map_source hxe)
    have hchart (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) :
        (A.chart i).symm (z₀ + ζ ^ d) = φ (e.symm ζ) := by
      have h := (hpow _ (e.map_target (hρe hζ))).2
      have hz : A.chart i (φ x₀) = z₀ := by rw [hx₀, (A.chart i).right_inv hzt.1]
      rw [e.right_inv (hρe hζ), sub_eq_iff_eq_add'] at h
      rw [← hz, ← (A.chart i).left_inv (hpow _ (e.map_target (hρe hζ))).1]
      exact congrArg (A.chart i).symm h.symm
    have hdom (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) : φ (e.symm ζ) ∈ A.dom i :=
      (heW (e.map_target (hρe hζ))).2
    have hmem (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) : z₀ + ζ ^ d ∈ A.image i := by
      refine A.mem_image.2 ⟨_, hdom ζ hζ, ?_⟩
      have h := (hpow _ (e.map_target (hρe hζ))).2
      have hz : A.chart i (φ x₀) = z₀ := by rw [hx₀, (A.chart i).right_inv hzt.1]
      rw [e.right_inv (hρe hζ), sub_eq_iff_eq_add'] at h
      exact h.trans (congrArg (· + ζ ^ d) hz)
    have hone (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) (h : ζ ≠ 0) :
        RiemannSurface.localMultiplicity φ (e.symm ζ) = 1 := by
      refine (heW (e.map_target (hρe hζ))).1 fun hx ↦ h ?_
      rw [← e.right_inv (hρe hζ), hx, he0]
    have hdiff (ζ : ℂ) (hζ : ζ ∈ ball 0 ρ) (h : ζ ≠ 0) :
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 (fun y ↦ TotalSpace.mk' F y (t y))
          ((A.chart i).symm (z₀ + ζ ^ d)) :=
      hchart ζ hζ ▸ (hreg _ (hone ζ hζ h)).1
    refine exists_ball_contDiffOn_of_add_pow hd hρ
      (U := fun ζ ↦ (A.triv i ⟨φ (e.symm ζ), t (φ (e.symm ζ))⟩).2) ?_ (fun ζ hζ ↦ ?_)
      (A.image i).isOpen hz₀ (A.contDiffOn_chartZeroOrder_image hD hDs i) (fun z hz v ↦ ?_)
      (fun ζ hζ h ↦ ?_) (fun ζ hζ h ↦ ?_)
    · -- The reading of `t ∘ φ` in the chart `e` is `C¹`.
      have hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm e.target := by
        simpa only [modelWithCornersSelf_restrictScalars] using
          (contMDiffOn_symm_of_mem_maximalAtlas he).restrictScalars ℝ
      have h₁ := ((A.triv i).contMDiffOn (n := 1) (IB := 𝓘(ℝ, ℂ))).comp
        ((ht'.of_le (by simp)).comp_contMDiffOn (hes.mono hρe))
        fun ζ hζ ↦ (A.triv i).mem_source.2 (A.dom_subset_baseSet i (hdom ζ hζ))
      exact contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h₁)
    · rw [A.coord_def, hchart ζ hζ]
    · simpa only [smul_eq_mul, mul_one] using A.chartZeroOrder_apply_I_smul hD hz v 1
    · have hb := A.dom_subset_baseSet i (A.symm_mem_dom (hmem ζ hζ))
      have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (A.chart i).symm (z₀ + ζ ^ d) :=
        (contMDiffOn_chart_symm (x := A.center i)).contMDiffAt ((A.chart i).open_target.mem_nhds
          (A.image_subset_target_inter_preimage_baseSet i (hmem ζ hζ)).1)
      exact contMDiffAt_iff_contDiffAt.1
        ((((A.triv i).contMDiffAt_section_iff hb).1 (hdiff ζ hζ h)).comp _ hs
          |>.congr_of_eventuallyEq (.of_forall fun y ↦ A.coord_def i t y))
    · rw [← A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD (hmem ζ hζ)
        ((hdiff ζ hζ h).mdifferentiableAt one_ne_zero)]
      have h0' : D t ((A.chart i).symm (z₀ + ζ ^ d)) = 0 := hchart ζ hζ ▸ (hreg _ (hone ζ hζ h)).2
      exact A.tangentHom.coord_eq_zero (by rw [A.image_tangentHom]; exact hmem ζ hζ) h0'
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) ∞ fun y ↦ TotalSpace.mk' F y (t y) :=
    A.contMDiff_of_forall_contDiffOn_coord fun i z hz ↦ (key i z hz).1.contDiffWithinAt
  refine ⟨hs, A.tangentHom.eq_of_forall_eqOn_coord fun (i : Fin A.n) z hz ↦ ?_⟩
  rw [A.image_tangentHom] at hz
  rw [A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hs _).mdifferentiableAt (by simp)), (key i z hz).2]
  exact (A.tangentHom.coord_zero i (by rwa [A.image_tangentHom])).symm

end TauCeti
