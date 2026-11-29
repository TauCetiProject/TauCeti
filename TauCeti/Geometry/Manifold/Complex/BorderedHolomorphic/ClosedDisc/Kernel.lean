/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Boundary
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The smooth scalar Cauchy–Riemann kernel on the bordered unit disc

The bordered disc with Cayley charts has its ordinary holomorphic structure on the interior.
For the scalar boundary line of half-twist (k), holomorphic functions smooth up to the boundary
are exactly the conjugate-reciprocal polynomials given by the Fourier classification. The
equivalence is evaluation in the original complex coordinate, and the real dimension is
`(k + 1).toNat`.
-/

public noncomputable section

open Function Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology Complex.UnitDisc TauCeti.ComplexManifold ComplexConjugate

namespace Complex.UnitClosedDisc

open TauCeti

local notation "U" => unitBallOpens ℂ
local notation "IntD" => borderedInterior 𝕔𝔻

private def interiorHomeomorph : IntD ≃ₜ U where
  toFun x := ⟨(x.val : ℂ), mem_unitBallOpens.2 (mem_borderedInterior_iff.1 x.property)⟩
  invFun z := ⟨mk (z : ℂ) (mem_unitBallOpens.1 z.property).le,
    mem_borderedInterior_iff.2 (mem_unitBallOpens.1 z.property)⟩
  left_inv x := Subtype.ext (Complex.UnitClosedDisc.coe_injective rfl)
  right_inv z := Subtype.ext rfl
  continuous_toFun := (continuous_coe.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : U ↦ mk (z : ℂ) (mem_unitBallOpens.1 z.property).le) := by
      apply isEmbedding_coe.isInducing.continuous_iff.2
      have hcoe : (UnitClosedDisc.coe ∘
          (fun z : U ↦ mk (z : ℂ) (mem_unitBallOpens.1 z.property).le)) = Subtype.val :=
        funext fun z ↦ coe_mk _ _
      exact hcoe.symm ▸ continuous_subtypeVal
    exact h.subtype_mk _

private theorem extChartAt_comp_interiorHomeomorph_symm (x : IntD) (z : U) :
    extChartAt 𝓘(ℂ) x (interiorHomeomorph.symm z) =
      I * (chartCenter x.val - z.val) / (chartCenter x.val + z.val) := by
  rw [extChartAt_coe, comp_apply, modelWithCornersSelf_coe, id_eq, chartAt_borderedInterior_apply,
    chartAt_eq, coe_cayleyChart_apply]
  rfl

/-- The ordinary open unit disc is biholomorphic to the interior of the bordered unit disc,
by the identity on the underlying complex coordinates. -/
def borderedInteriorDiffeomorphUnitBall : IntD ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U where
  toEquiv := interiorHomeomorph.toEquiv
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (n := ω) U interiorHomeomorph.toEquiv).1
      (contMDiff_coe_borderedInterior (n := ω))
  contMDiff_invFun z := by
    let x : IntD := interiorHomeomorph.symm z
    refine contMDiffAt_iff_target.2 ⟨interiorHomeomorph.symm.continuous.continuousAt, ?_⟩
    have hz : chartCenter x.val + (z : ℂ) ≠ 0 := by
      intro h
      have h' := congrArg norm (eq_neg_of_add_eq_zero_right h)
      rw [norm_neg, norm_chartCenter] at h'
      exact (mem_unitBallOpens.1 z.property).ne h'
    have h := contDiffAt_I_mul_sub_div_add (n := ω) (chartCenter x.val) hz
    have ha := (contMDiffAt_iff_contDiffAt.2 h).comp z contMDiff_subtypeVal.contMDiffAt
    exact ha.congr_of_eventuallyEq
      (Eventually.of_forall (extChartAt_comp_interiorHomeomorph_symm x))

@[simp]
theorem coe_borderedInteriorDiffeomorphUnitBall (x : IntD) :
    (borderedInteriorDiffeomorphUnitBall x : ℂ) = (x.val : ℂ) :=
  (rfl)

@[simp]
theorem coe_borderedInteriorDiffeomorphUnitBall_symm (z : U) :
    ((borderedInteriorDiffeomorphUnitBall.symm z).val : ℂ) = (z : ℂ) :=
  (rfl)

end Complex.UnitClosedDisc

namespace TauCeti

open _root_.Complex Complex.UnitClosedDisc SmoothAlmostComplexStructure

local notation "U" => unitBallOpens ℂ
local notation "IntD" => borderedInterior 𝕔𝔻

private theorem eq_zpow_mul_conj_iff_exists_real_mul_halfPower {w v : ℂ}
    (hw : ‖w‖ = 1) (k : ℤ) :
    v = w ^ k * conj v ↔ ∃ a : ℝ, v = w ^ ((k : ℂ) / 2) * (a : ℂ) := by
  let r := w ^ ((k : ℂ) / 2)
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  have hr : ‖r‖ = 1 := by
    rw [show r = w ^ ((k : ℂ) / 2) from rfl, norm_cpow_of_ne_zero hw₀, hw]
    simp
  have hr₀ : r ≠ 0 := norm_ne_zero_iff.1 (hr.trans_ne one_ne_zero)
  have hr₂ : r * r = w ^ k := by
    rw [← pow_two]
    change (w ^ ((k : ℂ) / 2)) ^ (2 : ℕ) = w ^ k
    rw [← cpow_ofNat_mul, show (2 : ℂ) * ((k : ℂ) / 2) = (k : ℂ) by ring, cpow_intCast]
  have hconj : conj r = r⁻¹ := (inv_eq_conj hr).symm
  constructor
  · intro h
    have hc : conj (r⁻¹ * v) = r⁻¹ * v := calc
      _ = r * conj v := by rw [map_mul, map_inv₀, hconj, inv_inv]
      _ = r⁻¹ * ((r * r) * conj v) := by
        rw [← mul_assoc (r⁻¹), ← mul_assoc (r⁻¹), inv_mul_cancel₀ hr₀, one_mul]
      _ = r⁻¹ * v := congrArg (r⁻¹ * ·) ((congrArg (· * conj v) hr₂).trans h.symm)
    obtain ⟨a, ha⟩ := conj_eq_iff_real.1 hc
    exact ⟨a, by rw [← ha, ← mul_assoc, mul_inv_cancel₀ hr₀, one_mul]⟩
  · rintro ⟨a, rfl⟩
    change r * (a : ℂ) = w ^ k * conj (r * (a : ℂ))
    rw [← hr₂, map_mul, hconj, conj_ofReal, mul_assoc r r (r⁻¹ * (a : ℂ)),
      ← mul_assoc r r⁻¹, mul_inv_cancel₀ hr₀, one_mul]

/-- The fixed-line equation on the circle is precisely membership in the real line transported
by the actual half-twist trivialization, read in the scalar coordinate. -/
theorem eq_zpow_mul_conj_iff_exists_halfTwistFiber (k : ℤ) {z : 𝕔𝔻}
    (hz : ‖(z : ℂ)‖ = 1) (v : ℂ) :
    v = (z : ℂ) ^ k * conj v ↔
      ∃ a : ℝ, v = ((halfTwistIso k).hom.fiberMap z (fun _ : Fin 1 ↦ (a : ℂ))) (0 : Fin 1) := by
  rw [eq_zpow_mul_conj_iff_exists_real_mul_halfPower hz,
    fiberMap_halfTwistIso_hom_of_norm_eq_one k hz]
  rfl

/-- The real subspace of functions smooth on the bordered disc, holomorphic on its interior,
and with boundary values on the half-twist line of exponent `k`. -/
def smoothUnitClosedDiscKernel (k : ℤ) : Submodule ℝ (𝕔𝔻 → ℂ) where
  carrier := {g | ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ g ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g ∘ (Subtype.val : IntD → 𝕔𝔻)) ∧
    ∀ z : 𝕔𝔻, ‖(z : ℂ)‖ = 1 → g z = (z : ℂ) ^ k * conj (g z)}
  add_mem' {g h} hg hh := ⟨hg.1.add hh.1, hg.2.1.add hh.2.1, fun z hz ↦ by
    rw [Pi.add_apply, map_add, mul_add, ← hg.2.2 z hz, ← hh.2.2 z hz]⟩
  zero_mem' := ⟨contMDiff_const, mdifferentiable_const, fun _ _ ↦ by simp⟩
  smul_mem' c g hg := by
    refine ⟨((c • ContinuousLinearMap.id ℝ ℂ).contMDiff).comp hg.1, ?_, fun z hz ↦ ?_⟩
    · exact ((((c : ℂ) • ContinuousLinearMap.id ℂ ℂ).contMDiff (n := 1)).mdifferentiable
        one_ne_zero).comp hg.2.1
    · rw [Pi.smul_apply, Complex.real_smul, map_mul, conj_ofReal, mul_left_comm, ← hg.2.2 z hz]

/-- Membership in the smooth scalar kernel, expressed in holomorphic interior coordinates
and the boundary fixed-line equation. -/
theorem mem_smoothUnitClosedDiscKernel_iff {k : ℤ} {g : 𝕔𝔻 → ℂ} :
    g ∈ smoothUnitClosedDiscKernel k ↔ ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ g ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g ∘ (Subtype.val : IntD → 𝕔𝔻)) ∧
      ∀ z : 𝕔𝔻, ‖(z : ℂ)‖ = 1 → g z = (z : ℂ) ^ k * conj (g z) :=
  Iff.rfl

/-- A smooth function belongs to the kernel precisely when its native `∂bar` vanishes on the
interior and its boundary values lie on the actual half-twist real line. -/
theorem mem_smoothUnitClosedDiscKernel_iff_dbarFunction_eq_zero {k : ℤ} {g : 𝕔𝔻 → ℂ}
    (hg : ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ g) :
    g ∈ smoothUnitClosedDiscKernel k ↔
      (∀ x : IntD, (ofComplexManifold ℂ IntD).dbarFunction (g ∘ (Subtype.val : IntD → 𝕔𝔻)) x = 0) ∧
      ∀ z : 𝕔𝔻, z ∉ (borderedInterior 𝕔𝔻 : Set 𝕔𝔻) →
        ∃ a : ℝ, g z = ((halfTwistIso k).hom.fiberMap z (fun _ : Fin 1 ↦ (a : ℂ))) (0 : Fin 1) := by
  rw [mem_smoothUnitClosedDiscKernel_iff, and_iff_right hg]
  have hr : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ (Subtype.val : IntD → 𝕔𝔻)) := by
    have h := (hg.comp contMDiff_subtypeVal).comp
      (borderedInteriorDiffeomorph (M := 𝕔𝔻) ∞).contMDiff
    simpa only [Function.comp_assoc, coe_borderedInteriorDiffeomorph, Function.comp_id] using
      h.mdifferentiable (by simp)
  exact Iff.and
    (forall_congr' fun x ↦ (dbarFunction_ofComplexManifold_eq_zero_iff (hr x)).symm)
    (forall_congr' fun z ↦
      ⟨fun h hz ↦ (eq_zpow_mul_conj_iff_exists_halfTwistFiber k
          (notMem_borderedInterior_iff.1 hz) (g z)).1 (h (notMem_borderedInterior_iff.1 hz)),
        fun h hz ↦ (eq_zpow_mul_conj_iff_exists_halfTwistFiber k hz (g z)).2
          (h (notMem_borderedInterior_iff.2 hz))⟩)

private theorem mem_unitDiscCauchyRiemannKernel_of_smooth {k : ℤ} {g : 𝕔𝔻 → ℂ}
    (hg : g ∈ smoothUnitClosedDiscKernel k) :
    g ∘ homeomorphClosedBall.symm ∈ unitDiscCauchyRiemannKernel k := by
  obtain ⟨hg, hgi, hgb⟩ := mem_smoothUnitClosedDiscKernel_iff.1 hg
  let f : Metric.closedBall (0 : ℂ) 1 → ℂ := g ∘ homeomorphClosedBall.symm
  let u : ℂ → ℂ := Subtype.val.extend f 0
  have hu (z : Metric.closedBall (0 : ℂ) 1) : u z.val = f z :=
    Subtype.val_injective.extend_apply f 0 z
  let e := borderedInteriorDiffeomorphUnitBall
  have hU : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 ((g ∘ (Subtype.val : IntD → 𝕔𝔻)) ∘ e.symm) :=
    (hgi.comp (e.symm.contMDiff.mdifferentiable (by simp))).contMDiff
  obtain ⟨u', hu', hu'e⟩ := hU.exists_contDiffOn_extend
  refine mem_unitDiscCauchyRiemannKernel_iff.2 ⟨u, ⟨?_, ?_⟩, ?_, funext hu⟩
  · rw [← coe_unitBallOpens ℂ]
    apply (hu'.differentiableOn one_ne_zero).congr
    intro z hz
    let w : U := ⟨z, hz⟩
    let q : Metric.closedBall (0 : ℂ) 1 :=
      ⟨z, ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 hz)⟩
    have he : (e.symm w).val = homeomorphClosedBall.symm q :=
      Complex.UnitClosedDisc.coe_injective ((coe_borderedInteriorDiffeomorphUnitBall_symm w).trans
        (coe_homeomorphClosedBall_symm q).symm)
    exact (hu q).trans ((congrArg g he.symm).trans (hu'e w).symm)
  · rw [closure_ball (0 : ℂ) one_ne_zero, continuousOn_iff_continuous_domRestrict,
      show (Metric.closedBall (0 : ℂ) 1).domRestrict u = f from funext hu]
    exact hg.continuous.comp homeomorphClosedBall.symm.continuous
  · intro w hw
    let z : Metric.closedBall (0 : ℂ) 1 := ⟨w, sphere_subset_closedBall hw⟩
    let q := homeomorphClosedBall.symm z
    have hq : (q : ℂ) = w := coe_homeomorphClosedBall_symm z
    have h := hgb q (by rw [hq]; simpa only [mem_sphere, dist_zero_right] using hw)
    rw [hq] at h
    exact (hu z).trans (h.trans (congrArg (fun v ↦ w ^ k * conj v) (hu z).symm))

private theorem polynomial_mem_smoothUnitClosedDiscKernel {k : ℤ} {p : Polynomial ℂ}
    (hp : p ∈ conjReciprocalPolynomials k) :
    (fun z : 𝕔𝔻 ↦ p.eval (z : ℂ)) ∈ smoothUnitClosedDiscKernel k := by
  refine mem_smoothUnitClosedDiscKernel_iff.2 ⟨?_, ?_, fun z hz ↦ eval_eq_zpow_mul_conj_eval hp hz⟩
  · have h : ContDiff ℂ ∞ (fun z ↦ p.eval z) := p.differentiable.contDiff
    exact (h.restrict_scalars ℝ).contMDiff.comp contMDiff_coe
  · exact (mdifferentiable_iff_differentiable.2 p.differentiable).comp
      ((contMDiff_coe_borderedInterior (n := 1)).mdifferentiable one_ne_zero)

private theorem mem_smoothUnitClosedDiscKernel_of_fourier {k : ℤ}
    {f : Metric.closedBall (0 : ℂ) 1 → ℂ} (hf : f ∈ unitDiscCauchyRiemannKernel k) :
    f ∘ homeomorphClosedBall ∈ smoothUnitClosedDiscKernel k := by
  obtain ⟨p, hp, rfl⟩ := mem_unitDiscCauchyRiemannKernel_iff_exists_eval.1 hf
  have he : (fun z : Metric.closedBall (0 : ℂ) 1 ↦ p.eval (z : ℂ)) ∘ homeomorphClosedBall =
      fun z : 𝕔𝔻 ↦ p.eval (z : ℂ) :=
    funext fun z ↦ congrArg p.eval (coe_homeomorphClosedBall z)
  exact he.symm ▸ polynomial_mem_smoothUnitClosedDiscKernel hp

/-- Reading a smooth solution on the metric closed ball gives the real-linear Fourier kernel
equivalence. Both directions preserve the value in the original complex coordinate. -/
def smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel (k : ℤ) :
    smoothUnitClosedDiscKernel k ≃ₗ[ℝ] unitDiscCauchyRiemannKernel k where
  toFun g :=
    ⟨g.val ∘ homeomorphClosedBall.symm, mem_unitDiscCauchyRiemannKernel_of_smooth g.property⟩
  invFun f := ⟨f.val ∘ homeomorphClosedBall, mem_smoothUnitClosedDiscKernel_of_fourier f.property⟩
  left_inv g :=
    Subtype.ext (funext fun z ↦ congrArg g.val (homeomorphClosedBall.symm_apply_apply z))
  right_inv f :=
    Subtype.ext (funext fun z ↦ congrArg f.val (homeomorphClosedBall.apply_symm_apply z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel_apply {k : ℤ}
    (g : smoothUnitClosedDiscKernel k) (z : Metric.closedBall (0 : ℂ) 1) :
    (smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel k g :
      Metric.closedBall (0 : ℂ) 1 → ℂ) z = g.val (homeomorphClosedBall.symm z) :=
  (rfl)

@[simp]
theorem smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel_symm_apply {k : ℤ}
    (f : unitDiscCauchyRiemannKernel k) (z : 𝕔𝔻) :
    ((smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel k).symm f : 𝕔𝔻 → ℂ) z =
      f.val (homeomorphClosedBall z) :=
  (rfl)

/-- Conjugate-reciprocal polynomial evaluation gives all smooth solutions on the bordered disc. -/
def conjReciprocalPolynomialsEquivSmoothUnitClosedDiscKernel (k : ℤ) :
    conjReciprocalPolynomials k ≃ₗ[ℝ] smoothUnitClosedDiscKernel k :=
  (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel k).trans
    (smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel k).symm

@[simp]
theorem conjReciprocalPolynomialsEquivSmoothUnitClosedDiscKernel_apply {k : ℤ}
    (p : conjReciprocalPolynomials k) (z : 𝕔𝔻) :
    (conjReciprocalPolynomialsEquivSmoothUnitClosedDiscKernel k p : 𝕔𝔻 → ℂ) z =
      (p : Polynomial ℂ).eval (z : ℂ) := by
  change (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel k p :
    Metric.closedBall (0 : ℂ) 1 → ℂ) (homeomorphClosedBall z) = _
  rw [conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel_apply, coe_homeomorphClosedBall]

instance finiteDimensional_smoothUnitClosedDiscKernel (k : ℤ) :
    FiniteDimensional ℝ (smoothUnitClosedDiscKernel k) :=
  (smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel k).symm.finiteDimensional

/-- The real dimension of the smooth half-twist kernel is `(k + 1).toNat`, including all
negative twists. -/
theorem finrank_smoothUnitClosedDiscKernel (k : ℤ) :
    Module.finrank ℝ (smoothUnitClosedDiscKernel k) = (k + 1).toNat :=
  (smoothUnitClosedDiscKernelEquivUnitDiscCauchyRiemannKernel k).finrank_eq.trans
    (finrank_unitDiscCauchyRiemannKernel k)

end TauCeti
