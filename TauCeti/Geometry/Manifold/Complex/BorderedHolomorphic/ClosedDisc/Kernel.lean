/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Boundary
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The smooth scalar Cauchy–Riemann kernel on the bordered unit disc

The bordered disc with Cayley charts has its ordinary holomorphic structure on the interior.
For the scalar boundary line of half-twist `k`, holomorphic functions smooth up to the boundary
are exactly the conjugate-reciprocal polynomials given by the Fourier classification
(`TauCeti.mem_smoothUnitClosedDiscCauchyRiemannKernel_iff_exists_eval`). The equivalence
`TauCeti.conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel` is evaluation in
the original complex coordinate, and the real dimension is `(k + 1).toNat`.
-/

public noncomputable section

open Function Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology Complex.UnitDisc TauCeti.ComplexManifold ComplexConjugate

namespace TauCeti

open _root_.Complex Complex.UnitClosedDisc SmoothAlmostComplexStructure

local notation "U" => unitBallOpens ℂ
local notation "IntD" => borderedInterior 𝕔𝔻

/-- The real subspace of functions smooth on the bordered disc, holomorphic on its interior,
and with boundary values on the half-twist line of exponent `k`. -/
def smoothUnitClosedDiscCauchyRiemannKernel (k : ℤ) : Submodule ℝ (𝕔𝔻 → ℂ) where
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
@[simp]
theorem mem_smoothUnitClosedDiscCauchyRiemannKernel_iff {k : ℤ} {g : 𝕔𝔻 → ℂ} :
    g ∈ smoothUnitClosedDiscCauchyRiemannKernel k ↔
      ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ g ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g ∘ (Subtype.val : IntD → 𝕔𝔻)) ∧
      ∀ z : 𝕔𝔻, ‖(z : ℂ)‖ = 1 → g z = (z : ℂ) ^ k * conj (g z) :=
  Iff.rfl

/-- Two elements of the smooth scalar kernel are equal when their values agree everywhere. -/
@[ext]
theorem smoothUnitClosedDiscCauchyRiemannKernel.ext {k : ℤ}
    {f g : smoothUnitClosedDiscCauchyRiemannKernel k}
    (h : ∀ z, (f : 𝕔𝔻 → ℂ) z = (g : 𝕔𝔻 → ℂ) z) : f = g :=
  Subtype.ext (_root_.funext h)

/-- A smooth function belongs to the kernel precisely when its native `∂bar` vanishes on the
interior and its boundary values lie on the actual half-twist real line. -/
theorem mem_smoothUnitClosedDiscCauchyRiemannKernel_iff_dbarFunction_eq_zero_and_exists_eq_fiberMap
    {k : ℤ} {g : 𝕔𝔻 → ℂ} :
    g ∈ smoothUnitClosedDiscCauchyRiemannKernel k ↔
      ContMDiff closedUpperHalfPlaneModel 𝓘(ℝ, ℂ) ∞ g ∧
      (∀ x : IntD, (ofComplexManifold ℂ IntD).dbarFunction (g ∘ (Subtype.val : IntD → 𝕔𝔻)) x = 0) ∧
      ∀ z : 𝕔𝔻, z ∉ (borderedInterior 𝕔𝔻 : Set 𝕔𝔻) →
        ∃ a : ℝ, g z = ((halfTwistIso k).hom.fiberMap z (fun _ : Fin 1 ↦ (a : ℂ))) (0 : Fin 1) := by
  rw [mem_smoothUnitClosedDiscCauchyRiemannKernel_iff]
  refine and_congr_right fun hg ↦ ?_
  have hr : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ (Subtype.val : IntD → 𝕔𝔻)) := by
    have h := (hg.comp contMDiff_subtypeVal).comp
      (borderedInteriorDiffeomorph (M := 𝕔𝔻) ∞).contMDiff
    simpa only [Function.comp_assoc, coe_borderedInteriorDiffeomorph, Function.comp_id] using
      h.mdifferentiable (by simp)
  exact Iff.and
    (forall_congr' fun x ↦ (dbarFunction_ofComplexManifold_eq_zero_iff (hr x)).symm)
    (forall_congr' fun z ↦
      ⟨fun h hz ↦ (eq_zpow_mul_conj_iff_exists_eq_fiberMap_halfTwistIso_hom k
          (notMem_borderedInterior_iff.1 hz) (g z)).1 (h (notMem_borderedInterior_iff.1 hz)),
        fun h hz ↦ (eq_zpow_mul_conj_iff_exists_eq_fiberMap_halfTwistIso_hom k hz (g z)).2
          (h (notMem_borderedInterior_iff.2 hz))⟩)

private theorem mem_unitDiscCauchyRiemannKernel_of_smooth {k : ℤ} {g : 𝕔𝔻 → ℂ}
    (hg : g ∈ smoothUnitClosedDiscCauchyRiemannKernel k) :
    g ∘ homeomorphClosedBall.symm ∈ unitDiscCauchyRiemannKernel k := by
  obtain ⟨hg, hgi, hgb⟩ := mem_smoothUnitClosedDiscCauchyRiemannKernel_iff.1 hg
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

/-- Evaluation of a conjugate-reciprocal polynomial of degree at most `k` is a smooth solution
on the bordered disc. -/
theorem polynomial_mem_smoothUnitClosedDiscCauchyRiemannKernel {k : ℤ} {p : Polynomial ℂ}
    (hp : p ∈ conjReciprocalPolynomials k) :
    (fun z : 𝕔𝔻 ↦ p.eval (z : ℂ)) ∈ smoothUnitClosedDiscCauchyRiemannKernel k := by
  refine mem_smoothUnitClosedDiscCauchyRiemannKernel_iff.2
    ⟨?_, ?_, fun z hz ↦ eval_eq_zpow_mul_conj_eval hp hz⟩
  · have h : ContDiff ℂ ∞ (fun z ↦ p.eval z) := p.differentiable.contDiff
    exact (h.restrict_scalars ℝ).contMDiff.comp contMDiff_coe
  · exact (mdifferentiable_iff_differentiable.2 p.differentiable).comp
      ((contMDiff_coe_borderedInterior (n := 1)).mdifferentiable one_ne_zero)

private theorem mem_smoothUnitClosedDiscCauchyRiemannKernel_of_fourier {k : ℤ}
    {f : Metric.closedBall (0 : ℂ) 1 → ℂ} (hf : f ∈ unitDiscCauchyRiemannKernel k) :
    f ∘ homeomorphClosedBall ∈ smoothUnitClosedDiscCauchyRiemannKernel k := by
  obtain ⟨p, hp, rfl⟩ := mem_unitDiscCauchyRiemannKernel_iff_exists_eval.1 hf
  have he : (fun z : Metric.closedBall (0 : ℂ) 1 ↦ p.eval (z : ℂ)) ∘ homeomorphClosedBall =
      fun z : 𝕔𝔻 ↦ p.eval (z : ℂ) :=
    funext fun z ↦ congrArg p.eval (coe_homeomorphClosedBall z)
  exact he.symm ▸ polynomial_mem_smoothUnitClosedDiscCauchyRiemannKernel hp

/-- Reading a smooth solution on the metric closed ball gives the real-linear Fourier kernel
equivalence. Both directions preserve the value in the original complex coordinate. -/
def smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel (k : ℤ) :
    smoothUnitClosedDiscCauchyRiemannKernel k ≃ₗ[ℝ] unitDiscCauchyRiemannKernel k where
  toFun g :=
    ⟨g.val ∘ homeomorphClosedBall.symm, mem_unitDiscCauchyRiemannKernel_of_smooth g.property⟩
  invFun f := ⟨f.val ∘ homeomorphClosedBall,
    mem_smoothUnitClosedDiscCauchyRiemannKernel_of_fourier f.property⟩
  left_inv g :=
    Subtype.ext (funext fun z ↦ congrArg g.val (homeomorphClosedBall.symm_apply_apply z))
  right_inv f :=
    Subtype.ext (funext fun z ↦ congrArg f.val (homeomorphClosedBall.apply_symm_apply z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel_apply {k : ℤ}
    (g : smoothUnitClosedDiscCauchyRiemannKernel k) (z : Metric.closedBall (0 : ℂ) 1) :
    (smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel k g :
      Metric.closedBall (0 : ℂ) 1 → ℂ) z = g.val (homeomorphClosedBall.symm z) :=
  (rfl)

@[simp]
theorem smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel_symm_apply {k : ℤ}
    (f : unitDiscCauchyRiemannKernel k) (z : 𝕔𝔻) :
    ((smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel k).symm f :
      𝕔𝔻 → ℂ) z =
      f.val (homeomorphClosedBall z) :=
  (rfl)

/-- Conjugate-reciprocal polynomial evaluation gives all smooth solutions on the bordered disc. -/
def conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel (k : ℤ) :
    conjReciprocalPolynomials k ≃ₗ[ℝ] smoothUnitClosedDiscCauchyRiemannKernel k :=
  (conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel k).trans
    (smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel k).symm

@[simp]
theorem conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel_apply {k : ℤ}
    (p : conjReciprocalPolynomials k) (z : 𝕔𝔻) :
    (conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel k p : 𝕔𝔻 → ℂ) z =
      (p : Polynomial ℂ).eval (z : ℂ) := by
  rw [conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel,
    LinearEquiv.trans_apply,
    smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel_symm_apply,
    conjReciprocalPolynomialsEquivUnitDiscCauchyRiemannKernel_apply, coe_homeomorphClosedBall]

@[simp]
theorem eval_conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel_symm_apply
    {k : ℤ} (g : smoothUnitClosedDiscCauchyRiemannKernel k) (z : 𝕔𝔻) :
    (((conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel k).symm g :
      conjReciprocalPolynomials k) : Polynomial ℂ).eval (z : ℂ) = (g : 𝕔𝔻 → ℂ) z := by
  rw [← conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel_apply,
    LinearEquiv.apply_symm_apply]

/-- The smooth solutions on the bordered disc are exactly the evaluations of
conjugate-reciprocal polynomials of degree at most `k`. -/
theorem mem_smoothUnitClosedDiscCauchyRiemannKernel_iff_exists_eval {k : ℤ} {g : 𝕔𝔻 → ℂ} :
    g ∈ smoothUnitClosedDiscCauchyRiemannKernel k ↔
      ∃ p ∈ conjReciprocalPolynomials k, (fun z : 𝕔𝔻 ↦ p.eval (z : ℂ)) = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · let p := (conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel k).symm ⟨g, hg⟩
    exact ⟨p, p.property, funext fun z ↦
      eval_conjReciprocalPolynomialsEquivSmoothUnitClosedDiscCauchyRiemannKernel_symm_apply _ z⟩
  · rintro ⟨p, hp, rfl⟩
    exact polynomial_mem_smoothUnitClosedDiscCauchyRiemannKernel hp

instance finiteDimensional_smoothUnitClosedDiscCauchyRiemannKernel (k : ℤ) :
    FiniteDimensional ℝ (smoothUnitClosedDiscCauchyRiemannKernel k) :=
  (smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel k).symm.finiteDimensional

/-- The real dimension of the smooth half-twist kernel is `(k + 1).toNat`, including all
negative twists. -/
theorem finrank_smoothUnitClosedDiscCauchyRiemannKernel (k : ℤ) :
    Module.finrank ℝ (smoothUnitClosedDiscCauchyRiemannKernel k) = (k + 1).toNat :=
  (smoothUnitClosedDiscCauchyRiemannKernelEquivUnitDiscCauchyRiemannKernel k).finrank_eq.trans
    (finrank_unitDiscCauchyRiemannKernel k)

end TauCeti
