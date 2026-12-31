/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.LatticeCocycle
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Convolution.CircleInvariant
import TauCeti.Analysis.Convolution.LatticePeriodic

/-!
# Holomorphic additive cocycles of a lattice

Let `L` be a full lattice in a finite-dimensional complex vector space `V`, and let `c l`, for
`l ∈ L`, be entire functions on `V` with `c (l + m) z = c l (z + m) + c m z`. Then there are an
entire function `v` and a homomorphism `χ` on `L` with

`c l z = v (z + l) - v z + χ l`

(`Submodule.exists_differentiable_forall_eq_add_sub_add_of_cocycle`): every class in the first
cohomology of `L` with values in the entire functions is represented by a homomorphism of `L`. This
is the main step in the computation of `H¹(V / L, 𝒪)` for the complex torus `V / L`, and the step of
the Appell–Humbert theorem that treats topologically trivial line bundles. The comparison of the
cohomology of `L` with that of `V / L` is not proved here, nor is the description of the
homomorphisms that are coboundaries.

## Proof

There is a smooth function `φ` with `φ (z + l) - φ z = c l z`. Let `ρ` be a smooth probability
density of compact support on `V`, invariant under multiplication by complex numbers of modulus one.
Convolution with `ρ` reproduces entire functions, so `ρ ⋆ φ` has the same increments as `φ`, and
`ρ ⋆ φ - φ` is periodic. Adding to `φ` a solution of an equation `p - ρ ⋆ p = q` for periodic
functions gives a function `h` with the increments `c l` for which `ρ ⋆ h - h` is constant. Then `h`
is smooth, and the complex antilinear part `B` of its derivative is periodic, since the `c l` are
holomorphic, and is reproduced by `ρ`. So `B` is constant, `v = h - B` is entire, and `χ` is the
restriction of `B` to `L`. This replaces the Fourier series of the classical proof.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §§1, 2.
-/

public section

open ContinuousLinearMap Function MeasureTheory Module Set Submodule
open scoped Convolution ContDiff

namespace Submodule

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [FiniteDimensional ℂ V] [CompleteSpace W] in
/-- If the increment of `h` by `l` is entire, then the complex antilinear part of the derivative of
`h` is periodic under `l`. -/
private theorem periodic_complexAntilinearPartL_fderiv {h c : V → W} (hh : Differentiable ℝ h)
    (hc : Differentiable ℂ c) {l : V} (hhc : ∀ z, h (z + l) - h z = c z) :
    Periodic (fun z ↦ complexAntilinearPartL (fderiv ℝ h z)) l := fun z ↦ by
  have hd : fderiv ℝ h (z + l) = fderiv ℝ h z + (fderiv ℂ c z).restrictScalars ℝ := by
    have h' : (fun y ↦ h (y + l)) = h + c := by
      ext1 y
      exact (add_eq_of_eq_sub' (hhc y).symm).symm
    rw [← fderiv_comp_add_right, h', fderiv_add (hh z) ((hc z).restrictScalars ℝ),
      (hc z).fderiv_restrictScalars ℝ]
  simp only [hd, map_add, complexAntilinearPartL_restrictScalars, add_zero]

section Convolution

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {ρ : V → ℝ}

/-- If the increment of `h` by `l` is entire, then its convolution with a circle-invariant
probability density has the same increment. -/
private theorem convolution_add_sub_eq (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρ₁ : ∫ x, ρ x ∂μ = 1) (hρc : ∀ (c : ℂ) (x : V), ‖c‖ = 1 → ρ (c • x) = ρ x) {h c : V → W}
    (hh : Continuous h) (hc : Differentiable ℂ c) {l : V} (hhc : ∀ z, h (z + l) - h z = c z)
    (z : V) : (ρ ⋆[.lsmul ℝ ℝ, μ] h) (z + l) - (ρ ⋆[.lsmul ℝ ℝ, μ] h) z = c z := by
  have hi {g : V → W} (hg : Continuous g) : Integrable (fun t ↦ ρ t • g (z - t)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hρs.smul_right
  have hcρ := hc.convolution_lsmul_eq_smul μ hρ hρs hρc z
  rw [hρ₁, one_smul, convolution_lsmul] at hcρ
  rw [← hcρ, convolution_lsmul, convolution_lsmul, sub_eq_iff_eq_add', ← integral_add (hi hh)
    (hi hc.continuous)]
  exact integral_congr_ae (.of_forall fun t ↦ by
    simp only [← hhc, add_sub_right_comm, ← smul_add, add_sub_cancel])

/-- If convolution of `h` with a smooth probability density `ρ` adds a constant to `h`, then `h` is
`C¹`, and the complex antilinear part of its derivative is reproduced by `ρ`. -/
private theorem contDiff_and_convolution_complexAntilinearPartL (hρ : ContDiff ℝ ∞ ρ)
    (hρs : HasCompactSupport ρ) {h : V → W} (hh : Continuous h) {m : W}
    (hρh : ∀ z, (ρ ⋆[.lsmul ℝ ℝ, μ] h) z = h z + m) :
    ContDiff ℝ 1 h ∧ ρ ⋆[.lsmul ℝ ℝ, μ] (fun z ↦ complexAntilinearPartL (fderiv ℝ h z)) =
      fun z ↦ complexAntilinearPartL (fderiv ℝ h z) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  have hh₁ : ContDiff ℝ 1 h := by
    have h₁ : ContDiff ℝ 1 (ρ ⋆[.lsmul ℝ ℝ, μ] h) :=
      hρs.contDiff_convolution_left _ (hρ.of_le (by simp)) hh.locallyIntegrable
    simpa only [funext hρh, add_sub_cancel_right] using h₁.sub (contDiff_const (c := m))
  refine ⟨hh₁, funext fun z ↦ ?_⟩
  have hi : Integrable (fun t ↦ ρ t • fderiv ℝ h (z - t)) μ :=
    Continuous.integrable_of_hasCompactSupport (hρ.continuous.smul <|
      (hh₁.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)) hρs.smul_right
  -- The derivative of the convolution falls on `h`.
  have hfd : ∫ t, ρ t • fderiv ℝ h (z - t) ∂μ = fderiv ℝ h z := by
    have h₁ := hρs.hasFDerivAt_convolution_right_of_integrable (.lsmul ℝ ℝ)
      (hρ.continuous.integrable_of_hasCompactSupport (μ := μ) hρs) hh₁ z
    have h₂ : (ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR V, μ] fderiv ℝ h) z =
        ∫ t, ρ t • fderiv ℝ h (z - t) ∂μ :=
      integral_congr_ae (.of_forall fun t ↦ by ext; simp)
    rw [h₂, funext hρh] at h₁
    exact (h₁.sub_const m).unique (by simpa using (hh₁.differentiable one_ne_zero z).hasFDerivAt)
  rw [convolution_lsmul]
  simp only [← map_smul]
  rw [complexAntilinearPartL.integral_comp_comm hi, hfd]

end Convolution

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] {c : L → V → W}

/-- A holomorphic additive cocycle of a full lattice is the coboundary of a `C¹` function whose
derivative has constant complex antilinear part. -/
private theorem exists_contDiff_complexAntilinearPartL_eq (hc : ∀ l, Differentiable ℂ (c l))
    (hcocycle : ∀ l m z, c (l + m) z = c l (z + m) + c m z) :
    ∃ h : V → W, ContDiff ℝ 1 h ∧ (∀ (l : L) (z : V), h (z + l) - h z = c l z) ∧
      ∀ z, complexAntilinearPartL (fderiv ℝ h z) = complexAntilinearPartL (fderiv ℝ h 0) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  borelize V
  let μ : Measure V := Measure.addHaar
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ L
  have hb (l : V) : l ∈ span ℤ (range b) ↔ l ∈ L := by
    rw [(Module.finBasis ℤ L).ofZLatticeBasis_span ℝ]
  -- A density which is bounded below on the differences of points of the fundamental domain.
  have hF := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  obtain ⟨ρ, hρ, hρs, hρ₀, hρ₁, hρc, ε, hε, hρε⟩ :=
    TauCeti.exists_contDiff_circleInvariant_mollifier μ
      ((hF.prod hF).image (f := fun x : V × V ↦ x.1 - x.2) (by fun_prop))
  have hρε' (x) (hx : x ∈ ZSpan.fundamentalDomain b) (y) (hy : y ∈ ZSpan.fundamentalDomain b) :
      ε ≤ ρ (x - y) := hρε _ ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩
  obtain ⟨φ, hφ, hφc⟩ := L.exists_contDiff_forall_add_sub_eq_of_cocycle (n := 0)
    (fun l ↦ contDiff_zero.2 (hc l).continuous) hcocycle
  replace hφ := hφ.continuous
  have hρφ := hρs.continuous_convolution_left (.lsmul ℝ ℝ) (μ := μ) hρ.continuous
    hφ.locallyIntegrable
  -- Correct `φ` by a periodic function `p` which solves `p - ρ ⋆ p = ρ ⋆ φ - φ` up to a constant.
  obtain ⟨p, m, hp, hpper, hpq⟩ := ZSpan.exists_sub_convolution_eq_sub_const b hρ.continuous hρs hρ₀
    hρ₁ hρε' hε (hρφ.sub hφ) fun l hl z ↦ by
      have h := convolution_add_sub_eq (μ := μ) hρ.continuous hρs hρ₁ hρc hφ (hc ⟨l, (hb l).1 hl⟩)
        (hφc ⟨l, (hb l).1 hl⟩) z
      rw [← hφc ⟨l, (hb l).1 hl⟩ z, sub_eq_sub_iff_sub_eq_sub] at h
      exact h
  -- Convolution with `ρ` adds the constant `m` to `h = φ + p`.
  have hρh (z : V) : (ρ ⋆[.lsmul ℝ ℝ, μ] (φ + p)) z = (φ + p) z + m := by
    have hi {g : V → W} (hg : Continuous g) : ConvolutionExistsAt ρ g z (.lsmul ℝ ℝ) μ :=
      Continuous.integrable_of_hasCompactSupport (by simp only [lsmul_apply]; fun_prop)
        hρs.smul_right
    have h := congrFun hpq z
    rw [(hi hφ).distrib_add (hi hp), Pi.add_apply]
    simp only [Pi.sub_apply] at h
    linear_combination (norm := module) -h
  have hh (l : L) (z : V) : (φ + p) (z + l) - (φ + p) z = c l z := by
    simp only [Pi.add_apply, hpper l ((hb l).2 l.property) z, add_sub_add_right_eq_sub, hφc]
  obtain ⟨hh₁, hρB⟩ := contDiff_and_convolution_complexAntilinearPartL hρ hρs (hφ.add hp) hρh
  exact ⟨φ + p, hh₁, hh, fun z ↦ ZSpan.eq_of_convolution_eq_self (W := V →L[ℝ] W) b hρ.continuous
    hρs hρ₀ hρ₁ hρε' hε (complexAntilinearPartL.continuous.comp (hh₁.continuous_fderiv one_ne_zero))
    (fun l hl ↦ periodic_complexAntilinearPartL_fderiv (hh₁.differentiable one_ne_zero)
      (hc ⟨l, (hb l).1 hl⟩) (hh ⟨l, (hb l).1 hl⟩)) hρB z 0⟩

/-- **Holomorphic additive cocycles of a lattice are homomorphisms, up to coboundaries.** Let `L` be
a full lattice in a finite-dimensional complex vector space `V`, and let `c l`, for `l ∈ L`, be
entire functions with `c (l + m) z = c l (z + m) + c m z`. Then there are an entire function `v` and
a homomorphism `χ` on `L` with `c l z = v (z + l) - v z + χ l`. -/
theorem exists_differentiable_forall_eq_add_sub_add_of_cocycle
    (hc : ∀ l, Differentiable ℂ (c l)) (hcocycle : ∀ l m z, c (l + m) z = c l (z + m) + c m z) :
    ∃ (v : V → W) (χ : L →+ W), Differentiable ℂ v ∧
      ∀ (l : L) (z : V), c l z = v (z + l) - v z + χ l := by
  obtain ⟨h, hh, hhc, hB⟩ := L.exists_contDiff_complexAntilinearPartL_eq hc hcocycle
  set B : V →L[ℝ] W := complexAntilinearPartL (fderiv ℝ h 0)
  have hhd := hh.differentiable one_ne_zero
  refine ⟨fun z ↦ h z - B z, (B : V →+ W).comp L.subtype.toAddMonoidHom, fun z ↦ ?_, fun l z ↦ ?_⟩
  · rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero
      ((hhd z).fun_sub B.differentiableAt)]
    ext w
    rw [TauCeti.conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
      fderiv_fun_sub (hhd z) B.differentiableAt, B.fderiv, map_sub, hB z,
      complexAntilinearPartL_complexAntilinearPartL, sub_self]
    simp
  · simp only [← hhc l z, map_add, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Submodule.subtype_apply, AddMonoidHom.coe_ofClass]
    abel

end Submodule
