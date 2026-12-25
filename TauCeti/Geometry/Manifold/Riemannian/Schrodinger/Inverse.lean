/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Coercivity
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The smooth inverse of a Schrödinger operator with a nonnegative potential

Let `M` be a closed connected smooth Riemannian manifold and `V ≥ 0` a smooth potential that does
not vanish identically. The Schrödinger operator `-Δ + V` (`TauCeti.Manifold.smoothSchrodinger`),
where `Δ = div grad` is the Laplace–Beltrami operator, is then a linear automorphism of the smooth
functions (`TauCeti.Manifold.smoothSchrodingerEquiv`): for every smooth `f` the equation

`-Δu + V u = f`

has exactly one smooth solution `u`.

* **Uniqueness.** A smooth solution of `Δu = V u` vanishes, by Green's identity and the coercivity
  of the quadratic form of `-Δ + V` (`TauCeti.Manifold.eq_zero_of_laplaceBeltrami_eq_mul`). This is
  where `V ≠ 0` enters: for `V = 0` the constants solve the homogeneous equation.
* **Existence.** The weak equation has a solution `w ∈ H¹(M)` by the Lax–Milgram theorem
  (`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq`), which needs
  `∫ V dV > 0`; for a continuous `V ≥ 0` that is not identically zero this holds because the
  Riemannian volume charges every nonempty open set. Elliptic regularity
  (`SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq`)
  makes `w` smooth and turns the weak equation into the pointwise one.

The main example is the gauge-fixing Laplacian `4Δ⁺ + |ψ|²` of the Seiberg–Witten equations at a
configuration with nonzero spinor, which is `4` times `-Δ + |ψ|² / 4`; its inverse is the input of
the local slice theorem.

## Main definitions

* `TauCeti.Manifold.smoothSchrodinger`: the operator `u ↦ -Δu + V u` on smooth functions.
* `TauCeti.Manifold.smoothSchrodingerEquiv`: for `V ≥ 0` not identically zero on a closed connected
  manifold, the same operator as a linear automorphism of the smooth functions.

## Main results

* `TauCeti.Manifold.smoothSchrodinger_injective`, `TauCeti.Manifold.smoothSchrodinger_surjective`:
  `-Δ + V` is injective and surjective on smooth functions.
* `TauCeti.Manifold.existsUnique_smoothSchrodinger_eq`: `-Δu + V u = f` has exactly one smooth
  solution for every smooth `f`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Theorem 5.8 and Chapter 8.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press (1996) (the gauge-fixing
  Laplacian).
-/

public section

noncomputable section

open Bundle Function MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The **Schrödinger operator** `u ↦ -Δu + V u` of a smooth potential `V` on smooth functions,
where `Δ = div grad` is the Laplace–Beltrami operator (`TauCeti.Manifold.laplaceBeltrami`). -/
def smoothSchrodinger (V : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  -smoothLaplaceBeltrami I M + LinearMap.mulLeft ℝ V

omit [T2Space M] in
@[simp]
theorem smoothSchrodinger_apply (V u : C^∞⟮I, M; ℝ⟯) (x : M) :
    smoothSchrodinger I M V u x = -laplaceBeltrami I u x + V x * u x := by
  simp [smoothSchrodinger]

omit [T2Space M] in
/-- The eigenfunctions of `-Δ + V` are the smooth solutions of `-Δu + V u = μ u`. -/
theorem mem_eigenspace_smoothSchrodinger_iff {V u : C^∞⟮I, M; ℝ⟯} {μ : ℝ} :
    u ∈ Module.End.eigenspace (smoothSchrodinger I M V) μ ↔
      ∀ x, -laplaceBeltrami I u x + V x * u x = μ * u x := by
  simp only [Module.End.mem_eigenspace_iff, ContMDiffMap.ext_iff, smoothSchrodinger_apply,
    ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]

variable [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Uniqueness for the Schrödinger equation.** On a closed connected manifold, if `V ≥ 0` does not
vanish identically, then `-Δ + V` is injective on smooth functions. -/
theorem smoothSchrodinger_injective [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) : Injective (smoothSchrodinger I M V) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hV
  -- `-Δu + V u = 0` says `Δu = V u`, whose only `C²` solution is zero.
  have h := eq_zero_of_laplaceBeltrami_eq_mul (I := I) (map_continuous V) hV₀
    (fun h ↦ hx₀ (congrFun h x₀)) (u.contMDiff.of_le (by simp)) fun x ↦ by
      have hx := DFunLike.congr_fun hu x
      rw [smoothSchrodinger_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hx
      linarith
  exact ContMDiffMap.ext fun x ↦ congrFun h x

/-- **Existence for the Schrödinger equation.** On a closed connected manifold, if `V ≥ 0` does not
vanish identically, then `-Δ + V` is onto the smooth functions. -/
theorem smoothSchrodinger_surjective [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) : Surjective (smoothSchrodinger I M V) := by
  intro f
  set ν := riemannianVolume I M
  have hmem := (map_continuous V).memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace V) ν
  set pV := hmem.toLp V
  have hrep : pV =ᵐ[ν] V := hmem.coeFn_toLp
  have hpV₀ : ∀ᵐ x ∂ν, 0 ≤ pV x := hrep.mono fun x hx ↦ hx ▸ hV₀ x
  -- A continuous potential `V ≥ 0` that is not identically zero has positive integral.
  have hint : 0 < ∫ x, pV x ∂ν := by
    rw [integral_congr_ae hrep]
    obtain ⟨x₀, hx₀⟩ := hV
    exact (map_continuous V).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hV₀ hx₀
  obtain ⟨w, hw, -⟩ := existsUnique_dirichletForm_add_potentialForm_eq hpV₀ hint (toLp (ofSmooth f))
  -- Tested against smooth functions, the weak equation reads with `V` and `f` themselves.
  have hw' (φ : C^∞⟮I, M; ℝ⟯) : dirichletForm w (ofSmooth φ) + ∫ x, V x * toLp w x * φ x ∂ν =
      ∫ x, f x * φ x ∂ν := by
    have hpot : ∫ x, pV x * toLp w x * φ x ∂ν = ∫ x, V x * toLp w x * φ x ∂ν :=
      integral_congr_ae (hrep.mono fun x hx ↦ by simp only [hx])
    have hrhs : ∫ x, toLp (ofSmooth f) x * toLp (ofSmooth φ) x ∂ν = ∫ x, f x * φ x ∂ν :=
      integral_congr_ae ((toLp_ofSmooth_ae_eq f).mp ((toLp_ofSmooth_ae_eq φ).mono
        fun x hφ hf ↦ by simp only [hf, hφ]))
    have h := hw (ofSmooth φ)
    rwa [potentialForm_ofSmooth_right, hpot, hrhs] at h
  obtain ⟨u, -, hu⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq V.contMDiff
      f.contMDiff hw'
  exact ⟨u, ContMDiffMap.ext fun x ↦ by rw [smoothSchrodinger_apply, hu]⟩

/-- **The Schrödinger equation is uniquely solvable.** On a closed connected manifold, if `V ≥ 0`
does not vanish identically, then for every smooth `f` there is exactly one smooth `u` with
`-Δu + V u = f`. -/
theorem existsUnique_smoothSchrodinger_eq [PreconnectedSpace M] {V : C^∞⟮I, M; ℝ⟯}
    (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    ∃! u : C^∞⟮I, M; ℝ⟯, ∀ x, -laplaceBeltrami I u x + V x * u x = f x := by
  obtain ⟨u, hu⟩ := smoothSchrodinger_surjective hV₀ hV f
  refine ⟨u, fun x ↦ by rw [← hu, smoothSchrodinger_apply], fun v hv ↦ ?_⟩
  exact smoothSchrodinger_injective hV₀ hV
    ((ContMDiffMap.ext fun x ↦ by rw [smoothSchrodinger_apply, hv]).trans hu.symm)

variable (I M) in
/-- The Schrödinger operator `-Δ + V` as a linear automorphism of the smooth functions, for a smooth
potential `V ≥ 0` that does not vanish identically on a closed connected manifold. -/
def smoothSchrodingerEquiv [PreconnectedSpace M] (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x)
    (hV : ∃ x, V x ≠ 0) : C^∞⟮I, M; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  .ofBijective (smoothSchrodinger I M V)
    ⟨smoothSchrodinger_injective hV₀ hV, smoothSchrodinger_surjective hV₀ hV⟩

@[simp]
theorem coe_smoothSchrodingerEquiv [PreconnectedSpace M] (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x)
    (hV : ∃ x, V x ≠ 0) :
    ⇑(smoothSchrodingerEquiv I M V hV₀ hV) = smoothSchrodinger I M V :=
  (rfl)

/-- The inverse of `-Δ + V` is a right inverse of the Schrödinger operator. -/
@[simp]
theorem smoothSchrodinger_smoothSchrodingerEquiv_symm_apply [PreconnectedSpace M]
    (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) :
    smoothSchrodinger I M V ((smoothSchrodingerEquiv I M V hV₀ hV).symm f) = f :=
  (smoothSchrodingerEquiv I M V hV₀ hV).apply_symm_apply f

/-- The inverse of `-Δ + V` solves the Schrödinger equation: `u = (-Δ + V)⁻¹ f` satisfies
`-Δu + V u = f`. -/
theorem neg_laplaceBeltrami_add_mul_smoothSchrodingerEquiv_symm [PreconnectedSpace M]
    (V : C^∞⟮I, M; ℝ⟯) (hV₀ : ∀ x, 0 ≤ V x) (hV : ∃ x, V x ≠ 0) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    -laplaceBeltrami I ((smoothSchrodingerEquiv I M V hV₀ hV).symm f) x +
        V x * (smoothSchrodingerEquiv I M V hV₀ hV).symm f x = f x := by
  rw [← smoothSchrodinger_apply, smoothSchrodinger_smoothSchrodingerEquiv_symm_apply]

end TauCeti.Manifold
