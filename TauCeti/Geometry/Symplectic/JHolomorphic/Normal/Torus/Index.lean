/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DbarKernel
import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.SmoothInverse
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HolomorphicOneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The index of the normal operator of a torus

Let `Λ` be a full lattice in `ℂ` and `C = ℂ ⧸ Λ` the torus. For smooth coefficients `ν μ : C → ℂ`,
the realization `W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})`, `1 < p < ∞`, of the real Cauchy–Riemann operator
`∂bar + ν + μ conj` on the trivial line (`TauCeti.torusCauchyRiemannSobolevL`) has index `0`
(`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`). This is the Riemann–Roch theorem for the
trivial line over a torus: `index = χ(T²) + 2 c₁ = 0`. So the realization is invertible as soon as
it is injective (`TauCeti.bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot`); by
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted` this is the case when the normal
operator of an embedded square-zero torus has no nonzero solution twisted by the sign character.

## The argument

The index does not depend on the coefficients (`TauCeti.index_torusCauchyRiemannSobolevL_eq`), so
it is the index of `∂bar + κ` for a constant `κ` chosen as follows. Take a `ℤ`-basis `ω₁, ω₂` of
`Λ` and the real linear form `c` with `c ω₁ = 1/2` and `c ω₂ = 0`. The phase
`e_c (z) = exp (2π i c z)` (`TauCeti.linearPhase`) changes sign along `ω₁` and is invariant along
`ω₂`, and `∂bar e_c = κ e_c` with `κ = π i (c 1 + i c i)`. So multiplication by `e_c` carries the
`Λ`-periodic functions onto the sections of the flat line over `C` with holonomy `-1` along `ω₁`
and `1` along `ω₂`, and by the Leibniz rule

`∂bar (e_c u) = e_c (∂bar u + κ u)`.

On this nontrivial flat line `∂bar` is a bijection of the smooth sections
(`TauCeti.bijective_flatLineConjWirtingerDerivₗ`, by Fourier series). Hence:

* the kernel of the realization of `∂bar + κ` is zero: its elements are smooth
  (`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`), and `e_c u` is a
  smooth section killed by `∂bar`;
* every smooth `(0,1)`-form `g dzbar` is `(∂bar + κ) u` with `u = e_(-c) ∂bar⁻¹ (e_c g)` smooth and
  periodic, so the range of the realization contains the smooth `(0,1)`-forms, which are dense
  (`TauCeti.dense_ofContMDiffSection_zeroOneSobolevSections`); the range of a Fredholm operator is
  closed, so the realization is onto.

So the realization of `∂bar + κ` is bijective and has index `0`.

## Main results

* `TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`: the normal operator of a torus on the
  trivial line has index `0`.
* `TauCeti.finrank_cokernel_torusCauchyRiemannSobolevL_zero`: with zero coefficients, the
  cokernel has real dimension `2`.
* `TauCeti.bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot`: an injective realization is
  bijective.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (the Riemann–Roch theorem, Theorem C.1.10).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

open SmoothAlmostComplexStructure ComplexConjugate

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### The phase frame of the flat line with holonomy `-1` along `ω₁` -/

section Phase

variable {ω₁ ω₂ : ℂ} {c : ℂ →L[ℝ] ℝ}

/-- The phase changes sign along `ω₁` and is invariant along `ω₂`, as the holonomy
`exp (2π i θ)` of the flat line with `θ = 1/2` along `ω₁` and `θ = 0` along `ω₂`. -/
private theorem linearPhase_add_of_apply (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0) (z : ℂ) :
    linearPhase c (z + ω₁) = exp (2 * π * (1 / 2 : ℝ) * I) * linearPhase c z ∧
      linearPhase c (z + ω₂) = exp (2 * π * (0 : ℝ) * I) * linearPhase c z := by
  refine ⟨?_, ?_⟩
  · rw [linearPhase_add, mul_comm, linearPhase_apply c, hc₁]
    congr 2
    push_cast
    ring
  · rw [linearPhase_add, mul_comm, linearPhase_apply c, hc₂]
    simp

/-- Multiplying a smooth function periodic along `ω₁` and `ω₂` by the phase gives a smooth section
of the flat line with holonomy `-1` along `ω₁` and `1` along `ω₂`. -/
private theorem linearPhase_mul_mem_flatLineSections (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0)
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hv₁ : ∀ z, v (z + ω₁) = v z)
    (hv₂ : ∀ z, v (z + ω₂) = v z) :
    (fun z ↦ linearPhase c z * v z) ∈ flatLineSections ∞ ω₁ ω₂ (1 / 2) 0 := by
  refine mem_flatLineSections.2 ⟨(contDiff_linearPhase c).mul hv, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [(linearPhase_add_of_apply hc₁ hc₂ z).1, hv₁]
    ring
  · rw [(linearPhase_add_of_apply hc₁ hc₂ z).2, hv₂]
    simp

/-- Conversely, removing the phase from a section of that flat line gives a function periodic
along `ω₁` and `ω₂`. -/
private theorem linearPhase_neg_mul_add_eq (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0)
    {W : ℂ → ℂ} (hW : W ∈ flatLineSections ∞ ω₁ ω₂ (1 / 2) 0) (z : ℂ) :
    linearPhase (-c) (z + ω₁) * W (z + ω₁) = linearPhase (-c) z * W z ∧
      linearPhase (-c) (z + ω₂) * W (z + ω₂) = linearPhase (-c) z * W z := by
  obtain ⟨-, hW₁, hW₂⟩ := mem_flatLineSections.1 hW
  have h (w : ℂ) (θ : ℝ) (hc : c w = θ) :
      linearPhase (-c) (z + w) * (exp (2 * π * θ * I) * W z) = linearPhase (-c) z * W z := by
    have hw : linearPhase (-c) w * exp (2 * π * θ * I) = 1 := by
      rw [linearPhase_apply, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      simp only [FunLike.coe_neg, Pi.neg_apply, hc]
      push_cast
      ring
    calc linearPhase (-c) (z + w) * (exp (2 * π * θ * I) * W z)
        = linearPhase (-c) z * (linearPhase (-c) w * exp (2 * π * θ * I)) * W z := by
          rw [linearPhase_add]
          ring
      _ = linearPhase (-c) z * W z := by rw [hw, mul_one]
  exact ⟨by rw [hW₁, h ω₁ _ hc₁], by rw [hW₂, h ω₂ _ (by rw [hc₂])]⟩

/-- `1/2` is not an integer: the flat line with holonomy `-1` along `ω₁` is nontrivial. -/
private theorem half_notMem_range_intCast : (1 / 2 : ℝ) ∉ range ((↑) : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  have h2 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

end Phase

/-! ### A basis of the lattice and its phase -/

/-- A full lattice `Λ ⊆ ℂ` has a `ℤ`-basis `ω₁, ω₂`, linearly independent over `ℝ`
(`Submodule.exists_periodPair_lattice_eq_of_isZLattice`), and a real linear form `c` with
`c ω₁ = 1/2` and `c ω₂ = 0`. -/
private theorem exists_basis_and_phase [IsZLattice ℝ Λ.toIntSubmodule] :
    ∃ ω₁ ω₂ : ℂ, ω₁ ∈ Λ ∧ ω₂ ∈ Λ ∧ (conj ω₁ * ω₂).im ≠ 0 ∧
      (∀ g ∈ Λ, ∃ a b : ℤ, g = a * ω₁ + b * ω₂) ∧
      ∃ c : ℂ →L[ℝ] ℝ, c ω₁ = 1 / 2 ∧ c ω₂ = 0 := by
  obtain ⟨L, hL⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ.toIntSubmodule
  have hmem {x : ℂ} : x ∈ Λ ↔ ∃ m n : ℤ, m * L.ω₁ + n * L.ω₂ = x := by
    rw [← PeriodPair.mem_lattice, hL, ← Submodule.mem_toAddSubgroup,
      AddSubgroup.toIntSubmodule_toAddSubgroup]
  have hc (i j : Fin 2) : L.basis.coord i (L.basis j) = if j = i then 1 else 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨L.ω₁, L.ω₂, hmem.2 ⟨1, 0, by simp⟩, hmem.2 ⟨0, 1, by simp⟩,
    linearIndependent_pair_iff_im_conj_mul_ne_zero.1 L.indep, fun g hg ↦ ?_,
    (1 / 2 : ℝ) • LinearMap.toContinuousLinearMap (L.basis.coord 0), ?_, ?_⟩
  · obtain ⟨m, n, h⟩ := hmem.1 hg
    exact ⟨m, n, h.symm⟩
  · simpa using hc 0 0
  · simpa using hc 0 1

/-! ### The index -/

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ω₁ ω₂ : ℂ} {c : ℂ →L[ℝ] ℝ}

/-- **No kernel.** In the phase frame of the flat line with holonomy `-1` along `ω₁`, the
realization of `∂bar + κ` with `κ = π i (c 1 + i c i)` is injective. -/
private theorem ker_torusCauchyRiemannSobolevL_phase_eq_bot (hω : (conj ω₁ * ω₂).im ≠ 0)
    (hω₁ : ω₁ ∈ Λ) (hω₂ : ω₂ ∈ Λ) (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A (ν := fun _ ↦ π * I * (c 1 + I * c I)) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
  rw [LinearMap.mem_ker, torusCauchyRiemannSobolevL_def] at hw
  -- Kernel elements are smooth sections `s` with `(∂bar + κ) s = 0`.
  obtain ⟨s, hs, rfl, hDs⟩ :=
    IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero A _ _ hp hw
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := (Trivial.contMDiff_mk_iff.1 hs).2
  have hv : ContDiff ℝ ∞ fun z : ℂ ↦ s z :=
    contMDiff_iff_contDiff.1 ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) le_rfl s).1 hs')
  have hveq (z : ℂ) :
      conjWirtingerDeriv (fun y : ℂ ↦ s y) z 1 + π * I * (c 1 + I * c I) * s z = 0 := by
    have h := comp_quotientMk_mem_cauchyRiemannKernel_iff (ν := fun _ ↦ π * I * (c 1 + I * c I))
      (μ := fun _ ↦ 0) |>.2 ⟨hs'.mdifferentiable (by simp), hDs⟩
    simpa using (mem_cauchyRiemannKernel.1 h).2 z
  have hper (g : ℂ) (hg : g ∈ Λ) (z : ℂ) : s ((z + g : ℂ) : ℂ ⧸ Λ) = s z := by
    rw [QuotientAddGroup.mk_add_of_mem z hg]
  -- `e_c s` is a smooth section of the flat line killed by `∂bar`, so it vanishes.
  have hW := linearPhase_mul_mem_flatLineSections hc₁ hc₂ hv (hper ω₁ hω₁) (hper ω₂ hω₂)
  have hW0 : flatLineConjWirtingerDerivₗ ω₁ ω₂ (1 / 2) 0 ⟨_, hW⟩ = 0 :=
    Subtype.ext <| funext fun z ↦ by
      have h := conjWirtingerDeriv_linearPhase_mul c ((hv.differentiable (by simp)) z)
      rw [hveq, mul_zero] at h
      simpa [coe_flatLineConjWirtingerDerivₗ_apply] using h
  have h0 := (bijective_flatLineConjWirtingerDerivₗ hω
    (.inl half_notMem_range_intCast)).1 (hW0.trans (map_zero _).symm)
  have hs0 : s = 0 := funext fun x ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    simpa using congrFun (congrArg Subtype.val h0) z
  subst hs0
  refine (congrArg (SobolevSection.ofContMDiffSection A volume p 1) ?_).trans (map_zero _)
  exact ContMDiffSection.ext fun x ↦ by rw [ContMDiffSection.coeFn_mk, ContMDiffSection.coe_zero]

omit [DiscreteTopology Λ] in
/-- **Solving `∂bar u + κ u = g` on periodic functions.** In the phase frame of the flat line with
holonomy `-1` along `ω₁`, every smooth `Λ`-periodic `g` is `∂bar u + κ u` for a smooth
`Λ`-periodic `u`, namely `u = e_(-c) ∂bar⁻¹ (e_c g)`. -/
private theorem exists_conjWirtingerDeriv_add_eq (hω : (conj ω₁ * ω₂).im ≠ 0)
    (hΛ : ∀ g ∈ Λ, ∃ a b : ℤ, g = a * ω₁ + b * ω₂) (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0)
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hg₁ : ∀ z, g (z + ω₁) = g z)
    (hg₂ : ∀ z, g (z + ω₂) = g z) :
    ∃ u₀ : ℂ → ℂ, ContDiff ℝ ∞ u₀ ∧ u₀ ∈ signTwisted ℝ Λ.subtype 0 ∧
      ∀ z, conjWirtingerDeriv u₀ z 1 + π * I * (c 1 + I * c I) * u₀ z = g z := by
  -- Solve `∂bar W = e_c g` on the flat line and remove the phase.
  have hG := linearPhase_mul_mem_flatLineSections hc₁ hc₂ hg hg₁ hg₂
  set W := (flatLineConjWirtingerDerivEquiv hω (.inl half_notMem_range_intCast)).symm ⟨_, hG⟩
  have hWmem := W.property
  set u₀ : ℂ → ℂ := fun z ↦ linearPhase (-c) z * (W : ℂ → ℂ) z
  have hu₀ : ContDiff ℝ ∞ u₀ :=
    (contDiff_linearPhase (-c)).mul (contDiff_of_mem_flatLineSections hWmem)
  refine ⟨u₀, hu₀, ?_, fun z ↦ ?_⟩
  · -- `u₀` is periodic along `ω₁` and `ω₂`, hence along `Λ`.
    have hu₀per : u₀ ∈ flatLineSections 0 ω₁ ω₂ 0 0 :=
      mem_flatLineSections.2 ⟨hu₀.of_le (by simp), fun z ↦ by
        simpa [u₀] using (linearPhase_neg_mul_add_eq hc₁ hc₂ hWmem z).1, fun z ↦ by
        simpa [u₀] using (linearPhase_neg_mul_add_eq hc₁ hc₂ hWmem z).2⟩
    refine mem_signTwisted_zero.2 fun g' z ↦ ?_
    obtain ⟨a, b, hab⟩ := hΛ g' g'.property
    rw [AddSubgroup.coe_subtype, hab]
    simpa using (mem_flatLineSections.1 (flatLineSections_le_intCast_mul_add 0 a b 0 0
      hu₀per)).2.1 z
  · -- `e_c (∂bar u₀ + κ u₀) = ∂bar W = e_c g`.
    have hWu₀ : (W : ℂ → ℂ) = fun z ↦ linearPhase c z * u₀ z := funext fun z ↦ by
      rw [← mul_assoc, linearPhase_mul_linearPhase_neg c, one_mul]
    have h := conjWirtingerDeriv_flatLineConjWirtingerDerivEquiv_symm_apply hω
      (.inl half_notMem_range_intCast) ⟨_, hG⟩ z
    rw [hWu₀, conjWirtingerDeriv_linearPhase_mul c ((hu₀.differentiable (by simp)) z)] at h
    exact mul_left_cancel₀ (linearPhase_ne_zero c z) h

/-- **Smooth forms are in the range.** In the phase frame of the flat line with holonomy `-1`
along `ω₁`, every smooth `(0,1)`-form `τ` is `(∂bar + κ) u` for a smooth function `u` on
`ℂ ⧸ Λ`, so its Sobolev form is in the range of the realization. -/
private theorem exists_torusCauchyRiemannSobolevL_phase_eq (hω : (conj ω₁ * ω₂).im ≠ 0)
    (hω₁ : ω₁ ∈ Λ) (hω₂ : ω₂ ∈ Λ) (hΛ : ∀ g ∈ Λ, ∃ a b : ℤ, g = a * ω₁ + b * ω₂)
    (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0)
    (τ : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] ℂ,
      fun x : ℂ ⧸ Λ ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Trivial (ℂ ⧸ Λ) ℂ x⟯)
    (hτ : ∀ x, (ofComplexManifold ℂ (ℂ ⧸ Λ)).IsZeroOneForm (τ x)) :
    ∃ w, (torusCauchyRiemannSobolevL A (ν := fun _ ↦ π * I * (c 1 + I * c I)) (μ := fun _ ↦ 0)
        contMDiff_const contMDiff_const p w : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0
        (ContMDiffSection.ofLE ENat.LEInfty.out τ) := by
  -- The coefficient `g` of `τ = g dzbar` is smooth and periodic.
  set g : ℂ ⧸ Λ → ℂ := fun x ↦ τ x (1 : ℂ)
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := fun x ↦
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contMDiffAt
      (AddSubgroup.contMDiffAt_oneForm_quotient_iff.1 (τ.contMDiff x))
  have hgl : ContDiff ℝ ∞ fun z : ℂ ↦ g z :=
    contMDiff_iff_contDiff.1 ((Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) le_rfl g).1 hg)
  have hgper (g' : ℂ) (hg' : g' ∈ Λ) (z : ℂ) : g ((z + g' : ℂ) : ℂ ⧸ Λ) = g z := by
    rw [QuotientAddGroup.mk_add_of_mem z hg']
  obtain ⟨u₀, hu₀, hu₀Λ, hu₀eq⟩ :=
    exists_conjWirtingerDeriv_add_eq hω hΛ hc₁ hc₂ hgl (hgper ω₁ hω₁) (hgper ω₂ hω₂)
  -- `u₀` descends to a smooth function `u` on `ℂ ⧸ Λ`.
  set u := signTwistedZeroEquivQuotientFun ℝ Λ ⟨u₀, hu₀Λ⟩
  have huu₀ : u ∘ QuotientAddGroup.mk = u₀ :=
    funext fun z ↦ signTwistedZeroEquivQuotientFun_apply_mk _ z
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u :=
    (Λ.contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) le_rfl u).2 (contMDiff_iff_contDiff.2 (huu₀ ▸ hu₀))
  let s : Cₛ^1⟮𝓘(ℝ, ℂ); ℂ, Trivial (ℂ ⧸ Λ) ℂ⟯ :=
    ⟨u, Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hu.of_le (by simp)⟩⟩
  have hD (x : ℂ ⧸ Λ) :
      torusCauchyRiemannOperator Λ (fun _ ↦ π * I * (c 1 + I * c I)) (fun _ ↦ 0) s x = τ x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ContinuousLinearMap.ext fun (v : ℂ) ↦ ((torusCauchyRiemannOperator_quotientMk_apply
      (ν := fun _ ↦ π * I * (c 1 + I * c I)) (μ := fun _ ↦ 0) _ z v).trans ?_).trans
        (RiemannSurface.apply_eq_conj_mul_apply_one (hτ z) v).symm
    rw [mul_comm]
    congr 1
    simpa [s, u, signTwistedZeroEquivQuotientFun_apply_mk] using hu₀eq z
  refine ⟨SobolevSection.ofContMDiffSection A volume p 1 s, ?_⟩
  rw [torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.coe_sobolevL_ofContMDiffSection A _ _ volume p fun x ↦ by
    rw [ContMDiffSection.coe_ofLE]
    exact hD x

/-- **`∂bar + κ` is invertible.** In the phase frame of the flat line with holonomy `-1` along
`ω₁`, the realization of `∂bar + κ` with `κ = π i (c 1 + i c i)` is bijective. -/
private theorem bijective_torusCauchyRiemannSobolevL_phase (hω : (conj ω₁ * ω₂).im ≠ 0)
    (hω₁ : ω₁ ∈ Λ) (hω₂ : ω₂ ∈ Λ) (hΛ : ∀ g ∈ Λ, ∃ a b : ℤ, g = a * ω₁ + b * ω₂)
    (hc₁ : c ω₁ = 1 / 2) (hc₂ : c ω₂ = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective (torusCauchyRiemannSobolevL A (ν := fun _ ↦ π * I * (c 1 + I * c I))
      (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p) := by
  set T := torusCauchyRiemannSobolevL A (ν := fun _ ↦ π * I * (c 1 + I * c I))
    (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p
  refine ⟨LinearMap.ker_eq_bot.1
    (ker_torusCauchyRiemannSobolevL_phase_eq_bot A hω hω₁ hω₂ hc₁ hc₂ hp), ?_⟩
  -- The range is closed, and dense since it contains the smooth `(0,1)`-forms.
  have hclosed := (isFredholm_torusCauchyRiemannSobolevL A
    (ν := fun _ ↦ π * I * (c 1 + I * c I)) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p
    hp hp_top).isClosed_range
  have hdense : Dense (Set.range T) := by
    refine (dense_ofContMDiffSection_zeroOneSobolevSections A volume (p := p) 0 hp_top).mono ?_
    rintro w ⟨τ, hτ, hw⟩
    obtain ⟨u, hu⟩ :=
      exists_torusCauchyRiemannSobolevL_phase_eq A (p := p) hω hω₁ hω₂ hΛ hc₁ hc₂ τ hτ
    exact ⟨u, Subtype.ext (hu.trans hw.symm)⟩
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at hclosed
  rw [← Set.range_eq_univ, ← hclosed.closure_eq]
  exact hdense.closure_eq

end Sobolev

/-! ### The index of the normal operator of a torus -/

section Index

variable [IsZLattice ℝ Λ.toIntSubmodule]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {ν μ : ℂ ⧸ Λ → ℂ}
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The Riemann–Roch theorem for the trivial line over a torus.** For a full lattice `Λ ⊆ ℂ`,
smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ` and `1 < p < ∞`, the realization
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of the normal operator `∂bar + ν + μ conj` has
index `0`. -/
theorem index_torusCauchyRiemannSobolevL_eq_zero (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).index = 0 := by
  obtain ⟨ω₁, ω₂, hω₁, hω₂, hω, hΛ, c, hc₁, hc₂⟩ := exists_basis_and_phase (Λ := Λ)
  rw [index_torusCauchyRiemannSobolevL_eq A contMDiff_const contMDiff_const p hν hμ hp hp_top]
  exact ContinuousLinearMap.index_eq_zero_of_bijective _
    (bijective_torusCauchyRiemannSobolevL_phase A hω hω₁ hω₂ hΛ hc₁ hc₂ hp hp_top)

/-- **Injective realizations are invertible.** For a full lattice `Λ ⊆ ℂ`, smooth coefficients and
`1 < p < ∞`, if the realization of the normal operator `∂bar + ν + μ conj` of the torus `ℂ ⧸ Λ` has
zero kernel, for instance when the normal operator has no nonzero solution twisted by a sign
character (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_signTwisted`), then it is bijective,
since its index is `0`. -/
theorem bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot (hp : 1 < p) (hp_top : p ≠ ⊤)
    (h : (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥) :
    Function.Bijective (torusCauchyRiemannSobolevL A hν hμ p) := by
  have := (isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp hp_top).finite_coker
  exact ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _ (LinearMap.ker_eq_bot.1 h)
    (index_torusCauchyRiemannSobolevL_eq_zero A hν hμ hp hp_top)

/-- For a full lattice `L ⊆ ℂ` and `1 < p < ∞`, the cokernel of the realization of `∂bar` on
functions over `ℂ ⧸ L`, the normal operator with zero coefficients, has real dimension `2`, like
its kernel (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_zero`). -/
theorem finrank_cokernel_torusCauchyRiemannSobolevL_zero {L : Submodule ℤ ℂ} [DiscreteTopology L]
    [IsZLattice ℝ L]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ L.toAddSubgroup) ℂ (Trivial (ℂ ⧸ L.toAddSubgroup) ℂ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.finrank ℝ (_ ⧸ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).range) = 2 := by
  have : IsZLattice ℝ L.toAddSubgroup.toIntSubmodule :=
    ⟨by rw [Submodule.toAddSubgroup_toIntSubmodule]; exact IsZLattice.span_top⟩
  have h := ContinuousLinearMap.index_eq_finrank_sub (torusCauchyRiemannSobolevL A
    (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p)
  rw [index_torusCauchyRiemannSobolevL_eq_zero A contMDiff_const contMDiff_const hp hp_top,
    finrank_ker_torusCauchyRiemannSobolevL_zero A hp] at h
  omega

end Index

end TauCeti
