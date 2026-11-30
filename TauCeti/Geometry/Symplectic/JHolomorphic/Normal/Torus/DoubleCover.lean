/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Algebra.Order.Ring.Square

/-!
# The realizations of the normal operator of a torus on its double covers

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus may occur with multiplicity, and the
multiply covered tori are governed by the normal operators on the unbranched covers of `C`. A
nonzero sign character `ι : Λ → ℤ/2` defines the double cover `C' = ℂ ⧸ Λ'` with
`Λ' = ker ι ⊆ Λ`, and the normal operator of `C'` is `D` with the same coefficients, pulled back.
This file compares the Fredholm realizations `W^{1,p} → Lᵖ` of these operators
(`TauCeti.torusCauchyRiemannSobolevL`), extending to them the splitting of twisted solutions of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel`.

**`C¹` solutions.** The kernel of a realization on `ℂ ⧸ Λ` consists of smooth sections, whose lifts
are exactly the `C¹` periodic solutions of `D` on the plane. So it is identified with the
periodic elements of `TauCeti.contDiffCauchyRiemannKernel ν μ`, the `C¹` solutions of
`∂bar v + ν v + μ conj v = 0` (`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`). The phase frame
`e_c` of a sign character `χ` (`TauCeti.linearPhase`) is smooth, so the identification of the
twisted operator with a periodic one (`TauCeti.phaseKernelEquiv`) restricts to `C¹` solutions
(`TauCeti.phaseContDiffKernelEquiv`): the kernel of the realization of the periodic operator in
the phase frame is the space of `C¹` solutions of `D` twisted by `χ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`).

**The double cover.** For `Λ' = ker ι`, the sections of the trivial line over `C'` are the maps
periodic along `ker ι`, and these split into maps periodic along `Λ` and maps twisted by `ι`.
Hence, with `D_ι` the realization on `C` of the operator twisted by `ι` in the phase frame of `ι`:

* the realization on `C'` is injective exactly when the realizations of `D` and of `D_ι` on `C`
  are (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`): the normal operator of
  the double cover is nondegenerate exactly when `D` and its twist by `ι` are;
* for `ι ≠ 0` and `1 < p < ∞` the dimension of its kernel is the sum of theirs
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`);
* for a sign character `φ` of `ker ι` that is not the restriction of a sign character of `Λ`, the
  realization on `C'` of the operator twisted by `φ`, in the phase frame of `φ`, has a kernel of
  even dimension (`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`). The
  translation by an element `ω₀ ∈ Λ` with `ι ω₀ = 1` squares to `-1` on the twisted solutions
  (`TauCeti.signTwistedTranslate_mul_self`), a complex structure on the kernel; so the kernels of
  these operators can only change by even dimensions.

The coefficients are given on each torus, with the relations between their lifts to the plane as
hypotheses, so the statements apply to any choice of realization of the coefficients.

## Main definitions

* `TauCeti.contDiffCauchyRiemannKernel ν μ`: the `C¹` solutions of `∂bar v + ν v + μ conj v = 0`.
* `TauCeti.phaseContDiffKernelEquiv`: the phase frame on `C¹` twisted solutions.
* `TauCeti.kerTorusCauchyRiemannSobolevLEquiv`,
  `TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`: the kernel of a realization as a space
  of `C¹` periodic, respectively twisted, solutions on the plane.

## Main results

* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`: nondegeneracy on the double
  cover.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`: the kernel on the double cover
  is the sum of the periodic and the twisted kernels.
* `TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`: the twists of the double
  cover that are not pulled back from the torus have even-dimensional kernels.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

/-! ### `C¹` solutions on the plane -/

/-- The **`C¹` solutions of the normal Cauchy–Riemann equation**
`∂bar v + ν v + μ conj v = 0` on the plane: the continuously differentiable elements of
`TauCeti.cauchyRiemannKernel ν μ`. Lifts of sections of the trivial line over a torus `ℂ ⧸ Λ` in the
kernel of a Fredholm realization of the operator are exactly its `Λ`-periodic elements
(`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`). -/
def contDiffCauchyRiemannKernel (ν μ : ℂ → ℂ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {v | v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v}
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, hv.2.add hw.2⟩
  zero_mem' := ⟨zero_mem _, contDiff_zero_fun⟩
  smul_mem' c _ hv := ⟨Submodule.smul_mem _ c hv.1, hv.2.const_smul c⟩

variable {ν μ v : ℂ → ℂ}

@[simp]
theorem mem_contDiffCauchyRiemannKernel :
    v ∈ contDiffCauchyRiemannKernel ν μ ↔ v ∈ cauchyRiemannKernel ν μ ∧ ContDiff ℝ 1 v :=
  Iff.rfl

/-- **Translation invariance.** If the coefficients `ν` and `μ` are invariant under the
translation by `a`, then so are the `C¹` solutions of `D`. -/
theorem translate_mem_contDiffCauchyRiemannKernel {a : ℂ} (hν : ∀ z, ν (z + a) = ν z)
    (hμ : ∀ z, μ (z + a) = μ z) (hv : v ∈ contDiffCauchyRiemannKernel ν μ) :
    (fun z ↦ v (z + a)) ∈ contDiffCauchyRiemannKernel ν μ :=
  ⟨translate_mem_cauchyRiemannKernel hν hμ hv.1, hv.2.comp (contDiff_id.add contDiff_const)⟩

/-- The `C¹` solutions of an operator whose coefficients are lifted from `ℂ ⧸ Λ` are invariant
under the translations by `Λ`. -/
theorem translate_mem_contDiffCauchyRiemannKernel_quotientMk {Λ : AddSubgroup ℂ}
    (ν μ : ℂ ⧸ Λ → ℂ) (g : Λ) {v : ℂ → ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :
    (fun z ↦ v (z + Λ.subtype g)) ∈
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) :=
  translate_mem_contDiffCauchyRiemannKernel
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property])
    (fun z ↦ by rw [AddSubgroup.coe_subtype, QuotientAddGroup.mk_add_of_mem z g.property]) hv

/-! ### The phase frame on `C¹` solutions -/

section Phase

variable {G : Type*} [AddCommGroup G] {j : G →+ ℂ} {χ : G →+ ZMod 2} (c : ℂ →L[ℝ] ℝ)

/-- Multiplication by the phase `e_c` preserves `C¹` maps, and so does its inverse. -/
private theorem contDiff_linearPhase_mul_iff {w : ℂ → ℂ} :
    ContDiff ℝ 1 (linearPhase c * w) ↔ ContDiff ℝ 1 w := by
  refine ⟨fun h ↦ ?_, fun h ↦ (contDiff_linearPhase c).mul h⟩
  have hinv : ContDiff ℝ 1 fun z ↦ (linearPhase c z)⁻¹ :=
    (contDiff_linearPhase c).inv (linearPhase_ne_zero c)
  convert hinv.mul h using 1
  ext z
  simp

/-- **`C¹` twisted solutions in the phase frame.** If `exp (2π i c (j g)) = (-1) ^ χ g` for every
`g`, multiplication by the phase `e_c` carries the `C¹` solutions periodic along `j` of
`∂bar + (ν + κ) + μ e_(-2c) conj`, with `κ = π i (c 1 + i c i)`, onto the `C¹` solutions of
`∂bar + ν + μ conj` twisted by `χ`. -/
theorem map_frameMulEquiv_linearPhase_signTwisted_inf_contDiffCauchyRiemannKernel
    (hc : ∀ g, cexp (2 * π * I * c (j g)) = ((hilbertSign (χ g) : ℤ) : ℂ)) (ν μ : ℂ → ℂ) :
    (signTwisted ℝ j 0 ⊓ contDiffCauchyRiemannKernel (fun z ↦ ν z + π * I * (c 1 + I * c I))
        (fun z ↦ μ z * linearPhase (-2 • c) z)).map
        (frameMulEquiv (linearPhase c) (linearPhase_ne_zero c) : (ℂ → ℂ) →ₗ[ℝ] (ℂ → ℂ)) =
      signTwisted ℝ j χ ⊓ contDiffCauchyRiemannKernel ν μ := by
  -- Without regularity this is the change of frame by `e_c`, with the coefficients of
  -- `TauCeti.phaseKernelEquiv`.
  have hmap := map_frameMulEquiv_signTwisted_inf_cauchyRiemannKernel (ν := ν) (μ := μ) (χ' := 0)
    (differentiable_linearPhase c) (linearPhase_ne_zero c) (linearPhase_mem_signTwisted c hc)
  have hν : (fun z ↦ ν z + conjWirtingerDeriv (linearPhase c) z 1 / linearPhase c z) =
      fun z ↦ ν z + π * I * (c 1 + I * c I) :=
    funext fun z ↦ by
      rw [conjWirtingerDeriv_linearPhase, mul_div_cancel_right₀ _ (linearPhase_ne_zero c z)]
  have hμ : (fun z ↦ μ z * conj (linearPhase c z) / linearPhase c z) =
      fun z ↦ μ z * linearPhase (-2 • c) z :=
    funext fun z ↦ by rw [mul_div_assoc, conj_linearPhase_div]
  rw [add_zero, hν, hμ] at hmap
  ext v
  have key := congrArg (v ∈ ·) hmap
  simp only [Submodule.mem_map_equiv, frameMulEquiv_symm_apply, eq_iff_iff] at key
  rw [Submodule.mem_map_equiv, frameMulEquiv_symm_apply]
  -- It remains to compare regularity: `v = e_c w` is `C¹` exactly when `w = e_c⁻¹ v` is.
  have hv : v = linearPhase c * ((linearPhase c)⁻¹ * v) := by
    ext z
    simp
  have hC : ContDiff ℝ 1 v ↔ ContDiff ℝ 1 ((linearPhase c)⁻¹ * v) := by
    conv_lhs => rw [hv]
    exact contDiff_linearPhase_mul_iff c
  simp only [Submodule.mem_inf, mem_contDiffCauchyRiemannKernel] at key ⊢
  tauto

/-- **The phase frame on `C¹` twisted solutions.** If `exp (2π i c (j g)) = (-1) ^ χ g` for every
`g`, multiplication by the phase `e_c` is a linear equivalence from the `C¹` solutions periodic
along `j` of `∂bar + (ν + κ) + μ e_(-2c) conj`, with `κ = π i (c 1 + i c i)`, onto the `C¹`
solutions of `∂bar + ν + μ conj` twisted by `χ`. It is `TauCeti.phaseKernelEquiv` on `C¹`
solutions. -/
def phaseContDiffKernelEquiv
    (hc : ∀ g, cexp (2 * π * I * c (j g)) = ((hilbertSign (χ g) : ℤ) : ℂ)) (ν μ : ℂ → ℂ) :
    ↥(signTwisted ℝ j 0 ⊓ contDiffCauchyRiemannKernel (fun z ↦ ν z + π * I * (c 1 + I * c I))
        (fun z ↦ μ z * linearPhase (-2 • c) z)) ≃ₗ[ℝ]
      ↥(signTwisted ℝ j χ ⊓ contDiffCauchyRiemannKernel ν μ) :=
  (frameMulEquiv (linearPhase c) (linearPhase_ne_zero c)).ofSubmodules _ _
    (map_frameMulEquiv_linearPhase_signTwisted_inf_contDiffCauchyRiemannKernel c hc ν μ)

@[simp]
theorem coe_phaseContDiffKernelEquiv_apply
    (hc : ∀ g, cexp (2 * π * I * c (j g)) = ((hilbertSign (χ g) : ℤ) : ℂ)) (ν μ : ℂ → ℂ)
    (w : ↥(signTwisted ℝ j 0 ⊓
      contDiffCauchyRiemannKernel (fun z ↦ ν z + π * I * (c 1 + I * c I))
        (fun z ↦ μ z * linearPhase (-2 • c) z))) :
    (phaseContDiffKernelEquiv c hc ν μ w : ℂ → ℂ) = linearPhase c * w := by
  rw [phaseContDiffKernelEquiv, LinearEquiv.ofSubmodules_apply, frameMulEquiv_apply]

@[simp]
theorem coe_phaseContDiffKernelEquiv_symm_apply
    (hc : ∀ g, cexp (2 * π * I * c (j g)) = ((hilbertSign (χ g) : ℤ) : ℂ)) (ν μ : ℂ → ℂ)
    (v : ↥(signTwisted ℝ j χ ⊓ contDiffCauchyRiemannKernel ν μ)) :
    ((phaseContDiffKernelEquiv c hc ν μ).symm v : ℂ → ℂ) = (linearPhase c)⁻¹ * v := by
  rw [phaseContDiffKernelEquiv, LinearEquiv.ofSubmodules_symm_apply, frameMulEquiv_symm_apply]

end Phase

/-! ### The kernel of a realization on the plane -/

section Realization

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] {ν μ : ℂ ⧸ Λ → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The lifts of the kernel of the realization, as maps on the plane, are the `C¹` periodic
solutions (`TauCeti.mem_range_kerTorusCauchyRiemannSobolevLLift_iff`). -/
private theorem range_subtype_comp_kerTorusCauchyRiemannSobolevLLift (hp : 1 < p) :
    LinearMap.range ((Submodule.subtype _).comp (kerTorusCauchyRiemannSobolevLLift A hν hμ hp)) =
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
  ext v
  refine ⟨?_, fun ⟨h₀, hk, hv⟩ ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    have hw := (mem_range_kerTorusCauchyRiemannSobolevLLift_iff A hν hμ hp).1 ⟨w, rfl⟩
    exact ⟨(kerTorusCauchyRiemannSobolevLLift A hν hμ hp w).property.1,
      (kerTorusCauchyRiemannSobolevLLift A hν hμ hp w).property.2, hw⟩
  · obtain ⟨w, hw⟩ := (mem_range_kerTorusCauchyRiemannSobolevLLift_iff A hν hμ hp
      (v := ⟨v, h₀, hk⟩)).2 hv
    exact ⟨w, congrArg Subtype.val hw⟩

/-- **The kernel of the realization as `C¹` periodic solutions.** For `p > 1`, lifting to the plane
is a linear equivalence from the kernel of the realization `W^{1,p} → Lᵖ` of
`∂bar + ν + μ conj` on `ℂ ⧸ Λ` onto the `C¹` `Λ`-periodic solutions on `ℂ` of the operator with the
lifted coefficients. -/
def kerTorusCauchyRiemannSobolevLEquiv (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) :=
  (LinearEquiv.ofInjective ((Submodule.subtype _).comp
    (kerTorusCauchyRiemannSobolevLLift A hν hμ hp)) ((Submodule.injective_subtype _).comp
      (kerTorusCauchyRiemannSobolevLLift_injective A hν hμ hp))).trans
    (LinearEquiv.ofEq _ _ (range_subtype_comp_kerTorusCauchyRiemannSobolevLLift A hν hμ hp))

@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquiv_apply (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A hν hμ p).ker) :
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp w : ℂ → ℂ) =
      kerTorusCauchyRiemannSobolevLLift A hν hμ hp w := by
  -- Unfold with `delta`: generating the equation lemma of the definition times out.
  delta kerTorusCauchyRiemannSobolevLEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  rfl

variable {χ : Λ →+ ZMod 2} (c : ℂ →L[ℝ] ℝ)

/-- **The kernel of the realization of a twisted operator in its phase frame.** Let `c` be a real
linear form lifting the sign character `χ`, `exp (2π i c ω) = (-1) ^ χ ω` on `Λ`, and let the
coefficients on `ℂ ⧸ Λ` be those of `∂bar + ν₀ + μ₀ conj` in the phase frame `e_c`:
`ν = ν₀ + π i (c 1 + i c i)` and `μ = μ₀ e_(-2c)` on `ℂ`. For `p > 1`, the kernel of the realization
on `ℂ ⧸ Λ` is linearly equivalent, by lifting and multiplying by `e_c`, to the `C¹` solutions of
`∂bar v + ν₀ v + μ₀ conj v = 0` twisted by `χ`. -/
def kerTorusCauchyRiemannSobolevLEquivSignTwisted
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀) :=
  (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).trans
    ((LinearEquiv.ofEq _ _ (by rw [funext hν₀, funext hμ₀])).trans
      (phaseContDiffKernelEquiv c hc ν₀ μ₀))

@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquivSignTwisted_apply
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A hν hμ p).ker) :
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν hμ c hc hν₀ hμ₀ hp w : ℂ → ℂ) =
      linearPhase c * kerTorusCauchyRiemannSobolevLLift A hν hμ hp w := by
  simp [kerTorusCauchyRiemannSobolevLEquivSignTwisted]

end Realization

/-! ### The double cover -/

section DoubleCover

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {ι : Λ →+ ZMod 2}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- On the double cover `ℂ ⧸ ker ι`, the periodic `C¹` solutions of the pulled-back operator are
the `C¹` solutions periodic along `ker ι`, which split into those periodic along `Λ` and those
twisted by `ι`. -/
private theorem signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup
    (hΛ' : Λ' = ι.ker.map Λ.subtype) (ν μ : ℂ ⧸ Λ → ℂ) :
    signTwisted ℝ Λ'.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) =
      signTwisted ℝ Λ.subtype 0 ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊔
        signTwisted ℝ Λ.subtype ι ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
  subst hΛ'
  have hz : (0 : Λ →+ ZMod 2).domRestrict ι.ker = 0 := by ext; simp
  have h := signTwisted_domRestrict_ker_inf_eq_sup (j := Λ.subtype) (χ := 0) (ι := ι)
    (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g)
  rw [hz, zero_add] at h
  rw [signTwisted_subtype_map_zero, h]

variable {ν μ ν' μ' νc μc : ℂ ⧸ Λ → ℂ} {ν'' μ'' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc) (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc)
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')
  (c : ℂ →L[ℝ] ℝ)

/-- **Nondegeneracy on a double cover.** Let `ι` be a sign character of `Λ` and `Λ' = ker ι`, so
that `ℂ ⧸ Λ'` is a double cover of the torus `ℂ ⧸ Λ` when `ι ≠ 0`. Let the coefficients `ν''`, `μ''`
on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`, and let `νc`, `μc` be the coefficients of
`∂bar + ν + μ conj` in the phase frame `e_c` of a lift `c` of `ι`. For `p > 1`, the realization of
the pulled-back operator on `ℂ ⧸ Λ'` is injective exactly when the realizations on `ℂ ⧸ Λ` of the
operator and of its twist by `ι`, in the phase frame, are. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (ι g) : ℤ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥ ↔
      (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ ∧
        (torusCauchyRiemannSobolevL A hνc hμc p).ker = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq
      hp).toEquiv.subsingleton_congr]
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.subsingleton_iff_eq_bot,
    Submodule.subsingleton_iff_eq_bot, funext hν''_eq, funext hμ''_eq,
    signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup hΛ', sup_eq_bot_iff]

/-- **The kernel on a double cover.** In the setting of
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`, with `ι ≠ 0` and
`1 < p < ∞`, the kernel of the realization of the pulled-back operator on the double cover
`ℂ ⧸ ker ι` has dimension the sum of the dimensions of the kernels of the realizations on `ℂ ⧸ Λ`
of the operator and of its twist by `ι`, in the phase frame. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (ι g) : ℤ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker =
      Module.finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker +
        Module.finrank ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker := by
  have e₀ := kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp
  have eι := kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq hp
  -- The two summands are finite-dimensional, as kernels of Fredholm operators.
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp hp_top).finite_ker
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A hνc hμc p hp hp_top).finite_ker
  have := Module.Finite.equiv e₀
  have := Module.Finite.equiv eι
  -- They are disjoint, as maps periodic along `Λ` and maps twisted by `ι ≠ 0`.
  have hdisj : signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊓
        (signTwisted ℝ Λ.subtype ι ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) = ⊥ := by
    have h := disjoint_signTwisted_add (R := ℝ) (E := ℂ) (j := Λ.subtype) (χ := 0) hι
    rw [zero_add] at h
    exact (h.mono inf_le_left inf_le_left).eq_bot
  rw [(kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).finrank_eq, e₀.finrank_eq,
    eι.finrank_eq, funext hν''_eq, funext hμ''_eq,
    signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup hΛ',
    ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj, finrank_bot, add_zero]

omit [DiscreteTopology Λ] in
/-- **Even kernels on a double cover.** Let `ι` be a sign character of `Λ`, `Λ' = ker ι`, and `φ` a
sign character of `ker ι` that is not the restriction of a sign character of `Λ`. Let `c` be a
real linear form lifting `φ`, `exp (2π i c ω) = (-1) ^ φ ω` on `ker ι`, and let the coefficients
`ν''`, `μ''` on `ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj` in the phase frame
`e_c`. For `p > 1`, the realization on the double cover `ℂ ⧸ Λ'` has a kernel of even dimension:
the translation by an element `ω₀` of `Λ` with `ι ω₀ = 1` is a complex structure on it
(`TauCeti.signTwistedTranslate_mul_self`). (An infinite-dimensional space has `finrank` zero.) -/
theorem even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker
    (hΛ' : Λ' = ι.ker.map Λ.subtype) {φ : ι.ker →+ ZMod 2}
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict ι.ker g)) =
      ((hilbertSign (φ g) : ℤ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    Even (Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker) := by
  subst hΛ'
  rw [(kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).finrank_eq,
    signTwisted_subtype_map_zero, funext hν''_eq, funext hμ''_eq,
    (phaseContDiffKernelEquiv c hc _ _).finrank_eq]
  exact even_finrank_signTwisted_domRestrict_ker_inf not_isSquare_neg_one
    (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g) hφ

end DoubleCover

end TauCeti
