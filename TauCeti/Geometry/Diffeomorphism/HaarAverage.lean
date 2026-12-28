/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic

/-!
# Haar averages of operators over a group of diffeomorphisms

Let `ρ : G →* (M ≃ₘ M)` be an action of a group `G` on a manifold `M` by diffeomorphisms, and let
`ν` be a measure on `G`, such as a Haar measure. The **Haar average** of an operator `P` on the
complex-valued `C^n` functions on `M` is the operator

`avg(P) u (x) = ∫ ((ρ g)_* P) u (x) dν(g)`,

where `(ρ g)_* P : u ↦ P (u ∘ ρ g) ∘ (ρ g)⁻¹` is the pushforward
(`Diffeomorph.pushforwardOperator`). It is the analogue for infinite groups of the finite average
`|G|⁻¹ ∑_g (ρ g)_* P` of `TauCeti.Geometry.Diffeomorphism.PushforwardOperator`. This file proves
its basic properties:

* `TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral`: for a left-invariant measure `ν`,
  the Haar average of any operator commutes with the action, `(ρ h)_* avg(P) = avg(P)`.
* `TauCeti.integral_pushforwardOperator_apply_of_forall_eq`: for a probability measure `ν`, the
  Haar average of an invariant operator is the operator itself; in particular, for the trivial
  action, averaging does nothing.
* `TauCeti.exists_isCompact_superset_forall_apply_mem_iff`: for a compact space `G` with continuous
  inverse action, every compact subset of `M` lies in an invariant one. This is what localizes
  averaging on a noncompact `M`.
* `TauCeti.integral_pushforwardOperator_apply_eq_integral`: on a compact manifold `M` with a finite
  measure `μ` preserved by the action of a compact space `G`, the Haar average of the integral
  operator with a continuous kernel `K` is the integral operator with the averaged kernel
  `K_ν(x, y) = ∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)`; its integrand is integrable
  (`TauCeti.integrable_pushforwardOperator_apply`). Each `(ρ g)_* P` is the integral operator
  with kernel `K((ρ g)⁻¹ x, (ρ g)⁻¹ y)`
  (`Diffeomorph.pushforwardOperator_apply_eq_integral_of_measurePreserving`).
* `TauCeti.contMDiff_integral_symm_symm`: if `G` is a compact manifold whose inverse action
  `(g, x) ↦ (ρ g)⁻¹ x` is `C^m`, the averaged kernel of a `C^m` kernel is `C^m`.

The invariance is the left invariance of `ν`, through `(ρ h)_* (ρ g)_* = (ρ (h g))_*`. The kernel
formula changes variables along the measure-preserving `ρ g` and applies Fubini's theorem on the
compact space `G × M`; the smoothness of the averaged kernel is differentiation under the integral
over the compact parameter manifold `G` (`ContMDiff.parametric_integral`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging operators over a compact group).
-/

public section

noncomputable section

open MeasureTheory Function Diffeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [MeasurableSpace G] {ν : Measure G} {ρ : G →* (M ≃ₘ^n⟮I, I⟯ M)}
  {P Q : Module.End ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- **The Haar average is invariant.** If `ν` is left-invariant and `Q` is the Haar average of
`P`, that is `Q u (x) = ∫ ((ρ g)_* P) u (x) dν(g)` for all `u` and `x`, then `Q` commutes with the
action: `(ρ h)_* Q = Q` for every `h ∈ G`. -/
theorem pushforwardOperator_eq_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant]
    (hQ : ∀ u x, Q u x = ∫ g, (ρ g).pushforwardOperator P u x ∂ν) (h : G) :
    (ρ h).pushforwardOperator Q = Q := by
  ext u x
  rw [pushforwardOperator_apply_apply, hQ, hQ]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun g ↦ (ρ g).pushforwardOperator P u x) h)
  congr 1
  ext g
  have hmul : (ρ h * ρ g).pushforwardOperator P =
      (ρ h).pushforwardOperator ((ρ g).pushforwardOperator P) := by
    simpa using DFunLike.congr_fun (map_mul (pushforwardOperatorHom I M n) (ρ h) (ρ g)) P
  rw [map_mul, hmul, pushforwardOperator_apply_apply (ρ h)]

/-- **Averaging fixes invariant operators.** For a probability measure `ν`, the Haar average
`u ↦ ∫ ((ρ g)_* P) u dν(g)` of an operator `P` with `(ρ g)_* P = P` for every `g` is `P`. In
particular averaging over the trivial action does nothing. -/
theorem integral_pushforwardOperator_apply_of_forall_eq [IsProbabilityMeasure ν]
    (hP : ∀ g, (ρ g).pushforwardOperator P = P) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν = P u x := by
  simp [hP]

omit [MeasurableSpace G] in
/-- **Compact sets lie in invariant compact sets.** If a compact space `G` with a group structure
acts on `M` by diffeomorphisms `ρ g` and the inverse action `(g, x) ↦ (ρ g)⁻¹ x` is continuous,
then every compact set `K` is contained in a compact set `K'` invariant under the action, namely
the image of `G × K` under the inverse action. -/
theorem exists_isCompact_superset_forall_apply_mem_iff [TopologicalSpace G] [CompactSpace G]
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧ ∀ g x, ρ g x ∈ K' ↔ x ∈ K' := by
  have hsymm (g : G) (x : M) : (ρ g).symm x = ρ g⁻¹ x := by rw [map_inv]; rfl
  have hmul (g h : G) (x : M) : ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
  have hmaps (g : G) (x : M) (hx : x ∈ (fun p : G × M ↦ (ρ p.1).symm p.2) '' (Set.univ ×ˢ K)) :
      ρ g x ∈ (fun p : G × M ↦ (ρ p.1).symm p.2) '' (Set.univ ×ˢ K) := by
    obtain ⟨⟨h, k⟩, hk, rfl⟩ := hx
    exact ⟨(h * g⁻¹, k), ⟨Set.mem_univ _, hk.2⟩, by simp only [hsymm, mul_inv_rev, inv_inv, hmul]⟩
  refine ⟨_, (isCompact_univ.prod hK).image hρ, fun x hx ↦ ⟨(1, x), ⟨Set.mem_univ _, hx⟩, ?_⟩,
    fun g x ↦ ⟨fun hx ↦ ?_, hmaps g x⟩⟩
  · simp only [map_one]
    rfl
  · simpa only [← hsymm, (ρ g).symm_apply_apply] using hmaps g⁻¹ _ hx

section Kernel

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]
  (ν) [IsFiniteMeasure ν] {K : M × M → ℂ}

/-- **The averaged kernel is smooth.** If `K` is a `C^m` function on `M × M` and the inverse
action `(g, x) ↦ (ρ g)⁻¹ x` of a compact manifold `G` on `M` is `C^m`, then the average
`(x, y) ↦ ∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)` is `C^m`, for every finite measure `ν` on `G`. -/
theorem contMDiff_integral_symm_symm {m : ℕ∞} [IsManifold I m M] [ChartedSpace H' G]
    [IsManifold J m G] [T2Space G] (hK : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) m K)
    (hρ : ContMDiff (J.prod I) I m fun p : G × M ↦ (ρ p.1).symm p.2) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℂ) m
      fun p : M × M ↦ ∫ g, K ((ρ g).symm p.1, (ρ g).symm p.2) ∂ν :=
  ContMDiff.parametric_integral (f := fun (p : M × M) (g : G) ↦
      K ((ρ g).symm p.1, (ρ g).symm p.2))
    (hK.comp ((hρ.comp (contMDiff_snd.prodMk (contMDiff_fst.comp contMDiff_fst))).prodMk
      (hρ.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))))

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The kernel of a pushforward.** If the diffeomorphism `Φ` preserves `μ`, the pushforward
`Φ_* P` of the integral operator `P u (x) = ∫ K(x, y) u(y) dμ(y)` is the integral operator with
kernel `K(Φ⁻¹ x, Φ⁻¹ y)`. -/
theorem _root_.Diffeomorph.pushforwardOperator_apply_eq_integral_of_measurePreserving
    (Φ : M ≃ₘ^n⟮I, I⟯ M) (hΦ : MeasurePreserving Φ μ μ)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Φ.pushforwardOperator P u x = ∫ y, K (Φ.symm x, Φ.symm y) * u y ∂μ := by
  rw [pushforwardOperator_apply_apply, hP]
  simpa using hΦ.integral_comp Φ.toHomeomorph.measurableEmbedding
    fun y ↦ K (Φ.symm x, Φ.symm y) * u y

/-- The integrand `(g, y) ↦ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) u(y)` of the Haar average of an integral
operator is continuous on the compact space `G × M`, hence integrable. -/
private theorem integrable_kernel_symm_symm_mul [CompactSpace M] [SecondCountableTopology M]
    [IsFiniteMeasure μ] (hK : Continuous K) (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Integrable (fun q : G × M ↦ K ((ρ q.1).symm x, (ρ q.1).symm q.2) * u q.2) (ν.prod μ) :=
  ((hK.comp ((hρ.comp (continuous_fst.prodMk continuous_const)).prodMk hρ)).mul
    (u.contMDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- **The Haar average of an integral operator is well defined.** Under the hypotheses of
`TauCeti.integral_pushforwardOperator_apply_eq_integral`, the integrand
`g ↦ ((ρ g)_* P) u (x)` of the Haar average of the integral operator `P` with a continuous kernel
is integrable for the finite measure `ν`. -/
theorem integrable_pushforwardOperator_apply [CompactSpace M] [SecondCountableTopology M]
    [IsFiniteMeasure μ] (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ) (hK : Continuous K)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Integrable (fun g ↦ (ρ g).pushforwardOperator P u x) ν :=
  (integrable_kernel_symm_symm_mul ν hK hρ u x).integral_prod_left.congr
    (.of_forall fun g ↦
      ((ρ g).pushforwardOperator_apply_eq_integral_of_measurePreserving (hμρ g) hP u x).symm)

/-- **The kernel of the Haar average.** Let `P u (x) = ∫ K(x, y) u(y) dμ(y)` be an integral
operator with a continuous kernel on a compact second-countable manifold `M` with a finite measure
`μ`. Let a compact space `G` act on `M` by diffeomorphisms `ρ g` preserving `μ`, with continuous
inverse action `(g, x) ↦ (ρ g)⁻¹ x` on `G × M`, and let `ν` be a finite measure on `G`. Then the
Haar average of `P` is the integral operator with the averaged kernel:

`∫ ((ρ g)_* P) u (x) dν(g) = ∫ (∫ K((ρ g)⁻¹ x, (ρ g)⁻¹ y) dν(g)) u(y) dμ(y)`. -/
theorem integral_pushforwardOperator_apply_eq_integral [CompactSpace M]
    [SecondCountableTopology M] [IsFiniteMeasure μ]
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ) (hK : Continuous K)
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hP : ∀ u x, P u x = ∫ y, K (x, y) * u y ∂μ) (u : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    ∫ g, (ρ g).pushforwardOperator P u x ∂ν =
      ∫ y, (∫ g, K ((ρ g).symm x, (ρ g).symm y) ∂ν) * u y ∂μ := by
  simp_rw [fun g ↦ (ρ g).pushforwardOperator_apply_eq_integral_of_measurePreserving (hμρ g) hP,
    ← integral_mul_const]
  -- Fubini's theorem on the compact space `G × M`.
  exact integral_integral_swap (integrable_kernel_symm_symm_mul ν hK hρ u x)

end Kernel

end TauCeti
