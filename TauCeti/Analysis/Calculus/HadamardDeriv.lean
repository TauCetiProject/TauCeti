/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-!
# Hadamard derivatives

A map `φ : D → F` between real normed spaces is *Hadamard differentiable* at `θ`, within a
domain `dom ⊆ D` and tangentially to a set `D₀ ⊆ D`, with derivative a continuous linear map
`φ' : D →L[ℝ] F`, if `θ ∈ dom` and

  `(φ(θ + tₙ hₙ) - φ(θ)) / tₙ → φ'(h)`

whenever `tₙ > 0`, `tₙ → 0`, `hₙ → h ∈ D₀` and `θ + tₙ hₙ ∈ dom` for all `n`
(`TauCeti.HasHadamardDerivWithinAt`). This is the notion of differentiability behind the
functional delta method of asymptotic statistics: it is weaker than Fréchet differentiability
in infinite dimensions, and still has a chain rule.

## Main definitions

* `TauCeti.HasHadamardDerivWithinAt φ dom D₀ φ' θ`: Hadamard differentiability of `φ` at `θ`
  within `dom`, tangentially to `D₀`, with derivative `φ'`.

## Main results

* `TauCeti.HasHadamardDerivWithinAt.hasDerivAt`: differentiation along a line in the domain.
* `TauCeti.HasHadamardDerivWithinAt.comp`: the chain rule.
* `HasFDerivWithinAt.hasHadamardDerivWithinAt`, `HasFDerivAt.hasHadamardDerivWithinAt`: a
  Fréchet derivative within `dom` (in particular a Fréchet derivative) at `θ ∈ dom` is a
  Hadamard derivative, for every tangent set.
* `TauCeti.hasHadamardDerivWithinAt_univ_iff_hasFDerivAt`: in finite dimensions, with `dom` a
  neighbourhood of `θ` and the tangent set `D₀ = univ`, Hadamard differentiability is Fréchet
  differentiability.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §20.2,
  pp. 296–298, and Theorem 20.9, p. 298.
-/

public section

open Filter Set Topology

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace TauCeti

/-- Hadamard differentiability of `φ` at `θ`, within the domain `dom` and tangentially to `D₀`,
with derivative `φ'`: `θ ∈ dom` and `(φ (θ + tₙ hₙ) - φ θ) / tₙ → φ' h` whenever `tₙ > 0`,
`tₙ → 0`, `hₙ → h ∈ D₀` and `θ + tₙ hₙ ∈ dom` for every `n`. -/
def HasHadamardDerivWithinAt (φ : D → F) (dom D₀ : Set D) (φ' : D →L[ℝ] F) (θ : D) : Prop :=
  θ ∈ dom ∧ ∀ (t : ℕ → ℝ) (h : ℕ → D) (v : D), (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
    Tendsto h atTop (𝓝 v) → v ∈ D₀ → (∀ n, θ + t n • h n ∈ dom) →
    Tendsto (fun n ↦ (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' v))

/-- The defining property of `TauCeti.HasHadamardDerivWithinAt`. -/
theorem hasHadamardDerivWithinAt_iff {φ : D → F} {dom D₀ : Set D} {φ' : D →L[ℝ] F} {θ : D} :
    HasHadamardDerivWithinAt φ dom D₀ φ' θ ↔
      θ ∈ dom ∧ ∀ (t : ℕ → ℝ) (h : ℕ → D) (v : D), (∀ n, 0 < t n) → Tendsto t atTop (𝓝 0) →
        Tendsto h atTop (𝓝 v) → v ∈ D₀ → (∀ n, θ + t n • h n ∈ dom) →
        Tendsto (fun n ↦ (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' v)) :=
  Iff.rfl

namespace HasHadamardDerivWithinAt

variable {φ : D → E} {dom D₀ : Set D} {φ' : D →L[ℝ] E} {θ : D}

/-- The base point of a Hadamard derivative lies in the domain. -/
theorem mem (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ) : θ ∈ dom :=
  hφ.1

/-- The difference quotients along `tₙ ↓ 0` and `hₙ → v ∈ D₀`, with `θ + tₙ hₙ ∈ dom`, converge to
the Hadamard derivative at `v`. -/
theorem tendsto (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ) {t : ℕ → ℝ} {h : ℕ → D} {v : D}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto h atTop (𝓝 v)) (hv₀ : v ∈ D₀)
    (hdom : ∀ n, θ + t n • h n ∈ dom) :
    Tendsto (fun n ↦ (t n)⁻¹ • (φ (θ + t n • h n) - φ θ)) atTop (𝓝 (φ' v)) :=
  hφ.2 t h v ht ht0 hv hv₀ hdom

/-- A Hadamard derivative gives the derivative along a line locally contained in the domain
when both orientations of the line belong to the tangent set. -/
theorem hasDerivAt (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ) {v : D}
    (hv : v ∈ D₀) (hneg : -v ∈ D₀) (hdom : ∀ᶠ t : ℝ in 𝓝 0, θ + t • v ∈ dom) :
    HasDerivAt (fun t : ℝ ↦ φ (θ + t • v)) (φ' v) 0 := by
  have right (w : D) (hw : w ∈ D₀) (hd : ∀ᶠ t : ℝ in 𝓝 0, θ + t • w ∈ dom) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (θ + t • w) - φ θ)) (𝓝[>] 0) (𝓝 (φ' w)) := by
    refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
    have hu0 := hu.mono_right nhdsWithin_le_nhds
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hu.eventually self_mem_nhdsWithin).and (hu0.eventually hd))
    rw [← tendsto_add_atTop_iff_nat N]
    exact hφ.tendsto (t := fun n ↦ u (n + N)) (fun n ↦ (hN _ (Nat.le_add_left N n)).1)
      ((tendsto_add_atTop_iff_nat N).2 hu0) tendsto_const_nhds hw
      (fun n ↦ (hN _ (Nat.le_add_left N n)).2)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  simp only [zero_add, zero_smul, add_zero]
  refine ⟨?_, right v hv hdom⟩
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
  have h := right (-v) hneg (by simpa only [smul_neg, neg_smul] using hn.eventually hdom)
  have hl : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hn.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ ht ↦ neg_pos.mpr ht⟩
  simpa [Function.comp_def] using (h.comp hl).neg

/-- **The chain rule for Hadamard derivatives**: if `φ` is Hadamard differentiable at `θ` within
`domφ` tangentially to `D₀`, `ψ` is Hadamard differentiable at `φ θ` within `domψ` tangentially
to `E₀`, `φ` maps `domφ` into `domψ` and `φ'` maps `D₀` into `E₀`, then `ψ ∘ φ` is Hadamard
differentiable at `θ` within `domφ` tangentially to `D₀`, with derivative `ψ' ∘ φ'`. -/
theorem comp {ψ : E → F} {domψ E₀ : Set E} {ψ' : E →L[ℝ] F}
    (hφ : HasHadamardDerivWithinAt φ dom D₀ φ' θ)
    (hψ : HasHadamardDerivWithinAt ψ domψ E₀ ψ' (φ θ)) (hmaps : MapsTo φ dom domψ)
    (htan : MapsTo φ' D₀ E₀) :
    HasHadamardDerivWithinAt (ψ ∘ φ) dom D₀ (ψ'.comp φ') θ := by
  refine ⟨hφ.mem, fun t h v ht ht0 hv hv₀ hdom ↦ ?_⟩
  -- With `kₙ = (φ (θ + tₙ hₙ) - φ θ) / tₙ → φ' v`, one has `φ (θ + tₙ hₙ) = φ θ + tₙ kₙ`.
  have hk (n : ℕ) : φ θ + t n • (t n)⁻¹ • (φ (θ + t n • h n) - φ θ) = φ (θ + t n • h n) := by
    rw [smul_inv_smul₀ (ht n).ne', add_sub_cancel]
  have h := hψ.tendsto ht ht0 (hφ.tendsto ht ht0 hv hv₀ hdom) (htan hv₀)
    fun n ↦ (hk n).symm ▸ hmaps (hdom n)
  simpa only [hk, Function.comp_apply, ContinuousLinearMap.comp_apply] using h

end HasHadamardDerivWithinAt

end TauCeti

open TauCeti

variable {φ : D → F} {dom : Set D} {φ' : D →L[ℝ] F} {θ : D}

/-- **A Fréchet derivative is a Hadamard derivative**: a Fréchet derivative of `φ` within `dom`
at a point `θ ∈ dom` is a Hadamard derivative within `dom`, tangentially to every set `D₀`. -/
theorem HasFDerivWithinAt.hasHadamardDerivWithinAt (hφ : HasFDerivWithinAt φ φ' dom θ)
    (hθ : θ ∈ dom) (D₀ : Set D) : HasHadamardDerivWithinAt φ dom D₀ φ' θ := by
  refine ⟨hθ, fun t h v ht ht0 hv _ hdom ↦ hφ.lim ?_ (Eventually.of_forall hdom) ?_⟩
  · simpa only [zero_smul] using ht0.smul hv
  · simpa only [inv_smul_smul₀ (ht _).ne'] using hv

/-- **A Fréchet derivative is a Hadamard derivative**: a Fréchet derivative of `φ` at a point
`θ ∈ dom` is a Hadamard derivative within `dom`, tangentially to every set `D₀`. -/
theorem HasFDerivAt.hasHadamardDerivWithinAt (hφ : HasFDerivAt φ φ' θ) (hθ : θ ∈ dom)
    (D₀ : Set D) : HasHadamardDerivWithinAt φ dom D₀ φ' θ :=
  hφ.hasFDerivWithinAt.hasHadamardDerivWithinAt hθ D₀

namespace TauCeti

/-- **Hadamard and Fréchet derivatives in finite dimensions**: on a finite-dimensional space, with
`dom` a neighbourhood of `θ` and the tangent set `univ`, `φ'` is a Hadamard derivative of `φ` at
`θ` exactly when it is a Fréchet derivative. -/
theorem hasHadamardDerivWithinAt_univ_iff_hasFDerivAt [FiniteDimensional ℝ D]
    (hdom : dom ∈ 𝓝 θ) : HasHadamardDerivWithinAt φ dom univ φ' θ ↔ HasFDerivAt φ φ' θ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ.hasHadamardDerivWithinAt (mem_of_mem_nhds hdom) univ⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  by_contra hne
  -- A sequence `kₙ → 0` with `θ + kₙ ∈ dom` along which the remainder is at least `ε ‖kₙ‖`.
  obtain ⟨k, hk0, hk⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hne).and_eventually
    ((tendsto_const_nhds.add tendsto_id).eventually (by rw [add_zero]; exact hdom)))
  simp only [not_le, id] at hk
  have hkne (n : ℕ) : k n ≠ 0 := fun h0 ↦ by simpa [h0] using (hk n).1
  have hpos (n : ℕ) : 0 < ‖k n‖ := norm_pos_iff.2 (hkne n)
  -- The directions `kₙ / ‖kₙ‖` have a subsequence converging to some `v` on the unit sphere.
  obtain ⟨v, -, σ, hσ, hv⟩ := (isCompact_sphere (0 : D) 1).tendsto_subseq
    (x := fun n ↦ ‖k n‖⁻¹ • k n) fun n ↦ by
      simp [norm_smul, inv_mul_cancel₀ (hpos n).ne']
  have ht0 : Tendsto (fun j ↦ ‖k (σ j)‖) atTop (𝓝 0) := by
    have h := (tendsto_norm.comp hk0).comp hσ.tendsto_atTop
    rwa [norm_zero] at h
  have hkσ (j : ℕ) : ‖k (σ j)‖ • (‖k (σ j)‖⁻¹ • k (σ j)) = k (σ j) :=
    smul_inv_smul₀ (hpos _).ne' _
  have hdomσ (j : ℕ) : θ + ‖k (σ j)‖ • ((fun n ↦ ‖k n‖⁻¹ • k n) ∘ σ) j ∈ dom := by
    simp only [Function.comp_apply, hkσ]
    exact (hk (σ j)).2
  have hlim := (hφ.tendsto (fun j ↦ hpos (σ j)) ht0 hv (mem_univ v) hdomσ).sub
    ((φ'.continuous.tendsto v).comp hv)
  rw [sub_self] at hlim
  -- The rescaled remainders tend to `0` but have norm greater than `ε`.
  refine (hlim.eventually (Metric.ball_mem_nhds 0 hε)).exists.elim fun j hj ↦ ?_
  simp only [Function.comp_apply, hkσ, dist_zero_right, map_smul,
    ← smul_sub, norm_smul, norm_inv, norm_norm] at hj
  have := (hk (σ j)).1
  rw [inv_mul_lt_iff₀ (hpos _)] at hj
  linarith

end TauCeti
