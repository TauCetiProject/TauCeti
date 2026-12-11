/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.Quantization
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli.LocallyClosed

/-!
# Compact convergence up to the boundary away from bubbling points

Let `J` be a `C²` almost complex structure, written as a matrix-valued function
`J : V → (V →L[ℝ] V)` on an open set `W` of a real inner product space, let `K ⊆ W` be compact,
and let `L ⊆ V` be a closed subspace such that `J(p)` maps `L` into `Lᗮ` for `p ∈ L ∩ W`. A
sequence of solutions of `∂ₜu = J(u) ∂ₛu` on `{0 ≤ im z} ∩ U`, `U ⊆ ℂ` open, regular up to the
real axis, with boundary values in `L`, image in `K` and uniformly bounded energy, has a
subsequence converging locally uniformly on `({0 ≤ im z} ∩ U) \ Z` for a finite set `Z` of
bubbling points, which may lie on the real axis. The limit is continuous there, takes values in
`K`, and has its values on the real axis in `L`. The same subsequence keeps energy at least `δ`
concentrating at each point of `Z`, and uniform derivative bounds on every compact subset of
`({0 ≤ im z} ∩ U) \ Z`. This is the boundary counterpart of
`TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`, the step of Gromov
compactness for discs and strips with totally real boundary conditions that comes before
rescaling at the bubbling points.

The finite set and the derivative bounds are
`TauCeti.exists_pos_forall_exists_strictMono_finset_norm_fderivWithin_le`. The set
`({0 ≤ im z} ∩ U) \ Z` is the intersection of the closed convex half-plane with the open set
`U \ Z`, so the mean-value inequality on convex half-discs turns the derivative bounds into
equicontinuity
(`TauCeti.equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le`). This set is locally
closed, and Arzelà–Ascoli on locally closed sets
(`EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn_of_isLocallyClosed`) extracts a
single subsequence converging on all its compact subsets at once, including those meeting the
real axis. The boundary condition passes to the limit because `L` is closed.

This result does not assert differentiability of the limit or construct the rescaled sphere and
disc bubbles at the points of `Z`.

## Main results

* `TauCeti.exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset`:
  bounded-energy `J`-holomorphic half-discs with boundary on `L` and compact target image have a
  subsequence converging locally uniformly up to the real axis off finitely many bubbling points.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}

/-- **Compactness up to the boundary off finitely many bubbling points.** Let `J` be `C²` on an
open set `W` containing a compact set `K`, with `J(x)² = -1` on `K`, and let `L` be a closed
subspace such that `J(p)` maps `L` into `Lᗮ` for every `p ∈ L ∩ W`. There is a threshold `δ > 0`
with the following property. Let `U ⊆ ℂ` be open and let `uₖ` be solutions of `∂ₜu = J(u) ∂ₛu`
on `{0 ≤ im z} ∩ U`, `C³` up to the real axis, mapping the axis into `L` and `{0 ≤ im z} ∩ U`
into `K`, with integrable energy density and energy `∫ ‖∂ₛuₖ‖² ≤ E` over `{0 ≤ im z} ∩ U`. Then
there are a subsequence `φ`, a finite set `Z ⊆ {0 ≤ im z} ∩ U` with `#Z * δ ≤ E`, and a map `v`
such that:

* along `φ`, every disc about a point of `Z` eventually carries energy at least `δ` in
  `{0 ≤ im z} ∩ U`;
* the differentials `du_{φ n}` are uniformly bounded on every compact subset of
  `({0 ≤ im z} ∩ U) \ Z`;
* `v` is continuous on `({0 ≤ im z} ∩ U) \ Z`, maps it into `K`, and maps its points on the
  real axis into `L`;
* `u_{φ n} → v` locally uniformly on `({0 ≤ im z} ∩ U) \ Z`.

Derivatives are taken within the closed upper half-plane. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_setOfPred_le_im_inter_subseq_off_finset
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hL : IsClosed (L : Set V))
    (hJL : ∀ p ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, inner ℝ v (J p w) = 0) :
    ∃ δ > 0, ∀ ⦃U : Set ℂ⦄ ⦃u : ℕ → ℂ → V⦄ ⦃E : ℝ⦄, IsOpen U →
      (∀ k, ContDiffOn ℝ 3 (u k) ({z | 0 ≤ z.im} ∩ U)) →
      (∀ k, ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ U, fderivWithin ℝ (u k) {z | 0 ≤ z.im} y I =
        J (u k y) (fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1)) →
      (∀ k, ∀ y ∈ U, y.im = 0 → u k y ∈ L) →
      (∀ k, MapsTo (u k) ({z | 0 ≤ z.im} ∩ U) K) →
      (∀ k, IntegrableOn (fun y ↦ ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ U)) →
      (∀ k, ∫ y in {z : ℂ | 0 ≤ z.im} ∩ U, ‖fderivWithin ℝ (u k) {z | 0 ≤ z.im} y 1‖ ^ 2 ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → V), StrictMono φ ∧
        ↑Z ⊆ {z : ℂ | 0 ≤ z.im} ∩ U ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ ({z : ℂ | 0 ≤ z.im} ∩ U),
          ‖fderivWithin ℝ (u (φ n)) {z | 0 ≤ z.im} y 1‖ ^ 2) ∧
        (∀ C, IsCompact C → C ⊆ ({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C, ‖fderivWithin ℝ (u (φ n)) {z | 0 ≤ z.im} y‖ ≤ M) ∧
        ContinuousOn v (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) ∧
        MapsTo v (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) K ∧
        (∀ y ∈ ({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z, y.im = 0 → v y ∈ L) ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (({z : ℂ | 0 ≤ z.im} ∩ U) \ ↑Z) := by
  obtain ⟨δ, hδ, hδprop⟩ :=
    exists_pos_forall_exists_strictMono_finset_norm_fderivWithin_le hW hJ hK hKW hJsq hL hJL
  refine ⟨δ, hδ, fun U u E hU hu hCR huL huK hint hE ↦ ?_⟩
  obtain ⟨ψ, hψ, Z, hZ, hZE, hconc, hb⟩ := hδprop hU hu hCR huL huK hint hE
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hHc : IsClosed H := isClosed_le continuous_const continuous_im
  -- The domain is the closed convex half-plane intersected with the open set `U \ Z`.
  have hD : (H ∩ U) \ ↑Z = H ∩ (U \ ↑Z) := inter_sdiff_assoc _ _ _
  have hUZ : IsOpen (U \ ↑Z) := hU.sdiff Z.finite_toSet.isClosed
  have hequi : EquicontinuousOn (fun n ↦ u (ψ n)) ((H ∩ U) \ ↑Z) := by
    rw [hD]
    exact equicontinuousOn_inter_of_forall_isCompact_norm_fderivWithin_le
      (convex_halfSpace_im_ge 0) hHc hUZ
      (fun n ↦ ((hu (ψ n)).differentiableOn (by norm_num)).mono
        (inter_subset_inter_right _ sdiff_subset))
      fun C hC hCD ↦ hb C hC (hD ▸ hCD)
  have hlc : IsLocallyClosed ((H ∩ U) \ ↑Z) := hD ▸ hHc.isLocallyClosed.inter hUZ.isLocallyClosed
  obtain ⟨χ, hχ, v, hconv⟩ :=
    hequi.exists_strictMono_tendstoLocallyUniformlyOn_of_isLocallyClosed hlc fun z hz ↦
      ⟨K, hK, fun n ↦ huK (ψ n) hz.1⟩
  refine ⟨ψ ∘ χ, Z, v, hψ.comp hχ, hZ, hZE, ?_, ?_,
    hconv.continuousOn (Eventually.of_forall fun n ↦ hequi.continuousOn (χ n)).frequently,
    ?_, ?_, hconv⟩
  · intro z hz ε hε
    exact hχ.tendsto_atTop.eventually (hconc z hz ε hε)
  · intro C hC hCD
    obtain ⟨M, hM⟩ := hb C hC hCD
    exact ⟨M, fun n ↦ hM (χ n)⟩
  · intro z hz
    exact hK.isClosed.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun n ↦ huK (ψ (χ n)) hz.1)
  · intro z hz hz0
    exact hL.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun n ↦ huL (ψ (χ n)) z hz.1.2 hz0)

end TauCeti
