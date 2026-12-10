/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Inclusion
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Pi
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Stabilization of the finite Borel constructions of a torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `M` be a space with a continuous action
of `T`. Its finite Borel constructions `ETₙ ×_T M → (CPⁿ)^ι`
(`TauCeti.ComplexProjectiveSpace.TorusBorel`) are related by the stage inclusions
`ETₙ ×_T M → ETₙ₊₁ ×_T M`, `[x, v] ↦ [x, v]`
(`TauCeti.ComplexProjectiveSpace.torusBorelInclusion`). This file proves that these inclusions are
`(2n + 1)`-connected (`TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelInclusion`).

The stage inclusion is the inclusion of the part of `ETₙ₊₁ ×_T M` over `(CPⁿ)^ι ⊆ (CPⁿ⁺¹)^ι`
(`TauCeti.ComplexProjectiveSpace.range_torusBorelInclusion`). The projection
`ETₙ₊₁ ×_T M → (CPⁿ⁺¹)^ι` is a fibre bundle, hence a Serre fibration, and the coordinatewise
inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` is `(2n + 1)`-connected, as a product of the `(2n + 1)`-connected
inclusions `CPⁿ → CPⁿ⁺¹` (`TauCeti.ComplexProjectiveSpace.isNConnected_inclusion`,
`ContinuousMap.IsNConnected.piMap`). Restricting a Serre fibration over an `n`-connected inclusion
of subspaces gives an `n`-connected inclusion of total spaces
(`TauCeti.TopCat.isNConnected_inclusion_preimage`).

Consequently, for every commutative ring `R` and every module `A` of coefficients, restriction
along the stage inclusion is an isomorphism `Hᵐ(ETₙ₊₁ ×_T M; A) ≅ Hᵐ(ETₙ ×_T M; A)` for `m ≤ 2n`
(`TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelInclusion`), and injective
for `m = 2n + 1` (`TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_torusBorelInclusion`).
So in each degree `m` the cohomology of the finite Borel constructions is constant from the stage
`n` with `m ≤ 2n` on: this common value is the equivariant cohomology `H_Tᵐ(M; A)` of `M`. Every
`M` is allowed, with no hypothesis on its cohomology or on the action.

## Main results

* `TauCeti.ComplexProjectiveSpace.isNConnected_torusBorelInclusion`: the stage inclusion
  `ETₙ ×_T M → ETₙ₊₁ ×_T M` is `(2n + 1)`-connected.
* `TauCeti.ComplexProjectiveSpace.isIso_singularCohomologyMap_torusBorelInclusion`: it induces
  isomorphisms on cohomology in degrees `m ≤ 2n`.
* `TauCeti.ComplexProjectiveSpace.mono_singularCohomologyMap_torusBorelInclusion`: it induces
  injections on cohomology in degrees `m ≤ 2n + 1`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set Topology

universe u

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type u} [Finite ι] {n : ℕ} {M : Type u} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

omit [Finite ι] in
/-- The coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` is `(2n + 1)`-connected, as the inclusion of
its range. -/
private theorem isNConnected_inclusion_range_piMap_inclusion :
    (ContinuousMap.inclusion (subset_univ (range
      (ContinuousMap.piMap fun _ : ι ↦ inclusion n)))).IsNConnected (2 * n + 1) := by
  let g := ContinuousMap.piMap fun _ : ι ↦ inclusion n
  -- `g` is the inclusion of its range, preceded by the homeomorphism of `(CPⁿ)^ι` onto the range
  -- and followed by the homeomorphism of `univ` with `(CPⁿ⁺¹)^ι`.
  have hg : g.IsNConnected (2 * n + 1) :=
    ContinuousMap.IsNConnected.piMap fun _ ↦ isNConnected_inclusion n
  have hge : IsEmbedding g :=
    (IsClosedEmbedding.piMap fun _ : ι ↦ isClosedEmbedding_inclusion n).isEmbedding
  have he : g = (Homeomorph.Set.univ _).toContinuousMap.comp
      ((ContinuousMap.inclusion (subset_univ (range g))).comp
        hge.toHomeomorph.toContinuousMap) := by
    ext1 b
    simp
  rw [he, (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff,
    (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff'] at hg
  exact hg

variable (ι n M) in
/-- **The stage inclusions of the finite Borel constructions are `(2n + 1)`-connected.** The
inclusion `ETₙ ×_T M → ETₙ₊₁ ×_T M`, `[x, v] ↦ [x, v]`, of the `n`-th finite Borel construction
of a torus space `M` into the next one is a `(2n + 1)`-connected map. -/
theorem isNConnected_torusBorelInclusion :
    (⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩ :
      C(TotalSpace M (TorusBorel ι n M), TotalSpace M (TorusBorel ι (n + 1) M))).IsNConnected
        (2 * n + 1) := by
  let S := range (ContinuousMap.piMap fun _ : ι ↦ inclusion n)
  have hp := TauCeti.TopCat.mem_serreFibrations_proj M (TorusBorel ι (n + 1) M)
  -- The part of `ETₙ₊₁ ×_T M` over `S` is `(2n + 1)`-connected in the whole Borel construction.
  have h := TauCeti.TopCat.isNConnected_inclusion_preimage hp (subset_univ S)
    isNConnected_inclusion_range_piMap_inclusion
  -- The stage inclusion is a homeomorphism onto the part over `S`.
  let e : TotalSpace M (TorusBorel ι n M) ≃ₜ TotalSpace.proj ⁻¹' S :=
    isClosedEmbedding_torusBorelInclusion.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_torusBorelInclusion (ι := ι) (n := n) (M := M)))
  -- The preimage of `univ` is the whole Borel construction.
  let u : (TotalSpace.proj ⁻¹' univ : Set (TotalSpace M (TorusBorel ι (n + 1) M))) ≃ₜ
      TotalSpace M (TorusBorel ι (n + 1) M) :=
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _)
  have he : (⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩ :
      C(TotalSpace M (TorusBorel ι n M), TotalSpace M (TorusBorel ι (n + 1) M))) =
      u.toContinuousMap.comp
        ((ContinuousMap.inclusion (preimage_mono (subset_univ S))).comp e.toContinuousMap) := by
    ext1 z
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, Homeomorph.trans_apply,
      e, u]
    -- `Homeomorph.setCongr` and the inclusions of subspaces do not move points, and Mathlib has no
    -- evaluation lemma for `Homeomorph.setCongr`.
    rfl
  rw [he, (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff,
    (Homeomorph.isWeakHomotopyEquivalence _).isNConnected_comp_iff']
  exact h

variable {R : Type u} [Ring R] {k : Type*} [Ring k] [Linear k (ModuleCat.{u} R)]
  {A : ModuleCat.{u} R}

variable (R k A) in
/-- **The cohomology of the finite Borel constructions stabilizes.** Restriction along the stage
inclusion `ETₙ ×_T M → ETₙ₊₁ ×_T M` is an isomorphism `Hᵐ(ETₙ₊₁ ×_T M; A) ≅ Hᵐ(ETₙ ×_T M; A)` in
every degree `m ≤ 2n`, for every coefficient ring `R` and every `R`-module `A`. -/
theorem isIso_singularCohomologyMap_torusBorelInclusion {m : ℕ} (hm : m ≤ 2 * n) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) m) :=
  (isNConnected_torusBorelInclusion ι n M).isIso_singularCohomologyMap R k A (by omega)

variable (R k A) in
/-- Restriction along the stage inclusion `ETₙ ×_T M → ETₙ₊₁ ×_T M` is injective on cohomology
in every degree `m ≤ 2n + 1`. -/
theorem mono_singularCohomologyMap_torusBorelInclusion {m : ℕ} (hm : m ≤ 2 * n + 1) :
    Mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := A)
      (_root_.TopCat.ofHom ⟨torusBorelInclusion ι n M, continuous_torusBorelInclusion⟩) m) :=
  (isNConnected_torusBorelInclusion ι n M).mono_singularCohomologyMap R k A hm

end TauCeti.ComplexProjectiveSpace
