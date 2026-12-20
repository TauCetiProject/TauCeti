/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Complex
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Quotient

/-!
# The identity-isotopy kernel on a complex torus

A biholomorphic automorphism of a full-lattice complex torus is smoothly isotopic to the identity
exactly when it is a translation. The forward direction uses homotopy rigidity from
`TauCeti.AlgebraicTopology.Singular.Torus.Complex`; the converse uses the translation diffeotopy
for discrete-submodule quotients of real normed spaces.

## Main declarations

* `Diffeomorph.exists_diffeotopy_final_apply_eq_iff_exists_eq_add`: the identity-isotopy kernel
  consists of translations.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* shuxuezhuyi's Lean Low-Dimensional Topology development:
  [TorusAffineLift](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineLift.lean)
  and [TorusMarkedHomotopy](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusMarkedHomotopy.lean),
  released under the [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
  These formal sources motivate affine lifts and homotopy invariance of period displacements;
  the proofs here use Tau Ceti's affine classification and singular homology equivalence.
-/

public section

open TauCeti
open scoped Manifold ContDiff

variable {L : Submodule ℤ ℂ} [DiscreteTopology L] {n : ℕ∞ω}

/-- The biholomorphic automorphisms of a full-lattice complex torus smoothly isotopic to the
identity through diffeomorphisms are exactly the translations. -/
theorem Diffeomorph.exists_diffeotopy_final_apply_eq_iff_exists_eq_add [IsZLattice ℝ L]
    (φ : AddAction.orbitRel.Quotient L ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
    (hn : n ≠ 0) :
    (∃ Φ : Diffeotopy 𝓘(ℝ, ℂ) ∞ (AddAction.orbitRel.Quotient L ℂ),
      ∀ x, Φ.final x = φ x) ↔
    ∃ p : AddAction.orbitRel.Quotient L ℂ, ∀ x, φ x = x + p := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    let f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L ℂ) :=
      ⟨φ, φ.continuous⟩
    have hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f := φ.contMDiff
    apply hf.exists_eq_add_of_homotopic_id hn
    have heq : (⟨Φ.final, Φ.final.continuous⟩ : C(_, _)) = f := by
      ext x
      exact hΦ x
    simpa only [heq] using Φ.continuousMap_homotopic_id_final
  · rintro ⟨p, hp⟩
    obtain ⟨Φ, hΦ⟩ := L.exists_diffeotopy_final_apply_eq_add p
    exact ⟨Φ, fun x ↦ (hΦ x).trans (hp x).symm⟩
