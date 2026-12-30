/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Conjugation
public import TauCeti.RepresentationTheory.PolynomialPath
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# Testing normalization along a polynomial path

Let `U` be a subgroup of a real linear group. Suppose conjugation has polynomial matrix
coefficients on the flows that generate `U`. One continuous path in `U` then tests which
closed connected subgroups `U` normalizes. For each such subgroup it suffices to check
that conjugation along the path preserves its tangent space.

The path is independent of the subgroup under test. This lets one use the same polynomial
estimates when the subgroup is selected by a limit argument in orbit closure problems.

## References

For the application to unipotent orbits, see N. A. Shah,
*Unipotent flows on homogeneous spaces* (1994), Chapter 2.
-/

public section

open Subgroup

namespace Topology.IsClosedEmbedding

variable {G R : Type*} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {U H : Subgroup G}

/-- Suppose the conjugation operators of a family in `U` generate an algebra that
contains all conjugation operators of `U`. Then `U` normalizes a closed connected subgroup
`H` if and only if each operator of the family preserves its tangent space. -/
theorem le_normalizer_iff_of_adjoin_conjLinear (hρ : IsClosedEmbedding ρ)
    (hH : IsClosed (H : Set G)) [ConnectedSpace H] {ι : Type*} {a : ι → G}
    (ha : ∀ i, a i ∈ U)
    (hs : ∀ g ∈ U, Units.conjLinear ℝ (ρ g) ∈
      Algebra.adjoin ℝ (Set.range fun i ↦ Units.conjLinear ℝ (ρ (a i)))) :
    U ≤ Subgroup.normalizer (H : Set G) ↔
      ∀ i, ∀ z ∈ linearTangent ρ H, Units.conjLinear ℝ (ρ (a i)) z ∈ linearTangent ρ H := by
  rw [Subgroup.le_normalizer_iff]
  constructor
  · intro hn i z hz
    exact conjLinear_mem_linearTangent H (a i) (hn (a i) (ha i)) hz
  intro h g hg
  have : IsTopologicalGroup G := hρ.isEmbedding.isInducing.isTopologicalGroup ρ
  have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have : ConnectedSpace (H.map (MulAut.conj g).toMonoidHom) :=
    isConnected_iff_connectedSpace.mp
      ⟨⟨1, Subgroup.one_mem _⟩, isPreconnected_map_conj hc.isPreconnected g⟩
  have ht : linearTangent ρ (H.map (MulAut.conj g).toMonoidHom) ≤ linearTangent ρ H := by
    rw [linearTangent_map_conj]
    refine (Module.End.mem_invtSubmodule_iff_map_le _).mp
      (TauCeti.mem_invtSubmodule_of_mem_adjoin (R := ℝ) ?_ (hs g hg))
    rintro _ ⟨i, rfl⟩
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr (h i)
  have hle : H.map (MulAut.conj g).toMonoidHom ≤ H :=
    hρ.le_of_linearTangent_le (isClosed_map_conj hH g) ht
  intro x hx
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
    hle (Subgroup.mem_map_of_mem _ hx)

/-- If the generating flows have polynomial conjugation coefficients, a single polynomial
path from the identity tests normalization of every closed connected subgroup. -/
theorem exists_polynomialPath_le_normalizer_iff (hρ : IsClosedEmbedding ρ)
    {P : G → Prop} (hU : GeneratedByFlows U P)
    (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
      (∀ s t, u (s + t) = u s * u t) → (∀ t, u t ∈ U ∧ P (u t)) →
      ∃ d, Representation.HasPolynomialCoefficients ((Units.conjLinear ℝ).comp ρ) u d) :
    ∃ (a : ℝ → G) (d : ℕ), Continuous a ∧ a 0 = 1 ∧ (∀ t, a t ∈ U) ∧
      Representation.HasPolynomialCoefficients ((Units.conjLinear ℝ).comp ρ) a d ∧
      ∀ H : Subgroup G, IsClosed (H : Set G) → [ConnectedSpace H] →
        (U ≤ Subgroup.normalizer (H : Set G) ↔
          ∀ t, ∀ z ∈ linearTangent ρ H, Units.conjLinear ℝ (ρ (a t)) z ∈ linearTangent ρ H) := by
  have : IsTopologicalGroup G := hρ.isEmbedding.isInducing.isTopologicalGroup ρ
  obtain ⟨a, d, hc, h₀, ha, hd, hs⟩ :=
    Representation.exists_polynomialPath_span ((Units.conjLinear ℝ).comp ρ) hU hp
  refine ⟨a, d, hc, h₀, ha, hd, ?_⟩
  intro H hH hconn
  refine hρ.le_normalizer_iff_of_adjoin_conjLinear hH ha fun g hg ↦ ?_
  apply Algebra.span_le_adjoin
  simpa only [Function.comp_def, MonoidHom.comp_apply] using hs g hg

end Topology.IsClosedEmbedding
