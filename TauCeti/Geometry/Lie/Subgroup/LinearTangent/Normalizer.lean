/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent.Conjugation
public import TauCeti.RepresentationTheory.PolynomialPath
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

/-- A family in `U` whose conjugation operators span those of `U` tests whether `U` normalizes
a closed connected subgroup `H`. Only forward preservation of the tangent space is needed. -/
theorem le_normalizer_iff_of_span_conjLinear (hρ : IsClosedEmbedding ρ)
    (hH : IsClosed (H : Set G)) [ConnectedSpace H] {ι : Type*} {a : ι → G}
    (ha : ∀ i, a i ∈ U)
    (hs : ∀ g ∈ U, Units.conjLinear ℝ (ρ g) ∈
      Submodule.span ℝ (Set.range fun i ↦ Units.conjLinear ℝ (ρ (a i)))) :
    U ≤ Subgroup.normalizer (H : Set G) ↔
      ∀ i, ∀ z ∈ linearTangent ρ H, Units.conjLinear ℝ (ρ (a i)) z ∈ linearTangent ρ H := by
  constructor
  · intro hn i z hz
    exact conjLinear_mem_linearTangent H (a i)
      (fun x hx ↦ (Subgroup.mem_normalizer_iff.mp (hn (ha i)) x).mp hx) hz
  intro h g hg
  have : IsTopologicalGroup G := hρ.isEmbedding.isInducing.isTopologicalGroup ρ
  have hc : IsConnected (H : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have : ConnectedSpace (H.map (MulAut.conj g).toMonoidHom) :=
    isConnected_iff_connectedSpace.mp
      ⟨⟨1, Subgroup.one_mem _⟩, isPreconnected_map_conj hc.isPreconnected g⟩
  have ht : linearTangent ρ (H.map (MulAut.conj g).toMonoidHom) ≤ linearTangent ρ H := by
    rw [linearTangent_map_conj]
    rintro _ ⟨z, hz, rfl⟩
    have he : Submodule.span ℝ (Set.range fun i ↦ Units.conjLinear ℝ (ρ (a i))) ≤
        (linearTangent ρ H).comap (LinearMap.applyₗ z) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i z hz
    exact he (hs g hg)
  have hle : H.map (MulAut.conj g).toMonoidHom ≤ H :=
    hρ.le_of_linearTangent_le (isClosed_map_conj hH g) ht
  exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    (hρ.eq_of_le_of_finrank_linearTangent_le hH
      hle
      (finrank_linearTangent_map_conj H ρ g).ge)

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
  exact hρ.le_normalizer_iff_of_span_conjLinear hH ha hs

end Topology.IsClosedEmbedding
