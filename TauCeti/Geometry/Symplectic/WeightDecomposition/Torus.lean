/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.WeightDecomposition
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.RepresentationTheory.Continuous.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
import TauCeti.LinearAlgebra.Basis.Rotation

/-!
# Symplectic representations of complexity zero

Let a compact commutative Lie group `K` act faithfully on a symplectic vector space `(V, ω)`,
preserving `ω` and fixing pointwise an isotropic subspace `W` with
`dim V ≤ 2 (dim W + dim K)`. By the weight decomposition, `V` is a sum of planes which `K` rotates
by characters `χ₁, …, χₙ`. The fixed isotropic subspace leaves at most `dim K` of them nontrivial,
and a faithful representation needs at least `dim K`. So exactly `dim K` characters are nontrivial,
and they are the coordinates of a bijection of `K` onto the torus `Circle^(dim K)`. As `K` is
compact, it follows that `K` is connected.

This is the linear input for the isotropy groups of symplectic toric manifolds and orbifolds. For a
manifold `M`, `K` is the isotropy group of a point `x`, acting on `V = T_x M`. For an orbifold
presented as a quotient of a manifold `P` with a presymplectic form `σ`, `K` is an open subgroup of
the isotropy group of `x ∈ P`, acting on the tangent space `V = T_x P ⧸ ker σ_x` of the orbifold. In
both cases `W` is the image in `V` of the orbit directions.

## Main results

* `TauCeti.SymplecticForm.exists_isDarbouxBasis_bijective_pi`: the nontrivial weights of `K` are the
  coordinates of a bijection of `K` onto a torus.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339, Lemme 2.2.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 6.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti.SymplecticForm

/-- **The weights of a faithful symplectic representation of complexity zero.** Let a compact
commutative Lie group `K` act continuously and faithfully on `(V, Ω)`, preserving `Ω`, and let `W`
be an isotropic subspace fixed pointwise by `K` with `dim V ≤ 2 (dim W + dim K)`. Then there are a
Darboux basis `(q₁, p₁, …, qₙ, pₙ)` of `V`, characters `χ₁, …, χₙ` of `K` by which `K` rotates the
planes `span(qₖ, pₖ)`, and a set `s` of exactly `dim K` indices, such that `χₖ` is trivial for
`k ∉ s`, and `g ↦ (χₖ g)_{k ∈ s}` is a bijection of `K` onto the torus `Circle^s`. In particular `K`
is connected. -/
theorem exists_isDarbouxBasis_bijective_pi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace HK] (J : ModelWithCorners ℝ F HK) {K : Type*}
    [Group K] [IsMulCommutative K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup J ∞ K]
    [CompactSpace K] (Ω : SymplecticForm V) (π : ContRepresentation ℝ K V) (hπ : Continuous π)
    (hinj : Function.Injective π) (hΩ : ∀ g u v, Ω (π g u) (π g v) = Ω u v)
    {W : Submodule ℝ V} (hW : Ω.IsIsotropic W) (hWf : ∀ g, ∀ w ∈ W, π g w = w)
    (hdim : finrank ℝ V ≤ 2 * (finrank ℝ W + finrank ℝ F)) :
    ∃ (n : ℕ) (b : Basis (Fin n × Fin 2) ℝ V) (χ : Fin n → K →ₜ* Circle) (s : Finset (Fin n)),
      Ω.IsDarbouxBasis b ∧
      (∀ g k, π g (b (k, 0)) = (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
        π g (b (k, 1)) = -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1)) ∧
      (∀ k ∉ s, χ k = 1) ∧ s.card = finrank ℝ F ∧
      Function.Bijective fun (g : K) (k : s) ↦ χ k g := by
  classical
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup J ∞
  have : T2Space K := J.t2Space_of_lieGroup ∞
  have : BoundarylessManifold J K := ContMDiffMul.boundarylessManifold
  let _ : CommGroup K := { ‹Group K› with mul_comm := mul_comm' }
  obtain ⟨n, b, χ, hb, hrot⟩ := Ω.exists_isDarbouxBasis_forall_apply_eq π hπ hΩ
  let s : Finset (Fin n) := Finset.univ.filter fun k ↦ χ k ≠ 1
  have hs (k : Fin n) (hk : k ∉ s) : χ k = 1 := by simpa [s] using hk
  -- The fixed isotropic subspace leaves at most `dim K` nontrivial characters.
  have hcard : s.card ≤ finrank ℝ F := by
    have h := hb.finrank_add_card_le (fun g ↦ (π g : V →ₗ[ℝ] V)) (fun k g ↦ (χ k g : ℂ)) hrot hW hWf
      (s := s) fun k hk ↦ by
        by_contra! hne
        exact (Finset.mem_filter.1 hk).2 (ContinuousMonoidHom.ext fun g ↦ Circle.ext (hne g))
    have hn := finrank_eq_card_basis b
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hn
    omega
  -- The nontrivial characters separate the points of `K`, since they determine `π`.
  have hχ : Function.Injective fun (g : K) (k : s) ↦ χ k g := fun g h hgh ↦ hinj <| by
    have hk (k : Fin n) : χ k g = χ k h := by
      by_cases hk : k ∈ s
      · exact congrFun hgh ⟨k, hk⟩
      · simp [hs k hk]
    refine ContinuousLinearMap.coe_injective <|
      b.ext_of_rotation (fun k ↦ (χ k g : ℂ)) (hrot g) fun k ↦ ?_
    rw [hk k]
    exact hrot h k
  have hle := ContinuousMonoidHom.finrank_le_card_of_injective J (χ := fun k : s ↦ χ k) hχ
  rw [Fintype.card_coe] at hle
  exact ⟨n, b, χ, s, hb, hrot, hs, hcard.antisymm hle,
    ContinuousMonoidHom.bijective_pi_of_injective_of_card_le J (χ := fun k : s ↦ χ k) hχ
      (by rwa [Fintype.card_coe])⟩

end TauCeti.SymplecticForm
