/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Sabidussi
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Automorphism
import TauCeti.RepresentationTheory.SpecialLinear.MinimalDegree

/-!
# Eigenvalue multiplicities of graphs on which `SL_N(𝔽_q)` acts

Let `q` be a prime and let `SL_N(𝔽_q)` act on a finite graph `G` by automorphisms. Then it acts
linearly on every eigenspace of the real adjacency matrix, and a nontrivial representation of
`SL_N(𝔽_q)` has dimension at least `(q - 1) / 2`. So an eigenvalue with an eigenvector that is not
invariant under the group has multiplicity at least `(q - 1) / 2`.

This applies to the Cayley graphs of a finite group `Γ` with a homomorphism `SL_N(𝔽_q) → Γ`, such
as `SL_N(𝔽_q)`, `PSL_N(𝔽_q)` and `PGL_N(𝔽_q)`, through left multiplication. If the homomorphism is
surjective, the invariant functions are constant, and the bound holds for every eigenvalue that has
a nonzero eigenvector with entries of sum zero (`SimpleGraph.restrictedEigenvalues`).

## Main results

* `SimpleGraph.sub_one_div_two_le_adjEigenMultiplicity_of_apply_ne`: the bound for a graph with an
  action of `SL_N(𝔽_q)` and an eigenvalue with a noninvariant eigenvector.
* `SimpleGraph.sub_one_div_two_le_adjEigenMultiplicity_of_mem_restrictedEigenvalues`: the bound for
  the restricted eigenvalues of a graph on whose vertices `SL_N(𝔽_q)` acts transitively.
* `SimpleGraph.sub_one_div_two_le_adjEigenMultiplicity_mulCayley_of_apply_ne`: the bound for a
  Cayley graph and an eigenvalue with a noninvariant eigenvector.
* `SimpleGraph.sub_one_div_two_le_adjEigenMultiplicity_mulCayley_of_surjective`: the bound for the
  restricted eigenvalues of a Cayley graph of a quotient of `SL_N(𝔽_q)`.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press (2003), §4.4,
  for the Cayley graphs of `PSL₂(𝔽_q)` and `PGL₂(𝔽_q)`.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {q : ℕ} [Fact q.Prime] {N : Type*} [Fintype N] [DecidableEq N]

section Action

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Let `SL_N(𝔽_q)`, for a prime `q`, act on a finite graph `G` by automorphisms. If some real
eigenvector `f` of the adjacency matrix for the eigenvalue `θ` is not invariant under the action,
then `θ` has multiplicity at least `(q - 1) / 2`. -/
theorem sub_one_div_two_le_adjEigenMultiplicity_of_apply_ne
    (φ : SpecialLinearGroup N (ZMod q) →* (G ≃g G)) {θ : ℝ} {f : V → ℝ}
    (hf : G.adjMatrix ℝ *ᵥ f = θ • f) {g : SpecialLinearGroup N (ZMod q)} {x : V}
    (hg : f (φ g x) ≠ f x) : (q - 1) / 2 ≤ G.adjEigenMultiplicity θ := by
  rw [adjEigenMultiplicity_def, ← adjEigenspaceSubrepresentation_toSubmodule]
  refine Representation.sub_one_div_two_le_finrank_specialLinearGroup
    (Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero)
    ((G.adjEigenspaceSubrepresentation ℝ θ).toRepresentation.comp φ) fun h ↦ hg ?_
  -- If the action is trivial, `g` fixes `f`, considered as an element of the eigenspace.
  have hfix := congrArg Subtype.val
    (LinearMap.congr_fun (h.out g) ⟨f, mem_adjEigenspaceSubrepresentation.2 hf⟩)
  rw [MonoidHom.comp_apply, coe_adjEigenspaceSubrepresentation_toRepresentation_apply] at hfix
  simpa using (congrFun hfix (φ g x)).symm

/-- Let `SL_N(𝔽_q)`, for a prime `q`, act on a finite graph `G` by automorphisms, transitively on
the vertices. Then every restricted eigenvalue of `G`, that is, every eigenvalue of the real
adjacency matrix with a nonzero eigenvector whose entries sum to zero, has multiplicity at least
`(q - 1) / 2`. -/
theorem sub_one_div_two_le_adjEigenMultiplicity_of_mem_restrictedEigenvalues
    (φ : SpecialLinearGroup N (ZMod q) →* (G ≃g G)) (hφ : ∀ x y, ∃ g, φ g x = y) {θ : ℝ}
    (hθ : θ ∈ G.restrictedEigenvalues) : (q - 1) / 2 ≤ G.adjEigenMultiplicity θ := by
  obtain ⟨f, hf0, hsum, hf⟩ := mem_restrictedEigenvalues_iff.1 hθ
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
  -- An invariant function would be constant, hence zero.
  obtain ⟨g, hg⟩ : ∃ g, f (φ g x) ≠ f x := by
    by_contra! hinv
    have hconst (y : V) : f y = f x := by
      obtain ⟨g, rfl⟩ := hφ x y
      exact hinv g
    have : Nonempty V := ⟨x⟩
    exact hx (by simpa [hconst] using hsum)
  exact sub_one_div_two_le_adjEigenMultiplicity_of_apply_ne φ hf hg

end Action

section Cayley

variable {Γ : Type*} [Group Γ] [Fintype Γ] {S : Set Γ} [DecidableRel (mulCayley S).Adj]

/-- Let `ψ : SL_N(𝔽_q) → Γ` be a homomorphism to a finite group, for a prime `q`. If some real
eigenvector `f` of a Cayley graph of `Γ` for the eigenvalue `θ` is not invariant under left
multiplication by the image of `ψ`, then `θ` has multiplicity at least `(q - 1) / 2`. -/
theorem sub_one_div_two_le_adjEigenMultiplicity_mulCayley_of_apply_ne
    (ψ : SpecialLinearGroup N (ZMod q) →* Γ) {θ : ℝ} {f : Γ → ℝ}
    (hf : (mulCayley S).adjMatrix ℝ *ᵥ f = θ • f) {g : SpecialLinearGroup N (ZMod q)} {x : Γ}
    (hg : f (ψ g * x) ≠ f x) : (q - 1) / 2 ≤ (mulCayley S).adjEigenMultiplicity θ :=
  sub_one_div_two_le_adjEigenMultiplicity_of_apply_ne ((mulLeftHom S).comp ψ) hf (g := g) (x := x)
    (by simpa using hg)

/-- Let `Γ` be a finite quotient of `SL_N(𝔽_q)`, for a prime `q`; for example `PSL_N(𝔽_q)`. Every
restricted eigenvalue of a Cayley graph of `Γ`, that is, every eigenvalue of the real adjacency
matrix with a nonzero eigenvector whose entries sum to zero, has multiplicity at least
`(q - 1) / 2`. -/
theorem sub_one_div_two_le_adjEigenMultiplicity_mulCayley_of_surjective
    {ψ : SpecialLinearGroup N (ZMod q) →* Γ} (hψ : Function.Surjective ψ) {θ : ℝ}
    (hθ : θ ∈ (mulCayley S).restrictedEigenvalues) :
    (q - 1) / 2 ≤ (mulCayley S).adjEigenMultiplicity θ :=
  sub_one_div_two_le_adjEigenMultiplicity_of_mem_restrictedEigenvalues ((mulLeftHom S).comp ψ)
    (fun x y ↦ (hψ (y * x⁻¹)).imp fun g hg ↦ by
      rw [MonoidHom.comp_apply, hg, mulLeftHom_apply, inv_mul_cancel_right]) hθ

end Cayley

end SimpleGraph
