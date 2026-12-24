/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# Connected pairs and connected inclusions

Let `(X, A)` be a pair of spaces. By the exact homotopy sequence of the pair, the inclusion
`A ↪ X` is an `n`-connected map (`ContinuousMap.IsNConnected`) exactly when the pair is
`n`-connected: every point of `X` is joined by a path to a point of `A`, and the relative homotopy
sets `π_{k+1}(X, A, a)` are trivial for `k < n` and every `a ∈ A`
(`TopPair.isNConnected_map_iff`).

In one degree, triviality of `π_{k+1}(X, A, a)` gives surjectivity of
`π_{k+1}(A, a) → π_{k+1}(X, a)`
(`TauCeti.RelHomotopyGroup.surjective_homotopyGroupMap_of_subsingleton`) and, for `k ≥ 1`,
injectivity of `π_k(A, a) → π_k(X, a)`
(`TauCeti.RelHomotopyGroup.injective_homotopyGroupMap_of_subsingleton`). For `k = 0`, where there
is no group structure, the triviality of `π₁(X, A, a)` at every base point is needed for injectivity
on path components (`TauCeti.RelHomotopyGroup.joined_of_joined_map_of_subsingleton`).

## Main results

* `TopPair.isNConnected_map_iff`: a pair is `n`-connected exactly when its inclusion is.
* `TauCeti.RelHomotopyGroup.surjective_homotopyGroupMap_of_subsingleton`,
  `TauCeti.RelHomotopyGroup.injective_homotopyGroupMap_of_subsingleton`: what a trivial relative
  homotopy set says about the inclusion of the subspace.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, the long exact sequence of a pair (Theorem 4.3) and the definition of an
  `n`-connected pair after it.
-/

public section

open scoped Topology.Homotopy

universe u v

namespace TauCeti.RelHomotopyGroup

variable {N : Type v} {X : BasedTopPair.{u}}

/-- If `π_{n+1}(X, A, a₀)` is trivial, then `π_{n+1}(A, a₀) → π_{n+1}(X, a₀)` is surjective. -/
theorem surjective_homotopyGroupMap_of_subsingleton (h : Subsingleton (RelHomotopyGroup N X)) :
    Function.Surjective
      (HomotopyGroup.map (N := Option N) (x := X.basepoint) X.pair.map.hom rfl) :=
  fun _ ↦ mem_range_homotopyGroupMap_iff.2 (h.elim _ _)

/-- If `π_{n+1}(X, A, a₀)` is trivial and `n ≥ 1`, then `π_n(A, a₀) → π_n(X, a₀)` is injective. -/
theorem injective_homotopyGroupMap_of_subsingleton [Nonempty N]
    (h : Subsingleton (RelHomotopyGroup N X)) :
    Function.Injective (HomotopyGroup.map (N := N) (x := X.basepoint) X.pair.map.hom rfl) := by
  classical
  -- The map is a homomorphism, and its kernel consists of boundaries, which are trivial.
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := N) X.pair.map.hom rfl)).2
    fun c hc ↦ ?_
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at hc
  obtain ⟨r, rfl⟩ := mem_range_boundary_iff.2 hc
  rw [h.elim r default, boundary_default, HomotopyGroup.mk_const_eq_one]

end TauCeti.RelHomotopyGroup

open TauCeti

/-- **A pair is `n`-connected exactly when the inclusion of its subspace is.** The inclusion of the
subspace of a pair `(X, A)` is an `n`-connected map if and only if every point of `X` is joined by a
path to a point of `A` and `π_{k+1}(X, A, a)` is trivial for every `k < n` and `a ∈ A`. -/
theorem TopPair.isNConnected_map_iff {P : TopPair.{u}} {n : ℕ} :
    P.map.hom.IsNConnected n ↔ (∀ x, ∃ a, Joined (P.map a) x) ∧
      ∀ k < n, ∀ a : P.snd, Subsingleton (RelHomotopyGroup (Fin k) ⟨P, a⟩) := by
  refine ⟨fun h ↦ ⟨h.exists_joined, fun k hk a ↦
    RelHomotopyGroup.subsingleton_of_injective_of_surjective (h.injective k hk a)
      (h.map_surjective (Option (Fin k)) (by simpa using hk) a)⟩, fun ⟨h₀, h⟩ ↦ ⟨h₀, ?_, ?_⟩⟩
  · rintro (_ | k) hk a
    · exact HomotopyGroup.map_injective_of_isEmpty_of_joined _ rfl fun x y hxy ↦
        RelHomotopyGroup.joined_of_joined_map_of_subsingleton (X := ⟨P, y⟩) (h 0 hk y) hxy
    · exact RelHomotopyGroup.injective_homotopyGroupMap_of_subsingleton (X := ⟨P, a⟩) (h _ hk a)
  · rintro (_ | k) hk a
    · exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined _ rfl h₀
    · rw [HomotopyGroup.map_eq_congrEquiv_symm_comp _ rfl (finSuccEquiv k)]
      exact (Equiv.surjective _).comp
        ((RelHomotopyGroup.surjective_homotopyGroupMap_of_subsingleton (X := ⟨P, a⟩)
          (h k hk a)).comp (Equiv.surjective _))
