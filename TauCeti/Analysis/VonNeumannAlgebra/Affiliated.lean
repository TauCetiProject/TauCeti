/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Unitary
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj

/-!
# Partial operators affiliated with a von Neumann algebra

`LinearPMap.IsAffiliated T M` requires a dense domain and intertwining with every
commutant unitary. Equivalently, all commutant unitary conjugations fix the complete
partial operator. Every bounded commutant operator preserves its domain and action.
Affiliation is preserved by the native graph closure.

## References

F. J. Murray and J. von Neumann, *On rings of operators*, Annals of Mathematics
37 (1936), 116–229.
-/

public noncomputable section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A densely defined partial operator affiliated with `M` intertwines every commutant unitary.
Graph closedness is not part of this predicate. -/
structure IsAffiliated (T : H →ₗ.[ℂ] H) (M : VonNeumannAlgebra H) : Prop where
  /-- The original domain is dense. -/
  dense_domain : Dense (T.domain : Set H)
  /-- Every commutant unitary preserves the domain and commutes with the action. -/
  intertwines (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H) ∈ M.commutant) :
    T.Intertwines T (u : H →L[ℂ] H)

variable {T : H →ₗ.[ℂ] H} {M : VonNeumannAlgebra H}

/-- Every bounded commutant operator preserves the original full domain and action. -/
theorem IsAffiliated.intertwines_of_mem_commutant (h : IsAffiliated T M)
    {b : H →L[ℂ] H} (hb : b ∈ M.commutant) : T.Intertwines T b := by
  obtain ⟨u, c, hu, heq, _⟩ := VonNeumannAlgebra.exists_sum_four_unitary hb
  rw [heq]
  exact intertwines_sum Finset.univ (fun i => c i • u i)
    (fun i _ => (h.intertwines ⟨u i, (hu i).2⟩ (hu i).1).smul (c i))

/-- All commutant unitary conjugations fix the complete affiliated partial operator. -/
theorem IsAffiliated.conj_eq (h : IsAffiliated T M)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H) ∈ M.commutant) :
    T.conj (Unitary.linearIsometryEquiv u).toLinearEquiv = T := by
  exact (conj_eq_iff_intertwines (Unitary.linearIsometryEquiv u).toContinuousLinearEquiv).2
    ⟨h.intertwines u hu, h.intertwines (star u) (StarMemClass.star_mem hu)⟩

/-- Dense-domain affiliation is equivalent to invariance under commutant unitary conjugations. -/
theorem isAffiliated_iff_forall_unitary_conj (T : H →ₗ.[ℂ] H) (M : VonNeumannAlgebra H) :
    IsAffiliated T M ↔ Dense (T.domain : Set H) ∧
      ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ M.commutant →
        T.conj (Unitary.linearIsometryEquiv u).toLinearEquiv = T := by
  constructor
  · intro h
    exact ⟨h.dense_domain, h.conj_eq⟩
  · rintro ⟨hd, hconj⟩
    refine ⟨hd, fun u hu => ?_⟩
    exact ((conj_eq_iff_intertwines
      (Unitary.linearIsometryEquiv u).toContinuousLinearEquiv).1 (hconj u hu)).1

/-- Affiliation is preserved by `LinearPMap.closure`. -/
theorem IsAffiliated.closure (h : IsAffiliated T M) : IsAffiliated T.closure M := by
  refine (isAffiliated_iff_forall_unitary_conj T.closure M).2
    ⟨h.dense_domain.mono (fun _ hx => T.le_closure.1 hx), fun u hu => ?_⟩
  exact (closure_conj (e := (Unitary.linearIsometryEquiv u).toContinuousLinearEquiv) T).symm.trans
    (congrArg LinearPMap.closure (h.conj_eq u hu))

end LinearPMap
