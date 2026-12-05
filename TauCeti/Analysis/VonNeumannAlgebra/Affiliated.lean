/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Unitary
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj

/-!
# Closed partial operators affiliated with a von Neumann algebra

`LinearPMap.IsAffiliated T M` requires a dense domain, a closed graph, and intertwining
with every commutant unitary on the original domain of `T`. This is equivalent to invariance
of the complete partial operator under conjugation by those unitaries. The four-unitary
span theorem extends the intertwining relation to every bounded operator in the commutant.

The domain-aware relation and conjugation criterion reuse `LinearPMap.Intertwines` and
`LinearPMap.conj_eq_iff_intertwines`; the commutant action uses
`VonNeumannAlgebra.exists_sum_four_unitary`.
-/

public noncomputable section

open TauCeti

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A closed densely defined partial operator is affiliated with `M` when it commutes, on its
original domain and action, with every unitary in the commutant. -/
structure IsAffiliated (T : H →ₗ.[ℂ] H) (M : VonNeumannAlgebra H) : Prop where
  /-- The original domain is dense. -/
  dense_domain : Dense (T.domain : Set H)
  /-- The original graph is closed. -/
  isClosed : T.IsClosed
  /-- The unitary transports the full domain and commutes with the original action. -/
  intertwines (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H) ∈ M.commutant) :
    T.Intertwines T (u : H →L[ℂ] H)

variable {T : H →ₗ.[ℂ] H} {M : VonNeumannAlgebra H}

/-- Every bounded commutant operator
preserves the original full domain and commutes with the original action. -/
theorem IsAffiliated.intertwines_of_mem_commutant (h : IsAffiliated T M)
    {b : H →L[ℂ] H} (hb : b ∈ M.commutant) : T.Intertwines T b := by
  obtain ⟨u, c, hu, heq, _⟩ := VonNeumannAlgebra.exists_sum_four_unitary hb
  have hi (i : Fin 4) : T.Intertwines T (u i) :=
    h.intertwines ⟨u i, (hu i).2⟩ (hu i).1
  have hmem (x : T.domain) : b (x : H) ∈ T.domain := by
    have hsum : (∑ i : Fin 4, c i • u i (x : H)) ∈ T.domain :=
      T.domain.sum_mem (fun i _ => T.domain.smul_mem (c i) ((hi i).mem_domain x))
    rw [heq]
    simpa only [_root_.sum_apply, _root_.smul_apply] using hsum
  refine ⟨hmem, fun x => ?_⟩
  let w : Fin 4 → T.domain := fun i => ⟨u i (x : H), (hi i).mem_domain x⟩
  have hpoint : (⟨b (x : H), hmem x⟩ : T.domain) = ∑ i, c i • w i := by
    apply Subtype.ext
    change b (x : H) = T.domain.subtype (∑ i, c i • w i)
    rw [heq, _root_.map_sum]
    simp only [_root_.map_smul, Submodule.subtype_apply, w, _root_.sum_apply, _root_.smul_apply]
  rw [hpoint]
  change b (T x) = T.toFun (∑ i, c i • w i)
  rw [_root_.map_sum]
  simp only [_root_.map_smul]
  rw [heq, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.smul_apply]
  exact congrArg (fun y : H => c i • y) ((hi i).apply_eq x)

/-- Applying affiliation to both a unitary and
its adjoint gives equality of the original conjugated partial operator. -/
theorem IsAffiliated.conj_eq (h : IsAffiliated T M)
    (u : unitary (H →L[ℂ] H)) (hu : (u : H →L[ℂ] H) ∈ M.commutant) :
    T.conj (Unitary.linearIsometryEquiv u).toLinearEquiv = T := by
  exact (conj_eq_iff_intertwines (Unitary.linearIsometryEquiv u).toContinuousLinearEquiv).2
    ⟨h.intertwines u hu, h.intertwines (star u) (StarMemClass.star_mem hu)⟩

/-- Closed densely defined
operators are affiliated exactly when all commutant unitary conjugations fix them. -/
theorem isAffiliated_iff_forall_unitary_conj (T : H →ₗ.[ℂ] H) (M : VonNeumannAlgebra H) :
    IsAffiliated T M ↔ Dense (T.domain : Set H) ∧ T.IsClosed ∧
      ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ M.commutant →
        T.conj (Unitary.linearIsometryEquiv u).toLinearEquiv = T := by
  constructor
  · intro h
    exact ⟨h.dense_domain, h.isClosed, h.conj_eq⟩
  · rintro ⟨hd, hc, hconj⟩
    refine ⟨hd, hc, fun u hu => ?_⟩
    exact ((conj_eq_iff_intertwines
      (Unitary.linearIsometryEquiv u).toContinuousLinearEquiv).1 (hconj u hu)).1

end LinearPMap
