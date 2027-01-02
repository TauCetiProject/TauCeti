/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Bases
public import TauCeti.Analysis.Calculus.ACL.Local
public import TauCeti.Analysis.Quasiregular.ACL

/-!
# Locality of quasiregularity

A map of an open set `Ω ⊆ ℝⁿ` is `K`-quasiregular on `Ω` exactly when `1 ≤ K` and every point of
`Ω` has an open neighbourhood on which it is `K`-quasiregular. The proof reads quasiregularity as
`ACLⁿ` with a bound on the formal derivative (`TauCeti.isQuasiregularOn_iff_isACLpOn`), glues
`ACLⁿ` along an open cover (`TauCeti.isACLpOn_of_locally_isACLpOn`), and pulls the a.e. distortion
inequality back from a countable subcover.

## Main results

* `TauCeti.isQuasiregularOn_of_forall_isOpen`: `K`-quasiregularity is local on the domain.
* `TauCeti.isQuasiregularOn_iff_forall_isOpen`: the corresponding iff statement.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {K : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- **Locality of quasiregularity.** If `1 ≤ K` and every point of `Ω` has an open neighbourhood
`U ⊆ Ω` on which `f` is `K`-quasiregular, then `f` is `K`-quasiregular on `Ω`. -/
theorem isQuasiregularOn_of_forall_isOpen (hK : 1 ≤ K)
    (h : ∀ x ∈ Ω, ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
      x ∈ U ∧ U ≤ Ω ∧ IsQuasiregularOn K U f) :
    IsQuasiregularOn K Ω f := by
  choose U hxU hUΩ hUqr using fun x : Ω => h x x.property
  have hcover : (⋃ x : Ω, (U x : Set (EuclideanSpace ℝ (Fin n)))) = (Ω : Set _) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨x, hyx⟩
      exact hUΩ x hyx
    · intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  have hACL : IsACLpOn f n Ω := by
    refine isACLpOn_of_locally_isACLpOn fun x hx => ?_
    refine ⟨(U ⟨x, hx⟩ : Set (EuclideanSpace ℝ (Fin n))), (U ⟨x, hx⟩).isOpen,
      hxU ⟨x, hx⟩, ?_⟩
    simpa [Set.inter_eq_right.mpr (hUΩ ⟨x, hx⟩)] using (hUqr ⟨x, hx⟩).isACLpOn
  have hle : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖formalDeriv f x‖ ^ n ≤
        K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
    rw [← hcover]
    obtain ⟨T, hTc, hTcover⟩ :=
      TopologicalSpace.isOpen_iUnion_countable
        (fun x : Ω => (U x : Set (EuclideanSpace ℝ (Fin n)))) fun x => (U x).isOpen
    rw [← hTcover]
    rw [ae_restrict_biUnion_iff (fun x : Ω => (U x : Set (EuclideanSpace ℝ (Fin n)))) hTc]
    intro x _
    exact (hUqr x).ae_norm_formalDeriv_pow_le_mul_det
  exact hACL.isQuasiregularOn hK hle

/-- **`K`-quasiregularity is local on the domain.** -/
theorem isQuasiregularOn_iff_forall_isOpen :
    IsQuasiregularOn K Ω f ↔
      1 ≤ K ∧ ∀ x ∈ Ω, ∃ U : Opens (EuclideanSpace ℝ (Fin n)),
        x ∈ U ∧ U ≤ Ω ∧ IsQuasiregularOn K U f := by
  constructor
  · intro hf
    exact ⟨hf.one_le, fun x hx => ⟨Ω, hx, le_rfl, hf⟩⟩
  · rintro ⟨hK, h⟩
    exact isQuasiregularOn_of_forall_isOpen hK h

end TauCeti

end

end
