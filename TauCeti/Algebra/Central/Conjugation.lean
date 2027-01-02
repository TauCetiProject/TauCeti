/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Central.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Groups of units with finite conjugation orbits

Let `D` be a finitely generated algebra whose centre is the commutative ring `K`, for example a
finite-dimensional central algebra over a field. A subgroup `Γ` of `Dˣ` acts on `D` by conjugation,
and the elements acting trivially are the scalars in `Γ`. If every orbit is finite, then `Γ` is
finite modulo scalars (`Subgroup.isFiniteRelIndex_range_unitsMap_algebraMap_of_finite_conj`): the
fixators of finitely many generators have finite index in `Γ`, and so does their intersection.
-/

public section

open MulAction

/-- **Finite conjugation orbits give a group finite modulo scalars.** Let `D` be a finitely
generated faithful central algebra over a commutative ring `K`, and let `Γ` be a subgroup of `Dˣ`
such that every `d : D` has finitely many conjugates `γ d γ⁻¹` with `γ ∈ Γ`. Then the scalars in `Γ`
have finite index in `Γ`. -/
theorem Subgroup.isFiniteRelIndex_range_unitsMap_algebraMap_of_finite_conj {K D : Type*}
    [CommRing K] [Ring D] [Algebra K D] [FaithfulSMul K D] [Algebra.IsCentral K D]
    [Algebra.FiniteType K D] {Γ : Subgroup Dˣ}
    (h : ∀ d : D, {x | ∃ γ ∈ Γ, (γ : D) * d * (γ⁻¹ : Dˣ) = x}.Finite) :
    (Units.map (algebraMap K D : K →* D)).range.IsFiniteRelIndex Γ := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := K) (A := D)
  let S (d : D) : Subgroup Dˣ := (stabilizer (ConjAct Dˣ) d).comap ConjAct.toConjAct.toMonoidHom
  have hS (d : D) : (S d).IsFiniteRelIndex Γ := by
    -- The index of the stabilizer of `d` in `Γ` is the number of conjugates of `d` under `Γ`.
    let T : Subgroup (ConjAct Dˣ) := Γ.map ConjAct.toConjAct.toMonoidHom
    have hfin : (orbit T d).Finite := (h d).subset <| by
      rintro _ ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
      exact ⟨γ, hγ, (ConjAct.units_smul_def _ _).symm⟩
    have := hfin.to_subtype
    have hne : (stabilizer T d).index ≠ 0 := by
      rw [index_stabilizer]
      exact (Set.ncard_pos hfin).2 (nonempty_orbit d) |>.ne'
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.relIndex_comap]
    exact hne
  have hinf : (⨅ d : s, S d).IsFiniteRelIndex Γ :=
    ⟨Subgroup.relIndex_iInf_ne_zero fun d ↦ (hS d).relIndex_ne_zero⟩
  refine Subgroup.isFiniteRelIndex_of_le_left (H := ⨅ d : s, S d) Γ fun u hu ↦ ?_
  have hcomm : (s : Set D) ⊆ Subalgebra.centralizer K {(u : D)} := fun d hd ↦ by
    have := Subgroup.mem_iInf.1 hu ⟨d, hd⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    simpa [S, ConjAct.units_smul_def, Units.mul_inv_eq_iff_eq_mul] using this
  have hcenter {v : D} (hv : ∀ d, v * d = d * v) : ∃ c, v = algebraMap K D c :=
    (Algebra.IsCentral.mem_center_iff K).1 (Subalgebra.mem_center_iff.2 fun d ↦ (hv d).symm)
  have hu (d : D) : Commute (u : D) d :=
    Subalgebra.mem_centralizer_iff K |>.1 (Algebra.adjoin_le hcomm (hs ▸ Algebra.mem_top)) _ rfl
  obtain ⟨c, hc⟩ := hcenter hu
  obtain ⟨c', hc'⟩ := hcenter fun d ↦ (hu d).units_inv_left
  have hinj := FaithfulSMul.algebraMap_injective K D
  exact ⟨⟨c, c', hinj (by simp [← hc, ← hc']), hinj (by simp [← hc, ← hc'])⟩, Units.ext hc.symm⟩
