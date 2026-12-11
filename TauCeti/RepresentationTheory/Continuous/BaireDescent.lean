/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField

/-!
# Coefficient-field descent for continuous matrix representations

Let `Γ` be a compact Baire group with separately continuous multiplication, such as a profinite
Galois group, and `ℓ` a prime. Every continuous homomorphism `ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` takes
values in `GL ι E` for one finite extension `E / ℚ_[ℓ]` inside `PadicAlgCl ℓ`, which may be chosen
to contain any given finite intermediate field `K₀`.

The proof is a Baire-category argument. The finite intermediate fields `E` are countably many
(`PadicAlgCl.countable_setOf_finiteDimensional`) and closed, so the closed subgroups `H_E` of the
`g` for which `ρ g` and `(ρ g)⁻¹` have entries in `E` form a countable closed cover of `Γ`. One
`H_{E₀}` therefore has nonempty interior, so it is open, hence of finite index as `Γ` is compact.
Adjoining to `K₀ ⊔ E₀` the finitely many entries of `ρ` at coset representatives gives `E`.

## Main results

* `TauCeti.ContinuousRep.baire_descent_of_countable`: the descent for an algebraic extension
  `L / K` whose finite intermediate fields are countably many and closed in `L`.
* `TauCeti.ContinuousRep.baire_descent`: the descent for `PadicAlgCl ℓ / ℚ_[ℓ]`.

## Attribution

Ported from the `baire_descent` part of TauCetiProject/TauCeti#43004 by chrisflav
(`TauCeti/RepresentationTheory/Continuous/BaireDescent.lean` there). The subgroup `H_E` is
built here from entries of `ρ g` and `(ρ g)⁻¹`, so no lifting of matrices to `GL ι E` is needed.

## References

* G. Böckle, M. Harris, C. Khare and J. A. Thorne, *$\hat{G}$-local systems on smooth projective
  curves are potentially automorphic*, Acta Math. 223 (2019), Theorem 4.8.
* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), §6.2, Proposition 6.8.
-/

public section

open Matrix

namespace TauCeti.ContinuousRep

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]

/-- The subgroup of `GL ι L` of the `u` such that `u` and `u⁻¹` have all entries in `E`. -/
private def entriesSubgroup (E : Subfield L) : Subgroup (GL ι L) where
  carrier := {u | ∀ i j, (u : Matrix ι ι L) i j ∈ E ∧ ((u⁻¹ : GL ι L) : Matrix ι ι L) i j ∈ E}
  mul_mem' {a b} ha hb i j := by
    simp only [_root_.mul_inv_rev, Units.val_mul]
    exact ⟨mul_apply_mem (fun i k ↦ (ha i k).1) (fun k j ↦ (hb k j).1) i j,
      mul_apply_mem (fun i k ↦ (hb i k).2) (fun k j ↦ (ha k j).2) i j⟩
  one_mem' i j := by
    have h : (1 : Matrix ι ι L) i j ∈ E := by
      rw [Matrix.one_apply]
      split_ifs
      exacts [E.one_mem, E.zero_mem]
    exact ⟨h, h⟩
  inv_mem' {a} ha i j := by
    simpa only [inv_inv, and_comm] using ha i j

private theorem isClosed_entriesSubgroup [TopologicalSpace L] {E : Subfield L}
    (hE : IsClosed (E : Set L)) : IsClosed (entriesSubgroup (ι := ι) E : Set (GL ι L)) := by
  simp only [entriesSubgroup, Subgroup.coe_set_mk, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    (hE.preimage ((Units.continuous_val).matrix_elem i j)).inter
      (hE.preimage ((Units.continuous_coe_inv).matrix_elem i j))

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  [BaireSpace Γ]

/-- **Baire-category coefficient-field descent.** Let `Γ` be a compact Baire group with separately
continuous multiplication and `L / K` an algebraic extension whose finite intermediate fields are
countably many and closed in `L`. Every continuous `ρ : Γ →ₜ* GL ι L` has all its entries in one
finite intermediate field `E` containing a given finite `K₀`. -/
theorem baire_descent_of_countable {K : Type*} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
    [TopologicalSpace L]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    (ρ : Γ →ₜ* GL ι L) (K₀ : IntermediateField K L) [FiniteDimensional K K₀] :
    ∃ E : IntermediateField K L, K₀ ≤ E ∧ FiniteDimensional K E ∧
      ∀ (g : Γ) (i j : ι), (ρ g : Matrix ι ι L) i j ∈ E := by
  have hfin (s : Set L) [Finite s] : FiniteDimensional K (IntermediateField.adjoin K s) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let S := {E : IntermediateField K L | FiniteDimensional K E}
  have : Countable S := hcount.to_subtype
  let H (E : S) : Subgroup Γ := (entriesSubgroup E.val.toSubfield).comap ρ.toMonoidHom
  have hHclosed (E : S) : IsClosed (H E : Set Γ) :=
    (isClosed_entriesSubgroup (hclosed E.val E.property)).preimage (map_continuous ρ)
  have hcover : (⋃ E : S, (H E : Set Γ)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_iUnion.mpr ?_
    let s : Set L := Set.range fun p : Bool × ι × ι ↦
      ((if p.1 then ρ g else (ρ g)⁻¹ : GL ι L) : Matrix ι ι L) p.2.1 p.2.2
    have : Finite s := Set.finite_range _
    refine ⟨⟨IntermediateField.adjoin K s, hfin s⟩, fun i j ↦ ?_⟩
    exact ⟨IntermediateField.subset_adjoin K s ⟨(true, i, j), rfl⟩,
      IntermediateField.subset_adjoin K s ⟨(false, i, j), rfl⟩⟩
  -- By Baire category some `H E₀` has nonempty interior, hence is open of finite index.
  obtain ⟨E₀, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hHclosed hcover
  have : Finite (Γ ⧸ H E₀) :=
    (H E₀).quotient_finite_of_isOpen ((H E₀).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx))
  let T : Set L := Set.range fun p : (Γ ⧸ H E₀) × ι × ι ↦
    (ρ (Quotient.out p.1) : Matrix ι ι L) p.2.1 p.2.2
  have : Finite T := Set.finite_range _
  have : FiniteDimensional K E₀.val := E₀.property
  have := hfin T
  refine ⟨K₀ ⊔ E₀.val ⊔ IntermediateField.adjoin K T, le_sup_of_le_left le_sup_left,
    inferInstance, fun g i j ↦ ?_⟩
  -- Write `g = r * (r⁻¹ * g)` with `r` the representative of the coset of `g`.
  let r : Γ := Quotient.out (QuotientGroup.mk g : Γ ⧸ H E₀)
  have hrg : r⁻¹ * g ∈ H E₀ := QuotientGroup.eq.mp (Quotient.out_eq _)
  rw [← mul_inv_cancel_left r g, map_mul, Units.val_mul]
  refine mul_apply_mem (s := (K₀ ⊔ E₀.val ⊔ IntermediateField.adjoin K T).toSubfield)
    (fun i k ↦ ?_) (fun k j ↦ ?_) i j
  · exact le_sup_right (a := K₀ ⊔ E₀.val)
      (IntermediateField.subset_adjoin K T ⟨(QuotientGroup.mk g, i, k), rfl⟩)
  · exact le_sup_of_le_left (le_sup_right (a := K₀)) (hrg k j).1

/-- **Coefficient-field descent from `PadicAlgCl ℓ`.** Every continuous
`ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ)` of a compact Baire group with separately continuous multiplication
has all its entries in one finite extension `E / ℚ_[ℓ]` containing a given finite `K₀`. -/
theorem baire_descent (ℓ : ℕ) [Fact ℓ.Prime] (ρ : Γ →ₜ* GL ι (PadicAlgCl ℓ))
    (K₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] K₀] :
    ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), K₀ ≤ E ∧ FiniteDimensional ℚ_[ℓ] E ∧
      ∀ (g : Γ) (i j : ι), (ρ g : Matrix ι ι (PadicAlgCl ℓ)) i j ∈ E :=
  baire_descent_of_countable (PadicAlgCl.countable_setOf_finiteDimensional ℓ)
    (fun E _ ↦ E.toSubmodule.isClosed_of_finiteDimensional) ρ K₀

end TauCeti.ContinuousRep
