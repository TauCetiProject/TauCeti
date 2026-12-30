/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Descend

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Baire descent of coefficient fields

Let `L / K` be an algebraic extension of topological fields whose finite intermediate fields are
countably many and closed in `L`. If `ρ : Γ →* GL ι L` is continuous on a compact Baire group, or
just has compact image, then `entryField K ρ` is finite over `K`.

The finite intermediate fields `E` give closed subgroups `H_E` of the `g` for which `ρ g` lies in
the units of `E.matrix`, and they form a countable closed cover of `Γ`. By Baire category one
`H_{E₀}` has nonempty interior, so it is open, hence of finite index as `Γ` is compact.
Adjoining to `E₀` the finitely many entries of `ρ` at coset representatives gives a finite
extension of `K` containing all entries.

A continuous homomorphism descends continuously along an injective ring homomorphism whose
inverse on its range is continuous. This includes inducing maps and maps into discrete rings.

## Main results

* `Topology.IsInducing.continuous_ofInjective_symm`: an injective inducing map has a continuous
  inverse on its range.
* `TauCeti.CoefficientDescent.continuous_descend`: a continuous homomorphism descends continuously
  if the injective coefficient map has continuous inverse on its range.
* `TauCeti.CoefficientDescent.finiteDimensional_entryField_of_countable`: the case of a compact
  Baire group `Γ` with separately continuous multiplication and `ρ` continuous.
* `TauCeti.CoefficientDescent.finiteDimensional_entryField_of_isCompact`: the case of `ρ` with
  compact image, for `L` a topological ring.

## Attribution

Ported from the `baire_descent` part of TauCetiProject/TauCeti#43004 by chrisflav
(`TauCeti/RepresentationTheory/Continuous/BaireDescent.lean` there).
-/

public section

open Matrix

/-- The inverse of an injective inducing map on its range is continuous. -/
theorem Topology.IsInducing.continuous_ofInjective_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsInducing f) (hf' : Function.Injective f) :
    Continuous (Equiv.ofInjective f hf').symm :=
  hf.continuous_iff.2 (by rw [Equiv.self_comp_ofInjective_symm]; exact continuous_subtypeVal)

namespace TauCeti.CoefficientDescent

/-- **The descent is continuous.** Let `f : R → K` be an injective ring homomorphism with continuous
inverse on its range. If `ρ : Γ →* GL_n(K)` is continuous with entries in the image of `f`, then its
descent `Γ →* GL_n(R)` is continuous. -/
theorem continuous_descend {Γ n R K : Type*} [Group Γ] [TopologicalSpace Γ] [Fintype n]
    [DecidableEq n] [CommRing R] [TopologicalSpace R] [CommRing K] [TopologicalSpace K]
    {f : R →+* K} (hf : Function.Injective f) (hinv : Continuous (Equiv.ofInjective f hf).symm)
    {ρ : Γ →* GL n K} (hρ : Continuous ρ) (h : entries ρ ⊆ Set.range f) :
    Continuous (descend hf h) := by
  have lift (u : Γ → R) (hu : Continuous fun g ↦ f (u g)) : Continuous u :=
    (hinv.comp (hu.subtype_mk fun g ↦ ⟨u g, rfl⟩)).congr fun g ↦
      Equiv.ofInjective_symm_apply hf (u g)
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ lift _ ?_,
    continuous_matrix fun i j ↦ lift _ ?_⟩
  · exact ((Units.continuous_val.comp hρ).matrix_elem i j).congr fun g ↦
      (map_descend_apply hf h g i j).symm
  · refine ((Units.continuous_coe_inv.comp hρ).matrix_elem i j).congr fun g ↦ ?_
    simp only [Function.comp_apply, ← map_inv, map_descend_apply]

variable {ι L K : Type*} [Fintype ι] [DecidableEq ι] [Field L] [TopologicalSpace L]
  [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {Γ : Type*} [Group Γ]

/-- **Baire-category coefficient-field descent.** Let `Γ` be a compact Baire group with separately
continuous multiplication and `L / K` an algebraic extension whose finite intermediate fields are
countably many and closed in `L`. The entries of a continuous `ρ : Γ →* GL ι L` generate a finite
extension of `K`. -/
theorem finiteDimensional_entryField_of_countable [TopologicalSpace Γ] [CompactSpace Γ]
    [SeparatelyContinuousMul Γ] [BaireSpace Γ]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    {ρ : Γ →* GL ι L} (hρ : Continuous ρ) : FiniteDimensional K (entryField K ρ) := by
  let S := {E : IntermediateField K L | FiniteDimensional K E}
  have : Countable S := hcount.to_subtype
  let H (E : S) : Subgroup Γ := E.val.toSubfield.toSubring.matrix.toSubmonoid.units.comap ρ
  have hmem {E : S} {g : Γ} : g ∈ H E ↔
      ∀ i j, (ρ g : Matrix ι ι L) i j ∈ E.val ∧ (((ρ g)⁻¹ : GL ι L) : Matrix ι ι L) i j ∈ E.val :=
    Subgroup.mem_comap.trans <| (Submonoid.mem_units_iff _ _).trans <| by
      simp only [Subring.mem_toSubmonoid, Subring.mem_matrix, Subring.mem_mk,
        Subalgebra.mem_toSubsemiring, IntermediateField.mem_toSubalgebra, coe_units_inv, forall_and]
  have hHclosed (E : S) : IsClosed (H E : Set Γ) := by
    have hE := hclosed E.val E.property
    have hset : (H E : Set Γ) = {g | ∀ i j, (ρ g : Matrix ι ι L) i j ∈ E.val ∧
        (((ρ g)⁻¹ : GL ι L) : Matrix ι ι L) i j ∈ E.val} := Set.ext fun _ ↦ hmem
    rw [hset]
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (hE.preimage ((Units.continuous_val.comp hρ).matrix_elem i j)).inter
        (hE.preimage ((Units.continuous_coe_inv.comp hρ).matrix_elem i j))
  have hcover : (⋃ E : S, (H E : Set Γ)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_iUnion.mpr ?_
    let s : Set L := Set.range fun p : Bool × ι × ι ↦
      ((if p.1 then ρ g else (ρ g)⁻¹ : GL ι L) : Matrix ι ι L) p.2.1 p.2.2
    have : Finite s := Set.finite_range _
    refine ⟨⟨IntermediateField.adjoin K s, inferInstance⟩, hmem.mpr fun i j ↦ ?_⟩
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
  have : FiniteDimensional K (IntermediateField.adjoin K T) := inferInstance
  let E : IntermediateField K L := E₀.val ⊔ IntermediateField.adjoin K T
  have hle : entryField K ρ ≤ E := (entryField_le_iff ..).mpr fun _ hx ↦ by
    obtain ⟨g, i, j, rfl⟩ := mem_entries_iff.mp hx
    -- Write `g = r * (r⁻¹ * g)` with `r` the representative of the coset of `g`.
    let r : Γ := Quotient.out (QuotientGroup.mk g : Γ ⧸ H E₀)
    have hrg : r⁻¹ * g ∈ H E₀ := QuotientGroup.eq.mp (Quotient.out_eq _)
    rw [← mul_inv_cancel_left r g, map_mul, Units.val_mul]
    refine mul_apply_mem (s := E) (fun i k ↦ ?_) (fun k j ↦ ?_) i j
    · exact le_sup_right (a := E₀.val)
        (IntermediateField.subset_adjoin K T ⟨(QuotientGroup.mk g, i, k), rfl⟩)
    · exact le_sup_left (b := IntermediateField.adjoin K T) (hmem.mp hrg k j).1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

/-- **Coefficient-field descent for compact image.** Let `L / K` be an algebraic extension, with `L`
a topological ring, whose finite intermediate fields are countably many and closed in `L`.
The entries of a `ρ : Γ →* GL ι L` with compact image generate a finite extension of `K`. -/
theorem finiteDimensional_entryField_of_isCompact [IsTopologicalRing L]
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L))
    {ρ : Γ →* GL ι L} (hρ : IsCompact (Set.range ρ)) : FiniteDimensional K (entryField K ρ) := by
  -- Pass to the image of `ρ`, a compact topological group, hence Baire.
  let H : Subgroup (GL ι L) := ρ.range
  have : CompactSpace H := isCompact_iff_compactSpace.mp hρ
  have := finiteDimensional_entryField_of_countable hcount hclosed (ρ := H.subtype)
    continuous_subtypeVal
  have hle : entryField K ρ ≤ entryField K H.subtype := by
    rw [entryField_le_iff]
    intro _ hx
    obtain ⟨g, i, j, rfl⟩ := mem_entries_iff.mp hx
    exact entries_subset_entryField _ _ (mem_entries H.subtype ⟨ρ g, g, rfl⟩ i j)
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

end TauCeti.CoefficientDescent
