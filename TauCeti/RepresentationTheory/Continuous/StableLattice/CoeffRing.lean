/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Matrix.Lattice.Basic

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.Analysis.Normed.Module.Bases.Auerbach
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Stable lattices over large `ℓ`-adic coefficient rings

A continuous representation `r : G →* Matrix n n (PadicAlgCl ℓ)` of a compact group has a lattice
(`MonoidHom.IsLatticeIn`) with entries in every large enough `ℓ`-adic coefficient ring
(`TauCeti.PadicAlgCl.CoeffRing`). Auerbach's lemma (`MonoidHom.exists_norm_conj_apply_le_one`)
conjugates `r` to a representation whose entries have norm at most `1`. Countably many coefficient
rings cover the closed unit ball (`TauCeti.PadicAlgCl.CoeffRing.exists_countable_forall_mem`), so
by Baire's theorem all the entries lie in fixed coefficient rings on a nonempty open set, and
finitely many translates of it cover `G`.

## Main results

* `TauCeti.PadicAlgCl.CoeffRing.eventually_forall_apply_mem`: the entries of a continuous
  representation of a compact group with entries of norm at most `1` lie in every large enough
  coefficient ring.
* `TauCeti.PadicAlgCl.CoeffRing.eventually_exists_isLatticeIn`: a continuous representation of a
  compact group by matrices over `PadicAlgCl ℓ` has a lattice over every large enough
  coefficient ring.
* `TauCeti.PadicAlgCl.exists_fg_forall_conj_apply_mem`: such a representation is conjugate to
  matrices with entries in a finitely generated `ℤ_[ℓ]`-submodule of `PadicAlgCl ℓ`.

## References
* K. Conrad, *Compact subgroups of `GL_n(\overline{ℚ}_p)`*, expository note: the classical Baire
  argument of `eventually_forall_apply_mem` and `eventually_exists_isLatticeIn` (countably many
  closed coefficient rings cover the unit ball, Baire's theorem gives one of them on an open set,
  and finitely many translates of it cover `G`).

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`, declaration
`New.eventually_exists_isLatticeIn`.
-/

public section

open Matrix Filter Set

namespace TauCeti.PadicAlgCl

variable {G n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℕ} [Fact ℓ.Prime]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace CoeffRing

/-- If the entries of a continuous representation `s` of a compact group by matrices over
`PadicAlgCl ℓ` have norm at most `1`, then they lie in every large enough coefficient ring. -/
theorem eventually_forall_apply_mem {s : G →* Matrix n n (PadicAlgCl ℓ)} (hs : Continuous s)
    (hle : ∀ g i j, ‖s g i j‖ ≤ 1) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∀ g i j, s g i j ∈ O.val := by
  have hcont (p : n × n) : Continuous fun g ↦ s g p.1 p.2 := by fun_prop
  obtain ⟨S, hS, hmem⟩ := exists_countable_forall_mem (p := ℓ)
  have := hS.to_subtype
  -- Baire: `G` is the union of the countably many closed sets `Z m`.
  let Z (m : n × n → S) : Set G := ⋂ p, (fun g ↦ s g p.1 p.2) ⁻¹' ((m p).val.val : Set _)
  have hZ (m : n × n → S) : IsClosed (Z m) := isClosed_iInter fun p ↦
    (isClosed (m p).val).preimage (hcont p)
  have hmemZ {m : n × n → S} {g : G} : g ∈ Z m ↔ ∀ p, s g p.1 p.2 ∈ (m p).val.val := by
    simp only [Z, mem_iInter, mem_preimage, SetLike.mem_coe]
  have hcover : ⋃ m, Z m = univ := eq_univ_of_forall fun g ↦ by
    choose O hO hg using fun p : n × n ↦ hmem _ (hle g p.1 p.2)
    exact mem_iUnion.mpr ⟨fun p ↦ ⟨O p, hO p⟩, hmemZ.mpr hg⟩
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed hZ hcover
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ hm
  -- Take `O` above the `m p` and containing the entries of `s g⁻¹` for `g ∈ t`.
  filter_upwards [eventually_all.mpr fun p ↦ eventually_ge_atTop (m p).val,
    (eventually_all_finset t).mpr fun g _ ↦
      eventually_all.mpr fun p : n × n ↦ eventually_mem (hle g⁻¹ p.1 p.2)] with O hOm hOt x i j
  obtain ⟨g, hg, hgx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  rw [← inv_mul_cancel_left g x, map_mul]
  exact mul_apply_mem (fun i k ↦ hOt g hg (i, k))
    (fun k j ↦ hOm (k, j) (hmemZ.mp (mem_preimage.mp hgx) (k, j))) i j

/-- **Stable lattices over large coefficient rings.** A continuous representation `r` of a
compact group by matrices over `PadicAlgCl ℓ` has a lattice with entries in every large enough
coefficient ring `O`. -/
theorem eventually_exists_isLatticeIn {r : G →* Matrix n n (PadicAlgCl ℓ)} (hr : Continuous r) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ u : G →* Matrix n n O.val, u.IsLatticeIn r := by
  obtain ⟨P, hP⟩ := r.exists_norm_conj_apply_le_one hr
  filter_upwards [eventually_forall_apply_mem (s := r.conj P⁻¹)
    (by simp only [funext (r.conj_inv_apply P)]; fun_prop) (by simpa using hP)] with O hO
  obtain ⟨u, hu⟩ := r.exists_conj_apply_eq_map_of_mem P fun g ↦ r.conj_inv_apply P g ▸ hO g
  exact ⟨u, MonoidHom.isLatticeIn_iff.mpr ⟨P, hu⟩⟩

end CoeffRing

/-- A continuous representation `r` of a compact group by matrices over `PadicAlgCl ℓ` is conjugate
to matrices with entries in a finitely generated `ℤ_[ℓ]`-submodule of `PadicAlgCl ℓ`. -/
theorem exists_fg_forall_conj_apply_mem {r : G →* Matrix n n (PadicAlgCl ℓ)} (hr : Continuous r) :
    ∃ (A : Submodule ℤ_[ℓ] (PadicAlgCl ℓ)) (P : (Matrix n n (PadicAlgCl ℓ))ˣ),
      A.FG ∧ ∀ (g : G) (i j : n), (P.inv * r g * P.val) i j ∈ A := by
  obtain ⟨O, u, hu⟩ := (CoeffRing.eventually_exists_isLatticeIn hr).exists
  obtain ⟨P, hP⟩ := MonoidHom.isLatticeIn_iff.1 hu
  refine ⟨O.val.toSubmodule, P, Module.Finite.iff_fg.1 (CoeffRing.instModuleFinite O),
    fun g i j ↦ ?_⟩
  rw [Units.inv_eq_val_inv, hP g]
  exact (u g i j).property

end TauCeti.PadicAlgCl
