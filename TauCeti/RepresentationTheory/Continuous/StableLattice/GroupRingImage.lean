/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.StableLattice.CoeffRing
public import TauCeti.RepresentationTheory.GroupAlgebra.MatrixQuotient

/-!
# Finite free group-ring quotients for a family of p-adic representations

Let `G` be a compact group and `ρ i : G →* Matrix (n i) (n i) (PadicAlgCl p)` a finite family of
continuous representations. The image of `ℤ_[p][G]` in the product of the matrix algebras, which is
the range of `TauCeti.RepresentationTheory.groupRingPiHom ℤ_[p] ρ`, is a free `ℤ_[p]`-module of
finite rank. Each `ρ i` is conjugate to matrices over a finitely generated `ℤ_[p]`-submodule of
`PadicAlgCl p` (`TauCeti.PadicAlgCl.exists_fg_forall_conj_apply_mem`), so the general criteria for
such families apply. The kernel of the quotient map is described by
`TauCeti.RepresentationTheory.ker_rangeRestrict_groupRingPiHom`.

## Main results

* `TauCeti.RepresentationTheory.finite_range_groupRingPiHom_of_continuous`: the image is a finite
  `ℤ_[p]`-module.
* `TauCeti.RepresentationTheory.free_range_groupRingPiHom_of_continuous`: the image is a free
  `ℤ_[p]`-module.

## Attribution

Adapted from the common quotient construction in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of the community Riemann Hypothesis project
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.RepresentationTheory

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {κ : Type*} [Finite κ] {n : κ → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {ρ : ∀ i, G →* Matrix (n i) (n i) (PadicAlgCl p)}

/-- The joint group-ring image of finitely many continuous matrix representations of a compact
group over `PadicAlgCl p` is a finite `ℤ_[p]`-module. -/
theorem finite_range_groupRingPiHom_of_continuous (hρ : ∀ i, Continuous (ρ i)) :
    Module.Finite ℤ_[p] (groupRingPiHom ℤ_[p] ρ).range :=
  finite_range_groupRingPiHom_of_conj ℤ_[p] fun i ↦
    PadicAlgCl.exists_fg_forall_conj_apply_mem (hρ i)

/-- The joint group-ring image of finitely many continuous matrix representations of a compact
group over `PadicAlgCl p` is a free `ℤ_[p]`-module. -/
theorem free_range_groupRingPiHom_of_continuous (hρ : ∀ i, Continuous (ρ i)) :
    Module.Free ℤ_[p] (groupRingPiHom ℤ_[p] ρ).range := by
  have : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) := .trans_faithfulSMul ℤ_[p] ℚ_[p] _
  exact free_range_groupRingPiHom_of_conj ℤ_[p] fun i ↦
    PadicAlgCl.exists_fg_forall_conj_apply_mem (hρ i)

end TauCeti.RepresentationTheory
