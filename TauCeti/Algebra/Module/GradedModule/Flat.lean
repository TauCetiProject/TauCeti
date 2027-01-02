/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.Algebra.Module.GradedModule.Quotient

import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Graded pieces of flat graded modules

The graded pieces of a flat graded module are flat, being direct summands. Over a local ring a
finitely generated flat module is free. So if `U` is a homogeneous submodule of a graded module `M`
over a local ring and `M ⧸ U` is flat, then each finitely generated piece of `M` is the direct sum
of the piece of `U` of the same degree and a free module, and the piece of `U` is finitely
generated, without any Noetherian hypothesis.

## Main results

* `TauCeti.InternalGrading.flat_piece`: the pieces of a flat graded module are flat.
* `TauCeti.InternalGrading.finite_submodule_piece_of_flat_quotient`: over a local ring, the pieces
  of a homogeneous submodule with flat quotient are finitely generated if those of the ambient
  module are.
-/

public section

open DirectSum

namespace TauCeti.InternalGrading

variable {ι R M : Type*} [DecidableEq ι]

/-- The graded pieces of a flat graded module are flat. -/
theorem flat_piece [CommSemiring R] [AddCommMonoid M] [Module R M] (G : InternalGrading R M ι)
    [Module.Flat R M] (p : ι) : Module.Flat R (G.piece p) :=
  Module.Flat.directSum_iff.1 (.of_linearEquiv (decomposeLinearEquiv G.piece).symm) p

/-- Let `U` be a homogeneous submodule of a graded module `M` over a local ring such that `M ⧸ U` is
flat. If the degree-`p` piece of `M` is finitely generated, then so is that of `U`. -/
theorem finite_submodule_piece_of_flat_quotient {S : Type*} [CommRing R] [IsLocalRing R] [Ring S]
    [SMul R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (G : InternalGrading R M ι) (U : Submodule S M) (hU : SetLike.IsHomogeneous G.piece U)
    [Module.Flat R (M ⧸ U)] (p : ι) [Module.Finite R (G.piece p)] :
    Module.Finite R ((G.submodule U hU).piece p) := by
  -- The degree-`p` piece of `M ⧸ U` is free, so that of `U` is a direct summand of that of `M`.
  have := (G.quotient U hU).flat_piece p
  have : Module.Free R ((G.quotient U hU).piece p) := Module.free_of_flat_of_isLocalRing
  let f := (U.mkQ.restrictScalars R).restrict fun _ hx ↦ G.mk_mem_quotient_piece U hU (p := p) hx
  obtain ⟨K, hK⟩ := f.isComplemented_ker_of_surjective fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := (G.mem_quotient_piece_iff U hU).1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have := Module.Finite.of_isCompl hK
  -- The piece of `U` and the kernel of `f` have the same image in `M`.
  rw [Module.Finite.iff_fg,
    ← Submodule.fg_map_iff (U.subtype.restrictScalars R) U.injective_subtype]
  suffices ((G.submodule U hU).piece p).map (U.subtype.restrictScalars R) =
      (LinearMap.ker f).map (G.piece p).subtype from
    this ▸ (Module.Finite.iff_fg.1 ‹_›).map _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, (G.mem_submodule_piece U hU).1 hy⟩,
      Subtype.ext ((Submodule.Quotient.mk_eq_zero U).2 y.property), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, (Submodule.Quotient.mk_eq_zero U).1 (congrArg Subtype.val hy)⟩,
      (G.mem_submodule_piece U hU).2 y.property, rfl⟩

end TauCeti.InternalGrading
