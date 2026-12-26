/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization

/-!
# Krull dimension of projective space over a field

If a vector space `M` over `k` has dimension `n + 1`, the projective spectrum of its symmetric
algebra has Krull dimension `n`.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.SymmetricAlgebra

/-- If `M` has dimension `n + 1` over `k`, then `Proj (Sym M)` has Krull dimension at most `n`. -/
theorem topologicalKrullDim_proj_le_of_finrank_eq_succ {k M : Type u} [Field k]
    [AddCommMonoid M] [Module k M] {n : ℕ} (h : Module.finrank k M = n + 1) :
    topologicalKrullDim (Proj (homogeneousSubmodule k M)) ≤ (n : ℕ) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ h
  apply (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
  simpa only [h, Nat.cast_add, Nat.cast_one]
    using topologicalKrullDim_proj_add_one_le_finrank (M := M) k

/-- If `M` has dimension `n + 1` over `k`, then `Proj (Sym M)` has Krull dimension `n`. -/
theorem topologicalKrullDim_proj_eq_of_finrank_eq_succ {k M : Type u} [Field k]
    [AddCommMonoid M] [Module k M] {n : ℕ} (h : Module.finrank k M = n + 1) :
    topologicalKrullDim (Proj (homogeneousSubmodule k M)) = (n : WithBot ℕ∞) := by
  classical
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k M := Module.finite_of_finrank_eq_succ h
  refine le_antisymm (topologicalKrullDim_proj_le_of_finrank_eq_succ h) ?_
  let b := Module.finBasisOfFinrankEq k M h
  let f := _root_.SymmetricAlgebra.ι k M (b 0)
  let e := b.symmetricAlgebraAwayEquiv 0
  let j := Proj.awayι _ f (ι_mem_homogeneousSubmodule k M (b 0)) one_pos
  have hj := j.isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [AlgebraicGeometry.topologicalKrullDim_Spec, e.toRingEquiv.ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite] at hj
  have hcard : Nat.card {j : Fin (n + 1) // j ≠ (0 : Fin (n + 1))} = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun j : Fin (n + 1) ↦ j = 0),
      Fintype.card_subtype_eq]
    simp
  simpa [hcard] using hj

end TauCeti.SymmetricAlgebra
