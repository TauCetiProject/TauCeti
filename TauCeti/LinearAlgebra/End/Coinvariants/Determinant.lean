/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.End.Coinvariants
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Endomorphism.FinTwo

/-!
# Determinant-one endomorphisms with free rank-one coinvariants

Over a commutative ring, an endomorphism of a finite free module with free rank-one
coinvariants has determinant zero after subtracting the identity. In free rank two,
a determinant-one endomorphism with such coinvariants has square-zero difference from the
identity.

## Main results

* `Module.End.HasRankOneCoinvariants.det_sub_one_eq_zero`
* `Module.End.HasRankOneCoinvariants.sub_one_sq_eq_zero`
-/

public section

open Module

namespace Module.End

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- For an endomorphism with free rank-one coinvariants on a finite free module over a
commutative ring, subtracting the identity gives determinant zero. -/
theorem HasRankOneCoinvariants.det_sub_one_eq_zero [Module.Free O T]
    [Module.Finite O T] {u : End O T} (h : HasRankOneCoinvariants u) :
    LinearMap.det (u - 1) = 0 := by
  obtain ⟨e⟩ := hasRankOneCoinvariants_iff.mp h
  obtain ⟨x, hx⟩ := (LinearMap.range (u - 1)).mkQ_surjective (e.symm 1)
  have hz := (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.det_smul_mem_range (u - 1) x)
  simpa only [Submodule.Quotient.mk_smul, ← Submodule.mkQ_apply, hx, map_smul,
    e.apply_symm_apply, smul_eq_mul, mul_one, map_zero] using congrArg e hz

/-- On a free rank-two module over a commutative ring, a determinant-one endomorphism
with free rank-one coinvariants has square-zero difference from the identity. -/
theorem HasRankOneCoinvariants.sub_one_sq_eq_zero [Module.Free O T]
    {u : End O T} (h : HasRankOneCoinvariants u) (hrank : finrank O T = 2)
    (hdet : LinearMap.det u = 1) : (u - 1) ^ 2 = 0 := by
  nontriviality T
  have := Module.nontrivial O T
  have : Module.Finite O T := Module.finite_of_finrank_pos (by rw [hrank]; decide)
  exact u.sub_one_sq_eq_zero_of_det_eq_one_of_det_sub_one_eq_zero hrank hdet
    h.det_sub_one_eq_zero

end Module.End
