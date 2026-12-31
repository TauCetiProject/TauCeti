/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import TauCeti.Algebra.Lie.Subalgebra.Complement
import TauCeti.Algebra.Lie.Hom
import TauCeti.Algebra.Lie.Solvable.Basic

/-!
# Solvability of the sum of a subalgebra and an abelian subspace normalizing it

If an abelian subspace `𝔞` of a Lie algebra normalizes a solvable Lie subalgebra `𝔫`, the Lie
subalgebra `𝔞 + 𝔫` (`LieSubalgebra.supOfLieMem`) is solvable: its derived algebra is contained in
`𝔫`.

## Main results

* `LieSubalgebra.isSolvable_supOfLieMem_of_isSolvable`: `𝔞 + 𝔫` is solvable when `𝔫` is.
-/

public section

open LieAlgebra

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {𝔞 : Submodule R L}
  {𝔫 : LieSubalgebra R L} (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (h : ∀ x ∈ 𝔞, ∀ y ∈ 𝔫, ⁅x, y⁆ ∈ 𝔫)

/-- The sum of a solvable Lie subalgebra and an abelian subspace normalizing it is solvable. -/
theorem isSolvable_supOfLieMem_of_isSolvable [IsSolvable 𝔫] :
    IsSolvable (supOfLieMem 𝔞 𝔫 hab h) := by
  set 𝔰 := supOfLieMem 𝔞 𝔫 hab h
  have hD : ∀ x ∈ derivedSeries R 𝔰 1, (x : L) ∈ 𝔫 := by
    have := derivedSeries_one_le_ker (R := R) (L := 𝔰)
      (𝔫.toSubmodule.mkQ.comp 𝔰.toSubmodule.subtype)
      fun x y ↦ (Submodule.Quotient.mk_eq_zero _).2
        (lie_mem_of_mem_supOfLieMem hab h x.property y.property)
    exact fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).1 (this hx)
  let f : derivedSeries R 𝔰 1 →ₗ⁅R⁆ 𝔫 :=
    𝔰.incl.restrict (S := derivedSeries R 𝔰 1) (T := 𝔫) hD
  have hfx (x : derivedSeries R 𝔰 1) : (f x : L) = ((x : 𝔰) : L) :=
    (LieHom.coe_restrict_apply (S := derivedSeries R 𝔰 1) (T := 𝔫) 𝔰.incl hD x).trans
      (congrFun 𝔰.coe_incl _)
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext (by rw [← hfx, hxy, hfx]))
  have := hf.lieAlgebra_isSolvable
  obtain ⟨k, hk⟩ := IsSolvable.solvable R (derivedSeries R 𝔰 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  exact IsSolvable.mk (R := R) (k := k + 1) (by rwa [derivedSeries_def, derivedSeriesOfIdeal_add])

end LieSubalgebra
