/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Ideal
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Finiteness of normalised CM lattices

Finiteness up to homothety does not by itself give finiteness of the underlying subgroups of `ℂ`.
The normalisation at the marked point eliminates all but the fourth roots of unity as scaling
factors. This gives a finite set of lattices on which to bound the translated theta values.

The finiteness argument is that of `New.CMLattice.finite_range_latticeModule` in
[lsernau/grh-lean][short-proof], using the correspondence with ideal classes.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/FiniteLattices.lean
-/

public section

namespace PeriodPair

open TauCeti.QuadraticOrder TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields

/-- For `d ≡ 7 mod 8`, there are only finitely many normalised CM lattices whose multiplier
order is the order of discriminant `-d`. This counts actual subgroups of `ℂ`, not homothety
classes or choices of period basis. -/
theorem finite_lattices_isCMLattice_of_leftOrder_eq {d : ℕ} (hd : d % 8 = 7)
    {hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} :
    {Λ : Submodule ℤ ℂ | ∃ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ ∧
      L.lattice = Λ ∧ Λ.leftOrder =
        complexOrder (-d) (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hD}.Finite := by
  have : NeZero d := ⟨by omega⟩
  let C := Pic (numberFieldOrder (-d : ℤ) hD)
  have : Finite C := Finite.of_equiv _ (cmHomothetyClassEquivPic d hD)
  -- Choose one normalised period pair in each ideal class.
  choose D u b hDcm hDclass using
    fun c : C ↦ exists_isCMLattice_isInIdealClass (by omega : d % 4 = 3) c
  let lattices : C × rootsOfUnity 4 ℂ → Submodule ℤ ℂ := fun (c, ζ) ↦ ((ζ : ℂˣ) • D c).lattice
  refine (Set.finite_range lattices).subset ?_
  rintro Λ ⟨L, t, a₁, hL, rfl, horder⟩
  obtain ⟨c, hc⟩ := (exists_isInIdealClass_iff_leftOrder_eq (hn := hD)).mpr horder
  obtain ⟨ζ, hζ⟩ := homothetic_def.mp ((hDclass c).homothetic hc)
  have hζ₄ := (hDcm c).pow_four_eq_one hd hL hζ.symm
  exact ⟨(c, ⟨ζ, (mem_rootsOfUnity' 4 ζ).mpr hζ₄⟩), hζ.symm⟩

/-- For squarefree `d ≡ 7 mod 8`, the set of underlying lattices of normalised CM lattices
is finite. The multiplier order condition is then automatic. -/
theorem finite_lattices_isCMLattice {d : ℕ} (hd : d % 8 = 7) (hs : Squarefree d) :
    {Λ : Submodule ℤ ℂ | ∃ (L : PeriodPair) (t a₁ : ℂ),
      L.IsCMLattice d t a₁ ∧ L.lattice = Λ}.Finite := by
  refine (finite_lattices_isCMLattice_of_leftOrder_eq hd (hD := Or.inr (by omega))).subset ?_
  rintro Λ ⟨L, t, a₁, hL, rfl⟩
  exact ⟨L, t, a₁, hL, rfl, (leftOrder_lattice_eq_complexOrder_iff hs _).mpr
    fun _ hl ↦ hL.isCMPoint.cmOmega_mul_mem hl⟩

end PeriodPair
