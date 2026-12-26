/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Indecomposable
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Plus.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible

/-!
# The spinor glue lattice `Dₙ⁺` is orthogonally indecomposable

For positive `n` divisible by eight, the even unimodular lattice `Dₙ⁺ = Dₙ ∪ (s + Dₙ)` is not the
orthogonal sum of two nonzero sublattices. Beyond rank eight its roots span only the index-two
sublattice `Dₙ`, so indecomposability cannot be read off a spanning family of roots as for `E₈`.
Instead, the simple roots of `Dₙ` are roots of the even positive definite lattice `Dₙ⁺`, hence
orthogonally irreducible; the `Dₙ` Dynkin diagram is connected; and a vector of `Dₙ⁺` orthogonal
to every simple root is orthogonal to `Dₙ`, which spans the rational ambient space, so it is zero
(`LinearMap.BilinForm.isOrthIndecomposable_top_of_connected_of_separating`).

By Eichler's theorem this is what lets isometries of orthogonal sums with a summand `Dₙ⁺`, such as
the rank-24 lattice `D₁₆⁺ ⊕ E₈`, be computed summand by summand.

## Main results

* `TauCeti.IntegralLattice.isOrthIndecomposable_integralForm_checkerboardPlusLattice`: `Dₙ⁺` is
  orthogonally indecomposable for positive `n` divisible by eight.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.1, and
  Chapter 16, §1.
* M. Eichler, *Note zur Theorie der Kristallgitter*, Math. Ann. 125 (1952), 51–55.
-/

public section

namespace TauCeti.IntegralLattice

variable {n : ℕ}

/-- **`Dₙ⁺` is orthogonally indecomposable** for positive `n` divisible by eight: it is not the
orthogonal sum of two nonzero sublattices. -/
theorem isOrthIndecomposable_integralForm_checkerboardPlusLattice (hn : 8 ∣ n) (hn0 : 0 < n) :
    (checkerboardPlusLattice n hn).integralForm.IsOrthIndecomposable ⊤ := by
  have h4 : 4 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have hpos := isPosDef_checkerboardPlusLattice n hn
  -- The simple roots of `Dₙ`, as vectors of `Dₙ⁺`.
  have hmem (i : Fin n) :
      checkerboardSimpleRoot n h4 i ∈ (checkerboardPlusLattice n hn).carrier := by
    rw [checkerboardPlusLattice_carrier, mem_checkerboardPlusCarrier_iff n (hn.even (by decide)),
      checkerboardLattice_carrier]
    exact Or.inl (checkerboardSimpleRoot_mem_checkerboardCarrier h4 i)
  let v (i : Fin n) : checkerboardPlusLattice n hn := ⟨_, hmem i⟩
  have hform (i j : Fin n) :
      (checkerboardPlusLattice n hn).integralForm (v i) (v j) =
        (DynkinType.D n).cartanMatrix i j := by
    have h := (integralForm_cast _ (v i) (v j)).trans <| (congrArg (fun B ↦ B (v i : Fin n → ℚ)
      (v j : Fin n → ℚ)) (checkerboardPlusLattice_form n hn)).trans
        (checkerboardLattice_form_checkerboardSimpleRoot_checkerboardSimpleRoot h4 i j)
    rw [DynkinType.cartanMatrix_D]
    exact_mod_cast h
  have hconn := DynkinType.connected_fromRel_cartanMatrix (DynkinType.valid_D.mpr h4)
  simp only [DynkinType.rank_D, ← hform] at hconn
  refine LinearMap.BilinForm.isOrthIndecomposable_top_of_connected_of_separating
    (checkerboardPlusLattice n hn).isSymm_integralForm.isRefl (fun i ↦ ?_) (fun x hx ↦ ?_) hconn
  · refine hpos.isOrthIrreducible_of_mem_vectorsOfNorm_two (isEven_checkerboardPlusLattice n hn) ?_
    rw [mem_vectorsOfNorm, ← integralNorm_cast, integralNorm_apply, hform,
      (DynkinType.D n).cartanMatrix_apply_same i]
    norm_num
  -- A vector orthogonal to the simple roots is orthogonal to their span `Dₙ`, whose rational span
  -- is the whole ambient space; in particular it is isotropic, hence zero.
  · have hle : checkerboardCarrier n ≤
        (LinearMap.ker ((checkerboardLattice n).form.flip x)).restrictScalars ℤ := by
      rw [← span_range_checkerboardSimpleRoot h4, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h := congrArg (Int.cast : ℤ → ℚ) (hx i)
      rw [integralForm_cast, checkerboardPlusLattice_form, Int.cast_zero] at h
      rw [SetLike.mem_coe, Submodule.restrictScalars_mem, LinearMap.mem_ker,
        LinearMap.BilinForm.flip_apply]
      exact h
    have hspan := Submodule.span_le.mpr fun y (hy : y ∈ checkerboardCarrier n) ↦
      (Submodule.restrictScalars_mem ℤ _ y).mp (hle hy)
    rw [Submodule.IsFullLattice.span_eq_top (A := ℚ) (M := checkerboardCarrier n)] at hspan
    have hxx : (checkerboardPlusLattice n hn).form x x = 0 := by
      simpa using hspan (Submodule.mem_top (x := (x : Fin n → ℚ)))
    by_contra hx0
    exact ((isPosDef_iff _).mp hpos x fun h ↦ hx0 (Subtype.ext h)).ne' hxx

end TauCeti.IntegralLattice
