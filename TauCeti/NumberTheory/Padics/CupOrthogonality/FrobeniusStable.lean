/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.CupOrthogonality.Roots
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.Eigenspace.Semisimple.Basic
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Tame types from an operator of finite order normalized by a Frobenius

Let `V` be a finite-dimensional vector space over the algebraic closure `PadicAlgCl p` of `ℚ_[p]`,
of dimension `d`, and
let `T` and `F` be endomorphisms of `V` with `T ^ n = 1` for some `n ≠ 0`, `F` injective and
`T * F = F * T ^ (p ^ f)`, `f ≠ 0`. This is the situation of a tame inertial type: `T` is the image
of a tame inertia element and `F` the image of the inverse of a Frobenius element `Φ`, which acts
on tame inertia by `u ↦ u ^ (p ^ f)`, so that `Φ T Φ⁻¹ = T ^ (p ^ f)`.

Then the polynomials over a coefficient ring `O` that kill `T` form a tame type for
`(p, f * d, f * d ^ 2)`
(`TauCeti.Padics.CupOrthogonality.isTameType_aeval_eq_zero_of_mul_eq_mul_pow`).
The operator `T` is semisimple, since `X ^ n - 1` is squarefree in characteristic zero
(`Module.End.isSemisimple_of_pow_eq_one`), so a polynomial kills `T` as soon as it vanishes at the
eigenvalues of `T` (`Module.End.IsSemisimple.aeval_eq_zero_iff`). The map `y ↦ y ^ (p ^ f)`
permutes the eigenvalues, so each eigenvalue `y`, an `n`-th root of unity and hence nonzero, has
`y ^ (p ^ (f * i) - 1) = 1` for some `1 ≤ i ≤ d`
(`Module.End.HasEigenvalue.exists_pow_pow_sub_one_eq_one_of_mul_eq_mul_pow`). There are at most
`d` eigenvalues (`Module.End.ncard_spectrum_le_finrank`), and
`TauCeti.Padics.CupOrthogonality.isTameType_of_roots` concludes.

## Main results

* `TauCeti.Padics.CupOrthogonality.isTameType_aeval_eq_zero_of_mul_eq_mul_pow`: for `T ^ n = 1`
  (`n ≠ 0`), `T * F = F * T ^ (p ^ f)` with `F` injective and `f ≠ 0`, on a space of dimension
  `d` over `PadicAlgCl p`, the predicate `Q ↦ Q(T) = 0` on `O[X]` is a tame type for
  `(p, f * d, f * d ^ 2)`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IV, §2
  (the action of Frobenius on the tame inertia group).
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Module Polynomial

namespace TauCeti.Padics.CupOrthogonality

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
  [Algebra O (PadicAlgCl p)] [IsScalarTower ℤ_[p] O (PadicAlgCl p)]
  {V : Type*} [AddCommGroup V] [Module (PadicAlgCl p) V] [FiniteDimensional (PadicAlgCl p) V]

/-- **Tame types from an operator of finite order normalized by a Frobenius.** Let `V` be a vector
space of dimension `d` over `PadicAlgCl p`, `T` an endomorphism of finite order (`T ^ n = 1`,
`n ≠ 0`), and `F` an injective endomorphism with `T * F = F * T ^ (p ^ f)`, `f ≠ 0` (for
`F = Φ⁻¹` this is `Φ T Φ⁻¹ = T ^ (p ^ f)`). For a coefficient ring `O`, a `ℤ_[p]`-algebra with
`PadicAlgCl p` a compatible `O`-algebra, the predicate on `O[X]` that `Q` kills `T` is a tame type
for `(p, f * d, f * d ^ 2)`. -/
theorem isTameType_aeval_eq_zero_of_mul_eq_mul_pow {T F : End (PadicAlgCl p) V} {n f : ℕ}
    (hn : n ≠ 0) (hT : T ^ n = 1) (hTF : T * F = F * T ^ p ^ f) (hF : Function.Injective F)
    (hf : f ≠ 0) :
    IsTameType p (f * finrank (PadicAlgCl p) V) (f * finrank (PadicAlgCl p) V ^ 2)
      fun Q : O[X] ↦ aeval T (Q.map (algebraMap O (PadicAlgCl p))) = 0 := by
  -- the finite set of eigenvalues of `T`, with at most `d` elements
  have hfin := End.finite_spectrum T
  have hS (y : PadicAlgCl p) : y ∈ hfin.toFinset ↔ T.HasEigenvalue y := by
    rw [Set.Finite.mem_toFinset, End.hasEigenvalue_iff_mem_spectrum]
  refine (isTameType_of_roots (O := O) (r := f * finrank (PadicAlgCl p) V)
    (N := finrank (PadicAlgCl p) V) hfin.toFinset
    ((Set.ncard_eq_toFinset_card _ hfin).symm.trans_le (End.ncard_spectrum_le_finrank T))
    (fun y hy ↦ ?_) fun Q hQ ↦ ?_).mono_right (le_of_eq (by ring))
  · -- `y ^ (p ^ (f * i) - 1) = 1` with `1 ≤ i ≤ d`
    have hy' := (hS y).mp hy
    -- `y` is an `n`-th root of unity, hence nonzero
    have hyn := End.pow_eq_one_of_hasEigenvalue hT hy'
    obtain ⟨i, hi, hyi⟩ := hy'.exists_pow_pow_sub_one_eq_one_of_mul_eq_mul_pow hTF hF
      (ne_zero_pow hn (hyn ▸ one_ne_zero))
    rw [Finset.mem_Icc] at hi
    exact ⟨f * i, Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero hf) hi.1,
      Nat.mul_le_mul_left f hi.2⟩, by rwa [pow_mul]⟩
  -- `T` is semisimple, so it is killed by every polynomial vanishing at its eigenvalues
  refine (End.isSemisimple_of_pow_eq_one (Nat.cast_ne_zero.mpr hn) hT).aeval_eq_zero_iff.mpr
    fun μ hμ ↦ ?_
  rw [IsRoot, eval_map_algebraMap]
  exact hQ μ ((hS μ).mpr hμ)

end TauCeti.Padics.CupOrthogonality
