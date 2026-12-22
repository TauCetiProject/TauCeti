/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Multiple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Tensor
import TauCeti.Data.Rat.NumDenDvd

/-!
# Standard blocks and their tensor products in terms of blocks with coprime parameters

Let `L` be a field with an automorphism `σ : L ≃ₐ[E] L` fixing a nonzero `π ∈ L`. For a rational
number `q`, write `D_q = D(q.num, q.den)` for the standard block of slope `q` with coprime
parameters. This file decomposes `D(s, r)` into copies of `D_(s / r)`, and `D_a ⊗ D_b` into copies
of `D_(a + b)`.

Both decompositions need one input on the pair `(L, σ)`: an invertible `g × g` matrix `B` over `L`
with `B (m + 1) j = σ ^ r (B m j)`, indices `m` taken modulo `g`, for the number `g` and the
denominator `r` that occur (see `TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix`). Such a
matrix is known for two coefficient fields, where these isomorphisms are used:

* `k((X))` with `k` algebraically closed, by Lang's theorem
  (`TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic`);
* the completion of the maximal unramified extension of a nonarchimedean local field, by the
  Vandermonde matrix of the conjugates of a root of unity
  (`TauCeti.Algebra.Category.FiniteIsocrystal.MaxUnramifiedCompletion`).

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockReducedPiIsoOfMatrix`: the isomorphism from `r / q.den`
  copies of `D_q` to `D(s, r)`, for `q = s / r`.
* `TauCeti.FiniteIsocrystal.standardBlockTensorReducedIsoOfMatrix`: the isomorphism from
  `a.den * b.den / (a + b).den` copies of `D_(a + b)` to `D_a ⊗ D_b`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), §4.1.
-/

public section

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0}

/-- **Reduction to a block with coprime parameters.** Let `σ` fix `π ≠ 0`, let `r > 0` and
`q = s / r`. Given an invertible matrix `B` of size `r / q.den` with
`B (m + 1) j = σ ^ q.den (B m j)`, indices `m` taken modulo `r / q.den`, the block `D(s, r)` is the
direct sum of `r / q.den` copies of `D(q.num, q.den)`, whose parameters are coprime
(`Rat.reduced`). -/
noncomputable def standardBlockReducedPiIsoOfMatrix (hσπ : σ π = π) {s : ℤ} {r : ℕ} [NeZero r]
    (B : Matrix (Fin (r / ((s : ℚ) / r).den)) (Fin (r / ((s : ℚ) / r).den)) L) (hB : IsUnit B)
    (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ ((s : ℚ) / r).den) (B m j)) :
    pi (fun _ : Fin (r / ((s : ℚ) / r).den) =>
        standardBlock σ hπ ((s : ℚ) / r).num ((s : ℚ) / r).den) ≅
      standardBlock σ hπ s r :=
  haveI : NeZero ((s : ℚ) / r).den := ⟨Rat.den_ne_zero _⟩
  -- `r / q.den * q.num = s` and `r / q.den * q.den = r`.
  standardBlockPiIsoOfMatrix hσπ B hB hBσ ≪≫ eqToIso (by
    rw [Rat.natCast_div_den_mul_num s (NeZero.ne r), Nat.div_mul_cancel
      ((Rat.den_dvd_iff_exists_eq_intCast_div (NeZero.ne r)).2 ⟨s, rfl⟩)])

/-- **Tensor products of standard blocks with coprime parameters.** Let `σ` fix `π ≠ 0`, and for a
rational `a` write `D_a = D(a.num, a.den)`, the block of slope `a` with coprime parameters. Given an
invertible matrix `B` of size `g = lcm(a.den, b.den) / (a + b).den` with
`B (m + 1) j = σ ^ (a + b).den (B m j)`, indices `m` taken modulo `g`, the tensor product
`D_a ⊗ D_b` is the direct sum of `a.den * b.den / (a + b).den` copies of `D_(a + b)`. -/
noncomputable def standardBlockTensorReducedIsoOfMatrix (hσπ : σ π = π) {a b : ℚ}
    (B : Matrix (Fin (a.den.lcm b.den / (a + b).den)) (Fin (a.den.lcm b.den / (a + b).den)) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate _ m) j = (σ ^ (a + b).den) (B m j)) :
    pi (fun _ : Fin (a.den * b.den / (a + b).den) =>
        standardBlock σ hπ (a + b).num (a + b).den) ≅
      standardBlock σ hπ a.num a.den ⊗ standardBlock σ hπ b.num b.den :=
  haveI : NeZero a.den := ⟨a.den_ne_zero⟩
  haveI : NeZero b.den := ⟨b.den_ne_zero⟩
  haveI : NeZero (a + b).den := ⟨(a + b).den_ne_zero⟩
  have hlcm : a.den.lcm b.den ≠ 0 := Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero
  -- The summand `D(t, lcm)` of `standardBlockTensorIso` has slope `t / lcm = a + b`.
  have hslope : (((a.num * (a.den.lcm b.den / a.den : ℕ) +
      b.num * (a.den.lcm b.den / b.den : ℕ) : ℤ) : ℚ) / (a.den.lcm b.den : ℕ)) = a + b := by
    rw [Int.cast_add, add_div,
      Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_left _ _) hlcm,
      Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_right _ _) hlcm]
  have hnum : ((a.den.lcm b.den / (a + b).den : ℕ) : ℤ) * (a + b).num =
      a.num * (a.den.lcm b.den / a.den : ℕ) + b.num * (a.den.lcm b.den / b.den : ℕ) := by
    have h := Rat.natCast_div_den_mul_num (a.num * (a.den.lcm b.den / a.den : ℕ) +
      b.num * (a.den.lcm b.den / b.den : ℕ)) hlcm
    rwa [hslope] at h
  -- `a.den * b.den / (a + b).den = gcd * (lcm / (a + b).den)`; regroup the summands into `gcd`
  -- groups of `lcm / (a + b).den`, and each group is `D(t, lcm)`.
  eqToIso (by
      rw [← Nat.gcd_mul_lcm a.den b.den, Nat.mul_div_assoc _ (Rat.add_den_dvd_lcm a b)]) ≪≫
    (biproductIsoPi _).symm ≪≫
    Limits.biproduct.whiskerEquiv (finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm)
      (fun _ => Iso.refl _) ≪≫
    (Limits.biproductBiproductIso (fun _ : Fin (a.den.gcd b.den) =>
      Fin (a.den.lcm b.den / (a + b).den))
      (fun _ _ => standardBlock σ hπ (a + b).num (a + b).den)).symm ≪≫
    Limits.biproduct.mapIso (fun _ => biproductIsoPi _ ≪≫
      standardBlockPiIsoOfMatrix hσπ B hB hBσ ≪≫
      eqToIso (by rw [hnum, Nat.div_mul_cancel (Rat.add_den_dvd_lcm a b)])) ≪≫
    biproductIsoPi _ ≪≫ standardBlockTensorIso hπ hσπ a.num b.num a.den b.den

end TauCeti.FiniteIsocrystal
