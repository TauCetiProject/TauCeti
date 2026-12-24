/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Splitting
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Multiple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Simple
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Tensor
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Frobenius
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Matrix.Frobenius
import TauCeti.RingTheory.PowerSeries.ResidueField

/-!
# Equal-characteristic isocrystals

This file specializes results on finite isocrystals to `k((X))`, with Frobenius fixing `X` and
raising each coefficient to `p^f`.

Every epimorphism of finite isocrystals over `k((X))` has a Frobenius-equivariant
section when `k` is algebraically closed and `f > 0`. The identity on the target is fixed by
Frobenius conjugation. Surjectivity of the Lang map on linear maps into the
kernel gives a fixed lift of this identity, hence an equivariant section.

For perfect `k`, the standard block `D(s, r)` with `π = X` and `r > 0` is simple exactly when `s`
and `r` are coprime: the `X`-adic valuation supplies the hypotheses of
`TauCeti.FiniteIsocrystal.simple_standardBlock_iff`.

For algebraically closed `k`, `f > 0` and `π` fixed by Frobenius, the block `D(g s, g r)` is the
direct sum of `g` copies of `D(s, r)`. The input of
`TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix` is an invertible matrix `B` over `k((X))`
with `B (m + 1) j = σ ^ r (B m j)`, indices modulo `g`. Lang's theorem over `k⟦X⟧`
(`PowerSeries.exists_isUnit_mul_map_iterateFrobenius_eq`), applied to the matrix of the cyclic
permutation, gives such a `B` with entries in `k⟦X⟧`. In particular, with `q = s / r`, the block
`D(s, r)` is the direct sum of `r / q.den` copies of `D(q.num, q.den)`, whose parameters are
coprime (`Rat.reduced`): for `π = X` this is a simple block. Combined with the tensor products
of standard blocks (`TauCeti.FiniteIsocrystal.standardBlockTensorIso`), this gives the tensor
product of the blocks `D_a = D(a.num, a.den)` and `D_b` of slopes `a` and `b` as the direct sum of
`a.den * b.den / (a + b).den` copies of `D_(a + b)`.

For algebraically closed `k`, `f > 0` and `π = X`, every finite isocrystal is the direct sum of the
blocks `D(q.num, q.den)` over the elements `q` of exactly one finite multiset of rational numbers.
This is the Dieudonné–Manin classification of
`TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic` for the complete discrete valuation
ring `k⟦X⟧`.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockPiIso`: the isomorphism from `g` copies of `D(s, r)` to
  `D(g s, g r)`.
* `TauCeti.FiniteIsocrystal.standardBlockReducedPiIso`: the isomorphism from `r / q.den` copies of
  `D(q.num, q.den)` to `D(s, r)`, for `q = s / r`.
* `TauCeti.FiniteIsocrystal.standardBlockTensorReducedIso`: the isomorphism from
  `a.den * b.den / (a + b).den` copies of `D_(a + b)` to `D_a ⊗ D_b`.

## Main results

* `TauCeti.FiniteIsocrystal.isSplitEpi_of_epi`: epimorphisms split for algebraically closed `k`
  and `f > 0`.
* `TauCeti.FiniteIsocrystal.splittingOfShortExact`: short exact sequences split under the same
  hypotheses.
* `TauCeti.FiniteIsocrystal.existsUnique_nonempty_iso_standardBlockSum_of_coefficientFrobenius`: the
  Dieudonné–Manin classification over `k((X))`.
* `TauCeti.FiniteIsocrystal.simple_standardBlock_iff_of_coefficientFrobenius`: for perfect `k`,
  `D(s, r)` with `r > 0` is simple iff `s` and `r` are coprime.
-/

public section

open CategoryTheory Function
open scoped LaurentSeries MonoidalCategory PowerSeries

universe u

namespace TauCeti.FiniteIsocrystal

variable {k E : Type*} [Field k] [CommRing E] [Algebra E k⸨X⸩]
  {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {f : ℕ}
  {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩} {D D' : FiniteIsocrystal σ}

/-- Every epimorphism of equal-characteristic finite isocrystals over an algebraically
closed residue field splits when Frobenius fixes `X` and raises each coefficient to
`p^f` for `f > 0`. In particular, every short exact sequence of such isocrystals splits. -/
theorem isSplitEpi_of_epi (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (g : D ⟶ D') [Epi g] : IsSplitEpi g := by
  apply isSplitEpi_of_surjective_sum_mul_iterate _ g
  intro s a ha
  simpa only [hσ] using
    LaurentSeries.surjective_sum_mul_coefficientFrobenius (p := p) hf a ha

/-- A short exact sequence of finite isocrystals over an algebraically closed residue field
splits for positive coefficient Frobenius. -/
noncomputable def splittingOfShortExact
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    (hf : 0 < f) (S : ShortComplex (FiniteIsocrystal σ)) (hS : S.ShortExact) : S.Splitting :=
  splittingOfShortExactOfSurjectiveSumMulIterate (fun s a ha => by
    simpa only [hσ] using
      LaurentSeries.surjective_sum_mul_coefficientFrobenius (p := p) hf a ha) S hS

/-! ### The Dieudonné–Manin classification -/

/-- **The Dieudonné–Manin classification of finite isocrystals over `k((X))`.** Let `k` be
algebraically closed of characteristic `p`, and let `σ` be the `p ^ f`-power Frobenius on
coefficients, with `f > 0`. Every finite isocrystal over `σ` is the direct sum of the standard
blocks `D(q.num, q.den)`, with respect to `X`, over the elements `q` of exactly one finite multiset
of rational numbers. -/
theorem existsUnique_nonempty_iso_standardBlockSum_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f) (hf : 0 < f)
    {hX : (HahnSeries.single 1 1 : k⸨X⸩) ≠ 0} (D : FiniteIsocrystal σ) :
    ∃! S : Multiset ℚ, Nonempty (D ≅ standardBlockSum σ hX S) := by
  have hσx (x : k⟦X⟧) : σ (algebraMap k⟦X⟧ k⸨X⸩ x) =
      algebraMap k⟦X⟧ k⸨X⸩ (PowerSeries.map (iterateFrobenius k p f) x) := by
    rw [← LaurentSeries.coefficientFrobenius_algebraMap, ← hσ, AlgEquiv.coe_toRingEquiv]
  have hϖ : algebraMap k⟦X⟧ k⸨X⸩ PowerSeries.X = HahnSeries.single 1 1 := by
    rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
  simpa only [hϖ] using existsUnique_nonempty_iso_standardBlockSum hσx hf.ne'
    (PowerSeries.residue_map_iterateFrobenius p f) PowerSeries.irreducible_X (PowerSeries.map_X _)
    (hϖL := hϖ ▸ hX) D

/-! ### Simplicity of the standard blocks -/

section Simple

variable {k : Type u} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p] {f : ℕ}
  {E : Type*} [CommRing E] [Algebra E k⸨X⸩] {σ : k⸨X⸩ ≃ₐ[E] k⸨X⸩}

/-- **Simplicity of the equal-characteristic standard blocks.** Over `k((X))`, with `σ` the
coefficient `p ^ f`-Frobenius and `π = X`, the standard block `D(s, r)` with `r > 0` is simple
exactly when `s` and `r` are coprime. -/
theorem simple_standardBlock_iff_of_coefficientFrobenius
    (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f)
    {hX : (HahnSeries.single 1 1 : k⸨X⸩) ≠ 0} {s : ℤ} {r : ℕ} [NeZero r] :
    Simple (standardBlock σ hX s r) ↔ s.natAbs.Coprime r := by
  have hσx (x : k⸨X⸩) : σ x = LaurentSeries.coefficientFrobenius p f x := by
    rw [← hσ, AlgEquiv.coe_toRingEquiv]
  refine simple_standardBlock_iff (v := Valued.v) (fun x => ?_)
    LaurentSeries.isUniformizer_single_one ?_
  · rw [hσx, LaurentSeries.valuation_coefficientFrobenius]
  · rw [hσx, LaurentSeries.coefficientFrobenius_single, one_pow]

end Simple

/-! ### The block `D(g s, g r)` as `g` copies of `D(s, r)` -/

section Multiple

variable (hσ : σ.toRingEquiv = LaurentSeries.coefficientFrobenius p f) (hf : 0 < f)

include hσ hf in
/-- Lang's theorem over `k⟦X⟧` for the cyclic permutation: there is an invertible matrix `B` over
`k((X))` with `B (m + 1) j = σ ^ r (B m j)`, indices modulo `g`. -/
private theorem exists_isUnit_apply_finRotate_eq (g r : ℕ) [NeZero r] :
    ∃ B : Matrix (Fin g) (Fin g) k⸨X⸩, IsUnit B ∧
      ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j) := by
  have hA : IsUnit ((finRotate g).symm.toPEquiv.toMatrix : Matrix (Fin g) (Fin g) k⟦X⟧) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_permutation]
    exact (Units.isUnit _).map (Int.castRingHom _)
  obtain ⟨B, hB, hAB⟩ := PowerSeries.exists_isUnit_mul_map_iterateFrobenius_eq (p := p)
    (Nat.mul_ne_zero hf.ne' (NeZero.ne r)) hA
  rw [PEquiv.toMatrix_toPEquiv_mul] at hAB
  have hσx : ⇑σ = ⇑(LaurentSeries.coefficientFrobenius p f) := by
    rw [← hσ, AlgEquiv.coe_toRingEquiv]
  refine ⟨B.map (HahnSeries.ofPowerSeries ℤ k),
    hB.map (HahnSeries.ofPowerSeries ℤ k).mapMatrix, fun m j => ?_⟩
  have h := congrFun (congrFun hAB (finRotate g m)) j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, id, Matrix.map_apply] at h
  rw [Matrix.map_apply, Matrix.map_apply, ← h, AlgEquiv.coe_pow, hσx,
    LaurentSeries.coefficientFrobenius_iterate, LaurentSeries.coefficientFrobenius_coe]

/-- **`D(g s, g r)` is `g` copies of `D(s, r)`.** Over `k((X))` with `k` algebraically closed,
let `σ` raise each coefficient to `p ^ f` for `f > 0` and fix `π ≠ 0`. Then for `r > 0` the
block `D(g s, g r)` is the direct sum of `g` copies of `D(s, r)`. -/
noncomputable def standardBlockPiIso {π : k⸨X⸩} (hπ : π ≠ 0) (hσπ : σ π = π) (s : ℤ)
    (g r : ℕ) [NeZero r] :
    pi (fun _ : Fin g => standardBlock σ hπ s r) ≅ standardBlock σ hπ (g * s) (g * r) :=
  standardBlockPiIsoOfMatrix hσπ _ (exists_isUnit_apply_finRotate_eq hσ hf g r).choose_spec.1
    (exists_isUnit_apply_finRotate_eq hσ hf g r).choose_spec.2

/-- **Reduction to a block with coprime parameters.** Over `k((X))` with `k` algebraically
closed, let `σ` raise each coefficient to `p ^ f` for `f > 0` and fix `π ≠ 0`. For `r > 0` and
`q = s / r`, the block `D(s, r)` is the direct sum of `r / q.den` copies of `D(q.num, q.den)`,
whose parameters are coprime (`Rat.reduced`). For `π = X` this block is simple
(`simple_standardBlock_iff_of_coefficientFrobenius`). -/
noncomputable def standardBlockReducedPiIso {π : k⸨X⸩} (hπ : π ≠ 0) (hσπ : σ π = π) (s : ℤ)
    (r : ℕ) [NeZero r] :
    pi (fun _ : Fin (r / ((s : ℚ) / r).den) =>
        standardBlock σ hπ ((s : ℚ) / r).num ((s : ℚ) / r).den) ≅
      standardBlock σ hπ s r :=
  haveI : NeZero ((s : ℚ) / r).den := ⟨Rat.den_ne_zero _⟩
  -- `r / q.den * q.num = s` and `r / q.den * q.den = r`.
  standardBlockPiIso hσ hf hπ hσπ _ _ _ ≪≫ eqToIso (by
    rw [Rat.natCast_div_den_mul_num s (NeZero.ne r), Nat.div_mul_cancel
      ((Rat.den_dvd_iff_exists_eq_intCast_div (NeZero.ne r)).2 ⟨s, rfl⟩)])

/-- **Tensor products of standard blocks with coprime parameters.** Over `k((X))` with `k`
algebraically closed, let `σ` raise each coefficient to `p ^ f` for `f > 0` and fix `π ≠ 0`. For a
rational `a`, write `D_a = D(a.num, a.den)`, the block of slope `a` with coprime parameters; for
`π = X` these blocks are simple (`simple_standardBlock_iff_of_coefficientFrobenius`). Then
`D_a ⊗ D_b` is the direct sum of `a.den * b.den / (a + b).den` copies of `D_(a + b)`. -/
noncomputable def standardBlockTensorReducedIso {π : k⸨X⸩} (hπ : π ≠ 0) (hσπ : σ π = π)
    (a b : ℚ) :
    pi (fun _ : Fin (a.den * b.den / (a + b).den) =>
        standardBlock σ hπ (a + b).num (a + b).den) ≅
      standardBlock σ hπ a.num a.den ⊗ standardBlock σ hπ b.num b.den :=
  haveI : NeZero a.den := ⟨a.den_ne_zero⟩
  haveI : NeZero b.den := ⟨b.den_ne_zero⟩
  haveI : NeZero (a.den.lcm b.den) := ⟨Nat.lcm_ne_zero a.den_ne_zero b.den_ne_zero⟩
  -- The summand `D(t, lcm)` of `standardBlockTensorIso` has slope `t / lcm = a + b`.
  have hslope : (((a.num * (a.den.lcm b.den / a.den : ℕ) +
      b.num * (a.den.lcm b.den / b.den : ℕ) : ℤ) : ℚ) / (a.den.lcm b.den : ℕ)) = a + b := by
    rw [Int.cast_add, add_div,
      Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_left _ _) (NeZero.ne _),
      Rat.intCast_num_mul_div_den_div (Nat.dvd_lcm_right _ _) (NeZero.ne _)]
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
    Limits.biproduct.mapIso (fun _ => biproductIsoPi _ ≪≫ eqToIso (by rw [hslope]) ≪≫
      standardBlockReducedPiIso hσ hf hπ hσπ _ _) ≪≫
    biproductIsoPi _ ≪≫ standardBlockTensorIso hπ hσπ a.num b.num a.den b.den

end Multiple

end TauCeti.FiniteIsocrystal
