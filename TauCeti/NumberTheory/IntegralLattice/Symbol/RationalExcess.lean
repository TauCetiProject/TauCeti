/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.NumberTheory.IntegralLattice.Symbol.Genus
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Excess
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.BilinearForm.ValuationRing
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.QuadraticForm.Global.OddityFormula
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# The excess of a `p`-adic symbol is the excess of the rational form

At an odd prime `p`, the Conway–Sloane `p`-excess of a lattice `L_p` over `ℤ_p` can be computed
in two ways. From the `p`-adic symbol of a Jordan splitting `L_p = ⊕ᵢ Lᵢ`, it is
`∑ᵢ (nᵢ (pⁱ - 1) + 4 kᵢ)` modulo eight, where `nᵢ` is the rank of `Lᵢ` and `kᵢ = 1` exactly
when `i` is odd and the sign of `Lᵢ` is negative (`TauCeti.OddPadicSymbol.excess`). From a
diagonalization `⟨a₁, …, aₙ⟩` of the quadratic space `ℚ_p ⊗[ℤ_p] L_p`, it is
`∑ⱼ e_p(aⱼ)`, the sum of the excesses of the rank-one forms `⟨aⱼ⟩` (`TauCeti.padicExcess`),
which does not depend on the diagonalization (`TauCeti.sum_padicExcess_eq_of_equivalent`).

This file proves that the two agree
(`LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_excess_eq_sum_padicExcess`). Each
constituent `Lᵢ = pⁱ Cᵢ` has a unimodular rescaling `Cᵢ`, which has an orthogonal basis over
`ℤ_p` with unit self-pairings `uᵢⱼ`; together these give a diagonalization of
`ℚ_p ⊗[ℤ_p] L_p` by the `pⁱ uᵢⱼ`. The excess of `pⁱ uᵢⱼ` is `pⁱ - 1` plus four when `i` is odd
and `uᵢⱼ` is not a square, and the number of nonsquare `uᵢⱼ` for a fixed `i` is odd exactly when
their product, the determinant of `Cᵢ`, is not a square, that is when the sign of `Lᵢ` is
negative.

For an integral lattice `L` this identifies `TauCeti.IntegralLattice.oddPadicExcess L p` with the
excess of any diagonalization of the completed rational form `ℚ_p ⊗[ℚ] V`
(`TauCeti.IntegralLattice.oddPadicExcess_eq_sum_padicExcess`), and in particular of the image of
a diagonalization of the rational form `B` of `L` over `ℚ`. With the oddity formula for diagonal
rational forms (`TauCeti.sum_padicTwoOddity_eq_sum_sign_add_sum_sum_padicExcess`) this gives
the oddity formula with the lattice's own odd-prime excesses
(`TauCeti.IntegralLattice.sum_padicTwoOddity_eq_sum_sign_add_sum_oddPadicExcess`): for an
orthogonal basis `vⱼ` of `V`, with `aⱼ = B(vⱼ, vⱼ)`,

`∑ⱼ o(aⱼ) ≡ ∑ⱼ sign(aⱼ) + ∑_{p ∣ det L odd} oddPadicExcess L p  (mod 8)`.

For example, `⟨3⟩` has `3`-excess `2` both ways: its symbol is `3^{+1}`, of excess
`1 · (3 - 1)`, and `e_3(3) = 3 - 1`.

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_excess_eq_sum_padicExcess`: at an odd
  prime, the excess of the symbol of a Jordan splitting of a symmetric form over `ℤ_p` is the
  excess of any diagonalization of its base change to `ℚ_p`.
* `TauCeti.IntegralLattice.oddPadicExcess_eq_sum_padicExcess`: the excess of a lattice at an
  odd prime is the excess of any diagonalization of its completed rational form.
* `TauCeti.IntegralLattice.completedRationalForm_equivalent_weightedSumSquares_of_iIsOrtho`: an
  orthogonal basis of `V` diagonalizes `ℚ_p ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.oddPadicExcess_eq_sum_padicExcess_of_iIsOrtho`: the excess of a
  lattice at an odd prime is the sum of the `p`-excesses of the self-pairings of an orthogonal
  basis of `V`.
* `TauCeti.IntegralLattice.sum_padicTwoOddity_eq_sum_sign_add_sum_oddPadicExcess`: the oddity
  formula for an orthogonal basis of the rational form of a lattice, with the
  odd-prime terms given by the lattice's own excesses.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §5 and
  §7 (the `p`-excess, from a diagonalization and from the `p`-adic symbol).
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:1 (diagonalization over `ℤ_p`, `p` odd).
-/

public section

open Module
open scoped TensorProduct

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open TauCeti

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] {B : BilinForm ℤ_[p] M}
  {N : ℕ → Submodule ℤ_[p] M}

/-- The constituent of scale `pⁱ` of a Jordan splitting contributes `∑ⱼ e_p(pⁱ uⱼ)` to the excess
of its symbol, where the units `uⱼ` are the self-pairings of an orthogonal basis of its unimodular
rescaling. -/
private theorem IsJordanSplitting.excessAt_eq_sum_padicExcess (hp : p ≠ 2)
    (h : B.IsJordanSplitting (p : ℤ_[p]) N) {i n : ℕ} {e : Basis (Fin n) ℤ_[p] (N i)}
    (he : (h.constituentForm i).iIsOrtho e) {u : Fin n → ℤ_[p]ˣ}
    (hu : ∀ j, (u j : ℤ_[p]) = h.constituentForm i (e j) (e j)) {a : Fin n → ℚ_[p]ˣ}
    (ha : ∀ j, (a j : ℚ_[p]) = (p : ℚ_[p]) ^ i * (u j : ℤ_[p])) :
    h.oddPadicSymbol.excessAt p i = ∑ j, padicExcess p (a j) := by
  classical
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [fun j ↦ padicExcess_of_eq_pow_mul hp i (ha j)]
  rw [OddPadicSymbol.excessAt_def, IsJordanSplitting.oddPadicSymbol_ranks,
    IsJordanSplitting.ranks_apply, finrank_eq_card_basis e, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  -- The sign is negative exactly when the product of the `uⱼ`, the determinant of the unimodular
  -- rescaling in the basis `e`, is not a square.
  have hsign : h.oddPadicSymbol.sign i = true ↔ ¬IsSquare (∏ j, (u j : ℤ_[p])) := by
    rw [IsJordanSplitting.oddPadicSymbol_sign_eq_true_iff,
      h.isSquareUnitDet_iff (mem_nonZeroDivisors_of_ne_zero hp0)
        (h.pow_smul_constituentForm i) e, he.det_toMatrix]
    simp only [hu]
  by_cases hi : Odd i
  · -- The number of nonsquare `uⱼ` is odd exactly when their product is not a square.
    simp only [hi, true_and, hsign, HenselianLocalRing.isSquare_prod_iff (PadicInt.isUnit_two hp)
      fun j _ ↦ (u j).isUnit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    have h8 : (8 : ZMod 8) = 0 := rfl
    rcases Nat.even_or_odd' (Finset.univ.filter fun j ↦ ¬IsSquare (u j : ℤ_[p])).card with
      ⟨k, hk | hk⟩ <;> simp only [hk, Nat.even_add_one, even_two_mul, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] <;>
      linear_combination (-(k : ZMod 8)) * h8
  · simp [hi]

/-- At an odd prime, orthogonal bases of the unimodular rescalings of the constituents of a
Jordan splitting exist, and together they form an orthogonal basis of the whole module. -/
private theorem IsJordanSplitting.exists_iIsOrtho_collectedBasis (hp : p ≠ 2)
    (h : B.IsJordanSplitting (p : ℤ_[p]) N) (hB : B.IsSymm) :
    ∃ e : ∀ i, Basis (Fin (finrank ℤ_[p] (N i))) ℤ_[p] (N i),
      (∀ i, (h.constituentForm i).iIsOrtho (e i)) ∧
        B.iIsOrtho (h.isInternal.collectedBasis e) := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hex (i : ℕ) : ∃ e : Basis (Fin (finrank ℤ_[p] (N i))) ℤ_[p] (N i),
      (h.constituentForm i).iIsOrtho e := by
    have := h.free i
    have := h.finite i
    have hC : (h.constituentForm i).IsSymm :=
      (IsSMulRegular.of_ne_zero (pow_ne_zero i hp0)).isSymm_smul_iff.mp
        ((h.pow_smul_constituentForm i).symm ▸ hB.restrict (N i))
    exact hC.exists_orthogonal_basis_of_isUnit_two (PadicInt.isUnit_two hp)
  choose e he using hex
  refine ⟨e, he, iIsOrtho_def.mpr fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ ?_⟩
  rw [h.isInternal.collectedBasis_coe e]
  by_cases hii : i = i'
  · subst hii
    have hjj : j ≠ j' := fun hjj ↦ hne (by rw [hjj])
    have hval := LinearMap.congr_fun₂ (h.pow_smul_constituentForm i) (e i j) (e i j')
    rw [LinearMap.smul_apply, LinearMap.smul_apply, he i hjj, smul_zero, restrict_apply] at hval
    exact hval.symm
  · exact h.apply_eq_zero i i' hii _ (e i j).prop _ (e i' j').prop

/-- **The excess of a `p`-adic symbol is the excess of the rational form.** At an odd prime `p`,
let `N` be a Jordan splitting of a symmetric bilinear form `B` over `ℤ_p`, and let `⟨w i⟩` be a
diagonalization of the base change of `B` to `ℚ_p`. Then the excess of the `p`-adic symbol of
`N` is the sum of the `p`-excesses of the `w i`. -/
theorem IsJordanSplitting.oddPadicSymbol_excess_eq_sum_padicExcess (hp : p ≠ 2)
    (h : B.IsJordanSplitting (p : ℤ_[p]) N) (hB : B.IsSymm) {ι : Type*} [Fintype ι]
    (w : ι → ℚ_[p]ˣ)
    (hw : (B.baseChange ℚ_[p]).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w i : ℚ_[p]))) :
    h.oddPadicSymbol.excess p = ∑ i, padicExcess p (w i) := by
  classical
  -- An orthogonal basis `b` of `M`, indexed by `σ`, collected from orthogonal bases `e i` of the
  -- unimodular rescalings of the constituents, whose self-pairings are units.
  obtain ⟨e, he, hbo⟩ := h.exists_iIsOrtho_collectedBasis hp hB
  set σ := Σ i, Fin (finrank ℤ_[p] (N i))
  set b : Basis σ ℤ_[p] M := h.isInternal.collectedBasis e
  have hu (i : ℕ) (j : Fin (finrank ℤ_[p] (N i))) :
      IsUnit (h.constituentForm i (e i j) (e i j)) := by
    have hdet := Basis.isUnit_det_of_isPerfPair (e i) (e i) _ (h.isPerfPair_constituentForm i)
    rw [← LinearMap.BilinForm.toMatrix_eq_toMatrix₂, (he i).det_toMatrix] at hdet
    exact IsUnit.prod_univ_iff.mp hdet j
  have : Finite σ := Module.Finite.finite_basis b
  let _ : Fintype σ := Fintype.ofFinite σ
  -- Its base change is a diagonalization of `B` over `ℚ_p` by the `p ^ i u`, with `u` units.
  let u (x : σ) : ℤ_[p]ˣ := (hu x.fst x.snd).unit
  have hbqo : (B.baseChange ℚ_[p]).iIsOrtho (b.baseChange ℚ_[p]) :=
    funext (b.baseChange_apply ℚ_[p]) ▸ hbo.baseChange
  have hwu (x : σ) : B.baseChange ℚ_[p] (b.baseChange ℚ_[p] x) (b.baseChange ℚ_[p] x) =
      (p : ℚ_[p]) ^ x.fst * ((u x : ℤ_[p]) : ℚ_[p]) := by
    obtain ⟨i, j⟩ := x
    have hval : B (e i j) (e i j) = (p : ℤ_[p]) ^ i * h.constituentForm i (e i j) (e i j) := by
      simpa using (LinearMap.congr_fun₂ (h.pow_smul_constituentForm i) (e i j) (e i j)).symm
    rw [Basis.baseChange_apply, baseChange_one_tmul_one_tmul, PadicInt.algebraMap_apply,
      show b ⟨i, j⟩ = (e i j : M) from congrFun (h.isInternal.collectedBasis_coe e) _,
      hval, IsUnit.unit_spec, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
  have hw0 (x : σ) : (p : ℚ_[p]) ^ x.fst * ((u x : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
      (by simp)
  let w' (x : σ) : ℚ_[p]ˣ := Units.mk0 _ (hw0 x)
  have hq : (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w i : ℚ_[p])).Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p] fun x ↦ (w' x : ℚ_[p])) := by
    refine hw.symm.trans ?_
    convert hbqo.equivalent_weightedSumSquares using 2
    exact funext fun x ↦ (hwu x).symm
  -- Regroup the excess of this diagonalization by constituents.
  have huniv : (Finset.univ : Finset σ) =
      h.ranks.support.sigma fun i ↦ (Finset.univ : Finset (Fin (finrank ℤ_[p] (N i)))) := by
    ext ⟨i, j⟩
    refine ⟨fun _ ↦ Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩, fun _ ↦ Finset.mem_univ _⟩
    rw [Finsupp.mem_support_iff, IsJordanSplitting.ranks_apply]
    exact (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
  rw [sum_padicExcess_eq_of_equivalent hp hq, huniv, Finset.sum_sigma, OddPadicSymbol.excess_def,
    IsJordanSplitting.oddPadicSymbol_ranks]
  exact Finset.sum_congr rfl fun i _ ↦ h.excessAt_eq_sum_padicExcess hp (he i)
    (u := fun j ↦ u ⟨i, j⟩) (fun j ↦ IsUnit.unit_spec _) (fun _ ↦ Units.val_mk0 _)

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {p : ℕ} [Fact p.Prime]

/-- A lattice whose completed rational form at `p` is isometric to a diagonal form with nonzero
weights is nondegenerate: the radical of such a diagonal form is zero. -/
theorem nondegenerate_of_completedRationalForm_equivalent {L : IntegralLattice V}
    {ι : Type*} [Fintype ι] {w : ι → ℚ_[p]ˣ}
    (hw : (L.completedRationalForm p).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w i : ℚ_[p]))) :
    L.form.Nondegenerate := by
  have := L.finiteDimensional
  have hrad : (L.completedRationalForm p).toQuadraticMap.radical = ⊥ := by
    have h := QuadraticForm.finrank_radical_of_equiv_weightedSumSquares hw
    simp only [Units.ne_zero, Set.ofPred_false, Set.ncard_empty] at h
    exact Submodule.finrank_eq_zero.mp h
  rw [← L.nondegenerate_completedRationalForm_iff p,
    ← QuadraticMap.associated_left_inverse ℚ_[p] (L.isSymm_completedRationalForm p).eq]
  exact QuadraticMap.nondegenerate_associated_iff.mpr
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)

/-- **The excess of a lattice is the excess of its completed rational form.** At an odd prime
`p`, the excess of an integral lattice is the sum of the `p`-excesses of any diagonalization
`⟨w i⟩` of its completed rational form `ℚ_p ⊗[ℚ] V`. Such a lattice is nondegenerate. -/
theorem oddPadicExcess_eq_sum_padicExcess {L : IntegralLattice V} (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] (w : ι → ℚ_[p]ˣ)
    (hw : (L.completedRationalForm p).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p] fun i ↦ (w i : ℚ_[p]))) :
    L.oddPadicExcess p = ∑ i, padicExcess p (w i) := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p
    (nondegenerate_of_completedRationalForm_equivalent hw)
  rw [oddPadicExcess_def, oddPadicSymbol_eq hp hN]
  exact hN.oddPadicSymbol_excess_eq_sum_padicExcess hp (L.isSymm_localIntegralForm p) w
    ((LinearMap.BilinForm.Equivalent.toQuadraticMap
      ⟨L.completedRationalFormIsometryEquiv p⟩).trans hw)

variable (p) in
/-- **An orthogonal basis of the rational form diagonalizes every `p`-adic completion.** If `v` is
an orthogonal basis of `V` for the form `B` of an integral lattice `L`, with self-pairings
`w i = B (v i) (v i)` in `ℚˣ`, then the completed rational form `ℚ_p ⊗[ℚ] V` is isometric to the
diagonal form of the images of the `w i` in `ℚ_p`. -/
theorem completedRationalForm_equivalent_weightedSumSquares_of_iIsOrtho {L : IntegralLattice V}
    {ι : Type*} [Fintype ι] {v : Basis ι ℚ V} (hv : L.form.iIsOrtho v) (w : ι → ℚˣ)
    (hw : ∀ i, (w i : ℚ) = L.form (v i) (v i)) :
    (L.completedRationalForm p).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ_[p]
        fun i ↦ ((Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (w i) : ℚ_[p]ˣ) : ℚ_[p])) := by
  have hvqo : (L.completedRationalForm p).iIsOrtho (v.baseChange ℚ_[p]) :=
    completedRationalForm_def L p ▸ funext (v.baseChange_apply ℚ_[p]) ▸ hv.baseChange
  convert hvqo.equivalent_weightedSumSquares using 2
  exact funext fun i ↦ by
    rw [completedRationalForm_def, Basis.baseChange_apply,
      LinearMap.BilinForm.baseChange_one_tmul_one_tmul, ← hw]
    simp

/-- **The excess of a lattice, from an orthogonal basis of its rational form.** At an odd prime
`p`, if `v` is an orthogonal basis of `V` for the form `B` of an integral lattice `L` whose
self-pairings `w i = B (v i) (v i)` are nonzero, then the excess of `L` at `p` is the sum of the
`p`-excesses of the `w i`, viewed in `ℚ_p`. -/
theorem oddPadicExcess_eq_sum_padicExcess_of_iIsOrtho {L : IntegralLattice V} (hp : p ≠ 2)
    {ι : Type*} [Fintype ι] {v : Basis ι ℚ V} (hv : L.form.iIsOrtho v) (w : ι → ℚˣ)
    (hw : ∀ i, (w i : ℚ) = L.form (v i) (v i)) :
    L.oddPadicExcess p =
      ∑ i, padicExcess p (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (w i)) :=
  oddPadicExcess_eq_sum_padicExcess hp _
    (completedRationalForm_equivalent_weightedSumSquares_of_iIsOrtho p hv w hw)

/-- **The oddity formula with the lattice's own odd-prime excesses.** Let `v` be an orthogonal
basis of `V` for the form `B` of an integral lattice `L`, with nonzero self-pairings
`w i = B (v i) (v i)`, and let `S` be a finite set of odd primes containing every odd prime
dividing the determinant of `L`. Then the oddity `∑ᵢ o(w i)` of the form in `ℚ_2` is its
signature `∑ᵢ sign(w i)` plus the sum over `p ∈ S` of the excesses of `L` at `p`, modulo eight. -/
theorem sum_padicTwoOddity_eq_sum_sign_add_sum_oddPadicExcess {L : IntegralLattice V}
    {ι : Type*} [Fintype ι] {v : Basis ι ℚ V}
    (hv : L.form.iIsOrtho v) (w : ι → ℚˣ) (hw : ∀ i, (w i : ℚ) = L.form (v i) (v i))
    {S : Finset Nat.Primes} (hS : ∀ p ∈ S, (p : ℕ) ≠ 2)
    (hdet : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ((p : ℕ) : ℤ) ∣ L.determinant → p ∈ S) :
    ∑ i, padicTwoOddity (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom (w i)) =
      ∑ i, (SignType.sign (w i : ℚ) : ZMod 8) + ∑ p ∈ S, L.oddPadicExcess p := by
  rw [sum_padicTwoOddity_eq_sum_sign_add_sum_sum_padicExcess w hS fun p hp hpS ↦ ?_]
  · congr 1
    exact Finset.sum_congr rfl fun p hpS ↦
      (oddPadicExcess_eq_sum_padicExcess_of_iIsOrtho (hS p hpS) hv w hw).symm
  · rw [← oddPadicExcess_eq_sum_padicExcess_of_iIsOrtho hp hv w hw]
    exact L.oddPadicExcess_eq_zero_of_not_dvd_determinant fun hd ↦ hpS (hdet p hp hd)

end TauCeti.IntegralLattice
