/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.NumberTheory.NumberField.CMField.GramData
import TauCeti.NumberTheory.NumberField.RingOfIntegers.BoundedConjugates

/-!
# Gram data distinguish Hermitian genus classes

Choose rational bases whose columns are integral in the respective finite adelic frames.
Record both the Gram matrix and its product with a rational approximation to the inverse
coordinate matrix, where the approximation is modulo integral finite adeles. Together these
determine the class in the quotient by rational and integral unitary points. For the standard
Hermitian space, uniformly bounded Gram data give an explicit count of these classes.

The reconstruction and counting argument follows `New.Space.stdClasses_eq_of_gram_eq`
and `New.Space.card_stdClasses_le` in `grh/src/New/UpperBound/Size/ClassCount.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The Gram matrix of an invertible rational basis, together with its product with a
rational inverse approximation, determines the class of the finite adelic frame.
Here `A` and `A'` express the two rational bases in the moved frames. Only the entries
of `A'` are required to be integral. Neither `X` nor `X'` needs to be integral or invertible. -/
theorem doubleCoset_eq_of_gram_data_eq (V : FramedHermitianSpace E s)
    {g h : finiteAdelicUnitaryGroup E ι} {Y Y' : GL ι E} {X X' : Matrix ι ι E}
    (hGram : (Y : Matrix ι ι E)ᴴ * V.gram * Y = (Y' : Matrix ι ι E)ᴴ * V.gram * Y')
    (hMixed : ((Y : Matrix ι ι E)ᴴ * V.gram * Y) * X =
      ((Y' : Matrix ι ι E)ᴴ * V.gram * Y') * X') :
    let A := (V.frame.2 * (g : GL ι 𝔸ᶠ[E]))⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y
    let A' := (V.frame.2 * (h : GL ι 𝔸ᶠ[E]))⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y'
    let O : Subring (Matrix ι ι 𝔸ᶠ[E]) := (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix
    (A' : Matrix ι ι 𝔸ᶠ[E]) ∈ O →
    ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) - X.map (algebraMap E 𝔸ᶠ[E])) ∈ O →
    ((↑A'⁻¹ : Matrix ι ι 𝔸ᶠ[E]) - X'.map (algebraMap E 𝔸ᶠ[E])) ∈ O →
    DoubleCoset.mk V.finiteRationalPoints (integralAdelicUnitaryGroup E ι) g =
      DoubleCoset.mk V.finiteRationalPoints (integralAdelicUnitaryGroup E ι) h := by
  intro A A' O hA' hX hX'
  have hGrUnit : IsUnit ((Y : Matrix ι ι E)ᴴ * V.gram * Y) :=
    ((isUnit_star.mpr Y.isUnit).mul V.isUnit_gram).mul Y.isUnit
  have hXX' : X = X' := hGrUnit.mul_left_cancel (by simpa only [← hGram] using hMixed)
  -- The change of rational basis preserves the given Hermitian form.
  let γ : unitaryGroupOf V.gram := ⟨Y' * Y⁻¹, mem_unitaryGroupOf_iff.mpr (by
    have he := conjTranspose_mul_mul_mul_of_star_mul_mul_eq
      (by simpa only [star_eq_conjTranspose] using hGram.symm)
      (↑Y⁻¹ : Matrix ι ι E) (↑Y⁻¹ : Matrix ι ι E)
    have he' := conjTranspose_mul_mul_mul_of_star_mul_mul_eq
      (rfl : star (Y : Matrix ι ι E) * V.gram * Y = star (Y : Matrix ι ι E) * V.gram * Y)
      (↑Y⁻¹ : Matrix ι ι E) (↑Y⁻¹ : Matrix ι ι E)
    simpa only [Units.val_mul, star_eq_conjTranspose] using he.trans (he'.symm.trans (by simp)))⟩
  let u := V.finiteRationalEmbedding γ
  let k := h⁻¹ * u * g
  have hk : (k : GL ι 𝔸ᶠ[E]) = A' * A⁻¹ := by
    simp only [k, u, A, A', Subgroup.coe_mul, Subgroup.coe_inv, coe_finiteRationalEmbedding,
      γ, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  -- The integral correction from the common approximation is enough to get a right factor
  -- in the integral unitary subgroup; no separate hypothesis on the inverse is needed.
  have hd : ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) - ↑A'⁻¹) ∈ O := by
    rw [← hXX'] at hX'
    simpa only [sub_sub_sub_cancel_right] using O.sub_mem hX hX'
  have hkO : ((k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) ∈ O := by
    simpa only [hk, mul_sub, Units.val_mul, Units.mul_inv, sub_add_cancel] using
      O.add_mem (O.mul_mem hA' hd) O.one_mem
  have hint : k ∈ integralAdelicUnitaryGroup E ι :=
    mem_integralAdelicUnitaryGroup_iff.mpr hkO
  have hu : u ∈ V.finiteRationalPoints := V.finiteRationalPoints_def ▸ ⟨γ, rfl⟩
  symm
  exact DoubleCoset.eq.mpr ⟨u⁻¹, V.finiteRationalPoints.inv_mem hu, k, hint, by simp [k, mul_assoc]⟩

/-- A uniform conjugate bound `R` on integral Gram data for the standard Hermitian
space of rank `n` bounds the number of genus classes by `(1 + 2 * R) ^ (4 * f * n²)`,
where `f` is the number of infinite places. The rational basis and inverse approximation
may depend on the class representative. -/
theorem natCard_standard_genus_le_of_bounded_gram_data (E ι : Type*) [Field E] [NumberField E]
    [IsCMField E] [Fintype ι] [DecidableEq ι] {R : ℝ}
    (hdata : ∀ g : finiteAdelicUnitaryGroup E ι, ∃ (Y : GL ι E) (X : Matrix ι ι E),
      let A := (g : GL ι 𝔸ᶠ[E])⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y
      let O : Subring (Matrix ι ι 𝔸ᶠ[E]) :=
        (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix
      let G := (Y : Matrix ι ι E)ᴴ * Y
      (A : Matrix ι ι 𝔸ᶠ[E]) ∈ O ∧
        ((↑A⁻¹ : Matrix ι ι 𝔸ᶠ[E]) - X.map (algebraMap E 𝔸ᶠ[E])) ∈ O ∧
        ∀ (w : InfinitePlace E) i j, max (w (G i j)) (w ((G * X) i j)) ≤ R) :
    let C := DoubleCoset.Quotient
      ((standard E ι).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
      (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι))
    Finite C ∧ (Nat.card C : ℝ) ≤
      (1 + 2 * R) ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  classical
  intro C
  let V := standard E ι
  choose Y X hY hX hR using fun q : C ↦ hdata q.out
  let G (q : C) := (Y q : Matrix ι ι E)ᴴ * Y q
  have hInt (q : C) (i j : ι) : IsIntegral ℤ (G q i j) ∧ IsIntegral ℤ ((G q * X q) i j) := by
    let u : GL ι 𝔸ᶠ[E] := (q.out : finiteAdelicUnitaryGroup E ι).val⁻¹
    let A := u * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (Y q)
    have hu : u ∈ unitaryGroupOf (1 : Matrix ι ι 𝔸ᶠ[E]) :=
      unitaryGroupOf_one.ge (inv_mem (q.out : finiteAdelicUnitaryGroup E ι).property)
    have hu' : (u : Matrix ι ι 𝔸ᶠ[E])ᴴ * (u : Matrix ι ι 𝔸ᶠ[E]) = 1 := by
      simpa only [mem_unitaryGroupOf_iff, Matrix.mul_one, star_eq_conjTranspose] using hu
    exact isIntegral_conjTranspose_mul_self_apply_and_conjTranspose_mul_self_mul_apply_of_adelic
      (u : Matrix ι ι 𝔸ᶠ[E]) hu' (B := ↑A⁻¹) (by
        simpa only [A, Units.val_mul, GeneralLinearGroup.val_map_apply] using A.mul_inv)
      (hY q) i j (fun k ↦ hX q k j)
  let enc (q : C) : (ι × ι) ⊕ (ι × ι) → 𝓞 E := Sum.elim
    (fun ij ↦ ⟨G q ij.1 ij.2, (hInt q ij.1 ij.2).1⟩)
    (fun ij ↦ ⟨(G q * X q) ij.1 ij.2, (hInt q ij.1 ij.2).2⟩)
  have hEnc : Function.Injective enc := by
    intro q q' heq
    have hG : G q = G q' := ext fun i j ↦
      congrArg (fun z ↦ (z (Sum.inl (i, j)) : E)) heq
    have hGX : G q * X q = G q' * X q' := ext fun i j ↦
      congrArg (fun z ↦ (z (Sum.inr (i, j)) : E)) heq
    simpa only [DoubleCoset.out_eq'] using V.doubleCoset_eq_of_gram_data_eq
      (g := q.out) (h := q'.out) (Y := Y q) (Y' := Y q') (X := X q) (X' := X q')
      (by simpa only [V, gram_standard, Matrix.mul_one] using hG)
      (by simpa only [V, gram_standard, Matrix.mul_one] using hGX)
      (by simpa only [V, frame_standard, Prod.snd_one, one_mul] using hY q')
      (by simpa only [V, frame_standard, Prod.snd_one, one_mul] using hX q)
      (by simpa only [V, frame_standard, Prod.snd_one, one_mul] using hX q')
  have hB : ∀ v ∈ Set.range enc, ∀ b (w : InfinitePlace E), w (v b) ≤ R := by
    rintro v ⟨q, rfl⟩ (⟨i, j⟩ | ⟨i, j⟩) w
    · exact (le_max_left _ _).trans (hR q w i j)
    · exact (le_max_right _ _).trans (hR q w i j)
  let e : C ≃ Set.range enc := Equiv.ofInjective enc hEnc
  have := (RingOfIntegers.finite_of_forall_infinitePlace_le hB).to_subtype
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_coe_set_eq]
  convert RingOfIntegers.ncard_le_one_add_two_mul_pow hB using 2
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod]
  ring

end TauCeti.FramedHermitianSpace
