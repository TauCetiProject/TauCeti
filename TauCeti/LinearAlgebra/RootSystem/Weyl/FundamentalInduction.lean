/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber.CorootKer
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.Barycenter

/-!
# Induction on dominant weights by adding fundamental weights

Let `P` be a reduced root datum with base `b` and weight lattice `M`. Write `μ ≤_ℚ λ` when some
positive multiple of `λ - μ` is a sum of simple roots (`RootPairing.Base.RatLE`), and `μ <_ℚ λ` when
moreover `μ ≠ λ`.

For a dominant weight `x` the sum of `x - w x` over the Weyl group `W` is a sum of simple roots, and
`∑_w w x` pairs to `0` with every coroot (`RootPairing.sum_weylGroup_smul_mem_corootKer`). So if
only `0` pairs to `0` with every coroot, that is if `P` is semisimple, then `|W| x` is a sum of
simple roots (`RootPairing.card_nsmul_mem_posRootCone_of_mem_dominantChamber`), and `0 ≤_ℚ x`.

The strict relation `<_ℚ` is well founded on the dominant weights
(`RootPairing.Base.wellFounded_ratLE_ne_dominantChamber`), since the pairing with the sum of the
positive coroots is a nonnegative integer that decreases along it. If `P` is semisimple and `M`
contains the fundamental weights `ωᵢ`, every dominant weight `x ≠ 0` has the form `y + ωᵢ` with `y`
dominant and `y <_ℚ x` (`RootPairing.Base.exists_sub_mem_dominantChamber`). This gives an induction
principle (`RootPairing.Base.dominantChamber_induction`): a property holds for every dominant weight
if it holds for `0`, and if it holds for `x + ωᵢ` whenever `x` is dominant and it holds for every
dominant weight `y <_ℚ x + ωᵢ`, in particular for `x`.

## References

* H. H. Andersen, C. Stroppel, D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21–59; the induction is in the supplementary notes.
-/

public section

open TauCeti

namespace RootPairing

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [P.IsReduced] (b : P.Base)

/-- **A multiple of a dominant weight of a reduced semisimple root datum is a sum of simple
roots.** -/
theorem card_nsmul_mem_posRootCone_of_mem_dominantChamber (hP : P.corootKer = ⊥) {x : M}
    (hx : x ∈ dominantChamber P b) : Nat.card P.weylGroup • x ∈ posRootCone P b := by
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  have h0 := P.sum_weylGroup_smul_mem_corootKer x
  rw [hP, Submodule.mem_bot] at h0
  have h : Nat.card P.weylGroup • x = ∑ w : P.weylGroup, (x - w • x) := by
    simp [Finset.sum_sub_distrib, h0, Nat.card_eq_fintype_card]
  rw [h]
  refine sum_mem fun w _ ↦ sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
    (P := P) (b := b) (fun i hi ↦ ?_) w
  exact Int.eq_ofNat_of_zero_le ((mem_dominantChamber P b x).mp hx i hi)

namespace Base

variable {P}

/-- In a reduced semisimple root datum, `x ≤_ℚ x + y` for every weight `x` and every dominant weight
`y`. -/
theorem ratLE_add_of_mem_dominantChamber (hP : P.corootKer = ⊥) (x : M) {y : M}
    (hy : y ∈ dominantChamber P b) : b.RatLE x (x + y) := by
  have := P.finite_weylGroup_of_base b
  refine b.ratLE_iff.mpr ⟨Nat.card P.weylGroup, Nat.card_pos, ?_⟩
  rw [add_sub_cancel_left]
  exact P.card_nsmul_mem_posRootCone_of_mem_dominantChamber b hP hy

/-- **The strict rational dominance order is well founded on the dominant weights** of a reduced
root datum. The pairing with the sum of the positive coroots is a nonnegative integer that decreases
along it. -/
theorem wellFounded_ratLE_ne_dominantChamber :
    WellFounded fun x y : dominantChamber P b ↦ b.RatLE (x : M) y ∧ x ≠ y := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : P.flip.IsReduced := P.instFlipIsReduced
  let f (x : dominantChamber P b) : ℤ := P.toLinearMap x (twoWeylVector P.flip b.flip)
  have hf (x : dominantChamber P b) : 0 ≤ f x := by
    have h := sum_root_mem_posRootCone_of_subset P.flip b.flip subset_rfl
    rw [← twoWeylVector_def] at h
    exact P.flip.toLinearMap_apply_nonneg_of_mem_posRootCone (b := b.flip)
      ((mem_dominantChamber P b x).mp x.property) h
  refine Subrelation.wf (r := InvImage (· < ·) fun x ↦ (f x).toNat) (fun {x y} h ↦ ?_)
    (InvImage.wf _ Nat.lt_wfRel.wf)
  have h1 : f x < f y := h.1.toLinearMap_apply_lt (Subtype.coe_ne_coe.mpr h.2)
    ((mem_openDominantChamber P.flip b.flip _).mp
      (twoWeylVector_mem_openDominantChamber P.flip b.flip))
  exact (Int.toNat_lt_toNat ((hf x).trans_lt h1)).mpr h1

/-- **A nonzero dominant weight is a dominant weight plus a fundamental weight**: if `P` is reduced
and semisimple with fundamental weights `ωᵢ`, and `x ≠ 0` is dominant, then for some `i` the weight
`x - ωᵢ` is dominant and strictly below `x` in the rational dominance order. -/
theorem exists_sub_mem_dominantChamber (hP : P.corootKer = ⊥) {ω : ι → M}
    (hω : ∀ i ∈ b.support, P.coroot' i (ω i) = 1)
    (hω' : ∀ i ∈ b.support, ∀ j ∈ b.support, j ≠ i → P.coroot' j (ω i) = 0) {x : M}
    (hx : x ∈ dominantChamber P b) (hne : x ≠ 0) :
    ∃ i ∈ b.support, x - ω i ∈ dominantChamber P b ∧ b.RatLE (x - ω i) x ∧ x - ω i ≠ x := by
  obtain ⟨i, hi, hpos⟩ :=
    b.exists_coroot'_pos_of_mem_dominantChamber hx (by rwa [hP, Submodule.mem_bot])
  have hωi : ω i ∈ dominantChamber P b := (mem_dominantChamber P b _).mpr fun j hj ↦ by
    obtain rfl | h := eq_or_ne j i
    · rw [hω j hj]; exact zero_le_one
    · rw [hω' i hi j hj h]
  refine ⟨i, hi, (mem_dominantChamber P b _).mpr fun j hj ↦ ?_, ?_, fun h ↦ ?_⟩
  · obtain rfl | h := eq_or_ne j i
    · rw [map_sub, hω j hj]; omega
    · rw [map_sub, hω' i hi j hj h, sub_zero]; exact (mem_dominantChamber P b x).mp hx j hj
  · simpa using b.ratLE_add_of_mem_dominantChamber hP (x - ω i) hωi
  · have h1 := hω i hi
    rw [sub_eq_self.mp h, map_zero] at h1
    exact zero_ne_one h1

/-- **Induction on dominant weights by adding fundamental weights.** Let `P` be a reduced semisimple
root datum, and let `ωᵢ` be the fundamental weights. A property `p` holds for every dominant weight
if it holds for `0`, and if it holds for `x + ωᵢ` whenever `x` is dominant and `p` holds for every
dominant weight `y ≠ x + ωᵢ` with `y ≤_ℚ x + ωᵢ`. The weight `x` is such a `y`
(`RootPairing.Base.ratLE_add_of_mem_dominantChamber`), and `p x` is also given separately. -/
theorem dominantChamber_induction (hP : P.corootKer = ⊥) {ω : ι → M}
    (hω : ∀ i ∈ b.support, P.coroot' i (ω i) = 1)
    (hω' : ∀ i ∈ b.support, ∀ j ∈ b.support, j ≠ i → P.coroot' j (ω i) = 0)
    {p : M → Prop} (zero : p 0)
    (add : ∀ x ∈ dominantChamber P b, ∀ i ∈ b.support, p x →
      (∀ y ∈ dominantChamber P b, b.RatLE y (x + ω i) → y ≠ x + ω i → p y) → p (x + ω i))
    {x : M} (hx : x ∈ dominantChamber P b) : p x := by
  suffices h : ∀ x : dominantChamber P b, p x from h ⟨x, hx⟩
  refine fun x ↦ b.wellFounded_ratLE_ne_dominantChamber.induction
    (C := fun x : dominantChamber P b ↦ p x) x fun x ih ↦ ?_
  have ih' (y : M) (hy : y ∈ dominantChamber P b) (h : b.RatLE y x) (hne : y ≠ x) : p y :=
    ih ⟨y, hy⟩ ⟨h, fun h ↦ hne (congrArg Subtype.val h)⟩
  obtain ⟨x, hx⟩ := x
  rcases eq_or_ne x 0 with rfl | hne
  · exact zero
  obtain ⟨i, hi, hy, hle, hlt⟩ := b.exists_sub_mem_dominantChamber hP hω hω' hx hne
  have h := add (x - ω i) hy i hi
  rw [sub_add_cancel] at h
  exact h (ih' _ hy hle hlt) ih'

end Base

end RootPairing
