/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.GroupTheory.PGroup.Extraspecial
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.Nat.Choose.Dvd

/-!
# Extraspecial groups from bilinear forms

The Heisenberg group `E_B` of a bilinear map `B : W × W → C` has elements `(t, w)` and law
`(t, w) * (s, v) = (t + s + B w v, w + v)`. This file shows that, for a prime `p`, it is an
extraspecial `p`-group exactly when `C` has order `p`, the skew part `B - Bᵀ` has trivial left
radical and `W` is nontrivial. No characteristic is assumed of the scalars here, so the criterion
applies to biadditive maps of abelian groups. The file also computes the `p`-th powers of `E_B` in
characteristic `p`. Over `ZMod p`, when `W` is finite of dimension `2n`, these are examples of
extraspecial groups of order `p^{1+2n}`. They are not all of them: for odd `p` the group `E_B`
has exponent `p`, so the extraspecial groups of exponent `p^2` do not arise in this way.

The `n`-th power of `(t, w)` is `(n t + \binom{n}{2} B(w, w), n w)`
(`TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow`). So in characteristic `p` the `p`-th
power of `(t, w)` is the central element `\binom{p}{2} B(w, w)`: for odd `p` every `p`-th power
is trivial, while for `p = 2` the square of `(t, w)` is `Q(w)`, where `Q(w) = B(w, w)` is the
quadratic map of `B`. In characteristic `2` the commutator of `(t, w)` and `(s, v)` is the
polar form `Q(w + v) - Q(w) - Q(v)`, so `E_B` is the group of the quadratic map `Q`. For the
prime `2` the criterion reads: `E_B` is extraspecial exactly when `C` has order `2`, the polar
form of `Q` has trivial left radical and `W` is nontrivial. A quadratic map on a free module is
the quadratic map of a bilinear map (`QuadraticMap.toBilin`), so this construction applies to the
nondegenerate quadratic forms of both types over `ZMod 2`.

When `B - Bᵀ` has trivial left radical the centre is the kernel of the projection to `W`, so the
quotient of `E_B` by its centre is `W`
(`TauCeti.HeisenbergGroup.Bilinear.quotientCenterEquiv`). An automorphism of a finite extraspecial
`E_B` is therefore determined by the map it induces on `W` up to an inner automorphism
(`TauCeti.HeisenbergGroup.Bilinear.exists_eq_conj_mul_of_forall_right_eq`).

## Main results

* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow_char`: the `p`-th power in
  characteristic `p`.
* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow_char_eq_one_of_odd`: in odd
  characteristic `p`, every `p`-th power in `E_B` is trivial.
* `TauCeti.HeisenbergGroup.Bilinear.isExtraspecial_bilinearExtension_iff`: the criterion for `E_B`
  to be extraspecial, for scalars of any characteristic.
* `TauCeti.HeisenbergGroup.Bilinear.natCard_bilinearExtension_zmod`: for a finite space `W` over
  `ZMod p`, the group `E_B` has order `p ^ (dim W + 1)`.
* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_sq`,
  `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_commutatorElement_eq_inl_polar`: in
  characteristic `2`, squares and commutators in terms of the quadratic map of `B`.
* `TauCeti.HeisenbergGroup.Bilinear.isExtraspecial_two_bilinearExtension_iff`: the extraspecial
  criterion for the prime `2` in terms of the polar form of the quadratic map of `B`.
* `TauCeti.HeisenbergGroup.Bilinear.exists_eq_conj_mul_of_forall_right_eq`: two automorphisms of a
  finite extraspecial `E_B` inducing the same map on `W` differ by an inner automorphism.

## References

* D. Gorenstein, *Finite Groups*, second edition, Chelsea, 1980, Chapter 5, §5.
* M. Aschbacher, *Finite Group Theory*, second edition, Cambridge University Press, 2000, §23.
* D. L. Winter, *The automorphism group of an extraspecial `p`-group*, Rocky Mountain J. Math.
  **2** (1972), 159--168.
-/

public section

open Multiplicative TauCeti Subgroup
open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace TauCeti.HeisenbergGroup.Bilinear

open LinearMap.BilinMap

section Semiring

variable {R : Type*} [CommSemiring R] {W C : Type*} [AddCommGroup W] [Module R W]
  [AddCommGroup C] [Module R C] {B : LinearMap.BilinMap R W C}

/-! ### The `p`-th power in characteristic `p` -/

/-- **The `p`-th power in characteristic `p`**: in the Heisenberg group of a bilinear map `B` over
a semiring of characteristic `p`, the `p`-th power of `(t, w)` is the element
`p.choose 2 • B w w` of the coefficient group. -/
theorem bilinearExtension_pow_char (p : ℕ) [CharP R p] (x : (bilinearFactorSet B).Extension) :
    x ^ p = FactorSet.inl (bilinearFactorSet B)
      (ofAdd (p.choose 2 • B x.right.toAdd x.right.toAdd)) := by
  rw [bilinearExtension_pow]
  refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
  · simp [← Nat.cast_smul_eq_nsmul R p]
  · simp [← Nat.cast_smul_eq_nsmul R p]

/-- **The Heisenberg group of a bilinear map in odd characteristic `p` has exponent dividing
`p`.** -/
theorem bilinearExtension_pow_char_eq_one_of_odd {p : ℕ} [CharP R p] (hp : Odd p)
    (x : (bilinearFactorSet B).Extension) : x ^ p = 1 := by
  obtain ⟨m, hm⟩ : p ∣ p.choose 2 := hp.coprime_two_right.dvd_choose_self
  rw [bilinearExtension_pow_char, hm, mul_nsmul, ← Nat.cast_smul_eq_nsmul R p,
    CharP.cast_eq_zero, zero_smul, nsmul_zero, ofAdd_zero, map_one]

/-- **In characteristic `2`, squaring in the Heisenberg group of `B` is the quadratic map of
`B`**: the square of `(t, w)` is the element `B w w` of the coefficient group. -/
theorem bilinearExtension_sq [CharP R 2] (x : (bilinearFactorSet B).Extension) :
    x ^ 2 = FactorSet.inl (bilinearFactorSet B) (ofAdd (B.toQuadraticMap x.right.toAdd)) := by
  rw [bilinearExtension_pow_char 2, Nat.choose_self, one_nsmul, toQuadraticMap_apply]

/-! ### The extraspecial criterion -/

/-- **The Heisenberg group of a bilinear map is extraspecial** for the prime `p`, when the
coefficient group `C` has order `p`, the skew part `B - Bᵀ` is left-separating and the space `W`
is nontrivial. No characteristic is assumed of the semiring of scalars. -/
theorem isExtraspecial_bilinearExtension {p : ℕ} [Fact p.Prime] [Nontrivial W]
    (hC : Nat.card C = p) (hB : (B - B.flip).SeparatingLeft) :
    IsExtraspecial p (bilinearFactorSet B).Extension := by
  have hcenter := bilinearExtension_center_eq_range_iff.2 hB
  refine ⟨Fact.out, ?_, ?_, fun x ↦ ?_, fun htop ↦ ?_⟩
  · rw [hcenter, natCard_range_inl_bilinearFactorSet, hC]
  · rw [hcenter, _root_.commutator_def, commutator_le]
    exact fun x _ y _ ↦ ⟨_, bilinearExtension_commutatorElement_eq_inl.symm⟩
  · -- `B (p • w) v` and `B v (p • w)` are multiples of `p`, which vanish as `C` has order `p`.
    have hp (c : C) : p • c = 0 := hC ▸ card_nsmul_eq_zero'
    rw [bilinearExtension_mem_center_iff, bilinearExtension_pow]
    intro v
    simp [hp]
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hmem : (⟨1, ofAdd w⟩ : (bilinearFactorSet B).Extension) ∈
        center (bilinearFactorSet B).Extension := htop ▸ mem_top _
    rw [hcenter, FactorSet.mem_range_inl_iff] at hmem
    exact hw (ofAdd_eq_one.1 hmem)

/-- **When the Heisenberg group of a bilinear map is extraspecial.** For a prime `p`, the
Heisenberg group of `B : W × W → C` is extraspecial exactly when `C` has order `p`, the skew part
`B - Bᵀ` is left-separating, and `W` is nontrivial. No characteristic is assumed of the semiring
of scalars, so this applies to biadditive maps of abelian groups. -/
theorem isExtraspecial_bilinearExtension_iff {p : ℕ} [Fact p.Prime] :
    IsExtraspecial p (bilinearFactorSet B).Extension ↔
      Nat.card C = p ∧ (B - B.flip).SeparatingLeft ∧ Nontrivial W := by
  refine ⟨fun h ↦ ?_, fun ⟨hC, hB, _⟩ ↦ isExtraspecial_bilinearExtension hC hB⟩
  have := h.finite_center
  have hle : (FactorSet.inl (bilinearFactorSet B)).range ≤
      center (bilinearFactorSet B).Extension :=
    (FactorSet.range_inl_le_center_iff _).2 TauCeti.trivialMulDistribMulAction_smul
  -- The coefficient group embeds in the centre, so its order is `1` or `p`; it is not `1`,
  -- because some commutator, a value of `B - Bᵀ`, is not trivial.
  have hC : Nat.card C = p := by
    refine ((Nat.dvd_prime h.prime).1 ?_).resolve_left fun hone ↦ ?_
    · rw [← natCard_range_inl_bilinearFactorSet (B := B), ← h.natCard_center]
      exact card_dvd_of_le hle
    · have := (Nat.card_eq_one_iff_unique.1 hone).1
      obtain ⟨x, y, hxy⟩ := h.exists_commutatorElement_ne_one
      refine hxy ?_
      rw [bilinearExtension_commutatorElement_eq_inl, Subsingleton.elim (_ - _) (0 : C),
        ofAdd_zero, map_one]
  -- The coefficient group therefore fills the centre.
  have hcenter : center (bilinearFactorSet B).Extension =
      (FactorSet.inl (bilinearFactorSet B)).range :=
    (eq_of_le_of_card_ge hle
      (by rw [natCard_range_inl_bilinearFactorSet, hC, h.natCard_center])).symm
  refine ⟨hC, bilinearExtension_center_eq_range_iff.1 hcenter, ?_⟩
  by_contra hW
  rw [not_nontrivial_iff_subsingleton] at hW
  refine h.center_ne_top (eq_top_iff.2 fun x _ ↦ ?_)
  rw [hcenter, FactorSet.mem_range_inl_iff]
  exact Subsingleton.elim _ _

/-- **Automorphisms of a finite extraspecial Heisenberg group that induce the same map on `W`
differ by an inner automorphism.** Here `C` has order `p`, the skew part `B - Bᵀ` is
left-separating and `W` is finite and nontrivial, so that the Heisenberg group of `B` is a finite
extraspecial group with centre the coefficient group and quotient `W`. -/
theorem exists_eq_conj_mul_of_forall_right_eq {p : ℕ} [Fact p.Prime] [Nontrivial W] [Finite W]
    (hC : Nat.card C = p) (hB : (B - B.flip).SeparatingLeft)
    {φ ψ : MulAut (bilinearFactorSet B).Extension} (hφψ : ∀ x, (φ x).right = (ψ x).right) :
    ∃ a, φ = MulAut.conj a * ψ := by
  have : Finite C := Nat.finite_of_card_ne_zero (hC ▸ (Fact.out : p.Prime).ne_zero)
  have hE := isExtraspecial_bilinearExtension hC hB
  -- The automorphism `φ * ψ⁻¹` moves every element within its coset of the centre.
  obtain ⟨a, ha⟩ := hE.exists_conj_eq_of_forall_inv_mul_mem_center (φ := φ * ψ⁻¹) fun y ↦ by
    obtain ⟨x, rfl⟩ := ψ.surjective y
    rw [bilinearExtension_center_eq_range_iff.2 hB, FactorSet.mem_range_inl_iff]
    simp [hφψ]
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

end Semiring

/-! ### Bilinear forms over `ZMod p` -/

/-- **The order `p ^ (dim W + 1)` of the Heisenberg group of a bilinear form over `ZMod p`** on a
finite space `W`. For an extraspecial group the dimension of `W` is even, and this is the order
`p ^ (1 + 2 * n)`. -/
theorem natCard_bilinearExtension_zmod {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] [Finite W] (B : LinearMap.BilinForm (ZMod p) W) :
    Nat.card (bilinearFactorSet B).Extension = p ^ (Module.finrank (ZMod p) W + 1) := by
  have := Fintype.ofFinite W
  rw [natCard_bilinearExtension, Nat.card_zmod, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pow_succ']

/-! ### The prime two: the group of a quadratic map -/

section QuadraticMap

variable {R : Type*} [CommRing R] {W C : Type*} [AddCommGroup W] [Module R W]
  [AddCommGroup C] [Module R C] {B : LinearMap.BilinMap R W C}

/-- **In characteristic `2`, commutators in the Heisenberg group of `B` are the polar form of the
quadratic map of `B`**: the commutator of `(t, w)` and `(s, v)` is the element
`Q (w + v) - Q w - Q v` of the coefficient group, for `Q w = B w w`. -/
theorem bilinearExtension_commutatorElement_eq_inl_polar [CharP R 2]
    (x y : (bilinearFactorSet B).Extension) :
    ⁅x, y⁆ = FactorSet.inl (bilinearFactorSet B)
      (ofAdd (QuadraticMap.polar B.toQuadraticMap x.right.toAdd y.right.toAdd)) := by
  rw [bilinearExtension_commutatorElement_eq_inl, polar_toQuadraticMap, sub_eq_add_neg,
    neg_eq_self_of_charTwo R]

/-- **The extraspecial `2`-group of a quadratic map.** The Heisenberg group of `B : W × W → C` is
extraspecial for the prime `2` exactly when `C` has order `2`, the polar form of the quadratic map
`Q w = B w w` is left-separating, and `W` is nontrivial. No characteristic is assumed of the ring
of scalars. In characteristic `2`, squaring in this group is `Q` and commutators are its polar
form. -/
theorem isExtraspecial_two_bilinearExtension_iff :
    IsExtraspecial 2 (bilinearFactorSet B).Extension ↔
      Nat.card C = 2 ∧ B.toQuadraticMap.polarBilin.SeparatingLeft ∧ Nontrivial W := by
  rw [isExtraspecial_bilinearExtension_iff]
  refine and_congr_right fun hC ↦ ?_
  -- As `C` has order `2`, the skew part `B - Bᵀ` is the polar form `B + Bᵀ`.
  have hneg (c : C) : -c = c :=
    neg_eq_of_add_eq_zero_right (by rw [← two_nsmul, ← hC, card_nsmul_eq_zero'])
  have hpolar : B - B.flip = B.toQuadraticMap.polarBilin := by
    rw [polarBilin_toQuadraticMap, sub_eq_add_neg]
    congr 1
    exact LinearMap.ext₂ fun w v ↦ by simp [hneg]
  rw [hpolar]

end QuadraticMap

end TauCeti.HeisenbergGroup.Bilinear
