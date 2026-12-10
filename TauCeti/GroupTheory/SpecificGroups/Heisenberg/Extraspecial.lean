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

/-!
# Extraspecial groups from bilinear forms

The Heisenberg group `E_B` of a bilinear map `B : W × W → C` has elements `(t, w)` and law
`(t, w) * (s, v) = (t + s + B w v, w + v)`. This file computes its powers and shows that in
characteristic `p` it is an extraspecial `p`-group exactly when `C` has order `p`, the skew part
`B - Bᵀ` has trivial left radical and `W` is nontrivial. Over `ZMod p`, when `W` is finite of
dimension `2n`, these are examples of extraspecial groups of order `p^{1+2n}`. They are not all of
them: for odd `p` the group `E_B` has exponent `p`, so the extraspecial groups of exponent `p^2` do
not arise in this way.

The `n`-th power of `(t, w)` is `(n t + \binom{n}{2} B(w, w), n w)`. So in characteristic `p` the
`p`-th power of `(t, w)` is the central element `\binom{p}{2} B(w, w)`: for odd `p` every `p`-th
power is trivial, while for `p = 2` the square of `(t, w)` is `Q(w)`, where `Q(w) = B(w, w)` is
the quadratic map of `B`. In characteristic `2` the commutator of `(t, w)` and `(s, v)` is the
polar form `Q(w + v) - Q(w) - Q(v)`, so `E_B` is the group of the quadratic map `Q`: it is
extraspecial exactly when `C` has order `2`, the polar form of `Q` has trivial left radical and `W`
is nontrivial. A quadratic map on a free module is the quadratic map of a bilinear map
(`QuadraticMap.toBilin`), so this construction applies to the nondegenerate quadratic forms of
both types over `ZMod 2`.

When `B - Bᵀ` has trivial left radical the centre is the kernel of the projection to `W`, so the
quotient of `E_B` by its centre is `W`
(`TauCeti.HeisenbergGroup.Bilinear.quotientCenterEquiv`).

## Main definitions

* `TauCeti.HeisenbergGroup.Bilinear.quotientCenterEquiv`: the isomorphism of `E_B` modulo its
  centre with `W`, when `B - Bᵀ` has trivial left radical.

## Main results

* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow`: the coordinates of a power.
* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow_char`: the `p`-th power in
  characteristic `p`.
* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_pow_char_of_odd`: in odd characteristic
  `p`, every `p`-th power in `E_B` is trivial.
* `TauCeti.HeisenbergGroup.Bilinear.isExtraspecial_bilinearExtension_iff`: the criterion for `E_B`
  to be extraspecial.
* `TauCeti.HeisenbergGroup.Bilinear.natCard_bilinearExtension_zmod`: for a finite space `W` over
  `ZMod p`, the group `E_B` has order `p ^ (dim W + 1)`.
* `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_sq`,
  `TauCeti.HeisenbergGroup.Bilinear.bilinearExtension_commutatorElement_eq_inl_polar`,
  `TauCeti.HeisenbergGroup.Bilinear.isExtraspecial_two_bilinearExtension_iff`: in characteristic
  `2`, squares, commutators and the extraspecial criterion in terms of the quadratic map of `B`.

## References

* D. Gorenstein, *Finite Groups*, second edition, Chelsea, 1980, Chapter 5, §5.
* M. Aschbacher, *Finite Group Theory*, second edition, Cambridge University Press, 2000, §23.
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

/-! ### Powers -/

/-- **Powers in the Heisenberg group of `B`**: the `n`-th power of `(t, w)` is
`(n • t + n.choose 2 • B w w, n • w)`. -/
theorem bilinearExtension_pow (x : (bilinearFactorSet B).Extension) (n : ℕ) :
    x ^ n = ⟨ofAdd (n • x.left.toAdd + n.choose 2 • B x.right.toAdd x.right.toAdd),
      ofAdd (n • x.right.toAdd)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    have hchoose : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [pow_succ, ih]
    refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
    · rw [bilinearExtension_toAdd_mul_left, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, map_nsmul,
        LinearMap.smul_apply, hchoose, add_nsmul _ n (n.choose 2), succ_nsmul]
      abel
    · rw [FactorSet.Extension.mul_right, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, succ_nsmul]

/-- **The `p`-th power in characteristic `p`**: in the Heisenberg group of a bilinear map `B` over
a semiring of characteristic `p`, the `p`-th power of `(t, w)` is the element
`p.choose 2 • B w w` of the coefficient group. -/
theorem bilinearExtension_pow_char (p : ℕ) [CharP R p] (x : (bilinearFactorSet B).Extension) :
    x ^ p = FactorSet.inl (bilinearFactorSet B)
      (ofAdd (p.choose 2 • B x.right.toAdd x.right.toAdd)) := by
  rw [bilinearExtension_pow]
  refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
  · rw [toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul R p, CharP.cast_eq_zero, zero_smul, zero_add,
      FactorSet.inl_left, toAdd_ofAdd]
  · rw [toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul R p, CharP.cast_eq_zero, zero_smul,
      FactorSet.inl_right, toAdd_one]

/-- **The Heisenberg group of a bilinear map in odd characteristic `p` has exponent dividing
`p`.** -/
theorem bilinearExtension_pow_char_of_odd {p : ℕ} [CharP R p] (hp : Odd p)
    (x : (bilinearFactorSet B).Extension) : x ^ p = 1 := by
  obtain ⟨m, hm⟩ : p ∣ p.choose 2 := by
    obtain ⟨k, rfl⟩ := hp
    exact ⟨k, by rw [Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_div_assoc _ (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos]⟩
  rw [bilinearExtension_pow_char, hm, mul_nsmul, ← Nat.cast_smul_eq_nsmul R p,
    CharP.cast_eq_zero, zero_smul, nsmul_zero, ofAdd_zero, map_one]

/-- **In characteristic `2`, squaring in the Heisenberg group of `B` is the quadratic map of
`B`**: the square of `(t, w)` is the element `B w w` of the coefficient group. -/
theorem bilinearExtension_sq [CharP R 2] (x : (bilinearFactorSet B).Extension) :
    x ^ 2 = FactorSet.inl (bilinearFactorSet B) (ofAdd (B.toQuadraticMap x.right.toAdd)) := by
  rw [bilinearExtension_pow_char 2, Nat.choose_self, one_nsmul, toQuadraticMap_apply]

/-! ### The order -/

/-- The order of the Heisenberg group of `B : W × W → C` is the product of the orders of `C` and
of `W`. -/
theorem natCard_bilinearExtension :
    Nat.card (bilinearFactorSet B).Extension = Nat.card C * Nat.card W := by
  rw [FactorSet.Extension.natCard, Nat.card_congr toAdd, Nat.card_congr toAdd]

/-! ### The quotient by the centre -/

/-- **The quotient of the Heisenberg group of `B` by its centre is `W`**, when the skew part
`B - Bᵀ` is left-separating: the isomorphism is induced by the projection `(t, w) ↦ w`, and its
inverse sends `w` to the class of `(0, w)`. -/
def quotientCenterEquiv (hB : (B - B.flip).SeparatingLeft) :
    (bilinearFactorSet B).Extension ⧸ center (bilinearFactorSet B).Extension ≃*
      Multiplicative W :=
  (QuotientGroup.quotientMulEquivOfEq ((bilinearExtension_center_eq_range_iff.2 hB).trans
    (FactorSet.range_inl_eq_ker_rightHom _))).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (FactorSet.rightHom (bilinearFactorSet B))
      (fun w ↦ ⟨1, w⟩) fun _ ↦ FactorSet.rightHom_apply _ _)

@[simp]
theorem quotientCenterEquiv_mk (hB : (B - B.flip).SeparatingLeft)
    (x : (bilinearFactorSet B).Extension) :
    quotientCenterEquiv hB (x : _ ⧸ center (bilinearFactorSet B).Extension) = x.right := by
  simp [quotientCenterEquiv]

@[simp]
theorem quotientCenterEquiv_symm_apply (hB : (B - B.flip).SeparatingLeft)
    (w : Multiplicative W) :
    (quotientCenterEquiv hB).symm w =
      ((⟨1, w⟩ : (bilinearFactorSet B).Extension) : _ ⧸ center (bilinearFactorSet B).Extension) :=
  (rfl)

/-! ### The extraspecial criterion -/

/-- **The Heisenberg group of a bilinear map is extraspecial** for the prime `p`, when the
coefficients have characteristic `p`, the coefficient group `C` has order `p`, the skew part
`B - Bᵀ` is left-separating and the space `W` is nontrivial. -/
theorem isExtraspecial_bilinearExtension {p : ℕ} [Fact p.Prime] [CharP R p] [Nontrivial W]
    (hC : Nat.card C = p) (hB : (B - B.flip).SeparatingLeft) :
    IsExtraspecial p (bilinearFactorSet B).Extension := by
  have hcenter := bilinearExtension_center_eq_range_iff.2 hB
  refine ⟨Fact.out, ?_, ?_, fun x ↦ ?_, fun htop ↦ ?_⟩
  · rw [hcenter, ← hC]
    exact Nat.card_congr
      ((MonoidHom.ofInjective (FactorSet.inl_injective _)).symm.toEquiv.trans toAdd)
  · rw [hcenter, _root_.commutator_def, commutator_le]
    exact fun x _ y _ ↦ ⟨_, bilinearExtension_commutatorElement_eq_inl.symm⟩
  · rw [hcenter, bilinearExtension_pow_char p]
    exact ⟨_, rfl⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hmem : (⟨1, ofAdd w⟩ : (bilinearFactorSet B).Extension) ∈
        center (bilinearFactorSet B).Extension := htop ▸ mem_top _
    rw [hcenter, FactorSet.mem_range_inl_iff] at hmem
    exact hw (ofAdd_eq_one.1 hmem)

/-- **When the Heisenberg group of a bilinear map is extraspecial.** Over a semiring of prime
characteristic `p`, the Heisenberg group of `B : W × W → C` is extraspecial exactly when `C` has
order `p`, the skew part `B - Bᵀ` is left-separating, and `W` is nontrivial. -/
theorem isExtraspecial_bilinearExtension_iff {p : ℕ} [Fact p.Prime] [CharP R p] :
    IsExtraspecial p (bilinearFactorSet B).Extension ↔
      Nat.card C = p ∧ (B - B.flip).SeparatingLeft ∧ Nontrivial W := by
  refine ⟨fun h ↦ ?_, fun ⟨hC, hB, _⟩ ↦ isExtraspecial_bilinearExtension hC hB⟩
  have := h.finite_center
  have hle : (FactorSet.inl (bilinearFactorSet B)).range ≤
      center (bilinearFactorSet B).Extension :=
    (FactorSet.range_inl_le_center_iff _).2 TauCeti.trivialMulDistribMulAction_smul
  have hcard : Nat.card (FactorSet.inl (bilinearFactorSet B)).range = Nat.card C :=
    Nat.card_congr ((MonoidHom.ofInjective (FactorSet.inl_injective _)).symm.toEquiv.trans toAdd)
  -- The coefficient group embeds in the centre, so its order is `1` or `p`; it is not `1`,
  -- because some commutator, a value of `B - Bᵀ`, is not trivial.
  have hC : Nat.card C = p := by
    refine ((Nat.dvd_prime h.prime).1 ?_).resolve_left fun hone ↦ ?_
    · rw [← hcard, ← h.natCard_center]
      exact card_dvd_of_le hle
    · have := (Nat.card_eq_one_iff_unique.1 hone).1
      obtain ⟨x, y, hxy⟩ := h.exists_commutatorElement_ne_one
      refine hxy ?_
      rw [bilinearExtension_commutatorElement_eq_inl, Subsingleton.elim (_ - _) (0 : C),
        ofAdd_zero, map_one]
  -- The coefficient group therefore fills the centre.
  have hcenter : center (bilinearFactorSet B).Extension =
      (FactorSet.inl (bilinearFactorSet B)).range :=
    (eq_of_le_of_card_ge hle (by rw [hcard, hC, h.natCard_center])).symm
  refine ⟨hC, bilinearExtension_center_eq_range_iff.1 hcenter, ?_⟩
  by_contra hW
  rw [not_nontrivial_iff_subsingleton] at hW
  refine h.center_ne_top (eq_top_iff.2 fun x _ ↦ ?_)
  rw [hcenter, FactorSet.mem_range_inl_iff]
  exact Subsingleton.elim _ _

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

/-! ### Characteristic two: the group of a quadratic map -/

section CharTwo

variable {R : Type*} [CommRing R] [CharP R 2] {W C : Type*} [AddCommGroup W] [Module R W]
  [AddCommGroup C] [Module R C] {B : LinearMap.BilinMap R W C}

/-- **In characteristic `2`, commutators in the Heisenberg group of `B` are the polar form of the
quadratic map of `B`**: the commutator of `(t, w)` and `(s, v)` is the element
`Q (w + v) - Q w - Q v` of the coefficient group, for `Q w = B w w`. -/
theorem bilinearExtension_commutatorElement_eq_inl_polar
    (x y : (bilinearFactorSet B).Extension) :
    ⁅x, y⁆ = FactorSet.inl (bilinearFactorSet B)
      (ofAdd (QuadraticMap.polar B.toQuadraticMap x.right.toAdd y.right.toAdd)) := by
  rw [bilinearExtension_commutatorElement_eq_inl, polar_toQuadraticMap, sub_eq_add_neg,
    neg_eq_self_of_charTwo R]

/-- **The extraspecial `2`-group of a quadratic map.** In characteristic `2`, the Heisenberg group
of `B : W × W → C`, in which squaring is the quadratic map `Q w = B w w` and commutators are its
polar form, is extraspecial exactly when `C` has order `2`, the polar form of `Q` is
left-separating, and `W` is nontrivial. -/
theorem isExtraspecial_two_bilinearExtension_iff :
    IsExtraspecial 2 (bilinearFactorSet B).Extension ↔
      Nat.card C = 2 ∧ B.toQuadraticMap.polarBilin.SeparatingLeft ∧ Nontrivial W := by
  -- In characteristic `2` the skew part `B - Bᵀ` is the polar form `B + Bᵀ`.
  have hpolar : B - B.flip = B.toQuadraticMap.polarBilin := by
    rw [polarBilin_toQuadraticMap, sub_eq_add_neg, neg_eq_self_of_charTwo R]
  rw [isExtraspecial_bilinearExtension_iff, hpolar]

end CharTwo

end TauCeti.HeisenbergGroup.Bilinear
