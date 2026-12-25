/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Sylow.Basic
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Span.Basic

/-!
# The Gassmann triple of the Fano plane

In the projective plane over the field of two elements, a point has a unique nonzero
representative. Thus the fixed-point count is the size of the kernel of the difference
from the identity, minus one. Almost-conjugacy gives the same count for projective lines.
An involution has a two-dimensional fixed space, whereas an element of order seven cannot
belong to any point stabilizer.
-/

public section

open Matrix MulAction Pointwise Module

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over the field of two elements, stabilizing a coordinate line is fixing its basis vector. -/
theorem lineStabilizer_zmod_two (i : n) :
    lineStabilizer (ZMod 2) i =
      stabilizer (GL n (ZMod 2)) (Pi.single i 1 : n → ZMod 2) := by
  ext g
  rw [lineStabilizer_def, mem_stabilizer_iff, mem_stabilizer_iff]
  refine Submodule.smul_span_singleton_eq_iff.trans ?_
  refine ⟨?_, fun h ↦ ⟨1, by simpa using h⟩⟩
  rintro ⟨c, hc⟩
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c with rfl | rfl
  · rw [zero_smul] at hc
    exact ((smul_ne_zero_iff_ne g).mpr (Pi.single_ne_zero_iff.mpr one_ne_zero) hc).elim
  · rwa [one_smul] at hc

/-- The projective permutation character over the binary field counts the nonzero vectors
in the fixed space. -/
theorem natCard_fixedBy_quotient_lineStabilizer_zmod_two (i : n) (g : GL n (ZMod 2)) :
    Nat.card (fixedBy (GL n (ZMod 2) ⧸ lineStabilizer (ZMod 2) i) g) =
      2 ^ finrank (ZMod 2) (LinearMap.ker ((g : Matrix n n (ZMod 2)).mulVecLin - 1)) - 1 := by
  let V := n → ZMod 2
  let P := Units.nonZeroSubMul (Matrix n n (ZMod 2)) V
  let e : P := ⟨Pi.single i 1, Units.mem_nonZeroSubMul.mpr
    (Pi.single_ne_zero_iff.mpr one_ne_zero)⟩
  let S := LinearMap.ker ((g : Matrix n n (ZMod 2)).mulVecLin - 1)
  rw [lineStabilizer_zmod_two, ← SubMulAction.stabilizer_of_subMul e,
    natCard_fixedBy_quotient_stabilizer]
  have hcard : Nat.card S = 2 ^ finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hn : Nat.card ((S : Set V) \ {0} : Set V) = Nat.card S - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem S.zero_mem,
      ← Nat.card_coe_set_eq]
    rfl
  rw [← hcard, ← hn]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, ?_, x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  · change g • x.val.val - x.val.val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (mem_fixedBy.mp x.property))
  · exact mem_fixedBy.mpr (Subtype.ext (sub_eq_zero.mp (LinearMap.mem_ker.mp x.property.1)))

namespace FanoPlane

local notation "F" => ZMod 2
local notation "G" => GL (Fin 3) F
local notation "V" => Fin 3 → F
local notation "M" => Matrix (Fin 3) (Fin 3) F

/-- The general linear group of the Fano plane has order 168. -/
theorem natCard_GL : Nat.card G = 168 := by
  rw [Matrix.card_GL_field (𝔽 := F) 3, ZMod.card]
  decide

/-- Both Fano permutation characters count the nonzero fixed vectors. -/
theorem fixed_counts (i : Fin 3) (g : G) :
    Nat.card (fixedBy (G ⧸ lineStabilizer F i) g) =
        2 ^ finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) - 1 ∧
      Nat.card (fixedBy (G ⧸ hyperplaneStabilizer F i) g) =
        2 ^ finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) - 1 := by
  have ha := almostConjugate_lineStabilizer_hyperplaneStabilizer (K := F) i
  rw [← Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp ha g, and_self]
  exact natCard_fixedBy_quotient_lineStabilizer_zmod_two i g

/-- The point and line stabilizers in the Fano plane form an index-seven Gassmann triple.
Both subgroups have order 24. -/
theorem gassmann (i : Fin 3) :
    (lineStabilizer F i).index = 7 ∧ (hyperplaneStabilizer F i).index = 7 ∧
    Nat.card (lineStabilizer F i) = 24 ∧ Nat.card (hyperplaneStabilizer F i) = 24 ∧
    (lineStabilizer F i).AlmostConjugate (hyperplaneStabilizer F i) ∧
    ∀ g : G, MulAut.conj g • lineStabilizer F i ≠ hyperplaneStabilizer F i := by
  have ha := almostConjugate_lineStabilizer_hyperplaneStabilizer (K := F) i
  have hi : (lineStabilizer F i).index = 7 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using index_lineStabilizer_mul (K := F) i
  have hc := (lineStabilizer F i).index_mul_card
  rw [hi, natCard_GL] at hc
  refine ⟨hi, ha.index_eq.symm.trans hi, by omega, ?_, ha,
    conj_smul_lineStabilizer_ne_hyperplaneStabilizer (by decide) i i⟩
  rw [← ha.natCard_eq]
  omega

/-- An involution in the binary general linear group of degree three has a plane of
fixed vectors. The image of its difference from the identity is contained in the kernel. -/
theorem finrank_ker_sub_one_of_orderOf_eq_two {g : G} (hg : orderOf g = 2) :
    finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) = 2 := by
  let f := (g : M).mulVecLin - 1
  have happ (v : V) : f v = g • v - v := rfl
  have hsq : g * g = 1 := by
    simpa only [hg, sq] using pow_orderOf_eq_one g
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, happ, happ, smul_sub, smul_smul, hsq, one_smul, sub_eq_zero]
    ext j
    simp only [Pi.sub_apply, CharTwo.sub_eq_add, add_comm]
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hg1 : g = 1 := by
      apply Units.ext
      apply Matrix.mulVecLin_injective
      rw [Units.val_one, Matrix.mulVecLin_one]
      exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)
    simp [hg1] at hg
  have hlt := Submodule.finrank_lt hne
  have hr := f.finrank_range_add_finrank_ker
  have hd : finrank F V = 3 := by simp
  have := Submodule.finrank_mono hle
  change finrank F (LinearMap.ker f) = 2
  omega

/-- Every involution fixes three points and three lines of the Fano plane. -/
theorem fixed_counts_of_orderOf_eq_two (i : Fin 3) {g : G} (hg : orderOf g = 2) :
    Nat.card (fixedBy (G ⧸ lineStabilizer F i) g) = 3 ∧
      Nat.card (fixedBy (G ⧸ hyperplaneStabilizer F i) g) = 3 := by
  have h := fixed_counts i g
  rw [finrank_ker_sub_one_of_orderOf_eq_two hg] at h
  exact h

/-- An element of order seven fixes neither a point nor a line of the Fano plane. -/
theorem fixed_counts_of_orderOf_eq_seven (i : Fin 3) {g : G} (hg : orderOf g = 7) :
    Nat.card (fixedBy (G ⧸ lineStabilizer F i) g) = 0 ∧
      Nat.card (fixedBy (G ⧸ hyperplaneStabilizer F i) g) = 0 := by
  obtain ⟨_, _, hc, _, ha, _⟩ := gassmann i
  rw [← Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.mp ha g, and_self]
  refine @Nat.card_of_isEmpty _ ?_
  refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [mem_fixedBy, smul_quotientGroup_mk_eq_self_iff] at hq
  have hd := (lineStabilizer F i).orderOf_dvd_natCard hq
  have he : orderOf (x⁻¹ * g * x) = orderOf g := by
    simpa [MulAut.conj_apply] using (MulAut.conj x⁻¹).orderOf_eq g
  rw [he, hg, hc] at hd
  exact (by decide : ¬7 ∣ 24) hd

/-- An element of order seven has zero-dimensional fixed space. -/
theorem finrank_ker_sub_one_of_orderOf_eq_seven {g : G} (hg : orderOf g = 7) :
    finrank F (LinearMap.ker ((g : M).mulVecLin - 1)) = 0 := by
  have h := (fixed_counts_of_orderOf_eq_seven 0 hg).1
  rw [natCard_fixedBy_quotient_lineStabilizer_zmod_two] at h
  by_contra hn
  have hp := Nat.pow_le_pow_right (n := 2) (by decide)
    (Nat.one_le_iff_ne_zero.mpr hn)
  omega

/-! ### The inverse transpose does not preserve conjugacy classes -/

open Polynomial

/-- The order-seven companion matrix of `X³ + X + 1` over the binary field. -/
def singer : G where
  val := !![0, 0, 1; 1, 0, 1; 0, 1, 0]
  inv := !![1, 1, 0; 0, 0, 1; 1, 0, 0]
  val_inv := by decide
  inv_val := by decide

/-- The last column is the negative of the low coefficients of `X³ + X + 1`. -/
theorem coe_singer : (singer : M) = Matrix.companion ![1, 1, 0] := by
  ext i j
  rw [Matrix.companion_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The companion matrix generates a Singer cycle. -/
theorem orderOf_singer : orderOf singer = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply orderOf_eq_prime
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    decide
  · intro h
    have := congrArg (fun g : G ↦ (g : M) 0 0) h
    exact (by decide : (singer : M) 0 0 ≠ ((1 : G) : M) 0 0) this

/-- Swapping the last two basis vectors conjugates the companion matrix to its transpose.
Consequently inverse transpose takes it to a conjugate of its inverse. -/
theorem isConj_inv_inverseTranspose_singer :
    IsConj singer⁻¹ (GeneralLinearGroup.inverseTranspose singer) := by
  let p : M := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
  have hp : p * p = 1 := by decide
  refine isConj_iff.mpr ⟨⟨p, p, hp, hp⟩, ?_⟩
  apply Units.ext
  change p * (↑singer⁻¹ : M) * p = _
  rw [GeneralLinearGroup.coe_inverseTranspose]
  decide

/-- Characteristic polynomial of the order-seven companion matrix. -/
theorem charpoly_singer : (singer : M).charpoly = X ^ 3 + X + 1 := by
  rw [coe_singer]
  simp [charpoly, det_fin_three, Matrix.companion_apply, CharTwo.sub_eq_add, CharTwo.neg_eq]
  ring

/-- Inverse transpose replaces the irreducible cubic by its reciprocal. -/
theorem charpoly_inverseTranspose_singer :
    (GeneralLinearGroup.inverseTranspose singer : M).charpoly = X ^ 3 + X ^ 2 + 1 := by
  rw [GeneralLinearGroup.coe_inverseTranspose, charpoly_transpose]
  change (!![1, 1, 0; 0, 0, 1; 1, 0, 0] : M).charpoly = _
  simp [charpoly, det_fin_three, CharTwo.sub_eq_add, CharTwo.neg_eq]
  ring

/-- The point-line duality interchanges distinct order-seven classes. In particular,
class preservation cannot justify equality of the two permutation characters. -/
theorem not_isConj_inverseTranspose_singer :
    ¬ IsConj singer (GeneralLinearGroup.inverseTranspose singer) := by
  intro h
  have he : (GeneralLinearGroup.inverseTranspose singer : M).charpoly =
      (singer : M).charpoly := by
    obtain ⟨a, ha⟩ := isConj_iff.mp h
    rw [← ha, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj]
  rw [charpoly_inverseTranspose_singer, charpoly_singer] at he
  have hc := congrArg (fun p : F[X] ↦ p.coeff 1) he
  simp [coeff_X_pow] at hc

/-- Squaring a Singer generator gives a conjugate. The conjugator is the Frobenius
map in the basis given by the first three powers of the polynomial root. -/
theorem isConj_singer_sq : IsConj singer (singer ^ 2) := by
  let p : M := !![1, 0, 0; 0, 0, 1; 0, 1, 1]
  let q : M := !![1, 0, 0; 0, 1, 1; 0, 1, 0]
  have hp : p * q = 1 := by decide
  have hq : q * p = 1 := by decide
  refine isConj_iff.mpr ⟨⟨p, q, hp, hq⟩, ?_⟩
  apply Units.ext
  change p * (singer : M) * q = (singer : M) ^ 2
  decide

/-- Every order-seven element is conjugate to the companion matrix or its inverse.
Indeed its cyclic subgroup is Sylow, and the nonzero exponents modulo seven split into
the doubling orbits of one and minus one. -/
theorem isConj_singer_or_inv_of_orderOf_eq_seven {g : G} (hg : orderOf g = 7) :
    IsConj g singer ∨ IsConj g singer⁻¹ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : ¬7 ^ 2 ∣ Nat.card G := by rw [natCard_GL]; decide
  obtain ⟨a, ha⟩ := exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd hs orderOf_singer hg
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_singer, Finset.mem_image] at ha
  obtain ⟨k, hk, he⟩ := ha
  have h : IsConj g (singer ^ k) := isConj_iff.mpr ⟨a, he.symm⟩
  have h2 := isConj_singer_sq
  have h4 : IsConj singer (singer ^ 4) := h2.trans (by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact h2.pow 2)
  have h7 : singer ^ 7 = 1 := orderOf_dvd_iff_pow_eq_one.mp orderOf_singer.dvd
  rw [Finset.mem_range] at hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pow_zero, isConj_one_left] at h
    simp [h] at hg
  · exact Or.inl (by simpa only [pow_one] using h)
  · exact Or.inl (h.trans h2.symm)
  · have e : singer ^ 3 = (singer ^ 4)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h7)
    rw [e] at h
    exact Or.inr (h.trans (isConj_inv_iff.mpr h4.symm))
  · exact Or.inl (h.trans h4.symm)
  · have e : singer ^ 5 = (singer ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h7)
    rw [e] at h
    exact Or.inr (h.trans (isConj_inv_iff.mpr h2.symm))
  · have e : singer ^ 6 = singer⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h7)
    exact Or.inr (e ▸ h)

/-- Inverse transpose exchanges the two conjugacy classes of order seven, sending each
element to a conjugate of its inverse, never to a conjugate of itself. -/
theorem inverseTranspose_of_orderOf_eq_seven {g : G} (hg : orderOf g = 7) :
    IsConj g⁻¹ (GeneralLinearGroup.inverseTranspose g) ∧
      ¬ IsConj g (GeneralLinearGroup.inverseTranspose g) := by
  let θ := (GeneralLinearGroup.inverseTranspose : G ≃* G)
  have step (x : G) (h : IsConj x singer) : IsConj x⁻¹ (θ x) ∧ ¬ IsConj x (θ x) := by
    have hm : IsConj (θ x) (θ singer) := θ.toMonoidHom.map_isConj h
    exact ⟨(isConj_inv_iff.mpr h).trans (isConj_inv_inverseTranspose_singer.trans hm.symm),
      fun hx ↦ not_isConj_inverseTranspose_singer (h.symm.trans (hx.trans hm))⟩
  rcases isConj_singer_or_inv_of_orderOf_eq_seven hg with h | h
  · exact step g h
  · have hi : IsConj g⁻¹ singer := by simpa only [inv_inv] using isConj_inv_iff.mpr h
    have hs := step g⁻¹ hi
    rw [map_inv, isConj_inv_iff, isConj_inv_iff] at hs
    exact hs

end FanoPlane

end TauCeti
