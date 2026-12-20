/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Data.Sym.Sym2
public import TauCeti.Algebra.Jordan.Peirce
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.Spectral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import TauCeti.Algebra.DirectSum.Internal

/-!
# Peirce decomposition of a complete system of idempotents

Given a complete system `c : ι → J` of nonzero pairwise orthogonal idempotents in a unital
commutative Jordan algebra over a commutative ring `R` with `2` invertible, the left multiplication
operators `L_(c i)` commute and sum to the identity, and `J` decomposes as an internal direct sum
over unordered pairs `s : Sym2 ι` of the Peirce blocks `TauCeti.Jordan.peirceBlock R c s`:

* `peirceBlock R c s(i, i) = peirceSpace R (c i) 1`,
* `peirceBlock R c s(i, j) = peirceSpace R (c i) ⅟2 ⊓ peirceSpace R (c j) ⅟2` for `i ≠ j`.

The projection onto `s(i, i)` is `peirceOne R (c i)` and the projection onto `s(i, j)` for `i ≠ j`
is `peirceHalf R (c i) ∘ₗ peirceHalf R (c j) = 4 • (L_(c i) ∘ₗ L_(c j))`.

We establish the complete Faraut–Korányi multiplication table for these blocks, the action of
`L_x` and `2 L_x² - L_(x²)` for `x = ∑ i, a i • c i`, orthogonality of distinct blocks for every
associative bilinear form, and the identification of the Peirce spaces of any partial sum
`∑ i ∈ S, c i`.

The spanning residual argument and block multiplication rules are adapted from Bryan Ehrlich's
`euclidean-jordan` (`EuclideanJordan/Block.lean`, `FramePeirce.lean`, `FramePeirceMul.lean`).

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem IV.2.1.
-/

public section

noncomputable section

namespace TauCeti.Jordan

/-! ## Commutation of operators and projections for orthogonal idempotents -/

section CommuteProj

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J]

/-- If `L_q` commutes with `L_p`, it commutes with the `1`-Peirce projection of `p`. -/
theorem mul_peirceOne_comm {p q : J} (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p))
    (x : J) : q * peirceOne R p x = peirceOne R p (q * x) := by
  have hc (w : J) : q * (p * w) = p * (q * w) := LinearMap.congr_fun h w
  simp only [peirceOne_apply, mul_sub, mul_smul_comm, hc]

/-- If `L_q` commutes with `L_p`, it commutes with the half-Peirce projection of `p`. -/
theorem mul_peirceHalf_comm {p q : J} (h : Commute (LinearMap.mulLeft R q) (LinearMap.mulLeft R p))
    (x : J) : q * peirceHalf R p x = peirceHalf R p (q * x) := by
  have hc (w : J) : q * (p * w) = p * (q * w) := LinearMap.congr_fun h w
  simp only [peirceHalf_apply, mul_sub, mul_smul_comm, hc]

end CommuteProj

section Orthogonal

variable {R J : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

/-- Left multiplication operators of orthogonal idempotents commute. -/
theorem commute_mulLeft_of_orthogonal {p q : J} (hp : IsIdempotentElem p) (hpq : p * q = 0) :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R q) := by
  ext w
  exact mul_left_comm_of_mem_peirceSpace_one_or_zero (R := R) hp.eq
    (Or.inr (mem_peirceSpace.mpr (by simpa using hpq))) w

/-- For orthogonal idempotents `p` and `q`, `L_q` commutes with `peirceOne R p`. -/
theorem mul_peirceOne_comm_of_orthogonal {p q : J} (hq : IsIdempotentElem q) (hpq : p * q = 0)
    (x : J) : q * peirceOne R p x = peirceOne R p (q * x) :=
  mul_peirceOne_comm (commute_mulLeft_of_orthogonal hq (mul_comm p q ▸ hpq)) x

/-- For orthogonal idempotents `p` and `q`, `L_q` commutes with `peirceHalf R p`. -/
theorem mul_peirceHalf_comm_of_orthogonal {p q : J} (hq : IsIdempotentElem q) (hpq : p * q = 0)
    (x : J) : q * peirceHalf R p x = peirceHalf R p (q * x) :=
  mul_peirceHalf_comm (commute_mulLeft_of_orthogonal hq (mul_comm p q ▸ hpq)) x

/-- For orthogonal idempotents `p` and `q`, `peirceHalf R q` and `peirceHalf R p` commute. -/
theorem peirceHalf_peirceHalf_comm {p q : J} (hq : IsIdempotentElem q) (hpq : p * q = 0)
    (x : J) : peirceHalf R q (peirceHalf R p x) = peirceHalf R p (peirceHalf R q x) := by
  have hc (w : J) : q * peirceHalf R p w = peirceHalf R p (q * w) :=
    mul_peirceHalf_comm_of_orthogonal hq hpq w
  calc peirceHalf R q (peirceHalf R p x)
      = (4 : R) • (q * peirceHalf R p x) - (4 : R) • (q * (q * peirceHalf R p x)) :=
        peirceHalf_apply q _
    _ = peirceHalf R p ((4 : R) • (q * x) - (4 : R) • (q * (q * x))) := by
        simp only [hc, map_sub, map_smul]
    _ = peirceHalf R p (peirceHalf R q x) := by rw [← peirceHalf_apply]

/-- For orthogonal elements with `p` idempotent, `peirceOne R p` annihilates `peirceHalf R q`. -/
theorem peirceOne_peirceHalf_of_orthogonal {p q : J} (hp : IsIdempotentElem p)
    (hpq : p * q = 0) (x : J) : peirceOne R p (peirceHalf R q x) = 0 := by
  have hc (w : J) : p * peirceHalf R q w = peirceHalf R q (p * w) :=
    mul_peirceHalf_comm_of_orthogonal hp (mul_comm p q ▸ hpq) w
  have hcomm : peirceOne R p (peirceHalf R q x) = peirceHalf R q (peirceOne R p x) := by
    calc peirceOne R p (peirceHalf R q x)
        = (2 : R) • (p * (p * peirceHalf R q x)) - p * peirceHalf R q x := peirceOne_apply p _
      _ = peirceHalf R q ((2 : R) • (p * (p * x)) - p * x) := by
          simp only [hc, map_sub, map_smul]
      _ = peirceHalf R q (peirceOne R p x) := by rw [← peirceOne_apply]
  rw [hcomm]
  refine peirceHalf_of_mem_peirceSpace_zero (mem_peirceSpace.mpr ?_)
  rw [zero_smul, mul_comm]
  exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero hp.eq
    (peirceOne_mem_peirceSpace hp.eq x) (mem_peirceSpace.mpr (by simpa using hpq))

/-- For orthogonal idempotents `p` and `q`, the joint half-projection
`peirceHalf R p ∘ peirceHalf R q` equals `4 • (L_p ∘ L_q)`. -/
theorem peirceHalf_comp_peirceHalf_eq_four_smul {p q : J} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : p * q = 0) :
    peirceHalf R p ∘ₗ peirceHalf R q =
      (4 : R) • (LinearMap.mulLeft R p ∘ₗ LinearMap.mulLeft R q) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
  have hsplit : x = peirceOne R q x + peirceHalf R q x + peirceZero R q x :=
    (peirceOne_add_peirceHalf_add_peirceZero (R := R) q x).symm
  have hq1 : q * peirceOne R q x = peirceOne R q x := by
    simpa using mem_peirceSpace.mp (peirceOne_mem_peirceSpace (R := R) hq.eq x)
  have hqh : q * peirceHalf R q x = ⅟(2 : R) • peirceHalf R q x :=
    mem_peirceSpace.mp (peirceHalf_mem_peirceSpace (R := R) hq.eq x)
  have hq0 : q * peirceZero R q x = 0 := by
    simpa using mem_peirceSpace.mp (peirceZero_mem_peirceSpace (R := R) hq.eq x)
  have hpq1 : p * peirceOne R q x = 0 := by
    rw [mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R) hq.eq
      (peirceOne_mem_peirceSpace (R := R) hq.eq x)
      (mem_peirceSpace.mpr (by simpa [mul_comm] using hpq))
  have h42 : (4 : R) * ⅟(2 : R) = 2 := by
    have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
    calc (4 : R) * ⅟(2 : R) = 2 * (2 * ⅟(2 : R)) := by ring
      _ = 2 := by rw [ht, mul_one]
  have hqx : q * x = peirceOne R q x + ⅟(2 : R) • peirceHalf R q x := by
    conv_lhs => rw [hsplit]
    rw [mul_add, mul_add, hq1, hqh, hq0, add_zero]
  have h4 : (4 : R) • (p * (q * x)) = (2 : R) • (p * peirceHalf R q x) := by
    rw [hqx, mul_add, hpq1, zero_add, mul_smul_comm, smul_smul, h42]
  rw [h4]
  set y := peirceHalf R q x
  have hy1 : peirceOne R p y = 0 := peirceOne_peirceHalf_of_orthogonal hp hpq x
  have hysplit : y = peirceHalf R p y + peirceZero R p y := by
    have h := peirceOne_add_peirceHalf_add_peirceZero (R := R) p y
    rw [hy1, zero_add] at h
    exact h.symm
  have hph : p * peirceHalf R p y = ⅟(2 : R) • peirceHalf R p y :=
    mem_peirceSpace.mp (peirceHalf_mem_peirceSpace (R := R) hp.eq y)
  have hp0 : p * peirceZero R p y = 0 := by
    simpa using mem_peirceSpace.mp (peirceZero_mem_peirceSpace (R := R) hp.eq y)
  conv_rhs => rw [hysplit]
  rw [mul_add, hph, hp0, add_zero, smul_smul, mul_invOf_self, one_smul]

end Orthogonal

/-! ## Peirce blocks of a complete system -/

section Blocks

variable {ι R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]

section Defs

variable [Invertible (2 : R)]

variable (R) in
/-- The raw Peirce block `J_ij` of a family `c : ι → J`: `peirceSpace R (c i) 1` on the diagonal
`i = j`, and `peirceSpace R (c i) ⅟2 ⊓ peirceSpace R (c j) ⅟2` off the diagonal. -/
@[expose] def peirceBlockRaw [DecidableEq ι] (c : ι → J) (i j : ι) : Submodule R J :=
  if i = j then peirceSpace R (c i) 1
  else peirceSpace R (c i) ⅟(2 : R) ⊓ peirceSpace R (c j) ⅟(2 : R)

theorem peirceBlockRaw_comm [DecidableEq ι] (c : ι → J) (i j : ι) :
    peirceBlockRaw R c i j = peirceBlockRaw R c j i := by
  unfold peirceBlockRaw
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, inf_comm]

variable (R) in
/-- The Peirce block `J_s` indexed by an unordered pair `s : Sym2 ι`. -/
@[expose] def peirceBlock [DecidableEq ι] (c : ι → J) : Sym2 ι → Submodule R J :=
  Sym2.lift ⟨peirceBlockRaw R c, peirceBlockRaw_comm c⟩

theorem peirceBlock_mk [DecidableEq ι] (c : ι → J) (i j : ι) :
    peirceBlock R c s(i, j) = peirceBlockRaw R c i j := rfl

@[simp]
theorem peirceBlock_diag [DecidableEq ι] (c : ι → J) (i : ι) :
    peirceBlock R c s(i, i) = peirceSpace R (c i) 1 := by
  simp [peirceBlock_mk, peirceBlockRaw]

theorem peirceBlock_off [DecidableEq ι] (c : ι → J) {i j : ι} (hij : i ≠ j) :
    peirceBlock R c s(i, j) = peirceSpace R (c i) ⅟(2 : R) ⊓ peirceSpace R (c j) ⅟(2 : R) := by
  simp [peirceBlock_mk, peirceBlockRaw, hij]

theorem mem_peirceBlock_diag [DecidableEq ι] {c : ι → J} {i : ι} {x : J} :
    x ∈ peirceBlock R c s(i, i) ↔ c i * x = x := by
  rw [peirceBlock_diag]
  simp

theorem mem_peirceBlock_off [DecidableEq ι] {c : ι → J} {i j : ι} (hij : i ≠ j) {x : J} :
    x ∈ peirceBlock R c s(i, j) ↔ c i * x = ⅟(2 : R) • x ∧ c j * x = ⅟(2 : R) • x := by
  simp [peirceBlock_off c hij]

end Defs

variable (R) in
/-- The Peirce block projection onto `J_ij`: `peirceOne R (c i)` on the diagonal and
`4 • (L_(c i) ∘ₗ L_(c j))` off the diagonal. -/
def peirceBlockProj [DecidableEq ι] (c : ι → J) (i j : ι) : Module.End R J :=
  if i = j then peirceOne R (c i)
  else (4 : R) • (LinearMap.mulLeft R (c i) ∘ₗ LinearMap.mulLeft R (c j))

@[simp]
theorem peirceBlockProj_diag [DecidableEq ι] (c : ι → J) (i : ι) :
    peirceBlockProj R c i i = peirceOne R (c i) := by
  simp [peirceBlockProj]

theorem peirceBlockProj_off [DecidableEq ι] (c : ι → J) {i j : ι} (hij : i ≠ j) :
    peirceBlockProj R c i j =
      (4 : R) • (LinearMap.mulLeft R (c i) ∘ₗ LinearMap.mulLeft R (c j)) := by
  simp [peirceBlockProj, hij]

/-- For a complete system `c`, the multiplication operators `L_(c i)` sum to the identity. -/
theorem sum_mulLeft_eq_id [Fintype ι] {c : ι → J} (hc : IsCompleteSystem c) :
    ∑ i, LinearMap.mulLeft R (c i) = LinearMap.id := by
  ext x
  simp [← Finset.sum_mul, hc.sum_eq_one]

section Complete

variable [Fintype ι] [Invertible (2 : R)] [IsCommJordan J] {c : ι → J}

/-- For a complete system `c`, the multiplication operators `L_(c i)` pairwise commute. -/
theorem commute_mulLeft_of_isCompleteSystem (hc : IsCompleteSystem c) (i j : ι) :
    Commute (LinearMap.mulLeft R (c i)) (LinearMap.mulLeft R (c j)) := by
  by_cases h : i = j
  · subst h; exact Commute.refl _
  · exact commute_mulLeft_of_orthogonal (hc.isIdempotentElem i) (hc.orthogonal h)

/-- Every member of `c` outside `{i, j}` annihilates `peirceBlock R c s(i, j)`. -/
theorem mul_eq_zero_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    c k * x = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlock_diag] at hx
    rw [mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq hx
      (mem_peirceSpace.mpr (by simpa using hc.orthogonal hki.symm))
  · obtain ⟨hi, hj⟩ := (mem_peirceBlock_off hij).mp hx
    have hq : (c i + c j) * (c i + c j) = c i + c j := by
      rw [add_mul, mul_add, mul_add, (hc.isIdempotentElem i).eq, (hc.isIdempotentElem j).eq,
        hc.orthogonal hij, hc.orthogonal (Ne.symm hij), add_zero, zero_add]
    have hqx : (c i + c j) * x = x := by
      rw [add_mul, hi, hj, ← add_smul]
      have hhalf : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]
      rw [hhalf, one_smul]
    have hqk : (c i + c j) * c k = 0 := by
      rw [add_mul, hc.orthogonal hki.symm, hc.orthogonal hkj.symm, add_zero]
    rw [mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R) hq
      (mem_peirceSpace.mpr (by simpa using hqx)) (mem_peirceSpace.mpr (by simpa using hqk))

/-- Unified eigenvalue formula: on `peirceBlock R c s(i, j)`, left multiplication by `c k` acts by
the scalar `(if k = i then ⅟2 else 0) + (if k = j then ⅟2 else 0)`. -/
theorem mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j : ι} (k : ι) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    c k * x = ((if k = i then ⅟(2 : R) else 0) + (if k = j then ⅟(2 : R) else 0)) • x := by
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij
      have hhalf : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]
      simp [hhalf, (mem_peirceBlock_diag (R := R)).mp hx]
    · simp [hij, ((mem_peirceBlock_off hij).mp hx).left]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki, ((mem_peirceBlock_off (Ne.symm hki)).mp hx).right]
    · simp [hki, hkj, mul_eq_zero_of_mem_peirceBlock hc hki hkj hx]

/-- On `peirceBlock R c s(i, j)`, left multiplication by `x = ∑ k, a k • c k` acts as
multiplication by `(a i + a j) * ⅟2`. -/
theorem sum_smul_mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) {i j : ι} {y : J} (hy : y ∈ peirceBlock R c s(i, j)) :
    (∑ k, a k • c k) * y = ((a i + a j) * ⅟(2 : R)) • y := by
  rw [Finset.sum_mul]
  have hterm (k : ι) : (a k • c k) * y =
      ((if k = i then a k * ⅟(2 : R) else 0) + (if k = j then a k * ⅟(2 : R) else 0)) • y := by
    rw [mul_comm (a k • c k) y, mul_smul_comm, mul_comm y (c k), mul_of_mem_peirceBlock hc k hy,
      smul_smul, mul_add]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_mul]

private theorem quadratic_sum_smul_of_mem_peirceBlock_aux [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) {i j : ι} {y : J} (hy : y ∈ peirceBlock R c s(i, j)) :
    let x := ∑ k, a k • c k
    (2 : R) • (x * (x * y)) - (x * x) * y = (a i * a j) • y := by
  intro x
  have hsq : x * x = ∑ k, (a k * a k) • c k := by
    have : IsScalarTower R J J :=
      ⟨fun r u v ↦ by
        change (r • u) * v = r • (u * v)
        rw [mul_comm (r • u) v, mul_smul_comm, mul_comm v u]⟩
    exact hc.sum_smul_mul_sum_smul a a
  have hxy : x * y = ((a i + a j) * ⅟(2 : R)) • y := sum_smul_mul_of_mem_peirceBlock hc a hy
  have hxxy : x * (x * y) = (((a i + a j) * ⅟(2 : R)) * ((a i + a j) * ⅟(2 : R))) • y := by
    rw [hxy, mul_smul_comm, hxy, smul_smul]
  have hsqy : (x * x) * y = ((a i * a i + a j * a j) * ⅟(2 : R)) • y := by
    rw [hsq]
    exact sum_smul_mul_of_mem_peirceBlock hc (fun k ↦ a k * a k) hy
  rw [hxxy, hsqy, smul_smul, ← sub_smul]
  congr 1
  have ht : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  calc (2 : R) * ((a i + a j) * ⅟(2 : R) * ((a i + a j) * ⅟(2 : R))) -
        (a i * a i + a j * a j) * ⅟(2 : R)
      = ((2 * ⅟(2 : R)) * (a i + a j) ^ 2 - (a i * a i + a j * a j)) * ⅟(2 : R) := by ring
    _ = ((a i + a j) ^ 2 - (a i * a i + a j * a j)) * ⅟(2 : R) := by rw [ht, one_mul]
    _ = (a i * a j) * (2 * ⅟(2 : R)) := by ring
    _ = a i * a j := by rw [ht, mul_one]

/-- On `peirceBlock R c s(i, j)`, the quadratic representation of `∑ k, a k • c k`
acts as multiplication by `a i * a j`. -/
theorem quadratic_sum_smul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (a : ι → R) {i j : ι} {y : J} (hy : y ∈ peirceBlock R c s(i, j)) :
    quadratic R (∑ k, a k • c k) y = (a i * a j) • y := by
  rw [quadratic_apply]
  exact quadratic_sum_smul_of_mem_peirceBlock_aux hc a hy

/-! ## Internal direct sum decomposition -/

/-- The half-space of `c k` decomposes as the sum of `peirceHalf R (c m)` over `m ≠ k`. -/
private theorem sum_peirceHalf_erase [DecidableEq ι] (hc : IsCompleteSystem c) {k : ι} {y : J}
    (hy : y ∈ peirceSpace R (c k) ⅟(2 : R)) :
    ∑ m ∈ Finset.univ.erase k, peirceHalf R (c m) y = y := by
  have hy' : c k * y = ⅟(2 : R) • y := mem_peirceSpace.mp hy
  have hone (m : ι) (hm : m ≠ k) : peirceOne R (c m) y = 0 := by
    have hcomm := mul_peirceOne_comm_of_orthogonal (R := R) (hc.isIdempotentElem k)
      (hc.orthogonal hm) y
    have h1 : c k * peirceOne R (c m) y = ⅟(2 : R) • peirceOne R (c m) y := by
      rw [hcomm, hy', map_smul]
    have h0 : c k * peirceOne R (c m) y = 0 := by
      rw [mul_comm]
      exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
        (hc.isIdempotentElem m).eq (peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem m).eq y)
        (mem_peirceSpace.mpr (by simpa using hc.orthogonal hm))
    have h2 : (2 : R) • (⅟(2 : R) • peirceOne R (c m) y) = 0 := by
      rw [← h1, h0, smul_zero]
    rwa [smul_smul, mul_invOf_self, one_smul] at h2
  have hmul (m : ι) (hm : m ≠ k) : c m * y = ⅟(2 : R) • peirceHalf R (c m) y := by
    calc c m * y
        = c m * (peirceOne R (c m) y + peirceHalf R (c m) y + peirceZero R (c m) y) := by
          rw [peirceOne_add_peirceHalf_add_peirceZero]
      _ = ⅟(2 : R) • peirceHalf R (c m) y := by
          rw [mul_add, mul_add, hone m hm, mul_zero, zero_add,
            mem_peirceSpace.mp (peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem m).eq y),
            mem_peirceSpace.mp (peirceZero_mem_peirceSpace (R := R) (hc.isIdempotentElem m).eq y),
            zero_smul, add_zero]
  have hsum : ∑ m, c m * y = y := by
    rw [← Finset.sum_mul, hc.sum_eq_one, one_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hy'] at hsum
  have hstep : ∑ m ∈ Finset.univ.erase k, c m * y =
      ⅟(2 : R) • ∑ m ∈ Finset.univ.erase k, peirceHalf R (c m) y := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ hmul m (Finset.ne_of_mem_erase hm)
  rw [hstep] at hsum
  have h2 : (2 : R) • (⅟(2 : R) • ∑ m ∈ Finset.univ.erase k, peirceHalf R (c m) y) =
      (2 : R) • (y - ⅟(2 : R) • y) := by
    rw [eq_sub_of_add_eq' hsum]
  rw [smul_smul, mul_invOf_self, one_smul, smul_sub, smul_smul, mul_invOf_self, one_smul] at h2
  rw [h2]
  module

private theorem sum_peirceOne_peirceOne (hc : IsCompleteSystem c) (k : ι) (x : J) :
    ∑ i, peirceOne R (c k) (peirceOne R (c i) x) = peirceOne R (c k) x := by
  classical
  rw [Finset.sum_eq_single k]
  · exact peirceOne_of_mem_peirceSpace_one
      (peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem k).eq x)
  · intro i _ hik
    refine peirceOne_of_mem_peirceSpace_zero (mem_peirceSpace.mpr ?_)
    rw [zero_smul, mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq
      (peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x)
      (mem_peirceSpace.mpr (by simpa using hc.orthogonal hik))
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem sum_peirceOne_peirceHalf (hc : IsCompleteSystem c) (k : ι) (x : J) :
    ∑ i, peirceOne R (c k) (peirceHalf R (c i) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : i = k
  · subst h
    exact peirceOne_of_mem_peirceSpace_invOf_two
      (peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x)
  · exact peirceOne_peirceHalf_of_orthogonal (R := R) (hc.isIdempotentElem k)
      (hc.orthogonal (Ne.symm h)) x

private theorem sum_peirceHalf_peirceOne (hc : IsCompleteSystem c) (k : ι) (x : J) :
    ∑ i, peirceHalf R (c k) (peirceOne R (c i) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : i = k
  · subst h
    exact peirceHalf_of_mem_peirceSpace_one
      (peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x)
  · refine peirceHalf_of_mem_peirceSpace_zero (mem_peirceSpace.mpr ?_)
    rw [zero_smul, mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq
      (peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x)
      (mem_peirceSpace.mpr (by simpa using hc.orthogonal h))

private theorem sum_peirceHalf_peirceHalf (hc : IsCompleteSystem c) (k : ι) (x : J) :
    ∑ i, peirceHalf R (c k) (peirceHalf R (c i) x) = (2 : R) • peirceHalf R (c k) x := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hself : peirceHalf R (c k) (peirceHalf R (c k) x) = peirceHalf R (c k) x :=
    peirceHalf_of_mem_peirceSpace_invOf_two
      (peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem k).eq x)
  have herase : ∑ i ∈ Finset.univ.erase k, peirceHalf R (c k) (peirceHalf R (c i) x) =
      peirceHalf R (c k) x := by
    rw [Finset.sum_congr rfl fun i hi ↦
      peirceHalf_peirceHalf_comm (R := R) (hc.isIdempotentElem k)
        (hc.orthogonal (Finset.ne_of_mem_erase hi)) x]
    exact sum_peirceHalf_erase hc
      (peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem k).eq x)
  rw [hself, herase]
  module

/-- Residual spanning identity:
`x = ∑ i, peirceOne R (c i) x + ⅟2 • ∑ i, peirceHalf R (c i) x`. -/
private theorem completeSystem_peirce_span (hc : IsCompleteSystem c) (x : J) :
    x = ∑ i, peirceOne R (c i) x + ⅟(2 : R) • ∑ i, peirceHalf R (c i) x := by
  let z := x - ∑ i, peirceOne R (c i) x - ⅟(2 : R) • ∑ i, peirceHalf R (c i) x
  have hA (k : ι) : peirceOne R (c k) z = 0 := by
    simp only [z, map_sub, map_smul, map_sum, sum_peirceOne_peirceOne hc k x,
      sum_peirceOne_peirceHalf hc k x, smul_zero, sub_self]
  have hB (k : ι) : peirceHalf R (c k) z = 0 := by
    simp only [z, map_sub, map_smul, map_sum, sum_peirceHalf_peirceOne hc k x,
      sum_peirceHalf_peirceHalf hc k x, sub_zero, smul_smul]
    rw [invOf_mul_self, one_smul, sub_self]
  have hz0 : z = 0 := by
    have hzero (k : ι) : c k * z = 0 := by
      have hs := peirceOne_add_peirceHalf_add_peirceZero (R := R) (c k) z
      rw [hA k, hB k, zero_add, zero_add] at hs
      rw [← hs]
      have hz := peirceZero_mem_peirceSpace (R := R) (hc.isIdempotentElem k).eq z
      simpa using mem_peirceSpace.mp hz
    have hsum : (∑ k, c k) * z = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun k _ ↦ hzero k
    rwa [hc.sum_eq_one, one_mul] at hsum
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact hz0)

/-- The block projection `peirceBlockProj R c i j` acts as the identity on
`peirceBlock R c s(i, j)`. -/
theorem peirceBlockProj_apply_of_mem [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι} {x : J}
    (hx : x ∈ peirceBlock R c s(i, j)) : peirceBlockProj R c i j x = x := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlock_diag] at hx
    rw [peirceBlockProj_diag]
    exact peirceOne_of_mem_peirceSpace_one hx
  · rw [peirceBlockProj_off c hij]
    rw [← peirceHalf_comp_peirceHalf_eq_four_smul (R := R) (hc.isIdempotentElem i)
      (hc.isIdempotentElem j) (hc.orthogonal hij)]
    obtain ⟨hi, hj⟩ := (mem_peirceBlock_off hij).mp hx
    rw [LinearMap.comp_apply, peirceHalf_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr hj),
      peirceHalf_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr hi)]

/-- The block projection `peirceBlockProj R c a b` annihilates every other block
`s(i, j) ≠ s(a, b)`. -/
theorem peirceBlockProj_apply_of_ne [DecidableEq ι] (hc : IsCompleteSystem c)
    {a b i j : ι} (hne : s(i, j) ≠ s(a, b)) {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    peirceBlockProj R c a b x = 0 := by
  by_cases hab : a = b
  · subst hab
    rw [peirceBlockProj_diag]
    have h := mul_of_mem_peirceBlock hc a hx
    by_cases hai : a = i
    · subst hai
      have haj : a ≠ j := fun h' ↦ hne (by subst h'; rfl)
      simp only [ite_true, haj, ite_false, add_zero] at h
      exact peirceOne_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr h)
    · by_cases haj : a = j
      · subst haj
        simp only [hai, ite_true, ite_false, zero_add] at h
        exact peirceOne_of_mem_peirceSpace_invOf_two (mem_peirceSpace.mpr h)
      · simp only [hai, haj, ite_false, add_zero, zero_smul] at h
        exact peirceOne_of_mem_peirceSpace_zero (mem_peirceSpace.mpr (by simpa using h))
  · rw [peirceBlockProj_off c hab, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
    have hnot : (a ≠ i ∧ a ≠ j) ∨ (b ≠ i ∧ b ≠ j) := by
      by_contra h
      push Not at h
      by_cases hai : a = i
      · by_cases hbi : b = i
        · exact hab (hai.trans hbi.symm)
        · exact hne (by subst hai; rw [h.right hbi])
      · have haj : a = j := h.left hai
        by_cases hbi : b = i
        · exact hne (by subst haj; subst hbi; exact Sym2.eq_swap)
        · exact hab (haj.trans (h.right hbi).symm)
    rcases hnot with ⟨hai, haj⟩ | ⟨hbi, hbj⟩
    · have hcomm : c a * (c b * x) = c b * (c a * x) :=
        LinearMap.congr_fun (commute_mulLeft_of_isCompleteSystem (R := R) hc a b) x
      rw [hcomm]
      simp [mul_eq_zero_of_mem_peirceBlock hc hai haj hx]
    · simp [mul_eq_zero_of_mem_peirceBlock hc hbi hbj hx]

/-- The block projection `peirceBlockProj R c i j` takes values in `peirceBlock R c s(i, j)`. -/
theorem peirceBlockProj_mem [DecidableEq ι] (hc : IsCompleteSystem c) (i j : ι) (x : J) :
    peirceBlockProj R c i j x ∈ peirceBlock R c s(i, j) := by
  by_cases hij : i = j
  · subst hij
    rw [peirceBlockProj_diag, peirceBlock_diag]
    exact peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x
  · rw [peirceBlockProj_off c hij,
      ← peirceHalf_comp_peirceHalf_eq_four_smul (R := R) (hc.isIdempotentElem i)
        (hc.isIdempotentElem j) (hc.orthogonal hij),
      peirceBlock_off c hij]
    refine ⟨peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq _, ?_⟩
    rw [LinearMap.comp_apply, peirceHalf_peirceHalf_comm (R := R) (hc.isIdempotentElem i)
      (hc.orthogonal (Ne.symm hij)) x]
    exact peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem j).eq _

/-- The Peirce blocks of a complete system span `J`. -/
theorem iSup_peirceBlock_eq_top [DecidableEq ι] (hc : IsCompleteSystem c) :
    ⨆ s, peirceBlock R c s = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hhalf (i : ι) : peirceHalf R (c i) x ∈ ⨆ s, peirceBlock R c s := by
    rw [← sum_peirceHalf_erase hc
      (peirceHalf_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x)]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.mem_iSup_of_mem s(m, i) ?_
    have hmi : m ≠ i := Finset.ne_of_mem_erase hm
    have := peirceBlockProj_mem (R := R) hc m i x
    rwa [peirceBlockProj_off c hmi,
      ← peirceHalf_comp_peirceHalf_eq_four_smul (R := R) (hc.isIdempotentElem m)
        (hc.isIdempotentElem i) (hc.orthogonal hmi)] at this
  rw [completeSystem_peirce_span (R := R) hc x]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ hhalf i))
  refine Submodule.mem_iSup_of_mem s(i, i) ?_
  rw [peirceBlock_diag]
  exact peirceOne_mem_peirceSpace (R := R) (hc.isIdempotentElem i).eq x

/-- The Peirce blocks of a complete system are independent. -/
theorem iSupIndep_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c) :
    iSupIndep (peirceBlock R c) := by
  intro s
  induction s using Sym2.ind with
  | _ a b =>
    have hker : ⨆ t ≠ s(a, b), peirceBlock R c t ≤ LinearMap.ker (peirceBlockProj R c a b) := by
      refine iSup_le fun t ↦ ?_
      induction t using Sym2.ind with
      | _ i j =>
        exact iSup_le fun ht y hy ↦ LinearMap.mem_ker.mpr (peirceBlockProj_apply_of_ne hc ht hy)
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [← peirceBlockProj_apply_of_mem hc hx]
    exact hker hx'

/-- **Multi-idempotent Peirce decomposition.** For a complete system `c`, `J` is the internal direct
sum of the Peirce blocks `peirceBlock R c s` over `s : Sym2 ι`. -/
theorem isInternal_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c) :
    DirectSum.IsInternal (peirceBlock R c) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_peirceBlock hc) (iSup_peirceBlock_eq_top hc)

/-! ## Faraut–Korányi block multiplication table -/

/-- `J_ii * J_ii ⊆ J_ii`. -/
theorem mul_mem_peirceBlock_diag_diag [DecidableEq ι] (hc : IsCompleteSystem c) {i : ι}
    {x y : J} (hx : x ∈ peirceBlock R c s(i, i)) (hy : y ∈ peirceBlock R c s(i, i)) :
    x * y ∈ peirceBlock R c s(i, i) := by
  rw [peirceBlock_diag] at hx hy ⊢
  exact mul_mem_peirceSpace_of_mem_one (hc.isIdempotentElem i).eq hx hy

/-- `J_ii * J_ij ⊆ J_ij` for `i ≠ j`. -/
theorem mul_mem_peirceBlock_diag_off [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι}
    (hij : i ≠ j) {x y : J} (hx : x ∈ peirceBlock R c s(i, i))
    (hy : y ∈ peirceBlock R c s(i, j)) : x * y ∈ peirceBlock R c s(i, j) := by
  have hxj : x ∈ peirceSpace R (c j) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hij.symm hij.symm hx)
  rw [peirceBlock_diag] at hx
  rw [peirceBlock_off c hij] at hy ⊢
  exact ⟨mul_mem_peirceSpace_of_mem_one (hc.isIdempotentElem i).eq hx hy.left,
    mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem j).eq hxj hy.right⟩

/-- `J_ij * J_jk ⊆ J_ik` for distinct `i, j, k`. -/
theorem mul_mem_peirceBlock_off_off [DecidableEq ι] (hc : IsCompleteSystem c) {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {x y : J}
    (hx : x ∈ peirceBlock R c s(i, j)) (hy : y ∈ peirceBlock R c s(j, k)) :
    x * y ∈ peirceBlock R c s(i, k) := by
  have hyi : y ∈ peirceSpace R (c i) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hij hik hy)
  have hxk : x ∈ peirceSpace R (c k) 0 :=
    mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hik.symm hjk.symm hx)
  rw [peirceBlock_off c hij] at hx
  rw [peirceBlock_off c hjk] at hy
  rw [peirceBlock_off c hik]
  refine ⟨?_, mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem k).eq hxk hy.right⟩
  rw [mul_comm]
  exact mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem i).eq hyi hx.left

/-- `J_ij * J_ij ⊆ J_ii ⊔ J_jj` for `i ≠ j`. -/
theorem mul_mem_peirceBlock_self_sup [DecidableEq ι] (hc : IsCompleteSystem c) {i j : ι}
    (hij : i ≠ j) {x y : J} (hx : x ∈ peirceBlock R c s(i, j))
    (hy : y ∈ peirceBlock R c s(i, j)) :
    x * y ∈ peirceBlock R c s(i, i) ⊔ peirceBlock R c s(j, j) := by
  have hsum : x * y = c i * (x * y) + c j * (x * y) := by
    have h1 : ∑ k, c k * (x * y) = x * y := by rw [← Finset.sum_mul, hc.sum_eq_one, one_mul]
    have h2 : ∑ k ∈ ({i, j} : Finset ι), c k * (x * y) = ∑ k, c k * (x * y) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hk (by simp [h])
      have hkj : k ≠ j := fun h ↦ hk (by simp [h])
      have hx0 : x ∈ peirceSpace R (c k) 0 :=
        mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hki hkj hx)
      have hy0 : y ∈ peirceSpace R (c k) 0 :=
        mem_peirceSpace.mpr (by simpa using mul_eq_zero_of_mem_peirceBlock hc hki hkj hy)
      simpa using mem_peirceSpace.mp
        (mul_mem_peirceSpace_of_mem_zero (hc.isIdempotentElem k).eq hx0 hy0)
    rw [Finset.sum_pair hij] at h2
    exact (h2.trans h1).symm
  have hmem (a : ι) (hxa : x ∈ peirceSpace R (c a) ⅟(2 : R))
      (hya : y ∈ peirceSpace R (c a) ⅟(2 : R)) : c a * (x * y) ∈ peirceBlock R c s(a, a) := by
    have hhalf :=
      peirceHalf_mul_eq_zero_of_mem_peirceSpace_invOf_two (hc.isIdempotentElem a).eq hxa hya
    rw [peirceHalf_apply, sub_eq_zero] at hhalf
    have hreg : Function.Injective (fun v : J ↦ (2 : R) • v) := fun u v huv ↦ by
      have := congrArg (fun w ↦ ⅟(2 : R) • w) huv
      simpa [smul_smul] using this
    have h4 : (2 : R) • ((2 : R) • (c a * (x * y))) =
        (2 : R) • ((2 : R) • (c a * (c a * (x * y)))) := by
      simpa [smul_smul, show (2 : R) * 2 = 4 by norm_num] using hhalf
    exact (mem_peirceBlock_diag (R := R)).mpr (hreg (hreg h4)).symm
  rw [peirceBlock_off c hij] at hx hy
  rw [hsum]
  exact Submodule.add_mem_sup (hmem i hx.left hy.left) (hmem j hx.right hy.right)

/-- `J_ij * J_kl = 0` when `{i, j}` and `{k, l}` are disjoint. -/
theorem mul_eq_zero_of_mem_peirceBlock_disjoint [DecidableEq ι] (hc : IsCompleteSystem c)
    {i j k l : ι} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    {x y : J} (hx : x ∈ peirceBlock R c s(i, j)) (hy : y ∈ peirceBlock R c s(k, l)) :
    x * y = 0 := by
  have hyi : c i * y = 0 := mul_eq_zero_of_mem_peirceBlock hc hik hil hy
  have hyj : c j * y = 0 := mul_eq_zero_of_mem_peirceBlock hc hjk hjl hy
  by_cases hij : i = j
  · subst hij
    rw [peirceBlock_diag] at hx
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq hx
      (mem_peirceSpace.mpr (by simpa using hyi))
  · obtain ⟨hxi, hxj⟩ := (mem_peirceBlock_off hij).mp hx
    have hq : (c i + c j) * (c i + c j) = c i + c j := by
      rw [add_mul, mul_add, mul_add, (hc.isIdempotentElem i).eq, (hc.isIdempotentElem j).eq,
        hc.orthogonal hij, hc.orthogonal (Ne.symm hij), add_zero, zero_add]
    have hqx : (c i + c j) * x = x := by
      rw [add_mul, hxi, hxj, ← add_smul]
      have hhalf : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]
      rw [hhalf, one_smul]
    have hqy : (c i + c j) * y = 0 := by rw [add_mul, hyi, hyj, add_zero]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R) hq
      (mem_peirceSpace.mpr (by simpa using hqx)) (mem_peirceSpace.mpr (by simpa using hqy))

/-! ## Orthogonality for associative bilinear forms -/

omit [Fintype ι] in
private theorem eq_zero_of_peirceEig_eq [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module R M]
    {i j k l : ι} (hst : s(i, j) ≠ s(k, l)) {v : M}
    (hpair : ∀ m : ι,
      ((if m = i then ⅟(2 : R) else 0) + (if m = j then ⅟(2 : R) else 0)) • v =
        ((if m = k then ⅟(2 : R) else 0) + (if m = l then ⅟(2 : R) else 0)) • v) :
    v = 0 := by
  have hcancel_half (h : ⅟(2 : R) • v = 0) : v = 0 := by
    simpa [smul_smul] using congrArg ((2 : R) • ·) h
  have h21 : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]
  have h1h (hm : (1 : R) • v = ⅟(2 : R) • v) : v = 0 := by
    apply hcancel_half
    rw [← sub_eq_zero, ← sub_smul] at hm
    rwa [show (1 : R) - ⅟(2 : R) = ⅟(2 : R) by rw [← h21, add_sub_cancel_left]] at hm
  by_cases hik : i = k
  · subst hik
    have hjl : j ≠ l := fun h ↦ hst (by subst h; rfl)
    have hm := hpair j
    by_cases hji : j = i
    · subst hji; simp only [ite_true, h21, hjl, ite_false, add_zero] at hm; exact h1h hm
    · simp only [hji, ite_true, ite_false, zero_add, hjl, add_zero, zero_smul] at hm
      exact hcancel_half hm
  · by_cases hil : i = l
    · subst hil
      have hjk : j ≠ k := fun h ↦ hst (by subst h; exact Sym2.eq_swap)
      have hm := hpair j
      by_cases hji : j = i
      · subst hji; simp only [ite_true, h21, hjk, ite_false, zero_add] at hm; exact h1h hm
      · simp only [hji, ite_true, ite_false, zero_add, hjk, add_zero, zero_smul] at hm
        exact hcancel_half hm
    · have hm := hpair i
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, h21, hik, hil, ite_false, add_zero, zero_smul, one_smul] at hm
        exact hm
      · simp only [ite_true, hij, hik, hil, ite_false, add_zero, zero_smul] at hm
        exact hcancel_half hm

/-- Distinct Peirce blocks of a complete system are orthogonal for every associative bilinear
form `B : J →ₗ[R] J →ₗ[R] M`. -/
theorem associativeForm_eq_zero_of_mem_peirceBlock_ne [DecidableEq ι] (hc : IsCompleteSystem c)
    {M : Type*} [AddCommGroup M] [Module R M] (B : J →ₗ[R] J →ₗ[R] M)
    (hB : ∀ a b d, B (a * b) d = B b (a * d))
    {s t : Sym2 ι} (hst : s ≠ t) {x y : J}
    (hx : x ∈ peirceBlock R c s) (hy : y ∈ peirceBlock R c t) : B x y = 0 := by
  induction s using Sym2.ind with
  | _ i j =>
    induction t using Sym2.ind with
    | _ k l =>
      refine eq_zero_of_peirceEig_eq (R := R) hst fun m ↦ ?_
      calc _ = B (c m * x) y := by
            rw [mul_of_mem_peirceBlock hc m hx, map_smul, LinearMap.smul_apply]
        _ = B x (c m * y) := hB (c m) x y
        _ = _ := by rw [mul_of_mem_peirceBlock hc m hy, map_smul]

/-! ## Peirce spaces of a partial sum of a complete system -/

section Subsum

/-- On `peirceBlock R c s(i, j)`, left multiplication by the partial sum `∑ k ∈ S, c k` acts by
`(if i ∈ S then ⅟2 else 0) + (if j ∈ S then ⅟2 else 0)`. -/
theorem sum_mem_mul_of_mem_peirceBlock [DecidableEq ι] (hc : IsCompleteSystem c)
    (S : Finset ι) {i j : ι} {x : J} (hx : x ∈ peirceBlock R c s(i, j)) :
    (∑ k ∈ S, c k) * x =
      ((if i ∈ S then ⅟(2 : R) else 0) + (if j ∈ S then ⅟(2 : R) else 0)) • x := by
  rw [Finset.sum_mul]
  have hterm (k : ι) : c k * x =
      ((if k = i then ⅟(2 : R) else 0) + (if k = j then ⅟(2 : R) else 0)) • x :=
    mul_of_mem_peirceBlock hc k hx
  simp_rw [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem peirceSpace_subsum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι)
    (ν₀ : Fin 3) (P : Sym2 ι → Prop)
    (hP : ∀ s, P s → peirceBlock R c s ≤ peirceSpaces R (∑ k ∈ S, c k) ν₀)
    (hQ : ∀ s, ¬ P s → ∃ ν : Fin 3, ν ≠ ν₀ ∧
      peirceBlock R c s ≤ peirceSpaces R (∑ k ∈ S, c k) ν) :
    peirceSpaces R (∑ k ∈ S, c k) ν₀ = ⨆ s, ⨆ (_ : P s), peirceBlock R c s := by
  classical
  refine le_antisymm ?_ (iSup_le fun s ↦ iSup_le fun hs ↦ hP s hs)
  intro x hx
  have hxtop : x ∈ ⨆ s, peirceBlock R c s := by rw [iSup_peirceBlock_eq_top hc]; trivial
  have hsplit : ⨆ s, peirceBlock R c s =
      (⨆ s, ⨆ (_ : P s), peirceBlock R c s) ⊔ (⨆ s, ⨆ (_ : ¬ P s), peirceBlock R c s) := by
    refine le_antisymm (iSup_le fun s ↦ ?_) (sup_le (iSup_le fun s ↦ iSup_le fun _ ↦ le_iSup _ s)
      (iSup_le fun s ↦ iSup_le fun _ ↦ le_iSup _ s))
    by_cases hs : P s
    · exact le_sup_of_le_left (le_iSup₂_of_le s hs le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le s hs le_rfl)
  rw [hsplit, Submodule.mem_sup] at hxtop
  obtain ⟨u, hu, v, hv, rfl⟩ := hxtop
  have huμ : u ∈ peirceSpaces R (∑ k ∈ S, c k) ν₀ :=
    (iSup_le fun s ↦ iSup_le fun hs ↦ hP s hs) hu
  have hvμ : v ∈ peirceSpaces R (∑ k ∈ S, c k) ν₀ := by
    have : u + v - u ∈ peirceSpaces R (∑ k ∈ S, c k) ν₀ := Submodule.sub_mem _ hx huμ
    simpa using this
  have hv_other : v ∈ ⨆ ν ≠ ν₀, peirceSpaces R (∑ k ∈ S, c k) ν := by
    have hle : (⨆ s, ⨆ (_ : ¬ P s), peirceBlock R c s) ≤
        ⨆ ν ≠ ν₀, peirceSpaces R (∑ k ∈ S, c k) ν :=
      iSup_le fun s ↦ iSup_le fun hs ↦ by
        obtain ⟨ν, hνne, hle⟩ := hQ s hs
        exact le_iSup₂_of_le ν hνne hle
    exact hle hv
  have hdisj := peirceSpaces_iSupIndep (R := R) (∑ k ∈ S, c k) ν₀
  rw [Submodule.disjoint_def] at hdisj
  have hv0 : v = 0 := hdisj v hvμ hv_other
  simpa [hv0] using hu

private theorem peirceBlock_le_peirceSpaces_sum [DecidableEq ι] (hc : IsCompleteSystem c)
    (S : Finset ι) (i j : ι) :
    (i ∈ S → j ∈ S → peirceBlock R c s(i, j) ≤ peirceSpaces R (∑ k ∈ S, c k) 0) ∧
    (i ∈ S → j ∉ S → peirceBlock R c s(i, j) ≤ peirceSpaces R (∑ k ∈ S, c k) 1) ∧
    (i ∉ S → j ∈ S → peirceBlock R c s(i, j) ≤ peirceSpaces R (∑ k ∈ S, c k) 1) ∧
    (i ∉ S → j ∉ S → peirceBlock R c s(i, j) ≤ peirceSpaces R (∑ k ∈ S, c k) 2) := by
  have h21 : ⅟(2 : R) + ⅟(2 : R) = 1 := by rw [← two_mul, mul_invOf_self]
  refine ⟨fun hi hj x hx ↦ ?_, fun hi hj x hx ↦ ?_, fun hi hj x hx ↦ ?_, fun hi hj x hx ↦ ?_⟩
  · rw [peirceSpaces_zero, mem_peirceSpace, sum_mem_mul_of_mem_peirceBlock hc S hx]
    simp [hi, hj, h21]
  · rw [peirceSpaces_one, mem_peirceSpace, sum_mem_mul_of_mem_peirceBlock hc S hx]
    simp [hi, hj]
  · rw [peirceSpaces_one, mem_peirceSpace, sum_mem_mul_of_mem_peirceBlock hc S hx]
    simp [hi, hj]
  · rw [peirceSpaces_two, mem_peirceSpace, sum_mem_mul_of_mem_peirceBlock hc S hx]
    simp [hi, hj]

/-- The `1`-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
`i, j ∈ S`. -/
theorem peirceSpace_one_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) 1 =
      ⨆ s, ⨆ (_ : ∀ i ∈ s, i ∈ S), peirceBlock R c s := by
  rw [← peirceSpaces_zero]
  refine peirceSpace_subsum_eq hc S 0 (fun s ↦ ∀ i ∈ s, i ∈ S) ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨h00, -, -, -⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      exact h00 (hs i (Sym2.mem_mk_left i j)) (hs j (Sym2.mem_mk_right i j))
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨-, h10, h01, h22⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      by_cases hi : i ∈ S
      · have hj : j ∉ S := fun hj ↦ hs fun k hk ↦ by
          rcases Sym2.mem_iff.mp hk with rfl | rfl <;> assumption
        exact ⟨1, by decide, h10 hi hj⟩
      · by_cases hj : j ∈ S
        · exact ⟨1, by decide, h01 hi hj⟩
        · exact ⟨2, by decide, h22 hi hj⟩

/-- The `0`-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
`i, j ∉ S`. -/
theorem peirceSpace_zero_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) 0 =
      ⨆ s, ⨆ (_ : ∀ i ∈ s, i ∉ S), peirceBlock R c s := by
  rw [← peirceSpaces_two]
  refine peirceSpace_subsum_eq hc S 2 (fun s ↦ ∀ i ∈ s, i ∉ S) ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨-, -, -, h22⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      exact h22 (hs i (Sym2.mem_mk_left i j)) (hs j (Sym2.mem_mk_right i j))
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨h00, h10, h01, -⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · exact ⟨0, by decide, h00 hi hj⟩
        · exact ⟨1, by decide, h10 hi hj⟩
      · have hj : j ∈ S := by
          by_contra hj
          exact hs fun k hk ↦ by rcases Sym2.mem_iff.mp hk with rfl | rfl <;> assumption
        exact ⟨1, by decide, h01 hi hj⟩

/-- The half-Peirce space of a partial sum `∑ k ∈ S, c k` is the sum of the blocks `J_ij` with
exactly one index in `S`. -/
theorem peirceSpace_half_sum_eq [DecidableEq ι] (hc : IsCompleteSystem c) (S : Finset ι) :
    peirceSpace R (∑ k ∈ S, c k) ⅟(2 : R) =
      ⨆ s, ⨆ (_ : (∃ i ∈ s, i ∈ S) ∧ (∃ j ∈ s, j ∉ S)), peirceBlock R c s := by
  rw [← peirceSpaces_one]
  refine peirceSpace_subsum_eq hc S 1 (fun s ↦ (∃ i ∈ s, i ∈ S) ∧ (∃ j ∈ s, j ∉ S)) ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨-, h10, h01, -⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      obtain ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩ := hs
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
      · exact absurd haS hbS
      · exact h10 haS hbS
      · exact h01 hbS haS
      · exact absurd haS hbS
  · intro s hs
    induction s using Sym2.ind with
    | _ i j =>
      obtain ⟨h00, -, -, h22⟩ := peirceBlock_le_peirceSpaces_sum (R := R) hc S i j
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · exact ⟨0, by decide, h00 hi hj⟩
        · exact absurd ⟨⟨i, Sym2.mem_mk_left i j, hi⟩, ⟨j, Sym2.mem_mk_right i j, hj⟩⟩ hs
      · by_cases hj : j ∈ S
        · exact absurd ⟨⟨j, Sym2.mem_mk_right i j, hj⟩, ⟨i, Sym2.mem_mk_left i j, hi⟩⟩ hs
        · exact ⟨2, by decide, h22 hi hj⟩

end Subsum

end Complete

end Blocks

end TauCeti.Jordan
