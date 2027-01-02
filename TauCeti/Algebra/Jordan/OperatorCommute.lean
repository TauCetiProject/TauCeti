/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Frame.Peirce
public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.SquareCone
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.Jordan.Frame.Spectral
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint

/-!
# Operator commutation in a formally real Jordan algebra

Let `J` be a unital commutative Jordan algebra with multiplication operators `L_a` and quadratic
representation `P(a)`. Two elements `a` and `b` operator commute when `L_a L_b = L_b L_a`. This
file describes the elements that operator commute with a given one, and compares operator
commutation with the commutation of `P(a)` and `P(b)`.

Everything rests on one formula. Write `a = ∑ i, a i • c i` for a complete system `c`. Then the
component of `[L_a, L_b] a` in the Peirce space `J_ij` is `-(a i - a j)² / 4` times the component of
`b`. Over a domain with invertible `2` and a torsion-free module, if the `a i` are distinct and
`a` and `b` operator commute, then `b` lies in the sum of the spaces `J_1(c i)`.
In a finite-dimensional formally real algebra over a real closed field, it
follows that `a` and `b` are linear combinations of the same Jordan frame.

For the converse direction from `P` to `L`, let `a` be a nonzero square and let `P(a)`
commute with `P(b)`. Let `p` be the spectral idempotent of the largest eigenvalue `r > 0` of `a`.
The eigenspace of `P(a)` for `r²` is `J_1(p)`, so `P(b) p` lies in `J_1(p)`. The trace form then
shows that `b` has no component in the half Peirce space of `p`, so `b` operator commutes with `p`.
The argument repeats with the next eigenvalue. If only `P(x) y² = P(y) x²` is known, the
fundamental formula gives `S T² S = T S² T` for the self-adjoint operators `S = P(x)` and
`T = P(y)`. Then `N = S² T - T S²` is skew-adjoint with `trace (N²) = 0`, so `N = 0`.

## Main definitions

* `TauCeti.Jordan.operatorCommutant K a`: the subalgebra of all elements that operator commute
  with `a`.

## Main results

* `TauCeti.Jordan.peirceBlockProj_commutator_apply`: the components of `[L_a, L_b] a`.
* `TauCeti.Jordan.commute_mulLeft_iff_peirceHalf_eq_zero`: operator commutation with an idempotent.
* `TauCeti.Jordan.commute_mulLeft_sum_smul_iff_mem_iSup` and
  `TauCeti.Jordan.toSubmodule_operatorCommutant_sum_smul`: the operator commutant is the sum of the
  spaces `J_1(c i)` for the spectral idempotents `c i`.
* `TauCeti.Jordan.commute_mulLeft_iff_exists_frame`: two elements operator commute iff they are
  linear combinations of the same Jordan frame.
* `TauCeti.Jordan.spectralMap_mem_operatorCommutant` and
  `TauCeti.Jordan.quadratic_mem_operatorCommutant`: the operator commutant is closed under the
  functional calculus and under `(x, y) ↦ P(x) y`.
* `TauCeti.Jordan.quadratic_comp_quadratic_of_commute`: `P(a) P(b) = P(a b)` for operator commuting
  elements.
* `TauCeti.Jordan.quadratic_jordanSqrt_comp_quadratic_jordanSqrt`: `P(√a) P(√b) = P(√(a b))` for
  operator commuting `a` and `b` with `a` in the cone of squares.
* `TauCeti.Jordan.commute_quadratic_iff_commute_mulLeft` and
  `TauCeti.Jordan.quadratic_jordanSqrt_apply_eq_iff_commute_mulLeft`: on the cone of squares,
  operator commutation, `P(a) P(b) = P(b) P(a)` and `P(√a) b = P(√b) a` are equivalent.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Lemma X.2.2.
* J. van de Wetering, *Commutativity in Jordan operator algebras*, J. Pure Appl. Algebra 224
  (2020), Proposition 3.9.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section Basic

variable {R J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J]

private theorem mul_mul_of_commute_mulLeft {a b : J}
    (h : Commute (LinearMap.mulLeft R a) (LinearMap.mulLeft R b)) :
    a * (a * b) = a * a * b := by
  simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_comm b] using
    LinearMap.congr_fun h.eq a

/-- If `L_a` and `L_b` commute, then `P(a) b = a² b`. -/
theorem quadratic_apply_of_commute {a b : J}
    (h : Commute (LinearMap.mulLeft R a) (LinearMap.mulLeft R b)) :
    quadratic R a b = a * a * b := by
  rw [quadratic_apply, mul_mul_of_commute_mulLeft h, two_smul, add_sub_cancel_right]

variable (R) in
/-- The submodule of all `b` such that `L_b` commutes with `L_a`. -/
private def commutantSubmodule (a : J) : Submodule R J :=
  LinearMap.eqLocus (LinearMap.mulLeft R (LinearMap.mulLeft R a) ∘ₗ LinearMap.mul R J)
    (LinearMap.mulRight R (LinearMap.mulLeft R a) ∘ₗ LinearMap.mul R J)

private theorem mem_commutantSubmodule {a b : J} :
    b ∈ commutantSubmodule R a ↔ Commute (LinearMap.mulLeft R a) (LinearMap.mulLeft R b) := by
  have h : LinearMap.mul R J b = LinearMap.mulLeft R b := by ext; simp
  simp only [commutantSubmodule, LinearMap.mem_eqLocus, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h, commute_iff_eq]

private theorem commute_mulLeft_sum_smul_left {ι : Type*} [Fintype ι] {x : ι → J} {b : J}
    {a : ι → R}
    (h : ∀ i, a i ≠ 0 → Commute (LinearMap.mulLeft R (x i)) (LinearMap.mulLeft R b)) :
    Commute (LinearMap.mulLeft R (∑ i, a i • x i)) (LinearMap.mulLeft R b) := by
  refine (mem_commutantSubmodule.mp <| sum_mem fun i _ ↦ ?_).symm
  by_cases hi : a i = 0
  · simp [hi]
  · exact Submodule.smul_mem _ _ (mem_commutantSubmodule.mpr (h i hi).symm)

variable [IsCommJordan J] [Invertible (2 : R)] {p : J}

/-- `L_b` commutes with `L_p` for an idempotent `p` iff `b` has no component in the half Peirce
space of `p`. -/
theorem commute_mulLeft_iff_peirceHalf_eq_zero (hp : IsIdempotentElem p) {b : J} :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R b) ↔ peirceHalf R p b = 0 := by
  constructor
  · intro h
    rw [peirceHalf_apply, mul_mul_of_commute_mulLeft h, hp.eq, sub_self]
  · intro h
    have hb : b = peirceOne R p b + peirceZero R p b := by
      simpa only [h, add_zero] using (peirceOne_add_peirceHalf_add_peirceZero (R := R) p b).symm
    rw [← mem_commutantSubmodule, hb]
    have hmem {x : J} (hx : x ∈ peirceSpace R p 1 ∨ x ∈ peirceSpace R p 0) :
        x ∈ commutantSubmodule R p :=
      mem_commutantSubmodule.mpr (LinearMap.ext (mul_left_comm_of_mem_peirceSpace_one_or_zero
        hp.eq hx))
    exact add_mem (hmem (Or.inl (peirceOne_mem_peirceSpace hp.eq b)))
      (hmem (Or.inr (peirceZero_mem_peirceSpace hp.eq b)))

private theorem commute_mulLeft_mul_of_isIdempotentElem (hp : IsIdempotentElem p) {x y : J}
    (hx : Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R x))
    (hy : Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R y)) :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R (x * y)) := by
  rw [commute_mulLeft_iff_peirceHalf_eq_zero hp, ← mul_peirceHalf_comm hx.symm,
    (commute_mulLeft_iff_peirceHalf_eq_zero hp).mp hy, mul_zero]

end Basic

section PeirceBlock

variable {ι R J : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Invertible (2 : R)]
  [NonAssocCommRing J] [Module R J] [SMulCommClass R J J] [IsCommJordan J] {c : ι → J}

/-- For `a = ∑ k, a k • c k`, the component of `[L_a, L_b] a` in `J_ij` is `-(a i - a j)² / 4`
times the component of `b`. -/
theorem peirceBlockProj_commutator_apply (hc : IsCompleteSystem c) (a : ι → R) (b : J)
    (i j : ι) :
    peirceBlockProj R c i j ((∑ k, a k • c k) * (b * ∑ k, a k • c k) -
        b * ((∑ k, a k • c k) * ∑ k, a k • c k)) =
      -(⅟(2 : R) * (a i - a j)) ^ 2 • peirceBlockProj R c i j b := by
  simp only [mul_comm b, map_sub, peirceBlockProj_sum_smul_mul hc, hc.sum_smul_mul_sum_smul,
    smul_smul, ← sub_smul]
  congr 1
  linear_combination (a i * a i + a j * a j) * ⅟(2 : R) * invOf_mul_self (2 : R)

omit [DecidableEq ι] in
/-- If `b` lies in the sum of the spaces `J_1(c i)`, then `L_b` commutes with every `L_(c j)`. -/
theorem commute_mulLeft_of_mem_iSup_peirceSpace_one (hc : IsCompleteSystem c) {b : J}
    (hb : b ∈ ⨆ i, peirceSpace R (c i) 1) (j : ι) :
    Commute (LinearMap.mulLeft R (c j)) (LinearMap.mulLeft R b) := by
  suffices h : ⨆ i, peirceSpace R (c i) 1 ≤ commutantSubmodule R (c j) from
    mem_commutantSubmodule.mp (h hb)
  refine iSup_le fun i x hx ↦ mem_commutantSubmodule.mpr ?_
  by_cases hij : i = j
  · subst hij
    exact LinearMap.ext
      (mul_left_comm_of_mem_peirceSpace_one_or_zero (hc.isIdempotentElem i).eq (Or.inl hx))
  · refine LinearMap.ext (mul_left_comm_of_mem_peirceSpace_one_or_zero (R := R)
      (hc.isIdempotentElem j).eq (Or.inr (mem_peirceSpace.mpr ?_)))
    rw [zero_smul, mul_comm]
    exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
      (hc.isIdempotentElem i).eq hx (mem_peirceSpace.mpr (by simp [hc.orthogonal hij]))

end PeirceBlock

section Domain

variable {ι R J : Type*} [Fintype ι] [CommRing R] [IsDomain R] [Invertible (2 : R)]
  [NonAssocCommRing J] [Module R J] [SMulCommClass R J J] [Module.IsTorsionFree R J]
  [IsCommJordan J] {c : ι → J} {a : ι → R} {b : J}

/-- Let `a = ∑ i, a i • c i` with distinct `a i`. Then `L_a` and `L_b` commute iff `b` lies in the
sum of the spaces `J_1(c i)`. -/
theorem commute_mulLeft_sum_smul_iff_mem_iSup (hc : IsCompleteSystem c)
    (ha : Function.Injective a) :
    Commute (LinearMap.mulLeft R (∑ i, a i • c i)) (LinearMap.mulLeft R b) ↔
      b ∈ ⨆ i, peirceSpace R (c i) 1 := by
  classical
  refine ⟨fun h ↦ ?_, fun hb ↦ commute_mulLeft_sum_smul_left
    fun i _ ↦ commute_mulLeft_of_mem_iSup_peirceSpace_one hc hb i⟩
  rw [← sum_peirceOne_eq_self (R := R) hc (b := b) fun i j hij ↦ ?_]
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      (peirceOne_mem_peirceSpace (hc.isIdempotentElem i).eq b)
  · have h0 := peirceBlockProj_commutator_apply hc a b i j
    have hab : (∑ k, a k • c k) * (b * ∑ k, a k • c k) =
        b * ((∑ k, a k • c k) * ∑ k, a k • c k) := LinearMap.congr_fun h.eq _
    rw [hab, sub_self, map_zero, eq_comm] at h0
    refine (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero ?_ ?_)))
    · exact (invertibleInvOf (a := (2 : R))).ne_zero
    · exact sub_ne_zero.mpr (ha.ne hij)

/-- Let `a = ∑ i, a i • c i` with distinct `a i`. Then `L_a` and `L_b` commute iff `L_b` commutes
with every `L_(c i)`. -/
theorem commute_mulLeft_sum_smul_iff_forall (hc : IsCompleteSystem c) (ha : Function.Injective a) :
    Commute (LinearMap.mulLeft R (∑ i, a i • c i)) (LinearMap.mulLeft R b) ↔
      ∀ i, Commute (LinearMap.mulLeft R (c i)) (LinearMap.mulLeft R b) :=
  ⟨fun h ↦ commute_mulLeft_of_mem_iSup_peirceSpace_one hc
    ((commute_mulLeft_sum_smul_iff_mem_iSup hc ha).mp h), fun h ↦
    commute_mulLeft_sum_smul_left fun i _ ↦ h i⟩

variable {κ : Type*} [Fintype κ] [DecidableEq J]

omit [IsDomain R] [Invertible (2 : R)] [SMulCommClass R J J] [Module.IsTorsionFree R J]
  [IsCommJordan J] in
private theorem sum_subtype_mul_ne_zero (p : ι → J) (q : κ → J) (γ : ι × κ → R) :
    ∑ s : {s : ι × κ // p s.1 * q s.2 ≠ 0}, γ s.val • (p s.val.1 * q s.val.2) =
      ∑ i, ∑ j, γ (i, j) • (p i * q j) := by
  rw [Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun _ _ ↦ Finset.mem_univ _)
    (fun s : ι × κ ↦ γ s • (p s.1 * q s.2)) (fun _ _ hs ↦ by rw [not_not.mp hs, smul_zero]),
    Fintype.sum_prod_type]

omit [IsDomain R] [Module.IsTorsionFree R J] in
/-- The nonzero products of the members of two operator commuting complete systems form a complete
system. -/
private theorem isCompleteSystem_mul_of_commute {p : ι → J} {q : κ → J} (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q)
    (h : ∀ i j, Commute (LinearMap.mulLeft R (p i)) (LinearMap.mulLeft R (q j))) :
    IsCompleteSystem fun s : {s : ι × κ // p s.1 * q s.2 ≠ 0} ↦ p s.val.1 * q s.val.2 := by
  classical
  have hp1 (i j) : p i * q j ∈ peirceBlock R p s(i, i) := by
    rw [mem_peirceBlock_diag, mul_mul_of_commute_mulLeft (h i j), (hp.isIdempotentElem i).eq]
  have hq1 (i j) : p i * q j ∈ peirceBlock R q s(j, j) := by
    rw [mul_comm (p i), mem_peirceBlock_diag, mul_mul_of_commute_mulLeft (h i j).symm,
      (hq.isIdempotentElem j).eq]
  refine ⟨fun s ↦ s.property, fun s t hst ↦ ?_, ?_⟩
  · by_cases h1 : s.val.1 = t.val.1
    · have h2 : s.val.2 ≠ t.val.2 := fun h2 ↦ hst (Subtype.ext (Prod.ext h1 h2))
      exact mul_eq_zero_of_mem_peirceBlock_disjoint hq h2 h2 h2 h2 (hq1 _ _) (hq1 _ _)
    · exact mul_eq_zero_of_mem_peirceBlock_disjoint hp h1 h1 h1 h1 (hp1 _ _) (hp1 _ _)
  · have h1 := sum_subtype_mul_ne_zero (R := R) p q fun _ ↦ 1
    simp only [one_smul] at h1
    simp only [h1, ← Finset.mul_sum, hq.sum_eq_one, mul_one, hp.sum_eq_one]

end Domain

section RealClosed

variable {K J : Type*} [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {a b : J}

private theorem exists_isCompleteSystem_of_commute
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → J) (α β : ι → K),
      IsCompleteSystem r ∧ a = ∑ i, α i • r i ∧ b = ∑ i, β i • r i := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨m, p, α, hp, hα, ha⟩ := spectralResolution K a
  obtain ⟨n, q, β, hq, hβ, hb⟩ := spectralResolution K b
  have hpq (i : Fin m) (j : Fin n) :
      Commute (LinearMap.mulLeft K (p i)) (LinearMap.mulLeft K (q j)) :=
    ((commute_mulLeft_sum_smul_iff_forall hq hβ).mp
      (hb ▸ ((commute_mulLeft_sum_smul_iff_forall hp hα).mp (ha ▸ h) i).symm) j).symm
  refine ⟨{s : Fin m × Fin n // p s.1 * q s.2 ≠ 0}, inferInstance, _, fun s ↦ α s.val.1,
    fun s ↦ β s.val.2, isCompleteSystem_mul_of_commute hp hq hpq, ?_, ?_⟩
  · rw [sum_subtype_mul_ne_zero p q fun s ↦ α s.1]
    simp only [← Finset.smul_sum, ← Finset.mul_sum, hq.sum_eq_one, mul_one, ← ha]
  · rw [sum_subtype_mul_ne_zero p q fun s ↦ β s.2, Finset.sum_comm]
    simp only [← Finset.smul_sum, ← Finset.sum_mul, hp.sum_eq_one, one_mul, ← hb]

/-- `L_a` and `L_b` commute iff `a` and `b` are linear combinations of the same Jordan frame. -/
theorem commute_mulLeft_iff_exists_frame :
    Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) ↔
      ∃ (n : ℕ) (c : Fin n → J) (α β : Fin n → K),
        IsJordanFrame c ∧ a = ∑ i, α i • c i ∧ b = ∑ i, β i • c i := by
  classical
  constructor
  · intro h
    obtain ⟨ι, _, r, α, β, hr, ha, hb⟩ := exists_isCompleteSystem_of_commute h
    obtain ⟨n, c, -, hc, -, hle⟩ := hr.exists_isJordanFrame_span_le K
    have hspan (γ : ι → K) : ∃ δ : Fin n → K, ∑ j, δ j • c j = ∑ i, γ i • r i :=
      (Submodule.mem_span_range_iff_exists_fun K).mp
        (hle ((Submodule.mem_span_range_iff_exists_fun K).mpr ⟨γ, rfl⟩))
    obtain ⟨α', hα⟩ := hspan α
    obtain ⟨β', hβ⟩ := hspan β
    exact ⟨n, c, α', β', hc, ha.trans hα.symm, hb.trans hβ.symm⟩
  · rintro ⟨n, c, α, β, hc, rfl, rfl⟩
    exact hc.commute_mulLeft_sum_smul (isSMulRegular_two K J) α β

/-- If `L_a` and `L_b` commute, then `P(a) P(b) = P(a b)`. -/
theorem quadratic_comp_quadratic_of_commute
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) :
    quadratic K a ∘ₗ quadratic K b = quadratic K (a * b) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, c, α, β, hc, rfl, rfl⟩ := commute_mulLeft_iff_exists_frame.mp h
  rw [quadratic_sum_smul_comp hc.toIsCompleteSystem, hc.sum_smul_mul_sum_smul]

/-- If `L_a` and `L_b` commute, then so do `P(a)` and `P(b)`. For the converse see
`commute_mulLeft_of_commute_quadratic`. -/
theorem commute_quadratic_of_commute_mulLeft
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) :
    Commute (quadratic K a) (quadratic K b) :=
  (quadratic_comp_quadratic_of_commute h).trans <|
    (congrArg (quadratic K) (mul_comm a b)).trans (quadratic_comp_quadratic_of_commute h.symm).symm

variable (K) in
/-- The subalgebra of all `b` such that `L_b` commutes with `L_a`. Its unit is the ambient `1`. -/
def operatorCommutant (a : J) : NonUnitalSubalgebra K J :=
  (commutantSubmodule K a).toNonUnitalSubalgebra fun x y hx hy ↦ by
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    obtain ⟨n, p, α, hp, hα, rfl⟩ := spectralResolution K a
    rw [mem_commutantSubmodule] at hx hy ⊢
    exact (commute_mulLeft_sum_smul_iff_forall hp hα).mpr fun i ↦
      commute_mulLeft_mul_of_isIdempotentElem (hp.isIdempotentElem i)
        ((commute_mulLeft_sum_smul_iff_forall hp hα).mp hx i)
        ((commute_mulLeft_sum_smul_iff_forall hp hα).mp hy i)

/-- Membership in the operator commutant is operator commutation. -/
@[simp]
theorem mem_operatorCommutant :
    b ∈ operatorCommutant K a ↔ Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) := by
  rw [operatorCommutant, Submodule.mem_toNonUnitalSubalgebra, mem_commutantSubmodule]

/-- Membership in the operator commutant is a symmetric relation. -/
theorem mem_operatorCommutant_comm : b ∈ operatorCommutant K a ↔ a ∈ operatorCommutant K b := by
  rw [mem_operatorCommutant, mem_operatorCommutant]
  exact ⟨Commute.symm, Commute.symm⟩

variable (K a) in
/-- Every element lies in its own operator commutant. -/
theorem self_mem_operatorCommutant : a ∈ operatorCommutant K a :=
  mem_operatorCommutant.mpr (Commute.refl _)

variable (K a) in
/-- The unit lies in every operator commutant. -/
theorem one_mem_operatorCommutant : 1 ∈ operatorCommutant K a :=
  mem_operatorCommutant.mpr (LinearMap.ext fun w ↦ by simp)

/-- The operator commutant of `a` is a non-associative commutative ring with unit `1`. -/
instance : NonAssocCommRing (operatorCommutant K a) :=
  NonUnitalSubringClass.nonAssocCommRingOfUnit (operatorCommutant K a)
    (one_mem_operatorCommutant K a) fun _ _ ↦ one_mul _

/-- The unit of the operator commutant is the unit of the ambient algebra.
The general `NonUnitalSubringClass.coe_one_nonAssocCommRingOfUnit` already handles `simp`. -/
@[norm_cast]
theorem coe_one_operatorCommutant : ((1 : operatorCommutant K a) : J) = 1 :=
  NonUnitalSubringClass.coe_one_nonAssocCommRingOfUnit (operatorCommutant K a)
    (one_mem_operatorCommutant K a) fun _ _ ↦ one_mul _

/-- The operator commutant of `a = ∑ i, a i • c i` with distinct `a i` is the sum of the spaces
`J_1(c i)`. -/
theorem toSubmodule_operatorCommutant_sum_smul {ι : Type*} [Fintype ι] {c : ι → J} {α : ι → K}
    (hc : IsCompleteSystem c) (hα : Function.Injective α) :
    (operatorCommutant K (∑ i, α i • c i)).toSubmodule = ⨆ i, peirceSpace K (c i) 1 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  ext
  simp only [NonUnitalSubalgebra.mem_toSubmodule, mem_operatorCommutant,
    commute_mulLeft_sum_smul_iff_mem_iSup hc hα]

/-- The operator commutant is closed under the functional calculus. -/
theorem spectralMap_mem_operatorCommutant (hb : b ∈ operatorCommutant K a) (f : K → K) :
    spectralMap K f b ∈ operatorCommutant K a := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, q, β, hq, hβ, hrep⟩ := spectralResolution K b
  rw [mem_operatorCommutant_comm, mem_operatorCommutant, hrep] at hb
  rw [mem_operatorCommutant_comm, mem_operatorCommutant,
    spectralMap_eq_sum_of_isCompleteSystem hq hrep]
  exact commute_mulLeft_sum_smul_left fun j _ ↦
    (commute_mulLeft_sum_smul_iff_forall hq hβ).mp hb j

/-- The operator commutant is closed under `(x, y) ↦ P(x) y`. -/
theorem quadratic_mem_operatorCommutant {x y : J} (hx : x ∈ operatorCommutant K a)
    (hy : y ∈ operatorCommutant K a) : quadratic K x y ∈ operatorCommutant K a := by
  rw [quadratic_apply]
  exact sub_mem (SMulMemClass.smul_mem 2 (mul_mem hx (mul_mem hx hy)))
    (mul_mem (mul_mem hx hx) hy)

end RealClosed

section Ordered

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]
  [IsFormallyReal J] {a b : J}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `a` and `b` lie in the cone of squares and `L_a` and `L_b` commute, then `a * b` lies in the
cone of squares. -/
theorem mul_mem_squareCone_of_commute (ha : a ∈ squareCone J) (hb : b ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) : a * b ∈ squareCone J := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨n, c, α, β, hc, rfl, rfl⟩ := commute_mulLeft_iff_exists_frame.mp h
  rw [hc.sum_smul_mem_squareCone_iff] at ha hb
  rw [hc.sum_smul_mul_sum_smul, hc.sum_smul_mem_squareCone_iff]
  exact fun i ↦ mul_nonneg (ha i) (hb i)

/-- An idempotent `p` with `P(b) p ∈ J_1(p)` operator commutes with `b`. -/
private theorem commute_mulLeft_of_mul_quadratic_eq {p : J} (hp : IsIdempotentElem p)
    (h : p * quadratic K b p = quadratic K b p) :
    Commute (LinearMap.mulLeft K p) (LinearMap.mulLeft K b) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hB := traceForm_assoc K (J := J)
  have h1 : traceForm K p (b * b * p) = traceForm K b (p * b) := by
    rw [mul_comm (b * b), ← hB, hp.eq]
    simpa only [mul_comm b p] using (traceForm_comm K p (b * b)).trans (hB b b p)
  have h2 : traceForm K 1 (b * b * p) = traceForm K b (p * b) := by
    rw [← hB, mul_one, hB, mul_comm b p]
  have h3 : traceForm K p (b * (b * p)) = traceForm K (p * b) (p * b) := by
    rw [← hB, mul_comm b p]
  have h4 : traceForm K 1 (b * (b * p)) = traceForm K b (p * b) := by
    rw [← hB, mul_one, mul_comm b p]
  -- The hypothesis gives `B(1 - p, P(b) p) = 0`. The left side is `2 (B(b, p b) - B(p b, p b))`.
  have h5 : traceForm K p (quadratic K b p) = traceForm K 1 (quadratic K b p) := by
    rw [← mul_one p, hB, mul_one, h]
  simp only [quadratic_apply, map_sub, map_smul, h1, h2, h3, h4, smul_eq_mul] at h5
  rw [commute_mulLeft_iff_peirceHalf_eq_zero hp]
  by_contra hne
  have hpos : 0 < traceForm K (peirceHalf K p b) (peirceHalf K p b) := posDef_traceForm K _ hne
  rw [associativeForm_peirceHalf_self hB hp, smul_eq_mul] at hpos
  linarith

omit [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J] in
/-- Suppose all `τ j` are nonnegative and `τ i > 0` is the unique maximum. Then `J_1(p i)` is
the eigenspace of the quadratic representation of `∑ j, τ j • p j` for `τ i ^ 2`. An operator
`P(b)` commuting with this representation maps `p i` into that space. -/
private theorem mul_quadratic_eq_of_commute_quadratic {ι : Type*} [Fintype ι] {p : ι → J}
    (hp : IsCompleteSystem p) {τ : ι → K} {i : ι} (h0 : ∀ j, 0 ≤ τ j) (hle : ∀ j, τ j ≤ τ i)
    (heq : ∀ j, τ j = τ i → j = i) (hi : 0 < τ i)
    (h : Commute (quadratic K (∑ j, τ j • p j)) (quadratic K b)) :
    p i * quadratic K b (p i) = quadratic K b (p i) := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hpi : p i ∈ peirceBlock K p s(i, i) :=
    mem_peirceBlock_diag.mpr (hp.isIdempotentElem i).eq
  have hy : quadratic K (∑ j, τ j • p j) (quadratic K b (p i)) =
      (τ i * τ i) • quadratic K b (p i) := by
    rw [← map_smul, ← quadratic_sum_smul_of_mem_peirceBlock hp τ hpi]
    exact LinearMap.congr_fun h.eq (p i)
  have hz (k l) (hkl : s(k, l) ≠ s(i, i)) :
      peirceBlockProj K p k l (quadratic K b (p i)) = 0 := by
    have h1 := congrArg (peirceBlockProj K p k l) hy
    rw [peirceBlockProj_quadratic_sum_smul hp, map_smul, ← sub_eq_zero, ← sub_smul] at h1
    refine (smul_eq_zero.mp h1).resolve_left fun h2 ↦ hkl ?_
    have hk : τ k = τ i := by nlinarith [h0 k, h0 l, hle k, hle l]
    have hl : τ l = τ i := by nlinarith [h0 k, h0 l, hle k, hle l]
    rw [heq k hk, heq l hl]
  have hsum := sum_peirceOne_eq_self (R := K) hp (b := quadratic K b (p i))
    fun k l hkl ↦ hz k l fun hdiag ↦
      hkl (Sym2.mk_isDiag_iff.mp (hdiag.symm ▸ Sym2.diag_isDiag i))
  rw [Finset.sum_eq_single i] at hsum
  · simpa only [hsum, one_smul] using mem_peirceSpace.mp
      (peirceOne_mem_peirceSpace (R := K) (hp.isIdempotentElem i).eq (quadratic K b (p i)))
  · intro j _ hji
    simpa only [peirceBlockProj_diag] using hz j j (by simp [hji])
  · simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `a` lies in the cone of squares and `P(a)` commutes with `P(b)`, then `L_a` commutes with
`L_b`. Without the hypothesis on `a` this fails: take `a = (0, e₁)` and `b = (0, e₂)`
in the real spin factor on `ℝ²` with its usual dot product. -/
theorem commute_mulLeft_of_commute_quadratic (ha : a ∈ squareCone J)
    (h : Commute (quadratic K a) (quadratic K b)) :
    Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) := by
  classical
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨n, p, α, hp, hα, rfl⟩ := spectralResolution K a
  have hα0 := (hp.sum_smul_mem_squareCone_iff α).mp ha
  suffices hpb : ∀ i, 0 < α i → Commute (LinearMap.mulLeft K (p i)) (LinearMap.mulLeft K b) from
    commute_mulLeft_sum_smul_left fun i hi ↦ hpb i ((hα0 i).lt_of_ne' hi)
  by_contra hbad
  push Not at hbad
  -- Let `α i` be the largest positive eigenvalue whose idempotent does not commute with `b`.
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i ↦ 0 < α i ∧
    ¬Commute (LinearMap.mulLeft K (p i)) (LinearMap.mulLeft K b)) α
    (hbad.imp fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨hi0, hib⟩ := (Finset.mem_filter.mp hi).2
  refine hib (commute_mulLeft_of_mul_quadratic_eq (hp.isIdempotentElem i) ?_)
  -- Remove the larger eigenvalues from `a`. The result `a'` still has `P(a') P(b) = P(b) P(a')`.
  let ε : Fin n → K := fun j ↦ if α j ≤ α i then 1 else 0
  have hεb : Commute (quadratic K (∑ j, ε j • p j)) (quadratic K b) := by
    refine commute_quadratic_of_commute_mulLeft ?_
    have h1 : ∑ j, ε j • p j = 1 - ∑ j, (1 - ε j) • p j := by
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hp.sum_eq_one, sub_sub_cancel]
    rw [h1, ← mem_operatorCommutant, mem_operatorCommutant_comm]
    refine sub_mem (one_mem_operatorCommutant K b) (sum_mem fun j _ ↦ ?_)
    by_cases hj : α j ≤ α i
    · simp [ε, hj]
    · refine SMulMemClass.smul_mem _ (mem_operatorCommutant_comm.mp (mem_operatorCommutant.mpr ?_))
      by_contra hjb
      exact hj (hmax j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, hi0.trans (not_le.mp hj), hjb⟩))
  have hεa : Commute (quadratic K (∑ j, (ε j * α j) • p j)) (quadratic K b) := by
    rw [← quadratic_sum_smul_comp hp]
    exact hεb.mul_left h
  refine mul_quadratic_eq_of_commute_quadratic hp (i := i) (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    (by simpa [ε] using hi0) hεa
  all_goals
    by_cases hj : α j ≤ α i
    · simp [ε, hj, hα0 j, hα.eq_iff]
    · simp [ε, hj, hi0.le, hi0.ne]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For `a` in the cone of squares, `P(a)` and `P(b)` commute iff `L_a` and `L_b` commute. -/
theorem commute_quadratic_iff_commute_mulLeft (ha : a ∈ squareCone J) :
    Commute (quadratic K a) (quadratic K b) ↔
      Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) :=
  ⟨commute_mulLeft_of_commute_quadratic ha, commute_quadratic_of_commute_mulLeft⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `P(x) y² = P(y) x²`, then `L_(x²)` and `L_y` commute. -/
theorem commute_mulLeft_mul_self_of_quadratic_apply_eq {x y : J}
    (h : quadratic K x (y * y) = quadratic K y (x * x)) :
    Commute (LinearMap.mulLeft K (x * x)) (LinearMap.mulLeft K y) := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsq (z : J) : quadratic K (z * z) = quadratic K z * quadratic K z :=
    (quadratic_comp_quadratic_of_commute (Commute.refl _)).symm
  refine commute_mulLeft_of_commute_quadratic (mem_squareCone.mpr ⟨x, rfl⟩) ?_
  rw [hsq]
  refine LinearMap.BilinForm.commute_mul_self_of_isSelfAdjoint_of_mul_eq (traceForm K)
    (posDef_traceForm K)
    (isSelfAdjoint_quadratic (traceForm_assoc K) x)
    (isSelfAdjoint_quadratic (traceForm_assoc K) y) ?_
  have h2 := isSMulRegular_two K J
  have hxy := congrArg (quadratic K) h
  simpa only [fundamentalFormula K h2, hsq, ← Module.End.mul_eq_comp, mul_assoc] using hxy

end Ordered

section Real

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]
  [Module.Finite ℝ J] [IsFormallyReal J] {a b : J}

/-- If `a` and `b` operator commute and `a` lies in the cone of squares, then
`√(a b) = √a √b`. -/
theorem jordanSqrt_mul_of_commute (ha : a ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b)) :
    jordanSqrt (a * b) = jordanSqrt a * jordanSqrt b := by
  obtain ⟨n, c, α, β, hc, rfl, rfl⟩ := commute_mulLeft_iff_exists_frame.mp h
  rw [hc.sum_smul_mem_squareCone_iff] at ha
  rw [jordanSqrt_eq_sum_of_isCompleteSystem hc.toIsCompleteSystem
      (hc.sum_smul_mul_sum_smul α β),
    jordanSqrt_eq_sum_of_isCompleteSystem hc.toIsCompleteSystem rfl,
    jordanSqrt_eq_sum_of_isCompleteSystem hc.toIsCompleteSystem rfl, hc.sum_smul_mul_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.sqrt_mul (ha i)]

/-- The operator commutant is closed under square roots. -/
theorem jordanSqrt_mem_operatorCommutant (hb : b ∈ operatorCommutant ℝ a) :
    jordanSqrt b ∈ operatorCommutant ℝ a :=
  jordanSqrt_def b ▸ spectralMap_mem_operatorCommutant hb _

/-- If `a` and `b` operator commute and `a` lies in the cone of squares, then
`P(√a) P(√b) = P(√(a b))`. -/
theorem quadratic_jordanSqrt_comp_quadratic_jordanSqrt (ha : a ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b)) :
    quadratic ℝ (jordanSqrt a) ∘ₗ quadratic ℝ (jordanSqrt b) =
      quadratic ℝ (jordanSqrt (a * b)) := by
  rw [jordanSqrt_mul_of_commute ha h]
  apply quadratic_comp_quadratic_of_commute
  rw [← mem_operatorCommutant]
  apply jordanSqrt_mem_operatorCommutant
  rw [mem_operatorCommutant_comm]
  exact jordanSqrt_mem_operatorCommutant (mem_operatorCommutant.mpr h.symm)

/-- If `a` and `b` operator commute and `a` lies in the cone of squares, then `P(√a) b = a b`. -/
theorem quadratic_jordanSqrt_apply_of_commute (ha : a ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b)) :
    quadratic ℝ (jordanSqrt a) b = a * b := by
  have hs := jordanSqrt_mem_operatorCommutant (mem_operatorCommutant.mpr h.symm)
  rw [quadratic_apply_of_commute (mem_operatorCommutant.mp hs).symm,
    (jordanSqrt_spec (mem_squareCone.mp ha)).2.1]

/-- For `a` and `b` in the cone of squares, `P(√a) b = P(√b) a` iff `L_a` and `L_b` commute. -/
theorem quadratic_jordanSqrt_apply_eq_iff_commute_mulLeft (ha : a ∈ squareCone J)
    (hb : b ∈ squareCone J) :
    quadratic ℝ (jordanSqrt a) b = quadratic ℝ (jordanSqrt b) a ↔
      Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b) := by
  have ha2 := (jordanSqrt_spec (mem_squareCone.mp ha)).2.1
  have hb2 := (jordanSqrt_spec (mem_squareCone.mp hb)).2.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := commute_mulLeft_mul_self_of_quadratic_apply_eq (K := ℝ) (x := jordanSqrt a)
      (y := jordanSqrt b) (by rwa [ha2, hb2])
    rw [ha2, ← mem_operatorCommutant] at h1
    rw [← mem_operatorCommutant]
    exact hb2 ▸ mul_mem h1 h1
  · rw [quadratic_jordanSqrt_apply_of_commute ha h, quadratic_jordanSqrt_apply_of_commute hb h.symm,
      mul_comm]

end Real

end TauCeti.Jordan
