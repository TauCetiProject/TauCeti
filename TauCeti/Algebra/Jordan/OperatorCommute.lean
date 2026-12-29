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
public import TauCeti.Algebra.Jordan.Quadratic
public import TauCeti.Algebra.Jordan.SquareCone
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Jordan.Basic
import TauCeti.Algebra.Jordan.FundamentalFormula
import TauCeti.Algebra.Regular.SMul

/-!
# Operator commutation in a Euclidean Jordan algebra

Let `J` be a unital commutative Jordan algebra with multiplication operators `L_a` and quadratic
representation `P(a)`. Two elements `a` and `b` operator commute when `L_a L_b = L_b L_a`. This
file describes the elements that operator commute with a given one, and compares operator
commutation with the commutation of `P(a)` and `P(b)`.

Everything rests on one formula. Write `a = ∑ i, a i • c i` for a complete system `c`. Then the
component of `[L_a, L_b] a` in the Peirce space `J_ij` is `-(a i - a j)² / 4` times the component of
`b`. So if the `a i` are distinct and `a` and `b` operator commute, then `b` lies in the sum of the
spaces `J_1(c i)`. In a finite-dimensional formally real algebra over a real closed field, it
follows that `a` and `b` are linear combinations of the same Jordan frame.

For the converse direction from `P` to `L`, let `a` lie in the cone of squares and let `P(a)`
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

/-- If `L_a` and `L_b` commute, then `P(a) b = a² b`. -/
theorem quadratic_apply_of_commute {a b : J}
    (h : Commute (LinearMap.mulLeft R a) (LinearMap.mulLeft R b)) :
    quadratic R a b = a * a * b := by
  have hab : a * (a * b) = a * a * b := by
    have h := LinearMap.congr_fun h.eq a
    simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_comm b] using h
  rw [quadratic_apply, hab, two_smul, add_sub_cancel_right]

private theorem commute_mulLeft_sum_smul_left {ι : Type*} [Fintype ι] {x : ι → J} {b : J}
    {a : ι → R}
    (h : ∀ i, a i ≠ 0 → Commute (LinearMap.mulLeft R (x i)) (LinearMap.mulLeft R b)) :
    Commute (LinearMap.mulLeft R (∑ i, a i • x i)) (LinearMap.mulLeft R b) := by
  refine LinearMap.ext fun w ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : a i = 0
  · rw [hi, zero_smul, zero_smul]
  · exact congrArg (a i • ·) (LinearMap.congr_fun (h i hi).eq w)

variable [IsCommJordan J] [Invertible (2 : R)] {p : J}

/-- `L_b` commutes with `L_p` for an idempotent `p` iff `b` has no component in the half Peirce
space of `p`. -/
theorem commute_mulLeft_iff_peirceHalf_eq_zero (hp : IsIdempotentElem p) {b : J} :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R b) ↔ peirceHalf R p b = 0 := by
  constructor
  · intro h
    have h1 : p * (b * p) = b * (p * p) := LinearMap.congr_fun h.eq p
    rw [hp.eq, mul_comm b p] at h1
    rw [peirceHalf_apply, h1, sub_self]
  · intro h
    have hb : b = peirceOne R p b + peirceZero R p b := by
      simpa only [h, add_zero] using (peirceOne_add_peirceHalf_add_peirceZero (R := R) p b).symm
    refine LinearMap.ext fun w ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
    rw [hb, add_mul, add_mul, mul_add, mul_left_comm_of_mem_peirceSpace_one_or_zero hp.eq
      (Or.inl (peirceOne_mem_peirceSpace (R := R) hp.eq b)),
      mul_left_comm_of_mem_peirceSpace_one_or_zero hp.eq
      (Or.inr (peirceZero_mem_peirceSpace (R := R) hp.eq b))]

private theorem commute_mulLeft_mul_of_isIdempotentElem (hp : IsIdempotentElem p) {x y : J}
    (hx : Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R x))
    (hy : Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R y)) :
    Commute (LinearMap.mulLeft R p) (LinearMap.mulLeft R (x * y)) := by
  have hx' (w : J) : p * (x * w) = x * (p * w) := LinearMap.congr_fun hx.eq w
  have hy' : p * (p * y) = p * y := by
    have h : p * (y * p) = y * (p * p) := LinearMap.congr_fun hy.eq p
    rwa [hp.eq, mul_comm y p] at h
  rw [commute_mulLeft_iff_peirceHalf_eq_zero hp, peirceHalf_apply, hx', hx', hy', sub_self]

end Basic

section PeirceBlock

variable {ι R J : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Invertible (2 : R)]
  [NonAssocCommRing J] [Module R J] [SMulCommClass R J J] [IsCommJordan J] {c : ι → J}

/-- An element is determined by its components in the Peirce blocks of a complete system. -/
theorem ext_peirceBlockProj (hc : IsCompleteSystem c) {x y : J}
    (h : ∀ i j, peirceBlockProj R c i j x = peirceBlockProj R c i j y) : x = y := by
  let _ := (isInternal_peirceBlock (R := R) hc).chooseDecomposition
  refine (DirectSum.decompose (peirceBlock R c)).injective (DFinsupp.ext fun s ↦ ?_)
  induction s using Sym2.ind with
  | _ i j => exact Subtype.ext (by simpa only [coe_decompose_peirceBlock hc] using h i j)

private theorem peirceBlockProj_apply_of_forall_mem (hc : IsCompleteSystem c)
    {f : Module.End R J} {μ : ι → ι → R}
    (hf : ∀ i j, ∀ y ∈ peirceBlock R c s(i, j), f y = μ i j • y) (i j : ι) (y : J) :
    peirceBlockProj R c i j (f y) = μ i j • peirceBlockProj R c i j y := by
  have h : (⊤ : Submodule R J) ≤
      LinearMap.eqLocus (peirceBlockProj R c i j ∘ₗ f) (μ i j • peirceBlockProj R c i j) := by
    rw [← iSup_peirceBlock_eq_top (R := R) hc]
    refine iSup_le fun s z hz ↦ ?_
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply]
    by_cases hs : s = s(i, j)
    · subst hs
      rw [hf i j z hz, map_smul]
    · induction s using Sym2.ind with
      | _ k l =>
        rw [hf k l z hz, map_smul, peirceBlockProj_apply_of_ne hc hs hz, smul_zero, smul_zero]
  exact h trivial

/-- Multiplication by `∑ k, a k • c k` scales the component in `J_ij` by `(a i + a j) / 2`. -/
theorem peirceBlockProj_sum_smul_mul (hc : IsCompleteSystem c) (a : ι → R) (i j : ι) (y : J) :
    peirceBlockProj R c i j ((∑ k, a k • c k) * y) =
      ((a i + a j) * ⅟(2 : R)) • peirceBlockProj R c i j y :=
  peirceBlockProj_apply_of_forall_mem hc (f := LinearMap.mulLeft R (∑ k, a k • c k))
    (μ := fun i j ↦ (a i + a j) * ⅟(2 : R))
    (fun _ _ _ hy ↦ sum_smul_mul_of_mem_peirceBlock hc a hy) i j y

/-- The quadratic representation of `∑ k, a k • c k` scales the component in `J_ij` by
`a i * a j`. -/
theorem peirceBlockProj_quadratic_sum_smul (hc : IsCompleteSystem c) (a : ι → R) (i j : ι)
    (y : J) :
    peirceBlockProj R c i j (quadratic R (∑ k, a k • c k) y) =
      (a i * a j) • peirceBlockProj R c i j y :=
  peirceBlockProj_apply_of_forall_mem hc (μ := fun i j ↦ a i * a j)
    (fun _ _ _ hy ↦ quadratic_sum_smul_of_mem_peirceBlock hc a hy) i j y

/-- For `a = ∑ k, a k • c k`, the component of `[L_a, L_b] a` in `J_ij` is `-(a i - a j)² / 4`
times the component of `b`. -/
theorem peirceBlockProj_commutator_apply (hc : IsCompleteSystem c) (a : ι → R) (b : J)
    (i j : ι) :
    peirceBlockProj R c i j ((∑ k, a k • c k) * (b * ∑ k, a k • c k) -
        b * ((∑ k, a k • c k) * ∑ k, a k • c k)) =
      -(⅟(2 : R) * (a i - a j)) ^ 2 • peirceBlockProj R c i j b := by
  rw [mul_comm b, mul_comm b, map_sub, peirceBlockProj_sum_smul_mul hc,
    peirceBlockProj_sum_smul_mul hc, hc.sum_smul_mul_sum_smul,
    peirceBlockProj_sum_smul_mul hc, smul_smul, ← sub_smul]
  congr 1
  linear_combination (a i * a i + a j * a j) * ⅟(2 : R) * invOf_mul_self (2 : R)

/-- An element all of whose off-diagonal components vanish is the sum of its components in the
spaces `J_1(c i)`. -/
theorem sum_peirceOne_eq_self (hc : IsCompleteSystem c) {b : J}
    (h : ∀ i j, i ≠ j → peirceBlockProj R c i j b = 0) : ∑ i, peirceOne R (c i) b = b := by
  refine ext_peirceBlockProj (R := R) hc fun k l ↦ ?_
  have hmem (i : ι) : peirceOne R (c i) b ∈ peirceBlock R c s(i, i) := by
    simpa only [peirceBlockProj_diag] using peirceBlockProj_mem (R := R) hc i i b
  rw [map_sum]
  by_cases hkl : k = l
  · subst hkl
    rw [Finset.sum_eq_single k (fun i _ hi ↦ peirceBlockProj_apply_of_ne hc (by simpa using hi)
      (hmem i)) (by simp), peirceBlockProj_apply_of_mem hc (hmem k), peirceBlockProj_diag]
  · rw [h k l hkl]
    refine Finset.sum_eq_zero fun i _ ↦ peirceBlockProj_apply_of_ne hc (fun hs ↦ hkl ?_) (hmem i)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

omit [DecidableEq ι] in
/-- If `b` lies in the sum of the spaces `J_1(c i)`, then `L_b` commutes with every `L_(c j)`. -/
theorem commute_mulLeft_of_mem_iSup_peirceSpace_one (hc : IsCompleteSystem c) {b : J}
    (hb : b ∈ ⨆ i, peirceSpace R (c i) 1) (j : ι) :
    Commute (LinearMap.mulLeft R (c j)) (LinearMap.mulLeft R b) := by
  refine Submodule.iSup_induction _ (motive := fun b ↦
    Commute (LinearMap.mulLeft R (c j)) (LinearMap.mulLeft R b)) hb (fun i x hx ↦ ?_) ?_
    fun x y hx hy ↦ ?_
  · by_cases hij : i = j
    · subst hij
      exact LinearMap.ext
        (mul_left_comm_of_mem_peirceSpace_one_or_zero (hc.isIdempotentElem i).eq (Or.inl hx))
    · refine LinearMap.ext (mul_left_comm_of_mem_peirceSpace_one_or_zero (R := R)
        (hc.isIdempotentElem j).eq (Or.inr (mem_peirceSpace.mpr ?_)))
      rw [zero_smul, mul_comm]
      exact mul_eq_zero_of_mem_peirceSpace_one_of_mem_peirceSpace_zero (R := R)
        (hc.isIdempotentElem i).eq hx (mem_peirceSpace.mpr (by simp [hc.orthogonal hij]))
  · simp
  · refine LinearMap.ext fun w ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, add_mul, mul_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun hx.eq w) (LinearMap.congr_fun hy.eq w)

omit [DecidableEq ι] in
private theorem quadratic_sum_smul_comp (hc : IsCompleteSystem c) (a b : ι → R) :
    quadratic R (∑ k, a k • c k) ∘ₗ quadratic R (∑ k, b k • c k) =
      quadratic R (∑ k, (a k * b k) • c k) := by
  classical
  refine LinearMap.ext fun y ↦ ext_peirceBlockProj (R := R) hc fun i j ↦ ?_
  rw [LinearMap.comp_apply, peirceBlockProj_quadratic_sum_smul hc,
    peirceBlockProj_quadratic_sum_smul hc, peirceBlockProj_quadratic_sum_smul hc, smul_smul,
    mul_mul_mul_comm]

end PeirceBlock

section Field

variable {ι K J : Type*} [Fintype ι] [Field K] [NeZero (2 : K)] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] {c : ι → J} {a : ι → K} {b : J}

/-- Let `a = ∑ i, a i • c i` with distinct `a i`. Then `L_a` and `L_b` commute iff `b` lies in the
sum of the spaces `J_1(c i)`. -/
theorem commute_mulLeft_sum_smul_iff_mem_iSup (hc : IsCompleteSystem c)
    (ha : Function.Injective a) :
    Commute (LinearMap.mulLeft K (∑ i, a i • c i)) (LinearMap.mulLeft K b) ↔
      b ∈ ⨆ i, peirceSpace K (c i) 1 := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine ⟨fun h ↦ ?_, fun hb ↦ commute_mulLeft_sum_smul_left
    fun i _ ↦ commute_mulLeft_of_mem_iSup_peirceSpace_one hc hb i⟩
  rw [← sum_peirceOne_eq_self (R := K) hc (b := b) fun i j hij ↦ ?_]
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      (peirceOne_mem_peirceSpace (hc.isIdempotentElem i).eq b)
  · have h0 := peirceBlockProj_commutator_apply hc a b i j
    have hab : (∑ k, a k • c k) * (b * ∑ k, a k • c k) =
        b * ((∑ k, a k • c k) * ∑ k, a k • c k) := LinearMap.congr_fun h.eq _
    rw [hab, sub_self, map_zero, eq_comm] at h0
    refine (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero ?_ ?_)))
    · exact (invertibleInvOf (a := (2 : K))).ne_zero
    · exact sub_ne_zero.mpr (ha.ne hij)

/-- Let `a = ∑ i, a i • c i` with distinct `a i`. Then `L_a` and `L_b` commute iff `L_b` commutes
with every `L_(c i)`. -/
theorem commute_mulLeft_sum_smul_iff_forall (hc : IsCompleteSystem c) (ha : Function.Injective a) :
    Commute (LinearMap.mulLeft K (∑ i, a i • c i)) (LinearMap.mulLeft K b) ↔
      ∀ i, Commute (LinearMap.mulLeft K (c i)) (LinearMap.mulLeft K b) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact ⟨fun h ↦ commute_mulLeft_of_mem_iSup_peirceSpace_one hc
    ((commute_mulLeft_sum_smul_iff_mem_iSup hc ha).mp h), fun h ↦
    commute_mulLeft_sum_smul_left fun i _ ↦ h i⟩

variable {κ : Type*} [Fintype κ] [DecidableEq J]

omit [NeZero (2 : K)] [SMulCommClass K J J] [IsCommJordan J] in
private theorem sum_subtype_mul_ne_zero (p : ι → J) (q : κ → J) (γ : ι × κ → K) :
    ∑ s : {s : ι × κ // p s.1 * q s.2 ≠ 0}, γ s.val • (p s.val.1 * q s.val.2) =
      ∑ i, ∑ j, γ (i, j) • (p i * q j) := by
  classical
  rw [← Fintype.sum_prod_type' (fun i j ↦ γ (i, j) • (p i * q j)),
    ← Finset.sum_subtype (Finset.univ.filter fun s : ι × κ ↦ p s.1 * q s.2 ≠ 0) (by simp)
      (fun s ↦ γ s • (p s.1 * q s.2))]
  exact Finset.sum_filter_of_ne fun s _ hs h0 ↦ hs (by rw [h0, smul_zero])

/-- The nonzero products of the members of two operator commuting complete systems form a complete
system. -/
private theorem isCompleteSystem_mul_of_commute {p : ι → J} {q : κ → J} (hp : IsCompleteSystem p)
    (hq : IsCompleteSystem q)
    (h : ∀ i j, Commute (LinearMap.mulLeft K (p i)) (LinearMap.mulLeft K (q j))) :
    IsCompleteSystem fun s : {s : ι × κ // p s.1 * q s.2 ≠ 0} ↦ p s.val.1 * q s.val.2 := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hp1 (i j) : p i * q j ∈ peirceBlock K p s(i, i) := by
    have h : p i * (q j * p i) = q j * (p i * p i) := LinearMap.congr_fun (h i j).eq (p i)
    rwa [(hp.isIdempotentElem i).eq, mul_comm (q j), ← mem_peirceBlock_diag (R := K)] at h
  have hq1 (i j) : p i * q j ∈ peirceBlock K q s(j, j) := by
    have h : p i * (q j * q j) = q j * (p i * q j) := LinearMap.congr_fun (h i j).eq (q j)
    rwa [(hq.isIdempotentElem j).eq, eq_comm, ← mem_peirceBlock_diag (R := K)] at h
  refine ⟨fun s ↦ s.property, fun s t hst ↦ ?_, ?_⟩
  · by_cases h1 : s.val.1 = t.val.1
    · have h2 : s.val.2 ≠ t.val.2 := fun h2 ↦ hst (Subtype.ext (Prod.ext h1 h2))
      exact mul_eq_zero_of_mem_peirceBlock_disjoint hq h2 h2 h2 h2 (hq1 _ _) (hq1 _ _)
    · exact mul_eq_zero_of_mem_peirceBlock_disjoint hp h1 h1 h1 h1 (hp1 _ _) (hp1 _ _)
  · have h1 := sum_subtype_mul_ne_zero (K := K) p q fun _ ↦ 1
    simp only [one_smul] at h1
    simp only [h1, ← Finset.mul_sum, hq.sum_eq_one, mul_one, hp.sum_eq_one]

end Field

section RealClosed

variable {K J : Type*} [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] {a b : J}

private theorem exists_isCompleteSystem_of_commute
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → J) (α β : ι → K),
      IsCompleteSystem r ∧ a = ∑ i, α i • r i ∧ b = ∑ i, β i • r i := by
  classical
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
    obtain ⟨n, c, f, hc, hf⟩ := hr.exists_frame_refinement K
    have hsum (γ : ι → K) : ∑ i, γ i • r i = ∑ j, γ (f j) • c j := by
      rw [← Finset.sum_fiberwise Finset.univ f]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hf, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    exact ⟨n, c, α ∘ f, β ∘ f, hc, ha.trans (hsum α), hb.trans (hsum β)⟩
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
/-- The unital subalgebra of all `b` such that `L_b` commutes with `L_a`. -/
def operatorCommutant (a : J) : NonUnitalSubalgebra K J where
  carrier := {b | Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := LinearMap.ext fun w ↦ by
    simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply, add_mul, mul_add] using
      congrArg₂ (· + ·) (LinearMap.congr_fun hx.eq w) (LinearMap.congr_fun hy.eq w)
  smul_mem' r x hx := LinearMap.ext fun w ↦ by
    simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply, smul_mul_assoc, mul_smul_comm] using
      congrArg (r • ·) (LinearMap.congr_fun hx.eq w)
  mul_mem' {x y} hx hy := by
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    obtain ⟨n, p, α, hp, hα, rfl⟩ := spectralResolution K a
    exact (commute_mulLeft_sum_smul_iff_forall hp hα).mpr fun i ↦
      commute_mulLeft_mul_of_isIdempotentElem (hp.isIdempotentElem i)
        ((commute_mulLeft_sum_smul_iff_forall hp hα).mp hx i)
        ((commute_mulLeft_sum_smul_iff_forall hp hα).mp hy i)

/-- Membership in the operator commutant is operator commutation. -/
@[simp]
theorem mem_operatorCommutant :
    b ∈ operatorCommutant K a ↔ Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) :=
  Iff.rfl

/-- Membership in the operator commutant is a symmetric relation. -/
theorem mem_operatorCommutant_comm : b ∈ operatorCommutant K a ↔ a ∈ operatorCommutant K b :=
  ⟨Commute.symm, Commute.symm⟩

variable (K a) in
/-- Every element lies in its own operator commutant. -/
theorem self_mem_operatorCommutant : a ∈ operatorCommutant K a :=
  Commute.refl _

variable (K a) in
/-- The unit lies in every operator commutant. -/
theorem one_mem_operatorCommutant : 1 ∈ operatorCommutant K a :=
  mem_operatorCommutant.mpr (LinearMap.ext fun w ↦ by simp)

/-- The operator commutant of `a = ∑ i, a i • c i` with distinct `a i` is the sum of the spaces
`J_1(c i)`. -/
theorem toSubmodule_operatorCommutant_sum_smul {ι : Type*} [Fintype ι] {c : ι → J} {α : ι → K}
    (hc : IsCompleteSystem c) (hα : Function.Injective α) :
    (operatorCommutant K (∑ i, α i • c i)).toSubmodule = ⨆ i, peirceSpace K (c i) 1 :=
  Submodule.ext fun _ ↦ commute_mulLeft_sum_smul_iff_mem_iSup hc hα

/-- The operator commutant is closed under the functional calculus. -/
theorem spectralMap_mem_operatorCommutant (hb : b ∈ operatorCommutant K a) (f : K → K) :
    spectralMap K f b ∈ operatorCommutant K a := by
  obtain ⟨n, q, β, hq, hβ, hrep⟩ := spectralResolution K b
  rw [mem_operatorCommutant_comm, hrep] at hb
  rw [mem_operatorCommutant_comm, spectralMap_eq_sum_of_isCompleteSystem hq hrep]
  exact commute_mulLeft_sum_smul_left fun j _ ↦
    (commute_mulLeft_sum_smul_iff_forall hq hβ).mp hb j

/-- The operator commutant is closed under `(x, y) ↦ P(x) y`. -/
theorem quadratic_mem_operatorCommutant {x y : J} (hx : x ∈ operatorCommutant K a)
    (hy : y ∈ operatorCommutant K a) : quadratic K x y ∈ operatorCommutant K a := by
  rw [quadratic_apply]
  exact sub_mem (SMulMemClass.smul_mem 2 (mul_mem hx (mul_mem hx hy)))
    (mul_mem (mul_mem hx hx) hy)

end RealClosed

section Trace

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [Module.Finite K V] {B : LinearMap.BilinForm K V}

private theorem eq_zero_of_trace_mul_self_eq_zero (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    {N : Module.End K V} (hN : ∀ x y, B (N x) y = -B x (N y))
    (h : LinearMap.trace K V (N * N) = 0) : N = 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hcoord (x : V) (i) : B (v i) x = v.repr x i * B (v i) (v i) := by
    conv_lhs => rw [← v.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [show B (v i) (v j) = 0 from hv hji.symm,
      mul_zero]) (by simp)
  have hle (i) : v.repr (N (N (v i))) i ≤ 0 := by
    have h1 : v.repr (N (N (v i))) i * B (v i) (v i) = -B (N (v i)) (N (v i)) := by
      rw [← hcoord, hN, neg_neg]
    have h2 : 0 ≤ B (N (v i)) (N (v i)) := by
      by_cases h0 : N (v i) = 0
      · simp [h0]
      · exact (hpos _ h0).le
    exact nonpos_of_mul_nonpos_left (h1.trans_le (neg_nonpos.mpr h2)) (hpos _ (v.ne_zero i))
  have hsum : ∑ i, v.repr (N (N (v i))) i = 0 := by
    rw [LinearMap.trace_eq_matrix_trace K v] at h
    simpa only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp]
      using h
  refine v.ext fun i ↦ by_contra fun hne ↦ ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hle i).mp hsum i (Finset.mem_univ i)
  have h2 := hcoord (N (N (v i))) i
  rw [h1, zero_mul, ← neg_eq_zero, ← hN] at h2
  exact (hpos _ hne).ne' h2

private theorem commute_mul_self_of_mul_eq (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    {S T : Module.End K V} (hS : B.IsSelfAdjoint S) (hT : B.IsSelfAdjoint T)
    (h : S * T * T * S = T * S * S * T) : Commute (S * S) T := by
  have hN := eq_zero_of_trace_mul_self_eq_zero hB hpos (N := S * S * T - T * S * S) ?_ ?_
  · exact (sub_eq_zero.mp hN).trans (mul_assoc _ _ _)
  · intro x y
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
    rw [hS, hS, hT, hT, hS, hS, neg_sub]
  · -- Each of the four terms of `N * N` has the trace of `S ^ 4 * T ^ 2`.
    have h1 : LinearMap.trace K V (S * S * (T * S * S * T)) =
        LinearMap.trace K V (S * (S * S * S * T * T)) := by
      rw [← h, LinearMap.trace_mul_comm K S]
      exact congrArg _ (by noncomm_ring)
    have h2 := LinearMap.trace_mul_comm K (S * S * T * T) (S * S)
    have h3 := LinearMap.trace_mul_comm K T (S * S * S * S * T)
    have h4 : LinearMap.trace K V (T * S * S * T * (S * S)) =
        LinearMap.trace K V (S * S * (T * S * S * T)) := LinearMap.trace_mul_comm K _ _
    have hexp : (S * S * T - T * S * S) * (S * S * T - T * S * S) =
        S * S * (T * S * S * T) - S * S * T * T * (S * S) - T * (S * S * S * S * T) +
          T * S * S * T * (S * S) := by noncomm_ring
    rw [hexp, map_add, map_sub, map_sub, h4, h1, h2, h3]
    simp only [← mul_assoc]
    ring

end Trace

section Ordered

variable {K J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J]
  [IsFormallyReal J] {a b : J}

/-- If `a` and `b` lie in the cone of squares and `L_a` and `L_b` commute, then `a * b` lies in the
cone of squares. -/
theorem mul_mem_squareCone_of_commute (ha : a ∈ squareCone J) (hb : b ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b)) : a * b ∈ squareCone J := by
  obtain ⟨n, c, α, β, hc, rfl, rfl⟩ := commute_mulLeft_iff_exists_frame.mp h
  rw [hc.sum_smul_mem_squareCone_iff] at ha hb
  rw [hc.sum_smul_mul_sum_smul, hc.sum_smul_mem_squareCone_iff]
  exact fun i ↦ mul_nonneg (ha i) (hb i)

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] [Module.Finite K J]
  [IsFormallyReal J] in
/-- The trace form of the half Peirce component of `b` with itself. -/
private theorem traceForm_peirceHalf_self [Invertible (2 : K)] {p : J} (hp : IsIdempotentElem p) :
    traceForm K (peirceHalf K p b) (peirceHalf K p b) =
      4 * (traceForm K b (p * b) - traceForm K (p * b) (p * b)) := by
  have hB := traceForm_assoc K (J := J)
  have hhalf {y : J} (hy : p * y = ⅟(2 : K) • y) :
      traceForm K (peirceHalf K p b) y = traceForm K b y := by
    rw [peirceHalf_apply, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hB, hB, hB, hy, mul_smul_comm, hy]
    simp only [map_smul, smul_eq_mul]
    linear_combination (1 - 2 * ⅟(2 : K)) * traceForm K b y * invOf_mul_self (2 : K)
  rw [hhalf (mem_peirceSpace.mp (peirceHalf_mem_peirceSpace hp.eq b)), peirceHalf_apply, map_sub,
    map_smul, map_smul, ← hB p b (p * b), smul_eq_mul, smul_eq_mul, mul_sub]

/-- An idempotent `p` with `P(b) p ∈ J_1(p)` operator commutes with `b`. -/
private theorem commute_mulLeft_of_mul_quadratic_eq {p : J} (hp : IsIdempotentElem p)
    (h : p * quadratic K b p = quadratic K b p) :
    Commute (LinearMap.mulLeft K p) (LinearMap.mulLeft K b) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hB := traceForm_assoc K (J := J)
  have h1 : traceForm K p (b * b * p) = traceForm K b (p * b) := by
    rw [mul_comm (b * b), ← hB, hp.eq, traceForm_comm, hB, mul_comm b p]
  have h2 : traceForm K 1 (b * b * p) = traceForm K b (p * b) := by
    rw [← hB, mul_one, hB, mul_comm b p]
  have h3 : traceForm K p (b * (b * p)) = traceForm K (p * b) (p * b) := by
    rw [← hB, mul_comm b p]
  have h4 : traceForm K 1 (b * (b * p)) = traceForm K b (p * b) := by
    rw [← hB, mul_one, mul_comm b p]
  -- The hypothesis gives `B(1 - p, P(b) p) = 0`. The left side is `2 (B(b, p b) - B(p b, p b))`.
  have h5 : traceForm K p (quadratic K b p) = traceForm K 1 (quadratic K b p) := by
    rw [← mul_one p, hB, mul_one, h]
  rw [quadratic_apply, map_sub, map_sub, map_smul, map_smul, h1, h2, h3, h4, smul_eq_mul,
    smul_eq_mul] at h5
  rw [commute_mulLeft_iff_peirceHalf_eq_zero hp]
  by_contra hne
  have hpos : 0 < traceForm K (peirceHalf K p b) (peirceHalf K p b) := posDef_traceForm K _ hne
  rw [traceForm_peirceHalf_self hp] at hpos
  linarith

omit [IsRealClosed K] [Module.Finite K J] [IsFormallyReal J] in
/-- If `τ i` is the largest eigenvalue of `∑ j, τ j • p j`, attained only at `i`, then `J_1(p i)` is
an eigenspace of its quadratic representation. An operator `P(b)` that commutes with the latter maps
`p i` into this space. -/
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
  have h1 : quadratic K b (p i) = peirceBlockProj K p i i (quadratic K b (p i)) := by
    refine ext_peirceBlockProj (R := K) hp fun k l ↦ ?_
    by_cases hkl : s(i, i) = s(k, l)
    · obtain ⟨rfl, rfl⟩ : i = k ∧ i = l := by simpa [and_comm] using hkl
      rw [peirceBlockProj_apply_of_mem hp (peirceBlockProj_mem hp i i _)]
    · rw [hz k l (Ne.symm hkl), peirceBlockProj_apply_of_ne hp hkl (peirceBlockProj_mem hp i i _)]
  rw [h1]
  exact mem_peirceBlock_diag.mp (peirceBlockProj_mem hp i i _)

/-- If `a` lies in the cone of squares and `P(a)` commutes with `P(b)`, then `L_a` commutes with
`L_b`. Without the hypothesis on `a` this fails: take `a = σ_x` and `b = σ_z` among the Hermitian
`2 × 2` matrices. -/
theorem commute_mulLeft_of_commute_quadratic (ha : a ∈ squareCone J)
    (h : Commute (quadratic K a) (quadratic K b)) :
    Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) := by
  classical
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

/-- For `a` in the cone of squares, `P(a)` and `P(b)` commute iff `L_a` and `L_b` commute. -/
theorem commute_quadratic_iff_commute_mulLeft (ha : a ∈ squareCone J) :
    Commute (quadratic K a) (quadratic K b) ↔
      Commute (LinearMap.mulLeft K a) (LinearMap.mulLeft K b) :=
  ⟨commute_mulLeft_of_commute_quadratic ha, commute_quadratic_of_commute_mulLeft⟩

/-- If `P(x) y² = P(y) x²`, then `L_(x²)` and `L_y` commute. -/
theorem commute_mulLeft_mul_self_of_quadratic_apply_eq {x y : J}
    (h : quadratic K x (y * y) = quadratic K y (x * x)) :
    Commute (LinearMap.mulLeft K (x * x)) (LinearMap.mulLeft K y) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsq (z : J) : quadratic K (z * z) = quadratic K z * quadratic K z :=
    (quadratic_comp_quadratic_of_commute (Commute.refl _)).symm
  refine commute_mulLeft_of_commute_quadratic (mem_squareCone.mpr ⟨x, rfl⟩) ?_
  rw [hsq]
  refine commute_mul_self_of_mul_eq (B := traceForm K) ⟨fun u v ↦ traceForm_comm K u v⟩
    (fun u hu ↦ posDef_traceForm K u hu) (isSelfAdjoint_quadratic (traceForm_assoc K) x)
    (isSelfAdjoint_quadratic (traceForm_assoc K) y) ?_
  have h2 := isSMulRegular_two K J
  have hxy := congrArg (quadratic K) h
  rw [fundamentalFormula K h2, fundamentalFormula K h2, hsq, hsq] at hxy
  exact hxy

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
  exact quadratic_comp_quadratic_of_commute (mem_operatorCommutant.mp
    (jordanSqrt_mem_operatorCommutant (mem_operatorCommutant_comm.mp
      (jordanSqrt_mem_operatorCommutant (mem_operatorCommutant_comm.mp h)))))

/-- If `a` and `b` operator commute and `a` lies in the cone of squares, then `P(√a) b = a b`. -/
theorem quadratic_jordanSqrt_apply_of_commute (ha : a ∈ squareCone J)
    (h : Commute (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b)) :
    quadratic ℝ (jordanSqrt a) b = a * b := by
  rw [quadratic_apply_of_commute (mem_operatorCommutant.mp (mem_operatorCommutant_comm.mp
    (jordanSqrt_mem_operatorCommutant (mem_operatorCommutant_comm.mp h)))),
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
    exact hb2 ▸ mul_mem h1 h1
  · rw [quadratic_jordanSqrt_apply_of_commute ha h, quadratic_jordanSqrt_apply_of_commute hb h.symm,
      mul_comm]

end Real

end TauCeti.Jordan
