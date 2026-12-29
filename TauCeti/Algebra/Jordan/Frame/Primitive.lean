/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Peirce
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Peirce subalgebras, primitive idempotents and Jordan frames

In a commutative Jordan algebra without `2`-torsion, `c * d = d` for an idempotent `d` exactly
when its `1`-Peirce space lies in that of `c`. Here `c` need not be idempotent.

In a finite-dimensional unital commutative algebra over a field, the `1`-space of `c ≠ 1` and the
`0`-space of `c ≠ 0` have smaller dimension than the algebra. For an idempotent `c ≠ 1` in the
Jordan case with `2` invertible, the same bound holds for `peirceOneSubalgebra K hc`.

For an idempotent `c` in a commutative Jordan algebra over a commutative ring with `2`
invertible, primitivity of elements of `peirceOneSubalgebra R hc` agrees with ambient
primitivity. A nonzero `c` is primitive exactly when that subalgebra has only the idempotents `0`
and `1`.

For commutative Jordan algebras finitely generated and torsion-free as modules over a domain with
`2 ≠ 0`, we prove frame existence and completion in the unital case. With `2` invertible we
decompose idempotents even without a unit. The proofs use frame refinement, directly for
completion and via frame existence in the Peirce subalgebra for decomposition.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
-/

public section

namespace TauCeti.Jordan

/-! ## Idempotents below an idempotent -/

section SubIdempotent

/-- In a commutative Jordan algebra without `2`-torsion, an idempotent `d` fixed by `c` has its
`1`-Peirce space contained in the `1`-Peirce space of `c`: `c - d` lies in `J_0(d)`, which
annihilates `J_1(d)`. Idempotence of `c` is not required. -/
theorem _root_.IsIdempotentElem.mul_eq_self_of_mul_eq_self {J : Type*}
    [NonUnitalNonAssocCommRing J] [IsCommJordan J] {c d x : J} (hd : IsIdempotentElem d)
    (h2 : IsSMulRegular J (2 : ℕ)) (hcd : c * d = d) (hx : d * x = x) : c * x = x := by
  have h0 : (c - d) * x = 0 := by
    rw [mul_comm]
    exact mul_eq_zero_of_mul_eq_self_of_mul_eq_zero h2 hd.eq hx
      (hd.mul_sub_eq_zero_of_mul_eq_self ((mul_comm d c).trans hcd))
  calc c * x = (d + (c - d)) * x := by rw [add_sub_cancel]
    _ = d * x + (c - d) * x := add_mul d (c - d) x
    _ = x := by rw [hx, h0, add_zero]

/-- In a commutative Jordan algebra over a commutative ring `R` without `2`-torsion in the
algebra, an idempotent `d` satisfies `peirceSpace R d 1 ≤ peirceSpace R c 1` iff `c * d = d`. -/
theorem _root_.IsIdempotentElem.peirceSpace_one_le_iff_mul_eq {R J : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]
    [IsCommJordan J] {c d : J} (hd : IsIdempotentElem d)
    (h2 : IsSMulRegular J (2 : ℕ)) :
    peirceSpace R d 1 ≤ peirceSpace R c 1 ↔ c * d = d := by
  refine ⟨fun h ↦ ?_, fun hcd _ hx ↦ ?_⟩
  · simpa only [mem_peirceSpace, one_smul] using
      h (mem_peirceSpace.mpr (by rw [one_smul, hd.eq]))
  · rw [mem_peirceSpace, one_smul] at hx ⊢
    exact hd.mul_eq_self_of_mul_eq_self h2 hcd hx

end SubIdempotent

/-! ## Strict dimension drop for extreme Peirce spaces -/

section Finrank

variable {K J : Type*} [Field K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [Module.Finite K J]

/-- In a finite-dimensional unital commutative algebra over a field `K`, if `c ≠ 1`, then
`peirceSpace K c 1` has smaller dimension than `J`. -/
theorem finrank_peirceSpace_one_lt {c : J} (hne : c ≠ 1) :
    Module.finrank K (peirceSpace K c 1) < Module.finrank K J := by
  refine Submodule.finrank_lt fun htop ↦ hne ?_
  have h1 : (1 : J) ∈ peirceSpace K c 1 := htop.symm ▸ Submodule.mem_top
  simpa only [mul_one, one_smul] using mem_peirceSpace.mp h1

/-- In a finite-dimensional unital commutative algebra over a field `K`, if `c ≠ 0`, then
`peirceSpace K c 0` has smaller dimension than `J`. -/
theorem finrank_peirceSpace_zero_lt {c : J} (hne : c ≠ 0) :
    Module.finrank K (peirceSpace K c 0) < Module.finrank K J := by
  refine Submodule.finrank_lt fun htop ↦ hne ?_
  have h1 : (1 : J) ∈ peirceSpace K c 0 := htop.symm ▸ Submodule.mem_top
  simpa only [mul_one, zero_smul] using mem_peirceSpace.mp h1

/-- In a finite-dimensional unital commutative Jordan algebra over a field with `2` invertible,
the Peirce subalgebra of an idempotent `c ≠ 1` has smaller dimension than `J`. -/
theorem _root_.IsIdempotentElem.finrank_peirceOneSubalgebra_lt [Invertible (2 : K)] [IsCommJordan J]
    {c : J} (hc : IsIdempotentElem c) (hne : c ≠ 1) :
    Module.finrank K (peirceOneSubalgebra K hc) < Module.finrank K J := by
  rw [← (peirceOneSubalgebra K hc).toSubmoduleEquiv.finrank_eq, toSubmodule_peirceOneSubalgebra]
  exact finrank_peirceSpace_one_lt hne

end Finrank

/-! ## Primitivity in Peirce subalgebras -/

section PrimitiveSubalgebra

variable {R J : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

/-- In a commutative Jordan algebra over a commutative ring `R` with `2` invertible, a nonzero
idempotent `c` is primitive iff the only idempotents of `peirceOneSubalgebra R hc` are `0` and
`1`. -/
theorem _root_.IsIdempotentElem.isPrimitiveIdempotent_iff_forall_peirceOneSubalgebra {c : J}
    (hc : IsIdempotentElem c) (hc0 : c ≠ 0) :
    IsPrimitiveIdempotent c ↔
      ∀ d : peirceOneSubalgebra R hc, IsIdempotentElem d → d = 0 ∨ d = 1 := by
  constructor
  · intro hp d hd
    have hcd := (mem_peirceOneSubalgebra hc).mp d.property
    exact (hp.eq_zero_or_eq (congrArg Subtype.val hd.eq) hcd ((mul_comm _ _).trans hcd)).imp
      Subtype.ext fun h ↦ Subtype.ext (h.trans (coe_one_peirceOneSubalgebra hc).symm)
  · intro h
    refine isPrimitiveIdempotent_of_eq_zero_or_eq hc hc0 fun q hq hcq _ ↦ ?_
    exact (h ⟨q, (mem_peirceOneSubalgebra hc).mpr hcq⟩ (Subtype.ext hq.eq)).imp
      (congrArg Subtype.val)
      fun h1 ↦ (congrArg Subtype.val h1).trans (coe_one_peirceOneSubalgebra hc)

/-- In a commutative Jordan algebra over a commutative ring `R` with `2` invertible, for any
idempotent `c`, an element of `peirceOneSubalgebra R hc` is primitive there iff it is primitive
in the ambient algebra. -/
@[simp]
theorem _root_.TauCeti.isPrimitiveIdempotent_coe_peirceOneSubalgebra_iff {c : J}
    {hc : IsIdempotentElem c} {d : peirceOneSubalgebra R hc} :
    IsPrimitiveIdempotent (d : J) ↔ IsPrimitiveIdempotent d := by
  constructor
  · intro hd
    refine isPrimitiveIdempotent_of_eq_zero_or_eq (Subtype.ext hd.isIdempotentElem.eq)
      (fun h ↦ hd.ne_zero (congrArg Subtype.val h)) fun q hq hdq _ ↦ ?_
    exact (hd.eq_zero_or_eq (congrArg Subtype.val hq.eq) (congrArg Subtype.val hdq)
      (congrArg Subtype.val ((mul_comm _ _).trans hdq))).imp Subtype.ext Subtype.ext
  · intro hd
    refine isPrimitiveIdempotent_of_eq_zero_or_eq (congrArg Subtype.val hd.isIdempotentElem.eq)
      (fun h ↦ hd.ne_zero (Subtype.ext h)) fun q hq hdq _ ↦ ?_
    have hcq : c * q = q :=
      IsIdempotentElem.mul_eq_self_of_mul_eq_self
        (congrArg Subtype.val hd.isIdempotentElem.eq) (isSMulRegular_two R J)
        ((mem_peirceOneSubalgebra hc).mp d.property) hdq
    exact (hd.eq_zero_or_eq (f := ⟨q, (mem_peirceOneSubalgebra hc).mpr hcq⟩)
      (Subtype.ext hq.eq) (Subtype.ext hdq) (Subtype.ext ((mul_comm _ _).trans hdq))).imp
      (congrArg Subtype.val) (congrArg Subtype.val)

end PrimitiveSubalgebra

/-! ## Existence of Jordan frames and idempotent decompositions -/

section FrameExistence

/-- Reindexing along an equivalence preserves and reflects Jordan frames. -/
@[simp]
theorem IsJordanFrame.comp_equiv_iff {ι κ J : Type*} [Fintype ι] [Fintype κ]
    [NonAssocSemiring J] {p : ι → J} (e : κ ≃ ι) :
    IsJordanFrame (p ∘ e) ↔ IsJordanFrame p :=
  ⟨fun h ↦ ⟨(IsCompleteSystem.comp_equiv_iff e).mp h.toIsCompleteSystem,
      fun i ↦ by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        h.isPrimitive (e.symm i)⟩,
    fun h ↦ ⟨(IsCompleteSystem.comp_equiv_iff e).mpr h.toIsCompleteSystem,
      fun i ↦ h.isPrimitive (e i)⟩⟩

/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2 ≠ 0`. Every such algebra with a unit admits a Jordan frame, empty in
the zero algebra. -/
theorem exists_isJordanFrame (K : Type*) [CommRing K] [IsDomain K] [NeZero (2 : K)]
    {J : Type*} [NonAssocCommSemiring J] [IsCommJordan J] [Module K J] [SMulCommClass K J J]
    [Module.IsTorsionFree K J] [Module.Finite K J] :
    ∃ (n : ℕ) (p : Fin n → J), IsJordanFrame p := by
  by_cases h1 : (1 : J) = 0
  · exact ⟨0, Fin.elim0, ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, h1]⟩, fun i ↦ i.elim0⟩⟩
  · have hp : IsCompleteSystem (fun _ : Fin 1 ↦ (1 : J)) :=
      ⟨fun _ ↦ h1, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        by simp only [Fin.sum_univ_one]⟩
    obtain ⟨n, p, -, hp', -⟩ := hp.exists_frame_refinement K
    exact ⟨n, p, hp'⟩

/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2` invertible. Every idempotent is a finite sum of pairwise orthogonal
primitive idempotents in its `1`-Peirce space, even without a unit. -/
theorem exists_sum_isPrimitiveIdempotent_of_isIdempotentElem (K : Type*) [CommRing K] [IsDomain K]
    [Invertible (2 : K)] {J : Type*} [NonUnitalNonAssocCommRing J] [IsCommJordan J] [Module K J]
    [SMulCommClass K J J] [Module.IsTorsionFree K J] [Module.Finite K J] {c : J}
    (hc : IsIdempotentElem c) :
    ∃ (n : ℕ) (p : Fin n → J),
      (∀ i, IsPrimitiveIdempotent (p i)) ∧ (Pairwise fun i j ↦ p i * p j = 0) ∧
        (∀ i, c * p i = p i) ∧ ∑ i, p i = c := by
  let : NeZero (2 : K) := ⟨Invertible.ne_zero 2⟩
  let : Module.IsTorsionFree K (peirceOneSubalgebra K hc) :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective fun _ _ ↦ rfl
  obtain ⟨n, q, hq⟩ := exists_isJordanFrame K (J := peirceOneSubalgebra K hc)
  refine ⟨n, fun i ↦ (q i : J),
    fun i ↦ isPrimitiveIdempotent_coe_peirceOneSubalgebra_iff.mpr (hq.isPrimitive i),
    fun i j hij ↦ congrArg Subtype.val (hq.orthogonal hij),
    fun i ↦ (mem_peirceOneSubalgebra hc).mp (q i).property, ?_⟩
  simpa only [AddSubmonoidClass.coe_finsetSum, coe_one_peirceOneSubalgebra] using
    congrArg Subtype.val hq.sum_eq_one

/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2 ≠ 0`. In the unital case every idempotent is an initial sum of a
Jordan frame. -/
theorem exists_isJordanFrame_sum_of_isIdempotentElem (K : Type*) [CommRing K] [IsDomain K]
    [NeZero (2 : K)] {J : Type*} [NonAssocCommRing J] [IsCommJordan J] [Module K J]
    [SMulCommClass K J J] [Module.IsTorsionFree K J] [Module.Finite K J] {c : J}
    (hc : IsIdempotentElem c) :
    ∃ (n₁ n₀ : ℕ) (p : Fin (n₁ + n₀) → J),
      IsJordanFrame p ∧ ∑ i : Fin n₁, p (Fin.castAdd n₀ i) = c := by
  by_cases hc0 : c = 0
  · obtain ⟨n₀, q, hq⟩ := exists_isJordanFrame K (J := J)
    exact ⟨0, n₀, q ∘ finCongr (Nat.zero_add n₀),
      (IsJordanFrame.comp_equiv_iff (finCongr (Nat.zero_add n₀))).mpr hq,
      by simp only [Finset.univ_eq_empty, Finset.sum_empty, hc0]⟩
  by_cases hc1 : c = 1
  · obtain ⟨n₁, q, hq⟩ := exists_isJordanFrame K (J := J)
    refine ⟨n₁, 0, q, hq, ?_⟩
    have hq' : (fun i : Fin n₁ ↦ q (Fin.castAdd 0 i)) = q := funext fun i ↦ congrArg q (Fin.ext rfl)
    rw [hq', hq.sum_eq_one, hc1]
  have hp : IsCompleteSystem (fun b : Bool ↦ cond b c (1 - c)) :=
    ⟨fun b ↦ by
       cases b
       · exact sub_ne_zero.mpr (Ne.symm hc1)
       · exact hc0,
     fun a b hab ↦ by
       cases a <;> cases b
       · exact absurd rfl hab
       · simp only [Bool.cond_false, Bool.cond_true, sub_mul, one_mul, hc.eq, sub_self]
       · simp only [Bool.cond_true, Bool.cond_false, mul_sub, mul_one, hc.eq, sub_self]
       · exact absurd rfl hab,
     by rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_sub_cancel]⟩
  obtain ⟨m, q, f, hq, hf⟩ := hp.exists_frame_refinement K
  let e₁ := (Fintype.equivFin {j : Fin m // f j = true}).symm
  let e₀ := (Fintype.equivFin {j : Fin m // f j ≠ true}).symm
  let σ : Fin (Fintype.card {j : Fin m // f j = true} +
        Fintype.card {j : Fin m // f j ≠ true}) ≃ Fin m :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₀).trans (Equiv.sumCompl _))
  refine ⟨_, _, q ∘ σ, (IsJordanFrame.comp_equiv_iff σ).mpr hq, ?_⟩
  calc ∑ i, (q ∘ σ) (Fin.castAdd _ i)
      = ∑ i, q (e₁ i).val := Finset.sum_congr rfl fun i _ ↦ by
        simp only [Function.comp_apply, σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    _ = ∑ j : {j : Fin m // f j = true}, q j.val :=
        Equiv.sum_comp e₁ (fun j : {j : Fin m // f j = true} ↦ q j.val)
    _ = ∑ j with f j = true, q j :=
        (Finset.sum_subtype (Finset.univ.filter fun j ↦ f j = true) (fun _ ↦ by simp) q).symm
    _ = c := (hf true).symm

end FrameExistence

end TauCeti.Jordan
