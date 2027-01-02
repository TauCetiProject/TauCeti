/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Multilinear.Family

/-!
# The relation of families of components is a differential

Let `M` and `M'` be ungraded `A∞` right modules over a differential algebra `(A, d)`, over a ring of
characteristic two. The families `F` of multilinear components `F_{n+1} : M ⊗ A^{⊗ n} → M'`,
morphisms or not, form the morphism complex of the differential category of `A∞` modules, whose
differential is the relation of `TauCeti.UngradedAInfinityRightModuleHom.relation`: the morphisms
are its cycles. This file proves that it squares to zero
(`TauCeti.UngradedAInfinityRightModuleHom.relation_relation`). Its Leibniz rule for the composition
of families is `TauCeti.UngradedAInfinityRightModuleHom.relation_compMap`. For `ℤ`-graded modules
the same differential is the graded commutator with the bar differentials,
`TauCeti.AInfinityRightModule.homDifferential`; the modules here carry no grading, so the identity
is checked on components.

The proof separates the terms of the relation which involve the operations of `M` and `M'` from
those which involve only `A` (`TauCeti.UngradedAInfinityRightModuleHom.relation_eq_compMap_add`).
The latter are the relation of `F` between the zero structures, which squares to zero by the
axioms of a differential algebra, and the relations of a module say that this differential sends
the operations `m` to `m ∘ m` (`TauCeti.UngradedAInfinityRightModuleHom.relation_zero_zero_act`).

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.relation_relation`: the relation of the relation of a
  family vanishes.
* `TauCeti.UngradedAInfinityRightModuleHom.relation_apply_of_semiconj`: naturality of the relation
  for linear maps commuting strictly with the operations.
* `TauCeti.IsUngradedDGRightModule.compMap_act_left_succ` and
  `TauCeti.IsUngradedDGRightModule.compMap_act_right_succ`: the composite terms of a family with the
  operations of a differential module.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, [arXiv:math/9910179](https://arxiv.org/abs/math/9910179), Section 4.
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (`A∞` modules over `𝔽₂` and their morphisms).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'}
  (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))

variable {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

/-! ### The relation between zero structures -/

variable (Mm Mm') in
/-- The relation splits into the composite terms with the operations of `M` and of `M'`, and the
relation between the zero structures, which collects the differential and product terms. -/
theorem relation_eq_compMap_add (n : ℕ) :
    relation Mm Mm' F n = compMap F Mm.act n + compMap Mm'.act F n +
      relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F
        n := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  simp only [relation_apply, compMap_apply, _root_.add_apply, LinearMap.add_apply,
    UngradedAInfinityRightModule.zero_act, Pi.zero_apply,
    _root_.zero_apply, LinearMap.zero_apply, map_zero, sum_const_zero, zero_add]
  abel

private theorem relation_zero_seqBlock (b : ℕ → A) (s : ℕ) (m : M) :
    relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F s
        (seqBlock b 0 s) m =
      ∑ l ∈ range s, F s (seqBlock (Function.update b l (d (b l))) 0 s) m +
        ∑ l ∈ range (s - 1), F (s - 1) (seqBlock (seqContract b l) 0 (s - 1)) m := by
  simp [relation_seqBlock, UngradedAInfinityRightModule.zero_act]

/-- Two differential terms at distinct entries occur twice, and a repeated one vanishes. -/
private theorem sum_update_update [CharP R 2] (hd : ∀ a, d (d a) = 0) (b : ℕ → A) (n : ℕ)
    (m : M) :
    ∑ l ∈ range n, ∑ k ∈ range n, F n (seqBlock (Function.update (Function.update b l (d (b l))) k
      (d (Function.update b l (d (b l)) k))) 0 n) m = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p hp h0 h => h0 ?_)
    (fun p hp => by simpa [and_comm] using hp) fun _ _ => rfl
  · rcases eq_or_ne p.1 p.2 with h | h
    · rw [h]
      exact add_self_eq_zero_of_charTwo R _
    · rw [Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
      exact add_self_eq_zero_of_charTwo R _
  · obtain ⟨l, k⟩ := p
    obtain rfl : k = l := congrArg Prod.fst h
    rw [(F n).map_coord_zero (⟨k, by simpa using hp⟩ : Fin n) (by simp [hd]),
      LinearMap.zero_apply]

/-- Two product terms occur twice, by associativity. -/
private theorem sum_contract_contract [CharP R 2] (b : ℕ → A) (n : ℕ) (m : M) :
    ∑ l ∈ range (n - 1), ∑ k ∈ range (n - 1 - 1),
      F (n - 1 - 1) (seqBlock (seqContract (seqContract b l) k) 0 (n - 1 - 1)) m = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ => if p.1 ≤ p.2 then (p.2 + 1, p.1) else (p.2, p.1 - 1))
    (fun p _ => ?_) (fun p _ _ => ?_) (fun p hp => ?_) fun p _ => ?_
  · split_ifs with h
    · rw [seqContract_seqContract b h]
      exact add_self_eq_zero_of_charTwo R _
    · obtain ⟨q, hq⟩ : ∃ q, p.1 = q + 1 := ⟨p.1 - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel, seqContract_seqContract b (by omega)]
      exact add_self_eq_zero_of_charTwo R _
  · split_ifs <;> simp only [ne_eq, Prod.ext_iff] <;> omega
  · simp only [mem_product, mem_range] at hp ⊢
    split_ifs <;> constructor <;> omega
  · obtain ⟨l, k⟩ := p
    by_cases h : l ≤ k
    · simp [h, show ¬ k + 1 ≤ l by omega]
    · simp [h, show k ≤ l - 1 by omega, show l - 1 + 1 = l by omega]

omit [Module R M'] in
/-- The differential terms of a contracted sequence, for a function `Φ` of the sequence which is
additive in the contracted entry: the Leibniz rule splits that entry into two. -/
private theorem sum_contract_update_aux (Φ : (ℕ → A) → M')
    (hd : ∀ a a', d (a * a') = d a * a' + a * d a') (b : ℕ → A) {n p : ℕ} (hp : p < n)
    (hΦ : ∀ x y, Φ (Function.update (seqContract b p) p (x + y)) =
      Φ (Function.update (seqContract b p) p x) + Φ (Function.update (seqContract b p) p y)) :
    ∑ l ∈ range n, Φ (Function.update (seqContract b p) l (d (seqContract b p l))) =
      ∑ l ∈ range (n + 1), Φ (seqContract (Function.update b l (d (b l))) p) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hp
  rw [show p + r + 1 + 1 = p + 2 + r by omega, show p + r + 1 = p + 1 + r by omega]
  simp only [sum_range_add, sum_range_succ]
  rw [seqContract_self, hd, hΦ, seqContract_update_self, seqContract_update_succ, ← add_assoc]
  congr 1
  · congr 2
    refine sum_congr rfl fun l hl => ?_
    rw [seqContract_update_of_lt _ (mem_range.mp hl), seqContract_of_lt (mem_range.mp hl)]
  · refine sum_congr rfl fun l _ => ?_
    rw [show p + 2 + l = p + 1 + l + 1 by omega, seqContract_update_of_gt _ (by omega),
      seqContract_of_gt (by omega)]

/-- The differential terms of a contracted sequence, by the Leibniz rule. -/
private theorem sum_contract_update (hd : ∀ a a', d (a * a') = d a * a' + a * d a') (b : ℕ → A)
    {n p : ℕ} (hp : p < n) (m : M) :
    ∑ l ∈ range n, F n (seqBlock (Function.update (seqContract b p) l (d (seqContract b p l))) 0 n)
        m =
      ∑ l ∈ range (n + 1), F n (seqBlock (seqContract (Function.update b l (d (b l))) p) 0 n) m :=
  sum_contract_update_aux (fun c => F n (seqBlock c 0 n) m) hd b hp fun x y => by
    have h (x : A) := seqBlock_update (b := seqContract b p) (i := 0) (⟨p, hp⟩ : Fin n) x
    simp only [zero_add] at h
    rw [h, h, h, MultilinearMap.map_update_add, LinearMap.add_apply]

/-- The relation between the zero structures squares to zero. -/
private theorem relation_zero_relation_zero [CharP R 2] (hd : IsUngradedDGAlgebra d) (n : ℕ) :
    relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M')
      (relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F)
        n = 0 := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp only [relation_zero_seqBlock, sum_add_distrib]
  rw [sum_update_update F hd.map_map, sum_contract_contract, zero_add, add_zero]
  cases n with
  | zero => simp
  | succ n =>
    refine (congrArg₂ (· + ·) sum_comm (sum_congr rfl fun p hp =>
      sum_contract_update F hd.map_mul b (mem_range.mp hp) m)).trans ?_
    exact add_self_eq_zero_of_charTwo R _

variable (Mm) in
/-- The relation of a family with values in the zero structure consists of the composite terms with
the operations of the source and the relation between the zero structures. -/
theorem relation_zero_right_eq_compMap_add (n : ℕ) :
    relation Mm (0 : UngradedAInfinityRightModule d M') F n =
      compMap F Mm.act n +
        relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F
          n := by
  rw [relation_eq_compMap_add, UngradedAInfinityRightModule.zero_act, compMap_zero_left, add_zero]

/-- The relation of a family between zero structures consists of its differential and product
terms. -/
theorem relation_zero_zero_apply (n : ℕ) (a : Fin n → A) (m : M) :
    relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F n a
        m = ungradedStasheffDiff F d n a m + ungradedStasheffMul F n a m := by
  simp [relation_apply, UngradedAInfinityRightModule.zero_act]

/-- The relation of the operations of a module, between zero structures, is their composite: these
are the `A∞` relations. -/
theorem relation_zero_zero_act [CharP R 2] (Mm : UngradedAInfinityRightModule d M) (n : ℕ) :
    relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M) Mm.act
        n =
      compMap Mm.act Mm.act n := by
  refine MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
  have h := Mm.stasheff n a m
  rw [add_assoc, add_eq_zero_iff_eq_of_charTwo R, ungradedStasheffComp_def] at h
  rw [compMap_apply, h, relation_apply]
  simp

/-- The relation of the operations of a module `M`, viewed as a family from `M` to the zero
structure, vanishes: these are again the `A∞` relations. -/
theorem relation_zero_right_act [CharP R 2] (Mm : UngradedAInfinityRightModule d M) :
    relation Mm (0 : UngradedAInfinityRightModule d M) Mm.act = 0 := funext fun n => by
  rw [relation_zero_right_eq_compMap_add, relation_zero_zero_act]
  exact add_self_eq_zero_of_charTwo R _

/-- **The relation is a differential**: over a ring of characteristic two, the relation of the
relation of any family of components vanishes. -/
theorem relation_relation [CharP R 2] (hd : IsUngradedDGAlgebra d) (n : ℕ) :
    relation Mm Mm' (relation Mm Mm' F) n = 0 := by
  have h2 (G : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) : G + G = 0 :=
    add_self_eq_zero_of_charTwo R G
  have hrel : relation Mm Mm' F = fun k => compMap F Mm.act k + compMap Mm'.act F k +
      relation (0 : UngradedAInfinityRightModule d M) (0 : UngradedAInfinityRightModule d M') F k :=
    funext (relation_eq_compMap_add Mm Mm' F)
  rw [relation_eq_compMap_add, hrel, compMap_add_left, compMap_add_left, compMap_add_right,
    compMap_add_right, relation_add, relation_add, relation_zero_relation_zero F hd,
    relation_compMap (Mm' := (0 : UngradedAInfinityRightModule d M)),
    relation_compMap (Mm' := (0 : UngradedAInfinityRightModule d M')),
    funext (relation_zero_zero_act Mm), funext (relation_zero_zero_act Mm'),
    compMap_assoc, compMap_assoc, compMap_assoc]
  -- Every composite now occurs twice.
  linear_combination (norm := abel) h2 (compMap F (compMap Mm.act Mm.act) n) +
    h2 (compMap Mm'.act (compMap F Mm.act) n) + h2 (compMap Mm'.act (compMap Mm'.act F) n) +
    h2 (compMap (relation 0 0 F) Mm.act n) + h2 (compMap Mm'.act (relation 0 0 F) n)

/-- **Naturality of the relation.** Let `p` and `q` be linear maps which commute strictly with the
operations of the sources and of the targets of two families `F` and `G`, with `G ∘ p = q ∘ F`
componentwise. Then their relations correspond in the same way. -/
theorem relation_apply_of_semiconj {Nm : UngradedAInfinityRightModule d N}
    {Nm' : UngradedAInfinityRightModule d N'}
    (G : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (N →ₗ[R] N'))
    (p : M →ₗ[R] N) (q : M' →ₗ[R] N')
    (hp : ∀ n (a : Fin n → A) m, Nm.act n a (p m) = p (Mm.act n a m))
    (hq : ∀ n (a : Fin n → A) m, Nm'.act n a (q m) = q (Mm'.act n a m))
    (hG : ∀ n (a : Fin n → A) m, G n a (p m) = q (F n a m)) (n : ℕ) (a : Fin n → A) (m : M) :
    relation Nm Nm' G n a (p m) = q (relation Mm Mm' F n a m) := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp only [relation_seqBlock, hp, hq, hG, map_add, map_sum]

/-- The relation of a family with values in a module `M₂` is its relation with values in the zero
structure, plus the composite terms of the operations of `M₂` after the family. -/
theorem relation_eq_relation_zero_add {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (M₁m : UngradedAInfinityRightModule d M₁)
    (M₂m : UngradedAInfinityRightModule d M₂)
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M₁ →ₗ[R] M₂)) (n : ℕ) :
    relation M₁m M₂m φ n = relation M₁m 0 φ n + compMap M₂m.act φ n := by
  rw [relation_eq_compMap_add, relation_eq_compMap_add M₁m 0,
    UngradedAInfinityRightModule.zero_act, compMap_zero_left]
  abel

/-! ### Composite terms with a differential module -/

section DG

variable {M' P : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P]
  [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] {dP : P →ₗ[R] P} [CharP R 2]
  (hP : IsUngradedDGRightModule d dP)

/-- The operations of a differential module `P` after a family `φ` with at least one algebra
input: only `m₁ = dP` and the right action contribute. -/
theorem _root_.TauCeti.IsUngradedDGRightModule.compMap_act_left_succ
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] P))
    (b : ℕ → A) (i n : ℕ) (m : M') :
    compMap hP.toUngradedAInfinityRightModule.act φ (n + 1) (seqBlock b i (n + 1)) m =
      dP (φ (n + 1) (seqBlock b i (n + 1)) m) + op (b (i + n)) • φ n (seqBlock b i n) m := by
  rw [compMap_seqBlock, sum_range_succ, sum_range_succ, sum_eq_zero, zero_add, add_comm]
  · congr 1
    · rw [multilinearFamily_congr_seqBlock hP.toUngradedAInfinityRightModule.act
        (Nat.sub_self _) (b' := b) (i' := 0) (by omega), hP.toUngradedAInfinityRightModule_act_zero]
    · rw [multilinearFamily_congr_seqBlock hP.toUngradedAInfinityRightModule.act
        (Nat.add_sub_cancel_left n 1) (b' := b) (i' := i + n) (fun _ _ => rfl),
        hP.toUngradedAInfinityRightModule_act_one, seqBlock_apply, Fin.val_zero, add_zero]
  · intro k hk
    have := mem_range.mp hk
    rw [hP.toUngradedAInfinityRightModule_act_eq_zero_of_two_le (by omega)]
    simp

/-- The operations of a differential module `P` after a family `φ` without algebra inputs: only
`m₁ = dP` contributes. -/
theorem _root_.TauCeti.IsUngradedDGRightModule.compMap_act_left_zero
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] P))
    (a : Fin 0 → A) (m : M') :
    compMap hP.toUngradedAInfinityRightModule.act φ 0 a m = dP (φ 0 a m) := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp [compMap_seqBlock]

/-- A family `φ` after the operations of a differential module `P` with at least one algebra
input: only `m₁ = dP` and the right action contribute. -/
theorem _root_.TauCeti.IsUngradedDGRightModule.compMap_act_right_succ
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] M'))
    (b : ℕ → A) (i n : ℕ) (y : P) :
    compMap φ hP.toUngradedAInfinityRightModule.act (n + 1) (seqBlock b i (n + 1)) y =
      φ (n + 1) (seqBlock b i (n + 1)) (dP y) +
        φ n (seqBlock b (i + 1) n) (op (b i) • y) := by
  rw [compMap_seqBlock, sum_range_succ', sum_range_succ', sum_eq_zero, zero_add, add_comm]
  · congr 1
    · rw [hP.toUngradedAInfinityRightModule_act_zero, Nat.sub_zero, add_zero]
    · rw [hP.toUngradedAInfinityRightModule_act_one, seqBlock_apply, Fin.val_zero, add_zero,
        zero_add, Nat.add_sub_cancel]
  · intro k _
    simp

/-- A family `φ` after the operations of a differential module `P` without algebra inputs: only
`m₁ = dP` contributes. -/
theorem _root_.TauCeti.IsUngradedDGRightModule.compMap_act_right_zero
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (P →ₗ[R] M'))
    (a : Fin 0 → A) (y : P) :
    compMap φ hP.toUngradedAInfinityRightModule.act 0 a y = φ 0 a (dP y) := by
  obtain ⟨b, rfl⟩ := exists_eq_seqBlock a
  simp [compMap_seqBlock]

end DG

end UngradedAInfinityRightModuleHom

end TauCeti
