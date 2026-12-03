/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Transport
public import TauCeti.LinearAlgebra.RootSystem.ExtraspecialPair

import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Two tables of Chevalley constants differ by a sign twist

Let `P` be a finite integral root pairing. The coroots need not span the cocharacter lattice and
`P` need not be irreducible. A table of Chevalley constants on `P` is determined by its entries on
the extraspecial pairs of a base. These entries are prescribed up to sign, and a sign twist can
change the sign of each of them separately. So any two tables differ by a sign twist. For a given
base, the twisting sign function is determined by its values on the simple roots, and these values
are arbitrary.

It follows that the integral Chevalley Lie algebra on the full cocharacter lattice does not depend
on the table: two choices are related by an isomorphism that is the identity on the cocharacters
and changes root vectors only by signs.

## Main results

* `RootPairing.ChevalleyConstants.ext_of_isExtraspecialPair`: two tables that agree on the
  extraspecial pairs are equal.
* `RootPairing.ChevalleyConstants.existsUnique_eq_twist`: for a base, any two tables differ by a
  unique sign twist with prescribed signs on the simple roots.
* `RootPairing.ChevalleyConstants.exists_eq_twist`: any two tables differ by a sign twist.
* `RootPairing.ChevalleyLieAlgebra.exists_lieEquiv`: the resulting isomorphism of the integral
  Chevalley Lie algebras.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§4.1--4.2.
-/

public section

open Set TauCeti

namespace RootPairing

namespace ChevalleyConstants

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {c c' : P.ChevalleyConstants}

/-! ### Agreement of two tables on a triple of roots with sum zero -/

/-- If three roots have sum zero, then two tables that agree on the first two roots agree on the
last two. -/
private theorem structConst_eq_of_add_add_eq_zero {i j k : ι}
    (h : P.root i + P.root j + P.root k = 0) (hij : c.structConst i j = c'.structConst i j) :
    c.structConst j k = c'.structConst j k := by
  have := c.isReduced
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have hmem : P.root i + P.root j ∈ range P.root :=
    ⟨P.reflectionPerm k k, P.root_reflectionPerm_self_eq_add_of_add_add_eq_zero
      (by rw [← h]; abel)⟩
  have hli : LinearIndependent ℤ ![P.coroot i, P.coroot j] := by
    have := P.linearIndependent_of_add_mem_range_root' hmem
    rw [linearIndependent_iff_coxeterWeight_ne_four, ← coxeterWeight_flip] at this
    exact P.flip.linearIndependent_iff_coxeterWeight_ne_four.mpr this
  have h₁ := c.coroot_jacobi h
  have h₂ := c'.coroot_jacobi h
  rw [← hij] at h₂
  refine sub_eq_zero.mp (LinearIndependent.pair_iff.mp hli _
    (c.structConst k i - c'.structConst k i) ?_).1
  rw [sub_smul, sub_smul, sub_add_sub_comm, sub_eq_zero]
  exact add_right_cancel (h₁.trans h₂.symm)

private theorem structConst_eq_of_reflectionPerm {i j : ι}
    (h : c.structConst (P.reflectionPerm i i) (P.reflectionPerm j j) =
      c'.structConst (P.reflectionPerm i i) (P.reflectionPerm j j)) :
    c.structConst i j = c'.structConst i j := by
  simpa only [structConst_reflectionPerm, neg_inj] using h

private theorem structConst_eq_of_swap {i j : ι} (h : c.structConst j i = c'.structConst j i) :
    c.structConst i j = c'.structConst i j := by
  rw [c.structConst_swap j i, c'.structConst_swap j i, h]

/-! ### The induction on heights -/

variable (b : P.Base)

/-- The induction hypothesis: `c` and `c'` agree on the pairs of positive roots whose sum is a
root of height less than `n`. -/
private def AgreeBelow (c c' : P.ChevalleyConstants) (n : ℤ) : Prop :=
  ∀ i j k, b.IsPos i → b.IsPos j → P.root k = P.root i + P.root j → b.height k < n →
    c.structConst i j = c'.structConst i j

variable {b} {n : ℤ}

/-- Agreement on pairs of positive roots with sum of height less than `n` implies agreement on
each pair from a triple of roots with sum zero and with heights of absolute value less than `n`. -/
private theorem AgreeBelow.structConst_eq (H : AgreeBelow b c c' n) {i j k : ι}
    (h : P.root i + P.root j + P.root k = 0)
    (hi : |b.height i| < n) (hj : |b.height j| < n) (hk : |b.height k| < n) :
    c.structConst i j = c'.structConst i j := by
  -- The case of two roots of the same sign.
  have same {i j k : ι} (h : P.root i + P.root j + P.root k = 0) (hk : |b.height k| < n)
      (hij : b.IsPos i ∧ b.IsPos j ∨ ¬ b.IsPos i ∧ ¬ b.IsPos j) :
      c.structConst i j = c'.structConst i j := by
    have hsum := P.root_reflectionPerm_self_eq_add_of_add_add_eq_zero (i := k) (j := i) (k := j)
      (by rw [← h]; abel)
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact H i j _ hi hj hsum (by
        rw [← P.indexNeg_neg, b.height_reflectionPerm_self]
        exact (abs_lt.mp (abs_neg (b.height k) ▸ hk)).2)
    · refine structConst_eq_of_reflectionPerm (H _ _ k
        ((isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr ((mem_negRoots P b i).mpr hi))
        ((isPos_reflectionPerm_self_iff_mem_negRoots P b j).mpr ((mem_negRoots P b j).mpr hj)) ?_
        (abs_lt.mp hk).2)
      rw [root_reflectionPerm_self, root_reflectionPerm_self, ← neg_add, eq_neg_iff_add_eq_zero,
        ← h]
      abel
  have h₁ : P.root j + P.root k + P.root i = 0 := by rw [← h]; abel
  have h₂ : P.root k + P.root i + P.root j = 0 := by rw [← h]; abel
  by_cases pi : b.IsPos i <;> by_cases pj : b.IsPos j <;> by_cases pk : b.IsPos k
  all_goals first
    | exact same h hk (by tauto)
    | exact structConst_eq_of_add_add_eq_zero h₂ (same h₂ hj (by tauto))
    | exact structConst_eq_of_add_add_eq_zero h₂
        (structConst_eq_of_add_add_eq_zero h₁ (same h₁ hi (by tauto)))

/-- Two tables have the same root coordinate of a triple bracket if they agree on the two entries
that occur in it. -/
private theorem tripleRootCoeff_congr {i j k l : ι}
    (h : ∀ m, P.root m = P.root j + P.root k → P.root l = P.root i + P.root m →
      c.structConst i m = c'.structConst i m ∧ c.structConst j k = c'.structConst j k) :
    P.tripleRootCoeff c.structConst i j k l = P.tripleRootCoeff c'.structConst i j k l := by
  classical
  by_cases h0 : P.root j + P.root k = 0
  · rw [P.tripleRootCoeff_of_add_eq_zero _ h0, P.tripleRootCoeff_of_add_eq_zero _ h0]
  by_cases hmem : P.root j + P.root k ∈ range P.root
  · obtain ⟨m, hm⟩ := hmem
    rw [P.tripleRootCoeff_of_root_eq_add _ hm, P.tripleRootCoeff_of_root_eq_add _ hm]
    split_ifs with hl
    · rw [(h m hm hl).1, (h m hm hl).2]
    · rfl
  · rw [P.tripleRootCoeff_of_notMem_of_add_ne_zero _ hmem h0,
      P.tripleRootCoeff_of_notMem_of_add_ne_zero _ hmem h0]

/-- In the induction step, two tables agree on the entries that occur in the double bracket of
`αᵤ`, `αᵥ` and `-αₚ`, where `αₖ = αᵤ + αᵥ = αₚ + α_q` are two decompositions into positive
roots. The second one follows from `hm` and `hq'`. -/
private theorem AgreeBelow.structConst_eq_of_lie_lie {k m p q u v : ι}
    (H : AgreeBelow b c c' (b.height k)) (hp : b.IsPos p) (hq : b.IsPos q) (hu : b.IsPos u)
    (hv : b.IsPos v) (huv : P.root k = P.root u + P.root v)
    (hm : P.root m = P.root v + P.root (P.reflectionPerm p p))
    (hq' : P.root q = P.root u + P.root m) :
    c.structConst u m = c'.structConst u m ∧
      c.structConst v (P.reflectionPerm p p) = c'.structConst v (P.reflectionPerm p p) := by
  have hhq := b.height_add hq'
  have hkuv := b.height_add huv
  have hhm := b.height_add hm
  rw [← P.indexNeg_neg, b.height_reflectionPerm_self] at hhm
  rw [b.isPos_iff] at hp hq hu hv
  constructor
  · refine H.structConst_eq (k := P.reflectionPerm q q) ?_ ?_ ?_ ?_
    · rw [root_reflectionPerm_self P q, hq', add_neg_cancel]
    all_goals rw [abs_lt]; try rw [← P.indexNeg_neg, b.height_reflectionPerm_self]
    all_goals constructor <;> omega
  · refine H.structConst_eq (k := P.reflectionPerm m m) ?_ ?_ ?_ ?_
    · rw [root_reflectionPerm_self P m, hm, add_neg_cancel]
    all_goals rw [abs_lt]; try rw [← P.indexNeg_neg, b.height_reflectionPerm_self]
    all_goals constructor <;> omega

/-- In the induction step, two tables that agree on one decomposition `αₖ = αᵢ + αⱼ` into positive
roots agree on every other one, `αₖ = αₚ + α_q`. This is the Jacobi identity for `αᵢ`, `αⱼ` and
`-αₚ`, whose other terms involve only roots of smaller height. -/
private theorem AgreeBelow.structConst_eq_of_root_add_eq {i j k p q : ι}
    (H : AgreeBelow b c c' (b.height k)) (hi : b.IsPos i) (hj : b.IsPos j) (hp : b.IsPos p)
    (hq : b.IsPos q) (hij : P.root k = P.root i + P.root j) (hpq : P.root k = P.root p + P.root q)
    (h : c.structConst i j = c'.structConst i j) : c.structConst p q = c'.structConst p q := by
  have e₁ : P.tripleRootCoeff c.structConst i j (P.reflectionPerm p p) q =
      P.tripleRootCoeff c'.structConst i j (P.reflectionPerm p p) q :=
    tripleRootCoeff_congr fun m hm hq' ↦ H.structConst_eq_of_lie_lie hp hq hi hj hij hm hq'
  have e₂ : P.tripleRootCoeff c.structConst j (P.reflectionPerm p p) i q =
      P.tripleRootCoeff c'.structConst j (P.reflectionPerm p p) i q :=
    tripleRootCoeff_congr fun m hm hq' ↦
      (H.structConst_eq_of_lie_lie hp hq hj hi (hij.trans (add_comm _ _))
        (hm.trans (add_comm _ _)) hq').imp_right structConst_eq_of_swap
  have hq' : P.root q = P.root (P.reflectionPerm p p) + P.root k := by
    rw [root_reflectionPerm_self, hpq, neg_add_cancel_left]
  have e₃ : c.structConst (P.reflectionPerm p p) k = c'.structConst (P.reflectionPerm p p) k := by
    have J := c.root_jacobi i j (P.reflectionPerm p p) q
    have J' := c'.root_jacobi i j (P.reflectionPerm p p) q
    rw [e₁, e₂, P.tripleRootCoeff_of_root_eq_add _ hij, ite_eq_left hq'] at J
    rw [P.tripleRootCoeff_of_root_eq_add _ hij, ite_eq_left hq', ← h] at J'
    exact mul_right_cancel₀ (c.structConst_ne_zero hij) (by linarith)
  -- Rotate the triple `-αₚ`, `αₖ`, `-α_q`, and negate.
  have hz : P.root (P.reflectionPerm p p) + P.root k + P.root (P.reflectionPerm q q) = 0 := by
    rw [root_reflectionPerm_self P q, ← hq', add_neg_cancel]
  refine structConst_eq_of_swap (structConst_eq_of_reflectionPerm
    (structConst_eq_of_add_add_eq_zero ?_ (structConst_eq_of_add_add_eq_zero hz e₃)))
  rw [← hz]
  abel

/-! ### Rigidity -/

/-- **Two tables of Chevalley constants are equal** as soon as, for each positive root that is not
simple, they agree on one decomposition into two positive roots. -/
theorem ext_of_forall_exists_root_eq_add (b : P.Base)
    (h : ∀ k, b.IsPos k → k ∉ b.support → ∃ i j, b.IsPos i ∧ b.IsPos j ∧
      P.root k = P.root i + P.root j ∧ c.structConst i j = c'.structConst i j) : c = c' := by
  have H (n : ℕ) : AgreeBelow b c c' n := by
    induction n with
    | zero =>
      intro i j k hi hj hk hlt
      have := hi.add hj hk
      rw [b.isPos_iff] at this
      omega
    | succ n ih =>
      intro p q k hp hq hk hlt
      obtain ⟨i, j, hi, hj, hij, e⟩ := h k (hp.add hq hk) fun hmem ↦
        root_ne_add_of_mem_support hmem hp hq hk
      exact AgreeBelow.structConst_eq_of_root_add_eq
        (fun i j l hi hj hl hlt' ↦ ih i j l hi hj hl (by omega)) hi hj hp hq hij hk e
  refine ext_of_mem_range fun i j ⟨k, hk⟩ ↦ ?_
  let n := |b.height i| + |b.height j| + |b.height k| + 1
  have hn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by positivity)
  have hi := abs_nonneg (b.height i)
  have hj := abs_nonneg (b.height j)
  have hk' := abs_nonneg (b.height k)
  refine (H n.toNat).structConst_eq (k := P.reflectionPerm k k) ?_ ?_ ?_ ?_
  · rw [root_reflectionPerm_self, hk, add_neg_cancel]
  · omega
  · omega
  · rw [← P.indexNeg_neg, b.height_reflectionPerm_self, abs_neg]
    omega

/-- **Two tables of Chevalley constants that agree on the extraspecial pairs are equal.** -/
theorem ext_of_isExtraspecialPair [LinearOrder ι] (b : P.Base)
    (h : ∀ i j, IsExtraspecialPair P b i j → c.structConst i j = c'.structConst i j) :
    c = c' := by
  have := c.isReduced
  refine ext_of_forall_exists_root_eq_add b fun k hk hk' ↦ ?_
  obtain ⟨i, j, hij, hsum⟩ := exists_isExtraspecialPair hk hk'
  exact ⟨i, j, hij.isPos_left, hij.isPos_right, hsum, h i j hij⟩

/-! ### The sign twist -/

/-- Each entry of one table is the entry of the other one up to a sign. -/
private theorem exists_structConst_eq_units_mul (c c' : P.ChevalleyConstants) (i j : ι) :
    ∃ u : ℤˣ, c'.structConst i j = u * c.structConst i j := by
  by_cases hij : P.root i + P.root j ∈ range P.root
  · obtain ⟨k, hk⟩ := hij
    rcases Int.natAbs_eq_natAbs_iff.mp
      ((c'.natAbs_structConst hk).trans (c.natAbs_structConst hk).symm) with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  · exact ⟨1, by simp [structConst_eq_zero_of_notMem_range _ i j hij]⟩

omit [Finite ι] in
/-- Signs with prescribed values on the simple roots and prescribed ratios on the extraspecial
pairs. -/
private theorem exists_sign_of_isExtraspecialPair [LinearOrder ι] (b : P.Base)
    (ε : ι → ℤˣ) (r : ι → ι → ℤˣ) :
    ∃ σ : ι → ℤˣ, (∀ i ∈ b.support, σ i = ε i) ∧
      ∀ i j k, IsExtraspecialPair P b i j → P.root k = P.root i + P.root j →
        σ k = σ i * σ j * r i j := by
  classical
  let D (k : ι) (p : ι × ι) : Prop :=
    (IsExtraspecialPair P b p.1 p.2 ∧ P.root k = P.root p.1 + P.root p.2) ∧
      (b.height p.1).toNat < (b.height k).toNat ∧ (b.height p.2).toNat < (b.height k).toNat
  let F (k : ι) (rec : ∀ l, (b.height l).toNat < (b.height k).toNat → ℤˣ) : ℤˣ :=
    if h : ∃ p, D k p then
      rec h.choose.1 h.choose_spec.2.1 * rec h.choose.2 h.choose_spec.2.2 * r h.choose.1 h.choose.2
    else ε k
  let wf := (measure fun i ↦ (b.height i).toNat).wf
  refine ⟨wf.fix F, fun i hi ↦ ?_, fun i j k hij hk ↦ ?_⟩
  · rw [wf.fix_eq]
    exact dite_eq_right fun ⟨p, hp, _⟩ ↦ hp.1.notMem_support hp.2 hi
  · have hi := b.isPos_iff.mp hij.isPos_left
    have hj := b.isPos_iff.mp hij.isPos_right
    have hh := b.height_add hk
    have h : ∃ p, D k p := ⟨(i, j), ⟨hij, hk⟩, by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨h₁, h₂⟩ := hij.eq_of_root_add_eq h.choose_spec.1.1 (h.choose_spec.1.2.symm.trans hk)
    rw [wf.fix_eq]
    simp only [F]
    rw [dite_eq_left h, h₁, h₂]

/-- A sign twist with prescribed signs on the simple roots exists. -/
private theorem exists_eq_twist_of_base (c c' : P.ChevalleyConstants) (b : P.Base) (ε : ι → ℤˣ) :
    ∃ (s : ι → ℤˣ) (hs : ∀ i, s (P.reflectionPerm i i) = s i),
      c' = c.twist s hs ∧ ∀ i ∈ b.support, s i = ε i := by
  classical
  have := c.isReduced
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  choose r hr using exists_structConst_eq_units_mul c c'
  obtain ⟨σ, hσ, hσr⟩ := exists_sign_of_isExtraspecialPair b ε r
  let s (i : ι) : ℤˣ := if b.IsPos i then σ i else σ (P.reflectionPerm i i)
  have hpos {i : ι} (hi : b.IsPos i) : s i = σ i := ite_eq_left hi
  have hs (i : ι) : s (P.reflectionPerm i i) = s i := by
    have h := isPos_reflectionPerm_self_iff_mem_negRoots P b i
    rw [mem_negRoots] at h
    by_cases hi : b.IsPos i
    · simp [s, hi, h, reflectionPerm_self_involutive P i]
    · simp [s, hi, h]
  refine ⟨s, hs, ext_of_isExtraspecialPair b fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hij.add_mem_range
    rw [twist_structConst_of_root_eq_add c s hs hk, hr i j, hpos hij.isPos_left,
      hpos hij.isPos_right, hpos (hij.isPos hk), hσr i j k hij hk, ← mul_assoc,
      Int.units_mul_self, one_mul]
  · rw [hpos (b.isPos_of_mem_support hi), hσ i hi]

/-- **A twisting sign function is determined by its values on the simple roots.** -/
theorem eq_of_twist_eq_twist (c : P.ChevalleyConstants) (b : P.Base) {s s' : ι → ℤˣ}
    {hs : ∀ i, s (P.reflectionPerm i i) = s i} {hs' : ∀ i, s' (P.reflectionPerm i i) = s' i}
    (h : c.twist s hs = c.twist s' hs') (hb : ∀ i ∈ b.support, s i = s' i) : s = s' := by
  have := c.isReduced
  rw [twist_eq_twist_iff] at h
  suffices ∀ i, (s * s') i = 1 from funext fun i ↦ by
    simpa only [Pi.mul_apply, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] using this i
  refine fun i ↦ b.induction_add i (p := fun i ↦ (s * s') i = 1)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) fun i j k hk hi hj ↦ ?_
  · rwa [Pi.mul_apply, hs, hs', ← Pi.mul_apply]
  · rw [Pi.mul_apply, hb i hi, Int.units_mul_self]
  · rw [h i j k hk, hi, Pi.mul_apply, hb j hj, Int.units_mul_self, one_mul]

/-- **Two tables of Chevalley constants on a based root datum differ by a unique sign twist with
prescribed signs on the simple roots.** -/
theorem existsUnique_eq_twist (c c' : P.ChevalleyConstants) (b : P.Base) (ε : b.support → ℤˣ) :
    ∃! s : ι → ℤˣ, (∃ hs : ∀ i, s (P.reflectionPerm i i) = s i, c' = c.twist s hs) ∧
      ∀ i : b.support, s i = ε i := by
  classical
  obtain ⟨s, hs, hc, hε⟩ := exists_eq_twist_of_base c c' b
    fun i ↦ if hi : i ∈ b.support then ε ⟨i, hi⟩ else 1
  have hε' (i : b.support) : s i = ε i := by simp [hε i i.property]
  refine ⟨s, ⟨⟨hs, hc⟩, hε'⟩, ?_⟩
  rintro s' ⟨⟨hs', hc'⟩, hε''⟩
  exact eq_of_twist_eq_twist c b (hc'.symm.trans hc) fun i hi ↦
    (hε'' ⟨i, hi⟩).trans (hε' ⟨i, hi⟩).symm

/-- **Any two tables of Chevalley constants on one root datum differ by a sign twist.** -/
theorem exists_eq_twist [Module.Finite ℤ Y] (c c' : P.ChevalleyConstants) :
    ∃ (s : ι → ℤˣ) (hs : ∀ i, s (P.reflectionPerm i i) = s i), c' = c.twist s hs := by
  have := c.isReduced
  obtain ⟨b⟩ := P.nonempty_base_int
  obtain ⟨s, ⟨h, -⟩, -⟩ := existsUnique_eq_twist c c' b 1
  exact ⟨s, h⟩

end ChevalleyConstants

namespace ChevalleyLieAlgebra

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
  {P : RootPairing ι ℤ X Y}

/-- **The integral Chevalley Lie algebra does not depend on the table of Chevalley constants.**
Two tables have isomorphic Lie rings, by an isomorphism that is the identity on the full
cocharacter lattice and sends each root vector to itself up to a sign. -/
theorem exists_lieEquiv (c c' : P.ChevalleyConstants) :
    ∃ (s : ι → ℤˣ) (φ : ChevalleyLieAlgebra c ≃ₗ⁅ℤ⁆ ChevalleyLieAlgebra c'),
      (∀ i, s (P.reflectionPerm i i) = s i) ∧ (∀ y, φ (cartan c y) = cartan c' y) ∧
        ∀ i, φ (root c i) = (s i : ℤ) • root c' i := by
  obtain ⟨s, hs, rfl⟩ := c.exists_eq_twist c'
  exact ⟨s, (twistLieEquiv c s hs).symm, hs, twistLieEquiv_symm_cartan c s hs,
    twistLieEquiv_symm_root c s hs⟩

end ChevalleyLieAlgebra

end RootPairing
