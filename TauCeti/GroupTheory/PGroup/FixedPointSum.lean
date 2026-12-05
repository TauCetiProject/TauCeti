/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Sums of invariant functions over a `p`-group set with `p`-torsion values

Let a `p`-group `P` act on a finite set `α`, and let `f : α → M` be constant on the `P`-orbits,
with values in an additive monoid `M` killed by `p`. Then the sum of `f` over `α` equals its sum
over the fixed points `α^P` (`IsPGroup.sum_eq_sum_fixedPoints_of_nsmul_eq_zero`): an orbit that is
not a fixed point has `p`-power size `p^n` with `n ≥ 1`, so it contributes `p^n • f(a) = 0`. The
case of a semiring `k` of characteristic `p` is `IsPGroup.sum_eq_sum_fixedPoints`. This is the
weighted form of `IsPGroup.card_modEq_card_fixedPoints`, which is the case `f = 1`.

For a `p`-subgroup `P` of a finite group `G` acting by conjugation, the fixed points are the
centralizer `C_G(P)`: the sum over `G` of a function invariant under conjugation by `P` is its sum
over `C_G(P)` (`IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero`). For a single permutation `σ`
with `σ ^ p ^ n = 1`, the fixed points are those of `σ`
(`Equiv.Perm.sum_eq_sum_filter_apply_eq_self_of_pow_eq_one`).

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §12.5, p. 243, where the argument
  proves that the Brauer homomorphism is multiplicative.
-/

public section

namespace IsPGroup

open MulAction

variable {P α : Type*} [Group P] [MulAction P α] [Fintype α] {p : ℕ} [Fact p.Prime]

/-- **Sums over a `p`-group set with `p`-torsion values.** If a `p`-group `P` acts on a finite
set `α` and `f : α → M` is `P`-invariant, with `p • x = 0` for every `x : M`, the sum of `f` over
`α` equals its sum over the fixed points of `P`. -/
theorem sum_eq_sum_fixedPoints_of_nsmul_eq_zero {M : Type*} [AddCommMonoid M] (hP : IsPGroup p P)
    [DecidablePred (· ∈ fixedPoints P α)] (hp : ∀ x : M, p • x = 0)
    (f : α → M) (hf : ∀ (g : P) (a : α), f (g • a) = f a) :
    ∑ a, f a = ∑ a with a ∈ fixedPoints P α, f a := by
  classical
  let π : α → orbitRel.Quotient P α := Quotient.mk (orbitRel P α)
  rw [← Finset.sum_fiberwise Finset.univ π f, Finset.sum_filter,
    ← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun ω _ => ?_
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective ω
  have hmem : ∀ a ∈ Finset.univ.filter (π · = π b), ∃ g : P, g • b = a := fun a ha =>
    mem_orbit_iff.1 (Quotient.exact (Finset.mem_filter.1 ha).2)
  have hfib : ∀ a ∈ Finset.univ.filter (π · = π b), f a = f b := fun a ha => by
    obtain ⟨g, rfl⟩ := hmem a ha
    exact hf g b
  rw [Finset.sum_congr rfl hfib, Finset.sum_const]
  have hcard : (Finset.univ.filter (π · = π b)).card = Nat.card (orbit P b) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
      simp [π, Quotient.eq, orbitRel_apply])
  have hone : ∀ a : α, a ∈ fixedPoints P α ↔ Nat.card (orbit P a) = 1 := fun a => by
    rw [Nat.card_eq_fintype_card, mem_fixedPoints_iff_card_orbit_eq_one]
  rw [hcard]
  by_cases hb : b ∈ fixedPoints P α
  · have hfix : ∀ a ∈ Finset.univ.filter (π · = π b),
        (if a ∈ fixedPoints P α then f a else 0) = f b := fun a ha => by
      obtain ⟨g, rfl⟩ := hmem a ha
      rw [hb g, ite_eq_left hb]
    rw [Finset.sum_congr rfl hfix, Finset.sum_const, hcard, (hone b).1 hb]
  · have hnfix : ∀ a ∈ Finset.univ.filter (π · = π b),
        (if a ∈ fixedPoints P α then f a else 0) = 0 := fun a ha => by
      obtain ⟨g, rfl⟩ := hmem a ha
      split_ifs with hgb
      · rw [hone, orbit_smul, ← hone] at hgb
        exact absurd hgb hb
      · rfl
    rw [Finset.sum_congr rfl hnfix, Finset.sum_const_zero]
    obtain ⟨n, hn⟩ := hP.card_orbit b
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hb ((hone b).2 (by rw [hn, pow_zero]))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hn, pow_succ, mul_nsmul, hp]

/-- **Sums over a `p`-group set in characteristic `p`.** If a `p`-group `P` acts on a finite set
`α` and `f : α → k` is `P`-invariant, with `k` of characteristic `p`, the sum of `f` over `α`
equals its sum over the fixed points of `P`. -/
theorem sum_eq_sum_fixedPoints {k : Type*} [NonAssocSemiring k] [CharP k p] (hP : IsPGroup p P)
    [DecidablePred (· ∈ fixedPoints P α)] (f : α → k) (hf : ∀ (g : P) (a : α), f (g • a) = f a) :
    ∑ a, f a = ∑ a with a ∈ fixedPoints P α, f a :=
  sum_eq_sum_fixedPoints_of_nsmul_eq_zero hP (fun x => by rw [nsmul_eq_mul, CharP.cast_eq_zero,
    zero_mul]) f hf

end IsPGroup

namespace IsPGroup

variable {G M : Type*} [Group G] [Fintype G] [AddCommMonoid M] {p : ℕ} [Fact p.Prime]
  {P : Subgroup G}

/-- **Sums of conjugation-invariant functions over a group.** If `P` is a `p`-subgroup of a finite
group `G` and `f : G → M` is invariant under conjugation by `P`, with `p • x = 0` for every
`x : M`, the sum of `f` over `G` equals its sum over the centralizer `C_G(P)`, the fixed points of
conjugation by `P`. -/
theorem sum_eq_sum_centralizer_of_nsmul_eq_zero (hP : IsPGroup p P)
    [DecidablePred (· ∈ Subgroup.centralizer (P : Set G))] (hp : ∀ x : M, p • x = 0)
    (f : G → M) (hf : ∀ g ∈ P, ∀ a : G, f (g * a * g⁻¹) = f a) :
    ∑ a, f a = ∑ a with a ∈ Subgroup.centralizer (P : Set G), f a := by
  classical
  -- `P` acts on `G` by conjugation as the subgroup `Q` of `ConjAct G`.
  let Q := P.comap (ConjAct.ofConjAct (G := G)).toMonoidHom
  have hQ (g : ConjAct G) : g ∈ Q ↔ ConjAct.ofConjAct g ∈ P := by
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
  have hsmul (g : Q) (a : G) :
      g • a = ConjAct.ofConjAct (g : ConjAct G) * a * (ConjAct.ofConjAct (g : ConjAct G))⁻¹ := by
    rw [Subgroup.smul_def, ConjAct.smul_def]
  rw [sum_eq_sum_fixedPoints_of_nsmul_eq_zero (P := Q)
    (hP.comap_of_injective _ ConjAct.ofConjAct.injective) hp f fun g a => by
      rw [hsmul]
      exact hf (ConjAct.ofConjAct g) ((hQ g).1 g.property) a]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  simp only [MulAction.mem_fixedPoints, hsmul, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
  refine ⟨fun h n hn => ?_, fun h n => ?_⟩
  · have hn' : ConjAct.toConjAct n ∈ Q := by
      rwa [hQ, ConjAct.ofConjAct_toConjAct]
    simpa only [ConjAct.ofConjAct_toConjAct, mul_inv_eq_iff_eq_mul] using
      h ⟨ConjAct.toConjAct n, hn'⟩
  · rw [h (ConjAct.ofConjAct n) ((hQ n).1 n.property), mul_inv_cancel_right]

end IsPGroup

namespace Equiv.Perm

variable {X M : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid M] {p : ℕ} [Fact p.Prime]

/-- Let `σ` be a permutation of a finite type with `σ ^ p ^ n = 1`, for a prime `p`, and let `f` be
a `σ`-invariant function into an additive monoid killed by `p`. Then the sum of `f` equals its sum
over the fixed points of `σ`: the other points fall into `σ`-orbits of size divisible by `p`. -/
theorem sum_eq_sum_filter_apply_eq_self_of_pow_eq_one {n : ℕ} (σ : Perm X) (hσ : σ ^ p ^ n = 1)
    (hM : ∀ m : M, p • m = 0) (f : X → M) (hf : ∀ x, f (σ x) = f x) :
    ∑ x, f x = ∑ x with σ x = x, f x := by
  classical
  -- The cyclic group `⟨σ⟩` is a `p`-group whose fixed points are those of `σ`.
  have hH : IsPGroup p (Subgroup.zpowers σ) := fun g ↦ by
    obtain ⟨g, z, rfl⟩ := g
    refine ⟨n, Subtype.ext ?_⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ, one_zpow]
  have hfz : ∀ (z : ℤ) x, f ((σ ^ z) x) = f x := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih => intro x; rw [zpow_add_one, mul_apply, ih, hf]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, mul_apply, ih, ← hf (σ⁻¹ x)]
      simp
  have hfix : ∀ x, x ∈ MulAction.fixedPoints (Subgroup.zpowers σ) X ↔ σ x = x := by
    refine fun x ↦ ⟨fun h ↦ h ⟨σ, Subgroup.mem_zpowers σ⟩, fun h ↦ ?_⟩
    rintro ⟨g, z, rfl⟩
    exact zpow_apply_eq_self_of_apply_eq_self h z
  rw [hH.sum_eq_sum_fixedPoints_of_nsmul_eq_zero hM f (by rintro ⟨g, z, rfl⟩ x; exact hfz z x)]
  exact Finset.sum_congr (Finset.filter_congr fun x _ ↦ hfix x) fun _ _ ↦ rfl

end Equiv.Perm
