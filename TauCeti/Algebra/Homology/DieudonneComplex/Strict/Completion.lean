/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.Algebra.Homology.DieudonneComplex.Strict.Basic

/-!
# The strict completion of a saturated Dieudonné complex

Let `M` be a saturated Dieudonné complex, with finite Verschiebung quotients
`W_r(M) = M / (im Vʳ + im d Vʳ)`, completion `W(M) = lim_r W_r(M)`, projections
`π_r : W(M) ⟶ W_r(M)` and canonical map `ρ_M : M ⟶ W(M)`. This file shows that `W(M)` is a
strict Dieudonné complex and that `ρ_M` is the universal map from `M` to a strict Dieudonné
complex (Bhatt–Lurie–Mathew, §§2.6–2.7):

* `W(M)` is saturated, and its Verschiebung is the limit of the Verschiebung maps
  `V : W_r(M) → W_{r+1}(M)` (Proposition 2.6.5, for the tower `(W_r(M))_r`). If `p • x = 0` then
  every term of `x` is killed by `p`, hence by the restriction; if `d x = p • z` then every term
  `x_r` is `F y_{r+1}`, and the classes `R y_{r+2}` form a compatible family mapping to `x`.
* The kernel of `π_r : W(M)ⁿ → W_r(M)ⁿ` is the Verschiebung filtration `Nʳ W(M)ⁿ` of `W(M)`
  (Proposition 2.9.1, for the tower `(W_r(M))_r`). A compatible family `x` with `x_r = 0` is
  written as `Vʳ y + d Vʳ z` by choosing the terms of `y` and `z` inductively, correcting at each
  level by an element of `N^{k+r} M`.
* Consequently `W_r(ρ_M) : W_r(M) ⟶ W_r(W(M))` is an isomorphism for every `r` (Proposition
  2.7.5) and `W(M)` is strict (Corollary 2.7.6).
* Every morphism `f : M ⟶ N` to a strict Dieudonné complex factors uniquely through `ρ_M`
  (Proposition 2.7.7): the factorization is `ρ_N⁻¹ ∘ W(f)`, and it is unique because a morphism
  out of `W(M)` is determined modulo `Nʳ N` by its values on `ρ_M(M)`, as
  `W(M)ⁿ = ρ_M(Mⁿ) + ker π_r`.
  So the strict completion is left adjoint to the inclusion of strict Dieudonné complexes into
  saturated ones (Corollary 2.7.8).

## Main definitions

* `TauCeti.DieudonneComplex.IsSaturated.completionDesc`: the factorization
  `W(M) ⟶ N` of a morphism `f : M ⟶ N` to a strict Dieudonné complex.
* `TauCeti.DieudonneComplex.IsSaturated.completionHomEquiv`: for `N` strict, precomposition with
  `ρ_M` is a bijection `(W(M) ⟶ N) ≃ (M ⟶ N)`.
* `TauCeti.DieudonneComplex.strictCompletion`: the strict completion functor from saturated to
  strict Dieudonné complexes.
* `TauCeti.DieudonneComplex.strictCompletionAdjunction`: the strict completion is left adjoint
  to the inclusion of strict Dieudonné complexes into saturated ones.

## Main results

* `TauCeti.DieudonneComplex.IsSaturated.isSaturated_completion`: `W(M)` is saturated.
* `TauCeti.DieudonneComplex.IsSaturated.isSaturated_completion_V`: its Verschiebung is
  `TauCeti.DieudonneComplex.IsSaturated.completionV`.
* `TauCeti.DieudonneComplex.IsSaturated.ker_completionEval_f`: the kernel of `π_r` in degree `n`
  is `Nʳ W(M)ⁿ`.
* `TauCeti.DieudonneComplex.IsSaturated.exists_sub_toCompletion_mem`: every element of `W(M)ⁿ` is
  congruent to an element of `ρ_M(Mⁿ)` modulo `Nʳ W(M)ⁿ`.
* `TauCeti.DieudonneComplex.IsSaturated.isIso_verschiebungQuotientMap_toCompletion`:
  `W_r(ρ_M) : W_r(M) ⟶ W_r(W(M))` is an isomorphism.
* `TauCeti.DieudonneComplex.IsSaturated.isStrict_completion`: `W(M)` is strict.
* `TauCeti.DieudonneComplex.IsSaturated.toCompletion_comp_completionDesc` and
  `TauCeti.DieudonneComplex.IsSaturated.completion_hom_ext_of_isStrict`: the universal property
  of `ρ_M` among morphisms to strict Dieudonné complexes.
* `TauCeti.DieudonneComplex.strictCompletionAdjunction_unit_app_hom` and
  `TauCeti.DieudonneComplex.strictCompletionAdjunction_counit_app_hom`: the unit of the adjunction
  is `ρ_M`, and its counit is the factorization of the identity through `ρ_N`.
* `TauCeti.DieudonneComplex.IsSaturated.comp_toCompletion_eq_of_toCompletion_comp_eq`: for a
  saturated `N`, morphisms `W(M) ⟶ N` agreeing on `ρ_M(M)` agree after `ρ_N`.

## Implementation notes

The body of `TauCeti.DieudonneComplex.strictCompletion` is exposed so that
`(strictCompletion p).obj M` unfolds to `W(M)`, which the statements about the adjunction need.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, Propositions 2.6.5, 2.7.5, 2.7.7 and 2.9.1, Corollaries 2.7.6 and 2.7.8.
-/

public section

open CategoryTheory CochainComplex

universe u

namespace TauCeti

namespace DieudonneComplex

namespace IsSaturated

variable {p : ℕ} {M N : DieudonneComplex.{u} p} (hM : M.IsSaturated)

section Saturated

include hM

/-- An element of `W(M)` killed by `p` is zero: each of its terms is killed by `p`, hence by the
restriction, whose kernel is the `p`-torsion. -/
private lemma completion_eq_zero_of_smul_eq_zero {n : ℤ} {x : hM.completion.X n}
    (hx : p • x = 0) : x = 0 :=
  hM.completion_ext fun r ↦ by
    rw [← verschiebungQuotientRestriction_f_completionEval_f_apply,
      (hM.verschiebungQuotientRestriction_f_apply_eq_zero_iff).2
        (by rw [← map_nsmul, hx, map_zero]), map_zero]

/-- The completion `W(M)` of a saturated Dieudonné complex is saturated (Bhatt–Lurie–Mathew,
Proposition 2.6.5). -/
theorem isSaturated_completion : hM.completion.IsSaturated where
  isSMulRegular n x y hxy := sub_eq_zero.1 <| hM.completion_eq_zero_of_smul_eq_zero <| by
    rw [smul_sub, sub_eq_zero]
    exact hxy
  injective_F n x y hxy := sub_eq_zero.1 <| hM.completion_eq_zero_of_smul_eq_zero <| by
    rw [smul_sub, ← completionV_completion_F_apply, ← completionV_completion_F_apply, hxy,
      sub_self]
  decalageAddSubgroup_le_range n x hx := by
    obtain ⟨z, hz⟩ := (mem_decalageAddSubgroup_iff _ _).1 hx
    -- Each term `x_r` is `F y_{r+1}` for some `y_{r+1} ∈ W_{r+1}(M)ⁿ`.
    choose y hy using fun r ↦ hM.mem_range_verschiebungQuotientF (r := r) (n := n)
      (y := ((hM.completionEval r).f n).hom x) ⟨((hM.completionEval r).f (n + 1)).hom z, by
        rw [← map_nsmul, hz, completionEval_f_completion_d_apply]⟩
    -- `F (R y_{r+2}) = x_r`.
    have hFy (r : ℕ) : (hM.verschiebungQuotientF r n).hom
        (((hM.verschiebungQuotientRestriction (r + 1)).f n).hom (y (r + 1))) =
          ((hM.completionEval r).f n).hom x := by
      rw [← AddCommGrpCat.comp_apply,
        ← verschiebungQuotientF_comp_verschiebungQuotientRestriction, AddCommGrpCat.comp_apply,
        hy, verschiebungQuotientRestriction_f_completionEval_f_apply]
    refine ⟨hM.completionMk n
      (fun r ↦ ((hM.verschiebungQuotientRestriction r).f n).hom (y r)) fun r ↦ ?_, ?_⟩
    · -- `R y_{r+2} - y_{r+1}` is killed by `F`, hence by `p = V F`, hence by the restriction.
      rw [← sub_eq_zero, ← map_sub, verschiebungQuotientRestriction_f_apply_eq_zero_iff,
        ← verschiebungQuotientV_verschiebungQuotientF_apply, map_sub, hFy, hy, sub_self,
        map_zero]
    · exact hM.completion_ext fun r ↦ by
        rw [completionEval_f_completion_F_apply, completionEval_f_completionMk, hFy]

/-- The Verschiebung of the saturated complex `W(M)` is the limit
`TauCeti.DieudonneComplex.IsSaturated.completionV` of the Verschiebung maps of the finite
quotients. -/
@[simp]
lemma isSaturated_completion_V (n : ℤ) : hM.isSaturated_completion.V n = hM.completionV n :=
  AddCommGrpCat.ext fun _ ↦ (hM.isSaturated_completion.V_eq_iff).2
    (hM.completion_F_completionV_apply _)

end Saturated

section Kernel

include hM

/-- `π_r (Vʳ x) = 0` on `W(M)`. -/
private lemma completionEval_f_completionV_iterate_apply_self (r : ℕ) {n : ℤ}
    (x : hM.completion.X n) :
    ((hM.completionEval r).f n).hom ((⇑(hM.completionV n).hom)^[r] x) = 0 := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih => rw [Function.iterate_succ_apply', completionEval_f_completionV_apply, ih, map_zero]

/-- If `π_k y` is the class of `a`, then `π_{k+r} (Vʳ y)` is the class of `Vʳ a`. -/
private lemma completionEval_f_completionV_iterate_apply {k : ℕ} {n : ℤ}
    {y : hM.completion.X n} {a : M.X n}
    (h : ((hM.completionEval k).f n).hom y = ((hM.toVerschiebungQuotient k).f n).hom a) (r : ℕ) :
    ((hM.completionEval (k + r)).f n).hom ((⇑(hM.completionV n).hom)^[r] y) =
      ((hM.toVerschiebungQuotient (k + r)).f n).hom ((⇑(hM.V n).hom)^[r] a) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Nat.add_assoc,
      completionEval_f_completionV_apply, ih, verschiebungQuotientV_apply]

/-- Two elements of `W(M)ⁿ` with the same image in `W_{k+r}(M)ⁿ` for every `k` are equal. -/
private lemma completion_ext_add (r : ℕ) {n : ℤ} {x y : hM.completion.X n}
    (h : ∀ k, ((hM.completionEval (k + r)).f n).hom x =
      ((hM.completionEval (k + r)).f n).hom y) : x = y := by
  induction r with
  | zero => exact hM.completion_ext h
  | succ r ih =>
    refine ih fun k ↦ ?_
    rw [← hM.verschiebungQuotientRestriction_f_completionEval_f_apply (k + r) x,
      ← hM.verschiebungQuotientRestriction_f_completionEval_f_apply (k + r) y]
    exact congrArg _ (h k)

/-- One step of the inductive construction behind `ker_completionEval_f`: if `m (k + r)` is
congruent to `Vʳ a + d Vʳ b` modulo `N^{k+r} Mⁿ`, then `m (k + 1 + r)` is congruent to
`Vʳ a' + d Vʳ b'` modulo `N^{k+1+r} Mⁿ` for some `a' ≡ a` and `b' ≡ b` modulo `Nᵏ`. -/
private lemma exists_V_iterate_add_d_V_iterate_succ {r k : ℕ} {n : ℤ} {m : ℕ → M.X n}
    (hm : ∀ s, m (s + 1) - m s ∈ hM.verschiebungFiltration s n) (a : M.X n) (b : M.X (n - 1))
    (h : m (k + r) - ((⇑(hM.V n).hom)^[r] a + (M.d (n - 1) n).hom ((⇑(hM.V (n - 1)).hom)^[r] b))
      ∈ hM.verschiebungFiltration (k + r) n) :
    ∃ a' b', m (k + 1 + r) - ((⇑(hM.V n).hom)^[r] a' +
        (M.d (n - 1) n).hom ((⇑(hM.V (n - 1)).hom)^[r] b')) ∈
          hM.verschiebungFiltration (k + 1 + r) n ∧
      a' - a ∈ hM.verschiebungFiltration k n ∧ b' - b ∈ hM.verschiebungFiltration k (n - 1) := by
  -- The error `e` at level `k + 1 + r` lies in `N^{k+r} Mⁿ`, so `e = V^{k+r} u + d V^{k+r} v`.
  have he : m (k + 1 + r) - ((⇑(hM.V n).hom)^[r] a +
      (M.d (n - 1) n).hom ((⇑(hM.V (n - 1)).hom)^[r] b)) ∈
        hM.verschiebungFiltration (k + r) n := by
    rw [Nat.add_right_comm, ← sub_add_sub_cancel _ (m (k + r))]
    exact add_mem (hm (k + r)) h
  obtain ⟨u, v, huv⟩ := (hM.mem_verschiebungFiltration_iff (sub_add_cancel n 1)).1 he
  -- Correcting `(a, b)` by `(Vᵏ u, Vᵏ v)` removes the error entirely.
  refine ⟨a + (⇑(hM.V n).hom)^[k] u, b + (⇑(hM.V (n - 1)).hom)^[k] v, ?_,
    by simpa using hM.V_iterate_mem_verschiebungFiltration k u,
    by simpa using hM.V_iterate_mem_verschiebungFiltration k v⟩
  rw [eq_sub_iff_add_eq] at huv
  convert zero_mem (hM.verschiebungFiltration (k + 1 + r) n) using 1
  rw [iterate_map_add, iterate_map_add, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, Nat.add_comm r k, map_add, ← huv]
  abel

/-- If `m : ℕ → Mⁿ` is Cauchy for the Verschiebung filtration and `m r ∈ Nʳ Mⁿ`, then there are
sequences `a` in `Mⁿ` and `b` in `Mⁿ⁻¹`, Cauchy for the Verschiebung filtration, with
`m (k + r) ≡ Vʳ (a k) + d Vʳ (b k)` modulo `N^{k+r} Mⁿ` for every `k`. -/
private lemma exists_V_iterate_add_d_V_iterate (r : ℕ) {n : ℤ} {m : ℕ → M.X n}
    (hm : ∀ s, m (s + 1) - m s ∈ hM.verschiebungFiltration s n)
    (hr : m r ∈ hM.verschiebungFiltration r n) :
    ∃ (a : ℕ → M.X n) (b : ℕ → M.X (n - 1)),
      (∀ k, a (k + 1) - a k ∈ hM.verschiebungFiltration k n) ∧
      (∀ k, b (k + 1) - b k ∈ hM.verschiebungFiltration k (n - 1)) ∧
      ∀ k, m (k + r) - ((⇑(hM.V n).hom)^[r] (a k) +
        (M.d (n - 1) n).hom ((⇑(hM.V (n - 1)).hom)^[r] (b k))) ∈
          hM.verschiebungFiltration (k + r) n := by
  choose! a' b' hab' ha' hb' using fun k a b h ↦
    hM.exists_V_iterate_add_d_V_iterate_succ (k := k) hm a b h
  -- The sequence of corrections, starting from `(0, 0)`.
  let ab : ℕ → M.X n × M.X (n - 1) := fun k ↦
    Nat.rec (0, 0) (fun k ab ↦ (a' k ab.1 ab.2, b' k ab.1 ab.2)) k
  have hab (k : ℕ) : m (k + r) - ((⇑(hM.V n).hom)^[r] (ab k).1 +
      (M.d (n - 1) n).hom ((⇑(hM.V (n - 1)).hom)^[r] (ab k).2)) ∈
        hM.verschiebungFiltration (k + r) n := by
    induction k with
    | zero =>
      rw [Nat.zero_add]
      simpa [ab] using hr
    | succ k ih => exact hab' k _ _ ih
  exact ⟨fun k ↦ (ab k).1, fun k ↦ (ab k).2, fun k ↦ ha' k _ _ (hab k),
    fun k ↦ hb' k _ _ (hab k), hab⟩

/-- An element of `W(M)ⁿ` whose `r`-th term vanishes lies in `Nʳ W(M)ⁿ` (Bhatt–Lurie–Mathew,
Proposition 2.9.1, for the tower `(W_r(M))_r`). -/
private lemma mem_verschiebungFiltration_of_completionEval_f_apply_eq_zero {r : ℕ} {n : ℤ}
    {x : hM.completion.X n} (hx : ((hM.completionEval r).f n).hom x = 0) :
    x ∈ hM.isSaturated_completion.verschiebungFiltration r n := by
  -- Representatives `m s ∈ Mⁿ` of the terms of `x`.
  choose m hm using fun s ↦
    hM.toVerschiebungQuotient_f_surjective s n (((hM.completionEval s).f n).hom x)
  obtain ⟨a, b, ha, hb, hab⟩ := hM.exists_V_iterate_add_d_V_iterate r (m := m)
    (fun s ↦ by
      rw [← toVerschiebungQuotient_f_apply_eq_iff, ← verschiebungQuotientRestriction_f_apply, hm,
        hm, verschiebungQuotientRestriction_f_completionEval_f_apply])
    (by rwa [← toVerschiebungQuotient_f_apply_eq_zero_iff, hm])
  -- `x = Vʳ y + d Vʳ z` for the compatible families `y = ([a k])_k` and `z = ([b k])_k`.
  let y := hM.completionMk n (fun k ↦ ((hM.toVerschiebungQuotient k).f n).hom (a k)) fun k ↦ by
    rw [verschiebungQuotientRestriction_f_apply, toVerschiebungQuotient_f_apply_eq_iff]
    exact ha k
  let z := hM.completionMk (n - 1) (fun k ↦ ((hM.toVerschiebungQuotient k).f (n - 1)).hom (b k))
    fun k ↦ by
      rw [verschiebungQuotientRestriction_f_apply, toVerschiebungQuotient_f_apply_eq_iff]
      exact hb k
  refine (hM.isSaturated_completion.mem_verschiebungFiltration_iff (sub_add_cancel n 1)).2
    ⟨y, z, hM.completion_ext_add r fun k ↦ ?_⟩
  rw [isSaturated_completion_V, isSaturated_completion_V, map_add,
    completionEval_f_completion_d_apply,
    hM.completionEval_f_completionV_iterate_apply (hM.completionEval_f_completionMk k _ _),
    hM.completionEval_f_completionV_iterate_apply (hM.completionEval_f_completionMk k _ _),
    verschiebungQuotient_d_toVerschiebungQuotient_f_apply, ← map_add, ← hm,
    toVerschiebungQuotient_f_apply_eq_iff, ← neg_mem_iff, neg_sub]
  exact hab k

/-- The `r`-th term of `x ∈ W(M)ⁿ` vanishes iff `x ∈ Nʳ W(M)ⁿ`. -/
@[simp]
lemma completionEval_f_apply_eq_zero_iff {r : ℕ} {n : ℤ} {x : hM.completion.X n} :
    ((hM.completionEval r).f n).hom x = 0 ↔
      x ∈ hM.isSaturated_completion.verschiebungFiltration r n := by
  refine ⟨hM.mem_verschiebungFiltration_of_completionEval_f_apply_eq_zero, fun hx ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ :=
    (hM.isSaturated_completion.mem_verschiebungFiltration_iff (sub_add_cancel n 1)).1 hx
  rw [isSaturated_completion_V, isSaturated_completion_V, map_add,
    completionEval_f_completion_d_apply, completionEval_f_completionV_iterate_apply_self,
    completionEval_f_completionV_iterate_apply_self, map_zero, add_zero]

/-- The kernel of the projection `π_r : W(M)ⁿ → W_r(M)ⁿ` is the Verschiebung filtration
`Nʳ W(M)ⁿ`. -/
lemma ker_completionEval_f (r : ℕ) (n : ℤ) :
    ((hM.completionEval r).f n).hom.ker = hM.isSaturated_completion.verschiebungFiltration r n :=
  AddSubgroup.ext fun _ ↦ hM.completionEval_f_apply_eq_zero_iff

/-- Two elements of `W(M)ⁿ` have the same `r`-th term iff their difference lies in
`Nʳ W(M)ⁿ`. -/
lemma completionEval_f_apply_eq_iff {r : ℕ} {n : ℤ} {x y : hM.completion.X n} :
    ((hM.completionEval r).f n).hom x = ((hM.completionEval r).f n).hom y ↔
      x - y ∈ hM.isSaturated_completion.verschiebungFiltration r n := by
  rw [← sub_eq_zero, ← map_sub, completionEval_f_apply_eq_zero_iff]

/-- Every `x ∈ W(M)ⁿ` is congruent to an element `ρ_M m` modulo `Nʳ W(M)ⁿ`, that is,
`W(M)ⁿ = ρ_M(Mⁿ) + ker π_r`. -/
lemma exists_sub_toCompletion_mem (r : ℕ) {n : ℤ} (x : hM.completion.X n) :
    ∃ m : M.X n, x - (hM.toCompletion.hom.f n).hom m ∈
      hM.isSaturated_completion.verschiebungFiltration r n := by
  obtain ⟨m, hm⟩ :=
    hM.toVerschiebungQuotient_f_surjective r n (((hM.completionEval r).f n).hom x)
  exact ⟨m, hM.completionEval_f_apply_eq_iff.1 (by rw [completionEval_f_toCompletion_f_apply, hm])⟩

/-- The map `W_r(ρ_M) : W_r(M) ⟶ W_r(W(M))` induced by `ρ_M` is an isomorphism
(Bhatt–Lurie–Mathew, Proposition 2.7.5). -/
instance isIso_verschiebungQuotientMap_toCompletion (r : ℕ) :
    IsIso (hM.verschiebungQuotientMap hM.isSaturated_completion hM.toCompletion r) := by
  have (n : ℤ) : IsIso ((hM.verschiebungQuotientMap hM.isSaturated_completion
      hM.toCompletion r).f n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨m, rfl⟩ := hM.toVerschiebungQuotient_f_surjective r n y
      rw [verschiebungQuotientMap_f_apply, toVerschiebungQuotient_f_apply_eq_zero_iff,
        ← completionEval_f_apply_eq_zero_iff, completionEval_f_toCompletion_f_apply] at hy
      exact hy
    · obtain ⟨x, rfl⟩ := hM.isSaturated_completion.toVerschiebungQuotient_f_surjective r n y
      obtain ⟨m, hm⟩ := hM.exists_sub_toCompletion_mem r x
      exact ⟨((hM.toVerschiebungQuotient r).f n).hom m, by
        rw [verschiebungQuotientMap_f_apply, toVerschiebungQuotient_f_apply_eq_iff, ← neg_mem_iff,
          neg_sub]
        exact hm⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The completion `W(M)` of a saturated Dieudonné complex is strict (Bhatt–Lurie–Mathew,
Corollary 2.7.6). -/
theorem isStrict_completion : hM.completion.IsStrict := by
  refine (hM.isSaturated_completion.isStrict_iff_separated_complete).2 fun n ↦
    ⟨fun x hx ↦ hM.completion_ext fun r ↦ ?_, fun x hx ↦ ?_⟩
  · rw [map_zero, completionEval_f_apply_eq_zero_iff]
    exact hx r
  · -- The terms `π_r (x r)` form a compatible family, whose element is the limit.
    simp_rw [← completionEval_f_apply_eq_iff] at hx ⊢
    refine ⟨hM.completionMk n (fun r ↦ ((hM.completionEval r).f n).hom (x r)) fun r ↦ ?_,
      fun r ↦ ?_⟩
    · rw [verschiebungQuotientRestriction_f_completionEval_f_apply, hx]
    · rw [completionEval_f_completionMk]

end Kernel

section UniversalProperty

variable {N' : DieudonneComplex.{u} p}

include hM

/-- A morphism `W(M) ⟶ N'` to a saturated Dieudonné complex is determined, modulo `Nʳ N'`, by its
composite with `ρ_M`. -/
private lemma toVerschiebungQuotient_eq_of_toCompletion_comp_eq (hN' : N'.IsSaturated)
    {g g' : hM.completion ⟶ N'} (h : hM.toCompletion ≫ g = hM.toCompletion ≫ g') (r : ℕ)
    {n : ℤ} (x : hM.completion.X n) :
    ((hN'.toVerschiebungQuotient r).f n).hom ((g.hom.f n).hom x) =
      ((hN'.toVerschiebungQuotient r).f n).hom ((g'.hom.f n).hom x) := by
  obtain ⟨m, hm⟩ := hM.exists_sub_toCompletion_mem r x
  have hg (g : hM.completion ⟶ N') :
      ((hN'.toVerschiebungQuotient r).f n).hom ((g.hom.f n).hom x) =
        ((hN'.toVerschiebungQuotient r).f n).hom
          (((hM.toCompletion ≫ g).hom.f n).hom m) := by
    rw [toVerschiebungQuotient_f_apply_eq_iff, comp_hom, HomologicalComplex.comp_f,
      AddCommGrpCat.comp_apply, ← map_sub]
    exact hM.isSaturated_completion.map_mem_verschiebungFiltration hN' g hm
  rw [hg g, hg g', h]

/-- Two morphisms `g, g' : W(M) ⟶ N'` to a saturated Dieudonné complex that agree on `ρ_M(M)`
agree after composition with `ρ_{N'} : N' ⟶ W(N')`. -/
lemma comp_toCompletion_eq_of_toCompletion_comp_eq (hN' : N'.IsSaturated)
    {g g' : hM.completion ⟶ N'} (h : hM.toCompletion ≫ g = hM.toCompletion ≫ g') :
    g ≫ hN'.toCompletion = g' ≫ hN'.toCompletion :=
  hom_ext <| hN'.completion_hom_ext fun r ↦ by
    ext n x
    simpa using hM.toVerschiebungQuotient_eq_of_toCompletion_comp_eq hN' h r x

/-- Morphisms from `W(M)` to a strict Dieudonné complex are determined by their composites with
`ρ_M : M ⟶ W(M)`. -/
lemma completion_hom_ext_of_isStrict (hN : N.IsStrict) {g g' : hM.completion ⟶ N}
    (h : hM.toCompletion ≫ g = hM.toCompletion ≫ g') : g = g' := by
  have := hN.isIso_toCompletion
  exact (cancel_mono hN.isSaturated.toCompletion).1
    (hM.comp_toCompletion_eq_of_toCompletion_comp_eq hN.isSaturated h)

/-- The morphism `W(M) ⟶ N` through which a morphism `f : M ⟶ N` to a strict Dieudonné complex
factors: `ρ_N⁻¹ ∘ W(f)`. -/
noncomputable def completionDesc (hN : N.IsStrict) (f : M ⟶ N) : hM.completion ⟶ N :=
  haveI := hN.isIso_toCompletion
  hM.completionMap hN.isSaturated f ≫ inv hN.isSaturated.toCompletion

/-- `completionDesc hN f ∘ ρ_M = f` (Bhatt–Lurie–Mathew, Proposition 2.7.7). -/
@[reassoc (attr := simp)]
lemma toCompletion_comp_completionDesc (hN : N.IsStrict) (f : M ⟶ N) :
    hM.toCompletion ≫ hM.completionDesc hN f = f := by
  have := hN.isIso_toCompletion
  simp [completionDesc]

/-- A morphism `g : W(M) ⟶ N` to a strict Dieudonné complex is the factorization of
`ρ_M ≫ g`. -/
lemma completionDesc_toCompletion_comp (hN : N.IsStrict) (g : hM.completion ⟶ N) :
    hM.completionDesc hN (hM.toCompletion ≫ g) = g :=
  hM.completion_hom_ext_of_isStrict hN (hM.toCompletion_comp_completionDesc hN _)

/-- For a strict Dieudonné complex `N`, precomposition with `ρ_M` is a bijection
`(W(M) ⟶ N) ≃ (M ⟶ N)`: `ρ_M` is the universal morphism from `M` to a strict Dieudonné
complex. -/
noncomputable def completionHomEquiv (hN : N.IsStrict) : (hM.completion ⟶ N) ≃ (M ⟶ N) where
  toFun g := hM.toCompletion ≫ g
  invFun f := hM.completionDesc hN f
  left_inv g := hM.completionDesc_toCompletion_comp hN g
  right_inv f := hM.toCompletion_comp_completionDesc hN f

@[simp]
lemma completionHomEquiv_apply (hN : N.IsStrict) (g : hM.completion ⟶ N) :
    hM.completionHomEquiv hN g = hM.toCompletion ≫ g :=
  (rfl)

@[simp]
lemma completionHomEquiv_symm_apply (hN : N.IsStrict) (f : M ⟶ N) :
    (hM.completionHomEquiv hN).symm f = hM.completionDesc hN f :=
  (rfl)

end UniversalProperty

end IsSaturated

section Adjunction

variable (p)

/-- The strict completion functor `M ↦ W(M)` from saturated to strict Dieudonné complexes. -/
@[expose, simps! obj_obj map_hom]
noncomputable def strictCompletion : Saturated.{u} p ⥤ Strict.{u} p where
  obj M := ⟨M.property.completion, M.property.isStrict_completion⟩
  map f := ObjectProperty.homMk (IsSaturated.completionMap _ _ f.hom)
  map_id M := by
    ext1
    exact M.property.completionMap_id
  map_comp f g := by
    ext1
    exact IsSaturated.completionMap_comp _ _ _ f.hom g.hom

/-- The strict completion is left adjoint to the inclusion of strict Dieudonné complexes into
saturated ones (Bhatt–Lurie–Mathew, Corollary 2.7.8): the hom-set bijection is
`TauCeti.DieudonneComplex.IsSaturated.completionHomEquiv`, precomposition with `ρ_M`. -/
noncomputable def strictCompletionAdjunction : strictCompletion p ⊣ strictToSaturated p :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N :=
        { toFun g := ObjectProperty.homMk (M.property.completionHomEquiv N.property g.hom)
          invFun f := ObjectProperty.homMk ((M.property.completionHomEquiv N.property).symm f.hom)
          left_inv g := by
            ext1
            exact (M.property.completionHomEquiv N.property).symm_apply_apply g.hom
          right_inv f := by
            ext1
            exact (M.property.completionHomEquiv N.property).apply_symm_apply f.hom }
      homEquiv_naturality_left_symm {M M' N} f g := by
        ext1
        -- Both sides are `f ≫ g` after precomposition with `ρ_M`.
        refine M.property.completion_hom_ext_of_isStrict N.property ?_
        exact (M.property.toCompletion_comp_completionDesc N.property _).trans
          ((M.property.toCompletion_comp_completionMap_assoc M'.property f.hom _).trans
            (congrArg (f.hom ≫ ·)
              (M'.property.toCompletion_comp_completionDesc N.property g.hom))).symm
      homEquiv_naturality_right {M _ N'} f g := by
        ext1
        -- The goal is `ρ_M ≫ (f ≫ g) = (ρ_M ≫ f) ≫ g`, by `completionHomEquiv_apply`. The
        -- object `((strictCompletion p).obj M).obj` is `W(M)` only after unfolding the exposed
        -- `strictCompletion`, so `rw` cannot use these lemmas and the step is closed by `exact`.
        exact (M.property.completionHomEquiv_apply N'.property _).trans
          (Category.assoc _ _ _).symm }

variable {p}

/-- The unit of the strict completion adjunction at `M` is `ρ_M : M ⟶ W(M)`. -/
@[simp]
lemma strictCompletionAdjunction_unit_app_hom (M : Saturated.{u} p) :
    ((strictCompletionAdjunction p).unit.app M).hom = M.property.toCompletion := by
  simp only [strictCompletionAdjunction, Adjunction.mkOfHomEquiv_unit_app, Equiv.coe_fn_mk,
    ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom]
  -- The unit is `ρ_M ≫ 𝟙 W(M)`; the identity is on `((strictCompletion p).obj M).obj`, which is
  -- `W(M)` by the exposed definition of `strictCompletion`.
  exact (M.property.completionHomEquiv_apply _ _).trans (Category.comp_id _)

/-- The counit of the strict completion adjunction at a strict `N` is the factorization
`W(N) ⟶ N` of the identity through `ρ_N`, that is, `ρ_N⁻¹`. -/
@[simp]
lemma strictCompletionAdjunction_counit_app_hom (N : Strict.{u} p) :
    ((strictCompletionAdjunction p).counit.app N).hom =
      N.property.isSaturated.completionDesc N.property (𝟙 _) := by
  simp only [strictCompletionAdjunction, Adjunction.mkOfHomEquiv_counit_app,
    Equiv.symm_mk, Equiv.coe_fn_mk, ObjectProperty.FullSubcategory.id_hom,
    IsSaturated.completionHomEquiv_symm_apply]
  exact ObjectProperty.homMk_hom _

end Adjunction

end DieudonneComplex

end TauCeti
