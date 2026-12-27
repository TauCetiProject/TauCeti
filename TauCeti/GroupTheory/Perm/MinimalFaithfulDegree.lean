/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Action.Sigma
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Minimal faithful permutation degree of a group

For a group `G`, the minimal faithful permutation degree `TauCeti.GroupTheory.permutationDegree G`
is the least `n : ℕ` admitting an injective homomorphism `G →* Equiv.Perm (Fin n)` (with value `0`
when `G` is infinite, matching `sInf ∅ = 0` in `ℕ`). The transitive permutation degree
`TauCeti.GroupTheory.transitiveDegree G` is the least index of a core-free subgroup of `G` (taking
value `0` when `G` is infinite, since `⊥` is core-free of index `0`); for finite `G`, this is
equivalently the least positive degree of a faithful pretransitive action of `G` on `Fin n`.

## Main results

* Basic API: `permutationDegree_congr`, `permutationDegree_le_card`,
  `permutationDegree_eq_zero_iff`, `permutationDegree_le_of_injective`,
  `permutationDegree_subgroup_le`, and `permutationDegree_prod_le`.
* Johnson's formula (`permutationDegree_eq_sInf_sum_index`, plus the `Fin k` indexed and `List`
  forms): `permutationDegree G` equals the infimum of `∑ H ∈ s, H.index` over finite sets `s` of
  subgroups whose normal cores intersect trivially (`s.inf Subgroup.normalCore = ⊥`).
* Transitive degree (`transitiveDegree_eq_sInf_isPretransitive`, `transitiveDegree_eq_zero_iff`,
  `transitiveDegree_eq_one_iff`, `permutationDegree_le_transitiveDegree`,
  `permutationDegree_eq_transitiveDegree_of_le_normal`,
  `permutationDegree_eq_card_of_le_subgroup`): comparison with `permutationDegree`, equality when a
  nontrivial subgroup lies in every nontrivial normal subgroup (for finite `G`, equivalently, a
  unique minimal normal subgroup; in particular for simple groups), and equality with `Nat.card G`
  when a nontrivial subgroup lies in every nontrivial subgroup.
* Concrete values for `PUnit`, `Equiv.Perm (Fin n)`, cyclic groups of prime-power order,
  `Multiplicative (ZMod 6)` (`5 < 6`), `Multiplicative (ZMod 4 × ZMod 4)` (`8 < 16`), and
  generalized quaternion groups `QuaternionGroup (2 ^ k)` (`2 ^ (k + 2)`, in particular
  `QuaternionGroup 2` with `8 = 8`).

## References

* D. L. Johnson, *Minimal permutation representations of finite groups*, Amer. J. Math. 93 (1971),
  857-866.
* B. Elias, L. Silberman, R. Takloo-Bighash, *Minimal permutation representations of nilpotent
  groups*, Experiment. Math. 19 (2010), 121-128, Section 2.
-/

public section

namespace TauCeti.GroupTheory

section Basic

/-- The minimal faithful permutation degree of a group `G`: the least `n : ℕ` admitting an
injective homomorphism `G →* Equiv.Perm (Fin n)`. When `G` is infinite this set is empty, so
`permutationDegree G = 0`. -/
noncomputable def permutationDegree (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ}

/-- Any faithful permutation representation on `Fin n` bounds `permutationDegree G` above by `n`. -/
theorem permutationDegree_le_of_injective_perm {G : Type*} [Group G] {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ) : permutationDegree G ≤ n :=
  Nat.sInf_le ⟨φ, hφ⟩

private theorem exists_injective_toPerm_card (G : Type*) [Group G] [Finite G] :
    ∃ φ : G →* Equiv.Perm (Fin (Nat.card G)), Function.Injective φ :=
  let e : G ≃ Fin (Nat.card G) := Finite.equivFinOfCardEq rfl
  ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G),
    e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := G) (β := G))⟩

/-- Every finite group admits a faithful permutation representation of degree
`permutationDegree G`. -/
theorem exists_injective_toPerm_permutationDegree (G : Type*) [Group G] [Finite G] :
    ∃ φ : G →* Equiv.Perm (Fin (permutationDegree G)), Function.Injective φ :=
  Nat.sInf_mem (s := {n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ})
    ⟨Nat.card G, exists_injective_toPerm_card G⟩

/-- An infinite group admits no faithful action on any `Fin n`, so `permutationDegree G = 0`. -/
@[simp]
theorem permutationDegree_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    permutationDegree G = 0 := by
  have hempty : {n : ℕ | ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨φ, hφ⟩; have : Finite G := Finite.of_injective φ hφ; exact not_finite G
  simp [permutationDegree, hempty]

/-- Cayley's bound: `permutationDegree G ≤ Nat.card G` for every group `G`. -/
theorem permutationDegree_le_card (G : Type*) [Group G] : permutationDegree G ≤ Nat.card G := by
  by_cases hfin : Finite G
  · obtain ⟨φ, hφ⟩ := exists_injective_toPerm_card G
    exact permutationDegree_le_of_injective_perm φ hφ
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    rw [permutationDegree_eq_zero_of_infinite]; exact Nat.zero_le _

/-- Isomorphic groups have the same minimal faithful permutation degree. -/
theorem permutationDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    permutationDegree G = permutationDegree H := by
  unfold permutationDegree; congr 1; ext n
  exact ⟨fun ⟨φ, hφ⟩ => ⟨φ.comp e.symm.toMonoidHom, hφ.comp e.symm.injective⟩,
    fun ⟨φ, hφ⟩ => ⟨φ.comp e.toMonoidHom, hφ.comp e.injective⟩⟩

/-- A trivial group embeds into `Equiv.Perm (Fin 0)`, so its permutation degree is `0`. -/
@[simp]
theorem permutationDegree_eq_zero_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    permutationDegree G = 0 :=
  Nat.eq_zero_of_le_zero <| permutationDegree_le_of_injective_perm
    (1 : G →* Equiv.Perm (Fin 0)) (Function.injective_of_subsingleton _)

/-- A finite group has minimal faithful permutation degree `0` if and only if it is trivial. -/
theorem permutationDegree_eq_zero_iff (G : Type*) [Group G] [Finite G] :
    permutationDegree G = 0 ↔ Subsingleton G := by
  refine ⟨fun h => ?_, fun _ => permutationDegree_eq_zero_of_subsingleton G⟩
  obtain ⟨φ, hφ⟩ := exists_injective_toPerm_permutationDegree G
  have : Subsingleton (Equiv.Perm (Fin (permutationDegree G))) := h ▸ inferInstance
  exact hφ.subsingleton

/-- A finite group has positive minimal faithful permutation degree iff it is nontrivial. -/
theorem permutationDegree_pos_iff (G : Type*) [Group G] [Finite G] :
    0 < permutationDegree G ↔ Nontrivial G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, permutationDegree_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Monotonicity under injective group homomorphisms into a finite group. -/
theorem permutationDegree_le_of_injective {G H : Type*} [Group G] [Group H] [Finite G]
    (f : H →* G) (hf : Function.Injective f) : permutationDegree H ≤ permutationDegree G := by
  obtain ⟨φ, hφ⟩ := exists_injective_toPerm_permutationDegree G
  exact permutationDegree_le_of_injective_perm (φ.comp f) (hφ.comp hf)

/-- Monotonicity for subgroups of a finite group. -/
theorem permutationDegree_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    permutationDegree H ≤ permutationDegree G :=
  permutationDegree_le_of_injective H.subtype Subtype.val_injective

/-- Subadditivity of the minimal faithful permutation degree under direct products. -/
theorem permutationDegree_prod_le (G H : Type*) [Group G] [Group H] :
    permutationDegree (G × H) ≤ permutationDegree G + permutationDegree H := by
  by_cases hG : Finite G
  · by_cases hH : Finite H
    · obtain ⟨φ, hφ⟩ := exists_injective_toPerm_permutationDegree G
      obtain ⟨ψ, hψ⟩ := exists_injective_toPerm_permutationDegree H
      let e := finSumFinEquiv (m := permutationDegree G) (n := permutationDegree H)
      exact permutationDegree_le_of_injective_perm
        (((e.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom _ _)).comp (φ.prodMap ψ)))
        ((e.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective).comp (hφ.prodMap hψ))
    · have : Infinite H := not_finite_iff_infinite.mp hH
      rw [permutationDegree_eq_zero_of_infinite]; exact Nat.zero_le _
  · have : Infinite G := not_finite_iff_infinite.mp hG
    rw [permutationDegree_eq_zero_of_infinite]; exact Nat.zero_le _

end Basic

section Johnson

private theorem ker_toPermHom_sigma_quotient {G : Type*} [Group G] (s : Finset (Subgroup G)) :
    (MulAction.toPermHom G (Σ H : s, G ⧸ H.val)).ker = s.inf Subgroup.normalCore := by
  ext g
  simp only [MonoidHom.mem_ker, Finset.inf_eq_iInf, Subgroup.mem_iInf,
    Subgroup.normalCore_eq_ker, Equiv.Perm.ext_iff, MulAction.toPermHom_apply,
    MulAction.toPerm_apply, Equiv.Perm.one_apply]
  exact ⟨fun hg H hH q => by simpa [Sigma.smul_mk] using hg ⟨⟨H, hH⟩, q⟩,
    fun hg ⟨⟨H, hH⟩, q⟩ => by rw [Sigma.smul_mk, hg H hH q]⟩

/-- For any finite set `s` of subgroups whose normal cores intersect trivially,
`permutationDegree G ≤ ∑ H ∈ s, H.index`. When `G` is finite, this is witnessed by the faithful
disjoint-union coset action on `Σ H : s, G ⧸ H.val` of degree `∑ H ∈ s, H.index`; when `G` is
infinite, `permutationDegree G = 0`. -/
theorem permutationDegree_le_sum_index {G : Type*} [Group G]
    (s : Finset (Subgroup G)) (hs : s.inf Subgroup.normalCore = ⊥) :
    permutationDegree G ≤ ∑ H ∈ s, H.index := by
  classical
  by_cases hfin : Finite G
  · have : ∀ H : s, Fintype (G ⧸ H.val) := fun _ => Fintype.ofFinite _
    have hcard : Nat.card (Σ H : s, G ⧸ H.val) = ∑ H ∈ s, H.index := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_coe_sort s Subgroup.index]
      exact Finset.sum_congr rfl fun H _ => by rw [Subgroup.index, Nat.card_eq_fintype_card]
    let e : (Σ H : s, G ⧸ H.val) ≃ Fin (∑ H ∈ s, H.index) := Finite.equivFinOfCardEq hcard
    refine permutationDegree_le_of_injective_perm
      (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Σ H : s, G ⧸ H.val))) ?_
    refine e.permCongrHom.injective.comp ?_
    rw [← MonoidHom.ker_eq_bot_iff, ker_toPermHom_sigma_quotient, hs]
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    rw [permutationDegree_eq_zero_of_infinite]; exact Nat.zero_le _

private theorem exists_finset_inf_normalCore_eq_bot_and_sum_index_le {G : Type*} [Group G] {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ) :
    ∃ s : Finset (Subgroup G), s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index ≤ n := by
  classical
  have : Finite G := Finite.of_injective φ hφ
  let : MulAction G (Fin n) := MulAction.compHom (Fin n) φ
  let Ω := Quotient (MulAction.orbitRel G (Fin n))
  have : Finite Ω := Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  have : Fintype Ω := Fintype.ofFinite Ω
  let stab : Ω → Subgroup G := fun ω => MulAction.stabilizer G ω.out
  have : ∀ ω : Ω, Fintype (G ⧸ stab ω) := fun _ => Fintype.ofFinite _
  refine ⟨Finset.univ.image stab, eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_, ?_⟩
  · refine hφ (Equiv.Perm.ext fun x => ?_)
    let ω : Ω := Quotient.mk'' x
    have hgω : g ∈ (stab ω).normalCore :=
      Finset.inf_le (f := Subgroup.normalCore) (Finset.mem_image_of_mem stab (Finset.mem_univ ω)) hg
    obtain ⟨h, hh⟩ : MulAction.orbitRel G (Fin n) x ω.out :=
      Quotient.exact' (Quotient.out_eq' ω).symm
    have hmem : h⁻¹ * g * h ∈ stab ω := by simpa using hgω h⁻¹
    have hfix : (h⁻¹ * g * h) • ω.out = ω.out := MulAction.mem_stabilizer_iff.mp hmem
    change g • x = (1 : G) • x
    rw [one_smul, ← hh, ← mul_smul]
    calc (g * h) • ω.out = h • ((h⁻¹ * g * h) • ω.out) := by simp [mul_smul]
      _ = h • ω.out := by rw [hfix]
  · have hsum : ∑ ω : Ω, (stab ω).index = n := by
      calc ∑ ω : Ω, (stab ω).index = ∑ ω : Ω, Fintype.card (G ⧸ stab ω) := by
              simp [Subgroup.index, Nat.card_eq_fintype_card]
        _ = Fintype.card (Σ ω : Ω, G ⧸ stab ω) := Fintype.card_sigma.symm
        _ = Fintype.card (Fin n) :=
              (Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G (Fin n))).symm
        _ = n := Fintype.card_fin n
    exact (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hsum.le

/-- **Johnson's formula**: the minimal faithful permutation degree of `G` equals the least sum of
indices of a finite set of subgroups whose normal cores intersect trivially. -/
theorem permutationDegree_eq_sInf_sum_index (G : Type*) [Group G] :
    permutationDegree G =
      sInf {n : ℕ | ∃ s : Finset (Subgroup G),
        s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index = n} := by
  by_cases hfin : Finite G
  · refine le_antisymm (le_csInf ⟨Nat.card G, {⊥}, by simp, by simp⟩
      fun _ ⟨s, hs, h⟩ => h ▸ permutationDegree_le_sum_index s hs) ?_
    obtain ⟨φ, hφ⟩ := exists_injective_toPerm_permutationDegree G
    obtain ⟨s, hs, hle⟩ := exists_finset_inf_normalCore_eq_bot_and_sum_index_le φ hφ
    have hmem : ∑ H ∈ s, H.index ∈ {n : ℕ | ∃ s : Finset (Subgroup G),
        s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index = n} := ⟨s, hs, rfl⟩
    exact (Nat.sInf_le hmem).trans hle
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    rw [permutationDegree_eq_zero_of_infinite]
    have hmem : (0 : ℕ) ∈ {n : ℕ | ∃ s : Finset (Subgroup G),
        s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index = n} :=
      ⟨{⊥}, by simp, by simp [Subgroup.index_bot]⟩
    exact (Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)).symm

/-- There exists a finite set of subgroups with trivially intersecting normal cores whose sum of
indices realizes `permutationDegree G`. -/
theorem exists_finset_sum_index_eq_permutationDegree (G : Type*) [Group G] :
    ∃ s : Finset (Subgroup G),
      s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index = permutationDegree G := by
  rw [permutationDegree_eq_sInf_sum_index]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ s : Finset (Subgroup G),
    s.inf Subgroup.normalCore = ⊥ ∧ ∑ H ∈ s, H.index = n}) ⟨Nat.card G, {⊥}, by simp, by simp⟩

/-- Indexed form of Johnson's formula over finite families `H : Fin k → Subgroup G`. -/
theorem permutationDegree_eq_sInf_indexed_sum_index (G : Type*) [Group G] :
    permutationDegree G =
      sInf {n : ℕ | ∃ (k : ℕ) (H : Fin k → Subgroup G),
        (⨅ i, (H i).normalCore) = ⊥ ∧ ∑ i, (H i).index = n} := by
  classical
  apply le_antisymm
  · refine le_csInf ⟨Nat.card G, 1, fun _ => ⊥, by simp, by simp⟩ ?_
    rintro n ⟨k, H, hH, rfl⟩
    let s : Finset (Subgroup G) := Finset.univ.image H
    have hs : s.inf Subgroup.normalCore = ⊥ := eq_bot_iff.mpr fun g hg => by
      rw [← hH, Subgroup.mem_iInf]
      exact fun i =>
        Finset.inf_le (f := Subgroup.normalCore) (Finset.mem_image_of_mem H (Finset.mem_univ i)) hg
    exact (permutationDegree_le_sum_index s hs).trans
      (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
  · obtain ⟨s, hs, hsum⟩ := exists_finset_sum_index_eq_permutationDegree G
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine Nat.sInf_le ⟨s.card, fun i => (e i).val, ?_, ?_⟩
    · refine eq_bot_iff.mpr fun g hg => ?_
      rw [← hs, Finset.inf_eq_iInf]
      simp only [Subgroup.mem_iInf]
      exact fun K hK => by simpa using Subgroup.mem_iInf.mp hg (e.symm ⟨K, hK⟩)
    · calc ∑ i : Fin s.card, (e i).val.index
          = ∑ K : s, K.val.index := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ K ∈ s, K.index := Finset.sum_coe_sort s Subgroup.index
        _ = permutationDegree G := hsum

/-- List form of Johnson's formula over lists of subgroups `L : List (Subgroup G)`. -/
theorem permutationDegree_eq_sInf_list_sum_index (G : Type*) [Group G] :
    permutationDegree G =
      sInf {n : ℕ | ∃ L : List (Subgroup G),
        (⨅ H ∈ L, H.normalCore) = ⊥ ∧ (L.map Subgroup.index).sum = n} := by
  rw [permutationDegree_eq_sInf_indexed_sum_index]; congr 1; ext n
  refine ⟨fun ⟨_, H, hH, h⟩ => ⟨List.ofFn H, eq_bot_iff.mpr fun g hg => ?_, by
      simp [List.sum_ofFn, h]⟩, fun ⟨L, hL, h⟩ => ⟨L.length, fun i => L[i],
      eq_bot_iff.mpr fun g hg => ?_, by simpa using h⟩⟩
  · rw [← hH, Subgroup.mem_iInf]
    exact fun i => Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg (H i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rw [← hL, Subgroup.mem_iInf]; intro K; rw [Subgroup.mem_iInf]; intro hK
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK
    exact Subgroup.mem_iInf.mp hg ⟨i, hi⟩

end Johnson

section Transitive

/-- The transitive permutation degree of `G`: the least index of a core-free subgroup of `G`.
When `G` is infinite, `⊥` is core-free of index `0`, so `transitiveDegree G = 0`. -/
noncomputable def transitiveDegree (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | ∃ H : Subgroup G, H.normalCore = ⊥ ∧ H.index = n}

/-- Any core-free subgroup bounds `transitiveDegree G` above by its index. -/
theorem transitiveDegree_le_index {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.normalCore = ⊥) : transitiveDegree G ≤ H.index :=
  Nat.sInf_le ⟨H, hH, rfl⟩

/-- Every group has a core-free subgroup whose index equals `transitiveDegree G`. -/
theorem exists_coreFree_index_eq_transitiveDegree (G : Type*) [Group G] :
    ∃ H : Subgroup G, H.normalCore = ⊥ ∧ H.index = transitiveDegree G :=
  Nat.sInf_mem (s := {n : ℕ | ∃ H : Subgroup G, H.normalCore = ⊥ ∧ H.index = n})
    ⟨Nat.card G, ⊥, by simp, by simp⟩

/-- The transitive degree of `G` is at most `Nat.card G` (the index of `⊥`). -/
theorem transitiveDegree_le_card (G : Type*) [Group G] : transitiveDegree G ≤ Nat.card G := by
  simpa using transitiveDegree_le_index (G := G) (H := ⊥) (by simp)

/-- An infinite group has `⊥` as a core-free subgroup of index `0`, so `transitiveDegree G = 0`. -/
@[simp]
theorem transitiveDegree_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] :
    transitiveDegree G = 0 :=
  Nat.eq_zero_of_le_zero ((transitiveDegree_le_card G).trans (by simp))

/-- Every finite group has positive transitive permutation degree. -/
theorem transitiveDegree_pos (G : Type*) [Group G] [Finite G] : 0 < transitiveDegree G := by
  obtain ⟨H, _, hidx⟩ := exists_coreFree_index_eq_transitiveDegree G
  exact hidx ▸ Subgroup.index_pos

/-- A group has transitive permutation degree `0` if and only if it is infinite. -/
theorem transitiveDegree_eq_zero_iff (G : Type*) [Group G] :
    transitiveDegree G = 0 ↔ Infinite G := by
  refine ⟨fun h => not_finite_iff_infinite.mp fun _ => (transitiveDegree_pos G).ne' h,
    fun _ => transitiveDegree_eq_zero_of_infinite G⟩

/-- A group has positive transitive permutation degree if and only if it is finite. -/
theorem transitiveDegree_pos_iff (G : Type*) [Group G] :
    0 < transitiveDegree G ↔ Finite G := by
  rw [Nat.pos_iff_ne_zero, ne_eq, transitiveDegree_eq_zero_iff, not_infinite_iff_finite]

/-- A group has transitive permutation degree `1` if and only if it is trivial. -/
theorem transitiveDegree_eq_one_iff (G : Type*) [Group G] :
    transitiveDegree G = 1 ↔ Subsingleton G := by
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · obtain ⟨H, hH, hidx⟩ := exists_coreFree_index_eq_transitiveDegree G
    have htop : H = ⊤ := Subgroup.index_eq_one.mp (hidx.trans h)
    rw [htop, Subgroup.normalCore_eq_self] at hH
    exact ⟨fun a b => by
      have ha : a = 1 := Subgroup.mem_bot.mp (hH ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hH ▸ Subgroup.mem_top b)
      rw [ha, hb]⟩
  · have hle : transitiveDegree G ≤ 1 := by simpa using transitiveDegree_le_card G
    have hpos : 0 < transitiveDegree G := transitiveDegree_pos G
    omega

private theorem normalCore_map_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (K : Subgroup G) :
    (K.map e.toMonoidHom).normalCore = K.normalCore.map e.toMonoidHom := by
  rw [Subgroup.map_equiv_eq_comap_symm', Subgroup.map_equiv_eq_comap_symm']
  exact Subgroup.normalCore_comap_of_forall_exists_mul_eq e.symm.toMonoidHom
    fun g => ⟨e g, 1, one_mem _, by simp⟩

/-- Isomorphic groups have the same transitive permutation degree. -/
theorem transitiveDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    transitiveDegree G = transitiveDegree H := by
  unfold transitiveDegree; congr 1; ext n
  exact ⟨fun ⟨K, hK, h⟩ => ⟨K.map e.toMonoidHom, by rw [normalCore_map_equiv, hK, Subgroup.map_bot],
      (K.index_map_equiv e).trans h⟩,
    fun ⟨K, hK, h⟩ => ⟨K.map e.symm.toMonoidHom,
      by rw [normalCore_map_equiv, hK, Subgroup.map_bot], (K.index_map_equiv e.symm).trans h⟩⟩

private theorem coreFree_to_pretransitive {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H.normalCore = ⊥) :
    0 < H.index ∧ ∃ φ : G →* Equiv.Perm (Fin H.index), Function.Injective φ ∧
      letI := MulAction.compHom (Fin H.index) φ
      MulAction.IsPretransitive G (Fin H.index) := by
  let e : G ⧸ H ≃ Fin H.index := Finite.equivFinOfCardEq rfl
  let φ : G →* Equiv.Perm (Fin H.index) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hφ : Function.Injective φ := e.permCongrHom.injective.comp <| by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hH]
  refine ⟨Subgroup.index_pos, φ, hφ, ?_⟩
  let : MulAction G (Fin H.index) := MulAction.compHom (Fin H.index) φ
  refine ⟨fun x y => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e.symm x) (e.symm y)
  exact ⟨g, by change e (g • e.symm x) = y; rw [hg, e.apply_symm_apply]⟩

private theorem pretransitive_to_coreFree {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (φ : G →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ)
    (htrans : letI := MulAction.compHom (Fin n) φ; MulAction.IsPretransitive G (Fin n)) :
    ∃ H : Subgroup G, H.normalCore = ⊥ ∧ H.index = n := by
  let : MulAction G (Fin n) := MulAction.compHom (Fin n) φ
  have : MulAction.IsPretransitive G (Fin n) := htrans
  let x₀ : Fin n := ⟨0, hn⟩
  let H : Subgroup G := MulAction.stabilizer G x₀
  have hsurj : Function.Surjective (MulAction.ofQuotientStabilizer G x₀) := fun y =>
    let ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ y; ⟨g, hg⟩
  let e : G ⧸ H ≃ Fin n := Equiv.ofBijective (MulAction.ofQuotientStabilizer G x₀)
    ⟨MulAction.injective_ofQuotientStabilizer G x₀, hsurj⟩
  refine ⟨H, eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_,
    by rw [Subgroup.index, Nat.card_congr e, Nat.card_fin]⟩
  rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker] at hg
  refine hφ (Equiv.Perm.ext fun y => ?_)
  obtain ⟨q, rfl⟩ := hsurj y
  change g • MulAction.ofQuotientStabilizer G x₀ q = (1 : G) • MulAction.ofQuotientStabilizer G x₀ q
  rw [one_smul, ← MulAction.ofQuotientStabilizer_smul]
  simpa using congrArg (MulAction.ofQuotientStabilizer G x₀) (Equiv.Perm.ext_iff.mp hg q)

/-- Characterization of `transitiveDegree G` as the infimum of positive degrees of faithful
pretransitive permutation representations of `G` on `Fin n`. For finite `G`, this is the least
such positive degree; for infinite `G`, no such representation exists and both sides equal `0`. -/
theorem transitiveDegree_eq_sInf_isPretransitive (G : Type*) [Group G] :
    transitiveDegree G =
      sInf {n : ℕ | 0 < n ∧ ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ ∧
        letI := MulAction.compHom (Fin n) φ
        MulAction.IsPretransitive G (Fin n)} := by
  by_cases hfin : Finite G
  · unfold transitiveDegree; congr 1; ext n
    exact ⟨fun ⟨_, hH, h⟩ => h ▸ coreFree_to_pretransitive hH,
      fun ⟨hn, φ, hφ, ht⟩ => pretransitive_to_coreFree hn φ hφ ht⟩
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    have hR : {n : ℕ | 0 < n ∧ ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ ∧
        letI := MulAction.compHom (Fin n) φ
        MulAction.IsPretransitive G (Fin n)} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, φ, hφ, _⟩; have : Finite G := Finite.of_injective φ hφ; exact not_finite G
    simp [transitiveDegree_eq_zero_of_infinite, hR]

/-- For a commutative group, every subgroup is normal so the only core-free subgroup is `⊥`,
giving `transitiveDegree G = Nat.card G`. -/
theorem transitiveDegree_eq_card_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G] :
    transitiveDegree G = Nat.card G := by
  apply le_antisymm (transitiveDegree_le_card G)
  obtain ⟨H, hH, hidx⟩ := exists_coreFree_index_eq_transitiveDegree G
  rw [Subgroup.normalCore_eq_self] at hH
  rw [← hidx, hH, Subgroup.index_bot]

/-- The minimal faithful permutation degree is always at most the transitive degree. -/
theorem permutationDegree_le_transitiveDegree (G : Type*) [Group G] :
    permutationDegree G ≤ transitiveDegree G := by
  obtain ⟨H, hH, hidx⟩ := exists_coreFree_index_eq_transitiveDegree G
  rw [← hidx]
  simpa using permutationDegree_le_sum_index {H} (by simpa using hH)

/-- If `G` has a nontrivial subgroup contained in every nontrivial normal subgroup (for finite `G`,
equivalently, a unique minimal normal subgroup), then `permutationDegree G = transitiveDegree G`. -/
theorem permutationDegree_eq_transitiveDegree_of_le_normal {G : Type*} [Group G]
    {N : Subgroup G} (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → N ≤ M) :
    permutationDegree G = transitiveDegree G := by
  apply le_antisymm (permutationDegree_le_transitiveDegree G)
  obtain ⟨s, hs, hsum⟩ := exists_finset_sum_index_eq_permutationDegree G
  have hex : ∃ H ∈ s, H.normalCore = ⊥ := by
    by_contra hnone; push Not at hnone
    have hle : N ≤ s.inf Subgroup.normalCore :=
      Finset.le_inf fun H hH => hmin H.normalCore H.normalCore_normal (hnone H hH)
    exact hN (eq_bot_iff.mpr (hs ▸ hle))
  obtain ⟨H, hHs, hHcore⟩ := hex
  calc transitiveDegree G ≤ H.index := transitiveDegree_le_index hHcore
    _ ≤ ∑ K ∈ s, K.index := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hHs
    _ = permutationDegree G := hsum

/-- Every simple group satisfies `permutationDegree G = transitiveDegree G`. -/
theorem permutationDegree_eq_transitiveDegree_of_isSimpleGroup (G : Type*) [Group G]
    [IsSimpleGroup G] : permutationDegree G = transitiveDegree G :=
  permutationDegree_eq_transitiveDegree_of_le_normal (N := ⊤) top_ne_bot fun _ hM hne =>
    (hM.eq_bot_or_eq_top.resolve_left hne) ▸ le_rfl

private theorem normal_of_le_ne_bot {G : Type*} [Group G] {N : Subgroup G}
    (hle : ∀ H : Subgroup G, H ≠ ⊥ → N ≤ H) : N.Normal := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · exact inferInstance
  · refine ⟨fun _ hn g => hle (N.comap (MulAut.conj g).toMonoidHom) (fun hbot => hN ?_) hn⟩
    rw [← Subgroup.map_comap_eq_self_of_surjective (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).surjective N, hbot, Subgroup.map_bot]

/-- If `G` has a nontrivial subgroup contained in every nontrivial subgroup (such as a cyclic
`p`-group or a generalized quaternion group), then `transitiveDegree G = Nat.card G`. -/
theorem transitiveDegree_eq_card_of_le_subgroup {G : Type*} [Group G]
    {N : Subgroup G} (hN : N ≠ ⊥)
    (hle : ∀ H : Subgroup G, H ≠ ⊥ → N ≤ H) : transitiveDegree G = Nat.card G := by
  have := normal_of_le_ne_bot hle
  apply le_antisymm (transitiveDegree_le_card G)
  obtain ⟨H, hH, hidx⟩ := exists_coreFree_index_eq_transitiveDegree G
  have hbot : H = ⊥ := by
    by_contra hne
    exact hN (eq_bot_iff.mpr (hH ▸ Subgroup.normal_le_normalCore.mpr (hle H hne)))
  rw [← hidx, hbot, Subgroup.index_bot]

/-- If `G` has a nontrivial subgroup contained in every nontrivial subgroup, then
`permutationDegree G = Nat.card G`. -/
theorem permutationDegree_eq_card_of_le_subgroup {G : Type*} [Group G]
    {N : Subgroup G} (hN : N ≠ ⊥)
    (hle : ∀ H : Subgroup G, H ≠ ⊥ → N ≤ H) : permutationDegree G = Nat.card G := by
  rw [permutationDegree_eq_transitiveDegree_of_le_normal hN (fun M _ hM => hle M hM),
    transitiveDegree_eq_card_of_le_subgroup hN hle]

end Transitive

section Examples

/-- The trivial group `PUnit` has minimal faithful permutation degree `0`. -/
theorem permutationDegree_punit : permutationDegree PUnit = 0 :=
  permutationDegree_eq_zero_of_subsingleton PUnit

/-- The trivial group `PUnit` has transitive permutation degree `1`. -/
theorem transitiveDegree_punit : transitiveDegree PUnit = 1 :=
  (transitiveDegree_eq_one_iff PUnit).mpr inferInstance

/-- For `n ≤ 1`, `Equiv.Perm (Fin n)` is trivial and has permutation degree `0`. -/
theorem permutationDegree_perm_fin_of_le_one {n : ℕ} (hn : n ≤ 1) :
    permutationDegree (Equiv.Perm (Fin n)) = 0 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  exact permutationDegree_eq_zero_of_subsingleton _

/-- For `n ≥ 2`, the symmetric group `Equiv.Perm (Fin n)` has minimal faithful permutation
degree `n`. -/
theorem permutationDegree_perm_fin {n : ℕ} (hn : 2 ≤ n) :
    permutationDegree (Equiv.Perm (Fin n)) = n := by
  apply le_antisymm (permutationDegree_le_of_injective_perm (MonoidHom.id _) Function.injective_id)
  obtain ⟨φ, hφ⟩ := exists_injective_toPerm_permutationDegree (Equiv.Perm (Fin n))
  have hcard : n.factorial ≤ (permutationDegree (Equiv.Perm (Fin n))).factorial := by
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ
  by_contra hlt; push Not at hlt
  have hfac1 := Nat.factorial_le (Nat.le_sub_one_of_lt hlt)
  have hfac2 : (n - 1).factorial < n.factorial := Nat.factorial_lt_of_lt (by omega) (by omega)
  omega

/-- For `n ≥ 1`, the symmetric group `Equiv.Perm (Fin n)` has transitive degree `n`. -/
theorem transitiveDegree_perm_fin {n : ℕ} (hn : 1 ≤ n) :
    transitiveDegree (Equiv.Perm (Fin n)) = n := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact (transitiveDegree_eq_one_iff _).mpr inferInstance
  · apply le_antisymm
    · rw [transitiveDegree_eq_sInf_isPretransitive]
      refine Nat.sInf_le ⟨hn, MonoidHom.id _, Function.injective_id, ?_⟩
      let : MulAction (Equiv.Perm (Fin n)) (Fin n) := MulAction.compHom (Fin n) (MonoidHom.id _)
      exact ⟨fun x y => ⟨Equiv.swap x y, by simp⟩⟩
    · exact (permutationDegree_perm_fin hgt).symm.trans_le (permutationDegree_le_transitiveDegree _)

/-- A cyclic group of prime-power order `p ^ k` (`k ≥ 1`) has minimal faithful permutation degree
`p ^ k`. -/
theorem permutationDegree_of_isCyclic_card_prime_pow {G : Type*} [Group G] [IsCyclic G]
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hcard : Nat.card G = p ^ k) :
    permutationDegree G = p ^ k := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos hp.pos k).ne')
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = p ^ k := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
  let x : G := g ^ (orderOf g / p)
  have hord_x : orderOf x = p :=
    orderOf_pow_orderOf_div (hord ▸ (pow_pos hp.pos k).ne') (hord ▸ dvd_pow_self p (by omega))
  have hN : Subgroup.zpowers x ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr fun h =>
    hp.ne_one (hord_x ▸ orderOf_eq_one_iff.mpr h)
  have hle : ∀ M : Subgroup G, M ≠ ⊥ → Subgroup.zpowers x ≤ M := fun M hM => by
    rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, hord_x]
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ M.card_subgroup_dvd_card)
    have hlt : 1 < Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM
    rcases r with _ | r
    · simp [hr] at hlt
    · exact hr ▸ dvd_pow_self p (Nat.succ_ne_zero r)
  rw [permutationDegree_eq_card_of_le_subgroup hN hle, hcard]

/-- The cyclic group `Multiplicative (ZMod (p ^ k))` (`p` prime, `k ≥ 1`) has minimal faithful
permutation degree `p ^ k`. -/
theorem permutationDegree_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    permutationDegree (Multiplicative (ZMod (p ^ k))) = p ^ k := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  exact permutationDegree_of_isCyclic_card_prime_pow hp hk
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- `Multiplicative (ZMod 6)` has transitive permutation degree `6`. -/
theorem transitiveDegree_zmod_six : transitiveDegree (Multiplicative (ZMod 6)) = 6 := by
  rw [transitiveDegree_eq_card_of_isMulCommutative, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

private theorem prime_dvd_index_of_notMem {G : Type*} [Group G] [IsCyclic G] {p : ℕ}
    (hp : p.Prime) {x : G} (hx : orderOf x = p) {H : Subgroup G} (hxH : x ∉ H) :
    p ∣ H.index := by
  have hcard : p * (Subgroup.zpowers x).index = Nat.card G := by
    rw [← hx, ← Nat.card_zpowers, Subgroup.card_mul_index]
  have hndvd : ¬ H.index ∣ (Subgroup.zpowers x).index := by
    rwa [← IsCyclic.subgroup_le_iff_index_dvd, Subgroup.zpowers_le]
  by_contra hnp
  exact hndvd ((hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left
    (hcard ▸ H.index_dvd_card))

private theorem exists_not_mem_of_inf_normalCore_eq_bot {G : Type*} [Group G] [IsMulCommutative G]
    {s : Finset (Subgroup G)} (hs : s.inf Subgroup.normalCore = ⊥) {x : G} (hx : x ≠ 1) :
    ∃ H ∈ s, x ∉ H := by
  by_contra hall; push Not at hall
  have hmem : x ∈ s.inf Subgroup.normalCore := by
    rw [Finset.inf_eq_iInf]
    simp only [Subgroup.mem_iInf, Subgroup.normalCore_eq_self]
    exact hall
  rw [hs, Subgroup.mem_bot] at hmem; exact hx hmem

/-- `Multiplicative (ZMod 6)` has minimal faithful permutation degree `5`. -/
theorem permutationDegree_zmod_six : permutationDegree (Multiplicative (ZMod 6)) = 5 := by
  classical
  apply le_antisymm
  · let e : Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
      (AddEquiv.toMultiplicative
        (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv).trans
        (MulEquiv.prodMultiplicative _ _)
    calc permutationDegree (Multiplicative (ZMod 6))
        = permutationDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
          permutationDegree_congr e
      _ ≤ permutationDegree (Multiplicative (ZMod 2)) +
          permutationDegree (Multiplicative (ZMod 3)) := permutationDegree_prod_le _ _
      _ ≤ Nat.card (Multiplicative (ZMod 2)) + Nat.card (Multiplicative (ZMod 3)) :=
          Nat.add_le_add (permutationDegree_le_card _) (permutationDegree_le_card _)
      _ = 5 := by simp
  · obtain ⟨s, hs, hsum⟩ := exists_finset_sum_index_eq_permutationDegree (Multiplicative (ZMod 6))
    rw [← hsum]
    obtain ⟨H₁, hH₁s, hH₁⟩ := exists_not_mem_of_inf_normalCore_eq_bot hs
      (by decide : Multiplicative.ofAdd (3 : ZMod 6) ≠ 1)
    obtain ⟨H₂, hH₂s, hH₂⟩ := exists_not_mem_of_inf_normalCore_eq_bot hs
      (by decide : Multiplicative.ofAdd (2 : ZMod 6) ≠ 1)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hd2 := prime_dvd_index_of_notMem Nat.prime_two
      (orderOf_eq_prime (p := 2) (by decide) (by decide)) hH₁
    have hd3 := prime_dvd_index_of_notMem Nat.prime_three
      (orderOf_eq_prime (p := 3) (by decide) (by decide)) hH₂
    by_cases heq : H₁ = H₂
    · subst heq
      have h6 := Nat.le_of_dvd H₁.index_pos
        ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3)
      exact (by decide : 5 ≤ 6).trans
        (h6.trans (Finset.single_le_sum (f := Subgroup.index) (fun _ _ => Nat.zero_le _) hH₁s))
    · have hpair : H₁.index + H₂.index ≤ ∑ H ∈ s, H.index := by
        simpa [Finset.sum_pair heq] using Finset.sum_le_sum_of_subset (f := Subgroup.index)
          (Finset.insert_subset_iff.mpr ⟨hH₁s, Finset.singleton_subset_iff.mpr hH₂s⟩)
      exact (Nat.add_le_add (Nat.le_of_dvd H₁.index_pos hd2)
        (Nat.le_of_dvd H₂.index_pos hd3)).trans hpair

/-- `Multiplicative (ZMod 6)` exhibits strict inequality between `permutationDegree` and
`transitiveDegree` (`5 < 6`), showing the necessity of `p.Prime` in
`permutationDegree_zmod_prime_pow` and of the least nontrivial normal subgroup hypothesis in
`permutationDegree_eq_transitiveDegree_of_le_normal`. -/
theorem permutationDegree_lt_transitiveDegree_zmod_six :
    permutationDegree (Multiplicative (ZMod 6)) < transitiveDegree (Multiplicative (ZMod 6)) := by
  rw [permutationDegree_zmod_six, transitiveDegree_zmod_six]; decide

/-- `Multiplicative (ZMod 4 × ZMod 4)` has transitive permutation degree `16`. -/
theorem transitiveDegree_zmod_four_prod_four :
    transitiveDegree (Multiplicative (ZMod 4 × ZMod 4)) = 16 := by
  rw [transitiveDegree_eq_card_of_isMulCommutative, Nat.card_congr Multiplicative.toAdd,
    Nat.card_prod, Nat.card_zmod]

private theorem sq_mem_of_index_lt_four {H : Subgroup (Multiplicative (ZMod 4 × ZMod 4))}
    (hlt : H.index < 4) (g : Multiplicative (ZMod 4 × ZMod 4)) : g ^ 2 ∈ H := by
  have hdvd : H.index ∣ 2 ^ 4 := by
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] using
      Subgroup.index_dvd_card H
  have hdiv2 : H.index ∣ 2 := by
    obtain ⟨r, _, hreq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases r with _ | _ | r
    · simp [hreq]
    · simp [hreq]
    · have h4 : 4 ≤ H.index := hreq ▸ by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ r + 2)
      omega
  obtain ⟨t, ht⟩ := hdiv2
  rw [ht, pow_mul]
  exact H.pow_mem (H.pow_index_mem g) t

private theorem exists_nontrivial_sq_mem {H : Subgroup (Multiplicative (ZMod 4 × ZMod 4))}
    (hH : H ≠ ⊥) : ∃ g : Multiplicative (ZMod 4 × ZMod 4), g ^ 2 ≠ 1 ∧ g ^ 2 ∈ H := by
  obtain ⟨x, hxH, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hH
  by_cases hsq : x ^ 2 = 1
  · obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 4 × ZMod 4, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    rw [sq, ← ofAdd_add] at hsq
    have hadd := Multiplicative.ofAdd.injective hsq
    have hhalf : ∀ u : ZMod 4, u + u = 0 → ∃ c : ZMod 4, c + c = u := by decide
    obtain ⟨c, hc⟩ := hhalf a (congrArg Prod.fst hadd)
    obtain ⟨d, hd⟩ := hhalf b (congrArg Prod.snd hadd)
    have hcd : (Multiplicative.ofAdd (c, d)) ^ 2 = Multiplicative.ofAdd (a, b) := by
      rw [sq, ← ofAdd_add, Prod.mk_add_mk, hc, hd]
    exact ⟨Multiplicative.ofAdd (c, d), hcd.symm ▸ hx1, hcd.symm ▸ hxH⟩
  · exact ⟨x, hsq, H.pow_mem hxH 2⟩

private theorem eight_le_index_of_filter_singleton
    {s : Finset (Subgroup (Multiplicative (ZMod 4 × ZMod 4)))}
    (hs : s.inf Subgroup.normalCore = ⊥) {H₀ : Subgroup (Multiplicative (ZMod 4 × ZMod 4))}
    (hH₀t : s.filter (fun H => 4 ≤ H.index) = {H₀}) : 8 ≤ H₀.index := by
  by_contra h8; push Not at h8
  have hH₀_ne : H₀ ≠ ⊥ := by
    rintro rfl
    rw [Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at h8
    omega
  obtain ⟨g, hg2, hgH₀⟩ := exists_nontrivial_sq_mem hH₀_ne
  obtain ⟨H, hHs, hH⟩ := exists_not_mem_of_inf_normalCore_eq_bot hs hg2
  by_cases hEq : H = H₀
  · exact hH (hEq ▸ hgH₀)
  · have hlt : H.index < 4 := by
      by_contra hge; push Not at hge
      exact hEq (Finset.mem_singleton.mp (hH₀t ▸ Finset.mem_filter.mpr ⟨hHs, hge⟩))
    exact hH (sq_mem_of_index_lt_four hlt g)

/-- `Multiplicative (ZMod 4 × ZMod 4)` has minimal faithful permutation degree `8`. -/
theorem permutationDegree_zmod_four_prod_four :
    permutationDegree (Multiplicative (ZMod 4 × ZMod 4)) = 8 := by
  classical
  apply le_antisymm
  · calc permutationDegree (Multiplicative (ZMod 4 × ZMod 4))
        = permutationDegree (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) :=
          permutationDegree_congr (MulEquiv.prodMultiplicative _ _)
      _ ≤ permutationDegree (Multiplicative (ZMod 4)) +
          permutationDegree (Multiplicative (ZMod 4)) := permutationDegree_prod_le _ _
      _ ≤ Nat.card (Multiplicative (ZMod 4)) + Nat.card (Multiplicative (ZMod 4)) :=
          Nat.add_le_add (permutationDegree_le_card _) (permutationDegree_le_card _)
      _ = 8 := by simp
  · obtain ⟨s, hs, hsum⟩ :=
      exists_finset_sum_index_eq_permutationDegree (Multiplicative (ZMod 4 × ZMod 4))
    rw [← hsum]
    let t := s.filter (fun H => 4 ≤ H.index)
    by_cases ht2 : 2 ≤ t.card
    · calc 8 = 2 * 4 := rfl
        _ ≤ t.card * 4 := Nat.mul_le_mul_right 4 ht2
        _ = ∑ _ ∈ t, 4 := by simp
        _ ≤ ∑ H ∈ t, H.index := Finset.sum_le_sum fun H hH => (Finset.mem_filter.mp hH).right
        _ ≤ ∑ H ∈ s, H.index := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    · by_cases ht0 : t.card = 0
      · exfalso
        have hne : (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 4))) ^ 2 ≠ 1 := by
          rw [sq, ← ofAdd_add]; decide
        obtain ⟨H, hHs, hH⟩ := exists_not_mem_of_inf_normalCore_eq_bot hs hne
        have hlt : H.index < 4 := by
          by_contra hge; push Not at hge
          have : 0 < t.card := Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr ⟨hHs, hge⟩⟩; omega
        exact hH (sq_mem_of_index_lt_four hlt _)
      · obtain ⟨H₀, hH₀t⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
        have hH₀s : H₀ ∈ s := (Finset.mem_filter.mp (hH₀t ▸ Finset.mem_singleton_self H₀)).left
        exact (eight_le_index_of_filter_singleton hs hH₀t).trans
          (Finset.single_le_sum (f := Subgroup.index) (fun _ _ => Nat.zero_le _) hH₀s)

/-- The generalized quaternion group `QuaternionGroup (2 ^ k)` has transitive permutation degree
`2 ^ (k + 2)`. -/
theorem transitiveDegree_quaternionGroup_two_pow (k : ℕ) :
    transitiveDegree (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) := by
  rw [transitiveDegree_eq_card_of_le_subgroup
      (Subgroup.zpowers_ne_bot.mpr TauCeti.quaternionGroup_a_self_ne_one)
      (fun _ hH => Subgroup.zpowers_le.mpr (TauCeti.quaternionGroup_a_two_pow_mem_of_ne_bot hH)),
    TauCeti.natCard_quaternionGroup_two_pow]

/-- The generalized quaternion group `QuaternionGroup (2 ^ k)` has minimal faithful permutation
degree `2 ^ (k + 2)`. -/
theorem permutationDegree_quaternionGroup_two_pow (k : ℕ) :
    permutationDegree (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) := by
  rw [permutationDegree_eq_card_of_le_subgroup
      (Subgroup.zpowers_ne_bot.mpr TauCeti.quaternionGroup_a_self_ne_one)
      (fun _ hH => Subgroup.zpowers_le.mpr (TauCeti.quaternionGroup_a_two_pow_mem_of_ne_bot hH)),
    TauCeti.natCard_quaternionGroup_two_pow]

/-- The quaternion group `QuaternionGroup 2` (`Q₈`) has transitive permutation degree `8`. -/
theorem transitiveDegree_quaternionGroup_two :
    transitiveDegree (QuaternionGroup 2) = 8 :=
  transitiveDegree_quaternionGroup_two_pow 1

/-- The quaternion group `QuaternionGroup 2` (`Q₈`) has minimal faithful permutation degree `8`. -/
theorem permutationDegree_quaternionGroup_two :
    permutationDegree (QuaternionGroup 2) = 8 :=
  permutationDegree_quaternionGroup_two_pow 1

/-! ### Sharpness examples -/

/-- Necessity of `[Finite G]` in `permutationDegree_eq_zero_iff` and `permutationDegree_pos_iff`. -/
example : Nontrivial (Multiplicative ℤ) ∧ permutationDegree (Multiplicative ℤ) = 0 :=
  ⟨inferInstance, permutationDegree_eq_zero_of_infinite _⟩

/-- Necessity of `[Finite G]` in `permutationDegree_le_of_injective`. -/
example :
    permutationDegree (Multiplicative (ZMod 2) × Multiplicative ℤ) <
      permutationDegree (Multiplicative (ZMod 2)) := by
  rw [permutationDegree_eq_zero_of_infinite, show (2 : ℕ) = 2 ^ 1 from rfl,
    permutationDegree_zmod_prime_pow Nat.prime_two le_rfl]; decide

/-- Necessity of `2 ≤ n` in `permutationDegree_perm_fin` and `1 ≤ n` in
`transitiveDegree_perm_fin`. -/
example :
    permutationDegree (Equiv.Perm (Fin 1)) ≠ 1 ∧ transitiveDegree (Equiv.Perm (Fin 0)) ≠ 0 := by
  rw [permutationDegree_perm_fin_of_le_one le_rfl,
    (transitiveDegree_eq_one_iff _).mpr inferInstance]
  decide

/-- Necessity of `1 ≤ k` in `permutationDegree_zmod_prime_pow`. -/
example : permutationDegree (Multiplicative (ZMod (2 ^ 0))) ≠ 2 ^ 0 := by
  rw [pow_zero, permutationDegree_eq_zero_of_subsingleton]; decide

end Examples

end TauCeti.GroupTheory
