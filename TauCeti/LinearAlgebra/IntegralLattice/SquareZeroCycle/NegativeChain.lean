/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Square-zero cycles from chains of type A

An integral chain in `M` gives a cycle in the sum of the hyperbolic plane and `-M`.
Its saturation index can be detected in the span of the chain.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A family whose Gram matrix is the Cartan matrix of type A. -/
@[expose] def IsAChain (M : IntegralLattice W) {m : ℕ} (β : Fin m → M) : Prop :=
  ∀ i j : Fin m, M.integralForm (β i) (β j) = CartanMatrix.A m i j


private theorem chain_sum_pair {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) (k : Fin m) : M.integralForm (β k) (∑ l : Fin m, β l) =
      2 - (if k.val + 1 < m then 1 else 0) - (if 0 < k.val then 1 else 0) := by
  rw [map_sum]; simp_rw [hβ k, CartanMatrix.A, Matrix.of_apply]
  have hsplit (l : Fin m) :
      (if k = l then (2 : ℤ) else if k.val + 1 = l.val ∨ l.val + 1 = k.val then -1 else 0) =
        (if k = l then 2 else 0) + (if k.val + 1 = l.val then -1 else 0) +
          (if l.val + 1 = k.val then -1 else 0) := by
    by_cases h1 : k = l <;> by_cases h2 : k.val + 1 = l.val <;>
      by_cases h3 : l.val + 1 = k.val <;> simp [h1, h2, h3] <;> omega
  have hsingle (p : Fin m → Prop) [DecidablePred p] (c : Prop) [Decidable c]
      (f : c → Fin m) (hf : ∀ h l, p l ↔ l = f h) (hno : ¬c → ∀ l, ¬p l) :
      ∑ l : Fin m, (if p l then (-1 : ℤ) else 0) = if c then -1 else 0 := by
    split_ifs with h
    · simp_rw [hf h]; simp
    · exact Finset.sum_eq_zero fun l _ ↦ by simp [hno h l]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [show ∑ l : Fin m, (if k = l then (2 : ℤ) else 0) = 2 by simp,
    hsingle _ (k.val + 1 < m) (fun h ↦ ⟨k.val + 1, h⟩) (fun _ _ ↦ by simp [Fin.ext_iff, eq_comm])
      (fun h l ↦ by have := l.isLt; omega),
    hsingle _ (0 < k.val) (fun h ↦ ⟨k.val - 1, by have := k.isLt; omega⟩)
      (fun h l ↦ by simp [Fin.ext_iff]; omega) (fun h l ↦ by omega)]
  split_ifs <;> ring

private theorem chain_sum_self {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) :
    M.integralForm (∑ k : Fin m, β k) (∑ k : Fin m, β k) = if m = 0 then 0 else 2 := by
  rw [map_sum]
  simp_rw [show ∀ k : Fin m, M.integralForm (∑ l, β l) (β k) = M.integralForm (β k) (∑ l, β l) from
    fun _ ↦ M.isSymm_integralForm.eq _ _, chain_sum_pair hβ, Finset.sum_sub_distrib]
  by_cases hm : m = 0
  · subst hm; simp
  · have hcnt (p : Fin m → Prop) [DecidablePred p] (k₀ : Fin m) (hp : ∀ k, p k ↔ k ≠ k₀) :
        ∑ k : Fin m, (if p k then (1 : ℤ) else 0) = (m : ℤ) - 1 := by
      simp_rw [show ∀ k, (if p k then (1 : ℤ) else 0) = if k = k₀ then 0 else 1 from
        fun k ↦ by by_cases h : k = k₀ <;> simp [hp, h]]
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]; omega
    rw [hcnt _ ⟨m - 1, by omega⟩ fun k ↦ by have := k.isLt; simp [Fin.ext_iff]; omega,
      hcnt _ ⟨0, by omega⟩ fun k ↦ by simp [Fin.ext_iff]; omega]
    simp only [hm, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
private noncomputable def negChainComp (M : IntegralLattice W) (n : ℕ)
    (β : Fin (n - 1) → M) (i : ZMod n) : hyperbolicPlane.orthogonalSum (-M) :=
  if h : i.val < n - 1 then orthogonalSumInr hyperbolicPlane (-M) (β ⟨i.val, h⟩)
  else orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) +
    orthogonalSumInr hyperbolicPlane (-M) (-(∑ k : Fin (n - 1), β k))

private theorem negChainComp_integralForm_lt_last {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) {i j : ZMod n} (hi : i.val < n - 1) :
    (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i) (negChainComp M n β j)
      = -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) := by
  have hn : 1 ≤ n := NeZero.pos n; have := i.val_lt; have := j.val_lt
  have hsucc (a b : ZMod n) (ha : a.val < n - 1) : b = a + 1 ↔ b.val = a.val + 1 := by
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_add, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : a.val + 1 < n)]
  by_cases hj : j.val < n - 1
  · simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, orthogonalSumFst_inr,
      orthogonalSumSnd_inr, map_zero, zero_add, integralForm_neg_apply, hβ ⟨i.val, hi⟩ ⟨j.val, hj⟩,
      CartanMatrix.A, Matrix.of_apply,
      show (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j by
        rw [Fin.ext_iff, (ZMod.val_injective n).eq_iff],
      hsucc i j hi, show j = i - 1 ↔ i.val = j.val + 1 by
        rw [eq_sub_iff_add_eq, eq_comm]; exact hsucc j i hj]
    by_cases h1 : i = j <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> omega
  · have hmod : (n - 1 + 1 % n) % n = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.sub_add_cancel hn, Nat.mod_self]
    simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, map_add,
      orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl, orthogonalSumSnd_inr,
      add_zero, zero_add, map_zero, LinearMap.zero_apply, map_neg, integralForm_neg_apply, neg_neg,
      chain_sum_pair hβ, show i ≠ j from fun h ↦ by subst h; omega, ↓reduceIte,
      show j = i + 1 ↔ i.val + 1 = n - 1 by rw [hsucc i j hi, show j.val = n - 1 by omega, eq_comm],
      show j = i - 1 ↔ i.val = 0 by
        rw [eq_sub_iff_add_eq, ← (ZMod.val_injective n).eq_iff, ZMod.val_add,
          show j.val = n - 1 by omega, ZMod.val_one_eq_one_mod, hmod, eq_comm]]
    split_ifs <;> omega

private theorem negChainComp_integralForm {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (i j : ZMod n) :
    (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i) (negChainComp M n β j)
      = -2 * (if i = j then 1 else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) := by
  by_cases hi : i.val < n - 1
  · exact negChainComp_integralForm_lt_last hβ hi
  · by_cases hj : j.val < n - 1
    · rw [(hyperbolicPlane.orthogonalSum (-M)).isSymm_integralForm.eq,
        negChainComp_integralForm_lt_last hβ hj]
      simp only [show (j = i) ↔ (i = j) from eq_comm,
        show (i = j + 1) ↔ (j = i - 1) by rw [eq_sub_iff_add_eq, eq_comm],
        show (i = j - 1) ↔ (j = i + 1) by rw [eq_sub_iff_add_eq, eq_comm]]; ring
    · have := i.val_lt; have := j.val_lt
      have heq : i = j := ZMod.val_injective n (by omega); subst heq
      have h00 : hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0) (hyperbolicPlaneBasis 0) =
          0 := by rw [integralForm_hyperbolicPlaneBasis_apply]; decide
      rw [show (hyperbolicPlane.orthogonalSum (-M)).integralForm (negChainComp M n β i)
          (negChainComp M n β i) = if n - 1 = 0 then 0 else -2 by
        simp only [negChainComp, hi, ↓reduceDIte, integralForm_orthogonalSum, map_add,
          LinearMap.add_apply, orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl,
          orthogonalSumSnd_inr, zero_add, map_neg, LinearMap.neg_apply,
          integralForm_neg_apply, h00, chain_sum_self hβ]; split_ifs <;> norm_num]
      by_cases h1 : n = 1
      · subst h1; have hp : i = i + 1 := Subsingleton.elim _ _
        have hm : i = i - 1 := Subsingleton.elim _ _
        simp only [Nat.sub_self, ↓reduceIte, ← hp, ← hm]; norm_num
      · have hne1 : (1 : ZMod n) ≠ 0 := fun h ↦ by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
        simp [show n - 1 ≠ 0 by omega,
          show i ≠ i + 1 from fun h ↦ hne1 (by simpa using congrArg (· - i) h.symm),
          show i ≠ i - 1 from fun h ↦ hne1 (by simpa using congrArg (i - ·) h.symm)]

private theorem negChainComp_isPrimitive_sum (M : IntegralLattice W) (n : ℕ) [NeZero n]
    (β : Fin (n - 1) → M) : IsPrimitive (∑ i : ZMod n, negChainComp M n β i) := by
  have hn : 1 ≤ n := NeZero.pos n; have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hsum : ∑ i : ZMod n, negChainComp M n β i =
      orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) := by
    rw [← (ZMod.finEquiv n).toEquiv.sum_comp]
    change ∑ i : Fin n, negChainComp M n β (ZMod.finEquiv n i) = _
    rw [(Equiv.sum_comp (finCongr hcast.symm) _).symm]
    change ∑ k : Fin ((n - 1) + 1),
      negChainComp M n β (ZMod.finEquiv n (Fin.cast hcast.symm k)) = _
    rw [Fin.sum_univ_castSucc, show ∑ k : Fin (n - 1),
        negChainComp M n β (ZMod.finEquiv n (Fin.cast hcast.symm k.castSucc)) =
        orthogonalSumInr hyperbolicPlane (-M) (∑ k : Fin (n - 1), β k) by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv : (ZMod.finEquiv n (Fin.cast hcast.symm k.castSucc)).val = k.val := by
        simpa using ZMod.val_natCast_of_lt (a := k.val) (n := n) (by have := k.isLt; omega)
      simp only [negChainComp, hv, k.isLt, ↓reduceDIte]]
    have hlast : (ZMod.finEquiv n (Fin.cast hcast.symm (Fin.last (n - 1)))).val = n - 1 := by
      simp
    simp only [negChainComp, hlast, lt_self_iff_false, ↓reduceDIte, map_neg]; abel
  rw [hsum]; exact isPrimitive_def.mpr
    ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane (-M)), by
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]⟩

/-- Complete the negative chain by subtracting its sum from a primitive isotropic vector. -/
noncomputable def ofNegativeChain {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) :
    SquareZeroCycle (hyperbolicPlane.orthogonalSum (-M)) n :=
  ⟨negChainComp M n β, negChainComp_integralForm hβ, negChainComp_isPrimitive_sum M n β⟩

private theorem mem_spanSubmodule_ofNegativeChain_mp {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β)
    {x : hyperbolicPlane.orthogonalSum (-M)} (hx : x ∈ (ofNegativeChain hβ).spanSubmodule) :
    (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0 ∧
      (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
        (Submodule.span ℤ (Set.range β)).map M.carrier.subtype := by
  refine Submodule.span_induction
    (p := fun a _ ↦ (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) a) = 0 ∧
      (orthogonalSumSnd hyperbolicPlane (-M) a : W) ∈
        (Submodule.span ℤ (Set.range β)).map M.carrier.subtype) ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ ha hb ↦ ⟨by rw [map_add, map_add, ha.1, hb.1, add_zero],
      by rw [map_add, Submodule.coe_add]; exact add_mem ha.2 hb.2⟩)
    (fun r _ _ ha ↦ ⟨by rw [map_zsmul, map_zsmul, ha.1, smul_zero],
      by rw [map_zsmul, Submodule.coe_smul]; exact Submodule.smul_mem _ r ha.2⟩)
    (spanSubmodule_def (ofNegativeChain hβ) ▸ hx)
  rintro _ ⟨i, rfl⟩; dsimp only [ofNegativeChain, negChainComp]
  by_cases hi : i.val < n - 1
  · simp only [hi, ↓reduceDIte, orthogonalSumFst_inr, map_zero, orthogonalSumSnd_inr, true_and]
    exact ⟨β ⟨i.val, hi⟩, Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩, rfl⟩
  · simp only [hi, ↓reduceDIte, map_add, orthogonalSumFst_inl, orthogonalSumFst_inr,
      orthogonalSumSnd_inl, orthogonalSumSnd_inr, add_zero, zero_add, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), true_and]
    exact ⟨-(∑ k, β k), neg_mem (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩), rfl⟩

private theorem mem_spanSubmodule_ofNegativeChain_mpr {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) {x : hyperbolicPlane.orthogonalSum (-M)}
    (h1 : (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0)
    (h2 : (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
      (Submodule.span ℤ (Set.range β)).map M.carrier.subtype) :
    x ∈ (ofNegativeChain hβ).spanSubmodule := by
  have hn : 1 ≤ n := NeZero.pos n; let last : ZMod n := (n - 1 : ℕ)
  have hlast : last.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
  let c0 := (hyperbolicPlaneBasis.coord 0) (orthogonalSumFst hyperbolicPlane (-M) x)
  have hfst : orthogonalSumFst hyperbolicPlane (-M) x = c0 • hyperbolicPlaneBasis 0 := by
    have h := hyperbolicPlaneBasis.sum_repr (orthogonalSumFst hyperbolicPlane (-M) x)
    rw [Fin.sum_univ_two, show hyperbolicPlaneBasis.repr (orthogonalSumFst _ _ x) 1 = 0 by
      simpa [Module.Basis.coord_apply] using h1, zero_smul, add_zero] at h
    simpa [c0, Module.Basis.coord_apply] using h.symm
  obtain ⟨y, hy, hyx⟩ := h2; obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
  have hx_eq : x = c0 • (ofNegativeChain hβ).comp last +
      ∑ k : Fin (n - 1), (b k + c0) • (ofNegativeChain hβ).comp (k.val : ZMod n) := by
    apply (orthogonalSumCarrierEquiv hyperbolicPlane (-M)).injective
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [← orthogonalSumFst_apply hyperbolicPlane (-M) x,
        ← orthogonalSumFst_apply hyperbolicPlane (-M)]
      simp only [map_add, map_zsmul, map_sum, ofNegativeChain, negChainComp, hlast,
        lt_self_iff_false, ↓reduceDIte, orthogonalSumFst_inl, orthogonalSumFst_inr, add_zero, hfst]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        simp [ZMod.val_natCast_of_lt (by omega : k.val < n), k.isLt], add_zero]
    · rw [← orthogonalSumSnd_apply hyperbolicPlane (-M) x,
        ← orthogonalSumSnd_apply hyperbolicPlane (-M)]
      have hcomp (k : Fin (n - 1)) : (orthogonalSumSnd hyperbolicPlane (-M)
          ((ofNegativeChain hβ).comp (k.val : ZMod n)) : W) = (β k : W) := by
        simp [ofNegativeChain, negChainComp, ZMod.val_natCast_of_lt (by omega : k.val < n), k.isLt]
      have hbW : ∑ k : Fin (n - 1), b k • (β k : W) =
          (orthogonalSumSnd hyperbolicPlane (-M) x : W) := by
        have := congrArg Subtype.val hb
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this; exact this.trans hyx
      simp only [map_add, map_zsmul, map_sum, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_sum]; simp_rw [hcomp]
      rw [show (ofNegativeChain hβ).comp last =
        orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) +
          orthogonalSumInr hyperbolicPlane (-M) (-(∑ k : Fin (n - 1), β k)) by
          simp only [ofNegativeChain, negChainComp, hlast, lt_self_iff_false, ↓reduceDIte]]
      simp only [map_add, orthogonalSumSnd_inl, orthogonalSumSnd_inr, zero_add, Submodule.coe_neg,
        Submodule.coe_sum, smul_neg, ← hbW]
      simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; abel
  exact hx_eq ▸ add_mem (Submodule.smul_mem _ _ (comp_mem_spanSubmodule _ _))
    (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (comp_mem_spanSubmodule _ _))


/-- The cycle span consists of vectors with vanishing second hyperbolic coordinate and
lattice projection in the span of the given chain. -/
theorem mem_spanSubmodule_ofNegativeChain_iff {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (x : hyperbolicPlane.orthogonalSum (-M)) :
    x ∈ (ofNegativeChain hβ).spanSubmodule ↔
      (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0 ∧
        (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
          (Submodule.span ℤ (Set.range β)).map M.carrier.subtype :=
  ⟨mem_spanSubmodule_ofNegativeChain_mp hβ,
    fun h ↦ mem_spanSubmodule_ofNegativeChain_mpr hβ h.1 h.2⟩

theorem saturationIndex_ofNegativeChain_eq_one {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β)
    (hsat : ∀ (k : ℤ) (y : M), k ≠ 0 → k • y ∈ Submodule.span ℤ (Set.range β) →
      y ∈ Submodule.span ℤ (Set.range β)) : (ofNegativeChain hβ).saturationIndex = 1 := by
  let C := ofNegativeChain hβ
  have heq : C.saturationSubmodule = C.spanSubmodule := le_antisymm (fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x).mp hx
    obtain ⟨h1, z, hz, hzy⟩ := mem_spanSubmodule_ofNegativeChain_mp hβ hkx
    refine mem_spanSubmodule_ofNegativeChain_mpr hβ
      ((mul_eq_zero.mp (by simpa [map_zsmul, zsmul_eq_mul] using h1)).resolve_left hk) ?_
    let y : M := ⟨(orthogonalSumSnd hyperbolicPlane (-M) x : W),
      (orthogonalSumSnd hyperbolicPlane (-M) x).property⟩
    have hky : k • y = z := Subtype.ext (by
      have := hzy.symm; simp only [map_zsmul, Submodule.coe_smul] at this; exact this)
    exact ⟨y, hsat k y hk (hky ▸ hz), rfl⟩) C.spanSubmodule_le_saturationSubmodule
  rw [C.saturationIndex_eq_relIndex, heq, AddSubgroup.relIndex_self]

theorem saturationIndex_ofNegativeChain_eq_two {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (hn : n < 9) {y : M}
    (hy : y ∉ Submodule.span ℤ (Set.range β)) (h2y : (2 : ℤ) • y ∈ Submodule.span ℤ (Set.range β)) :
    (ofNegativeChain hβ).saturationIndex = 2 := by
  let C := ofNegativeChain hβ
  have hne1 : C.saturationIndex ≠ 1 := fun h1 ↦ by
    let x := orthogonalSumInr hyperbolicPlane (-M) y
    have hxsat : x ∈ C.saturationSubmodule := (C.mem_saturationSubmodule_iff x).mpr
      ⟨2, by decide, mem_spanSubmodule_ofNegativeChain_mpr hβ (by simp [x])
        ⟨(2 : ℤ) • y, h2y, by simp [x]⟩⟩
    obtain ⟨_, z, hz, hzy⟩ := mem_spanSubmodule_ofNegativeChain_mp hβ
      (AddSubgroup.relIndex_eq_one.mp (C.saturationIndex_eq_relIndex.symm.trans h1) hxsat)
    exact hy ((Subtype.ext (by simpa [x] using hzy : (z : W) = (y : W))) ▸ hz)
  have hle : C.saturationIndex ^ 2 ≤ n := Nat.le_of_dvd (NeZero.pos n) C.saturationIndex_sq_dvd
  have hpos := C.saturationIndex_pos; dsimp only [C] at hne1 hle hpos
  have : (ofNegativeChain hβ).saturationIndex ≤ 2 := by nlinarith
  omega

end TauCeti.IntegralLattice.SquareZeroCycle
