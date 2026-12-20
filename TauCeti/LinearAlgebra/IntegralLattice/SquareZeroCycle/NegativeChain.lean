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
import TauCeti.LinearAlgebra.Matrix.Cartan.Chain
import TauCeti.LinearAlgebra.Matrix.NormTwoShell.TypeA
import TauCeti.Data.ZMod.Basic
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Square-zero cycles from chains of type A

An integral chain in `M` gives a cycle in the sum of the hyperbolic plane and `-M`.
Its saturation index can be detected in the span of the chain.
-/

public section

open Matrix Module Submodule TensorProduct

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A family whose Gram matrix is the Cartan matrix of type A. -/
def IsAChain (M : IntegralLattice W) {m : ℕ} (β : Fin m → M) : Prop :=
  ∀ i j : Fin m, M.integralForm (β i) (β j) = CartanMatrix.A m i j

/-- A family is a type-A chain exactly when its pairings are the type-A Cartan entries. -/
theorem isAChain_iff {M : IntegralLattice W} {m : ℕ} {β : Fin m → M} :
    IsAChain M β ↔ ∀ i j : Fin m, M.integralForm (β i) (β j) = CartanMatrix.A m i j :=
  Iff.rfl

private theorem chain_sum_pair {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) (k : Fin m) : M.integralForm (β k) (∑ l : Fin m, β l) =
      2 - (if k.val + 1 < m then 1 else 0) - (if 0 < k.val then 1 else 0) := by
  rw [map_sum]
  simp_rw [isAChain_iff.mp hβ k, ← TauCeti.chainEntry_eq_cartanMatrix_A]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ TauCeti.chainEntry k.val j)]
  have hs := TauCeti.sum_range_chainEntry_mul k.isLt (fun _ ↦ (1 : ℤ))
  simp only [mul_one, Int.cast_id] at hs
  rw [hs]
  split_ifs <;> omega

private theorem chain_sum_self {M : IntegralLattice W} {m : ℕ} {β : Fin m → M}
    (hβ : IsAChain M β) :
    M.integralForm (∑ k : Fin m, β k) (∑ k : Fin m, β k) = if m = 0 then 0 else 2 := by
  by_cases hm : m = 0
  · subst m
    simp
  · have hroot : TauCeti.typeAPairRoot m 0 (Fin.last m) = fun _ ↦ 1 := by
      funext k
      simp [TauCeti.typeAPairRoot_apply, not_le.mpr k.castSucc_lt_last]
    have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ hm (congrArg Fin.val h).symm
    have h := TauCeti.typeAPairRoot_dotProduct_cartanMatrix_A_mulVec m 0 (Fin.last m) 0 (Fin.last m)
    rw [hroot] at h
    simp only [dotProduct, mulVec, mul_one, one_mul, hne, Ne.symm hne,
      ↓reduceIte] at h
    rw [map_sum]
    simp_rw [LinearMap.BilinForm.sum_left, isAChain_iff.mp hβ]
    rw [Finset.sum_comm]
    simpa [hm] using h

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
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_add_one_of_lt (by omega)]
  by_cases hj : j.val < n - 1
  · simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, orthogonalSumFst_inr,
      orthogonalSumSnd_inr, map_zero, zero_add, integralForm_neg_apply,
      isAChain_iff.mp hβ ⟨i.val, hi⟩ ⟨j.val, hj⟩,
      CartanMatrix.A, Matrix.of_apply,
      show (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j by
        rw [Fin.ext_iff, (ZMod.val_injective n).eq_iff],
      hsucc i j hi, show j = i - 1 ↔ i.val = j.val + 1 by
        rw [eq_sub_iff_add_eq, eq_comm]; exact hsucc j i hj]
    by_cases h1 : i = j <;> simp only [h1, ↓reduceIte] <;> split_ifs <;> omega
  · have hlast : j = (n - 1 : ℕ) := ZMod.val_injective n (by
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega)
    have hwrap : j + 1 = 0 := hlast ▸ ZMod.natCast_sub_one_add_one (NeZero.pos n)
    simp only [negChainComp, hi, hj, ↓reduceDIte, integralForm_orthogonalSum, map_add,
      orthogonalSumFst_inl, orthogonalSumFst_inr, orthogonalSumSnd_inl, orthogonalSumSnd_inr,
      add_zero, zero_add, map_zero, LinearMap.zero_apply, map_neg, integralForm_neg_apply, neg_neg,
      chain_sum_pair hβ, show i ≠ j from fun h ↦ by subst h; omega, ↓reduceIte,
      show j = i + 1 ↔ i.val + 1 = n - 1 by rw [hsucc i j hi, show j.val = n - 1 by omega, eq_comm],
      show j = i - 1 ↔ i.val = 0 by
        rw [eq_sub_iff_add_eq, hwrap, eq_comm, ← (ZMod.val_injective n).eq_iff, ZMod.val_zero]]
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
      · have hne1 : (1 : ZMod n) ≠ 0 := ZMod.one_eq_zero_iff.not.mpr h1
        simp [show n - 1 ≠ 0 by omega,
          show i ≠ i + 1 from fun h ↦ hne1 (by simpa using congrArg (· - i) h.symm),
          show i ≠ i - 1 from fun h ↦ hne1 (by simpa using congrArg (i - ·) h.symm)]

private theorem sum_negChainComp (M : IntegralLattice W) (n : ℕ) [NeZero n]
    (β : Fin (n - 1) → M) :
    ∑ i : ZMod n, negChainComp M n β i =
      orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) := by
  have hn : 1 ≤ n := NeZero.pos n
  have hcast : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp]
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  rw [(Equiv.sum_comp (finCongr hcast.symm) _).symm]
  simp only [finCongr_apply]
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

private theorem negChainComp_isPrimitive_sum (M : IntegralLattice W) (n : ℕ) [NeZero n]
    (β : Fin (n - 1) → M) : IsPrimitive (∑ i : ZMod n, negChainComp M n β i) := by
  rw [sum_negChainComp]
  exact isPrimitive_def.mpr
    ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane (-M)), by
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]⟩

/-- Complete the negative chain by subtracting its sum from a primitive isotropic vector. -/
noncomputable def ofNegativeChain {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) :
    SquareZeroCycle (hyperbolicPlane.orthogonalSum (-M)) n :=
  ⟨negChainComp M n β, negChainComp_integralForm hβ, negChainComp_isPrimitive_sum M n β⟩

/-- The components indexed by the chain are its images in the negative summand. -/
@[simp]
theorem ofNegativeChain_comp_natCast {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) (k : Fin (n - 1)) :
    (ofNegativeChain hβ).comp (k.val : ZMod n) = orthogonalSumInr hyperbolicPlane (-M) (β k) := by
  have hk := k.isLt
  simp [ofNegativeChain, negChainComp, ZMod.val_natCast_of_lt (by omega : k.val < n), hk]

/-- The closing component is the first hyperbolic basis vector minus the sum of the chain. -/
@[simp]
theorem ofNegativeChain_comp_last {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) :
    (ofNegativeChain hβ).comp (↑(n - 1) : ZMod n) =
      orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) +
        orthogonalSumInr hyperbolicPlane (-M) (-(∑ k, β k)) := by
  have hn := NeZero.pos n
  simp [ofNegativeChain, negChainComp, ZMod.val_natCast_of_lt (by omega : n - 1 < n)]

/-- The null class of the completed chain is the first hyperbolic basis vector. -/
@[simp]
theorem ofNegativeChain_nullClass {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) :
    (ofNegativeChain hβ).nullClass =
      orthogonalSumInl hyperbolicPlane (-M) (hyperbolicPlaneBasis 0) := by
  simpa only [nullClass_def, ofNegativeChain] using sum_negChainComp M n β

private theorem mem_spanSubmodule_ofNegativeChain_mp {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β)
    {x : hyperbolicPlane.orthogonalSum (-M)} (hx : x ∈ (ofNegativeChain hβ).spanSubmodule) :
    (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0 ∧
      (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
        (Submodule.span ℤ (Set.range β)).map M.carrier.subtype := by
  let f := (hyperbolicPlaneBasis.coord 1).comp (orthogonalSumFst hyperbolicPlane (-M))
  let g := (-M).carrier.subtype.comp (orthogonalSumSnd hyperbolicPlane (-M))
  let S := (Submodule.span ℤ (Set.range β)).map M.carrier.subtype
  suffices (ofNegativeChain hβ).spanSubmodule ≤ LinearMap.ker f ⊓ S.comap g from this hx
  apply (ofNegativeChain hβ).spanSubmodule_le_iff.mpr
  intro i
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_comap]
  by_cases hi : i.val < n - 1
  · rw [← ZMod.natCast_zmod_val i, ofNegativeChain_comp_natCast hβ ⟨i.val, hi⟩]
    exact ⟨by simp [f], ⟨β ⟨i.val, hi⟩, Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩,
      by simp [g]⟩⟩
  · have hv := i.val_lt
    rw [← ZMod.natCast_zmod_val i, show i.val = n - 1 by omega, ofNegativeChain_comp_last]
    exact ⟨by simp only [f, LinearMap.comp_apply, map_add, orthogonalSumFst_inl,
        orthogonalSumFst_inr, Module.Basis.coord_apply, Module.Basis.repr_self, map_zero,
        add_zero,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)],
      ⟨-(∑ k, β k), neg_mem (Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩),
        by simp only [g, LinearMap.comp_apply, map_add, orthogonalSumSnd_inl,
          orthogonalSumSnd_inr, Submodule.subtype_apply, Submodule.coe_zero, zero_add]⟩⟩

private theorem mem_spanSubmodule_ofNegativeChain_mpr {M : IntegralLattice W} {n : ℕ} [NeZero n]
    {β : Fin (n - 1) → M} (hβ : IsAChain M β) {x : hyperbolicPlane.orthogonalSum (-M)}
    (h1 : (hyperbolicPlaneBasis.coord 1) (orthogonalSumFst hyperbolicPlane (-M) x) = 0)
    (h2 : (orthogonalSumSnd hyperbolicPlane (-M) x : W) ∈
      (Submodule.span ℤ (Set.range β)).map M.carrier.subtype) :
    x ∈ (ofNegativeChain hβ).spanSubmodule := by
  let C := ofNegativeChain hβ
  let c0 := (hyperbolicPlaneBasis.coord 0) (orthogonalSumFst hyperbolicPlane (-M) x)
  have hfst : orthogonalSumFst hyperbolicPlane (-M) x = c0 • hyperbolicPlaneBasis 0 := by
    have h := hyperbolicPlaneBasis.sum_repr (orthogonalSumFst hyperbolicPlane (-M) x)
    rw [Fin.sum_univ_two, show hyperbolicPlaneBasis.repr (orthogonalSumFst _ _ x) 1 = 0 by
      simpa [Module.Basis.coord_apply] using h1, zero_smul, add_zero] at h
    simpa [c0, Module.Basis.coord_apply] using h.symm
  have hinl : orthogonalSumInl hyperbolicPlane (-M) (orthogonalSumFst hyperbolicPlane (-M) x) ∈
      C.spanSubmodule := by
    rw [hfst, map_smul, ← ofNegativeChain_nullClass hβ]
    exact Submodule.smul_mem _ _ C.nullClass_mem_spanSubmodule
  obtain ⟨y, hy, hyx⟩ := h2
  have hmap : (Submodule.span ℤ (Set.range β)).map (orthogonalSumInr hyperbolicPlane (-M)) ≤
      C.spanSubmodule := by
    rw [Submodule.map_span_le]
    rintro _ ⟨k, rfl⟩
    rw [← ofNegativeChain_comp_natCast hβ k]
    exact C.comp_mem_spanSubmodule _
  have hinr : orthogonalSumInr hyperbolicPlane (-M) (orthogonalSumSnd hyperbolicPlane (-M) x) ∈
      C.spanSubmodule := hmap ⟨y, hy, congrArg (orthogonalSumInr hyperbolicPlane (-M))
        (Subtype.ext hyx)⟩
  rw [← orthogonalSumInl_fst_add_inr_snd_eq hyperbolicPlane (-M) x]
  exact add_mem hinl hinr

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

/-- Completing a chain with saturated span gives a cycle of saturation index one. -/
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

/-- For `n < 9`, a vector outside the chain span whose double belongs to it gives index two. -/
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
