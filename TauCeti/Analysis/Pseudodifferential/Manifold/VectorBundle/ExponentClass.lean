/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.ExponentClass
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import TauCeti.Topology.Circle.AddCircle

/-!
# Exponent classes of pseudodifferential operators between bundles

Let `E` and `F` be smooth complex vector bundles over a manifold `M` modelled on `ℝⁿ`, and write
`Ψ^m(E, F)` for the classical pseudodifferential operators of order `m` from the sections of `E` to
those of `F`. As on functions (`TauCeti.mem_smoothingPseudodifferentialOperators_of_sum_mem`),
operators whose orders are pairwise incongruent modulo `ℤ` are linearly independent modulo the
operators of order `-∞`. This holds because the matrix entries of an operator between bundles in
cut-off frames (`TauCeti.sectionEntry`) are linear in the operator and detect both its order and the
order `-∞`.

So `Ψ^m(E, F) ∩ Ψ^{m'}(E, F) = Ψ^{-∞}(E, F)` when `m - m'` is not an integer. When `M` is nonempty
of positive dimension and the fibres are nonzero, `Ψ^{m'}(E, F) ⊆ Ψ^m(E, F)` holds exactly when
`m' = m - k` for a natural number `k`.

The operators of all real orders are therefore not filtered by `ℝ`, but sorted by the class of the
order in `ℝ/ℤ`. For `c ∈ ℝ/ℤ`, the operators which are classical of some order of class `c` form a
submodule `Ψ^[c](E, F)`. Composition adds the classes, and distinct classes meet in `Ψ^{-∞}(E, F)`.

## Main definitions

* `TauCeti.sectionExponentClassPseudodifferentialOperators`: the operators `Ψ^[c](E, F)` of exponent
  class `c ∈ ℝ/ℤ`.

## Main results

* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_sum_mem`: classical operators between
  bundles of pairwise incongruent orders are independent modulo operators of order `-∞`.
* `sectionClassicalPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators`:
  `Ψ^m ⊓ Ψ^{m'} = Ψ^{-∞}` when `m - m'` is not an integer.
* `TauCeti.exists_nat_eq_sub_of_sectionClassicalPrincipalSymbol_ne_zero`: an operator of order `m'`
  with a nonzero principal symbol has order `m` only if `m' = m - k`, `k ∈ ℕ`.
* `TauCeti.sectionClassicalPseudodifferentialOperators_le_iff`: `Ψ^{m'} ≤ Ψ^m` exactly when
  `m' = m - k`, `k ∈ ℕ`.
* `TauCeti.comp_mem_sectionExponentClassPseudodifferentialOperators`: composition adds exponent
  classes.
* Distinct exponent classes meet in `Ψ^{-∞}`:
`sectionExponentClassPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators`
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_or_of_add_mem_exponentClass`: a sum of
  operators of two distinct exponent classes, neither of order `-∞`, is not classical of any order.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter I, §3.7 (classical
  symbols and operators).
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

section Order

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}

/-- **Classical operators between bundles of incongruent orders are independent modulo order
`-∞`.** Let `P i`, `i ∈ s`, be finitely many classical pseudodifferential operators between bundles
whose orders `m i` are pairwise incongruent modulo `ℤ`. If their sum has order `-∞`, then so does
every `P i`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_sum_mem {ι : Type*} {s : Finset ι}
    {m : ι → ℝ} (hm : (s : Set ι).Pairwise fun i j ↦ ∀ k : ℤ, m i - m j ≠ k)
    {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ i ∈ s, P i ∈ sectionClassicalPseudodifferentialOperators (m i))
    (h : ∑ i ∈ s, P i ∈ sectionSmoothingPseudodifferentialOperators) {i : ι} (hi : i ∈ s) :
    P i ∈ sectionSmoothingPseudodifferentialOperators := by
  simp only [mem_sectionClassicalPseudodifferentialOperators_iff] at hP
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨(hP i hi).1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  refine mem_smoothingPseudodifferentialOperators_of_sum_mem hm
    (P := fun i ↦ sectionEntry t ψ hψ v t' χ hχ ℓ (P i))
    (fun j hj ↦ (hP j hj).2 t ψ hψ v t' χ hχ ℓ) ?_ hi
  rw [← map_sum]
  exact (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 h).2 t ψ hψ v t' χ hχ ℓ

/-- **Incongruent orders only share the operators of order `-∞`.** If `m - m'` is not an integer,
then the operators between bundles which are classical pseudodifferential operators both of order
`m` and of order `m'` are the operators of order `-∞`. -/
theorem
    sectionClassicalPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
    (hm : ∀ k : ℤ, m - m' ≠ k) :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ⊓ sectionClassicalPseudodifferentialOperators m' =
        sectionSmoothingPseudodifferentialOperators := by
  ext P
  simp only [Submodule.mem_inf, mem_sectionClassicalPseudodifferentialOperators_iff,
    mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry,
    ← classicalPseudodifferentialOperators_inf_eq_smoothingPseudodifferentialOperators hm]
  exact ⟨fun h ↦ ⟨h.1.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦
      ⟨h.1.2 t ψ hψ v t' χ hχ ℓ, h.2.2 t ψ hψ v t' χ hχ ℓ⟩⟩,
    fun h ↦ ⟨⟨h.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ (h.2 t ψ hψ v t' χ hχ ℓ).1⟩,
      ⟨h.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ (h.2 t ψ hψ v t' χ hχ ℓ).2⟩⟩⟩

variable {l r : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- For operators between bundles of different exponent classes, a sum belongs to a
prescribed classical order if and only if both summands belong to that order. -/
theorem add_mem_sectionClassicalPseudodifferentialOperators_iff_of_fract_ne
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators l) (hl : Int.fract m ≠ Int.fract l) :
    P + Q ∈ sectionClassicalPseudodifferentialOperators r ↔
      P ∈ sectionClassicalPseudodifferentialOperators r ∧
      Q ∈ sectionClassicalPseudodifferentialOperators r := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ add_mem hp hq⟩
  obtain ⟨hp, hm⟩ := mem_sectionClassicalPseudodifferentialOperators_iff.mp hP
  have hq := (mem_sectionClassicalPseudodifferentialOperators_iff.mp hQ).2
  have hs := (mem_sectionClassicalPseudodifferentialOperators_iff.mp h).2
  have hp' : P ∈ sectionClassicalPseudodifferentialOperators r := by
    refine mem_sectionClassicalPseudodifferentialOperators_iff.mpr
      ⟨hp, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
    have he := hs t ψ hψ v t' χ hχ ℓ
    rw [map_add, add_mem_classicalPseudodifferentialOperators_iff_of_fract_ne
      (hm t ψ hψ v t' χ hχ ℓ) (hq t ψ hψ v t' χ hχ ℓ) hl] at he
    exact he.1
  exact ⟨hp', by simpa using sub_mem h hp'⟩

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **An operator with a nonzero principal symbol only has the orders above its own.** If a
classical pseudodifferential operator between bundles of order `m'` has a nonzero principal symbol
at some covector and also has order `m`, then `m' = m - k` for a natural number `k`. -/
theorem exists_nat_eq_sub_of_sectionClassicalPrincipalSymbol_ne_zero
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hξ : sectionClassicalPrincipalSymbol m' P x ξ ≠ 0) : ∃ k : ℕ, m' = m - k := by
  have hP' : P ∈ sectionClassicalPseudodifferentialOperators m' := by
    by_contra h
    exact hξ (by rw [sectionClassicalPrincipalSymbol_of_notMem h])
  -- Some matrix entry of `P` has a nonzero principal symbol at `ξ`.
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hξ
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hw
  obtain ⟨ψ, hψ, χ, hχ, v, ℓ', h⟩ :=
    exists_sectionEntry_classicalPrincipalSymbol_eq (n := n) (V := V) (W := W) x ℓ w
  exact exists_nat_eq_sub_of_classicalPrincipalSymbol_ne_zero
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 _ ψ hψ v _ χ hχ ℓ')
    (by rwa [← h hP' ξ])

/-- **Comparison of orders.** Over a nonempty manifold of positive dimension and between bundles
with nonzero fibres, every classical pseudodifferential operator of order `m'` has order `m`
exactly when `m' = m - k` for a natural number `k`. -/
theorem sectionClassicalPseudodifferentialOperators_le_iff [NeZero n] [Nonempty M] [Nontrivial V]
    [Nontrivial W] :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m' ≤ sectionClassicalPseudodifferentialOperators m ↔ ∃ k : ℕ, m' = m - k := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ sectionClassicalPseudodifferentialOperators_le k hk⟩
  -- Tensor a scalar operator `A` of order `m'`, with nonzero principal symbol at a point `x`, with
  -- cut-off frames of the bundles at `x`: one of its matrix entries is `A` near `x`.
  have : Nontrivial (CoordinateSpace n) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨A, hA, hAx⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_ne_zero (n := n) m' x
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv
  obtain ⟨ℓ', hℓ'⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw
  obtain ⟨ψ, hψ, hψx⟩ :=
    ContMDiffMap.exists_tsupport_subset_baseSet_trivializationAt_eventually_eq_one
      (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) V E W F x
  have hψE := hψ.trans Set.inter_subset_left
  have hψF := hψ.trans Set.inter_subset_right
  have hQ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 (h <|
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators hA
      (trivializationAt V E x) ψ hψE ℓ ((trivializationAt W F x).cutoffFrameSection ψ hψF w))).2
    (trivializationAt V E x) ψ hψE v (trivializationAt W F x) ψ hψF ℓ'
  rw [sectionEntry_toSpanSingleton_comp_comp_cutoffFrameCoeff] at hQ
  refine exists_nat_eq_sub_of_classicalPrincipalSymbol_ne_zero hQ (x := x) (ξ := ξ) ?_
  rw [classicalPrincipalSymbol_mulLeft_comp
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hA _),
    classicalPrincipalSymbol_comp_mulLeft hA]
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := V) (E := E) x
  have hx' := FiberBundle.mem_baseSet_trivializationAt' (F := W) (E := F) x
  simpa [hψx.self_of_nhds, hx, hx', hℓ, hℓ'] using hAx ξ hξ

end Order

/-! ### Operators of a given exponent class -/

section ExponentClass

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- Classical operators whose orders have the same exponent class have a common order in that
class, the larger of the two. -/
private theorem sectionClassicalPseudodifferentialOperators_le_max {m m' : ℝ}
    (h : (m : UnitAddCircle) = m') :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ≤ sectionClassicalPseudodifferentialOperators (max m m') := by
  obtain ⟨k, hk⟩ := UnitAddCircle.coe_eq_coe_iff.1 h
  rcases le_total m' m with hm | hm
  · rw [max_eq_left hm]
  · have hk0 : k ≤ 0 := by exact_mod_cast hk ▸ sub_nonpos.2 hm
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat hk0
    rw [max_eq_right hm]
    exact sectionClassicalPseudodifferentialOperators_le j (by push_cast at hk; linarith)

/-- The **classical pseudodifferential operators of exponent class `c ∈ ℝ/ℤ`** between the smooth
sections of two bundles: the operators which are classical of some real order `m` with class `c`
modulo `ℤ`. They form a submodule because two orders of the same class differ by an integer, so
the larger of them is an order of both operators. -/
noncomputable def sectionExponentClassPseudodifferentialOperators (c : UnitAddCircle) :
    Submodule ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) where
  carrier := {P | ∃ m : ℝ, (m : UnitAddCircle) = c ∧
    P ∈ sectionClassicalPseudodifferentialOperators m}
  zero_mem' := (QuotientAddGroup.mk_surjective c).imp fun _ h ↦ ⟨h, zero_mem _⟩
  add_mem' := by
    rintro P Q ⟨m, rfl, hP⟩ ⟨m', hm', hQ⟩
    refine ⟨max m m', ?_, add_mem (sectionClassicalPseudodifferentialOperators_le_max hm'.symm hP)
      (max_comm m' m ▸ sectionClassicalPseudodifferentialOperators_le_max hm' hQ)⟩
    rcases max_choice m m' with h | h <;> simp [h, hm']
  smul_mem' := fun z _ ⟨m, hm, hP⟩ ↦ ⟨m, hm, Submodule.smul_mem _ z hP⟩

variable {c c' : UnitAddCircle} {m : ℝ}
  {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

theorem mem_sectionExponentClassPseudodifferentialOperators_iff :
    P ∈ sectionExponentClassPseudodifferentialOperators c ↔
      ∃ m : ℝ, (m : UnitAddCircle) = c ∧ P ∈ sectionClassicalPseudodifferentialOperators m :=
  Iff.rfl

/-- A classical operator of order `m` has the exponent class of `m`. -/
theorem sectionClassicalPseudodifferentialOperators_le_exponentClass (m : ℝ) :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ≤ sectionExponentClassPseudodifferentialOperators m :=
  fun _ hP ↦ ⟨m, rfl, hP⟩

/-- The operators whose exponent class is that of `m` are the operators of the orders `m + k`,
`k ∈ ℕ`. -/
theorem mem_sectionExponentClassPseudodifferentialOperators_coe_iff :
    P ∈ sectionExponentClassPseudodifferentialOperators (m : UnitAddCircle) ↔
      ∃ k : ℕ, P ∈ sectionClassicalPseudodifferentialOperators (m + k) := by
  constructor
  · rintro ⟨m', hm', hP⟩
    obtain ⟨k, hk⟩ := UnitAddCircle.coe_eq_coe_iff.1 hm'
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (Int.self_le_toNat k))
    have hj' : (k.toNat : ℝ) - k = j := by exact_mod_cast hj
    exact ⟨k.toNat, sectionClassicalPseudodifferentialOperators_le j (by linarith) hP⟩
  · rintro ⟨k, hP⟩
    exact ⟨m + k, UnitAddCircle.coe_eq_coe_iff.2 ⟨k, by simp⟩, hP⟩

/-- The operators of exponent class `c` are the union of the operators of the orders of class
`c`. -/
theorem sectionExponentClassPseudodifferentialOperators_eq_iSup (c : UnitAddCircle) :
    sectionExponentClassPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) c = ⨆ (m : ℝ) (_ : (m : UnitAddCircle) = c),
        sectionClassicalPseudodifferentialOperators m := by
  refine le_antisymm (fun P ⟨m, hm, hP⟩ ↦ Submodule.mem_iSup_of_mem m
    (Submodule.mem_iSup_of_mem hm hP)) (iSup₂_le fun m hm ↦ hm ▸
      sectionClassicalPseudodifferentialOperators_le_exponentClass m)

/-- Operators of order `-∞` have every exponent class. -/
theorem sectionSmoothingPseudodifferentialOperators_le_exponentClass (c : UnitAddCircle) :
    sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ sectionExponentClassPseudodifferentialOperators c := by
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    m).trans (sectionClassicalPseudodifferentialOperators_le_exponentClass m)

/-- **The exponent classes are independent modulo order `-∞`.** If a finite sum of operators `P i`
of pairwise distinct exponent classes `c i` has order `-∞`, then so does every `P i`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
    {ι : Type*} {s : Finset ι} {c : ι → UnitAddCircle} (hc : Set.InjOn c s)
    {P : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ i ∈ s, P i ∈ sectionExponentClassPseudodifferentialOperators (c i))
    (h : ∑ i ∈ s, P i ∈ sectionSmoothingPseudodifferentialOperators) {i : ι} (hi : i ∈ s) :
    P i ∈ sectionSmoothingPseudodifferentialOperators := by
  choose! m hm hPm using hP
  refine mem_sectionSmoothingPseudodifferentialOperators_of_sum_mem (m := m)
    (fun i hi j hj hij k hk ↦ hij (hc hi hj ?_)) hPm h hi
  rw [← hm i hi, ← hm j hj]
  exact UnitAddCircle.coe_eq_coe_iff.2 ⟨k, hk⟩

/-- **Distinct exponent classes only share the operators of order `-∞`.** -/
theorem
sectionExponentClassPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
    (hc : c ≠ c') :
    sectionExponentClassPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) c ⊓ sectionExponentClassPseudodifferentialOperators c' =
        sectionSmoothingPseudodifferentialOperators := by
  refine le_antisymm ?_ (le_inf (sectionSmoothingPseudodifferentialOperators_le_exponentClass c)
    (sectionSmoothingPseudodifferentialOperators_le_exponentClass c'))
  rintro P ⟨⟨m, rfl, hP⟩, ⟨m', rfl, hP'⟩⟩
  rw [←
    sectionClassicalPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
      fun k hk ↦ hc (UnitAddCircle.coe_eq_coe_iff.2 ⟨k, hk⟩)]
  exact ⟨hP, hP'⟩

/-- **A sum across two exponent classes is not classical.** If `P` and `Q` have distinct exponent
classes and `P + Q` is a classical operator of some exponent class, then `P` or `Q` has order
`-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_or_of_add_mem_exponentClass
    {d : UnitAddCircle} (hc : c ≠ c')
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c)
    (hQ : Q ∈ sectionExponentClassPseudodifferentialOperators c')
    (h : P + Q ∈ sectionExponentClassPseudodifferentialOperators d) :
    P ∈ sectionSmoothingPseudodifferentialOperators ∨
      Q ∈ sectionSmoothingPseudodifferentialOperators := by
  have hinf :=
sectionExponentClassPseudodifferentialOperators_inf_eq_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V) (E := E) (W := W) (F := F) hc
  by_cases hd : d = c
  · subst hd
    right
    rw [← hinf]
    exact ⟨by simpa using sub_mem h hP, hQ⟩
  · left
    -- In the sum `P + Q - (P + Q) = 0`, the class `c` only occurs in `P`, unless `d = c'`.
    by_cases hd' : d = c'
    · subst hd'
      rw [← hinf]
      exact ⟨hP, by simpa using sub_mem h hQ⟩
    · refine mem_sectionSmoothingPseudodifferentialOperators_of_sum_exponentClass_mem
        (s := Finset.univ) (c := ![c, c', d]) (P := ![P, Q, -(P + Q)]) ?_ ?_ ?_
        (Finset.mem_univ 0)
      · intro i _ j _ hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · intro i _
        fin_cases i
        exacts [hP, hQ, neg_mem h]
      · simp [Fin.sum_univ_succ]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]

/-- **Composition adds exponent classes.** -/
theorem comp_mem_sectionExponentClassPseudodifferentialOperators [FiniteDimensional ℂ W]
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    (hR : R ∈ sectionExponentClassPseudodifferentialOperators c')
    (hP : P ∈ sectionExponentClassPseudodifferentialOperators c) :
    R ∘ₗ P ∈ sectionExponentClassPseudodifferentialOperators (c' + c) := by
  obtain ⟨m', rfl, hR⟩ := hR
  obtain ⟨m, rfl, hP⟩ := hP
  exact ⟨m' + m, AddCircle.coe_add 1 m' m,
    comp_mem_sectionClassicalPseudodifferentialOperators hR hP⟩

end ExponentClass

end TauCeti
