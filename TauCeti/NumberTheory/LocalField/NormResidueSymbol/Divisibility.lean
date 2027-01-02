/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.MaxDivisible
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Kernel
import TauCeti.RingTheory.MilnorK.UniqueDivisibility

/-!
# Unique divisibility of the norm-residue kernel away from the residue characteristic

Let `K` be a nonarchimedean local field with residue field `𝓀[K]` of cardinality `q`, and let `U(K)`
be the kernel of the full norm-residue map `h_K : K₂(K) → μ(K)`. This file proves that `U(K)` is
**uniquely `m`-divisible** for every natural number `m` that is invertible in `𝓀[K]`
(`TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`). Since `h_K` is split surjective, it
follows that `h_K` identifies the `m`-torsion of `K₂(K)` with that of `μ(K)`.

The group `U(K)` is divisible by every nonzero integer
(`TauCeti.SymbolGroup.isDivisible_normResidueKernel`), so the point is that it has no `m`-torsion.
For this the proof compares `U(K)` with the tame kernel, the kernel of the tame boundary
`∂ : K₂(K) → 𝓀[K]ˣ`, which is uniquely `m`-divisible
(`TauCeti.SymbolGroup.bijective_nsmul_tameKernel`) and contains `U(K)`
(`TauCeti.SymbolGroup.normResidueKernel_le_tameKernel`).

In degrees `n ≥ 3` the whole group `K_nᴹ(K)` is uniquely `m`-divisible
(`TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField`).

## Main results

* `TauCeti.SymbolGroup.eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero` and
  `TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`: `U(K)` has no `m`-torsion, and hence is
  uniquely `m`-divisible.
* `TauCeti.SymbolGroup.normResidueHom_eq_zero_iff_of_nsmul_eq_zero`: a class of `K₂(K)` killed by
  `m` is zero exactly when `h_K` is trivial on it.
* `TauCeti.SymbolGroup.bijOn_normResidueHom_nsmul_eq_zero`: the full norm-residue map identifies the
  `m`-torsion of `K₂(K)` with the `m`-torsion of `μ(K)`.
* `TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField`: `K_nᴹ(K)` is uniquely
  `m`-divisible for `n ≥ 3`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4 (Moore), whose
  statement includes the unique divisibility of `U(K)`.
-/

public section

open ValuativeRel

namespace TauCeti

section Setup

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace MilnorK

/-- For a nonarchimedean local field `K` and `m` invertible in its residue field, multiplication by
`m` is bijective on `K_nᴹ(K)` for `n ≥ 3`. -/
theorem bijective_nsmul_degree_of_isNonarchimedeanLocalField {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) : Function.Bijective fun x : degree K n ↦ m • x :=
  (valuation K).bijective_nsmul_degree_of_three_le hm hn

end MilnorK

end Setup

namespace SymbolGroup

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The norm-residue kernel has no `m`-torsion** for `m` invertible in the residue field. -/
theorem eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hx : x ∈ normResidueKernel K) (hmx : m • x = 0) : x = 0 :=
  eq_zero_of_mem_tameKernel_of_nsmul_eq_zero hm (normResidueKernel_le_tameKernel K hx) hmx

variable (K) in
/-- **The norm-residue kernel is uniquely divisible away from the residue characteristic**: if `m`
is invertible in the residue field of `K`, multiplication by `m` is bijective on `U(K)`. -/
theorem bijective_nsmul_normResidueKernel {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Function.Bijective fun x : normResidueKernel K ↦ m • x := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  refine ⟨fun x y hxy ↦ sub_eq_zero.1 (Subtype.ext ?_),
    AddSubgroup.isDivisible_iff_surjective_nsmul.1 (isDivisible_normResidueKernel K) m hm0⟩
  refine eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm (x - y).property ?_
  exact congrArg Subtype.val ((smul_sub m x y).trans (sub_eq_zero.2 hxy))

/-- **The full norm-residue map detects torsion prime to the residue characteristic**: if `m` is
invertible in the residue field and kills `x ∈ K₂(K)`, then `x = 0` exactly when its image in `μ(K)`
is trivial. -/
theorem normResidueHom_eq_zero_iff_of_nsmul_eq_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hmx : m • x = 0) :
    normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm (mem_normResidueKernel_iff.2 hx)
    hmx, fun hx ↦ by rw [hx, map_zero]⟩

variable (K) in
/-- For `m` invertible in the residue field, the full norm-residue map `K₂(K) → μ(K)` identifies the
`m`-torsion of `K₂(K)` with the `m`-torsion of `μ(K)`. -/
theorem bijOn_normResidueHom_nsmul_eq_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Set.BijOn (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))) {x | m • x = 0}
      {η | m • η = 0} := by
  refine ⟨fun x (hx : m • x = 0) ↦ ?_, fun x (hx : m • x = 0) y (hy : m • y = 0) hxy ↦ ?_,
    fun η (hη : m • η = 0) ↦ ?_⟩
  · exact (map_nsmul _ m x).symm.trans (by rw [hx, map_zero])
  · refine sub_eq_zero.1 (eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm ?_ ?_)
    · rw [mem_normResidueKernel_iff, map_sub, hxy, sub_self]
    · rw [smul_sub, hx, hy, sub_self]
  · obtain ⟨-, s, hs, -⟩ := exists_normResidueHom_comp_eq_id (K := K)
    exact ⟨s η, (map_nsmul s m η).symm.trans (by rw [hη, map_zero]), DFunLike.congr_fun hs η⟩

end SymbolGroup

end TauCeti
