/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame.Kernel
import TauCeti.RingTheory.MilnorK.UniqueDivisibility

/-!
# Divisibility of the norm-residue kernel away from the residue characteristic

Let `K` be a nonarchimedean local field with residue field `𝓀[K]` of cardinality `q`, and let `U(K)`
be the kernel of the full norm-residue map `h_K : K₂(K) → μ(K)`. This file proves that `U(K)` is
**uniquely `m`-divisible** for every natural number `m` that is invertible in `𝓀[K]`
(`TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`). Since `h_K` is split surjective, it
follows that `h_K` identifies the `m`-torsion of `K₂(K)` with that of `μ(K)`, and `K₂(K) / m` with
`μ(K) / m`.

The proof compares `U(K)` with the tame kernel, the kernel of the tame boundary
`∂ : K₂(K) → 𝓀[K]ˣ`, which is uniquely `m`-divisible
(`TauCeti.SymbolGroup.bijective_nsmul_tameKernel`) and contains `U(K)`
(`TauCeti.SymbolGroup.normResidueKernel_le_tameKernel`). So `U(K)` has no `m`-torsion. For the
divisibility, let `x = m y` with `x ∈ U(K)` and `y` in the tame kernel. Then `h_K(y)` is a root of
unity of `p`-power order, where `p` is the residue characteristic, and it is killed by `m`, which is
prime to `p`. Hence `h_K(y) = 0`.

In degrees `n ≥ 3` the whole group `K_nᴹ(K)` is uniquely `m`-divisible
(`TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField`).

## Main results

* `TauCeti.SymbolGroup.eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero`,
  `TauCeti.SymbolGroup.exists_mem_normResidueKernel_nsmul_eq` and
  `TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`: `U(K)` has no `m`-torsion, is
  `m`-divisible, and hence is uniquely `m`-divisible.
* `TauCeti.SymbolGroup.exists_nsmul_eq_normResidueHom_iff`: a class in `K₂(K)` is divisible by `m`
  exactly when its image in `μ(K)` is.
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
  congrArg Subtype.val ((bijective_nsmul_tameKernel K hm).injective
    (a₁ := ⟨x, normResidueKernel_le_tameKernel K hx⟩) (a₂ := 0) (Subtype.ext (by simpa using hmx)))

/-- **The norm-residue kernel is `m`-divisible** for `m` invertible in the residue field. -/
theorem exists_mem_normResidueKernel_nsmul_eq {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hx : x ∈ normResidueKernel K) : ∃ y ∈ normResidueKernel K, m • y = x := by
  obtain ⟨⟨y, hy⟩, hyx⟩ :=
    (bijective_nsmul_tameKernel K hm).surjective ⟨x, normResidueKernel_le_tameKernel K hx⟩
  obtain rfl : m • y = x := congrArg Subtype.val hyx
  refine ⟨y, ?_, rfl⟩
  -- `h_K(y)` has `p`-power order and is killed by `m`, which is prime to `p`.
  obtain ⟨a, ha⟩ := (mem_pPowerRootsOfUnity_iff _ K _).1
    (mem_tameKernel_iff_normResidueHom_mem_pPowerRootsOfUnity.1 hy)
  have hcop : (ringChar 𝓀[K] ^ a).Coprime m := .pow_left a <|
    (CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.2 fun h ↦ hm ((ringChar.spec 𝓀[K] m).2 h)
  rw [mem_normResidueKernel_iff, map_nsmul, ← toMul_eq_one, toMul_nsmul, ← OneMemClass.coe_eq_one,
    SubmonoidClass.coe_pow] at hx
  rw [mem_normResidueKernel_iff, ← toMul_eq_one, ← OneMemClass.coe_eq_one, ← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one ha)
    (orderOf_dvd_of_pow_eq_one hx)

variable (K) in
/-- **The norm-residue kernel is uniquely divisible away from the residue characteristic**: if `m`
is invertible in the residue field of `K`, multiplication by `m` is bijective on `U(K)`. -/
theorem bijective_nsmul_normResidueKernel {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Function.Bijective fun x : normResidueKernel K ↦ m • x := by
  refine ⟨fun x y hxy ↦ sub_eq_zero.1 (Subtype.ext ?_), fun ⟨x, hx⟩ ↦ ?_⟩
  · refine eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm (x - y).property ?_
    exact congrArg Subtype.val ((smul_sub m x y).trans (sub_eq_zero.2 hxy))
  · obtain ⟨y, hy, hyx⟩ := exists_mem_normResidueKernel_nsmul_eq hm hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- For `m` invertible in the residue field, a class in `K₂(K)` is divisible by `m` exactly when its
image under the full norm-residue map `K₂(K) → μ(K)` is. -/
theorem exists_nsmul_eq_normResidueHom_iff {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) {x : SymbolGroup K} :
    (∃ η, m • η = normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x) ↔ ∃ y, m • y = x := by
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨_, by rw [← hy, map_nsmul]⟩⟩
  obtain ⟨z, rfl⟩ := normResidueHom_surjective η
  obtain ⟨y, -, hy⟩ := exists_mem_normResidueKernel_nsmul_eq hm (x := x - m • z)
    (by rw [mem_normResidueKernel_iff, map_sub, map_nsmul, hη, sub_self])
  exact ⟨y + z, by rw [smul_add, hy, sub_add_cancel]⟩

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
