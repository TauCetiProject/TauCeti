/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.MilnorK.Basic
import Mathlib.Algebra.CharP.Subring
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.FieldTheory.MilnorK.PDivisible
import TauCeti.GroupTheory.Divisible.LocalizationAtPrime
import TauCeti.GroupTheory.Divisible.Torsion
import TauCeti.NumberTheory.LocalField.EqualCharacteristic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Divisibility
import TauCeti.RingTheory.MilnorK.Grading

/-!
# Moore's theorem for local fields of characteristic `p`

Let `K` be a nonarchimedean local field of characteristic `p > 0`, with `w = #μ(K)` roots of unity,
and let `U(K)` be the kernel of the full norm-residue map `h_K : K₂(K) → μ(K)`. This file proves
Moore's structure theorem for `K₂(K)`: the group `U(K)` is uniquely divisible, `h_K` maps the
torsion subgroup of `K₂(K)` isomorphically onto `μ(K)`, and

`K₂(K) = U(K) ⊕ K₂(K)_tors`,  `U(K) = w K₂(K) = ⋂_{m ≥ 1} m K₂(K) = Div(K₂(K))`.

The group `U(K)` is uncountable by `TauCeti.SymbolGroup.uncountable_normResidueKernel`. In degrees
`n ≥ 3` the whole Milnor K-group `K_nᴹ(K)` is uniquely divisible.

Unique divisibility of `U(K)` by integers prime to `p` is
`TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`. For `p` itself, `[K : K ^ p] = p`, so
`K_nᴹ(K)` is uniquely `p`-divisible for every `n ≥ 2`
(`TauCeti.MilnorK.bijective_nsmul_degree_of_rank_le`), and `U(K)` inherits this from `K₂(K)` because
`μ(K)` has no `p`-torsion. The rest is formal: a homomorphism onto a finite group with uniquely
divisible kernel splits off the torsion subgroup of its source.

## Main results

* `TauCeti.MilnorK.bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField`: `K_nᴹ(K)` is
  uniquely `p`-divisible for `n ≥ 2`.
* `TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField_of_charP`: `K_nᴹ(K)` is
  uniquely divisible for `n ≥ 3`.
* `TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel_of_charP`: `U(K)` is uniquely divisible.
* `TauCeti.SymbolGroup.isCompl_normResidueKernel_torsion_of_charP`: `K₂(K) = U(K) ⊕ K₂(K)_tors`.
* `TauCeti.SymbolGroup.bijective_normResidueHom_comp_subtype_torsion_of_charP`: `h_K` identifies
  `K₂(K)_tors` with `μ(K)`; `TauCeti.SymbolGroup.natCard_torsion_of_charP` deduces that it has
  `#𝓀[K] - 1` elements.
* `TauCeti.SymbolGroup.maxDivisible_eq_normResidueKernel_of_charP`,
  `TauCeti.SymbolGroup.divisibleSubgroup_eq_normResidueKernel_of_charP`,
  `TauCeti.SymbolGroup.range_nsmul_eq_normResidueKernel_of_charP`: the three descriptions of `U(K)`.

## References

* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications Mathématiques de
  l'IHÉS 35 (1968), 157–222.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4.
-/

public section

open ValuativeRel

namespace TauCeti

namespace MilnorK

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

include p

omit [Fact p.Prime] [CharP K p] in
/-- For a nonarchimedean local field `K` of exponential characteristic `p`, multiplication by `p` is
bijective on `K_nᴹ(K)` for every `n ≥ 2`. -/
theorem bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField [ExpChar K p] {n : ℕ}
    (hn : 2 ≤ n) :
    Function.Bijective fun x : degree K n ↦ p • x :=
  bijective_nsmul_degree_of_rank_le p ((Cardinal.toNat_eq_iff (expChar_ne_zero K p)).1
    (IsNonarchimedeanLocalField.finrank_fieldRange_frobenius K p)).le hn

/-- **Unique divisibility of higher Milnor K-groups.** For a nonarchimedean local field `K` of
characteristic `p` and `n ≥ 3`, multiplication by every `m ≠ 0` is bijective on `K_nᴹ(K)`. -/
theorem bijective_nsmul_degree_of_isNonarchimedeanLocalField_of_charP {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (hm : m ≠ 0) :
    Function.Bijective fun x : degree K n ↦ m • x :=
  bijective_nsmul_of_bijective_nsmul_prime Fact.out
    (bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField K p (Nat.le_of_succ_le hn))
    (fun _ hl ↦ bijective_nsmul_degree_of_isNonarchimedeanLocalField
      (isUnit_natCast_of_coprime p hl).ne_zero hn) hm

end MilnorK

namespace SymbolGroup

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

include p

/-- For a nonarchimedean local field `K` of characteristic `p`, multiplication by `p` is bijective
on the norm-residue kernel `U(K)`. -/
private theorem bijective_char_nsmul_normResidueKernel :
    Function.Bijective fun x : normResidueKernel K ↦ p • x := by
  have h : Function.Bijective fun x : SymbolGroup K ↦ p • x := by
    let e := MilnorK.degreeTwoEquiv K
    have hp := MilnorK.bijective_expChar_nsmul_degree_of_isNonarchimedeanLocalField K p le_rfl
    convert e.bijective.comp (hp.comp e.symm.bijective) using 1
    ext x
    simp [e]
  refine ⟨fun x y hxy ↦ Subtype.ext (h.1 (congrArg Subtype.val hxy)), fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := h.2 x
  refine ⟨⟨y, mem_normResidueKernel_iff.2 ?_⟩, rfl⟩
  -- `h_K(y) ^ p = 1`, and Frobenius is injective on `K`.
  rw [mem_normResidueKernel_iff, map_nsmul] at hx
  generalize normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) y = η at hx ⊢
  have hη : ((η.toMul : Kˣ) : K) ^ p = 1 := by
    simpa using congrArg (fun ξ : Additive (rootsOfUnity _ K) ↦ ((ξ.toMul : Kˣ) : K)) hx
  exact toMul_eq_one.1 (Subtype.ext (Units.ext
    (frobenius_inj K p (by simpa [frobenius_def] using hη))))

/-- **Unique divisibility of the norm-residue kernel** in characteristic `p`: multiplication by
every `m ≠ 0` is bijective on `U(K)`. -/
theorem bijective_nsmul_normResidueKernel_of_charP {m : ℕ} (hm : m ≠ 0) :
    Function.Bijective fun x : normResidueKernel K ↦ m • x :=
  bijective_nsmul_of_bijective_nsmul_prime Fact.out (bijective_char_nsmul_normResidueKernel K p)
    (fun _ hl ↦ bijective_nsmul_normResidueKernel K
      (isUnit_natCast_of_coprime p hl).ne_zero) hm

/-- In characteristic `p`, the norm-residue kernel `U(K)` is a divisible subgroup of `K₂(K)`. -/
theorem isDivisible_normResidueKernel_of_charP : (normResidueKernel K).IsDivisible :=
  AddSubgroup.isDivisible_iff_surjective_nsmul.2 fun _ hm ↦
    (bijective_nsmul_normResidueKernel_of_charP K p hm).2

/-- In characteristic `p`, the norm-residue kernel `U(K)` is torsion-free. -/
theorem hasUniqueDiv_normResidueKernel_of_charP : HasUniqueDiv (normResidueKernel K) :=
  ⟨fun _ hm ↦ (bijective_nsmul_normResidueKernel_of_charP K p hm).1⟩

/-- **Moore's theorem, the splitting.** For a nonarchimedean local field `K` of characteristic `p`,
`K₂(K)` is the direct sum of the norm-residue kernel `U(K)` and the torsion subgroup. -/
theorem isCompl_normResidueKernel_torsion_of_charP :
    IsCompl (normResidueKernel K) (AddCommGroup.torsion (SymbolGroup K)) := by
  have h := isDivisible_normResidueKernel_of_charP K p
  have := hasUniqueDiv_normResidueKernel_of_charP K p
  rw [normResidueKernel_def] at h this ⊢
  exact AddMonoidHom.isCompl_ker_torsion _ isAddTorsion_of_finite h

/-- **Moore's theorem, the torsion.** For a nonarchimedean local field `K` of characteristic `p`,
the full norm-residue map `K₂(K) → μ(K)` restricts to an isomorphism on the torsion subgroup. -/
theorem bijective_normResidueHom_comp_subtype_torsion_of_charP :
    Function.Bijective ((normResidueHom K (Nat.card (CommGroup.torsion Kˣ))).comp
      (AddCommGroup.torsion (SymbolGroup K)).subtype) := by
  have h := isDivisible_normResidueKernel_of_charP K p
  have := hasUniqueDiv_normResidueKernel_of_charP K p
  rw [normResidueKernel_def] at h this
  exact AddMonoidHom.bijective_comp_subtype_torsion _ normResidueHom_surjective
    isAddTorsion_of_finite h

/-- For a nonarchimedean local field `K` of characteristic `p` with residue field of cardinality
`q`, the torsion subgroup of `K₂(K)` has order `q - 1`. -/
theorem natCard_torsion_of_charP :
    Nat.card (AddCommGroup.torsion (SymbolGroup K)) = Nat.card 𝓀[K] - 1 := by
  rw [Nat.card_eq_of_bijective _ (bijective_normResidueHom_comp_subtype_torsion_of_charP K p),
    Nat.card_congr Additive.toMul, HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    torsion_units_eq_rootsOfUnity_of_natCast_eq_zero (by
      rw [ringChar.eq 𝓀[K] p, CharP.cast_eq_zero]),
    HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- In characteristic `p`, the norm-residue kernel is the maximal divisible subgroup of `K₂(K)`. -/
theorem maxDivisible_eq_normResidueKernel_of_charP :
    AddCommGroup.maxDivisible (SymbolGroup K) = normResidueKernel K := by
  have h := isDivisible_normResidueKernel_of_charP K p
  rw [normResidueKernel_def] at h ⊢
  exact AddMonoidHom.maxDivisible_eq_ker _ AddCommGroup.maxDivisible_eq_bot_of_finite h

/-- In characteristic `p`, the norm-residue kernel is the subgroup `⋂_{m ≥ 1} m K₂(K)`. -/
theorem divisibleSubgroup_eq_normResidueKernel_of_charP :
    AddCommGroup.divisibleSubgroup (SymbolGroup K) = normResidueKernel K := by
  have h := isDivisible_normResidueKernel_of_charP K p
  rw [normResidueKernel_def] at h ⊢
  exact AddMonoidHom.divisibleSubgroup_eq_ker _
    (AddCommGroup.divisibleSubgroup_eq_bot_of_exponentExists .of_finite) h

/-- In characteristic `p`, the norm-residue kernel is `w K₂(K)`, where `w` is the number of roots of
unity of `K`. -/
theorem range_nsmul_eq_normResidueKernel_of_charP :
    (nsmulAddMonoidHom (α := SymbolGroup K) (Nat.card (CommGroup.torsion Kˣ))).range =
      normResidueKernel K := by
  have h := isDivisible_normResidueKernel_of_charP K p
  rw [normResidueKernel_def] at h ⊢
  refine AddMonoidHom.range_nsmul_eq_ker _ (NeZero.ne _) (fun η ↦ ?_) h
  rw [← toMul_eq_one, toMul_nsmul]
  exact rootsOfUnity.pow_eq_one _

end SymbolGroup

end TauCeti
