/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl
public import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.ReducibleAlcove

/-!
# Regular dot orbits of the level-`ℓ` affine Weyl group meet the alcove once

Let `P` be a finite, reduced, crystallographic root pairing over a linearly ordered field `K`, with
a base `b`, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`, and let `W_ℓ` be the affine Weyl
group of the level-`ℓ` pairing `P_ℓ` (`RootPairing.levelPairing`), acting on weights by the dot
action `f ⬝ λ = f (λ + ρ) - ρ`. An integral weight `λ` is **regular** when `λ + ρ` lies on no wall
of `W_ℓ`, that is `⟨λ + ρ, β^∨⟩ ∉ ℓ_β ℤ` for every root `β`.

Every regular dot orbit of `W_ℓ` through an integral weight contains exactly one dominant integral
weight `μ` with `⟨μ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`
(`RootPairing.Base.existsUnique_dotAction_forall_coroot'_add_weylVector_lt`). Irreducibility is not
assumed, and neither is it assumed that the roots span, so this applies to the root datum of a
reductive group. The affine Weyl group carries `λ + ρ` into the closed alcove, since `λ + ρ` is
integral and so bounded below on every coroot; it lands in the open alcove because `W_ℓ` permutes
the walls, and the element is unique
(`TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.ReducibleAlcove`). `W_ℓ` preserves integrality
(`RootPairing.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing`), so `μ` is
dominant integral. It differs from `λ` by an element of the root lattice
(`RootPairing.dotAction_sub_mem_rootSpan_of_mem_affineWeylGroup_levelPairing`), so it lies in every
weight lattice which contains `λ` and the roots.

When `P` is irreducible, the condition on `μ` is that `μ + ρ` lies in the fundamental alcove of
`P_ℓ`. When moreover either every `d_β` is prime to `ℓ` and the lacing number does not divide `ℓ`,
or every `d_β` divides `ℓ` and `d_θ` is the lacing number for the highest root `θ`, Sawin's alcove
`C_ℓ` is `{μ ∈ X⁺ : μ + ρ ∈ fundamentalAlcove P_ℓ}`
(`TauCeti.QuantumGroups.RootOfUnity.LevelAlcove`), so under those hypotheses every regular
integral dot orbit meets `C_ℓ` in exactly one weight. For a symmetrizer without these
normalizations the two sets can differ, and no claim is made about `RootPairing.Base.levelAlcove`
then.

## Main results

* `RootPairing.Base.existsUnique_dotAction_forall_coroot'_add_weylVector_lt`: **a regular integral
  dot orbit contains exactly one dominant integral weight `μ` with `⟨μ + ρ, β^∨⟩ < ℓ_β` for every
  positive root `β`**, without irreducibility.
* `RootPairing.dotAction_sub_mem_rootSpan_of_mem_affineWeylGroup_levelPairing`: the dot action of
  `W_ℓ` moves an integral weight by an element of the root lattice.
* `RootPairing.Base.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing`: for
  an irreducible root pairing, a regular integral dot orbit contains exactly one dominant integral
  weight `μ` with `μ + ρ` in the fundamental alcove of `P_ℓ`.
* `RootPairing.Base.existsUnique_dotAction_mem_levelAlcove_of_coprime`,
  `RootPairing.Base.existsUnique_dotAction_mem_levelAlcove_of_dvd`: for an irreducible root pairing,
  every regular dot orbit of `W_ℓ` through an integral weight meets `C_ℓ` exactly once, when every
  `d_β` is prime to `ℓ` and the lacing number does not divide `ℓ`, and when every `d_β` divides `ℓ`
  and `d_θ` is the lacing number.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open Set Function Submodule TauCeti

namespace RootPairing.Base

section Reducible

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ}
  (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]

/-- **The dot action of `W_ℓ` moves an integral weight by an element of the root lattice.** So a
weight lattice containing the roots is stable under the dot action. -/
theorem _root_.RootPairing.dotAction_sub_mem_rootSpan_of_mem_affineWeylGroup_levelPairing
    {f : M ≃ᵃ[K] M} (hf : f ∈ (P.levelPairing hd ℓ).affineWeylGroup) {ρ x : M}
    (hx : ∀ j, ∃ n : ℤ, P.coroot' j (x + ρ) = n) :
    AffineEquiv.dotAction ρ f x - x ∈ P.rootSpan ℤ := by
  obtain ⟨hlin, htr⟩ := (P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf
  have h0 : f 0 ∈ P.rootSpan ℤ := span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Nat.cast_smul_eq_nsmul]
    have hi : P.root i ∈ P.rootSpan ℤ := subset_span (mem_range_self i)
    exact nsmul_mem hi _) htr
  have h1 := P.flip.sub_mem_corootSpan_of_mem_closure_range_coreflection hlin
    (P.flip.mem_coweightLattice.mpr hx)
  rw [AffineEquiv.dotAction_apply, AffineEquiv.apply_eq_linear_add f, sub_sub, add_comm ρ x,
    add_sub_right_comm]
  exact add_mem h1 h0

/-- At an integral weight `x` the root `β^∨ / ℓ_β` of `P_ℓ` is bounded below by the integer
`-|⟨x, β^∨⟩| - 1`. -/
private theorem exists_intCast_lt_root'_levelPairing {x : M} {j : ι}
    (hx : ∃ m : ℤ, P.coroot' j x = m) :
    ∃ n : ℤ, (n : K) < (P.levelPairing hd ℓ).root' j x := by
  obtain ⟨m, hm⟩ := hx
  have h1 : |(rootLevel d ℓ j : K)⁻¹ * m| ≤ |(m : K)| := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (rootLevel_pos j)))
  refine ⟨-|m| - 1, ?_⟩
  rw [root'_levelPairing, hm]
  push_cast
  linarith [neg_abs_le ((rootLevel d ℓ j : K)⁻¹ * m)]

/-- The open alcove of `P_ℓ`, in terms of the coroots of `P`. -/
private theorem forall_isPos_root'_levelPairing_mem_Ioo_iff (b : P.Base) (y : M) :
    (∀ j, (b.levelPairing hd ℓ).IsPos j → (P.levelPairing hd ℓ).root' j y ∈ Ioo 0 1) ↔
      ∀ j, b.IsPos j → 0 < P.coroot' j y ∧ P.coroot' j y < rootLevel d ℓ j := by
  refine forall_congr' fun j ↦ imp_congr (isPos_levelPairing_iff hd ℓ b j) ?_
  have hl : (0 : K) < rootLevel d ℓ j := Nat.cast_pos.mpr (rootLevel_pos j)
  rw [root'_levelPairing, mem_Ioo, mul_pos_iff_of_pos_left (inv_pos.mpr hl),
    inv_mul_lt_iff₀ hl, mul_one]

variable [Invertible (2 : K)] (b : P.Base)

/-- At a dominant integral weight `x`, every positive coroot is positive on `x + ρ`. -/
private theorem coroot'_add_weylVector_pos {b : P.Base} {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n) {j : ι} (hj : b.IsPos j) :
    0 < P.coroot' j (x + weylVector P b) :=
  coroot'_pos_of_mem_posRoots P b (add_weylVector_mem_openDominantChamber P b <|
    (mem_dominantChamber P b x).mpr fun i hi ↦ by obtain ⟨n, hn⟩ := hx i hi; rw [hn]; positivity)
    ((mem_posRoots P b j).mpr hj)

/-- **A regular integral dot orbit of `W_ℓ` meets the alcove once**, for a root pairing that need
not be irreducible: if `x` is integral and `x + ρ` lies on no wall of `W_ℓ`, there is exactly one
dominant integral weight `y` with `⟨y + ρ, β^∨⟩ < ℓ_β` for every positive root `β` of the form
`f ⬝ x` for `f ∈ W_ℓ`. -/
theorem existsUnique_dotAction_forall_coroot'_add_weylVector_lt {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃! y, ((∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧
        ∀ j, b.IsPos j → P.coroot' j (y + weylVector P b) < rootLevel d ℓ j) ∧
      ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
        y = AffineEquiv.dotAction (weylVector P b) f x := by
  set ρ := weylVector P b
  -- `x + ρ` is integral on every coroot and lies on no affine root hyperplane of `P_ℓ`.
  have hint : ∀ j, ∃ n : ℤ, P.coroot' j (x + ρ) = n :=
    P.exists_intCast_eq_coroot'_of_forall_mem_support b fun i hi ↦ by
      obtain ⟨n, hn⟩ := hx i hi
      exact ⟨n + 1, by rw [coroot'_add_weylVector P b hi, hn, Int.cast_add, Int.cast_one]⟩
  have hreg' : ∀ j (k : ℤ), (P.levelPairing hd ℓ).root' j (x + ρ) ≠ k := fun j k h ↦ by
    rw [root'_levelPairing, inv_mul_eq_iff_eq_mul₀ (rootLevel_cast_ne_zero j), mul_comm] at h
    exact hreg j k h
  have hmem := forall_isPos_root'_levelPairing_mem_Ioo_iff hd (ℓ := ℓ) b
  obtain ⟨f, hf, hfA⟩ :=
    (b.levelPairing hd ℓ).exists_mem_affineWeylGroup_forall_isPos_root'_mem_Ioo
      (fun j ↦ exists_intCast_lt_root'_levelPairing hd (hint j)) hreg'
  have hfA' := (hmem _).mp hfA
  refine ⟨f (x + ρ) - ρ, ⟨⟨fun i hi ↦ ?_, fun j hj ↦ by
    rw [sub_add_cancel]; exact (hfA' j hj).2⟩, f, hf, (AffineEquiv.dotAction_apply ρ f x).symm⟩, ?_⟩
  · -- `⟨f (x + ρ), αᵢ^∨⟩` is a positive integer, so `⟨f (x + ρ) - ρ, αᵢ^∨⟩` is a natural number.
    obtain ⟨n, hn⟩ :=
      P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ hf hint i
    have hpos := (hfA' i (b.isPos_of_mem_support hi)).1
    rw [hn, Int.cast_pos] at hpos
    refine ⟨(n - 1).toNat, ?_⟩
    rw [map_sub, hn, coroot'_weylVector P b hi, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n - 1), Int.cast_sub, Int.cast_one]
  · rintro y ⟨⟨hy, hyA⟩, g, hg, rfl⟩
    -- `y + ρ` is strictly dominant, so it lies in the open alcove, and `g = f` by freeness.
    have hyA' := (hmem _).mpr fun j hj ↦ ⟨coroot'_add_weylVector_pos hy hj, hyA j hj⟩
    rw [AffineEquiv.dotAction_apply, sub_add_cancel] at hyA'
    have hgf : g * f⁻¹ = 1 :=
      (b.levelPairing hd ℓ).eq_one_of_mem_affineWeylGroup_of_forall_isPos
        (mul_mem hg (inv_mem hf)) hfA (by simpa [AffineEquiv.inv_def] using hyA')
    rw [AffineEquiv.dotAction_apply, mul_inv_eq_one.mp hgf]

end Reducible

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Fintype ι] [Nonempty ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] (b : P.Base)

omit [Fintype ι] in
/-- **A regular integral dot orbit of `W_ℓ` meets the shifted fundamental alcove once**: if `x` is
integral and `x + ρ` lies on no wall of `W_ℓ`, there is exactly one dominant integral weight `y`
with `y + ρ` in the fundamental alcove of `P_ℓ` of the form `f ⬝ x` for `f ∈ W_ℓ`. -/
theorem existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing [Finite ι] {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃! y, ((∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧
        y + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) ∧
      ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
        y = AffineEquiv.dotAction (weylVector P b) f x := by
  have h (y : M) (hy : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) :
      y + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ) ↔
        ∀ j, b.IsPos j → P.coroot' j (y + weylVector P b) < rootLevel d ℓ j := by
    rw [mem_fundamentalAlcove_levelPairing_iff]
    exact forall₂_congr fun j hj ↦ and_iff_right (coroot'_add_weylVector_pos hy hj)
  simpa only [and_congr_right (h _)] using
    b.existsUnique_dotAction_forall_coroot'_add_weylVector_lt hd hx hreg

/-- **Every regular dot orbit of `W_ℓ` meets `C_ℓ` exactly once, when the lacing number does not
divide `ℓ`**: if every `d_β` is prime to `ℓ`, `x` is integral and `x + ρ` lies on no wall of
`W_ℓ`, then exactly one weight of `C_ℓ` has the form `f ⬝ x` for `f ∈ W_ℓ`. -/
theorem existsUnique_dotAction_mem_levelAlcove_of_coprime (hm : ¬b.lacingNumber ∣ (ℓ : ℤ))
    (h : ∀ i, ℓ.Coprime (d i)) {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃! y, y ∈ b.levelAlcove ℓ ∧ ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
      y = AffineEquiv.dotAction (weylVector P b) f x := by
  simpa only [← mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime hd hm h] using
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd hx hreg

/-- **Every regular dot orbit of `W_ℓ` meets `C_ℓ` exactly once, when the lacing number divides
`ℓ`**: if every `d_β` divides `ℓ`, `d_θ` is the lacing number, `x` is integral and `x + ρ` lies on
no wall of `W_ℓ`, then exactly one weight of `C_ℓ` has the form `f ⬝ x` for `f ∈ W_ℓ`. -/
theorem existsUnique_dotAction_mem_levelAlcove_of_dvd (h : ∀ i, d i ∣ ℓ)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber) {x : M}
    (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j (x + weylVector P b) ≠ n * rootLevel d ℓ j) :
    ∃! y, y ∈ b.levelAlcove ℓ ∧ ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
      y = AffineEquiv.dotAction (weylVector P b) f x := by
  simpa only [← mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd hd h hθ] using
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd hx hreg

end RootPairing.Base
