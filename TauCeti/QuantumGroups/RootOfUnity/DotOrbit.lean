/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove

/-!
# Regular dot orbits of the level-`ℓ` affine Weyl group meet the alcove once

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field `K`, with a base `b`, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`, and let `W_ℓ`
be the affine Weyl group of the level-`ℓ` pairing `P_ℓ` (`RootPairing.levelPairing`), acting
on weights by the dot action `f ⬝ λ = f (λ + ρ) - ρ`. An integral weight `λ` is **regular** when
`λ + ρ` lies on no wall of `W_ℓ`, that is `⟨λ + ρ, β^∨⟩ ∉ ℓ_β ℤ` for every root `β`.

Every regular dot orbit of `W_ℓ` through an integral weight contains exactly one dominant integral
weight `μ` with `μ + ρ` in the open fundamental alcove of `P_ℓ`. The affine Weyl group carries
`λ + ρ` into the closed alcove, since `λ + ρ` is integral and so bounded below on every coroot
(`RootPairing.exists_mem_apply_mem_closedFundamentalAlcove_of_affineCoreflection_mem`); it lands
in the open alcove because `W_ℓ` permutes the walls, and the element is unique
(`RootPairing.eq_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove`). `W_ℓ` preserves
integrality (`RootPairing.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing`),
so a weight `μ` of the orbit with `μ + ρ` in that alcove is dominant integral.

When moreover either every `d_β` is prime to `ℓ` and the lacing number does not divide `ℓ`, or
every `d_β` divides `ℓ` and `d_θ` is the lacing number for the highest root `θ`, Sawin's alcove
`C_ℓ` is `{μ ∈ X⁺ : μ + ρ ∈ fundamentalAlcove P_ℓ}`
(`TauCeti.QuantumGroups.RootOfUnity.LevelAlcove`), so under those hypotheses every regular
integral dot orbit meets `C_ℓ` in exactly one weight. For a symmetrizer without these
normalizations the two sets can differ, and no claim is made about `C_ℓ` then.

Everything here is stated for an irreducible root pairing, a single simple factor, where the
weights killed by every coroot vanish. The statement for a reductive root datum would need the
alcove of a root pairing that is not irreducible.

## Main results

* `RootPairing.Base.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing`: a
  regular integral dot orbit contains exactly one dominant integral weight `μ` with `μ + ρ` in the
  fundamental alcove of `P_ℓ`.
* `RootPairing.Base.exists_eq_smul_add_weylVector_add`: a regular integral weight is
  `w (z + ρ + t)` with `w ∈ W`, `t` in the translation lattice of `W_ℓ`, and `z` dominant integral
  with `z + ρ` in the fundamental alcove of `P_ℓ`.
* `RootPairing.Base.existsUnique_dotAction_mem_levelAlcove_of_coprime`,
  `RootPairing.Base.existsUnique_dotAction_mem_levelAlcove_of_dvd`: **every regular dot orbit of
  `W_ℓ` through an integral weight meets `C_ℓ` exactly once**, when every `d_β` is prime to `ℓ`
  and the lacing number does not divide `ℓ`, and when every `d_β` divides `ℓ` and `d_θ` is the
  lacing number.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open Set Function Submodule TauCeti

namespace RootPairing.Base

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
  have := Fintype.ofFinite ι
  set ρ := weylVector P b
  -- `x + ρ` is integral on every coroot and lies on no affine root hyperplane of `P_ℓ`.
  have hint : ∀ j, ∃ n : ℤ, P.coroot' j (x + ρ) = n :=
    P.exists_intCast_eq_coroot'_of_forall_mem_support b fun i hi ↦ by
      obtain ⟨n, hn⟩ := hx i hi
      exact ⟨n + 1, by rw [coroot'_add_weylVector P b hi, hn, Int.cast_add, Int.cast_one]⟩
  have hreg' : ∀ j (k : ℤ), (P.levelPairing hd ℓ).root' j (x + ρ) ≠ k := fun j k h ↦ by
    rw [root'_levelPairing, inv_mul_eq_iff_eq_mul₀ (rootLevel_cast_ne_zero j), mul_comm] at h
    exact hreg j k h
  -- `⟨x + ρ, β^∨⟩ / ℓ_β` is bounded below by the integer `-|⟨x + ρ, β^∨⟩| - 1`, so some `f ∈ W_ℓ`
  -- moves `x + ρ` into the closed alcove, and then into the open one by regularity.
  obtain ⟨f, hf, hfA⟩ := exists_mem_apply_mem_closedFundamentalAlcove_of_affineCoreflection_mem
    (b.levelPairing hd ℓ) (G := (P.levelPairing hd ℓ).affineWeylGroup)
    (fun i _ ↦ by simpa using (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup i 0)
    (by simpa using (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup _ 1) (x := x + ρ)
    fun j ↦ by
      obtain ⟨m, hm⟩ := hint j
      have hL : (1 : K) ≤ rootLevel d ℓ j :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by exact_mod_cast rootLevel_cast_ne_zero j))
      have h1 : |(rootLevel d ℓ j : K)⁻¹ * m| ≤ |(m : K)| := by
        rw [abs_mul, abs_inv, Nat.abs_cast]
        exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hL)
      refine ⟨-|m| - 1, ?_⟩
      rw [root'_levelPairing, hm]
      push_cast
      linarith [neg_abs_le ((rootLevel d ℓ j : K)⁻¹ * m)]
  replace hfA := mem_fundamentalAlcove_iff_mem_closedFundamentalAlcove.mpr
    ⟨hfA, (P.levelPairing hd ℓ).root'_apply_ne_intCast_of_mem_affineWeylGroup hf hreg'⟩
  refine ⟨f (x + ρ) - ρ, ⟨⟨fun i hi ↦ ?_, by rwa [sub_add_cancel]⟩, f, hf,
    (AffineEquiv.dotAction_apply ρ f x).symm⟩, ?_⟩
  · -- `⟨f (x + ρ), αᵢ^∨⟩` is a positive integer, so `⟨f (x + ρ) - ρ, αᵢ^∨⟩` is a natural number.
    obtain ⟨n, hn⟩ :=
      P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ hf hint i
    have hpos := ((P.mem_fundamentalAlcove_levelPairing_iff hd ℓ b).mp hfA i
      (b.isPos_of_mem_support hi)).1
    rw [hn, Int.cast_pos] at hpos
    refine ⟨(n - 1).toNat, ?_⟩
    rw [map_sub, hn, coroot'_weylVector P b hi, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n - 1), Int.cast_sub, Int.cast_one]
  · rintro y ⟨⟨-, hyA⟩, g, hg, rfl⟩
    rw [AffineEquiv.dotAction_apply, sub_add_cancel] at hyA
    rw [AffineEquiv.dotAction_apply,
      eq_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove (b.levelPairing hd ℓ) hg hf hyA hfA]

omit [Fintype ι] in
/-- A regular integral weight `y` is `w (z + ρ + t)`, with `w ∈ W`, `t` in the lattice spanned by
the `ℓ_β β`, and `z` dominant integral with `z + ρ` in the fundamental alcove of `P_ℓ`. -/
theorem exists_eq_smul_add_weylVector_add [Finite ι] {y : M}
    (hy : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i y = n)
    (hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j) :
    ∃ (w : P.weylGroup) (z t : M), ((∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
        z + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) ∧
      t ∈ span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i) ∧
        y = w • (z + weylVector P b + t) := by
  obtain ⟨z, ⟨hz, f, hf, hzf⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd
      (x := y - weylVector P b)
      (fun i hi ↦ by
        obtain ⟨n, hn⟩ := hy i hi
        exact ⟨n - 1, by rw [map_sub, hn, coroot'_weylVector P b hi, Int.cast_sub, Int.cast_one]⟩)
      (by simpa only [sub_add_cancel] using hreg)
  obtain ⟨hlin, h0⟩ := (P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf
  rw [← range_weylGroup_weightHom] at hlin
  obtain ⟨w, hw⟩ := hlin
  refine ⟨w⁻¹, z, -f 0, hz, neg_mem h0, ?_⟩
  rw [hzf, AffineEquiv.dotAction_apply, sub_add_cancel, sub_add_cancel,
    AffineEquiv.apply_eq_linear_add f y, ← hw, MonoidHom.domRestrict_apply,
    Equiv.weightHom_apply_eq_smul, ← Subgroup.smul_def, add_neg_cancel_right, inv_smul_smul]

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
