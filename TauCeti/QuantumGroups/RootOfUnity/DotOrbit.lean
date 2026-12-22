/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.QuantumGroups.RootOfUnity.LevelAlcove
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Dominant
import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Product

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
reductive group. `W_ℓ` is the product of the affine Weyl groups of the simple factors
(`RootPairing.levelAffineWeylGroupEquiv`), so the statement is reduced to them. For an irreducible
root pairing the affine Weyl group carries `λ + ρ` into the closed alcove, since `λ + ρ` is integral
and so bounded below on every coroot; it lands in the open alcove because `W_ℓ` permutes the walls,
and the element is unique. `W_ℓ` preserves integrality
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

* `RootPairing.Base.exists_mem_affineWeylGroup_levelPairing_forall_coroot'_lt`,
  `RootPairing.Base.eq_one_of_mem_affineWeylGroup_levelPairing`: `W_ℓ` carries a weight on no wall
  into the open alcove, and only the identity carries a weight of the open alcove into it.
* `RootPairing.Base.existsUnique_dotAction_forall_coroot'_add_weylVector_lt`: **a regular integral
  dot orbit contains exactly one dominant integral weight `μ` with `⟨μ + ρ, β^∨⟩ < ℓ_β` for every
  positive root `β`**, without irreducibility.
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

/-- For an irreducible root pairing `Q`, a point at which every root is bounded below by an integer,
and which lies on no affine root hyperplane, is carried into the fundamental alcove. -/
private theorem exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove_of_lt [Nonempty ι]
    {Q : RootPairing ι K M N} [Q.IsCrystallographic] [Q.IsReduced] [Q.IsIrreducible] (b : Q.Base)
    {x : N} (hx : ∀ j, ∃ n : ℤ, (n : K) < Q.root' j x) (hreg : ∀ j (k : ℤ), Q.root' j x ≠ k) :
    ∃ f ∈ Q.affineWeylGroup, f x ∈ fundamentalAlcove Q b := by
  obtain ⟨f, hf, hfA⟩ := exists_mem_apply_mem_closedFundamentalAlcove_of_affineCoreflection_mem b
    (fun i _ ↦ by simpa using Q.affineCoreflection_mem_affineWeylGroup i 0)
    (by simpa using Q.affineCoreflection_mem_affineWeylGroup b.highestRoot 1) hx
  exact ⟨f, hf, mem_fundamentalAlcove_iff_mem_closedFundamentalAlcove.mpr
    ⟨hfA, Q.root'_apply_ne_intCast_of_mem_affineWeylGroup hf hreg⟩⟩

variable (b : P.Base)

/-- The projection of `y` to a simple factor `C` lies in the fundamental alcove of the level-`ℓ`
pairing of `C` exactly when `0 < ⟨y, β^∨⟩ < ℓ_β` for the positive roots `β` of `C`. -/
private theorem simpleFactorProj_mem_fundamentalAlcove_iff (C : P.SimpleFactor) (y : M) :
    P.simpleFactorProj C y ∈
        fundamentalAlcove ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ)
          ((b.simpleFactorBase C).levelPairing (hd.simpleFactorPairing C) ℓ) ↔
      ∀ i : C.supp, b.IsPos i → 0 < P.coroot' i y ∧ P.coroot' i y < rootLevel d ℓ i := by
  rw [mem_fundamentalAlcove_levelPairing_iff]
  simp only [isPos_simpleFactorBase_iff, coroot'_simpleFactorProj, rootLevel_def]

/-- **A weight on no wall of `W_ℓ` is carried into the open alcove**, for a root pairing that need
not be irreducible: if `x` lies on no wall of `W_ℓ`, and every root of `P_ℓ` is bounded below by an
integer at `x`, then some `f ∈ W_ℓ` has `0 < ⟨f x, β^∨⟩ < ℓ_β` for every positive root `β`. Over an
archimedean field the bound holds at every weight. -/
theorem exists_mem_affineWeylGroup_levelPairing_forall_coroot'_lt {x : M}
    (hx : ∀ j, ∃ n : ℤ, (n : K) < (P.levelPairing hd ℓ).root' j x)
    (hreg : ∀ j (k : ℤ), (P.levelPairing hd ℓ).root' j x ≠ k) :
    ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
      ∀ j, b.IsPos j → 0 < P.coroot' j (f x) ∧ P.coroot' j (f x) < rootLevel d ℓ j := by
  have hroot (C : P.SimpleFactor) (i : C.supp) :
      ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).root' i
        (P.simpleFactorProj C x) = (P.levelPairing hd ℓ).root' i x := by
    simpa only [levelCorootSplitting_proj] using (P.levelCorootSplitting hd ℓ).root'_proj C i x
  -- Move each projection of `x` into the alcove of its simple factor.
  choose g hg hgA using fun C ↦ exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove_of_lt
    ((b.simpleFactorBase C).levelPairing (hd.simpleFactorPairing C) ℓ)
    (fun i ↦ (hroot C i).symm ▸ hx i) fun i k ↦ (hroot C i).symm ▸ hreg i k
  obtain ⟨f, hf⟩ := (P.levelAffineWeylGroupEquiv hd ℓ).surjective fun C ↦ ⟨g C, hg C⟩
  refine ⟨f, f.property, fun j hj ↦ ?_⟩
  obtain ⟨C, hC, -⟩ := (P.levelCorootSplitting hd ℓ).existsUnique_mem j
  have h := hgA C
  rw [← Subtype.coe_mk (g _) (hg _), ← congrFun hf,
    levelAffineWeylGroupEquiv_apply_simpleFactorProj] at h
  exact (b.simpleFactorProj_mem_fundamentalAlcove_iff hd _ _).mp h ⟨j, hC⟩ hj

/-- **Only the identity of `W_ℓ` carries a weight of the open alcove into the open alcove**, for a
root pairing that need not be irreducible. -/
theorem eq_one_of_mem_affineWeylGroup_levelPairing {f : M ≃ᵃ[K] M}
    (hf : f ∈ (P.levelPairing hd ℓ).affineWeylGroup) {x : M}
    (hx : ∀ j, b.IsPos j → 0 < P.coroot' j x ∧ P.coroot' j x < rootLevel d ℓ j)
    (hfx : ∀ j, b.IsPos j → 0 < P.coroot' j (f x) ∧ P.coroot' j (f x) < rootLevel d ℓ j) :
    f = 1 := by
  have h : P.levelAffineWeylGroupEquiv hd ℓ ⟨f, hf⟩ = 1 := funext fun C ↦ Subtype.ext <|
    eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove
      ((b.simpleFactorBase C).levelPairing (hd.simpleFactorPairing C) ℓ) (Subtype.property _)
      ((b.simpleFactorProj_mem_fundamentalAlcove_iff hd C x).mpr fun i ↦ hx i) <| by
        rw [levelAffineWeylGroupEquiv_apply_simpleFactorProj]
        exact (b.simpleFactorProj_mem_fundamentalAlcove_iff hd C _).mpr fun i ↦ hfx i
  exact congrArg Subtype.val ((MulEquiv.map_eq_one_iff _).mp h)

variable [Invertible (2 : K)]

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
  obtain ⟨f, hf, hfA⟩ := b.exists_mem_affineWeylGroup_levelPairing_forall_coroot'_lt hd
    (fun j ↦ exists_intCast_lt_root'_levelPairing hd (hint j)) hreg'
  refine ⟨f (x + ρ) - ρ, ⟨⟨fun i hi ↦ ?_, fun j hj ↦ by
    rw [sub_add_cancel]; exact (hfA j hj).2⟩, f, hf, (AffineEquiv.dotAction_apply ρ f x).symm⟩, ?_⟩
  · -- `⟨f (x + ρ), αᵢ^∨⟩` is a positive integer, so `⟨f (x + ρ) - ρ, αᵢ^∨⟩` is a natural number.
    obtain ⟨n, hn⟩ :=
      P.exists_intCast_eq_coroot'_apply_of_mem_affineWeylGroup_levelPairing hd ℓ hf hint i
    have hpos := (hfA i (b.isPos_of_mem_support hi)).1
    rw [hn, Int.cast_pos] at hpos
    refine ⟨(n - 1).toNat, ?_⟩
    rw [map_sub, hn, coroot'_weylVector P b hi, ← Int.cast_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n - 1), Int.cast_sub, Int.cast_one]
  · rintro y ⟨⟨hy, hyA⟩, g, hg, rfl⟩
    -- `y + ρ` is strictly dominant, so it lies in the open alcove, and `g = f` by freeness.
    have hpos (j) (hj : b.IsPos j) :=
      coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hy) hj
    rw [AffineEquiv.dotAction_apply, sub_add_cancel] at hyA hpos
    have hgf : g * f⁻¹ = 1 := b.eq_one_of_mem_affineWeylGroup_levelPairing hd
      (mul_mem hg (inv_mem hf)) hfA
      (by simpa [AffineEquiv.inv_def] using fun j hj ↦ And.intro (hpos j hj) (hyA j hj))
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
    exact forall₂_congr fun j hj ↦ and_iff_right
      (coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hy) hj)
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
