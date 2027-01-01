/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.CharacterProjection
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.LinkageClass
public import TauCeti.QuantumGroups.RootOfUnity.TranslationLattice
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.WeylCharacter
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.BaseChange
import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.LinkageClass
import TauCeti.QuantumGroups.RootOfUnity.Alcove.Translation
import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.BaseChange
import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.WeightBound

/-!
# Translation of a Weyl character off a wall

Let `P` be a finite reduced root datum with weight lattice `M`, Weyl group `W`, a symmetrizer `d`
and a level `ℓ > 0`, and put `ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`). Two weights are linked
if they are in one orbit of the dot action of the level-`ℓ` affine Weyl group (`linkageClass`, for
the lattice `RootPairing.levelLattice`). Its walls are the hyperplanes `⟨· + ρ, β^∨⟩ = n ℓ_β`, where
`⟨ρ, β^∨⟩` is the height of the coroot `β^∨`. So `ρ` need not be a weight.

Let `x` be a weight on no wall, and let `μ` be a weight in the closure of the alcove of `x` which
lies on exactly one wall. Let `s` be the reflection in that wall, and `pr` the projection to the
weights linked to `x` (`RootPairing.weylCharacterProj`). For a Weyl-invariant `f ∈ ℤ[M]` whose
weights `v` satisfy `q(v) ≤ q(x - μ)`, this file proves

`pr (χ(μ) f) = [e^(x - μ)] f · (χ(x) + χ(s ⬝ x))`.

Here `q(v) = ∑_β (⟨v, β^∨⟩ / ℓ_β)²` is the quadratic form of the canonical form of the level-`ℓ`
pairing. It is positive semidefinite, and it vanishes at the weights orthogonal to all coroots, so
it can be degenerate. The root datum need not be irreducible. The formula is an identity in `ℤ[M]`,
and the weights `x`, `μ` and `s ⬝ x` in it need not be dominant.

There are two examples of such an `f`. One is the sum of the `e^y` over the Weyl orbit of `x - μ`.
The other one is the Weyl character `χ(ν)` of the dominant weight `ν` conjugate to `x - μ`. Its
coefficient at `x - μ` is `1`, so

`pr (χ(μ) χ(ν)) = χ(x) + χ(s ⬝ x)`.

For dominant `μ`, this describes the translation of the Weyl module of `μ` to the linkage class of
`x`, on characters. There are no modules in this file.

## Main results

* `RootPairing.IsSymmetrizer.add_mem_linkageClass_levelLattice_iff`: if `q(v) ≤ q(x - μ)`,
  the weight `μ + v` is linked to `x` exactly when it is `x` or `s ⬝ x`.
* `RootPairing.IsSymmetrizer.weylCharacterProj_weylCharacter_mul`: the formula above.
* `RootPairing.IsSymmetrizer.weylCharacterProj_weylCharacter_mul_weightOrbitSum`: its case for the
  orbit sum of `x - μ`.
* `RootPairing.IsSymmetrizer.weylCharacterProj_weylCharacter_mul_weylCharacter`: its case for the
  Weyl character of the dominant weight conjugate to `x - μ`.

## References

* H. H. Andersen, *Tensor products of quantized tilting modules*, Comm. Math. Phys. 149 (1992), §5.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 7.
-/

public section

noncomputable section

open TauCeti TensorProduct

namespace RootPairing.IsSymmetrizer

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [P.IsReduced] [Module.Finite ℤ N] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {b : P.Base} {x μ : M}

include hd

section Wall

variable (hx : ∀ i (m : ℤ), P.coroot' i x + b.flip.height i ≠ m * rootLevel d ℓ i)
  (hμ : ∀ i (m : ℤ), m * rootLevel d ℓ i < P.coroot' i x + b.flip.height i →
    m * rootLevel d ℓ i ≤ P.coroot' i μ + b.flip.height i)
  {j : ι} {n : ℤ} (hn : P.coroot' j μ + b.flip.height j = n * rootLevel d ℓ j)
  (hj : ∀ i (m : ℤ), P.coroot' i μ + b.flip.height i = m * rootLevel d ℓ i →
    i = j ∨ i = P.reflectionPerm j j)
include hx hμ hn hj

/-- **The weights linked to `x` that are near a wall of its alcove.** Let `x` be a weight on no wall
`⟨· + ρ, βᵢ^∨⟩ = m ℓ_i`, where `⟨ρ, βᵢ^∨⟩` is the height of `βᵢ^∨`, and let `μ` be a weight such
that no wall separates `μ` from `x`. Suppose that `μ` lies on the wall `⟨· + ρ, βⱼ^∨⟩ = n ℓ_j`, and
on the walls of no roots other than `±βⱼ`. Let `v` be a weight with `q(v) ≤ q(x - μ)`, for the
positive semidefinite quadratic form `q(v) = ∑ᵢ (⟨v, βᵢ^∨⟩ / ℓ_i)²`, which can be degenerate. Then
`μ + v` is linked to `x` exactly when it is `x` or
`s ⬝ x = x - (⟨x + ρ, βⱼ^∨⟩ - n ℓ_j) βⱼ`, for the reflection `s` in that wall. -/
theorem add_mem_linkageClass_levelLattice_iff [Fintype ι] {v : M}
    (hv : ∑ i, ((P.coroot' i v : ℚ) / rootLevel d ℓ i) ^ 2 ≤
      ∑ i, ((P.coroot' i (x - μ) : ℚ) / rootLevel d ℓ i) ^ 2) :
    μ + v ∈ linkageClass P b (P.levelLattice d ℓ) x ↔ μ + v = x ∨
      μ + v = x - (P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j) • P.root j := by
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : Module.Free ℤ N := inferInstance
  have hd' := (isSymmetrizer_baseChange_iff P ℚ).mpr hd
  have hinj := P.tensorProduct_mk_injective ℚ
  -- the values of the coroots at `1 ⊗ y + ρ` are the integers in the hypotheses
  have hval (i : ι) (y : M) := P.coroot'_baseChange_one_tmul_add_weylVector ℚ b i y
  simp only [eq_intCast, Int.cast_id] at hval
  have key := exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_iff hd' (ℓ := ℓ)
    (ρ := weylVector (P.baseChange ℚ) (b.baseChange ℚ)) (x := 1 ⊗ₜ x) (μ := 1 ⊗ₜ μ) (j := j)
    (n := n) (v := 1 ⊗ₜ v) (fun i ↦ exists_intCast_lt_root'_levelPairing ℓ hd' ⟨_, hval i x⟩)
    (fun i m h ↦ hx i m (by rw [hval] at h; exact_mod_cast h))
    (fun i m h ↦ by rw [hval] at h ⊢; exact_mod_cast hμ i m (by exact_mod_cast h))
    (by rw [hval]; exact_mod_cast hn)
    (fun i m h ↦ by
      rw [baseChange_reflectionPerm]
      exact hj i m (by rw [hval] at h; exact_mod_cast h))
    (by simpa only [← tmul_sub, corootForm_levelPairing_baseChange_one_tmul, algebraMap_int_eq,
      eq_intCast] using hv)
  have hs : (1 : ℚ) ⊗ₜ[ℤ] x - (((P.coroot' j x + b.flip.height j : ℤ) : ℚ) -
      n * rootLevel d ℓ j) • (P.baseChange ℚ).root j =
        1 ⊗ₜ (x - (P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j) • P.root j) := by
    have hc : ((P.coroot' j x + b.flip.height j : ℤ) : ℚ) - n * rootLevel d ℓ j =
        ((P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j : ℤ) : ℚ) := by push_cast; ring
    rw [hc, baseChange_root, Int.cast_smul_eq_zsmul, tmul_sub, tmul_smul]
  rw [hval, hs, ← tmul_add] at key
  rw [mem_linkageClass_levelLattice_iff hd', key]
  exact or_congr hinj.eq_iff hinj.eq_iff

variable [Fintype P.weylGroup]

/-- **Translation of a Weyl character off a wall.** Let `x` be a weight on no wall
`⟨· + ρ, βᵢ^∨⟩ = m ℓ_i`, where `⟨ρ, βᵢ^∨⟩` is the height of `βᵢ^∨`, and let `μ` be a weight such
that no wall separates `μ` from `x`. Suppose that `μ` lies on the wall `⟨· + ρ, βⱼ^∨⟩ = n ℓ_j`, and
on the walls of no roots other than `±βⱼ`. Let `f` be a Weyl-invariant element all of whose weights
`v` satisfy `q(v) ≤ q(x - μ)`, for the positive semidefinite quadratic form
`q(v) = ∑ᵢ (⟨v, βᵢ^∨⟩ / ℓ_i)²`, which can be degenerate. Then the projection of `χ(μ) f` to the
weights linked to `x` is `[e^(x - μ)] f · (χ(x) + χ(s ⬝ x))`, for the reflection `s` in that wall.
The weights `x` and `μ` need not be dominant. -/
theorem weylCharacterProj_weylCharacter_mul [Fintype ι] {f : AddMonoidAlgebra ℤ M}
    (hf : IsWeylInvariant P f)
    (hfv : ∀ v ∈ f.coeff.support, ∑ i, ((P.coroot' i v : ℚ) / rootLevel d ℓ i) ^ 2 ≤
      ∑ i, ((P.coroot' i (x - μ) : ℚ) / rootLevel d ℓ i) ^ 2) :
    weylCharacterProj P b (linkageClass P b (P.levelLattice d ℓ) x) (weylCharacter P b μ * f) =
      f.coeff (x - μ) • (weylCharacter P b x + weylCharacter P b
        (x - (P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j) • P.root j)) := by
  classical
  set c := P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j with hc
  have hcj : P.coroot' j (x - μ) = c := by rw [map_sub, hc]; linarith
  -- `s ⬝ x - μ` is the reflection of `x - μ`, and differs from it
  have hrefl : x - c • P.root j - μ = weylGroup.ofIdx P j • (x - μ) := by
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, hcj, sub_right_comm]
  have hne : x - μ ≠ x - c • P.root j - μ := fun h ↦ by
    rw [hrefl] at h
    have h0 := ofIdx_smul_eq_self_iff.mp h.symm
    rw [hcj, hc] at h0
    exact sub_ne_zero.mpr (hx j n) h0
  have hiff {v : M} (hv : v ∈ f.coeff.support) :
      μ + v ∈ linkageClass P b (P.levelLattice d ℓ) x ↔ v = x - μ ∨ v = x - c • P.root j - μ := by
    rw [hd.add_mem_linkageClass_levelLattice_iff hx hμ hn hj (hfv v hv), ← hc]
    exact or_congr eq_sub_iff_add_eq'.symm eq_sub_iff_add_eq'.symm
  rw [hf.weylCharacterProj_weylCharacter_mul fun w _ ↦
    latticeDotAction_mem_linkageClass hd.smul_mem_levelLattice w]
  calc _ = ∑ v ∈ {x - μ, x - c • P.root j - μ}, f.coeff v • weylCharacter P b (μ + v) := by
        refine Finset.sum_subset (fun v hv ↦ ?_) fun v hv hv' ↦ ?_
        · obtain ⟨hv, hvO⟩ := Finset.mem_filter.mp hv
          simpa using (hiff hv).mp hvO
        · rw [Finset.mem_insert, Finset.mem_singleton] at hv
          have h0 : f.coeff v = 0 := by
            by_contra h0
            have hv0 := Finsupp.mem_support_iff.mpr h0
            exact hv' (Finset.mem_filter.mpr ⟨hv0, (hiff hv0).mpr hv⟩)
          rw [h0, zero_smul]
    _ = _ := by
        rw [Finset.sum_pair hne, add_sub_cancel, add_sub_cancel, hrefl, hf.coeff_smul, smul_add]

/-- **Translation of a Weyl character off a wall, by an orbit sum**: the case of
`RootPairing.IsSymmetrizer.weylCharacterProj_weylCharacter_mul` in which `f` is the sum of the `e^y`
over the Weyl orbit of `x - μ`, under the same hypotheses on `x` and `μ`. The projection of `χ(μ) f`
to the weights linked to `x` is `χ(x) + χ(s ⬝ x)`, for the reflection `s` in the wall of `μ`. -/
theorem weylCharacterProj_weylCharacter_mul_weightOrbitSum [Finite ι] :
    weylCharacterProj P b (linkageClass P b (P.levelLattice d ℓ) x)
        (weylCharacter P b μ * P.weightOrbitSum (x - μ)) =
      weylCharacter P b x + weylCharacter P b
        (x - (P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j) • P.root j) := by
  classical
  have := Fintype.ofFinite ι
  rw [hd.weylCharacterProj_weylCharacter_mul hx hμ hn hj (isWeylInvariant_weightOrbitSum _)
    fun v hv ↦ ?_, coeff_weightOrbitSum_of_mem (self_mem_weylWeightOrbit _), one_smul]
  obtain ⟨w, rfl⟩ : ∃ w : P.weylGroup, w • (x - μ) = v := by
    simpa [coeff_weightOrbitSum] using hv
  have hw := hd.sum_sq_coroot'_smul_div_rootLevel (K := ℚ) (ℓ := ℓ) w (x - μ)
  simp only [algebraMap_int_eq, eq_intCast] at hw
  exact hw.le

/-- **Translation of a Weyl character off a wall, by a Weyl character**: the case of
`RootPairing.IsSymmetrizer.weylCharacterProj_weylCharacter_mul` in which `f` is the Weyl character
`χ(ν)` of a dominant weight `ν = w (x - μ)` conjugate to `x - μ`, under the same hypotheses on `x`
and `μ`. The projection of `χ(μ) χ(ν)` to the weights linked to `x` is `χ(x) + χ(s ⬝ x)`, for the
reflection `s` in the wall of `μ`. Every weight has a dominant conjugate
(`RootPairing.exists_mem_dominantChamber_of_finite_weylGroup`). The weights `x` and `μ` need not be
dominant. -/
theorem weylCharacterProj_weylCharacter_mul_weylCharacter [Finite ι] {w : P.weylGroup}
    (hw : w • (x - μ) ∈ dominantChamber P b) :
    weylCharacterProj P b (linkageClass P b (P.levelLattice d ℓ) x)
        (weylCharacter P b μ * weylCharacter P b (w • (x - μ))) =
      weylCharacter P b x + weylCharacter P b
        (x - (P.coroot' j x + b.flip.height j - n * rootLevel d ℓ j) • P.root j) := by
  have := Fintype.ofFinite ι
  have h1 := coeff_weylCharacter_smul_self hw w⁻¹
  rw [inv_smul_smul] at h1
  rw [hd.weylCharacterProj_weylCharacter_mul hx hμ hn hj (isWeylInvariant_weylCharacter P b _)
    fun v hv ↦ ?_, h1, one_smul]
  have hq := hd.sum_sq_coroot'_smul_div_rootLevel (K := ℚ) (ℓ := ℓ) w (x - μ)
  simp only [algebraMap_int_eq, eq_intCast] at hq
  exact (sum_sq_coroot'_div_rootLevel_le_of_coeff_weylCharacter_ne_zero ℚ
    (hd.rootLevel_reflectionPerm ℓ) (Finsupp.mem_support_iff.mp hv)).trans_eq hq

end Wall

end RootPairing.IsSymmetrizer
