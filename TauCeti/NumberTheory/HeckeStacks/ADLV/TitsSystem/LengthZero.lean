/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.LengthZero
public import TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.Reduction

/-!
# Deligne–Lusztig reduction with elements of length zero

Let `(I, N)` be a Tits system in a group `G`, let `ι : G →* H` be a homomorphism, and let `τ` be an
element of `H` normalizing `ι(I)`. Let `σ` be an endomorphism of `H` for which `Ad(τ) ∘ σ`
restricts to an automorphism `σ'` of `G` preserving `I` and `N`. This file proves the recursion for
nonemptiness of affine Deligne–Lusztig point loci at level `ι(I)` in the group `H` and for elements
of the coset `ι(N) τ`: with `x = ι(n) τ` and a representative `y = ι(r)` of a simple reflection,
the loci of `x`, `y x` and `y x σ(y)` are related as in a Tits system.

This is the form needed for the group `H` of points of a reductive group over the completion of the
maximal unramified extension of a local field. There `G` is the kernel of the Kottwitz
homomorphism, with its affine Tits system, and every element of the Iwahori–Weyl group of `H` is
represented by some `ι(n) τ` with `τ` of length zero. The length of `ι(n) τ` is that of `n`.

## Main results

* `TauCeti.TitsSystem.affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_add_two`: the
  recursion when the length drops by two.
* `TauCeti.TitsSystem.affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_eq`: invariance of
  nonemptiness when the length is preserved.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Proposition 2.5.2 and Corollary 2.5.3.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, Proposition 3.3.
-/

public section

open TauCeti.ADLV

namespace TauCeti.TitsSystem

variable {G H : Type*} [Group G] [Group H] (T : TitsSystem G) {ι : G →* H} {σ : H →* H}
  (σ' : G ≃* G) (hB : T.subgroupB.map (σ' : G →* G) = T.subgroupB)
  (hN : T.subgroupN.map (σ' : G →* G) = T.subgroupN) {τ : H}

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

local notation "φ" => T.weylEquiv T σ' hB hN

include hB hN

/-- If `y` and `n` represent `s` and `w`, then `y (ι(n) τ) σ(y)` is `ι(n') τ` for the
representative `n'` of `s w σ'(s)`. -/
private theorem exists_mk_eq_and_map_mul_eq (hσ : ∀ g, ι (σ' g) = τ * σ (ι g) * τ⁻¹)
    (r n : T.subgroupN) :
    ∃ m : T.subgroupN, (QuotientGroup.mk m : T.WeylGroup) =
        QuotientGroup.mk r * QuotientGroup.mk n * φ (QuotientGroup.mk r) ∧
      ι m * τ = ι r * (ι n * τ) * σ (ι r) := by
  refine ⟨r * n * ⟨σ' r, hN.le (Subgroup.mem_map_of_mem _ r.property)⟩, by simp, ?_⟩
  simp [hσ, mul_assoc]

/-- **The recursion for nonemptiness, with elements of length zero.** Let `x = ι(n) τ` with
`n ∈ N`, and let `y = ι(r)` for a representative `r ∈ N` of a simple reflection `s`. If the
twisted conjugation `w ↦ s w σ'(s)` of the class `w` of `n` lowers the length by two, then
the locus of `x` is nonempty exactly when the locus of `y x` or the locus of `y x σ(y)` is. -/
theorem affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_add_two
    (hσ : ∀ g, ι (σ' g) = τ * σ (ι g) * τ⁻¹)
    (hτ : τ ∈ Subgroup.normalizer (T.subgroupB.map ι : Set H)) (b : H) {r n : T.subgroupN}
    (hr : QuotientGroup.mk r ∈ T.simple)
    (hn : ℓ (QuotientGroup.mk r * QuotientGroup.mk n * φ (QuotientGroup.mk r)) + 2 =
      ℓ (QuotientGroup.mk n)) :
    (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι n * τ)).Nonempty ↔
      (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι r * (ι n * τ))).Nonempty ∨
        (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b
          (ι r * (ι n * τ) * σ (ι r))).Nonempty := by
  obtain ⟨m, hm, hmτ⟩ := T.exists_mk_eq_and_map_mul_eq σ' hB hN hσ r n
  rw [← hmτ, ← mul_assoc, ← map_mul, ← Subgroup.coe_mul]
  simp_rw [ADLV.affineDeligneLusztigPoints_mul_nonempty_iff (σ' := (σ' : G →* G)) hσ hτ,
    ← affineDeligneLusztigPoints_mk, hm, QuotientGroup.mk_mul,
    T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two σ' hB hN _ hr hn, and_or_left,
    exists_or]

/-- **Length-preserving conjugation, with elements of length zero.** Let `x = ι(n) τ` with
`n ∈ N`, and let `y = ι(r)` for a representative `r ∈ N` of a simple reflection `s`. If the
twisted conjugation `w ↦ s w σ'(s)` of the class `w` of `n` preserves the length, then the locus of
`x` is nonempty exactly when the locus of `y x σ(y)` is. -/
theorem affineDeligneLusztigPoints_mul_nonempty_iff_of_wordLength_eq
    (hσ : ∀ g, ι (σ' g) = τ * σ (ι g) * τ⁻¹)
    (hτ : τ ∈ Subgroup.normalizer (T.subgroupB.map ι : Set H)) (b : H) {r n : T.subgroupN}
    (hr : QuotientGroup.mk r ∈ T.simple)
    (hn : ℓ (QuotientGroup.mk r * QuotientGroup.mk n * φ (QuotientGroup.mk r)) =
      ℓ (QuotientGroup.mk n)) :
    (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι n * τ)).Nonempty ↔
      (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b
        (ι r * (ι n * τ) * σ (ι r))).Nonempty := by
  obtain ⟨m, hm, hmτ⟩ := T.exists_mk_eq_and_map_mul_eq σ' hB hN hσ r n
  rw [← hmτ]
  simp_rw [ADLV.affineDeligneLusztigPoints_mul_nonempty_iff (σ' := (σ' : G →* G)) hσ hτ,
    ← affineDeligneLusztigPoints_mk, hm,
    T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_eq σ' hB hN _ hr hn]

end TauCeti.TitsSystem
