/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.NumberTheory.GaloisRepresentation.ImageHypotheses
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Checks for the image hypotheses on residual representations

These examples test the image hypotheses `MonoidHom.HasBigImage` and
`MonoidHom.IsCyclotomicAbsIrred`, and nonsolvability of the image, on small groups.

* A representation onto `GL₂(𝔽₄)` has nonsolvable image: `SL₂(𝔽₄) ≅ A₅` is not solvable.
* The natural representations of `GL₂(𝔽₅)` and of `SL₂(𝔽₅)`, of order `120`, have big image at
  `5`, and a subgroup of `GL₂(𝔽₅)` with big image at `5` has index dividing `4`.
* A representation by upper triangular matrices, that is with image in the standard Borel
  subgroup, never has big image: the lower unipotent matrix `(1 0; 1 1)` of `SL₂(𝔽_p)` is not
  upper triangular.
* A rank-two representation with image of order `6`, such as the standard representation of
  `S₃` over `𝔽₅`, does not have big image at `5`: `120` does not divide `6`.
* A representation of `G_F` that has a stable line on `G_K` for an intermediate field `K` of
  `F(ζ_p) / F`, such as a representation induced from `G_K` for a quadratic such `K`, is
  not cyclotomically absolutely irreducible at `p`.
* The hypotheses apply to representations of `Field.absoluteGaloisGroup F`, which is
  `Gal(F^alg/F)`.
* For a prime `p ≥ 5` a big image in rank two is nonsolvable, and big image can be checked after
  inflation and after a field extension of the coefficients.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §5.
-/

public section

open Matrix IntermediateField MonoidHom

namespace TauCeti.Examples.NumberTheory.GaloisRepresentation.ImageHypotheses

/-- `5` is prime, so that `ZMod 5` is the field `𝔽₅`. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **A representation onto `GL₂(𝔽₄)` has nonsolvable image**, because `GL₂(𝔽₄)` is not solvable:
`𝔽₄` has more than three elements. -/
theorem not_isSolvable_range_of_surjective_galoisField_two_two {G : Type*} [Group G]
    {ρ : G →* GL (Fin 2) (GaloisField 2 2)} (hρ : Function.Surjective ρ) :
    ¬ Group.IsSolvable ρ.range := by
  rw [MonoidHom.range_eq_top.mpr hρ, Subgroup.topEquiv.isSolvable_congr,
    TauCeti.Matrix.GeneralLinearGroup.isSolvable_fin_two_iff, GaloisField.card 2 2 two_ne_zero]
  omega

/-- `SL₂(𝔽₅)` has order `120`. -/
theorem natCard_specialLinearGroup_fin_two_zmod_five :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 :=
  TauCeti.natCard_SL_fin_two_zmod 5

/-- `GL₂(𝔽₅)` has order `480`, so `SL₂(𝔽₅)` has index `4 = #𝔽₅ˣ` in it. -/
theorem natCard_generalLinearGroup_fin_two_zmod_five : Nat.card (GL (Fin 2) (ZMod 5)) = 480 :=
  (Matrix.card_GL_field (𝔽 := ZMod 5) 2).trans (by simp [Fin.prod_univ_two])

/-- **A subgroup of `GL₂(𝔽₅)` with big image at `5` has index dividing `4`**, since its order is a
multiple of `#SL₂(𝔽₅) = 120`. -/
theorem index_dvd_four_of_hasBigImage {H : Subgroup (GL (Fin 2) (ZMod 5))}
    (h : H.subtype.HasBigImage 5) : H.index ∣ 4 := by
  obtain ⟨m, hm⟩ := h.natCard_dvd
  rw [natCard_specialLinearGroup_fin_two_zmod_five, H.range_subtype] at hm
  have hH := H.card_mul_index
  rw [natCard_generalLinearGroup_fin_two_zmod_five, hm] at hH
  exact ⟨m, by nlinarith⟩

/-- The natural representation of `GL₂(𝔽₅)` has big image at `5`. -/
theorem hasBigImage_id_generalLinearGroup :
    (MonoidHom.id (GL (Fin 2) (ZMod 5))).HasBigImage 5 :=
  hasBigImage_def.2 fun x _ ↦ MonoidHom.mem_range.2 ⟨x, rfl⟩

/-- The natural representation of `SL₂(𝔽₅)` has big image at `5`: its image is `SL₂(𝔽₅)` itself,
since the prime field of `𝔽₅` is `𝔽₅`. -/
theorem hasBigImage_toGL_specialLinearGroup :
    (SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) (ZMod 5) →* GL (Fin 2) (ZMod 5)).HasBigImage 5 :=
  hasBigImage_iff.2 fun A ↦ ⟨A, by simp [ZMod.castHom_self]⟩

/-- **A representation by upper triangular matrices does not have big image.** The lower unipotent
matrix `(1 0; 1 1)` of `SL₂(𝔽_p)` is not a value of such a representation. -/
theorem not_hasBigImage_of_forall_apply_one_zero_eq_zero {G k : Type*} [Group G] [Field k]
    {p : ℕ} [CharP k p] {ρ : G →* GL (Fin 2) k}
    (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ¬ ρ.HasBigImage p := by
  intro h
  let U : SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩
  obtain ⟨g, hg⟩ := hasBigImage_iff.1 h U
  have := hρ g
  rw [hg] at this
  simp [U] at this

/-- **A rank-two image of order `6` is not big at `5`**: the order of a big image is a multiple of
`#SL₂(𝔽₅) = 120`. This applies to the standard representation of `S₃` over `𝔽₅`. -/
theorem not_hasBigImage_five_of_natCard_range_eq_six {G k : Type*} [Group G] [Field k]
    [CharP k 5] {ρ : G →* GL (Fin 2) k} (hρ : Nat.card ρ.range = 6) : ¬ ρ.HasBigImage 5 := by
  intro h
  have := h.natCard_dvd
  rw [natCard_specialLinearGroup_fin_two_zmod_five, hρ] at this
  omega

/-- **A stable line below `F(ζ_p)` excludes cyclotomic absolute irreducibility.** If, for an
intermediate field `K` of the field generated by the `p`-th roots of unity, the restriction of a
rank-two representation `ρbar` of `G_F` to `G_K` has a stable line, then `ρbar` is not
cyclotomically absolutely irreducible at `p`. This is the case of a representation induced from
`G_K` for a quadratic extension `K` of `F` contained in `F(ζ_p)`, such as `F(√p*)` for odd `p`. -/
theorem not_isCyclotomicAbsIrred_of_hasInvariantLine {F k : Type*} [Field F] [Field k]
    {ρbar : Gal(AlgebraicClosure F/F) →* GL (Fin 2) k} {p : ℕ}
    {K : IntermediateField F (AlgebraicClosure F)}
    (hK : K ≤ adjoin F {x : AlgebraicClosure F | x ^ p = 1})
    (h : (ρbar.comp K.fixingSubgroup.subtype).HasInvariantLine) :
    ¬ ρbar.IsCyclotomicAbsIrred p := fun hc ↦
  h.not_isAbsolutelyIrreducible_ofGL (by simp)
    (hc.isAbsolutelyIrreducible_comp_fixingSubgroup hK)

/-- The image hypotheses apply to representations of the absolute Galois group: a rank-two
representation of `G_F` with nonsolvable image is cyclotomically absolutely irreducible at every
`p ≠ 0`. -/
example {F k : Type*} [Field F] [Field k] {p : ℕ} [NeZero p]
    {ρbar : Field.absoluteGaloisGroup F →* GL (Fin 2) k} (h : ¬ Group.IsSolvable ρbar.range) :
    ρbar.IsCyclotomicAbsIrred p :=
  isCyclotomicAbsIrred_of_not_isSolvable_range (by simp) h

/-- For a prime `p ≥ 5` the group `SL₂(𝔽_p)` is perfect, so a big image in rank two is
nonsolvable. -/
example {G k : Type*} [Group G] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 5 ≤ p)
    {ρ : G →* GL (Fin 2) k} (h : ρ.HasBigImage p) : ¬ Group.IsSolvable ρ.range :=
  have : Group.IsPerfect (SpecialLinearGroup (Fin 2) (ZMod p)) :=
    ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (by rw [Nat.card_zmod]; omega)⟩
  h.not_isSolvable_range

/-- Big image of a representation of `Gal(L/F)` over `k` can be checked after inflation to a larger
group and over an extension of `k`. -/
example {G H k K : Type*} [Group G] [Group H] [Field k] [Field K] [Algebra k K] {p : ℕ}
    [CharP k p] [CharP K p] {ρ : G →* GL (Fin 2) k} {f : H →* G} (hf : Function.Surjective f) :
    ((GeneralLinearGroup.map (algebraMap k K)).comp (ρ.comp f)).HasBigImage p ↔
      ρ.HasBigImage p := by
  simp [hf, (algebraMap k K).injective]

end TauCeti.Examples.NumberTheory.GaloisRepresentation.ImageHypotheses
