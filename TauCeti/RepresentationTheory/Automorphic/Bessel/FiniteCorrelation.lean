/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Coset.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Logic.Function.Extend
import TauCeti.RepresentationTheory.EquivariantExtension
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Correlation of the finite Bessel vector

Extend a unitary character of a subgroup `H` to the product `H * N` by right `N`-invariance
and by zero elsewhere. The finite Bessel vector at `y` records this extension at `y * a`, with
one coordinate for each coset `aN` in `Z`. Its correlation at `y` and `y * x` unfolds into a
finitely supported conjugacy sum over the cosets of `H ∩ N` in `H`, even when that quotient is
infinite. Neither `H` nor `N` needs to contain the other.

The extension and correlation follow `extendedBesselChar` and `unipotentMass_mul_inner_besselVector`
in `New/Spanning/Frames/BesselVector.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/BesselVector.lean
-/

public noncomputable section

open scoped InnerProductSpace ComplexConjugate Pointwise

namespace MonoidHom

open Subgroup

variable {G : Type*} [Group G] {H N Z : Subgroup G}

/-- The right-`N`-invariant function supported on `H * N` obtained from the unitary character `χ`
using chosen representatives. When `χ` is trivial on `H ∩ N`, its value on `h * n` is `χ h`
for every `h ∈ H` and `n ∈ N`. -/
def besselCharacter (χ : H →* Circle) (N : Subgroup G) : G → ℂ :=
  (Representation.ofLinearCharacter (Circle.toUnits.comp χ)).cosetExtension H.subtype
    (fun _ : Unit ↦ 1) N (fun _ ↦ 1)

private theorem besselCharacter_compatible (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker) :
    (Representation.ofLinearCharacter (Circle.toUnits.comp χ)).CosetCompatible H.subtype
      (fun _ : Unit ↦ 1) N (fun _ ↦ 1) := by
  rw [Representation.cosetCompatible_iff]
  intro u _ _ hu
  have hk : u ∈ χ.ker := hχ (mem_subgroupOf.mpr (by simpa using hu))
  simp [Representation.ofLinearCharacter_apply, MonoidHom.mem_ker.mp hk]

/-- The Bessel character is invariant under right multiplication by a level element. -/
@[simp] theorem besselCharacter_mul_right (χ : H →* Circle) (g : G) {n : G} (hn : n ∈ N) :
    χ.besselCharacter N (g * n) = χ.besselCharacter N g :=
  Representation.cosetExtension_mul_right _ _ _ _ _ g hn

/-- Evaluating the extended Bessel character on the character subgroup recovers `χ`. -/
@[simp] theorem besselCharacter_apply_coe (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (u : H) : χ.besselCharacter N (u : G) = (χ u : ℂ) := by
  simpa [besselCharacter, Representation.ofLinearCharacter_apply] using
    Representation.cosetExtension_mul_map _ _ _ _ _ (besselCharacter_compatible χ hχ) u ()

/-- Translating the extended Bessel character on the left by `u ∈ H` multiplies its values by
`χ u`. -/
theorem besselCharacter_mul_left (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (u : H) (g : G) :
    χ.besselCharacter N ((u : G) * g) = (χ u : ℂ) * χ.besselCharacter N g := by
  simpa [besselCharacter, Representation.ofLinearCharacter_apply] using
    Representation.cosetExtension_mul_left _ _ _ _ _ (besselCharacter_compatible χ hχ) u g

/-- The extended Bessel character vanishes off `H * N`. -/
theorem besselCharacter_eq_zero_of_notMem (χ : H →* Circle) {g : G}
    (hg : g ∉ (H : Set G) * (N : Set G)) : χ.besselCharacter N g = 0 := by
  apply Representation.cosetExtension_eq_zero_of_not_exists
  rintro ⟨u, _, hu⟩
  have hk : (u : G)⁻¹ * g ∈ N := by simpa using QuotientGroup.eq.mp hu
  exact hg (Set.mem_mul.mpr ⟨u, u.property, _, hk, by simp⟩)

/-- On a coset `u N` with `u ∈ H`, the Bessel character takes the value `χ u`. -/
theorem besselCharacter_eq_of_inv_mul_mem (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    {u : H} {g : G} (hug : (u : G)⁻¹ * g ∈ N) : χ.besselCharacter N g = (χ u : ℂ) :=
  calc χ.besselCharacter N g = χ.besselCharacter N ((u : G) * ((u : G)⁻¹ * g)) := by
        rw [mul_inv_cancel_left]
    _ = (χ u : ℂ) := by rw [χ.besselCharacter_mul_right _ hug, χ.besselCharacter_apply_coe hχ]

/-- The values of the Bessel character have norm at most `1`. -/
theorem norm_besselCharacter_le_one (χ : H →* Circle) (N : Subgroup G) (g : G) :
    ‖χ.besselCharacter N g‖ ≤ 1 := by
  rw [besselCharacter, Representation.cosetExtension_def]
  exact mem_closedBall_zero_iff.1 (Function.extend_mem (S := fun _ ↦ Metric.closedBall (0 : ℂ) 1) _
    (fun _ ↦ by simp [Representation.ofLinearCharacter_apply]) (fun _ ↦ by simp) _)

/-- The finite Bessel vector, with one coordinate for each left coset of `N ∩ Z` in `Z`.
Inverting the representatives identifies these with the right cosets indexing the right
translates of the Bessel character. -/
def finiteBesselVector (χ : H →* Circle) (N Z : Subgroup G) (y : G) :
    EuclideanSpace ℂ (Z ⧸ N.subgroupOf Z) :=
  WithLp.toLp 2 <| Quotient.lift (fun a : Z ↦ χ.besselCharacter N (y * (a : G)))
    fun a b hab ↦ by
      have hm : (a : G)⁻¹ * b ∈ N := by
        simpa only [QuotientGroup.leftRel_apply, mem_subgroupOf, Subgroup.coe_mul,
          Subgroup.coe_inv] using hab
      rw [← χ.besselCharacter_mul_right (y * (a : G)) hm]
      simp [mul_assoc]

/-- Evaluate a Bessel coordinate using any representative of its coset. -/
@[simp] theorem finiteBesselVector_mk (χ : H →* Circle) (y : G) (a : Z) :
    χ.finiteBesselVector N Z y (QuotientGroup.mk a) = χ.besselCharacter N (y * (a : G)) := (rfl)

/-- Evaluate a Bessel coordinate at an arbitrary coset using its chosen representative. -/
theorem finiteBesselVector_apply (χ : H →* Circle) (y : G) (a : Z ⧸ N.subgroupOf Z) :
    χ.finiteBesselVector N Z y a = χ.besselCharacter N (y * (a.out : G)) := by
  rw [← finiteBesselVector_mk χ y a.out, QuotientGroup.out_eq']

/-- The conjugacy summand on the character subgroup's quotient. For the coset represented by
`b`, retain the translated point `b⁻¹ * y` only when it belongs to `Z`, and evaluate the
extended Bessel character on `x` conjugated by that point. -/
def besselConjugacyTerm (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker) (hNZ : N ⊓ H ≤ Z)
    (y x : G) : H ⧸ N.subgroupOf H → ℂ :=
  Quotient.lift (fun b : H ↦
    (Z : Set G).indicator (fun z ↦ χ.besselCharacter N (z * x * z⁻¹)) ((b : G)⁻¹ * y))
    fun a b hab ↦ by
      let k : H := a⁻¹ * b
      have hn : k ∈ N.subgroupOf H := QuotientGroup.leftRel_apply.mp hab
      have hk : (k : G) ∈ Z := hNZ ⟨hn, k.property⟩
      have he : (b : G)⁻¹ * y = (k : G)⁻¹ * ((a : G)⁻¹ * y) := by simp [k, mul_assoc]
      rw [he]
      have hm := Z.mul_mem_cancel_left (Z.inv_mem hk) (y := (a : G)⁻¹ * y)
      by_cases hz : (a : G)⁻¹ * y ∈ Z
      · rw [Set.indicator_of_mem (hm.mpr hz), Set.indicator_of_mem hz]
        have hconj := χ.besselCharacter_mul_left hχ k⁻¹ ((a : G)⁻¹ * y * x * ((a : G)⁻¹ * y)⁻¹)
        rw [← χ.besselCharacter_mul_right _ hn] at hconj
        simpa [Subgroup.coe_inv, mul_inv_rev, mul_assoc, MonoidHom.mem_ker.mp (hχ hn)] using
          hconj.symm
      · rw [Set.indicator_of_notMem (mt hm.mp hz), Set.indicator_of_notMem hz]

/-- Evaluate the conjugacy summand using any representative of its coset. -/
@[simp] theorem besselConjugacyTerm_mk (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (hNZ : N ⊓ H ≤ Z) (y x : G) (b : H) :
    χ.besselConjugacyTerm hχ hNZ y x (QuotientGroup.mk b) =
      (Z : Set G).indicator (fun z ↦ χ.besselCharacter N (z * x * z⁻¹)) ((b : G)⁻¹ * y) := (rfl)

/-- Evaluate the conjugacy summand at an arbitrary coset using its chosen representative. -/
theorem besselConjugacyTerm_apply (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (hNZ : N ⊓ H ≤ Z) (y x : G) (b : H ⧸ N.subgroupOf H) :
    χ.besselConjugacyTerm hχ hNZ y x b =
      (Z : Set G).indicator (fun z ↦ χ.besselCharacter N (z * x * z⁻¹)) ((b.out : G)⁻¹ * y) := by
  rw [← besselConjugacyTerm_mk χ hχ hNZ y x b.out, QuotientGroup.out_eq']

-- A contributing coset in `H` gives a coordinate in `Z` via left translation by `y⁻¹`.
private def besselCoset (y : G) (b : {b : H ⧸ N.subgroupOf H // (b.out : G)⁻¹ * y ∈ Z}) :
    Z ⧸ N.subgroupOf Z :=
  QuotientGroup.mk ⟨((b.val.out : G)⁻¹ * y)⁻¹, Z.inv_mem b.property⟩

private theorem besselCoset_injective (y : G) :
    Function.Injective (besselCoset (H := H) (N := N) (Z := Z) y) := by
  intro b c h
  have hm := QuotientGroup.eq.mp h
  apply Subtype.ext
  exact QuotientGroup.eq_of_out_inv_mul_out_mem (by
    simpa [besselCoset, mem_subgroupOf, mul_inv_rev, mul_assoc] using hm)

private theorem mem_range_besselCoset (hNZ : N ≤ Z) (y : G) (a : Z ⧸ N.subgroupOf Z)
    (ha : y * (a.out : G) ∈ (H : Set G) * (N : Set G)) :
    a ∈ Set.range (besselCoset (H := H) y) := by
  obtain ⟨b, hb⟩ := QuotientGroup.exists_out_inv_mul_mem ha
  have hbZ : (b.out : G)⁻¹ * y ∈ Z := by
    simpa [mul_assoc] using Z.mul_mem (hNZ hb) (Z.inv_mem a.out.property)
  refine ⟨⟨b, hbZ⟩, Eq.trans (QuotientGroup.eq.mpr ?_) (QuotientGroup.out_eq' a)⟩
  simpa [besselCoset, mem_subgroupOf, mul_assoc] using hb

private theorem besselConjugacyTerm_support_subset (χ : H →* Circle)
    (hχ : N.subgroupOf H ≤ χ.ker) (hNZ : N ⊓ H ≤ Z) (y x : G) :
    Function.support (χ.besselConjugacyTerm hχ hNZ y x) ⊆
      {b | (b.out : G)⁻¹ * y ∈ Z} := by
  intro b hb
  by_contra hn
  have hn' : (b.out : G)⁻¹ * y ∉ Z := hn
  exact hb ((χ.besselConjugacyTerm_apply hχ hNZ y x b).trans (Set.indicator_of_notMem hn' _))

/-- Only finitely many cosets can contribute to the conjugacy sum when the level has finite
index in `Z`; no finiteness of `H / (H ∩ N)` is required. -/
theorem besselConjugacyTerm_hasFiniteSupport (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (hNZ : N ⊓ H ≤ Z) [Finite (Z ⧸ N.subgroupOf Z)] (y x : G) :
    (χ.besselConjugacyTerm hχ hNZ y x).HasFiniteSupport := by
  let : Finite {b : H ⧸ N.subgroupOf H // (b.out : G)⁻¹ * y ∈ Z} :=
    Finite.of_injective _ (besselCoset_injective (Z := Z) y)
  exact (Set.toFinite _).subset (besselConjugacyTerm_support_subset χ hχ hNZ y x)

-- Evaluate both coordinates on the representative for which `y * a = b.out`.
private theorem besselCorrelation_term (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker)
    (hNZ : N ⊓ H ≤ Z) (y x : G) (b : {b : H ⧸ N.subgroupOf H // (b.out : G)⁻¹ * y ∈ Z}) :
    χ.finiteBesselVector N Z (y * x) (besselCoset y b) *
      conj (χ.finiteBesselVector N Z y (besselCoset y b)) = χ.besselConjugacyTerm hχ hNZ y x b := by
  let z := (b.val.out : G)⁻¹ * y
  have he : y * x * z⁻¹ = (b.val.out : G) * (z * x * z⁻¹) := by simp [z, mul_assoc]
  have hbase : y * z⁻¹ = (b.val.out : G) := by simp [z, mul_inv_rev]
  rw [besselConjugacyTerm_apply, Set.indicator_of_mem b.property]
  simp only [besselCoset, finiteBesselVector_mk]
  rw [he, hbase, χ.besselCharacter_mul_left hχ, χ.besselCharacter_apply_coe hχ,
    mul_right_comm (χ b.val.out : ℂ)]
  simp only [Circle.coe_mul_conj, one_mul, z]

/-- Unfold the pointwise Bessel correlation as a finitely supported sum over the cosets of
`H ∩ N` in `H`. Only the cosets whose inverse sends `y` into `Z` contribute. -/
theorem inner_finiteBesselVector (χ : H →* Circle) (hχ : N.subgroupOf H ≤ χ.ker) (hNZ : N ≤ Z)
    [Fintype (Z ⧸ N.subgroupOf Z)] (y x : G) :
    ⟪χ.finiteBesselVector N Z y, χ.finiteBesselVector N Z (y * x)⟫_ℂ =
      ∑ᶠ b : H ⧸ N.subgroupOf H, χ.besselConjugacyTerm hχ (inf_le_left.trans hNZ) y x b := by
  let s := {b : H ⧸ N.subgroupOf H | (b.out : G)⁻¹ * y ∈ Z}
  let f : Z ⧸ N.subgroupOf Z → ℂ := fun a ↦
    χ.finiteBesselVector N Z (y * x) a * conj (χ.finiteBesselVector N Z y a)
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  calc
    ∑ a, f a = ∑ᶠ a, f a := (finsum_eq_sum_of_fintype _).symm
    _ = ∑ᶠ a ∈ Set.range (besselCoset y : s → _), f a := by
      rw [← finsum_mem_univ f]
      apply finsum_mem_inter_support_eq'
      intro a ha
      refine iff_of_true (Set.mem_univ _) (mem_range_besselCoset hNZ y a ?_)
      have hbase : χ.finiteBesselVector N Z y a ≠ 0 := by
        intro h
        exact ha (by simp [f, h])
      rw [finiteBesselVector_apply] at hbase
      exact not_not.mp (mt (χ.besselCharacter_eq_zero_of_notMem (N := N)) hbase)
    _ = ∑ᶠ b : s, f (besselCoset y b) := finsum_mem_range (besselCoset_injective y)
    _ = ∑ᶠ b : s, χ.besselConjugacyTerm hχ (inf_le_left.trans hNZ) y x b :=
      finsum_congr (besselCorrelation_term χ hχ (inf_le_left.trans hNZ) y x)
    _ = _ := by
      rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def]
      rw [Set.indicator_eq_self.2 (besselConjugacyTerm_support_subset χ hχ _ y x)]

end MonoidHom
