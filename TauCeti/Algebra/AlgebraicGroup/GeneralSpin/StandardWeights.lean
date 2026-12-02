/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.RootDatum
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.StandardWeights
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.StandardWeights
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The standard representations of the dual groups of the general spin groups

The dual group of `GSpin_{2n+1}` is `GSp₂ₙ` (`TauCeti.flip_gspinOddRootDatum`) and that of
`GSpin_{2n}` is `GSO₂ₙ` (`TauCeti.flip_gspinEvenRootDatum`). Both act on a `2n`-dimensional space
preserving a form up to the multiplier `ε₀`, and their standard representations have, in the
coordinates `X = ℤε₁ ⊕ ⋯ ⊕ ℤεₙ ⊕ ℤε₀` of their diagonal tori, the weights

`εᵢ` and `ε₀ - εᵢ`  (`1 ≤ i ≤ n`),

each once (`TauCeti.gspStandardWeights`, `TauCeti.gsoStandardWeights`). These are cocharacters of
the diagonal torus of `GSpin`, and `ε₀` is its central cocharacter `e₀∨`. Writing the
characters of the dual torus as pairs `(y, m)`, the weights are those with `y` of norm one and
`⟨Υ, (y, m)⟩ = 1`, where `Υ = 2ε₀ + ε₁ + ⋯ + εₙ` is the Clifford norm of `GSpin`
(`TauCeti.gspinOddUpsilon`, `TauCeti.gspinEvenUpsilon`). The Weyl group permutes them: on the
first factor it acts as the Weyl group of `Sp₂ₙ` or `SO_{2n}`, which preserves the norm, and
`Υ` pairs to zero with every coroot of `GSpin`.

There are `2n` weights and they sum to `n ε₀`: the determinant of the standard representation of
the dual group is the `n`-th power of the multiplier. Read at the Satake parameter of an
unramified representation `π` of `GSpin`, at which `ε₀ = e₀∨` takes the value of the central
character of `π` along `e₀∨`, this is the rule that the standard transfer of `π` has determinant
`χ_π ^ n`; Satake parameters themselves are not constructed here. For `n = 1`, where
`GSpin₂ = 𝔾ₘ × 𝔾ₘ`, the two weights `ε₁` and `ε₀ - ε₁` give the unordered pair `(σ, σ⁻¹ χ_π)`
attached to a character of `GSpin₂`.

## Main definitions

* `TauCeti.gspStandardWeights`: the weights `εᵢ`, `ε₀ - εᵢ` of the standard representation of
  `GSp₂ₙ`.
* `TauCeti.gsoStandardWeights`: the weights `εᵢ`, `ε₀ - εᵢ` of the standard representation of
  `GSO₂ₙ`.

## Main results

* `TauCeti.mem_gspStandardWeights_iff` and `TauCeti.mem_gsoStandardWeights_iff`: the weights are
  the characters whose first coordinate has norm one and which pair to `1` with `Υ`.
* `TauCeti.weylGroup_smul_mem_gspStandardWeights_iff` and
  `TauCeti.weylGroup_smul_mem_gsoStandardWeights_iff`: the Weyl groups permute the weights.
* `TauCeti.card_gspStandardWeights` and `TauCeti.card_gsoStandardWeights`: the degree is `2n`.
* `TauCeti.sum_gspStandardWeights` and `TauCeti.sum_gsoStandardWeights`: **the determinant is
  `n ε₀`.**

## References

* M. Asgari, *Local L-functions for split spinor groups*, Canad. J. Math. 54 (2002), §2.
* M. Asgari, F. Shahidi, *Generic transfer for general spin groups*, Duke Math. J. 132 (2006),
  §§2–3.
* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1 and §3.2.
-/

public section

open Finset Matrix

namespace TauCeti

universe u

variable (n : ℕ)

/-! ### The standard representation of `GSp₂ₙ` -/

/-- The weights `εᵢ` and `ε₀ - εᵢ` of the standard representation of `GSp₂ₙ`, the dual group of
`GSpin_{2n+1}`, in the character lattice `(ULift (Fin n) →₀ ℤ) × ℤ` of its diagonal torus, the
second factor being `ℤε₀`. -/
noncomputable def gspStandardWeights : Finset ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) :=
  univ.image (fun a ↦ (Finsupp.single a 1, 0)) ∪ univ.image (fun a ↦ (-Finsupp.single a 1, 1))

variable {n}

/-- **The standard weights of `GSp₂ₙ`** are the characters `(y, m)` with `y` of norm one that pair
to `1` with the Clifford norm `Υ = 2ε₀ + ε₁ + ⋯ + εₙ` of `GSpin_{2n+1}`. -/
theorem mem_gspStandardWeights_iff {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔
      ⇑x.1 ⬝ᵥ ⇑x.1 = 1 ∧ (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) x = 1 := by
  obtain ⟨y, m⟩ := x
  simp only [gspStandardWeights, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon]
  constructor
  · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> simp [Finsupp.single_eq_pi_single]
  · rintro ⟨hy, hm⟩
    obtain ⟨a, ha | ha⟩ := mem_signedCoordinateVectors.mp (mem_signedCoordinateVectors_iff.mpr hy)
    · obtain rfl : y = Finsupp.single a 1 :=
        DFunLike.coe_injective (ha.trans (Finsupp.single_eq_pi_single a 1).symm)
      simp only [Finsupp.single_eq_pi_single, Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact .inl ⟨a, rfl, by omega⟩
    · obtain rfl : y = -Finsupp.single a 1 :=
        DFunLike.coe_injective (by rw [ha, Finsupp.coe_neg, Finsupp.single_eq_pi_single])
      simp only [Finsupp.coe_neg, Finsupp.single_eq_pi_single, Pi.neg_apply, sum_neg_distrib,
        Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact .inr ⟨a, rfl, by omega⟩

/-- **The degree of the standard representation of `GSp₂ₙ` is `2n`.** -/
@[simp]
theorem card_gspStandardWeights : #(gspStandardWeights.{u} n) = 2 * n := by
  have hinj : Function.Injective (Finsupp.single · 1 : ULift.{u} (Fin n) → _ →₀ ℤ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [gspStandardWeights, card_union_of_disjoint, card_image_of_injective _ fun a b h ↦
      hinj (Prod.ext_iff.mp h).1,
    card_image_of_injective (f := fun a ↦ (-Finsupp.single a 1, (1 : ℤ))) _ fun a b h ↦
      hinj (neg_injective (Prod.ext_iff.mp h).1),
    card_univ, Fintype.card_ulift, Fintype.card_fin, two_mul]
  simp only [disjoint_left, mem_image, mem_univ, true_and]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact absurd congr(Prod.snd $hb) (by simp)

/-- **The standard representation of `GSp₂ₙ` has determinant `ε₀ ^ n`**: its weights sum to
`n ε₀`, the `n`-th power of the multiplier. -/
@[simp]
theorem sum_gspStandardWeights : ∑ x ∈ gspStandardWeights.{u} n, x = n • (0, 1) := by
  have hinj : Function.Injective (Finsupp.single · 1 : ULift.{u} (Fin n) → _ →₀ ℤ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [gspStandardWeights, sum_union, sum_image fun a _ b _ h ↦ hinj (Prod.ext_iff.mp h).1,
    sum_image fun a _ b _ h ↦ hinj (neg_injective (Prod.ext_iff.mp h).1)]
  · ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd congr(Prod.snd $hb) (by simp)

/-- On the first factor, the reflections of `GSp₂ₙ` are those of `Sp₂ₙ`. -/
@[simp]
theorem gspRootDatum_reflection_fst (i : GLSymplecticFin.RootSubgroupIndex n)
    (x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ) :
    ((gspRootDatum.{u} n).reflection i x).1 =
      (Symplectic.diagonalRootDatum.{u} n).reflection i x.1 := by
  rw [← flip_gspinOddRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinOddRootDatum_coreflection_fst, RootPairing.coreflection_eq_flip_reflection,
    flip_soOddRootDatum]

/-- **The Weyl group of `GSp₂ₙ` permutes the weights of its standard representation.** -/
theorem weylGroup_smul_mem_gspStandardWeights_iff (w : (gspRootDatum.{u} n).weylGroup)
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    w • x ∈ gspStandardWeights.{u} n ↔ x ∈ gspStandardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (gspStandardWeights.{u} n : Set ((ULift.{u} (Fin n) →₀ ℤ) × ℤ))) (fun i x hx ↦ ?_) w
  simp only [mem_coe, mem_gspStandardWeights_iff] at hx ⊢
  constructor
  · rw [gspRootDatum_reflection_fst, Symplectic.dotProduct_self_diagonalRootDatum_reflection]
    exact hx.1
  rw [← flip_gspinOddRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    RootPairing.coreflection_apply, map_sub, map_smul,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coroot, smul_zero, sub_zero]
  exact hx.2

/-! ### The standard representation of `GSO₂ₙ` -/

variable (n) in
/-- The weights `εᵢ` and `ε₀ - εᵢ` of the standard representation of `GSO₂ₙ`, the dual group of
`GSpin_{2n}`, in the character lattice `(Fin n → ℤ) × ℤ` of its diagonal torus, the second factor
being `ℤε₀`. -/
def gsoStandardWeights : Finset ((Fin n → ℤ) × ℤ) :=
  univ.image (fun a ↦ (Pi.single a 1, 0)) ∪ univ.image (fun a ↦ (-Pi.single a 1, 1))

/-- **The standard weights of `GSO₂ₙ`** are the characters `(y, m)` with `y` of norm one that pair
to `1` with the Clifford norm `Υ = 2ε₀ + ε₁ + ⋯ + εₙ` of `GSpin_{2n}`. -/
theorem mem_gsoStandardWeights_iff {x : (Fin n → ℤ) × ℤ} :
    x ∈ gsoStandardWeights n ↔
      x.1 ⬝ᵥ x.1 = 1 ∧ (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) x = 1 := by
  obtain ⟨y, m⟩ := x
  simp only [gsoStandardWeights, mem_union, mem_image, mem_univ, true_and, Prod.mk.injEq,
    gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon]
  constructor
  · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> simp
  · rintro ⟨hy, hm⟩
    obtain ⟨a, rfl | rfl⟩ := mem_signedCoordinateVectors.mp (mem_signedCoordinateVectors_iff.mpr hy)
    · simp only [Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact .inl ⟨a, rfl, by omega⟩
    · simp only [Pi.neg_apply, sum_neg_distrib, Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact .inr ⟨a, rfl, by omega⟩

/-- **The degree of the standard representation of `GSO₂ₙ` is `2n`.** -/
@[simp]
theorem card_gsoStandardWeights : #(gsoStandardWeights n) = 2 * n := by
  have hinj : Function.Injective (Pi.single · 1 : Fin n → Fin n → ℤ) :=
    Pi.single_left_injective one_ne_zero
  rw [gsoStandardWeights, card_union_of_disjoint, card_image_of_injective _ fun a b h ↦
      hinj (Prod.ext_iff.mp h).1,
    card_image_of_injective (f := fun a ↦ (-Pi.single a 1, (1 : ℤ))) _ fun a b h ↦
      hinj (neg_injective (Prod.ext_iff.mp h).1),
    card_univ, Fintype.card_fin, two_mul]
  simp only [disjoint_left, mem_image, mem_univ, true_and]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact absurd congr(Prod.snd $hb) (by simp)

/-- **The standard representation of `GSO₂ₙ` has determinant `ε₀ ^ n`**: its weights sum to
`n ε₀`, the `n`-th power of the multiplier. -/
@[simp]
theorem sum_gsoStandardWeights : ∑ x ∈ gsoStandardWeights n, x = n • (0, 1) := by
  have hinj : Function.Injective (Pi.single · 1 : Fin n → Fin n → ℤ) :=
    Pi.single_left_injective one_ne_zero
  rw [gsoStandardWeights, sum_union, sum_image fun a _ b _ h ↦ hinj (Prod.ext_iff.mp h).1,
    sum_image fun a _ b _ h ↦ hinj (neg_injective (Prod.ext_iff.mp h).1)]
  · ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact absurd congr(Prod.snd $hb) (by simp)

/-- On the first factor, the reflections of `GSO₂ₙ` are those of `SO_{2n}`. -/
@[simp]
theorem gsoRootDatum_reflection_fst (x : DynkinType.TypeDRoot n) (y : (Fin n → ℤ) × ℤ) :
    ((gsoRootDatum n).reflection x y).1 =
      (DynkinType.typeDClassicalRootDatum n).reflection x y.1 := by
  rw [← flip_gspinEvenRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinEvenRootDatum_coreflection_fst, RootPairing.coreflection_eq_flip_reflection,
    DynkinType.flip_typeDClassicalRootDatum]

/-- **The Weyl group of `GSO₂ₙ` permutes the weights of its standard representation.** -/
theorem weylGroup_smul_mem_gsoStandardWeights_iff (w : (gsoRootDatum n).weylGroup)
    {x : (Fin n → ℤ) × ℤ} :
    w • x ∈ gsoStandardWeights n ↔ x ∈ gsoStandardWeights n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (gsoStandardWeights n : Set ((Fin n → ℤ) × ℤ))) (fun i x hx ↦ ?_) w
  simp only [mem_coe, mem_gsoStandardWeights_iff] at hx ⊢
  constructor
  · rw [gsoRootDatum_reflection_fst, DynkinType.dotProduct_self_typeDClassicalRootDatum_reflection]
    exact hx.1
  rw [← flip_gspinEvenRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    RootPairing.coreflection_apply, map_sub, map_smul,
    gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coroot, smul_zero, sub_zero]
  exact hx.2

/-! ### Checks -/

/-- For `GSpin₂ = 𝔾ₘ × 𝔾ₘ` the two weights are `ε₁` and `ε₀ - ε₁`: the pair `(σ, σ⁻¹ χ_π)` of a
character `π` of `GSpin₂`, with product the multiplier `ε₀`. -/
example : gsoStandardWeights 1 = {(Pi.single 0 1, 0), (-Pi.single 0 1, 1)} := by
  decide

/-- For `GSpin₅` the determinant of the standard transfer is the square of the multiplier. -/
example : ∑ x ∈ gspStandardWeights.{0} 2, x = (0, 2) := by
  simp

/-- For `GSpin₃` the determinant of the standard transfer is the multiplier itself. -/
example : ∑ x ∈ gsoStandardWeights 1, x = (0, 1) := by
  simp

end TauCeti
