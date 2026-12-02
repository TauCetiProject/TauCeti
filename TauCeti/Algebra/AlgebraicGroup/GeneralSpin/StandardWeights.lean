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

each once (`TauCeti.gspStandardWeights`, `TauCeti.gsoStandardWeights`). Both are the set
`TauCeti.similitudeStandardWeights` of the characters `(eₐ, 0)` and `(-eₐ, 1)` of `(ι → ℤ) × ℤ`, on
which the degree, the determinant and the description by norms are proved once for every finite
`ι`; for `GSp₂ₙ` it is transported to finitely supported functions. These are cocharacters of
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

* `TauCeti.similitudeStandardWeights`: the characters `(eₐ, 0)` and `(-eₐ, 1)` of `(ι → ℤ) × ℤ`.
* `TauCeti.gspStandardWeights`: the weights `εᵢ`, `ε₀ - εᵢ` of the standard representation of
  `GSp₂ₙ`.
* `TauCeti.gsoStandardWeights`: the weights `εᵢ`, `ε₀ - εᵢ` of the standard representation of
  `GSO₂ₙ`.

## Main results

* `TauCeti.mem_gspStandardWeights` and `TauCeti.mem_gsoStandardWeights`: the weights are
  `(εₐ, 0)` and `(-εₐ, 1)`.
* `TauCeti.mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon` and
  `TauCeti.mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon`: the weights are the
  characters whose first coordinate has norm one and which pair to `1` with `Υ`.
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

/-! ### The weights `εₐ` and `ε₀ - εₐ` -/

section Similitude

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The `2 |ι|` characters `(eₐ, 0)` and `(-eₐ, 1)` of `(ι → ℤ) × ℤ`. In the coordinates
`ε₁, …, εₙ, ε₀` of the diagonal torus of the similitude groups `GSp₂ₙ` and `GSO₂ₙ`, with
`ι` of size `n`, these are the weights `εₐ` and `ε₀ - εₐ` of the standard representation. -/
def similitudeStandardWeights : Finset ((ι → ℤ) × ℤ) :=
  univ.image (Pi.single · 1) ×ˢ {0} ∪ univ.image (-Pi.single · 1) ×ˢ {1}

variable {ι}

/-- The weights `εₐ` and `ε₀ - εₐ` are the characters `(eₐ, 0)` and `(-eₐ, 1)`. -/
theorem mem_similitudeStandardWeights {x : (ι → ℤ) × ℤ} :
    x ∈ similitudeStandardWeights ι ↔
      ∃ a, x = (Pi.single a 1, 0) ∨ x = (-Pi.single a 1, 1) := by
  obtain ⟨y, m⟩ := x
  simp only [similitudeStandardWeights, mem_union, mem_product, mem_image, mem_univ, true_and,
    mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨a, rfl⟩, rfl⟩ | ⟨⟨a, rfl⟩, rfl⟩)
    exacts [⟨a, .inl ⟨rfl, rfl⟩⟩, ⟨a, .inr ⟨rfl, rfl⟩⟩]
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [.inl ⟨⟨a, rfl⟩, rfl⟩, .inr ⟨⟨a, rfl⟩, rfl⟩]

/-- The weights `εₐ` and `ε₀ - εₐ` are the characters `(y, m)` with `y` of norm one and
`y₁ + ⋯ + yₙ + 2m = 1`. -/
theorem mem_similitudeStandardWeights_iff_dotProduct_self_and_sum {x : (ι → ℤ) × ℤ} :
    x ∈ similitudeStandardWeights ι ↔ x.1 ⬝ᵥ x.1 = 1 ∧ ∑ a, x.1 a + 2 * x.2 = 1 := by
  obtain ⟨y, m⟩ := x
  simp only [mem_similitudeStandardWeights, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro ⟨hy, hm⟩
    obtain ⟨a, rfl | rfl⟩ := mem_signedCoordinateVectors.mp
      (mem_signedCoordinateVectors_iff_dotProduct_self_eq_one.mpr hy)
    · simp only [Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact ⟨a, .inl ⟨rfl, by omega⟩⟩
    · simp only [Pi.neg_apply, sum_neg_distrib, Finset.sum_pi_single', mem_univ, ↓reduceIte] at hm
      exact ⟨a, .inr ⟨rfl, by omega⟩⟩

/-- The characters `(eₐ, 0)` and `(-e_b, 1)`, the two halves of
`TauCeti.similitudeStandardWeights`, are distinct: their second coordinates differ. -/
private theorem disjoint_image_prod_zero_image_prod_one :
    Disjoint (univ.image (Pi.single · 1) ×ˢ {0} : Finset ((ι → ℤ) × ℤ))
      (univ.image (-Pi.single · 1) ×ˢ {1}) :=
  disjoint_product.2 (.inr (by simp))

/-- There are `2 |ι|` weights `εₐ` and `ε₀ - εₐ`. -/
@[simp]
theorem card_similitudeStandardWeights :
    #(similitudeStandardWeights ι) = 2 * Fintype.card ι := by
  have hinj : Function.Injective (Pi.single · 1 : ι → ι → ℤ) :=
    Pi.single_left_injective one_ne_zero
  rw [similitudeStandardWeights, card_union_of_disjoint disjoint_image_prod_zero_image_prod_one,
    card_product, card_product, card_singleton, card_singleton, mul_one, mul_one,
    card_image_of_injective _ hinj,
    card_image_of_injective (f := fun a ↦ -Pi.single a 1) _ fun a b h ↦ hinj (neg_injective h),
    card_univ, two_mul]

/-- The weights `εₐ` and `ε₀ - εₐ` sum to `|ι| ε₀`: the `εₐ` cancel. -/
@[simp]
theorem sum_similitudeStandardWeights :
    ∑ x ∈ similitudeStandardWeights ι, x = Fintype.card ι • (0, 1) := by
  have hinj : Function.Injective (Pi.single · 1 : ι → ι → ℤ) :=
    Pi.single_left_injective one_ne_zero
  rw [similitudeStandardWeights, sum_union disjoint_image_prod_zero_image_prod_one, sum_product,
    sum_product]
  ext
  · simp only [sum_singleton, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero]
    rw [sum_image fun a _ b _ h ↦ hinj h, sum_image fun a _ b _ h ↦ hinj (neg_injective h),
      sum_neg_distrib, add_neg_cancel]
  · simp only [sum_singleton, Prod.snd_add, Prod.snd_sum, sum_const_zero, zero_add, sum_const,
      Prod.smul_snd]
    rw [card_image_of_injective _ fun a b h ↦ hinj (neg_injective h), card_univ]

end Similitude

variable (n : ℕ)

/-! ### The standard representation of `GSp₂ₙ` -/

/-- The weights `εᵢ` and `ε₀ - εᵢ` of the standard representation of `GSp₂ₙ`, the dual group of
`GSpin_{2n+1}`, in the character lattice `(ULift (Fin n) →₀ ℤ) × ℤ` of its diagonal torus, the
second factor being `ℤε₀`: the weights `TauCeti.similitudeStandardWeights`, transported from
functions to finitely supported functions. -/
noncomputable def gspStandardWeights : Finset ((ULift.{u} (Fin n) →₀ ℤ) × ℤ) :=
  (similitudeStandardWeights (ULift.{u} (Fin n))).map
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).symm.prodCongr
      (LinearEquiv.refl ℤ ℤ)).toEquiv.toEmbedding

variable {n}

/-- A character is in `TauCeti.gspStandardWeights` exactly when its coordinate function is in
`TauCeti.similitudeStandardWeights`. -/
theorem mem_gspStandardWeights_iff_mem_similitudeStandardWeights
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔ (⇑x.1, x.2) ∈ similitudeStandardWeights (ULift.{u} (Fin n)) :=
  mem_map_equiv

/-- The standard weights of `GSp₂ₙ` are the characters `(εₐ, 0)` and `(-εₐ, 1)`. -/
theorem mem_gspStandardWeights {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔
      ∃ a, x = (Finsupp.single a 1, 0) ∨ x = (-Finsupp.single a 1, 1) := by
  obtain ⟨y, m⟩ := x
  simp only [mem_gspStandardWeights_iff_mem_similitudeStandardWeights,
    mem_similitudeStandardWeights, Prod.mk.injEq, ← DFunLike.coe_fn_eq, Finsupp.coe_neg,
    Finsupp.single_eq_pi_single]

/-- **The standard weights of `GSp₂ₙ`** are the characters `(y, m)` with `y` of norm one that pair
to `1` with the Clifford norm `Υ = 2ε₀ + ε₁ + ⋯ + εₙ` of `GSpin_{2n+1}`. -/
theorem mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon
    {x : (ULift.{u} (Fin n) →₀ ℤ) × ℤ} :
    x ∈ gspStandardWeights.{u} n ↔
      ⇑x.1 ⬝ᵥ ⇑x.1 = 1 ∧ (gspinOddRootDatum.{u} n).toLinearMap (gspinOddUpsilon n) x = 1 := by
  rw [mem_gspStandardWeights_iff_mem_similitudeStandardWeights,
    mem_similitudeStandardWeights_iff_dotProduct_self_and_sum,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon]

/-- The character `εₐ` is a standard weight of `GSp₂ₙ`. -/
@[simp]
theorem single_mem_gspStandardWeights (a : ULift.{u} (Fin n)) :
    (Finsupp.single a 1, 0) ∈ gspStandardWeights.{u} n :=
  mem_gspStandardWeights.2 ⟨a, .inl rfl⟩

/-- The character `ε₀ - εₐ` is a standard weight of `GSp₂ₙ`. -/
@[simp]
theorem neg_single_mem_gspStandardWeights (a : ULift.{u} (Fin n)) :
    (-Finsupp.single a 1, 1) ∈ gspStandardWeights.{u} n :=
  mem_gspStandardWeights.2 ⟨a, .inr rfl⟩

/-- **The degree of the standard representation of `GSp₂ₙ` is `2n`.** -/
@[simp]
theorem card_gspStandardWeights : #(gspStandardWeights.{u} n) = 2 * n := by
  rw [gspStandardWeights, card_map, card_similitudeStandardWeights, Fintype.card_ulift,
    Fintype.card_fin]

/-- **The standard representation of `GSp₂ₙ` has determinant `ε₀ ^ n`**: its weights sum to
`n ε₀`, the `n`-th power of the multiplier. -/
@[simp]
theorem sum_gspStandardWeights : ∑ x ∈ gspStandardWeights.{u} n, x = n • (0, 1) := by
  rw [gspStandardWeights, sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, ← map_sum,
    sum_similitudeStandardWeights, Fintype.card_ulift, Fintype.card_fin, map_nsmul,
    LinearEquiv.prodCongr_apply, map_zero, LinearEquiv.refl_apply]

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
  simp only [mem_coe, mem_gspStandardWeights_iff_dotProduct_self_and_gspinOddUpsilon] at hx ⊢
  rw [gspRootDatum_reflection_fst, Symplectic.dotProduct_self_diagonalRootDatum_reflection,
    ← flip_gspinOddRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinOddRootDatum_toLinearMap_gspinOddUpsilon_coreflection]
  exact hx

/-! ### The standard representation of `GSO₂ₙ` -/

variable (n) in
/-- The weights `εᵢ` and `ε₀ - εᵢ` of the standard representation of `GSO₂ₙ`, the dual group of
`GSpin_{2n}`, in the character lattice `(Fin n → ℤ) × ℤ` of its diagonal torus, the second factor
being `ℤε₀`: the weights `TauCeti.similitudeStandardWeights` for `ι = Fin n`. -/
def gsoStandardWeights : Finset ((Fin n → ℤ) × ℤ) :=
  similitudeStandardWeights (Fin n)

/-- The standard weights of `GSO₂ₙ` are the characters `(εₐ, 0)` and `(-εₐ, 1)`. -/
theorem mem_gsoStandardWeights {x : (Fin n → ℤ) × ℤ} :
    x ∈ gsoStandardWeights n ↔ ∃ a, x = (Pi.single a 1, 0) ∨ x = (-Pi.single a 1, 1) :=
  mem_similitudeStandardWeights

/-- **The standard weights of `GSO₂ₙ`** are the characters `(y, m)` with `y` of norm one that pair
to `1` with the Clifford norm `Υ = 2ε₀ + ε₁ + ⋯ + εₙ` of `GSpin_{2n}`. -/
theorem mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon {x : (Fin n → ℤ) × ℤ} :
    x ∈ gsoStandardWeights n ↔
      x.1 ⬝ᵥ x.1 = 1 ∧ (gspinEvenRootDatum n).toLinearMap (gspinEvenUpsilon n) x = 1 := by
  rw [gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon]
  exact mem_similitudeStandardWeights_iff_dotProduct_self_and_sum

/-- The character `εₐ` is a standard weight of `GSO₂ₙ`. -/
@[simp]
theorem single_mem_gsoStandardWeights (a : Fin n) : (Pi.single a 1, 0) ∈ gsoStandardWeights n :=
  mem_gsoStandardWeights.2 ⟨a, .inl rfl⟩

/-- The character `ε₀ - εₐ` is a standard weight of `GSO₂ₙ`. -/
@[simp]
theorem neg_single_mem_gsoStandardWeights (a : Fin n) :
    (-Pi.single a 1, 1) ∈ gsoStandardWeights n :=
  mem_gsoStandardWeights.2 ⟨a, .inr rfl⟩

/-- **The degree of the standard representation of `GSO₂ₙ` is `2n`.** -/
@[simp]
theorem card_gsoStandardWeights : #(gsoStandardWeights n) = 2 * n := by
  rw [gsoStandardWeights, card_similitudeStandardWeights, Fintype.card_fin]

/-- **The standard representation of `GSO₂ₙ` has determinant `ε₀ ^ n`**: its weights sum to
`n ε₀`, the `n`-th power of the multiplier. -/
@[simp]
theorem sum_gsoStandardWeights : ∑ x ∈ gsoStandardWeights n, x = n • (0, 1) := by
  rw [gsoStandardWeights, sum_similitudeStandardWeights, Fintype.card_fin]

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
  simp only [mem_coe, mem_gsoStandardWeights_iff_dotProduct_self_and_gspinEvenUpsilon] at hx ⊢
  rw [gsoRootDatum_reflection_fst, DynkinType.dotProduct_self_typeDClassicalRootDatum_reflection,
    ← flip_gspinEvenRootDatum, ← RootPairing.coreflection_eq_flip_reflection,
    gspinEvenRootDatum_toLinearMap_gspinEvenUpsilon_coreflection]
  exact hx

/-! ### Checks -/

/-- For `GSpin₂ = 𝔾ₘ × 𝔾ₘ` the two weights are `ε₁` and `ε₀ - ε₁`: the pair `(σ, σ⁻¹ χ_π)` of a
character `π` of `GSpin₂`, with product the multiplier `ε₀`. -/
example : gsoStandardWeights 1 = {(Pi.single 0 1, 0), (-Pi.single 0 1, 1)} := by
  decide

/-- For `GSpin₅` the determinant of the standard transfer is the square of the multiplier. -/
example : ∑ x ∈ gspStandardWeights.{0} 2, x = (0, 2) := by
  simp

/-- For `GSpin₃`, whose dual group is `GSp₂ = GL₂`, the determinant of the standard transfer is the
multiplier itself. -/
example : ∑ x ∈ gspStandardWeights.{0} 1, x = (0, 1) := by
  simp

end TauCeti
