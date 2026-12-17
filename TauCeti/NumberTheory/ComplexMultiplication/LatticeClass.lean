/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice

import TauCeti.Algebra.Algebra.Operations
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Ideal classes and lattices with complex multiplication

Let `K` be an imaginary quadratic field, oriented by a non-real embedding `σ : K →+* ℂ`, and let `O`
be an order of `K`. By `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_periodPair_lattice_eq`,
every nonzero fractional ideal `I` of `O` gives a lattice `σ(I)`, whose multiplier ring (its left
order `Submodule.leftOrder`) is `σ(O)` when `I` is proper. This file proves that this is a bijection
between the ideal classes of proper fractional ideals and the homothety classes
(`PeriodPair.Homothetic`) of lattices with multiplier ring `σ(O)`:

* two nonzero fractional ideals have the same class exactly when their lattices are homothetic
  (`mk_eq_mk_iff_homothetic`): a homothety `c σ(I) = σ(J)` has `c = σ(x)` for some
  `x ∈ Kˣ`, and then `J = x I`;
* every lattice stable under `σ(O)` is homothetic to `σ(I)` for a fractional ideal `I`
  (`exists_lattice_smul_eq_image`): rescale it to `ℤ + ℤ τ`; a non-real multiplier
  `σ(x) = a + b τ` with `x ∈ O` shows `τ = σ(t)` with `t = (x - a) / b ∈ K`, and `ℤ + ℤ t` is
  stable under `O`, so it is the fractional ideal `O + O t`. When the multiplier ring is exactly
  `σ(O)`, the ideal is proper (`exists_isProper_lattice_smul_eq`).

This is the oriented ideal-lattice dictionary at the level of homothety classes. By
`PeriodPair.weierstrassCurve_smul` homothetic lattices give isomorphic Weierstrass curves.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_eq_spanSingleton_mul_of_lattice_eq_smul`:
  homothetic ideal lattices come from homothetic ideals.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.mk_eq_mk_iff_homothetic`: the ideal
  class is the homothety class of the lattice.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_lattice_smul_eq_image`: every lattice
  stable under `σ(O)` is homothetic to the lattice of a fractional ideal.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_isProper_lattice_smul_eq`: every lattice
  with multiplier ring `σ(O)` is homothetic to the lattice of a proper ideal.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §10.C.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1.
-/

public section

open NumberField FractionalIdeal

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- Membership in a lattice `σ(I)`. -/
private lemma mem_lattice_iff_of_coe_eq {L : PeriodPair}
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} (hL : (L.lattice : Set ℂ) = σ '' I)
    (z : ℂ) : z ∈ L.lattice ↔ ∃ y ∈ I, σ y = z := by
  rw [← SetLike.mem_coe, hL]
  rfl

/-- **Homothetic ideal lattices come from homothetic ideals.** If the lattices `σ(I)` and `σ(J)`
of two fractional ideals satisfy `σ(J) = c σ(I)`, then `J = x I` for an `x ∈ Kˣ` with `σ(x) = c`.
-/
theorem exists_eq_spanSingleton_mul_of_lattice_eq_smul
    {I J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {L L' : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I) (hL' : (L'.lattice : Set ℂ) = σ '' J) (c : ℂˣ)
    (h : L'.lattice = (c • L).lattice) :
    ∃ x : Kˣ, σ x = c ∧ spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = J := by
  have hJ : ∀ z, (∃ y ∈ J, σ y = z) ↔ ∃ w, (∃ y ∈ I, σ y = w) ∧ (c : ℂ) * w = z := fun z ↦ by
    rw [← mem_lattice_iff_of_coe_eq hL', h, PeriodPair.mem_lattice_smul_iff]
    simp only [mem_lattice_iff_of_coe_eq hL]
  -- `σ(I)` contains the nonzero period `ω₁`.
  obtain ⟨y₀, hy₀, hσy₀⟩ := (mem_lattice_iff_of_coe_eq hL _).mp L.ω₁_mem_lattice
  replace hσy₀ : σ y₀ ≠ 0 := hσy₀ ▸ L.ω₁_ne_zero
  obtain ⟨y₁, -, e⟩ := (hJ _).mpr ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
  have hx : σ (y₁ / y₀) = c := by rw [map_div₀, e, mul_div_cancel_right₀ _ hσy₀]
  have hx0 : y₁ / y₀ ≠ 0 := fun h0 ↦ c.ne_zero (by rw [← hx, h0, map_zero])
  refine ⟨Units.mk0 _ hx0, hx, FractionalIdeal.ext fun z ↦ ?_⟩
  rw [mem_singleton_mul, Units.val_mk0]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z', hz', e'⟩ := (hJ _).mpr ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [σ.injective (e'.trans (by rw [map_mul, hx]) : σ z' = σ (y₁ / y₀ * y))] at hz'
  · intro hz
    obtain ⟨_, ⟨y, hy, rfl⟩, e'⟩ := (hJ _).mp ⟨z, hz, rfl⟩
    exact ⟨y, hy, σ.injective (by rw [← e', map_mul, hx])⟩

/-- **The ideal class is the homothety class of the lattice.** Two nonzero fractional ideals have
the same class exactly when their lattices are homothetic. -/
theorem mk_eq_mk_iff_homothetic {I J : O.nonzeroFractionalIdeals} {L L' : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K))
    (hL' : (L'.lattice : Set ℂ) = σ '' (J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    IdealClassMonoid.mk O I = IdealClassMonoid.mk O J ↔ L.Homothetic L' := by
  rw [IdealClassMonoid.mk_eq_mk_iff, PeriodPair.homothetic_def]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Units.map σ.toMonoidHom x, SetLike.coe_injective ?_⟩
    rw [hL', lattice_smul_eq_image_spanSingleton_mul hL x, hx]
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, hx⟩ := exists_eq_spanSingleton_mul_of_lattice_eq_smul hL hL' c hc
    exact ⟨x, hx⟩

/-- **Every lattice stable under `σ(O)` comes from a fractional ideal.** If the multiplier ring of
`L` contains `σ(O)`, then a rescaling of the lattice of `L` is `σ(I)` for a fractional ideal `I` of
`O`. -/
theorem exists_lattice_smul_eq_image (hσ : ¬ ComplexEmbedding.IsReal σ) {L : PeriodPair}
    (hL : O.toSubalgebra.map σ.toIntAlgHom ≤ L.lattice.leftOrder) :
    ∃ I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K,
      ∃ c : ℂˣ, ((c • L).lattice : Set ℂ) = σ '' I := by
  -- An element `x` of `O` with a non-real image.
  obtain ⟨⟨x, hxO⟩, him⟩ :=
    TauCeti.NumberField.exists_im_algebraMap_ne_zero_of_not_isReal O.toSubalgebra hσ
  replace him : (σ x).im ≠ 0 := him
  -- Rescale `L` to the lattice `ℤ + ℤ τ`.
  set c := Units.mk0 L.ω₁⁻¹ (inv_ne_zero L.ω₁_ne_zero)
  set L' := c • L
  have hω₁ : L'.ω₁ = 1 := by simp [L', c, L.ω₁_ne_zero]
  have hmulR : ∀ o ∈ O.toSubalgebra, ∀ z ∈ L'.lattice, σ o * z ∈ L'.lattice := fun o ho ↦ by
    rw [← Submodule.mem_leftOrder_iff, PeriodPair.leftOrder_lattice_smul]
    exact hL ⟨o, ho, rfl⟩
  -- `σ x = a + b τ`, with `b ≠ 0` because `σ x` is not real.
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hmulR x hxO _ L'.ω₁_mem_lattice)
  simp only [hω₁, mul_one] at hab
  have hb : (b : ℂ) ≠ 0 := fun hb ↦ him (by rw [← hab, hb]; simp)
  set t : K := (x - a) / b
  have ht : σ t = L'.ω₂ := by
    simp only [t, map_div₀, map_sub, map_intCast]
    rw [← hab]
    field_simp
    ring
  -- The fractional ideal `O + O t`.
  refine ⟨spanSingleton (nonZeroDivisors O.toSubalgebra) (1 : K) ⊔ spanSingleton _ t, c, ?_⟩
  ext w
  simp only [SetLike.mem_coe, Set.mem_image, mem_spanSingleton_sup_spanSingleton_iff,
    Algebra.smul_def, mul_one, Subtype.exists]
  constructor
  · intro hw
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    refine ⟨m + n * t, ⟨m, intCast_mem _ m, n, intCast_mem _ n, rfl⟩, ?_⟩
    rw [map_add, map_mul, map_intCast, map_intCast, ht, hω₁, mul_one]
  · rintro ⟨_, ⟨o₁, ho₁, o₂, ho₂, rfl⟩, rfl⟩
    rw [map_add, map_mul, ht]
    refine add_mem ?_ (hmulR o₂ ho₂ _ L'.ω₂_mem_lattice)
    simpa [hω₁] using hmulR o₁ ho₁ _ L'.ω₁_mem_lattice

/-- If the lattice `σ(I)` of a fractional ideal has multiplier ring `σ(O)`, then `I` is proper. -/
theorem isProperFractionalIdeal_of_leftOrder_lattice_eq_map
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' I)
    (h : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    O.IsProperFractionalIdeal I := by
  rw [isProperFractionalIdeal_def]
  have hmap : (O.multiplierRing I).map σ = O.toSubalgebra.toSubring.map σ :=
    (toSubring_leftOrder_lattice_eq_map hL).symm.trans
      ((congrArg _ h).trans (SetLike.coe_injective (by simp)))
  rw [← Subring.comap_map_eq_self_of_injective σ.injective (O.multiplierRing I), hmap,
    Subring.comap_map_eq_self_of_injective σ.injective]

/-- **Every lattice with complex multiplication by `O` comes from a proper ideal.** If the
multiplier ring of `L` is `σ(O)`, then a rescaling of the lattice of `L` is `σ(I)` for a proper
fractional ideal `I` of `O`. -/
theorem exists_isProper_lattice_smul_eq (hσ : ¬ ComplexEmbedding.IsReal σ) {L : PeriodPair}
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    ∃ I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K, O.IsProperFractionalIdeal I ∧
      ∃ c : ℂˣ, ((c • L).lattice : Set ℂ) = σ '' I := by
  obtain ⟨I, c, hI⟩ := exists_lattice_smul_eq_image hσ hL.ge
  refine ⟨I, isProperFractionalIdeal_of_leftOrder_lattice_eq_map hI ?_, c, hI⟩
  rw [PeriodPair.leftOrder_lattice_smul, hL]

/-- **The product of an ideal lattice with a CM lattice is a period lattice.** If `σ(O)` maps the
lattice `Λ` of `L` into itself and `σ(I)` is the lattice of `A` for a fractional ideal `I` of `O`,
then `σ(I) Λ` is the lattice of a period pair. -/
theorem exists_periodPair_lattice_eq_mul
    {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {A L : PeriodPair}
    (hA : (A.lattice : Set ℂ) = σ '' I)
    (hL : O.toSubalgebra.map σ.toIntAlgHom ≤ L.lattice.leftOrder) :
    ∃ L' : PeriodPair, L'.lattice = A.lattice * L.lattice := by
  have hσ := not_isReal_of_coe_lattice_eq hA
  -- Up to the factor `c`, `Λ` is the lattice `σ(J)` of a fractional ideal `J`.
  obtain ⟨J, c, hJ⟩ := exists_lattice_smul_eq_image hσ hL
  obtain ⟨P, hP⟩ := exists_periodPair_lattice_eq (finrank_eq_two_of_coe_lattice_eq hA) hσ
    (mul_ne_zero (ne_zero_of_coe_lattice_eq hA) (ne_zero_of_coe_lattice_eq hJ))
  refine ⟨c⁻¹ • P, ?_⟩
  rw [← inv_smul_smul c L, PeriodPair.lattice_smul, PeriodPair.lattice_smul (c • L),
    Submodule.mul_map_mulLeft,
    SetLike.coe_injective (hP.trans (coe_lattice_mul_eq_image_mul hA hJ).symm)]

end NumberFieldOrder

end TauCeti.GlobalNumberFields
