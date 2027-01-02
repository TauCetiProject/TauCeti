/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.OppositeRootGroups.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# The constant in the relation of `SL₂` between opposite root groups

Let `D(X) → G` act on two homomorphisms `x, y : 𝔾ₐ → G` with opposite weights `α` and `α⁻¹`.
For a cocharacter `ψ` of `D(X)`, consider the equation
`x(u) y(v) = y(v / p) ψ(p) x(u / p)` whenever `p = 1 + a u v` is a unit.

Let `B` be a faithfully flat `R`-algebra. Suppose `y(v) t x(u)` determines `v` over the power
series ring of `B ⊗[R] B`, and determines `α(t)` over the Laurent polynomials of each residue
field of `B`. A point `n = x(b) y(c) t x(d)` over `B` that inverts `ψ`, with `⟨α, ψ⟩ = 2`,
gives a unit `a` over the base satisfying the equation. Its image is `-(b c)⁻¹`.
The coordinates `b` and `c` are automatically units. The equation holds over value algebras
in any universe, with the original `y` and the image of `a` as coefficient.

## Main results

* `BialgHom.HasOppositeRootRelation.eq_of_unique_first_coord`: uniqueness of the constant from
  uniqueness of the first coordinate and the two relations over a power series ring.
* `BialgHom.existsUnique_hasOppositeRootRelation_of_faithfullyFlat`: descent of a given
  constant along a faithfully flat algebra when the first coordinate is unique over the power
  series ring of its tensor square.
* `BialgHom.HasConjugationWeight.isUnit_and_isUnit_of_eq_mul`: the unit criterion for `b` and
  `c` for arbitrary weights, using only inversion and uniqueness of a character value with
  nonzero pairing over the Laurent polynomials of each residue field.
* `BialgHom.HasConjugationWeight.existsUnique_units_hasOppositeRootRelation`: descent of the
  unit constant attached to the inverting point.

## References

`TauCeti.Algebra.Group.RankOne.Gauss` gives the one-unit identity underlying
`BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul`, the relation for unit
coordinates. Descent uses Mathlib's `Algebra.IsEffective.eqLocus_includeLeft_includeRight`.

The rank-one formula occurs in [SGA 3, Exposé XX, 2.1–2.2] and [B. Conrad, *Reductive group
schemes*, Theorem 4.2.6]. Here the inverting point is given and no reductivity is required.
-/

public section

open TauCeti.Cocharacter TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti

open AdditiveGroup

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

section Descent

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R}
  {ψ : X →* Multiplicative ℤ}
variable {B : Type*} [CommRing B] [Algebra R B]

/-- **The constant is unique.** If the relation of `SL₂` holds over `B⟦T⟧` with two constants from
`B`, and the point `y(v) t x(u)` determines `v`, then the constants
agree. The two relations may use different cocharacters. -/
theorem _root_.BialgHom.HasOppositeRootRelation.eq_of_unique_first_coord
    {ψ' : X →* Multiplicative ℤ}
    {a a' : B}
    (hfirst : ∀ ⦃v v' u u' : PowerSeries B⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] PowerSeries B)⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          v = v')
    (h : x.HasOppositeRootRelation y (π.cocharacter ψ) (PowerSeries.C a))
    (h' : x.HasOppositeRootRelation y (π.cocharacter ψ') (PowerSeries.C a')) : a = a' := by
  have hu (e : B) : IsUnit (1 + .C e * (1 * .X) : PowerSeries B) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  -- Compare the first coordinates at `u = 1` and `v = T`.
  have key : (↑(hu a).unit⁻¹ * .X : PowerSeries B) = ↑(hu a').unit⁻¹ * .X := by
    have h1 :=
      (BialgHom.hasOppositeRootRelation_iff.mp h 1 .X (hu a).unit (IsUnit.unit_spec _)).symm.trans
        (BialgHom.hasOppositeRootRelation_iff.mp h' 1 .X (hu a').unit (IsUnit.unit_spec _))
    rw [BialgHom.pointsHom_cocharacter, BialgHom.pointsHom_cocharacter] at h1
    exact hfirst h1
  have hunit : (hu a).unit = (hu a').unit :=
    inv_injective (Units.ext (PowerSeries.mul_X_inj.mp key))
  have hden := congrArg Units.val hunit
  simp only [IsUnit.unit_spec, one_mul, add_right_inj] at hden
  exact PowerSeries.C_injective (PowerSeries.mul_X_inj.mp hden)

/-- **Descent of the constant.** Suppose the equation with constant `a : B` holds after every
change of values from a faithfully flat `R`-algebra `B` within its universe.
If `y(v) t x(u)` determines `v` over the power series ring of the tensor square
of `B`, then `a` comes from a unique element of `R`, and the equation holds over every
`R`-algebra in any universe. -/
theorem _root_.BialgHom.existsUnique_hasOppositeRootRelation_of_faithfullyFlat {B : Type v'}
    [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B] {a : B}
    (hfirst : ∀ ⦃v v' u u' : PowerSeries (B ⊗[R] B)⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] PowerSeries (B ⊗[R] B))⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          v = v')
    (h : ∀ (A : Type v') [CommRing A] [Algebra R A] (φ : B →ₐ[R] A),
      x.HasOppositeRootRelation y (π.cocharacter ψ) (φ a)) :
    ∃! a₀ : R, algebraMap R B a₀ = a ∧ ∀ (A : Type w') [CommRing A] [Algebra R A],
      x.HasOppositeRootRelation y (π.cocharacter ψ) (algebraMap R A a₀) := by
  -- The two images of `a` in `B ⊗ B` agree, because the constant is unique there.
  have key : (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) a =
      (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B) a := by
    have hC (φ : B →ₐ[R] B ⊗[R] B) :
        x.HasOppositeRootRelation y (π.cocharacter ψ) (PowerSeries.C (φ a)) := by
      simpa only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, PowerSeries.algebraMap_eq]
        using h (PowerSeries (B ⊗[R] B)) ((IsScalarTower.toAlgHom R (B ⊗[R] B) _).comp φ)
    exact BialgHom.HasOppositeRootRelation.eq_of_unique_first_coord hfirst (hC _) (hC _)
  obtain ⟨a₀, rfl⟩ : a ∈ Set.range (algebraMap R B) := by
    rw [← Algebra.IsEffective.eqLocus_includeLeft_includeRight (.of_faithfullyFlat R B)]
    apply RingHom.mem_eqLocus.mpr
    simpa only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using key
  refine ⟨a₀, ⟨rfl, fun A _ _ ↦ ?_⟩, fun b hb ↦ FaithfulSMul.algebraMap_injective R B hb.1⟩
  have hA : Function.Injective (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) := by
    intro z w hzw
    apply FaithfulSMul.algebraMap_injective A (A ⊗[R] B)
    simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.includeLeft_apply] using hzw
  refine .of_map hA ?_
  -- The universal localization stays in the universe of B, even when A is larger.
  simpa only [AlgHom.commutes] using
    BialgHom.HasOppositeRootRelation.of_localizationAway (a := algebraMap R B a₀)
      (by
        rw [← IsScalarTower.toAlgHom_apply R B]
        exact h _ (IsScalarTower.toAlgHom R B _))
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)

end Descent

section Units

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α β γ : X}
  {ψ : X →* Multiplicative ℤ}
variable {A : Type*} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]
  {n : WithConv (H →ₐ[R] B)} {b c d : B} {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}

/-- If `b` or `c` vanishes after specialization, the point lies in the chart. Inversion
then forces the character values of `ψ(s)` and `ψ(s⁻¹)` to agree whenever the chart
determines this character. -/
private theorem zpow_eq_inv_zpow (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π β)
    (htorus : ∀ ⦃v v' u u' : A⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] A)⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          pointsMulEquiv t γ = pointsMulEquiv t' γ)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x⟪b⟫ * y⟪c⟫ * π.mapDomain t * x⟪d⟫)
    (χ : B →ₐ[R] A) (hχ : χ b = 0 ∨ χ c = 0) (s : Aˣ) :
    s ^ pairing γ ψ = s⁻¹ ^ pairing γ ψ := by
  let r := AlgHom.mapValue χ t
  have hcomm : x⟪χ b⟫ * y⟪χ c⟫ = y⟪χ c⟫ * x⟪χ b⟫ := by
    rcases hχ with hzero | hzero <;> simp only [hzero, ofAdd_zero, map_one, one_mul, mul_one]
  obtain ⟨u, hu⟩ : ∃ u : A, AlgHom.mapValue χ n = y⟪χ c⟫ * π.mapDomain r * x⟪u⟫ := by
    refine ⟨↑(pointsMulEquiv r α)⁻¹ * χ b + χ d, ?_⟩
    simp only [h, map_mul, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, hcomm, ofAdd_add]
    rw [← BialgHom.mapDomain_mapValue_apply, ← mul_assoc, mul_assoc y⟪χ c⟫ (π.mapDomain r)]
    rw [hx.mapDomain_mul_mapDomain, ← charOfPoint_apply_coe, ← pointsMulEquiv_apply,
      Units.mul_inv_cancel_left, ← mul_assoc]
  have key := BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint hn χ s
  rw [pointsHom_oppositeCocharacter, hu] at key
  -- Write both products in chart order.
  have hright : x⟪u⟫ * pointsHom A (π.cocharacter ψ) s =
      pointsHom A (π.cocharacter ψ) s * x⟪↑(s ^ pairing α ψ)⁻¹ * u⟫ := by
    rw [hx.pointsHom_mul_mapDomain, Units.mul_inv_cancel_left]
  rw [mul_assoc, hright, ← mul_assoc, ← mul_assoc, ← mul_assoc] at key
  rw [hy.pointsHom_mul_mapDomain, BialgHom.pointsHom_cocharacter,
    BialgHom.pointsHom_cocharacter] at key
  rw [mul_assoc y⟪χ c⟫, ← map_mul,
    mul_assoc (y⟪_⟫) (π.mapDomain _) (π.mapDomain r), ← map_mul] at key
  have he := htorus key
  simp only [map_mul, _root_.mul_apply, pointsMulEquiv_cocharPoints_symm_zpowersHom] at he
  rwa [mul_comm _ (pointsMulEquiv r γ), mul_right_inj] at he

/-- Let `x` and `y` have weights `α` and `β`. Suppose a character `γ` pairs nontrivially with
`ψ` and `y(v) t x(u)` determines `γ(t)` over the Laurent polynomials of each residue field of
`B`. If `n = x(b) y(c) t x(d)` satisfies `n ψ(T) = ψ(T⁻¹) n`, then `b` and `c` are units. -/
theorem _root_.BialgHom.HasConjugationWeight.isUnit_and_isUnit_of_eq_mul
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β) (hψ : pairing γ ψ ≠ 0)
    (htorus : ∀ m : Ideal B, m.IsMaximal →
      ∀ ⦃v v' u u' : LaurentPolynomial (B ⧸ m)⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] LaurentPolynomial (B ⧸ m))⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          pointsMulEquiv t γ = pointsMulEquiv t' γ)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d))) : IsUnit b ∧ IsUnit c := by
  -- Otherwise one coordinate vanishes in a residue field.
  have hm (m : Ideal B) (hm : m.IsMaximal) : ¬ (b ∈ m ∨ c ∈ m) := fun hbc ↦ by
    let χ : B →ₐ[R] LaurentPolynomial (B ⧸ m) :=
      (IsScalarTower.toAlgHom R (B ⧸ m) _).comp (Ideal.Quotient.mkₐ R m)
    have hker {e : B} (he : e ∈ m) : χ e = 0 := by
      simp [χ, Ideal.Quotient.eq_zero_iff_mem.mpr he]
    have hT := congrArg Units.val (zpow_eq_inv_zpow hx hy (htorus m hm) hn h χ
      (hbc.imp hker hker) (LaurentPolynomial.genericUnit (B ⧸ m)))
    rw [inv_zpow, ← zpow_neg, LaurentPolynomial.genericUnit_zpow_val,
      LaurentPolynomial.genericUnit_zpow_val] at hT
    have := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
    have hexp : pairing γ ψ = -pairing γ ψ := by
      simpa only [LaurentPolynomial.T, AddMonoidAlgebra.single_left_inj one_ne_zero] using hT
    omega
  constructor
  · by_contra hb
    obtain ⟨m, hm', hbm⟩ := exists_max_ideal_of_mem_nonunits hb
    exact hm m hm' (.inl hbm)
  · by_contra hc
    obtain ⟨m, hm', hcm⟩ := exists_max_ideal_of_mem_nonunits hc
    exact hm m hm' (.inr hcm)

end Units

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α : X}
  {ψ : X →* Multiplicative ℤ}

/-- **Descent of the relation of `SL₂`.** Let `x` and `y` have weights `α` and `α⁻¹` with
`⟨α, ψ⟩ = 2`. Suppose a point `x(b) y(c) t x(d)` over a faithfully flat `R`-algebra `B` inverts
`ψ`. Assume `y(v) t x(u)` determines `v` over power series on the tensor square of `B` and
`α(t)` over Laurent polynomials on each residue field of `B`. There is a unique unit `a` of `R`
whose image times `b c` is `-1` and for which the relation holds over every
`R`-algebra in any universe. -/
theorem _root_.BialgHom.HasConjugationWeight.existsUnique_units_hasOppositeRootRelation
    {B : Type v'} [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hfirst : ∀ ⦃v v' u u' : PowerSeries (B ⊗[R] B)⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] PowerSeries (B ⊗[R] B))⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          v = v')
    (htorus : ∀ m : Ideal B, m.IsMaximal →
      ∀ ⦃v v' u u' : LaurentPolynomial (B ⧸ m)⦄
      ⦃t t' : WithConv (MonoidAlgebra R X →ₐ[R] LaurentPolynomial (B ⧸ m))⦄,
        y⟪v⟫ * π.mapDomain t * x⟪u⟫ = y⟪v'⟫ * π.mapDomain t' * x⟪u'⟫ →
          pointsMulEquiv t α = pointsMulEquiv t' α)
    {n t b c d} (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d))) :
    ∃! a : Rˣ, algebraMap R B a * (b * c) = -1 ∧ ∀ (A : Type w') [CommRing A] [Algebra R A],
      x.HasOppositeRootRelation y (π.cocharacter ψ) (algebraMap R A a) := by
  obtain ⟨hb, hc⟩ := hx.isUnit_and_isUnit_of_eq_mul hy (hψ ▸ two_ne_zero) htorus hn h
  have hbc : (-(hb.mul hc).unit⁻¹ : Bˣ) * (b * c) = (-1 : B) := by
    rw [Units.val_neg, neg_mul, IsUnit.val_inv_mul]
  obtain ⟨a, ⟨ha, hrel⟩, -⟩ :=
    BialgHom.existsUnique_hasOppositeRootRelation_of_faithfullyFlat hfirst fun A _ _ φ ↦
      hx.hasOppositeRootRelation_of_eq_mul hy hψ hn h hbc φ
  obtain ⟨a, rfl⟩ : IsUnit a := by
    apply isUnit_of_map_unit (algebraMap R B)
    rw [ha]
    exact Units.isUnit _
  refine ⟨a, ⟨by rw [ha, hbc], hrel⟩, fun a' ha' ↦ Units.ext ?_⟩
  apply FaithfulSMul.algebraMap_injective R B
  rw [ha]
  exact (hb.mul hc).mul_right_cancel (ha'.1.trans hbc.symm)

end TauCeti
