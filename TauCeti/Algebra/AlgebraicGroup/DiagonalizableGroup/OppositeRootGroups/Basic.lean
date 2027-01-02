/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.OppositeRootRelation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.Group.RankOne.Gauss
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.AdjoinRoot.FaithfullyFlat

/-!
# The relation of `SL₂` between opposite root groups

Let `G` be an affine group over a commutative ring `R`, and let a diagonalizable group `D(X) → G`
normalize two homomorphisms `x`, `y : 𝔾ₐ → G` through characters `α` and `α⁻¹`. Let `ψ` be a
cocharacter of `D(X)` with `⟨α, ψ⟩ = 2`. We show that `x`, `y` and `ψ` satisfy the relation

`x(u) y(v) = y(v / p) ψ(p) x(u / p)`, for `p = 1 + a u v` a unit,

on points with values in every `B`-algebra, as soon as some point `n = x(b) y(c) t x(d)` of `G` over
an `R`-algebra `B`, with `b`, `c` units and `t` in `D(X)`, inverts `ψ`. This means that
`n ψ(T) n⁻¹ = ψ(T)⁻¹` at the generic point `T` of `𝔾ₘ`, so that `n ψ(s) n⁻¹ = ψ(s)⁻¹` for the units
`s` of every `B`-algebra. The constant is `a = -(b c)⁻¹`. For the two root groups of `SL₂` and its
diagonal torus one can take `n = x(1) y(-1) x(1)`, and the constant is `1`. The base ring is
arbitrary, and `G` need not be smooth or reductive.

After moving `t` to the right and cancelling it, conjugate the remaining product by `ψ(s)`.
This gives the equation for one pair `(u, v)` with an extra scalar on the last parameter of `x`.
A second conjugation gives the same equation when `v` is a unit and `p⁻¹` and `c p / v` are squares.
Square roots exist after a faithfully flat extension. Since `V` is a nonzerodivisor in
`B[U, V][(1 + a U V)⁻¹]`, the equation extends to all `v`. Setting `v = 0` shows that the extra
scalar leaves the points of `x` unchanged.

## Main results

* `BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul`: the relation from a point `n`.
* `BialgHom.HasOppositeRootRelation.pairing_eq_neg`: conversely, if `x` and `y` have the weights `α`
  and `β` and satisfy the relation over an infinite field, with a nonzero constant, and if `x` is
  injective on the points over this field, then `⟨β, ψ⟩ = -⟨α, ψ⟩` for every `ψ`.

## References

For the root groups of a reductive group of semisimple rank one, the relation is
[SGA 3, Exposé XX, Théorème 2.1] and formula (4.2.1) of [B. Conrad, *Reductive group schemes*,
Theorem 4.2.6]. The form with a constant `a` is that of [SGA 3, Exposé XX, Proposition 2.2], where
it is proved from the open cell by functional equations. Here a point that inverts the cocharacter
takes the place of the open cell.
-/

public section

open TauCeti.AdditiveGroup WithConv

universe u v w

namespace TauCeti

open Cocharacter DiagonalizableGroup

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

open BialgHom (OppositeRootRelationAt oppositeRootRelationAt_iff)

section Points

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α : X}
  {ψ : X →* Multiplicative ℤ}
variable {A : Type*} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

variable {n : WithConv (H →ₐ[R] B)} {a b c d : B}

/-- The equation when `v` is a unit, up to a factor. -/
private theorem rel_of_isUnit (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x⟪b⟫ * y⟪c⟫ * x⟪d⟫) (ha : a * (b * c) = -1) (φ : B →ₐ[R] A) (u : A) (v p : Aˣ)
    (hp : (p : A) = 1 + φ a * (u * v)) :
    OppositeRootRelationAt x y (π.cocharacter ψ) (φ (-(c * a * d))) u v p := by
  have hc : IsUnit c := .of_mul_eq_one (-(a * b)) (by linear_combination -ha)
  -- Adjoin square roots of `p⁻¹` and `c p v⁻¹`. Both extensions are injective.
  obtain ⟨A₁, _, _, _, _, s, hs⟩ :=
    exists_faithfullyFlat_finitePresentation_pow_eq (↑p⁻¹ : A) two_ne_zero
  obtain ⟨A₂, _, _, _, _, w, hw⟩ := exists_faithfullyFlat_finitePresentation_pow_eq
    (algebraMap A A₁ (φ c * p * ↑v⁻¹)) two_ne_zero
  let := Algebra.compHom A₂ (algebraMap A A₁)
  let := Algebra.compHom A₂ (algebraMap R A)
  have : IsScalarTower A A₁ A₂ := .of_algebraMap_eq' (Algebra.compHom_algebraMap_eq _ _)
  have : IsScalarTower R A A₂ := .of_algebraMap_eq' (Algebra.compHom_algebraMap_eq _ _)
  have := Module.FaithfullyFlat.trans A A₁ A₂
  let ι := IsScalarTower.toAlgHom R A A₂
  have hι : Function.Injective ι := by
    rw [IsScalarTower.coe_toAlgHom']
    exact FaithfulSMul.algebraMap_injective A A₂
  have hι_apply (e : A) : ι e = algebraMap A₁ A₂ (algebraMap A A₁ e) := by
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply A A₁ A₂]
  replace hs : algebraMap A₁ A₂ s ^ 2 = ι ↑p⁻¹ := by rw [hι_apply, ← hs, map_pow]
  rw [← hι_apply] at hw
  have hsu := (isUnit_pow_iff two_ne_zero).mp (hs ▸ p⁻¹.isUnit.map ι)
  have hwu := (isUnit_pow_iff two_ne_zero).mp
    (hw ▸ (((hc.map φ).mul p.isUnit).mul v⁻¹.isUnit).map ι)
  refine .of_map hι ?_
  let χ := ι.comp φ
  have hcell : AlgHom.mapValue χ n = x⟪χ b⟫ * y⟪((hc.map χ).unit : A₂)⟫ * x⟪χ d⟫ := by
    simp only [h, map_mul, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, IsUnit.unit_spec]
  have key := gauss_of_inverts_of_sq (x := fun a ↦ x⟪a⟫) (y := fun a ↦ y⟪a⟫)
    (fun a a' ↦ by simp only [ofAdd_add, map_mul]) (fun s a ↦ by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, hx.pointsHom_mul_mapDomain, hψ]
      norm_cast)
    (fun s a ↦ by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, hy.pointsHom_mul_mapDomain, pairing_inv_left,
        hψ, zpow_neg]
      norm_cast)
    (fun r ↦ by
      rw [← hcell, BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint hn χ,
        pointsHom_oppositeCocharacter])
    (a := χ a) (by simpa using congrArg χ ha) (ι u) (Units.map ι.toMonoidHom v)
    (Units.map ι.toMonoidHom p) hsu.unit hwu.unit (by simpa [χ] using congrArg ι hp)
    (Units.ext (by simpa using hs)) (Units.ext (by simpa [χ] using hw))
  simpa [oppositeRootRelationAt_iff, χ, mul_assoc] using key

/-- The equation for all parameters, up to a factor. -/
private theorem rel (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x⟪b⟫ * y⟪c⟫ * x⟪d⟫) (ha : a * (b * c) = -1) (φ : B →ₐ[R] A) {u v : A} {p : Aˣ}
    (hp : (p : A) = 1 + φ a * (u * v)) :
    OppositeRootRelationAt x y (π.cocharacter ψ) (φ (-(c * a * d))) u v p := by
  refine .of_localizationAway ?_ φ hp
  -- The universal ring `A₀ = B[U, V][(1 + a U V)⁻¹]` injects into `A₀[V⁻¹]`, where `V` is a unit.
  intro s
  let ι : MvPolynomial (Fin 2) B →+* Localization.Away s := algebraMap _ _
  have hV : ι (.X 1) ∈ nonZeroDivisors (Localization.Away s) :=
    Submonoid.mem_comap.mp (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) _
      MvPolynomial.isRegular_X.mem_nonZeroDivisors)
  let L := Localization.Away (ι (.X 1))
  let κ := IsScalarTower.toAlgHom R (Localization.Away s) L
  have hκ : Function.Injective κ := by
    rw [IsScalarTower.coe_toAlgHom']
    exact IsLocalization.injective L (Submonoid.powers_le.mpr hV)
  let p₀ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).unit
  have key := rel_of_isUnit hx hy hψ hn h ha (κ.comp (IsScalarTower.toAlgHom R B _)) (κ (ι (.X 0)))
    (IsLocalization.Away.algebraMap_isUnit (ι (.X 1))).unit (Units.map κ.toMonoidHom p₀) (by
      simp [κ, p₀, s, ι,
        IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away s)])
  refine .of_map hκ ?_
  simpa only [κ, ι, p₀, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsUnit.unit_spec] using key

/-- **The relation of `SL₂` from a point that inverts the cocharacter.** Let `x` and `y` be
homomorphisms `𝔾ₐ → G` that a diagonalizable group `D(X)` normalizes through `α` and `α⁻¹`, and let
`ψ` be a cocharacter of `D(X)` with `⟨α, ψ⟩ = 2`. Let `n = x(b) y(c) t x(d)` be a point of `G` over
`B`, with `t` in `D(X)`, such that `n ψ(T) n⁻¹ = ψ(T)⁻¹` for the generic point `T` of `𝔾ₘ`. If `b`
and `c` are units, then `x` and `y` satisfy the relation of `SL₂` with the constant `a = -(b c)⁻¹`
over every `B`-algebra. -/
theorem _root_.BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul
    {t : WithConv (MonoidAlgebra R X →ₐ[R] B)}
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x.mapDomain (gaPointsMulEquiv.symm (.ofAdd b)) *
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd c)) * π.mapDomain t *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd d)))
    (ha : a * (b * c) = -1) (φ : B →ₐ[R] A) :
    x.HasOppositeRootRelation y (π.cocharacter ψ) (φ a) := by
  -- Move `t` to the right. It commutes with `ψ`, so the point without `t` inverts `ψ` too.
  rw [mul_assoc, hx.mapDomain_mul_mapDomain, ← mul_assoc] at h
  have ht := mem_levi_iff.mp (π.mapDomain_mem_levi_cocharacter ψ t)
  rw [conjugate_apply, mul_inv_eq_iff_eq_mul] at ht
  rw [h, map_mul, mul_assoc, ← ht, ← mul_assoc, ← mul_assoc] at hn
  replace hn := mul_right_cancel hn
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  -- At `v = 0` the equation shows that the extra factor does not change the points of `x`.
  have h0 := rel hx hy hψ hn rfl ha φ (u := ↑p⁻¹ * u) (v := 0) (p := 1) (by simp)
  have h1 := rel hx hy hψ hn rfl ha φ hp
  simp only [oppositeRootRelationAt_iff, ofAdd_zero, map_one, mul_one, mul_zero, one_mul,
    inv_one, Units.val_one] at h0
  rwa [oppositeRootRelationAt_iff, ← h0] at h1

end Points

/-- **Root groups which satisfy the relation of `SL₂` have opposite weights.** Let `x` and `y` be
homomorphisms `𝔾ₐ → G` that a diagonalizable group `D(X)` normalizes through `α` and `β`, and
suppose that they satisfy the relation of `SL₂`, with any cocharacter `l` of `G` and a nonzero
constant, on the points with values in an infinite field. If `x` is injective on these points, then
`⟨β, ψ⟩ = -⟨α, ψ⟩` for every cocharacter `ψ` of `D(X)`. -/
theorem _root_.BialgHom.HasOppositeRootRelation.pairing_eq_neg {R H X F : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommGroup X] [Field F] [Infinite F] [Algebra R F]
    {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α β : X}
    {l : H →ₐc[R] LaurentPolynomial R} {a : F} (h : x.HasOppositeRootRelation y l a) (ha : a ≠ 0)
    (hxi : Function.Injective (x.mapDomain (A := F)))
    (hx : x.HasConjugationWeight π α) (hy : y.HasConjugationWeight π β)
    (ψ : X →* Multiplicative ℤ) : pairing β ψ = -pairing α ψ := by
  refine eq_neg_of_add_eq_zero_right (Units.val_zpow_injective_of_infinite F (funext fun s ↦ ?_))
  dsimp only
  rw [zpow_add, zpow_zero]
  exact congrArg Units.val <| mul_eq_one_of_gauss (l := pointsHom F l)
    (x := fun u ↦ x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)))
    (y := fun v ↦ y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)))
    (hxi.comp (gaPointsMulEquiv.symm.injective.comp Multiplicative.ofAdd.injective))
    (fun u v ↦ by simp only [ofAdd_add, map_mul])
    (fun u v ↦ by simp only [ofAdd_add, map_mul]) ha (BialgHom.hasOppositeRootRelation_iff.mp h)
    (hx.pointsHom_mul_mapDomain ψ s) (hy.pointsHom_mul_mapDomain ψ s)

end TauCeti
