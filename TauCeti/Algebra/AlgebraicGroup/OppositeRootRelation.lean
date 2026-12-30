/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Map
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.Group.OneParameterGauss
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# The relation of `SL₂` on points

For two maps `x`, `y` from `𝔾ₐ` and a cocharacter `l` of an affine monoid,
`BialgHom.HasOppositeRootRelation` asks for

`x(u) y(v) = y(v / p) l(p) x(u / p)` when `p = 1 + a u v` is a unit.

`BialgHom.OppositeRootRelationAt` allows an extra factor on the last parameter for a single
triple `(u, v, p)`. The equations make sense over commutative semirings of values.

In an affine group over a commutative ring, `x` and `l` determine `y`
(`BialgHom.HasOppositeRootRelation.right_unique`). Suppose that `y'` satisfies the same relation,
and put `z(b) = y'(b) y(b)⁻¹`. For a unit `s = 1 + u` the relations for `v = 1` give
`z(s⁻¹) = x(s - 1) z(1) x(s - 1)⁻¹`. The right side is a polynomial in `s`, so `z` extends to a
morphism from the projective line to an affine scheme. Hence `z` is constant, and `z(0) = 1`.

## Main results

* `BialgHom.hasOppositeRootRelation_one_iff`: the relation with constant `1`, as in `SL₂`.
* `BialgHom.HasOppositeRootRelation.symm`: over a commutative ring of values, the relation
  with `x` and `y` exchanged and `l` replaced by its opposite.
* `BialgHom.HasOppositeRootRelation.of_localizationAway`: the relation over
  `B[U, V][(1 + a U V)⁻¹]` gives the relation over all `B`-algebras, in every universe.
* `BialgHom.HasOppositeRootRelation.baseChange`: the relation is preserved by base change.
* `BialgHom.HasOppositeRootRelation.right_unique`: for a homomorphism `x : 𝔾ₐ → G` and a
  cocharacter `l` there is at most one `y : 𝔾ₐ → G` that satisfies the relation of `SL₂`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XX, Section 2 (the
  duality between the root groups of opposite roots).
-/

public section

open TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v

namespace TauCeti

open Cocharacter

/-- The point `x(a)` of a homomorphism `x` from the additive group. -/
local notation:max x:max "⟪" a "⟫" =>
  BialgHom.mapDomain x (gaPointsMulEquiv.symm (Multiplicative.ofAdd a))

section Relation

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
variable {A B : Type*} [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

/-- The relation of `SL₂` between two homomorphisms `x`, `y : 𝔾ₐ → G` and a cocharacter `l`, with
constant `a`: on points with values in the ring of `a`,
`x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + a u v` is a unit. -/
def _root_.BialgHom.HasOppositeRootRelation (x y : H →ₐc[R] SymmetricAlgebra R R)
    (l : H →ₐc[R] LaurentPolynomial R) (a : A) : Prop :=
  ∀ (u v : A) (p : Aˣ), (p : A) = 1 + a * (u * v) →
    x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
      y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
        x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u)))

/-- The relation of `SL₂` with constant `a`, spelled out on points. -/
theorem _root_.BialgHom.hasOppositeRootRelation_iff {a : A} :
    x.HasOppositeRootRelation y l a ↔ ∀ (u v : A) (p : Aˣ), (p : A) = 1 + a * (u * v) →
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
          y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u))) :=
  .rfl

/-- The relation with constant `1` is the one between the two root groups of `SL₂`:
`x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + u v` is a unit. -/
theorem _root_.BialgHom.hasOppositeRootRelation_one_iff :
    x.HasOppositeRootRelation y l (1 : A) ↔ ∀ (u v : A) (p : Aˣ), (p : A) = 1 + u * v →
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd u)) *
          y.mapDomain (gaPointsMulEquiv.symm (.ofAdd v)) =
        y.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * v))) * pointsHom A l p *
          x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (↑p⁻¹ * u))) := by
  simp only [BialgHom.hasOppositeRootRelation_iff, one_mul]

/-- The relation of `SL₂` is preserved by homomorphisms of monoids. -/
theorem _root_.BialgHom.HasOppositeRootRelation.comp {H' : Type*} [Semiring H']
    [Bialgebra R H'] {a : A} (h : x.HasOppositeRootRelation y l a) (f : H' →ₐc[R] H) :
    (x.comp f).HasOppositeRootRelation (y.comp f) (l.comp f) a := by
  rw [BialgHom.hasOppositeRootRelation_iff] at h ⊢
  intro u v p hp
  simpa only [BialgHom.mapDomain_comp, pointsHom_apply, MonoidHom.comp_apply, map_mul] using
    congrArg f.mapDomain (h u v p hp)

/-- The equation `x(u) y(v) = y(v / p) l(p) x(ρ u / p)` for a single unit `p`. -/
def _root_.BialgHom.OppositeRootRelationAt (x y : H →ₐc[R] SymmetricAlgebra R R)
    (l : H →ₐc[R] LaurentPolynomial R) (ρ u v : A) (p : Aˣ) : Prop :=
  x⟪u⟫ * y⟪v⟫ = y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫

open BialgHom (OppositeRootRelationAt)

/-- The pointwise relation with scalar `ρ`, spelled out on points. -/
theorem _root_.BialgHom.oppositeRootRelationAt_iff {ρ u v : A} {p : Aˣ} :
    x.OppositeRootRelationAt y l ρ u v p ↔
      x⟪u⟫ * y⟪v⟫ = y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫ :=
  .rfl

/-- The right-hand side of `OppositeRootRelationAt` is natural in the ring of values. -/
private theorem mapValue_rel_right (χ : A →ₐ[R] B) (ρ u v : A) (p : Aˣ) :
    AlgHom.mapValue χ (y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫) =
      y⟪↑(Units.map χ.toMonoidHom p)⁻¹ * χ v⟫ * pointsHom B l (Units.map χ.toMonoidHom p) *
        x⟪χ ρ * (↑(Units.map χ.toMonoidHom p)⁻¹ * χ u)⟫ := by
  have hp : χ ↑p⁻¹ = ↑(Units.map χ.toMonoidHom p)⁻¹ := by simp [Units.coe_map_inv]
  simp only [map_mul, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, mapValue_pointsHom, hp]

/-- The equation holds after every change of the ring of values. -/
theorem _root_.BialgHom.OppositeRootRelationAt.map
    {ρ u v : A} {p : Aˣ} (h : OppositeRootRelationAt x y l ρ u v p) (χ : A →ₐ[R] B) :
    OppositeRootRelationAt x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p) := by
  rw [OppositeRootRelationAt] at h ⊢
  have h' := congrArg (AlgHom.mapValue χ) h
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm] at h'

/-- The equation can be checked after an injective change of the ring of values. -/
theorem _root_.BialgHom.OppositeRootRelationAt.of_map
    {ρ u v : A} {p : Aˣ} {χ : A →ₐ[R] B} (hχ : Function.Injective χ)
    (h : OppositeRootRelationAt x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p)) :
    OppositeRootRelationAt x y l ρ u v p := by
  rw [OppositeRootRelationAt] at h ⊢
  apply AlgHom.mapValue_injective hχ
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm]

/-- The equation for the variables `U`, `V` over `B[U, V][(1 + a U V)⁻¹]` gives it for all
parameters in every `B`-algebra. -/
theorem _root_.BialgHom.OppositeRootRelationAt.of_localizationAway
    {a ρ : B}
    (h : let s : MvPolynomial (Fin 2) B := 1 + .C a * (.X 0 * .X 1)
      OppositeRootRelationAt x y l (algebraMap B (Localization.Away s) ρ)
        (algebraMap _ _ (.X 0 : MvPolynomial (Fin 2) B))
        (algebraMap _ _ (.X 1 : MvPolynomial (Fin 2) B))
        (IsLocalization.Away.algebraMap_isUnit s).unit)
    (φ : B →ₐ[R] A) {u v : A} {p : Aˣ} (hp : (p : A) = 1 + φ a * (u * v)) :
    OppositeRootRelationAt x y l (φ ρ) u v p := by
  extract_lets s at h
  have hs : MvPolynomial.aevalTower φ ![u, v] s = (p : A) := by simp [s, hp]
  -- Specialize `(U, V)` to `(u, v)`.
  let χ : Localization.Away s →ₐ[R] A := IsLocalization.Away.liftAlgHom s
    (f := MvPolynomial.aevalTower φ ![u, v]) (hs ▸ p.isUnit)
  have hχ (q : MvPolynomial (Fin 2) B) :
      χ (algebraMap _ _ q) = MvPolynomial.aevalTower φ ![u, v] q := by simp [χ]
  convert h.map χ
  · rw [IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away s),
      hχ, MvPolynomial.aevalTower_algebraMap]
  iterate 2 · simp [hχ]
  · ext
    rw [Units.coe_map, IsUnit.unit_spec, ← hs, ← hχ]
    simp

/-- **The relation in the universal case.** If the relation of `SL₂` with a constant `a` from `B`
holds over the ring `B[U, V][(1 + a U V)⁻¹]`, then it holds over every `B`-algebra, in every
universe. -/
theorem _root_.BialgHom.HasOppositeRootRelation.of_localizationAway {a : B}
    (h : x.HasOppositeRootRelation y l (algebraMap B
      (Localization.Away (1 + .C a * (.X 0 * .X 1) : MvPolynomial (Fin 2) B)) a))
    (φ : B →ₐ[R] A) : x.HasOppositeRootRelation y l (φ a) := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  have key : OppositeRootRelationAt x y l (φ 1) u v p := by
    refine .of_localizationAway (a := a) ?_ φ hp
    simpa only [OppositeRootRelationAt, map_one, one_mul] using
      BialgHom.hasOppositeRootRelation_iff.mp h _ _ _ (by
        simp [IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away _)])
  simpa only [OppositeRootRelationAt, map_one, one_mul] using key

end Relation

section Symm

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The relation of `SL₂` with `x` and `y` exchanged: `y(u) x(v) = x(v / p) l(p)⁻¹ y(u / p)`. -/
theorem _root_.BialgHom.HasOppositeRootRelation.symm {a : A}
    (h : x.HasOppositeRootRelation y l a) :
    y.HasOppositeRootRelation x l.oppositeCocharacter a := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  let f (z : H →ₐc[R] SymmetricAlgebra R R) : Multiplicative A →* WithConv (H →ₐ[R] A) :=
    z.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom
  have key := map_ofAdd_mul_map_ofAdd_eq_of_map_ofAdd_neg_mul_map_ofAdd_neg_eq
    (x := (f x).toHomUnits) (y := (f y).toHomUnits) (t := (pointsHom A l).toHomUnits)
    (r := v) (s := u) (v := ↑p⁻¹) (m := p) (by
      apply Units.ext
      simpa only [Units.val_mul, MonoidHom.coe_toHomUnits, f, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, mul_comm _ (↑p⁻¹ : A)] using
          BialgHom.hasOppositeRootRelation_iff.mp h (-v) (-u) p (by rw [hp]; ring))
  simpa only [Units.val_mul, MonoidHom.coe_toHomUnits, f, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, mul_comm _ (↑p⁻¹ : A), pointsHom_oppositeCocharacter] using
      congrArg Units.val key

end Symm

section BaseChange

/-- **Base change of the relation of `SL₂`.** If `x`, `y` and `l` over `R` satisfy the relation for
points with values in an algebra `A` over `S`, then so do their base changes to `S`. -/
theorem _root_.BialgHom.HasOppositeRootRelation.baseChange {R H S A : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommSemiring S] [Algebra R S] [CommSemiring A] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] {x y : H →ₐc[R] SymmetricAlgebra R R}
    {l : H →ₐc[R] LaurentPolynomial R} {a : A} (h : x.HasOppositeRootRelation y l a) :
    ((gaScalarTensorBialgEquiv (k := R) (K := S)).toBialgHom.comp
      (Bialgebra.TensorProduct.map (.id S S) x)).HasOppositeRootRelation
        ((gaScalarTensorBialgEquiv (k := R) (K := S)).toBialgHom.comp
          (Bialgebra.TensorProduct.map (.id S S) y)) (l.baseChangeCocharacter S) a := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  simp only [BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange,
    ← baseChangePointsMulEquiv_pointsHom, ← map_mul,
    BialgHom.hasOppositeRootRelation_iff.mp h u v p hp]

end BaseChange

section Unique

open Polynomial
open LaurentPolynomial (T invert)
open scoped LaurentPolynomial

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- Homomorphisms from `𝔾ₐ` are equal if they agree at the coordinate `X` of `𝔾ₐ`. -/
theorem _root_.BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_X_eq
    {y y' : H →ₐc[R] SymmetricAlgebra R R} (h : y⟪(X : R[X])⟫ = y'⟪X⟫) : y = y' := by
  have hX : ((gaPointsMulEquiv (R := R)).symm (.ofAdd (X : R[X]))).ofConv =
      SymmetricAlgebra.equivPolynomial.toAlgHom := by
    ext
    simp
  ext a
  apply (SymmetricAlgebra.equivPolynomial (R := R)).injective
  simpa [hX] using congrArg (fun g ↦ g.ofConv a) h

/-- **The opposite root group is determined by the root group.** In an affine group over a
commutative ring, let `x : 𝔾ₐ → G` be a homomorphism and `l : 𝔾ₘ → G` a cocharacter. There is at
most one homomorphism `y : 𝔾ₐ → G` with `x(u) y(v) = y(v / p) l(p) x(u / p)` whenever `p = 1 + u v`
is a unit. It suffices to know the relation for points with values in `R[T, T⁻¹]`. -/
theorem _root_.BialgHom.HasOppositeRootRelation.right_unique
    {x y y' : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
    (h : x.HasOppositeRootRelation y l (1 : R[T;T⁻¹]))
    (h' : x.HasOppositeRootRelation y' l (1 : R[T;T⁻¹])) : y = y' := by
  -- The homomorphisms on points with values in `R[X]` and in `R[T, T⁻¹]`.
  let p (z : H →ₐc[R] SymmetricAlgebra R R) : Multiplicative R[X] →* WithConv (H →ₐ[R] R[X]) :=
    z.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom
  let q (z : H →ₐc[R] SymmetricAlgebra R R) :
      Multiplicative R[T;T⁻¹] →* WithConv (H →ₐ[R] R[T;T⁻¹]) :=
    z.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom
  have hpq (φ : R[X] →ₐ[R] R[T;T⁻¹]) (z : H →ₐc[R] SymmetricAlgebra R R) (f : R[X]) :
      AlgHom.mapValue φ (p z (.ofAdd f)) = q z (.ofAdd (φ f)) :=
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm z φ f
  -- `w(s) = x(s - 1) y'(1) y(1)⁻¹ x(s - 1)⁻¹` and `z(b) = y'(b) y(b)⁻¹` satisfy `w(s) = z(s⁻¹)`.
  let w := p x (.ofAdd (X - 1)) * (p y' (.ofAdd 1) * (p y (.ofAdd 1))⁻¹) * (p x (.ofAdd (X - 1)))⁻¹
  let z := p y' (.ofAdd X) * (p y (.ofAdd X))⁻¹
  let u : R[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero], by rw [← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero]⟩
  have hu : (u : R[T;T⁻¹]) = 1 + (T 1 - 1) * 1 := by simp [u]
  have key : AlgHom.mapValue toLaurentAlg w =
      AlgHom.mapValue ((invert (R := R)).toAlgHom.comp toLaurentAlg) z := by
    have h₁ := map_ofAdd_mul_inv_eq_conj_of_map_ofAdd_mul_map_ofAdd_eq
      (x := q x) (y := q y) (y' := q y') (t := pointsHom _ l u)
      (BialgHom.hasOppositeRootRelation_one_iff.mp h (T 1 - 1) 1 u hu)
      (BialgHom.hasOppositeRootRelation_one_iff.mp h' (T 1 - 1) 1 u hu)
    simp only [w, z, map_mul, map_inv, hpq]
    simpa [u] using h₁.symm
  have hz₀ : AlgHom.mapValue (aeval (0 : R)) z = 1 := by
    have h₀ (z : H →ₐc[R] SymmetricAlgebra R R) :
        AlgHom.mapValue (aeval (0 : R)) (p z (.ofAdd X)) = 1 := by
      refine (BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm z _ _).trans ?_
      rw [aeval_X, ofAdd_zero, map_one, map_one]
    rw [map_mul, map_inv, h₀, h₀, inv_one, mul_one]
  -- Hence `z` is constant with value `z(0) = 1`.
  have hz : z = 1 := by
    rw [← map_one (AlgHom.mapValue (Algebra.ofId R R[X])), ← hz₀]
    ext1
    ext a : 1
    have ha := congrArg (fun g ↦ g.ofConv a) key
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, toLaurentAlg_apply] at ha
    simpa [Polynomial.coeff_zero_eq_aeval_zero] using
      LaurentPolynomial.eq_C_of_toLaurent_eq_invert_toLaurent (p := w.ofConv a) ha
  exact BialgHom.eq_of_mapDomain_gaPointsMulEquiv_symm_X_eq (mul_inv_eq_one.mp hz).symm

end Unique

end TauCeti
