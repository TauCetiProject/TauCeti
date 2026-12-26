/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic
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

For the proof, conjugate `n` by `ψ(s)`. This multiplies `n` by `ψ(s²)⁻¹` on the right, and gives the
relation for one pair `(u, v)`. Conjugation by a second value of `ψ` gives all pairs with `v` a unit
for which two units are squares. Square roots exist after a faithfully flat extension of the ring of
values, in every characteristic. Finally `V` is a nonzerodivisor in `B[U, V][(1 + a U V)⁻¹]`, so the
relation holds for all `v`.

## Main definitions

* `BialgHom.HasOppositeRootRelation`: the relation above, on points with values in one ring.

## Main results

* `BialgHom.hasOppositeRootRelation_one_iff`: the relation with constant `1`, as in `SL₂`.
* `BialgHom.HasOppositeRootRelation.symm`: the relation with `x` and `y` exchanged and `l` replaced
  by its opposite.
* `BialgHom.HasOppositeRootRelation.of_localizationAway`: the relation over
  `B[U, V][(1 + a U V)⁻¹]` gives the relation over all `B`-algebras, in every universe.
* `BialgHom.HasConjugationWeight.hasOppositeRootRelation_of_eq_mul`: the relation from a point `n`.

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

section Group

variable {A G : Type*} [CommRing A] [Group G] {x y : A → G} {l : Aˣ →* G}

/-- The relation from an element that inverts `l`, for parameters given by one unit `s`. -/
private theorem mul_eq_mul_mul_of_inverts
    (hxm : ∀ a a', x (a + a') = x a * x a')
    (hx : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (x a) = x (↑(s ^ 2) * a))
    (hy : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (y a) = y (↑(s ^ 2)⁻¹ * a))
    {b c d : A} (hn : ∀ s, x b * y c * x d * l s = l s⁻¹ * (x b * y c * x d)) (s : Aˣ) :
    x ((↑(s ^ 2) - 1) * b) * y (↑(s ^ 2)⁻¹ * c) =
      y c * l (s ^ 2)⁻¹ * x ((↑(s ^ 2) * ↑(s ^ 2) - ↑(s ^ 2)) * d) := by
  -- Conjugation by `l s` multiplies the element by `l (s ^ 2)⁻¹` on the right.
  have h1 : MulAut.conj (l s) (x b * y c * x d) = x b * y c * x d * l (s ^ 2)⁻¹ := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, mul_assoc _ _ (l s), ← map_mul,
      show (s ^ 2)⁻¹ * s = s⁻¹ by group, hn, inv_inv]
  have h2 : x d * l (s ^ 2)⁻¹ = l (s ^ 2)⁻¹ * x (↑(s ^ 2) * ↑(s ^ 2) * d) := by
    rw [← Units.val_mul, ← sq (s ^ 2), ← hx, MulAut.conj_apply, map_inv]
    group
  rw [map_mul, map_mul, hx, hy, hx, mul_assoc _ (x d), h2] at h1
  have e1 : x ((↑(s ^ 2) - 1) * b) = (x b)⁻¹ * x (↑(s ^ 2) * b) := by
    rw [eq_inv_mul_iff_mul_eq, ← hxm]
    congr 1
    ring
  have e2 : x ((↑(s ^ 2) * ↑(s ^ 2) - ↑(s ^ 2)) * d) =
      x (↑(s ^ 2) * ↑(s ^ 2) * d) * (x (↑(s ^ 2) * d))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← hxm]
    congr 1
    ring
  rw [e1, e2]
  calc _ = (x b)⁻¹ * (x (↑(s ^ 2) * b) * y (↑(s ^ 2)⁻¹ * c) * x (↑(s ^ 2) * d)) *
        (x (↑(s ^ 2) * d))⁻¹ := by group
    _ = _ := by rw [h1]; group

/-- The relation from an element that inverts `l`, when `v` is a unit and two units are squares. -/
private theorem mul_eq_mul_mul_of_sq
    (hxm : ∀ a a', x (a + a') = x a * x a')
    (hx : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (x a) = x (↑(s ^ 2) * a))
    (hy : ∀ (s : Aˣ) (a : A), MulAut.conj (l s) (y a) = y (↑(s ^ 2)⁻¹ * a))
    {a b d : A} {c : Aˣ} (hn : ∀ s, x b * y c * x d * l s = l s⁻¹ * (x b * y c * x d))
    (ha : a * (b * c) = -1) (u : A) (v p s w : Aˣ) (hp : (p : A) = 1 + a * (u * v))
    (hs : s ^ 2 = p⁻¹) (hw : w ^ 2 = c * p * v⁻¹) :
    x u * y (v : A) = y (↑p⁻¹ * v) * l p * x (-(c * a * d) * (↑p⁻¹ * u)) := by
  -- Conjugate the relation for `s` by `l w`.
  have key := congrArg (MulAut.conj (l w)) (mul_eq_mul_mul_of_inverts hxm hx hy hn s)
  have hl : MulAut.conj (l w) (l p) = l p := by
    rw [MulAut.conj_apply, ((Commute.all w p).map l).mul_inv_cancel]
  simp only [hs, inv_inv, map_mul (MulAut.conj (l w)), hx, hy, hl, hw] at key
  have hvi : (v : A) * ↑v⁻¹ = 1 := v.mul_inv
  have hpi : (p : A) * ↑p⁻¹ = 1 := p.mul_inv
  have hci : (c : A) * ↑c⁻¹ = 1 := c.mul_inv
  have e1 : (↑(c * p * v⁻¹) * ((↑p⁻¹ - 1) * b) : A) = u := by
    simp only [Units.val_mul]
    linear_combination (c * ↑v⁻¹ * b : A) * hpi - (c * ↑v⁻¹ * b : A) * hp -
      (u * v * ↑v⁻¹ : A) * ha + u * hvi
  have e2 : (↑(c * p * v⁻¹)⁻¹ * (p * c) : A) = v := by
    simp only [Units.val_mul, mul_inv, inv_inv]
    linear_combination (v * (c * ↑c⁻¹) : A) * hpi + (v : A) * hci
  have e3 : (↑(c * p * v⁻¹)⁻¹ * c : A) = ↑p⁻¹ * v := by
    simp only [Units.val_mul, mul_inv, inv_inv]
    linear_combination (↑p⁻¹ * v : A) * hci
  have e4 : (↑(c * p * v⁻¹) * ((↑p⁻¹ * ↑p⁻¹ - ↑p⁻¹) * d) : A) = -(c * a * d) * (↑p⁻¹ * u) := by
    simp only [Units.val_mul]
    linear_combination (c * d * ↑v⁻¹ * ↑p⁻¹ : A) * hpi - (c * d * ↑v⁻¹ * ↑p⁻¹ : A) * hp -
      (c * d * a * ↑p⁻¹ * u : A) * hvi
  rwa [e1, e2, e3, e4] at key

end Group

open Cocharacter DiagonalizableGroup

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

/-- The relation of `SL₂` is preserved by homomorphisms of groups. -/
theorem _root_.BialgHom.HasOppositeRootRelation.comp {H' : Type*} [Semiring H']
    [Bialgebra R H'] {a : A} (h : x.HasOppositeRootRelation y l a) (f : H' →ₐc[R] H) :
    (x.comp f).HasOppositeRootRelation (y.comp f) (l.comp f) a := by
  rw [BialgHom.hasOppositeRootRelation_iff] at h ⊢
  intro u v p hp
  simpa only [BialgHom.mapDomain_comp, pointsHom_apply, MonoidHom.comp_apply, map_mul] using
    congrArg f.mapDomain (h u v p hp)

/-- The equation in the relation of `SL₂` for one triple `(u, v, p)`, up to a factor `ρ`. -/
private def Rel (x y : H →ₐc[R] SymmetricAlgebra R R) (l : H →ₐc[R] LaurentPolynomial R)
    (ρ u v : A) (p : Aˣ) : Prop :=
  x⟪u⟫ * y⟪v⟫ = y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫

/-- The right-hand side of `Rel` is natural in the ring of values. -/
private theorem mapValue_rel_right (χ : A →ₐ[R] B) (ρ u v : A) (p : Aˣ) :
    AlgHom.mapValue χ (y⟪↑p⁻¹ * v⟫ * pointsHom A l p * x⟪ρ * (↑p⁻¹ * u)⟫) =
      y⟪↑(Units.map χ.toMonoidHom p)⁻¹ * χ v⟫ * pointsHom B l (Units.map χ.toMonoidHom p) *
        x⟪χ ρ * (↑(Units.map χ.toMonoidHom p)⁻¹ * χ u)⟫ := by
  have hp : χ ↑p⁻¹ = ↑(Units.map χ.toMonoidHom p)⁻¹ := (Units.coe_map_inv χ.toMonoidHom p).symm
  simp only [map_mul, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm, mapValue_pointsHom, hp]

/-- The equation holds after every change of the ring of values. -/
private theorem Rel.map {ρ u v : A} {p : Aˣ} (h : Rel x y l ρ u v p) (χ : A →ₐ[R] B) :
    Rel x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p) := by
  rw [Rel] at h ⊢
  have h' := congrArg (AlgHom.mapValue χ) h
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm] at h'

/-- The equation can be checked after an injective change of the ring of values. -/
private theorem Rel.of_map {ρ u v : A} {p : Aˣ} {χ : A →ₐ[R] B} (hχ : Function.Injective χ)
    (h : Rel x y l (χ ρ) (χ u) (χ v) (Units.map χ.toMonoidHom p)) : Rel x y l ρ u v p := by
  rw [Rel] at h ⊢
  apply AlgHom.mapValue_injective hχ
  rwa [map_mul, mapValue_rel_right, BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm,
    BialgHom.mapValue_mapDomain_gaPointsMulEquiv_symm]

/-- The equation for the variables `U`, `V` over `B[U, V][(1 + a U V)⁻¹]` gives it for all
parameters in every `B`-algebra. -/
private theorem Rel.of_localizationAway {a ρ : B}
    (h : let s : MvPolynomial (Fin 2) B := 1 + .C a * (.X 0 * .X 1)
      Rel x y l (algebraMap B (Localization.Away s) ρ)
        (algebraMap _ _ (.X 0 : MvPolynomial (Fin 2) B))
        (algebraMap _ _ (.X 1 : MvPolynomial (Fin 2) B))
        (IsLocalization.Away.algebraMap_isUnit s).unit)
    (φ : B →ₐ[R] A) {u v : A} {p : Aˣ} (hp : (p : A) = 1 + φ a * (u * v)) :
    Rel x y l (φ ρ) u v p := by
  let s : MvPolynomial (Fin 2) B := 1 + .C a * (.X 0 * .X 1)
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R B A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have hφ (b : B) : algebraMap B A b = φ b := DFunLike.congr_fun (RingHom.algebraMap_toAlgebra _) b
  have hs : MvPolynomial.aeval ![u, v] s = (p : A) := by simp [s, hp, hφ]
  -- Specialize `(U, V)` to `(u, v)`.
  let χ : Localization.Away s →ₐ[B] A := IsLocalization.Away.liftAlgHom s
    (f := MvPolynomial.aeval ![u, v]) (hs ▸ p.isUnit)
  have hχ (q : MvPolynomial (Fin 2) B) : χ (algebraMap _ _ q) = MvPolynomial.aeval ![u, v] q := by
    rw [IsLocalization.Away.liftAlgHom_apply]
    exact IsLocalization.Away.lift_eq s _ q
  convert h.map (χ.restrictScalars R)
  · rw [AlgHom.restrictScalars_apply, χ.commutes, hφ]
  · rw [AlgHom.restrictScalars_apply, hχ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
  · rw [AlgHom.restrictScalars_apply, hχ, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · ext
    rw [Units.coe_map, IsUnit.unit_spec, ← hs, ← hχ, AlgHom.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, AlgHom.coe_toMonoidHom,
      AlgHom.restrictScalars_apply]

/-- **The relation in the universal case.** If the relation of `SL₂` with a constant `a` from `B`
holds over the ring `B[U, V][(1 + a U V)⁻¹]`, then it holds over every `B`-algebra, in every
universe. -/
theorem _root_.BialgHom.HasOppositeRootRelation.of_localizationAway {a : B}
    (h : x.HasOppositeRootRelation y l (algebraMap B
      (Localization.Away (1 + .C a * (.X 0 * .X 1) : MvPolynomial (Fin 2) B)) a))
    (φ : B →ₐ[R] A) : x.HasOppositeRootRelation y l (φ a) := by
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  have key : Rel x y l (φ 1) u v p := by
    refine .of_localizationAway (a := a) ?_ φ hp
    simpa only [Rel, map_one, one_mul] using BialgHom.hasOppositeRootRelation_iff.mp h _ _ _ (by
      simp [IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away _)])
  simpa only [Rel, map_one, one_mul] using key

end Relation

section Symm

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  {x y : H →ₐc[R] SymmetricAlgebra R R} {l : H →ₐc[R] LaurentPolynomial R}
variable {A : Type*} [CommRing A] [Algebra R A]

/-- The relation of `SL₂` with `x` and `y` exchanged: `y(u) x(v) = x(v / p) l(p)⁻¹ y(u / p)`. -/
theorem _root_.BialgHom.HasOppositeRootRelation.symm {a : A}
    (h : x.HasOppositeRootRelation y l a) :
    y.HasOppositeRootRelation x l.oppositeCocharacter a := by
  have hinv (z : H →ₐc[R] SymmetricAlgebra R R) (e : A) : (z⟪-e⟫)⁻¹ = z⟪e⟫ := by
    let f : Multiplicative A →* WithConv (H →ₐ[R] A) :=
      z.mapDomain.comp (gaPointsMulEquiv (R := R)).symm.toMonoidHom
    simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ofAdd_neg, inv_inv] using
      (map_inv f (.ofAdd (-e))).symm
  refine BialgHom.hasOppositeRootRelation_iff.mpr fun u v p hp ↦ ?_
  have key := congrArg (·⁻¹) (BialgHom.hasOppositeRootRelation_iff.mp h (-v) (-u) p
    (by rw [hp]; ring))
  simpa only [mul_inv_rev, mul_neg, hinv, ← map_inv (pointsHom A l), mul_assoc,
    pointsHom_oppositeCocharacter] using key

end Symm

section Points

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {x y : H →ₐc[R] SymmetricAlgebra R R} {α : X}
  {ψ : X →* Multiplicative ℤ}
variable {A : Type*} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- Conjugation by `ψ(s)` multiplies the parameter of `x` by `s ^ 2`. -/
private theorem conj_pointsHom_apply (hx : x.HasConjugationWeight π α) (hψ : pairing α ψ = 2)
    (s : Aˣ) (a : A) : MulAut.conj (pointsHom A (π.cocharacter ψ) s) x⟪a⟫ = x⟪↑(s ^ 2) * a⟫ := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, hx.pointsHom_mul_mapDomain, hψ]
  norm_cast

/-- Conjugation by `ψ(s)` divides the parameter of `y` by `s ^ 2`. -/
private theorem conj_pointsHom_apply_of_inv (hy : y.HasConjugationWeight π α⁻¹)
    (hψ : pairing α ψ = 2) (s : Aˣ) (a : A) :
    MulAut.conj (pointsHom A (π.cocharacter ψ) s) y⟪a⟫ = y⟪↑(s ^ 2)⁻¹ * a⟫ := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, hy.pointsHom_mul_mapDomain, pairing_inv_left, hψ,
    zpow_neg]
  norm_cast

variable {n : WithConv (H →ₐ[R] B)} {a b c d : B}

/-- The equation when `v` is a unit, up to a factor. -/
private theorem rel_of_isUnit (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x⟪b⟫ * y⟪c⟫ * x⟪d⟫) (ha : a * (b * c) = -1) (φ : B →ₐ[R] A) (u : A) (v p : Aˣ)
    (hp : (p : A) = 1 + φ a * (u * v)) :
    Rel x y (π.cocharacter ψ) (φ (-(c * a * d))) u v p := by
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
  have key := mul_eq_mul_mul_of_sq (x := fun a ↦ x⟪a⟫) (y := fun a ↦ y⟪a⟫)
    (fun a a' ↦ by simp only [ofAdd_add, map_mul]) (conj_pointsHom_apply hx hψ)
    (conj_pointsHom_apply_of_inv hy hψ)
    (fun r ↦ by
      rw [← hcell, BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint hn χ,
        pointsHom_oppositeCocharacter])
    (a := χ a) (by simpa using congrArg χ ha) (ι u) (Units.map ι.toMonoidHom v)
    (Units.map ι.toMonoidHom p) hsu.unit hwu.unit (by simpa [χ] using congrArg ι hp)
    (Units.ext (by simpa using hs)) (Units.ext (by simpa [χ] using hw))
  simpa [Rel, χ, mul_assoc] using key

/-- The equation for all parameters, up to a factor. -/
private theorem rel (hx : x.HasConjugationWeight π α)
    (hy : y.HasConjugationWeight π α⁻¹) (hψ : pairing α ψ = 2)
    (hn : constPoint B n * genericPoint B (π.cocharacter ψ) =
      genericPoint B (π.cocharacter ψ).oppositeCocharacter * constPoint B n)
    (h : n = x⟪b⟫ * y⟪c⟫ * x⟪d⟫) (ha : a * (b * c) = -1) (φ : B →ₐ[R] A) {u v : A} {p : Aˣ}
    (hp : (p : A) = 1 + φ a * (u * v)) :
    Rel x y (π.cocharacter ψ) (φ (-(c * a * d))) u v p := by
  refine .of_localizationAway ?_ φ hp
  -- The universal ring `A₀ = B[U, V][(1 + a U V)⁻¹]` injects into `A₀[V⁻¹]`, where `V` is a unit.
  intro s
  let ι : MvPolynomial (Fin 2) B →+* Localization.Away s := algebraMap _ _
  have hV : ι (.X 1) ∈ nonZeroDivisors (Localization.Away s) :=
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers s) _
      (Submonoid.mem_map_of_mem _ MvPolynomial.isRegular_X.mem_nonZeroDivisors)
  let L := Localization.Away (ι (.X 1))
  have hL : Function.Injective (IsScalarTower.toAlgHom R (Localization.Away s) L) := by
    rw [IsScalarTower.coe_toAlgHom']
    exact IsLocalization.injective L (Submonoid.powers_le.mpr hV)
  refine .of_map hL (rel_of_isUnit hx hy hψ hn h ha
    ((IsScalarTower.toAlgHom R (Localization.Away s) L).comp (IsScalarTower.toAlgHom R B _)) _
    (IsLocalization.Away.algebraMap_isUnit (ι (.X 1))).unit _ ?_)
  simp [s, ι, IsScalarTower.algebraMap_apply B (MvPolynomial (Fin 2) B) (Localization.Away s)]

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
  simp only [Rel, ofAdd_zero, map_one, mul_one, mul_zero, one_mul, inv_one, Units.val_one] at h0
  rwa [Rel, ← h0] at h1

end Points

end TauCeti
