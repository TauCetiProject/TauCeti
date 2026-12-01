/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Local.KroneckerWeber
import TauCeti.NumberTheory.Padics.UnitsCharacter.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Characters of `ℚ_pˣ` as abelianized Galois characters

Over `ℚ_p`, the cyclotomic character corresponds to Colmez's character `x|x|`, the unit part
`ℚ_pˣ → ℤ_pˣ` (`abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic`): under the arithmetic
normalization the Artin symbol of `p ^ k u` has cyclotomic character `u⁻¹`.

Given a commutative group `G` equipped with a topology and continuous multiplication, a continuous
character `δ : ℚ_pˣ →ₜ* G`, and an explicit unramified factor `φ : ℤ̂ →ₜ* G`,
`ContinuousMonoidHom.padicGaloisCharacterOfZHat δ φ` constructs the continuous character
`σ ↦ δ(χ_cyc(σ)) * φ((unramifiedCoordinate σ)⁻¹)` on `G_{ℚ_p}^ab`, and
`ContinuousMonoidHom.toGaloisCharacterOfZHat δ φ` pulls it back to `G_{ℚ_p}`; these correspond
to `δ` when `φ zHat.gen = δ(p)`. When `G = A` is a profinite commutative group, taking
`φ := zHat.lift (δ(p))` gives `ContinuousMonoidHom.padicGaloisCharacter δ`, yielding a group
isomorphism `(ℚ_pˣ →ₜ* A) ≃* (G_{ℚ_p}^ab →ₜ* A)`
(`TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv`).

Composing a corresponding Galois character with the arithmetic Artin map gives `δ⁻¹`
(`ContinuousMonoidHom.padicGaloisCharacter_artinMap`).

## Main definitions

* `ContinuousMonoidHom.padicGaloisCharacterOfZHat δ φ`: the continuous character of `G_{ℚ_p}^ab`
  built from `δ : ℚ_pˣ →ₜ* G` and `φ : ℤ̂ →ₜ* G`.
* `ContinuousMonoidHom.toGaloisCharacterOfZHat δ φ`: the pullback of
  `δ.padicGaloisCharacterOfZHat φ` to `G_{ℚ_p}`.
* `ContinuousMonoidHom.toGaloisCharacterOfFinOrderAtPrime δ hfin`: continuous Galois extension
  when `δ(p)` has finite order in `G`.
* `ContinuousMonoidHom.padicGaloisCharacter δ`: the continuous character of `G_{ℚ_p}^ab`
  corresponding to a continuous character `δ` of `ℚ_pˣ` with profinite values.
* `TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv p A`: the correspondence
  `(ℚ_pˣ →ₜ* A) ≃* (G_{ℚ_p}^ab →ₜ* A)`, with inverse `ψ ↦ ψ ∘ Art_geo`.

## Main results

* `ContinuousMonoidHom.padicGaloisCharacterOfZHat_geometricArtinMap`,
  `ContinuousMonoidHom.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq`,
  `ContinuousMonoidHom.toGaloisCharacterOfZHat_geometricArtinMap`: evaluation of
  `δ.padicGaloisCharacterOfZHat φ` on the Artin class `geometricArtinMap ℚ_[p] x` and of its
  pullback `δ.toGaloisCharacterOfZHat φ` on any lift `σ` of `geometricArtinMap ℚ_[p] x`
  (giving a character corresponding to `δ` when `φ zHat.gen = δ(p)`).
* `ContinuousMonoidHom.padicGaloisCharacter_geometricArtinMap` and
  `ContinuousMonoidHom.eq_padicGaloisCharacter`: existence and uniqueness of the Galois
  character corresponding to `δ` when the target is profinite.
* `ContinuousMonoidHom.padicGaloisCharacter_eq_padicGaloisCharacterOfZHat`: identification of
  `δ.padicGaloisCharacter` with `δ.padicGaloisCharacterOfZHat (zHat.lift (δ(p)))`.
* `ContinuousMonoidHom.padicGaloisCharacter_padicUnitPart`: the Galois character of `x|x|` is
  the cyclotomic character.
* `ContinuousMonoidHom.padicGaloisCharacter_mul`, `ContinuousMonoidHom.padicGaloisCharacter_inv`
  and `ContinuousMonoidHom.padicGaloisCharacter_injective`: the correspondence is an injective
  homomorphism.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §1.
* P. Colmez, *Représentations triangulines de dimension 2*, Astérisque 319 (2008), §0.1.
-/

public section

noncomputable section

namespace ContinuousMonoidHom

open TauCeti TauCeti.ClassFieldTheory

variable {p : ℕ} [Fact p.Prime]

section ZHat

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

/-- **The abelianized Galois character attached to a character of `ℚ_pˣ` and a `ℤ̂`-extension.**
Given a commutative group `G` equipped with a topology and continuous multiplication,
`δ : ℚ_[p]ˣ →ₜ* G`, and `φ : zHat.{0} →ₜ* G`, this is the continuous character
`σ ↦ δ(χ_cyc(σ)) * φ((unramifiedCoordinate ℚ_[p] σ)⁻¹)` on `G_{ℚ_p}^{ab}`. It corresponds to
`δ` (evaluating to `δ x` on `geometricArtinMap ℚ_[p] x`) exactly when `φ zHat.gen = δ(p)`.

Specializing `φ := zHat.lift (δ (padicPrimeUnit p))` gives
`ContinuousMonoidHom.padicGaloisCharacter δ` when `G` is profinite. -/
def padicGaloisCharacterOfZHat (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G) :
    Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* G :=
  ((φ.comp (ContinuousMulEquiv.inv zHat.{0} : zHat.{0} →ₜ* zHat.{0})).coprod
    (δ.comp (padicIntUnitsInclusion p))).comp
    (padicAbsoluteGaloisGroupAbelianizationEquiv p :
      Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* zHat.{0} × ℤ_[p]ˣ)

/-- Pointwise formula for `δ.padicGaloisCharacterOfZHat φ`. -/
@[simp]
theorem padicGaloisCharacterOfZHat_apply (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) :
    δ.padicGaloisCharacterOfZHat φ σ =
      δ (padicIntUnitsInclusion p (abelianizedLocalCyclotomicCharacter p ℚ_[p] σ)) *
        φ ((unramifiedCoordinate ℚ_[p] σ)⁻¹) := by
  simp [padicGaloisCharacterOfZHat, mul_comm]

/-- Evaluating `δ.padicGaloisCharacterOfZHat φ` at `geometricArtinMap ℚ_[p] x` gives
`δ(x |x|) * φ(zHat.gen ^ v_p(x))`. -/
theorem padicGaloisCharacterOfZHat_geometricArtinMap (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (x : ℚ_[p]ˣ) :
    δ.padicGaloisCharacterOfZHat φ (geometricArtinMap ℚ_[p] x) =
      δ (padicIntUnitsInclusion p (padicUnitPart p x)) *
        φ (zHat.gen ^ (x : ℚ_[p]).valuation) := by
  rw [padicGaloisCharacterOfZHat, coe_comp, Function.comp_apply]
  exact (congrArg _ (padicAbsoluteGaloisGroupAbelianizationEquiv_geometricArtinMap p x)).trans
    (by simp [mul_comm])

/-- Given a commutative group `G` equipped with a topology and continuous multiplication,
`δ : ℚ_[p]ˣ →ₜ* G`, and a continuous homomorphism `φ : ℤ̂ →ₜ* G`, construct the
continuous Galois character `σ ↦ δ(χ_cyc(σ)) * φ((unramifiedCoordinate σ)⁻¹)`, pulling back
`ContinuousMonoidHom.padicGaloisCharacterOfZHat` to `G_{ℚ_p}`. It corresponds to `δ` on lifts
of `geometricArtinMap ℚ_[p] x` (and restricts to `δ.toWeilCharacter` on `W_{ℚ_p}`) when
`φ zHat.gen = δ(p)`.

This generalizes `ContinuousMonoidHom.padicGaloisCharacter` by taking the unramified factor
`φ : ℤ̂ →ₜ* G` as an explicit input rather than building it by profiniteness. -/
def toGaloisCharacterOfZHat (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G) :
    Field.absoluteGaloisGroup ℚ_[p] →ₜ* G :=
  (δ.padicGaloisCharacterOfZHat φ).comp
    (Subgroup.quotientMkContinuousMonoidHom
      (commutator (Field.absoluteGaloisGroup ℚ_[p])).topologicalClosure)

/-- Evaluating `δ.padicGaloisCharacterOfZHat φ` on the abelianized class `(σ : G_{ℚ_p}^{ab})`
gives `δ.toGaloisCharacterOfZHat φ σ`. -/
theorem padicGaloisCharacterOfZHat_mk (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    δ.padicGaloisCharacterOfZHat φ (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) =
      δ.toGaloisCharacterOfZHat φ σ := by
  rw [toGaloisCharacterOfZHat, coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply]

/-- Pointwise formula for `δ.toGaloisCharacterOfZHat φ`. -/
@[simp]
theorem toGaloisCharacterOfZHat_apply (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (σ : Field.absoluteGaloisGroup ℚ_[p]) :
    δ.toGaloisCharacterOfZHat φ σ =
      δ (padicIntUnitsInclusion p (localCyclotomicCharacter p ℚ_[p] σ)) *
        φ ((unramifiedCoordinate ℚ_[p] (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]))⁻¹) := by
  simp [toGaloisCharacterOfZHat, abelianizedLocalCyclotomicCharacter_mk]

/-- Evaluating `δ.toGaloisCharacterOfZHat φ` on a lift of `geometricArtinMap ℚ_[p] x` gives
`δ (padicIntUnitsInclusion p (padicUnitPart p x)) * φ (zHat.gen ^ (x : ℚ_[p]).valuation)`. -/
theorem toGaloisCharacterOfZHat_geometricArtinMap (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G)
    (x : ℚ_[p]ˣ) (σ : Field.absoluteGaloisGroup ℚ_[p])
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) = geometricArtinMap ℚ_[p] x) :
    δ.toGaloisCharacterOfZHat φ σ =
      δ (padicIntUnitsInclusion p (padicUnitPart p x)) *
        φ (zHat.gen ^ (x : ℚ_[p]).valuation) := by
  rw [← padicGaloisCharacterOfZHat_mk, hσ, padicGaloisCharacterOfZHat_geometricArtinMap]

/-- When `φ zHat.gen = δ(p)`, `δ.padicGaloisCharacterOfZHat φ` sends the geometric Artin symbol
of `x` to `δ(x)`. -/
theorem padicGaloisCharacterOfZHat_geometricArtinMap_of_eq (δ : ℚ_[p]ˣ →ₜ* G)
    (φ : zHat.{0} →ₜ* G) (hφ : φ zHat.gen = δ (padicPrimeUnit p)) (x : ℚ_[p]ˣ) :
    δ.padicGaloisCharacterOfZHat φ (geometricArtinMap ℚ_[p] x) = δ x := by
  rw [padicGaloisCharacterOfZHat_geometricArtinMap, map_zpow, hφ]
  conv_rhs => rw [DFunLike.congr_fun δ.eq_unramifiedCharacter_mul_comp_padicUnitPart x]
  simp [mul_comm]

/-- The abelianization of `δ.toGaloisCharacterOfZHat φ` is `δ.padicGaloisCharacterOfZHat φ`. -/
@[simp]
theorem lift_toGaloisCharacterOfZHat [T1Space G] (δ : ℚ_[p]ˣ →ₜ* G) (φ : zHat.{0} →ₜ* G) :
    TopologicalAbelianization.lift (δ.toGaloisCharacterOfZHat φ) =
      δ.padicGaloisCharacterOfZHat φ :=
  (TopologicalAbelianization.lift_unique (δ.toGaloisCharacterOfZHat φ)
    (δ.padicGaloisCharacterOfZHat φ) (δ.padicGaloisCharacterOfZHat_mk φ)).symm

/-- Continuous Galois extension when `δ(p)` has finite order in `G` (for any commutative
topological group `G` with continuous multiplication), built via `zHat.liftOfFinOrder`. -/
def toGaloisCharacterOfFinOrderAtPrime (δ : ℚ_[p]ˣ →ₜ* G)
    (hfin : IsOfFinOrder (δ (padicPrimeUnit p))) :
    Field.absoluteGaloisGroup ℚ_[p] →ₜ* G :=
  δ.toGaloisCharacterOfZHat (zHat.liftOfFinOrder hfin)

/-- `δ.toGaloisCharacterOfFinOrderAtPrime hfin` is `δ.toGaloisCharacterOfZHat` specialized at
`zHat.liftOfFinOrder hfin`. -/
theorem toGaloisCharacterOfFinOrderAtPrime_eq_toGaloisCharacterOfZHat (δ : ℚ_[p]ˣ →ₜ* G)
    (hfin : IsOfFinOrder (δ (padicPrimeUnit p))) :
    δ.toGaloisCharacterOfFinOrderAtPrime hfin =
      δ.toGaloisCharacterOfZHat (zHat.liftOfFinOrder hfin) :=
  (rfl)

end ZHat

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- **The Galois character attached to a character of `ℚ_pˣ`.** For a continuous character `δ` of
`ℚ_pˣ` with values in a profinite commutative group `A`, the continuous character of `G_{ℚ_p}^ab`
that sends the geometric Artin symbol of `x` to `δ(x)`
(`ContinuousMonoidHom.padicGaloisCharacter_geometricArtinMap`). It is
`ContinuousMonoidHom.padicGaloisCharacterOfZHat` specialized at `zHat.lift (δ(p))`. -/
def padicGaloisCharacter (δ : ℚ_[p]ˣ →ₜ* A) :
    Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A :=
  δ.padicGaloisCharacterOfZHat (zHat.lift (δ (padicPrimeUnit p)))

/-- `δ.padicGaloisCharacter` is `δ.padicGaloisCharacterOfZHat` specialized at
`zHat.lift (δ (padicPrimeUnit p))`. -/
theorem padicGaloisCharacter_eq_padicGaloisCharacterOfZHat (δ : ℚ_[p]ˣ →ₜ* A) :
    δ.padicGaloisCharacter = δ.padicGaloisCharacterOfZHat (zHat.lift (δ (padicPrimeUnit p))) :=
  (rfl)

/-- The Galois character of `δ` evaluated at `σ`: `δ` of the cyclotomic character of `σ`, times
`δ(p)` raised to minus the unramified coordinate of `σ`. -/
theorem padicGaloisCharacter_apply (δ : ℚ_[p]ˣ →ₜ* A)
    (σ : Field.absoluteGaloisGroupAbelianization ℚ_[p]) :
    padicGaloisCharacter δ σ =
      δ (padicIntUnitsInclusion p (abelianizedLocalCyclotomicCharacter p ℚ_[p] σ)) *
        zHat.lift (δ (padicPrimeUnit p))⁻¹ (unramifiedCoordinate ℚ_[p] σ) := by
  rw [padicGaloisCharacter_eq_padicGaloisCharacterOfZHat, padicGaloisCharacterOfZHat_apply,
    ← zpow_neg_one (δ (padicPrimeUnit p)), zHat.lift_zpow_apply, zpow_neg_one, map_inv]

/-- **The Galois character of `δ` corresponds to `δ`**: it sends the geometric Artin symbol of `x`
to `δ(x)`. -/
theorem padicGaloisCharacter_geometricArtinMap (δ : ℚ_[p]ˣ →ₜ* A) (x : ℚ_[p]ˣ) :
    padicGaloisCharacter δ (geometricArtinMap ℚ_[p] x) = δ x :=
  δ.padicGaloisCharacterOfZHat_geometricArtinMap_of_eq _ (zHat.lift_gen _) x

/-- **Uniqueness of the corresponding Galois character.** A continuous character of `G_{ℚ_p}^ab`
that sends the geometric Artin symbol of every `x` to `δ(x)` is `padicGaloisCharacter δ`. -/
theorem eq_padicGaloisCharacter {δ : ℚ_[p]ˣ →ₜ* A}
    {ψ : Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A}
    (h : ∀ x : ℚ_[p]ˣ, ψ (geometricArtinMap ℚ_[p] x) = δ x) : ψ = padicGaloisCharacter δ :=
  continuousMonoidHom_ext_geometricArtinMap fun x ↦ by
    rw [h, padicGaloisCharacter_geometricArtinMap]

/-- Through the arithmetic local Artin map, the Galois character of `δ` is `δ⁻¹`. -/
@[simp]
theorem padicGaloisCharacter_artinMap (δ : ℚ_[p]ˣ →ₜ* A) (x : ℚ_[p]ˣ) :
    padicGaloisCharacter δ (artinMap ℚ_[p] x) = (δ x)⁻¹ := by
  rw [← inv_inv (artinMap ℚ_[p] x), ← geometricArtinMap_apply, map_inv,
    padicGaloisCharacter_geometricArtinMap]

/-- **The correspondence is multiplicative.** -/
@[simp]
theorem padicGaloisCharacter_mul (δ δ' : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacter (δ * δ') = padicGaloisCharacter δ * padicGaloisCharacter δ' :=
  (eq_padicGaloisCharacter fun x ↦ by simp).symm

/-- The trivial character corresponds to the trivial Galois character. -/
@[simp]
theorem padicGaloisCharacter_one : padicGaloisCharacter (1 : ℚ_[p]ˣ →ₜ* A) = 1 :=
  (eq_padicGaloisCharacter fun x ↦ by simp).symm

variable (p) in
/-- **The Galois character of `x|x|` is the cyclotomic character.** -/
@[simp]
theorem padicGaloisCharacter_padicUnitPart :
    padicGaloisCharacter (padicUnitPart p) = abelianizedLocalCyclotomicCharacter p ℚ_[p] :=
  (eq_padicGaloisCharacter (abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic p)).symm

/-- **The Galois character of an unramified character** `μ_a` is trivial on inertia. -/
theorem padicGaloisCharacter_unramifiedCharacter_apply_of_mem_inertiaSubgroup (a : A)
    {σ : Field.absoluteGaloisGroup ℚ_[p]} (hσ : σ ∈ inertiaSubgroup ℚ_[p]) :
    padicGaloisCharacter (unramifiedCharacter ℚ_[p] a) σ = 1 :=
  (comp_geometricArtinMap_eq_unramifiedCharacter_iff
    (ψ := (unramifiedCharacter ℚ_[p] a).padicGaloisCharacter.toMonoidHom) |>.1
    (padicGaloisCharacter_geometricArtinMap _)).1 σ hσ

/-- **The Galois character of an unramified character** `μ_a` sends every geometric Frobenius
to `a`. -/
theorem padicGaloisCharacter_unramifiedCharacter_apply_of_isArithFrobeniusLift_inv (a : A)
    {σ : Field.absoluteGaloisGroup ℚ_[p]} (hσ : IsArithFrobeniusLift ℚ_[p] σ⁻¹) :
    padicGaloisCharacter (unramifiedCharacter ℚ_[p] a) σ = a :=
  (comp_geometricArtinMap_eq_unramifiedCharacter_iff
    (ψ := (unramifiedCharacter ℚ_[p] a).padicGaloisCharacter.toMonoidHom) |>.1
    (padicGaloisCharacter_geometricArtinMap _)).2 σ hσ

end ContinuousMonoidHom

namespace TauCeti.ClassFieldTheory

open _root_.ContinuousMonoidHom

variable (p : ℕ) [Fact p.Prime]
variable (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- **Characters of `ℚ_pˣ` are Galois characters.** For a profinite commutative group `A`, the
correspondence `δ ↦ padicGaloisCharacter δ` between continuous characters of `ℚ_pˣ` and of
`G_{ℚ_p}^ab` is a multiplicative bijection; its inverse composes a Galois character with the
geometric local Artin map. -/
def padicGaloisCharacterEquiv :
    (ℚ_[p]ˣ →ₜ* A) ≃* (Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A) where
  toFun := padicGaloisCharacter
  invFun ψ := ψ.comp ⟨geometricArtinMap ℚ_[p], continuous_geometricArtinMap ℚ_[p]⟩
  left_inv δ := ContinuousMonoidHom.ext (padicGaloisCharacter_geometricArtinMap δ)
  right_inv _ := (eq_padicGaloisCharacter fun _ ↦ rfl).symm
  map_mul' := padicGaloisCharacter_mul

variable {p A}

/-- `TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv` sends `δ` to its Galois character. -/
@[simp]
theorem padicGaloisCharacterEquiv_apply (δ : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacterEquiv p A δ = padicGaloisCharacter δ :=
  (rfl)

/-- The inverse of `TauCeti.ClassFieldTheory.padicGaloisCharacterEquiv` evaluates a Galois
character on geometric Artin symbols. -/
@[simp]
theorem padicGaloisCharacterEquiv_symm_apply_apply
    (ψ : Field.absoluteGaloisGroupAbelianization ℚ_[p] →ₜ* A) (x : ℚ_[p]ˣ) :
    (padicGaloisCharacterEquiv p A).symm ψ x = ψ (geometricArtinMap ℚ_[p] x) :=
  (rfl)

end TauCeti.ClassFieldTheory

namespace ContinuousMonoidHom

open TauCeti.ClassFieldTheory

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A]

/-- **The correspondence is injective**: a character of `ℚ_pˣ` is determined by its Galois
character. -/
theorem padicGaloisCharacter_injective :
    Function.Injective (padicGaloisCharacter : (ℚ_[p]ˣ →ₜ* A) → _) :=
  (padicGaloisCharacterEquiv p A).injective

/-- **The correspondence commutes with inverses.** -/
@[simp]
theorem padicGaloisCharacter_inv (δ : ℚ_[p]ˣ →ₜ* A) :
    padicGaloisCharacter δ⁻¹ = (padicGaloisCharacter δ)⁻¹ :=
  map_inv (padicGaloisCharacterEquiv p A) δ

end ContinuousMonoidHom
