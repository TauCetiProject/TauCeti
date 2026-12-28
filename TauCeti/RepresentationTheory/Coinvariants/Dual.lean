/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.Algebra.Module.Injective.Bidual
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Duality between invariants and coinvariants

Let `S` be a normal subgroup of `G` and `χ` a character of `G ⧸ S`. Write `D` for the linear
dual twisted by `χ`, inflating the character to `G` when necessary. There are two comparisons
of representations of `G ⧸ S`, both natural in `V`.

* An invariant functional descends to the coinvariants, giving `(D V)^S ≅ D(V_S)`.
* Restricting functionals to fixed vectors gives `(D V)_S → D(V^S)`. For reflexive `V`
  this is an isomorphism exactly when `(D V)_S` is reflexive. In particular it is an
  isomorphism for finite modules over a Noetherian self-injective ring.

For inertia at a puncture of a curve, these pairings relate the invariant stalk to the
coinvariants occurring in the costalk, retaining the action of Frobenius. The order of
inertia need not be invertible in the coefficient ring. See SGA 4½, *Dualité*, §1.3,
and Deligne, *La conjecture de Weil I*, (2.14) E.

We use `Representation.coinvariantsPairing` and its right-hand bijectivity from
`TauCeti.RepresentationTheory.Dual`. The converse direction uses Mathlib's
`LinearMap.IsPerfPair.of_bijective`.
-/

public section

open CategoryTheory Representation

namespace Representation

variable {R G X Y : Type*} [CommRing R] [Group G] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- Suppose an invariant pairing identifies `Y` with the dual of `X`. The induced map from
the coinvariants of `X` to the dual of the invariants of `Y` is bijective exactly when the
coinvariants are reflexive. -/
theorem coinvariantsPairing_bijective_iff (σ : Representation R G Y) (ρ : Representation R G X)
    {B : Y →ₗ[R] X →ₗ[R] R} (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x)
    (hb : Function.Bijective B) :
    Function.Bijective (coinvariantsPairing σ ρ B hB) ↔ Module.IsReflexive R ρ.Coinvariants := by
  have h := coinvariantsPairing_flip_bijective σ ρ hB hb
  constructor
  · intro h'
    let : (coinvariantsPairing σ ρ B hB).IsPerfPair := ⟨h', h⟩
    exact Module.IsReflexive.of_isPerfPair (coinvariantsPairing σ ρ B hB)
  · intro h'
    exact (LinearMap.IsPerfPair.of_bijective _ h).bijective_right

end Representation

namespace Rep

universe u v w

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
  (S : Subgroup G) [S.Normal] (χ : G ⧸ S →* Rˣ)

private theorem twistedDual_apply_subgroup (V : Rep.{w} R G) (s : S)
    (φ : Module.Dual R V) (x : V) :
    (twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ s.val φ (V.ρ s.val x) = φ x := by
  simp [twistedDual, Module.Dual.transpose_apply, (QuotientGroup.eq_one_iff _).2 s.property]

/-- An invariant twisted functional descends uniquely to the coinvariants. This identification
respects the quotient action even when the subgroup is infinite or has noninvertible order. -/
noncomputable def invariantsTwistedDualIsoTwistedDualCoinvariants (V : Rep.{w} R G) :
    (twistedDual (χ.comp (QuotientGroup.mk' S)) V).quotientToInvariants S ≅
      twistedDual χ (V.quotientToCoinvariants S) :=
  Rep.mkIso <| .mk (LinearEquiv.ofBijective _ (coinvariantsPairing_flip_bijective
    ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype) (V.ρ.comp S.subtype)
    (B := LinearMap.id) (twistedDual_apply_subgroup S χ V) Function.bijective_id)) fun g ↦ by
      induction g using QuotientGroup.induction_on with | H g => ?_
      refine LinearMap.ext fun φ ↦ LinearMap.ext fun c ↦ ?_
      obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (V.ρ.comp S.subtype) c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply,
        LinearMap.flip_apply, charTwist_apply_apply, LinearMap.smul_apply, dual_apply_apply,
        ← QuotientGroup.mk_inv, quotientToCoinvariants, ofQuotient_coe_apply, toCoinvariants_mk]
      -- Match through the underlying modules of the bundled representations.
      erw [coinvariantsPairing_mk_apply, coinvariantsPairing_mk_apply]
      simp [Module.Dual.transpose_apply]

-- Simplify before simp unfolds the bundled quotient representations inside the arguments.
/-- Descent evaluates on a class by evaluating the original functional on its representative. -/
@[simp↓]
theorem invariantsTwistedDualIsoTwistedDualCoinvariants_hom_apply_mk (V : Rep.{w} R G)
    (φ : (twistedDual (χ.comp (QuotientGroup.mk' S)) V).quotientToInvariants S) (x : V) :
    (invariantsTwistedDualIsoTwistedDualCoinvariants S χ V).hom.hom φ
      (Coinvariants.mk (V.ρ.comp S.subtype) x) = φ.val x :=
  coinvariantsPairing_mk_apply _ _ _ _ x φ

/-- Pullback along the quotient map is inverse to descent. -/
@[simp↓]
theorem invariantsTwistedDualIsoTwistedDualCoinvariants_inv_apply (V : Rep.{w} R G)
    (ψ : twistedDual χ (V.quotientToCoinvariants S)) (x : V) :
    ((invariantsTwistedDualIsoTwistedDualCoinvariants S χ V).inv.hom ψ).val x =
      ψ (Coinvariants.mk (V.ρ.comp S.subtype) x) := by
  rw [← invariantsTwistedDualIsoTwistedDualCoinvariants_hom_apply_mk, Rep.hom_inv_apply]

/-- Descent of invariant functionals is natural in the representation. -/
@[reassoc]
theorem invariantsTwistedDualIsoTwistedDualCoinvariants_hom_naturality
    {V W : Rep.{w} R G} (f : V ⟶ W) :
    (quotientToInvariantsFunctor R S).map (twistedDualMap (χ.comp (QuotientGroup.mk' S)) f) ≫
        (invariantsTwistedDualIsoTwistedDualCoinvariants S χ V).hom =
      (invariantsTwistedDualIsoTwistedDualCoinvariants S χ W).hom ≫
        twistedDualMap χ ((quotientToCoinvariantsFunctor R S).map f) := by
  ext φ x
  simp only [hom_comp_toLinearMap, LinearMap.comp_apply]
  -- On a representative both sides evaluate φ on f x. Use erw through the functor objects.
  erw [invariantsTwistedDualIsoTwistedDualCoinvariants_hom_apply_mk,
    twistedDualMap_hom_apply χ, quotientToCoinvariantsFunctor_map_hom_mk,
    invariantsTwistedDualIsoTwistedDualCoinvariants_hom_apply_mk]
  exact twistedDualMap_hom_apply _ f φ.val x

/-- Restriction to fixed vectors factors through the coinvariants of the twisted dual. -/
noncomputable def coinvariantsTwistedDualToTwistedDualInvariants (V : Rep.{w} R G) :
    (twistedDual (χ.comp (QuotientGroup.mk' S)) V).quotientToCoinvariants S ⟶
      twistedDual χ (V.quotientToInvariants S) :=
  Rep.ofHom ⟨coinvariantsPairing (V.ρ.comp S.subtype)
    ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype)
    (Module.Dual.eval R V) (fun s x φ ↦ twistedDual_apply_subgroup S χ V s φ x), fun g ↦ by
      induction g using QuotientGroup.induction_on with | H g => ?_
      refine LinearMap.ext fun c ↦ LinearMap.ext fun x ↦ ?_
      obtain ⟨φ, rfl⟩ := Coinvariants.mk_surjective
        ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype) c
      simp only [LinearMap.comp_apply, ofQuotient_coe_apply,
        toCoinvariants_mk, charTwist_apply_apply, LinearMap.smul_apply, dual_apply_apply]
      erw [coinvariantsPairing_mk_apply, coinvariantsPairing_mk_apply]
      simp [Module.Dual.transpose_apply, ← QuotientGroup.mk_inv]⟩

/-- A representative of a coinvariant class restricts to its image on the fixed submodule. -/
@[simp↓]
theorem coinvariantsTwistedDualToTwistedDualInvariants_mk (V : Rep.{w} R G)
    (φ : Module.Dual R V) :
    (coinvariantsTwistedDualToTwistedDualInvariants S χ V).hom
      (Coinvariants.mk ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype) φ) =
        (invariants (V.ρ.comp S.subtype)).dualRestrict φ :=
  LinearMap.ext fun x ↦ coinvariantsPairing_mk_apply _ _ _ _ φ x

/-- Restriction of functionals to invariants is natural in the representation. -/
@[reassoc]
theorem coinvariantsTwistedDualToTwistedDualInvariants_naturality
    {V W : Rep.{w} R G} (f : V ⟶ W) :
    (quotientToCoinvariantsFunctor R S).map (twistedDualMap (χ.comp (QuotientGroup.mk' S)) f) ≫
        coinvariantsTwistedDualToTwistedDualInvariants S χ V =
      coinvariantsTwistedDualToTwistedDualInvariants S χ W ≫
        twistedDualMap χ ((quotientToInvariantsFunctor R S).map f) := by
  ext c x
  obtain ⟨φ, rfl⟩ := Coinvariants.mk_surjective
    ((twistedDual (χ.comp (QuotientGroup.mk' S)) W).ρ.comp S.subtype) c
  simp only [hom_comp_toLinearMap, LinearMap.comp_apply]
  -- The functor on invariants restricts f, so both sides evaluate φ on f x.
  erw [quotientToCoinvariantsFunctor_map_hom_mk,
    coinvariantsTwistedDualToTwistedDualInvariants_mk, twistedDualMap_hom_apply χ,
    coinvariantsTwistedDualToTwistedDualInvariants_mk, Submodule.dualRestrict_apply,
    Submodule.dualRestrict_apply]
  exact twistedDualMap_hom_apply _ f φ x.val

/-- For a reflexive representation the restriction map is an isomorphism precisely when
the coinvariants of its twisted dual are reflexive. -/
theorem isIso_coinvariantsTwistedDualToTwistedDualInvariants_iff (V : Rep.{w} R G)
    [Module.IsReflexive R V] :
    IsIso (coinvariantsTwistedDualToTwistedDualInvariants S χ V) ↔
      Module.IsReflexive R
        (Coinvariants ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact coinvariantsPairing_bijective_iff (V.ρ.comp S.subtype)
    ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype)
    (B := Module.Dual.eval R V) (fun s x φ ↦ twistedDual_apply_subgroup S χ V s φ x)
    (Module.bijective_dual_eval R V)

/-- In particular restriction is an isomorphism for finite modules over Noetherian
self-injective rings, including quotients of a discrete valuation ring by a uniformizer power. -/
instance (V : Rep.{w} R G) [Module.IsReflexive R V]
    [Module.IsReflexive R
      (Coinvariants ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype))] :
    IsIso (coinvariantsTwistedDualToTwistedDualInvariants S χ V) :=
  (isIso_coinvariantsTwistedDualToTwistedDualInvariants_iff S χ V).2 inferInstance

/-- The inverse sends a functional on fixed vectors to the class of any extension. -/
@[simp↓]
theorem inv_coinvariantsTwistedDualToTwistedDualInvariants_dualRestrict (V : Rep.{w} R G)
    [IsIso (coinvariantsTwistedDualToTwistedDualInvariants S χ V)] (φ : Module.Dual R V) :
    (inv (coinvariantsTwistedDualToTwistedDualInvariants S χ V)).hom
        ((invariants (V.ρ.comp S.subtype)).dualRestrict φ) =
      Coinvariants.mk ((twistedDual (χ.comp (QuotientGroup.mk' S)) V).ρ.comp S.subtype) φ := by
  rw [← coinvariantsTwistedDualToTwistedDualInvariants_mk S χ V]
  exact Rep.inv_hom_apply _ _ (asIso (coinvariantsTwistedDualToTwistedDualInvariants S χ V)) _

-- Check that the reflexivity instances apply without any projectivity assumption.
example [IsNoetherianRing R] [Module.Injective R R] (V : Rep.{w} R G) [Module.Finite R V] :
    IsIso (coinvariantsTwistedDualToTwistedDualInvariants S χ V) := by
  infer_instance

end Rep
