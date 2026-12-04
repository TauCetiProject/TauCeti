/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Completion
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.RingTheory.AdicCompletion.Filtered

/-!
# The universal property of the integral adic completed enveloping algebra

Let `I` be an ideal of a commutative ring `R` and `L` an `R`-Lie algebra, with integral completed
enveloping algebra `Û(L) = I.envelopingAdicCompletion L`, the inverse limit of the rings
`U(L) / Iⁿ U(L)`. For `I = (π)` in a complete discrete valuation ring this is the `π`-adically
completed enveloping algebra of a Lie lattice.

A Lie algebra map `φ : L → B` into an `I`-adically complete `R`-algebra `B`, which need not be
commutative, extends to an algebra map `Û(L) → B` (`Ideal.envelopingAdicLift`): lift `φ` to
`U(L)`, complete, and identify `B` with its own completion. The extension is continuous, being
computed at each finite order by the lift of `φ` to `U(L)`. When `I` is finitely generated, every
algebra map out of `Û(L)` into an `I`-adically separated algebra is determined by its values on
`L` (`Ideal.envelopingAdicCompletion_algHom_ext`), and `Ideal.envelopingAdicLiftEquiv` identifies
Lie algebra maps `L → B` with algebra maps `Û(L) → B`.

These are the maps out of `Û(L)` that the theory of completed enveloping algebras uses: maps to
other complete algebras such as `Û(L')` for a Lie algebra map `L → L'`
(`Ideal.envelopingAdicMap`), or to matrix algebras over a complete ring, giving the
representations of `Û(L)` on lattices in `L`-modules.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 and §10.4.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §4.
-/

public section

noncomputable section

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) {L : Type*} [LieRing L] [LieAlgebra R L]
  {B : Type*} [Ring B] [Algebra R B]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-! ### Extension of Lie algebra maps -/

section Lift

variable [IsAdicComplete I B]

/-- The extension of a Lie algebra map `φ : L → B` into an `I`-adically complete `R`-algebra to
the integral completed enveloping algebra: the extension of `UniversalEnvelopingAlgebra.lift R φ`
to the completion. -/
def envelopingAdicLift (φ : L →ₗ⁅R⁆ B) : I.envelopingAdicCompletion L →ₐ[R] B :=
  I.extendedIdealCompletionExtension (_root_.UniversalEnvelopingAlgebra.lift R φ)

/-- On the image of `U(L)`, the extension of `φ` is the lift of `φ` to `U(L)`. -/
@[simp]
theorem envelopingAdicLift_toCompletion (φ : L →ₗ⁅R⁆ B) (u : U) :
    I.envelopingAdicLift φ ((I.map (algebraMap R U)).algFiltration.toCompletion u) =
      _root_.UniversalEnvelopingAlgebra.lift R φ u :=
  I.extendedIdealCompletionExtension_toCompletion _ u

/-- The extension of `φ` restricts to the lift of `φ` along `U(L) → Û(L)`. -/
@[simp]
theorem envelopingAdicLift_comp_toCompletionₐ (φ : L →ₗ⁅R⁆ B) :
    (I.envelopingAdicLift φ).comp (I.envelopingAdicToCompletionₐ L) =
      _root_.UniversalEnvelopingAlgebra.lift R φ :=
  I.extendedIdealCompletionExtension_comp_toCompletionₐ _

/-- The extension of `φ` sends the image of `x : L` to `φ x`. -/
theorem envelopingAdicLift_toCompletion_ι (φ : L →ₗ⁅R⁆ B) (x : L) :
    I.envelopingAdicLift φ ((I.map (algebraMap R U)).algFiltration.toCompletion
      (_root_.UniversalEnvelopingAlgebra.ι R x)) = φ x := by
  rw [envelopingAdicLift_toCompletion, _root_.UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Modulo each power of the extended ideal of `B`, the extension of `φ` is the lift of `φ` to
`U(L)` applied to the corresponding finite-order projection: the extension is continuous. -/
@[simp]
theorem mk_envelopingAdicLift (φ : L →ₗ⁅R⁆ B) (k : ℕ) (x : I.envelopingAdicCompletion L) :
    Ideal.Quotient.mk _ (I.envelopingAdicLift φ x) =
      Ideal.quotientMapₐ _ (_root_.UniversalEnvelopingAlgebra.lift R φ)
        (map_algebraMap_pow_le_comap I _ (k + 1)) (extendedIdealCompletionProjection I k x) :=
  I.mk_extendedIdealCompletionExtension _ k x

end Lift

/-! ### Uniqueness -/

/-- Over a finitely generated ideal, algebra maps from the integral completed enveloping algebra
into an `I`-adically separated algebra agree once they agree on the image of `L`. -/
theorem envelopingAdicCompletion_algHom_ext (hI : I.FG) [IsHausdorff I B]
    {g₁ g₂ : I.envelopingAdicCompletion L →ₐ[R] B}
    (h : ∀ x : L,
      g₁ ((I.map (algebraMap R U)).algFiltration.toCompletion
          (_root_.UniversalEnvelopingAlgebra.ι R x)) =
        g₂ ((I.map (algebraMap R U)).algFiltration.toCompletion
          (_root_.UniversalEnvelopingAlgebra.ι R x))) :
    g₁ = g₂ :=
  I.extendedIdealCompletion_algHom_ext hI
    (_root_.UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => by simpa using h x))

/-- **The universal property of the integral completed enveloping algebra.** Over a finitely
generated ideal, an algebra map from `Û(L)` into an `I`-adically complete algebra sends the image
of each `x : L` to `φ x` exactly when it is the extension of `φ`. -/
theorem envelopingAdicLift_unique (hI : I.FG) [IsAdicComplete I B] (φ : L →ₗ⁅R⁆ B)
    (g : I.envelopingAdicCompletion L →ₐ[R] B) :
    (∀ x : L, g ((I.map (algebraMap R U)).algFiltration.toCompletion
      (_root_.UniversalEnvelopingAlgebra.ι R x)) = φ x) ↔ g = I.envelopingAdicLift φ := by
  refine ⟨fun hg => I.envelopingAdicCompletion_algHom_ext hI fun x => ?_, fun hg x => ?_⟩ <;>
    rw [hg, envelopingAdicLift_toCompletion_ι]

/-- Over a finitely generated ideal, Lie algebra maps from `L` into an `I`-adically complete
algebra `B` correspond to algebra maps from the integral completed enveloping algebra to `B`. -/
def envelopingAdicLiftEquiv (hI : I.FG) [IsAdicComplete I B] :
    (L →ₗ⁅R⁆ B) ≃ (I.envelopingAdicCompletion L →ₐ[R] B) where
  toFun := I.envelopingAdicLift
  invFun g := (_root_.UniversalEnvelopingAlgebra.lift R).symm
    (g.comp (I.envelopingAdicToCompletionₐ L))
  left_inv φ := by
    simp only [envelopingAdicLift_comp_toCompletionₐ, Equiv.symm_apply_apply]
  right_inv g := ((I.envelopingAdicLift_unique hI _ g).mp fun x => by simp).symm

/-- The equivalence `envelopingAdicLiftEquiv` is the extension `envelopingAdicLift`. -/
@[simp]
theorem envelopingAdicLiftEquiv_apply (hI : I.FG) [IsAdicComplete I B] (φ : L →ₗ⁅R⁆ B) :
    I.envelopingAdicLiftEquiv hI φ = I.envelopingAdicLift φ := (rfl)

/-- The inverse of `envelopingAdicLiftEquiv` evaluates an algebra map on the image of `L`. -/
@[simp]
theorem envelopingAdicLiftEquiv_symm_apply (hI : I.FG) [IsAdicComplete I B]
    (g : I.envelopingAdicCompletion L →ₐ[R] B) (x : L) :
    (I.envelopingAdicLiftEquiv hI).symm g x =
      g ((I.map (algebraMap R U)).algFiltration.toCompletion
        (_root_.UniversalEnvelopingAlgebra.ι R x)) := by
  simp [envelopingAdicLiftEquiv]

/-! ### Functoriality -/

section Map

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] {L'' : Type*} [LieRing L'']
  [LieAlgebra R L'']

/-- The algebra map of integral completed enveloping algebras induced by a Lie algebra map. -/
def envelopingAdicMap (f : L →ₗ⁅R⁆ L') :
    I.envelopingAdicCompletion L →ₐ[R] I.envelopingAdicCompletion L' :=
  I.extendedIdealCompletionMap (TauCeti.UniversalEnvelopingAlgebra.map R f)

/-- On the image of `U(L)`, the induced map is the induced map of enveloping algebras. -/
@[simp]
theorem envelopingAdicMap_toCompletion (f : L →ₗ⁅R⁆ L') (u : U) :
    I.envelopingAdicMap f ((I.map (algebraMap R U)).algFiltration.toCompletion u) =
      (I.map (algebraMap R (_root_.UniversalEnvelopingAlgebra R L'))).algFiltration.toCompletion
        (TauCeti.UniversalEnvelopingAlgebra.map R f u) :=
  I.extendedIdealCompletionMap_toCompletion _ u

/-- The induced map sends the image of `x : L` to the image of `f x`. -/
theorem envelopingAdicMap_toCompletion_ι (f : L →ₗ⁅R⁆ L') (x : L) :
    I.envelopingAdicMap f ((I.map (algebraMap R U)).algFiltration.toCompletion
        (_root_.UniversalEnvelopingAlgebra.ι R x)) =
      (I.map (algebraMap R (_root_.UniversalEnvelopingAlgebra R L'))).algFiltration.toCompletion
        (_root_.UniversalEnvelopingAlgebra.ι R (f x)) := by
  rw [envelopingAdicMap_toCompletion, TauCeti.UniversalEnvelopingAlgebra.map_ι]

/-- At each finite order, the induced map is the induced map of quotients of enveloping
algebras. -/
@[simp]
theorem extendedIdealCompletionProjection_envelopingAdicMap (f : L →ₗ⁅R⁆ L') (k : ℕ)
    (x : I.envelopingAdicCompletion L) :
    extendedIdealCompletionProjection I k (I.envelopingAdicMap f x) =
      Ideal.quotientMapₐ _ (TauCeti.UniversalEnvelopingAlgebra.map R f)
        (map_algebraMap_pow_le_comap I _ (k + 1)) (extendedIdealCompletionProjection I k x) :=
  I.extendedIdealCompletionProjection_extendedIdealCompletionMap _ k x

/-- The identity Lie algebra map induces the identity. -/
@[simp]
theorem envelopingAdicMap_id :
    I.envelopingAdicMap (LieHom.id : L →ₗ⁅R⁆ L) = AlgHom.id R (I.envelopingAdicCompletion L) := by
  rw [envelopingAdicMap, TauCeti.UniversalEnvelopingAlgebra.map_id, extendedIdealCompletionMap_id]

/-- The induced maps compose. -/
theorem envelopingAdicMap_comp (g : L' →ₗ⁅R⁆ L'') (f : L →ₗ⁅R⁆ L') :
    I.envelopingAdicMap (g.comp f) = (I.envelopingAdicMap g).comp (I.envelopingAdicMap f) := by
  rw [envelopingAdicMap, TauCeti.UniversalEnvelopingAlgebra.map_comp,
    extendedIdealCompletionMap_comp, envelopingAdicMap, envelopingAdicMap]

/-- Extending `φ` after the map induced by `f` is the extension of `φ ∘ f`. -/
@[simp]
theorem envelopingAdicLift_comp_envelopingAdicMap [IsAdicComplete I B] (φ : L' →ₗ⁅R⁆ B)
    (f : L →ₗ⁅R⁆ L') :
    (I.envelopingAdicLift φ).comp (I.envelopingAdicMap f) = I.envelopingAdicLift (φ.comp f) := by
  have h : (_root_.UniversalEnvelopingAlgebra.lift R φ).comp
      (TauCeti.UniversalEnvelopingAlgebra.map R f) =
        _root_.UniversalEnvelopingAlgebra.lift R (φ.comp f) :=
    _root_.UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => by
      simp only [AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.comp_apply,
        TauCeti.UniversalEnvelopingAlgebra.map_ι, _root_.UniversalEnvelopingAlgebra.lift_ι_apply])
  rw [envelopingAdicLift, envelopingAdicMap,
    extendedIdealCompletionExtension_comp_extendedIdealCompletionMap, h, envelopingAdicLift]

end Map

end Ideal
