/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.CotangentArrow
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.FirstOrder

/-!
# The bracket of the isomonodromy algebroid on modules at a central character

Let `L` be a nonzero finite-dimensional Lie algebra with nondegenerate Killing form over a field `K`
of characteristic zero, and suppose that the critical-level Sugawara homomorphism from the functions
on `PGL₂`-opers to the center of the completed enveloping algebra `Û` is surjective. Let the
outer derivations of `Û` given by the continuous differentials `ξ` and `η` on opers be represented
by continuous derivations `D` and `E`. For scalars `e` and `f` of square zero in a commutative
`K`-algebra `S`, twisting by `1 + e D` is an equivalence

`T_e(D) : modules with the character of p ≌ modules with the character of the flow of p along ξ`,

which lies over the arrow of `ξ` in the isomonodromy groupoid of opers. This file compares the
commutators of the arrows with those of the equivalences.

* The four arrows of `ξ`, `η`, `-ξ` and `-η`, each starting at the target of the preceding one, have
  as composite the arrow of `[ξ, η]` for the scalar `e f`
  (`TauCeti.ProjectiveGeneralLinear.gauge_cotangentOperArrow_commutator`).
* The equivalences over the same four arrows have as composite the restriction along
  `1 + e f [D, E]` (`TauCeti.CurrentAlgebra.mixedCotangentTransport_eq` and
  `TauCeti.derivationLieAlgebra.mixedTransportIso`).
* Let `ζ` be a differential whose arrow for `e f` has the same gauge transformation as the composite
  of the four arrows, for example `ζ = [ξ, η]`, and let `F` represent the outer derivation of `ζ`.
  Then `T_(e f)(F)` is isomorphic to the composite of the four equivalences, by the action of an
  element `1 + e f b` with `b ∈ Û` (`TauCeti.CurrentAlgebra.exists_mixedCotangentTransport_iso`).

The outer derivation of `[ξ, η]` is the class of `[D, E]`, with the same sign. Here the bracket on
differentials is that with `[df, dg] = c d{f, g}`, and `c = -(6 / (a dim L))` is the factor for
which the Sugawara homomorphism is a Poisson map.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.3 and 7.4, for the
  action of the isomonodromy algebroid of opers on modules at the critical level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007), §10.3,
  for the fibers of the category of modules over the space of opers.
-/

public section

noncomputable section

open CategoryTheory Derivation
open TauCeti TauCeti.derivationLieAlgebra TauCeti.HopfAlgebra TauCeti.LaurentCoordinateAlgebra
  TauCeti.ProjectiveGeneralLinear
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe w u

variable {K : Type u} {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [Nontrivial L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)
  (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h)) [Invertible (2 : K)]

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

-- the bracket on the functions on opers for which `sugawaraOperHom` is a Poisson map
local notation "c" => -(6 / (a * Module.finrank K L))
local notation "ρ" => c • completedOperPoisson K
local notation "hρ" => continuous_smul_completedOperPoisson K c

variable {S : Type*} [CommRing S] [Algebra K S] [Invertible (2 : S)] {e f : S}
  (he : e * e = 0) (hf : f * f = 0)
  {ξ η ζ : CompletedDifferential Unit K}
  {D E F : continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}

-- `D`, `E` and `F` represent the outer derivations of `ξ`, `η` and `ζ`
variable
  (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation K (CompletedEnveloping Φ hΦ hΦs a)) =
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential
      (-(6 / (a * Module.finrank K L)) • completedOperPoisson K)
      (continuous_smul_completedOperPoisson K _) ξ))
  (hE : (LieIdeal.mkQ _ E : ContinuousOuterDerivation K (CompletedEnveloping Φ hΦ hΦs a)) =
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential
      (-(6 / (a * Module.finrank K L)) • completedOperPoisson K)
      (continuous_smul_completedOperPoisson K _) η))
  (hF : (LieIdeal.mkQ _ F : ContinuousOuterDerivation K (CompletedEnveloping Φ hΦ hΦs a)) =
    sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential
      (-(6 / (a * Module.finrank K L)) • completedOperPoisson K)
      (continuous_smul_completedOperPoisson K _) ζ))
  (p : S⸨X⸩)

include hD in
/-- **The motion of the central character is the flow of the oper**: the derivation `D` which
represents the outer derivation of `ξ` moves the character of the oper `p` to the character of the
oper `p + e P_p(v)`, for the label `v` of `ξ`. -/
theorem firstOrderCharacter_operCentralCharacter_eq_operFlow :
    (restrictCenter K Û D).firstOrderCharacter e he (operCentralCharacter h hs p) =
      operCentralCharacter h hs (operFlow c e ξ p) := by
  rw [firstOrderCharacter_operCentralCharacter_of_mkQ_eq h hs e he p hD, operFlow_def,
    operLabel_def]

omit [CharZero K] [Nontrivial L] in
include hD hE in
/-- If `D` and `E` represent the outer derivations of `ξ` and `η`, their commutator represents the
outer derivation of `[ξ, η]`. -/
theorem mkQ_lie_eq_sugawaraOuterDerivationHom :
    (LieIdeal.mkQ _ ⁅D, E⁆ : ContinuousOuterDerivation K Û) =
      sugawaraOuterDerivationHom hΦ hΦs h (PoissonBracket.ofCompletedDifferential ρ hρ
        ((ρ).completedKoszulBracket hρ ξ η)) := by
  rw [LieHom.map_lie, hD, hE, ← LieHom.map_lie,
    PoissonBracket.ofCompletedDifferential_lie_ofCompletedDifferential]

include hf hD hE in
/-- **The mixed motion of the central character**: the derivation `[D, E]` moves the character of
`p` for the scalar `e f` to the character of the endpoint of the four flows of `ξ`, `η`, `-ξ` and
`-η`. -/
theorem firstOrderCharacter_lie_operCentralCharacter :
    (restrictCenter K Û
        ⁅(D : derivationLieAlgebra K Û), (E : derivationLieAlgebra K Û)⁆).firstOrderCharacter
        (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) (operCentralCharacter h hs p) =
      operCentralCharacter h hs
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p)))) := by
  rw [operFlow_commutator ξ η p he hf hρ,
    ← firstOrderCharacter_operCentralCharacter_eq_operFlow h hs _
      (mkQ_lie_eq_sugawaraOuterDerivationHom h hD hE), LieSubalgebra.coe_bracket]

variable {p} in
/-- **The equivalence over the arrow of `ξ`**, from the modules with the character of `p` to those
with the character of `p'`, the flow of `p` along `ξ`: the twist by `1 + e D`, for a derivation `D`
which represents the outer derivation of `ξ`. -/
abbrev cotangentTransport {p' : S⸨X⸩} (hp : operFlow c e ξ p = p') :
    (relativeOperModules.{w} h hs p).FullSubcategory ≌
      (relativeOperModules.{w} h hs p').FullSubcategory :=
  firstOrderTransport.{w} e he (mem_continuousDerivationLieAlgebra.1 D.property)
    ((firstOrderCharacter_operCentralCharacter_eq_operFlow h hs he hD p).trans (by rw [hp]))

/-- **The equivalence over the commutator path**: the composite of the twists by `1 + e D`,
`1 + f E`, `1 - e D` and `1 - f E`, from the modules with the character of `p` to those with
the character of the endpoint of the four flows. -/
abbrev mixedCotangentTransport :
    (relativeOperModules.{w} h hs p).FullSubcategory ⥤
      (relativeOperModules.{w} h hs (operFlow c f (-η) (operFlow c e (-ξ)
        (operFlow c f η (operFlow c e ξ p))))).FullSubcategory :=
  mixedTransport.{w} he hf (mem_continuousDerivationLieAlgebra.1 D.property)
    (mem_continuousDerivationLieAlgebra.1 E.property)
    (firstOrderCharacter_lie_operCentralCharacter h hs he hf hD hE p)

/-- The equivalence over the commutator path is the composite of the equivalences over the arrows of
`ξ` and `η` and the inverses of those over the arrows of `ξ` and `η` which end at the opers reached
after two and after three steps. -/
theorem mixedCotangentTransport_eq :
    mixedCotangentTransport.{w} h hs he hf hD hE p =
      (cotangentTransport h hs he hD rfl).functor ⋙ (cotangentTransport h hs hf hE rfl).functor ⋙
        (cotangentTransport h hs he hD (operFlow_operFlow_neg _ _ _ he)).inverse ⋙
          (cotangentTransport h hs hf hE (operFlow_operFlow_neg _ _ _ hf)).inverse :=
  mixedTransport_eq ..

/-- **The bracket of opers and of modules.** Let `ζ` be a differential whose arrow at `p` for the
scalar `e f` has the same gauge transformation as the composite of the arrows of `ξ`, `η`, `-ξ` and
`-η`, and let `F` represent the outer derivation of `ζ`. Then the equivalence over the arrow of `ζ`
is isomorphic to the one over the commutator path. After the identification of the latter with the
restriction along `1 + e f [D, E]`, which is the identity on elements, the isomorphism is the action
of an element `1 + e f b` with `b ∈ Û`. -/
theorem exists_mixedCotangentTransport_iso
    (hζ : IsomonodromyGroupoid.gauge (cotangentOperArrow c ζ p (e := e * f)
        (by rw [mul_mul_mul_comm, he, zero_mul])) =
      IsomonodromyGroupoid.gauge (cotangentOperArrow c ξ p he ≫ cotangentOperArrow c η _ hf ≫
        cotangentOperArrow c (-ξ) _ he ≫ cotangentOperArrow c (-η) _ hf)) :
    ∃ (b : Û) (i : (cotangentTransport.{w} h hs (e := e * f)
          (by rw [mul_mul_mul_comm, he, zero_mul]) hF (eq_of_gauge_eq hζ)).functor ≅
        mixedCotangentTransport.{w} h hs he hf hD hE p),
      ∀ (M : (relativeOperModules.{w} h hs p).FullSubcategory) (m : M.obj),
        ((i ≪≫ (mixedTransportIso he hf (mem_continuousDerivationLieAlgebra.1
            ⁅D, E⁆.property)).symm).hom.app M).hom.hom m =
          (1 + (e * f) ⊗ₜ[K] b : S ⊗[K] Û) • m := by
  have hv := (gauge_cotangentOperArrow_eq_iff _ (neg_six_div_ne_zero h).isUnit).1
    (hζ.trans (gauge_cotangentOperArrow_commutator ξ η p he hf hρ))
  obtain ⟨b, i, hi⟩ := exists_firstOrderTransport_iso_of_smul_valueAt_eq.{w} h hs (e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) hF (mkQ_lie_eq_sugawaraOuterDerivationHom h hD hE) hv
    _ (firstOrderCharacter_lie_operCentralCharacter h hs he hf hD hE p)
  exact ⟨b, i ≪≫ mixedTransportIso he hf _, by simpa using hi⟩

end TauCeti.CurrentAlgebra
