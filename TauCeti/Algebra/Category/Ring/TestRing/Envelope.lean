/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.TestRing
public import TauCeti.RingTheory.TestRing.SolutionClosed

/-!
# Functorial test-ring envelopes for small families of commutative rings

Given a family `R : J → CommRingCat.{u}` of commutative rings indexed by `J : Type u`, this file
constructs an explicit functor `TauCeti.TestRingCat.envelopeFunctor R` from `CommRingCat.{u}` to
`TestRingCat.{u}` together with a natural transformation `TauCeti.TestRingCat.envelopeUnit R` from
`𝟭 CommRingCat.{u}` to `envelopeFunctor R ⋙ CommRingCat.isTestRing.ι` such that every ring
homomorphism from any `R o` to a test ring `A` (in an arbitrary universe `v`) factors through
`(envelopeUnit R).app (R o)`.

The construction combines `TauCeti.TestRing.exists_isSolutionClosed` with stability of test rings
under products (`TauCeti.IsTestRing.pi`): every homomorphism `φ : R o →+* A` to a test ring extends
to `g : MvPolynomial (SolutionName (R o)) (R o) →+* A` whose quotient by `RingHom.ker g` is a
`u`-small test ring embedding into `A`. Taking the product over all homomorphisms from `S` into
this `u`-small family of test-ring quotients yields `envelopeFunctor R`.

## Main definitions and results

* `TauCeti.TestRingCat.EnvelopeQuotient`, `EnvelopeIndex`: the `u`-small family of test-ring
  quotients of `MvPolynomial (SolutionName (R o)) (R o)` and pairs `(q, f : S →+* q.Ring)`.
* `TauCeti.TestRingCat.envelopeFunctor`: the functor `CommRingCat.{u} ⥤ TestRingCat.{u}` sending
  `S` to the product of `x.fst.Ring` over `x : EnvelopeIndex R S`.
* `TauCeti.TestRingCat.envelopeUnit`: the natural transformation
  `𝟭 CommRingCat.{u} ⟶ envelopeFunctor R ⋙ CommRingCat.isTestRing.ι`.
* `TauCeti.TestRingCat.exists_ringHom_comp_envelopeUnit`: every ring homomorphism `φ : R o →+* A`
  into a test ring `A : Type v` (in any universe `v`) factors through `(envelopeUnit R).app (R o)`.
* `TauCeti.TestRingCat.exists_ringHom_comp_envelopeUnit_of_comp`: any homomorphism `S →+* A` into a
  test ring factoring through some `R o` also factors through `(envelopeUnit R).app S`.
* `TauCeti.TestRingCat.exists_hom_comp_envelopeUnit`,
  `TauCeti.TestRingCat.exists_natTrans_testRing_and_factors`: categorical forms in
  `TauCeti.TestRingCat.{u}`, the second for families indexed by any `u`-small type.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/Etale/FilteredLimits.lean` (declaration
  `New.Variety.Envelope.exists_natTrans_isTest_and_factors`). Exposed here as an explicit functor
  into `TauCeti.TestRingCat.{u}` in arbitrary universe `u`, with factorization proved for target
  test rings in any universe `v`.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti.TestRingCat

variable {J : Type u}

/-- The `u`-small family of quotients of `MvPolynomial (SolutionName (R o)) (R o)` (`o : J`) that
are test rings. -/
abbrev EnvelopeQuotient (R : J → CommRingCat.{u}) : Type u :=
  {q : Σ o : J, Ideal (MvPolynomial (TestRing.SolutionName (R o)) (R o)) //
    IsTestRing (MvPolynomial (TestRing.SolutionName (R q.fst)) (R q.fst) ⧸ q.snd)}

/-- The underlying quotient ring of an element of `EnvelopeQuotient R`. -/
abbrev EnvelopeQuotient.Ring {R : J → CommRingCat.{u}} (q : EnvelopeQuotient R) : Type u :=
  MvPolynomial (TestRing.SolutionName (R q.val.fst)) (R q.val.fst) ⧸ q.val.snd

instance {R : J → CommRingCat.{u}} (q : EnvelopeQuotient R) : IsTestRing q.Ring :=
  q.property

/-- Index type for the test-ring envelope of `S` relative to the family `R`: all pairs consisting
of a quotient `q : EnvelopeQuotient R` and a ring homomorphism `S →+* q.Ring`. -/
abbrev EnvelopeIndex (R : J → CommRingCat.{u}) (S : CommRingCat.{u}) : Type u :=
  Σ q : EnvelopeQuotient R, S →+* q.Ring

/-- The functorial test-ring envelope `CommRingCat.{u} ⥤ TestRingCat.{u}` associated to a family
`R : J → CommRingCat.{u}`, sending a commutative ring `S` to the product of `q.Ring` over all
homomorphisms `S →+* q.Ring` with `q : EnvelopeQuotient R`. -/
@[expose] noncomputable def envelopeFunctor (R : J → CommRingCat.{u}) :
    CommRingCat.{u} ⥤ TestRingCat.{u} where
  obj S := ⟨CommRingCat.of ((x : EnvelopeIndex R S) → x.fst.Ring),
    (CommRingCat.isTestRing_iff _).mpr <|
      IsTestRing.pi (R := fun x : EnvelopeIndex R S ↦ x.fst.Ring)⟩
  map f := ObjectProperty.homMk <|
    CommRingCat.ofHom <| RingHom.pi fun x ↦
      Pi.evalRingHom (fun y : EnvelopeIndex R _ ↦ y.fst.Ring) ⟨x.fst, x.snd.comp f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of `(envelopeFunctor R).map f` at a coordinate `x : EnvelopeIndex R T`. -/
@[simp]
theorem envelopeFunctor_map_apply (R : J → CommRingCat.{u}) {S T : CommRingCat.{u}}
    (f : S ⟶ T) (u : ((envelopeFunctor R).obj S).obj) (x : EnvelopeIndex R T) :
    ((envelopeFunctor R).map f).hom u x = u ⟨x.fst, x.snd.comp f.hom⟩ :=
  rfl

/-- The canonical natural transformation from the identity functor on `CommRingCat.{u}` to the
test-ring envelope `envelopeFunctor R`, evaluating each coordinate homomorphism. -/
noncomputable def envelopeUnit (R : J → CommRingCat.{u}) :
    𝟭 CommRingCat.{u} ⟶ envelopeFunctor R ⋙ CommRingCat.isTestRing.ι where
  app S := CommRingCat.ofHom <| RingHom.pi fun x : EnvelopeIndex R S ↦ x.snd
  naturality _ _ _ := rfl

/-- Evaluation of `(envelopeUnit R).app S` at a coordinate `x : EnvelopeIndex R S`. -/
@[simp]
theorem envelopeUnit_app_apply (R : J → CommRingCat.{u}) (S : CommRingCat.{u}) (s : S)
    (x : EnvelopeIndex R S) :
    dsimp% only [Functor.id_obj, Functor.comp_obj, ObjectProperty.ι_obj]
      (envelopeUnit R).app S s x = x.snd s :=
  (rfl)

/-- Every ring homomorphism `φ : R o →+* A` from a member of the family `R` to a test ring `A`
(in an arbitrary universe `v`) factors through `(envelopeUnit R).app (R o)`. -/
theorem exists_ringHom_comp_envelopeUnit (R : J → CommRingCat.{u}) (o : J)
    {A : Type v} [CommRing A] [IsTestRing A] (φ : R o →+* A) :
    ∃ ψ : ((envelopeFunctor R).obj (R o)).obj →+* A,
      ψ.comp ((envelopeUnit R).app (R o)).hom = φ := by
  obtain ⟨g, hg_comp, hg_closed⟩ := TestRing.exists_isSolutionClosed φ
  let q : EnvelopeQuotient R := ⟨⟨o, RingHom.ker g⟩, hg_closed.isTestRing⟩
  let f : R o →+* q.Ring := (Ideal.Quotient.mk (RingHom.ker g)).comp MvPolynomial.C
  refine ⟨g.kerLift.comp (Pi.evalRingHom (fun x : EnvelopeIndex R (R o) ↦ x.fst.Ring) ⟨q, f⟩), ?_⟩
  ext r
  calc
    (g.kerLift.comp (Pi.evalRingHom (fun x : EnvelopeIndex R (R o) ↦ x.fst.Ring) ⟨q, f⟩)).comp
        ((envelopeUnit R).app (R o)).hom r
      = g.kerLift ((envelopeUnit R).app (R o) r ⟨q, f⟩) := rfl
    _ = g.kerLift (f r) := congrArg g.kerLift (envelopeUnit_app_apply R (R o) r ⟨q, f⟩)
    _ = g (MvPolynomial.C r) := RingHom.kerLift_mk g (MvPolynomial.C r)
    _ = φ r := RingHom.congr_fun hg_comp r

/-- If a ring homomorphism `φ : S →+* A` into a test ring `A` factors through some member `R o` of
the family `R`, then `φ` also factors through `(envelopeUnit R).app S`. -/
theorem exists_ringHom_comp_envelopeUnit_of_comp (R : J → CommRingCat.{u}) {S : CommRingCat.{u}}
    (o : J) {A : Type v} [CommRing A] [IsTestRing A] (f : S ⟶ R o) (φ : R o →+* A) :
    ∃ ψ : ((envelopeFunctor R).obj S).obj →+* A,
      ψ.comp ((envelopeUnit R).app S).hom = φ.comp f.hom := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_envelopeUnit R o φ
  refine ⟨ψ.comp ((envelopeFunctor R).map f).hom.hom, ?_⟩
  have hnat : ((envelopeFunctor R).map f).hom.hom.comp ((envelopeUnit R).app S).hom =
      ((envelopeUnit R).app (R o)).hom.comp f.hom :=
    congrArg CommRingCat.Hom.hom ((envelopeUnit R).naturality f).symm
  rw [RingHom.comp_assoc, hnat, ← RingHom.comp_assoc, hψ]

/-- Every morphism `φ : R o ⟶ A.obj` in `CommRingCat.{u}` to a test ring `A : TestRingCat.{u}`
factors through `(envelopeUnit R).app (R o)`. -/
theorem exists_hom_comp_envelopeUnit (R : J → CommRingCat.{u}) (o : J)
    (A : TestRingCat.{u}) (φ : R o ⟶ A.obj) :
    ∃ ψ : (envelopeFunctor R).obj (R o) ⟶ A,
      (envelopeUnit R).app (R o) ≫ ψ.hom = φ := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_envelopeUnit R o φ.hom
  exact ⟨ObjectProperty.homMk (CommRingCat.ofHom ψ), CommRingCat.hom_ext hψ⟩

/-- For any `u`-small family `R : ι → CommRingCat.{u}` of commutative rings, there exist a functor
`E : CommRingCat.{u} ⥤ TestRingCat.{u}` and a natural transformation
`θ : 𝟭 CommRingCat.{u} ⟶ E ⋙ CommRingCat.isTestRing.ι` through which every morphism from any
`R o` to a test ring factors. -/
theorem exists_natTrans_testRing_and_factors {ι : Type*} [Small.{u} ι] (R : ι → CommRingCat.{u}) :
    ∃ (E : CommRingCat.{u} ⥤ TestRingCat.{u})
      (θ : 𝟭 CommRingCat.{u} ⟶ E ⋙ CommRingCat.isTestRing.ι),
      ∀ (o : ι) (A : TestRingCat.{u}) (φ : R o ⟶ A.obj),
        ∃ ψ : E.obj (R o) ⟶ A, θ.app (R o) ≫ ψ.hom = φ := by
  let R' (i : Shrink.{u} ι) : CommRingCat.{u} := R ((equivShrink ι).symm i)
  refine ⟨envelopeFunctor R', envelopeUnit R', fun o A φ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (equivShrink ι).symm.surjective o
  exact exists_hom_comp_envelopeUnit R' i A φ

end TauCeti.TestRingCat
