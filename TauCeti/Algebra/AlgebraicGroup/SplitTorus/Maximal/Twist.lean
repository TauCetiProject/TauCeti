/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation

/-!
# The twist of a split maximal torus

Let `T` be a split maximal torus of an affine group `G` of finite type over a perfect field `k`. Let
the absolute Galois group of `k` act on `G` by automorphisms `ρ σ` over `k` which preserve `T`, and
let `φ σ` be the action of `σ` on the characters of `T`. Let `G₁` be a form of `G` with cocycle `ρ`,
given by an isomorphism `ψ : G ≃ G₁` over the algebraic closure. Then `ψ(T)` is defined over `k`.
This file constructs the torus `T₁` of `G₁` over `k` with this base change, and the isomorphism
between the characters of `T` and of `T₁` along `ψ`. The torus `T₁` is not split in general: the
Galois group acts on its characters through `φ`.

Affine groups are represented by their coordinate Hopf algebras, and `ψ` by its coordinate map `e`.

## Main definitions

* `TauCeti.SplitMaximalTorus.twist`: the torus `T₁`, given by its Hopf ideal.
* `TauCeti.SplitMaximalTorus.twistCharacterEquiv`: the isomorphism between the characters of `T` and
  of `T₁` over the algebraic closure.

## Main results

* `TauCeti.SplitMaximalTorus.baseChangeHopfIdeal_twist`: over the algebraic closure, `T₁` is `ψ(T)`.
* `TauCeti.SplitMaximalTorus.isMaximalTorus_baseChangeHopfIdeal_twist`: `T₁` is a maximal torus over
  the algebraic closure.
* `TauCeti.SplitMaximalTorus.smul_twistCharacterEquiv`: the Galois group acts on the characters of
  `T₁` through `φ`.

## References

* T. A. Springer, *Reductive groups*, §3.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [PerfectField k] {H H₁ : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r)
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
  (φ : Field.absoluteGaloisGroup k → (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ))
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k (φ σ).toMultiplicative).comp T.coordinateMap.hom)

include he hρ in
private theorem exists_baseChangeHopfIdeal_eq :
    ∃ T₁ : HopfIdeal k H₁.obj, CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  refine (e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective T.definingIdeal
    fun σ x hx ↦ ?_).exists
  obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
  rw [he, CommHopfAlgCat.baseChangeAction_asIso_hom]
  refine CommHopfAlgCat.baseChangeMap_hom_mem_baseChangeHopfIdeal (fun h hh ↦ ?_) hx
  rw [mem_definingIdeal] at hh ⊢
  rw [← BialgHom.comp_apply, hρ, BialgHom.comp_apply, hh, map_zero]

/-- **The twist of a split maximal torus.** Let `G₁` be a form of `G` whose cocycle is an action `ρ`
of the Galois group on `G` which preserves the split maximal torus `T`. This is the torus of `G₁`
over `k` which corresponds to `T` over the algebraic closure
(`TauCeti.SplitMaximalTorus.baseChangeHopfIdeal_twist`). -/
def twist : HopfIdeal k H₁.obj :=
  (T.exists_baseChangeHopfIdeal_eq e ρ φ he hρ).choose

/-- Over the algebraic closure, the twist of `T` corresponds to `T` under the isomorphism of the
form with `G`. -/
theorem baseChangeHopfIdeal_twist :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) (T.twist e ρ φ he hρ) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2 :=
  (T.exists_baseChangeHopfIdeal_eq e ρ φ he hρ).choose_spec

/-- The twist of a split maximal torus is a maximal torus over the algebraic closure. -/
theorem isMaximalTorus_baseChangeHopfIdeal_twist :
    HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) (T.twist e ρ φ he hρ)) := by
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  exact T.baseChangeHopfIdeal_twist e ρ φ he hρ ▸
    (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).comapOfIso ε

private theorem exists_twistCharacterEquiv :
    ∃ u, HopfIdeal.IsCharacterConjugation e
        (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).of_baseChange_of_isAlgebraic.torus
        (T.isMaximalTorus_baseChangeHopfIdeal_twist e ρ φ he hρ).of_baseChange_of_isAlgebraic.torus
        u ∧ ∀ χ f,
      (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal)).hom
          (e.hom.hom f) = χ.val →
        (CommHopfAlgCat.baseChangeMap
          (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e ρ φ he hρ))).hom f = (u χ).val :=
  HopfIdeal.exists_isCharacterConjugation_forall_val_eq
    (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).of_baseChange_of_isAlgebraic.torus
    (T.isMaximalTorus_baseChangeHopfIdeal_twist e ρ φ he hρ).of_baseChange_of_isAlgebraic.torus
    (T.baseChangeHopfIdeal_twist e ρ φ he hρ)

/-- **The characters of the twist of a split maximal torus**: the isomorphism between the characters
of `T` and of its twist over the algebraic closure, along the isomorphism of the form with `G`. -/
def twistCharacterEquiv :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T.definingIdeal) ≃*
      CommHopfAlgCat.geometricCharacterGroup
        (CommHopfAlgCat.quotient H₁.obj (T.twist e ρ φ he hρ)) :=
  (T.exists_twistCharacterEquiv e ρ φ he hρ).choose

/-- The isomorphism between the characters of `T` and of its twist is induced by conjugation. -/
theorem isCharacterConjugation_twistCharacterEquiv :
    HopfIdeal.IsCharacterConjugation e
      (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).of_baseChange_of_isAlgebraic.torus
      (T.isMaximalTorus_baseChangeHopfIdeal_twist e ρ φ he hρ).of_baseChange_of_isAlgebraic.torus
      (T.twistCharacterEquiv e ρ φ he hρ) :=
  (T.exists_twistCharacterEquiv e ρ φ he hρ).choose_spec.1

/-- If a function `f` on the form corresponds to a function on `G` which restricts to the character
`χ` of `T`, then `f` restricts to the character of the twist which corresponds to `χ`. -/
theorem baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv
    {χ : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T.definingIdeal)}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj}
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal)).hom
      (e.hom.hom f) = χ.val) :
    (CommHopfAlgCat.baseChangeMap
      (CommHopfAlgCat.mkQuotient H₁.obj (T.twist e ρ φ he hρ))).hom f =
        (T.twistCharacterEquiv e ρ φ he hρ χ).val :=
  (T.exists_twistCharacterEquiv e ρ φ he hρ).choose_spec.2 χ f hf

/-- **The Galois group acts on the characters of the twist of a split maximal torus through `φ`**,
the action on the characters of `T` of the automorphisms by which `G` is twisted. -/
theorem smul_twistCharacterEquiv (σ : Field.absoluteGaloisGroup k) (x : ULift.{u} (Fin r) →₀ ℤ) :
    σ • T.twistCharacterEquiv e ρ φ he hρ (T.characterEquiv x).toMul =
      T.twistCharacterEquiv e ρ φ he hρ (T.characterEquiv (φ σ x)).toMul := by
  refine GroupLike.val_injective ?_
  -- The character of `x` extends to a function `h` on the split group over `k`.
  obtain ⟨h, hh⟩ := T.surjective (MonoidAlgebra.single (.ofAdd x) 1)
  have hσh : T.coordinateMap.hom ((ρ σ).asIso.hom.hom h) =
      MonoidAlgebra.single (.ofAdd (φ σ x)) 1 := by
    rw [← BialgHom.comp_apply, hρ, BialgHom.comp_apply, hh]
    exact MonoidAlgebra.mapDomainBialgHom_single ..
  have hval (x h) (hh : T.coordinateMap.hom h = MonoidAlgebra.single (.ofAdd x) 1) :=
    T.baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv e ρ φ he hρ
      (χ := (T.characterEquiv x).toMul) (f := e.inv.hom (1 ⊗ₜ h)) <|
      (congrArg _ (e.inv_hom_id_apply _)).trans
        (T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv hh)
  -- On such functions the Galois group acts on the form through `ρ`.
  refine Eq.trans ?_ (hval _ _ hσh)
  rw [CommHopfAlgCat.inv_hom_one_tmul_eq_smul (he σ), CommHopfAlgCat.baseChangeMap_hom_smul]
  exact congrArg (Field.absoluteGaloisGroup.toAlgEquiv σ • ·) (hval x h hh).symm

end TauCeti.SplitMaximalTorus
