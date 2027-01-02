/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Transport
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Twist
public import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# The absolute root datum of a twist of a split group

Let `G` be a split reductive group over a perfect field `k`, with split maximal torus `T`, and let
the absolute Galois group `Γ` of `k` act on `G` by automorphisms `ρ σ` over `k`, with open kernel.
Then `ρ` is the cocycle of a form `G₁` of `G`
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction`). Suppose that the
automorphisms `ρ σ` preserve `T`, and that `σ` acts on the characters of `T` through an automorphism
`φ σ` of the root datum `Ψ` of `G` for `T`. Then `T` descends to a maximal torus `T₁` of `G₁`, and
the Galois action on the characters of `T₁` is `φ`
(`TauCeti.SplitMaximalTorus.smul_twistCharacterEquiv`).

This file constructs the absolute root datum of `G₁` with torus `T₁`. Its root datum is `Ψ`, its
base is a given base `b` of `Ψ`, and its Galois action on the root datum of the torus is `φ`. If `φ`
preserves `b`, then `φ` is also the Galois action on the based root datum, which determines the
L-group of `G₁`.

Affine groups are represented by their coordinate Hopf algebras. The form `G₁` is given by an
isomorphism `e`, from the coordinate algebra of `G₁` over the algebraic closure to that of `G`,
with cocycle `ρ`.

## Main definitions

* `TauCeti.AbsoluteRootData.ofTwist`: the absolute root datum of the form.

## Main results

* `TauCeti.AbsoluteRootData.baseChangeMap_mkQuotient_eq_val_characterEquiv_ofTwist`: the characters
  of the torus as restrictions of functions.
* `TauCeti.AbsoluteRootData.comparison_ofTwist`: the canonical comparison with the absolute root
  datum of `G` is the identity.
* `TauCeti.AbsoluteRootData.torusGaloisAction_ofTwist`: the Galois action on the root datum of
  the torus is `φ`.
* `TauCeti.AbsoluteRootData.basedGaloisAction_ofTwist`: the Galois action on the based root
  datum is `φ`, if `φ` preserves the base.

## References

* T. A. Springer, *Reductive groups*, §3.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

open CategoryTheory
open scoped TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.AbsoluteRootData

variable {k : Type u} [Field k] {H H₁ : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  {ι Y : Type*} [AddCommGroup Y]

variable (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
  (Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (b : Ψ.Base)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (Ψ.root i)) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hrefl : ∀ i ∈ b.support, ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x))
  (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)
  (ρ : Field.absoluteGaloisGroup k →* Aut H.obj) (φ : Field.absoluteGaloisGroup k →* Ψ.Aut)
  [PerfectField k]
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k
      (AddMonoidHom.toMultiplicative (φ σ).weightEquiv.toAddMonoidHom)).comp T.coordinateMap.hom)

/-- **The absolute root datum of a twist of a split group**, for the torus
`TauCeti.HopfIdeal.twist` which comes from the split torus `T`, with the root datum and the
base of the split group. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofTwist : AbsoluteRootData H₁ ι (ULift.{u} (Fin r) →₀ ℤ) Y :=
  have hT := T.isMaximalTorus_geometricFiber (AlgebraicClosure k)
  have hc := T.formCocycle_hom_mem_baseChangeHopfIdeal e ρ
    (fun σ ↦ (φ σ).weightEquiv.toAddMonoidHom) he hρ
  have hT₁ := HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_twist e hc hT
  (ofSplit hH T Ψ b hroot hrefl).transport hT₁
    (HopfIdeal.isCharacterConjugation_twistCharacterEquiv e hc hT) _
    hT₁.of_baseChange_of_isAlgebraic.torus.exists_finiteGalois_split.choose_spec

/-- The torus of the absolute root datum is the twist of the split torus `T`. -/
@[simp]
theorem torus_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).torus =
      T.definingIdeal.twist e (T.formCocycle_hom_mem_baseChangeHopfIdeal e ρ
        (fun σ ↦ (φ σ).weightEquiv.toAddMonoidHom) he hρ) :=
  (rfl)

/-- Over the algebraic closure, the torus of the absolute root datum corresponds to `T` under the
isomorphism of the form with the split group. -/
theorem baseChangeHopfIdeal_torus_ofTwist :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).torus =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  rw [torus_ofTwist, HopfIdeal.baseChangeHopfIdeal_twist]

/-- The root datum of the absolute root datum is that of the split group. -/
@[simp]
theorem rootDatum_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).rootDatum = Ψ := (rfl)

/-- The base of the absolute root datum is that of the split group. -/
@[simp]
theorem base_ofTwist : (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).base = b := (rfl)

/-- The character of a weight of the absolute root datum is the image under
`TauCeti.HopfIdeal.twistCharacterEquiv` of the corresponding character of `T`. -/
@[simp]
theorem characterEquiv_ofTwist_apply (x : ULift.{u} (Fin r) →₀ ℤ) :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).characterEquiv x =
      .ofMul (HopfIdeal.twistCharacterEquiv e (T.formCocycle_hom_mem_baseChangeHopfIdeal e ρ
          (fun σ ↦ (φ σ).weightEquiv.toAddMonoidHom) he hρ)
        (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)) (T.characterEquiv x).toMul) :=
  (rfl)

variable {x : ULift.{u} (Fin r) →₀ ℤ}
  {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj}

/-- **The characters of the absolute root datum as restrictions of functions**: if a function `f` on
the form corresponds to a function on the split group which restricts to the character of `x` on
`T`, then `f` restricts to the character of `x` on the torus of the absolute root datum. -/
theorem baseChangeMap_mkQuotient_eq_val_characterEquiv_ofTwist
    (hf : (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal)).hom
      (e.hom.hom f) = (T.characterEquiv x).toMul.val) :
    (CommHopfAlgCat.baseChangeMap (CommHopfAlgCat.mkQuotient H₁.obj
      (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).torus)).hom f =
        ((ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).characterEquiv x).toMul.val := by
  rw [characterEquiv_ofTwist_apply]
  exact HopfIdeal.baseChangeMap_mkQuotient_eq_val_twistCharacterEquiv e _ _ hf

/-- **The canonical comparison with the absolute root datum of the split group is the identity** of
the common root datum. -/
@[simp]
theorem comparison_ofTwist :
    (ofSplit hH T Ψ b hroot hrefl).comparison (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ) e =
      RootPairing.Equiv.id Ψ := by
  unfold ofTwist
  exact comparison_transport _ _ _ _ _

/-- **The absolute Galois group acts on the root datum of the torus of a twist through `φ`**, the
action on characters of the automorphisms by which the split group is twisted. -/
@[simp]
theorem torusGaloisAction_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).torusGaloisAction = φ := by
  let D := ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ
  -- The root datum of `D` is `Ψ` by definition (`rootDatum_ofTwist`), so an automorphism of it is
  -- one of `Ψ`, which is determined by its action on the characters.
  refine MonoidHom.ext fun σ ↦ RootPairing.Equiv.weightHom_injective Ψ (LinearEquiv.ext fun x ↦
    D.characterEquiv.injective ?_)
  refine (D.characterEquiv_torusGaloisAction_smul σ x).trans ?_
  rw [characterEquiv_ofTwist_apply]
  refine Eq.trans ?_ (characterEquiv_ofTwist_apply ..).symm
  refine Additive.toMul.injective ?_
  -- The type of the characters contains the torus of `D`, which is the twist of `T` by definition
  -- (`torus_ofTwist`), so `toMul_smul` cannot be used for rewriting.
  exact (CommHopfAlgCat.toMul_smul σ _).trans (T.smul_twistCharacterEquiv e ρ _ he hρ σ x)

/-- The absolute Galois group acts on the based root datum of a twist through `φ`, if the values of
`φ` preserve the base. In general it acts through the based parts of these values. -/
theorem galoisAction_ofTwist (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).galoisAction = φ :=
  (galoisAction_eq_torusGaloisAction _ fun σ ↦ by
    rw [torusGaloisAction_ofTwist]
    exact hφ σ).trans (torusGaloisAction_ofTwist ..)

/-- The Galois action on the based root datum of a twist, with values in the based automorphisms, is
`φ`, if the values of `φ` preserve the base. -/
theorem basedGaloisAction_ofTwist (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ).basedGaloisAction =
      φ.codRestrict b.basedAut hφ :=
  MonoidHom.ext fun σ ↦ Subtype.ext <|
    (coe_basedGaloisAction_apply _ σ).trans <|
      DFunLike.congr_fun (galoisAction_ofTwist hH T Ψ b hroot hrefl e ρ φ he hρ hφ) σ

end TauCeti.AbsoluteRootData
