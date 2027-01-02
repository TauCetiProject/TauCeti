/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Transport
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Twist
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The absolute root datum of a twist of a split group

Let `G` be a split reductive group over a field `k`, with split maximal torus `T`, and let `G₁` be a
form of `G`, given by an isomorphism over the algebraic closure. Let `T₁` be a closed subgroup of
`G₁` over `k` which corresponds to `T`. This file constructs the absolute root datum of `G₁` with
torus `T₁`. Its root datum is the root datum `Ψ` of `G` for `T`, its base is a given base `b` of
`Ψ`, and its splitting field is a given finite Galois extension of `k` over which `T₁` splits.

Let the absolute Galois group act on `G` by automorphisms `ρ σ` over `k` which preserve `T`, such
that `σ` acts on the characters of `T` through an automorphism `φ σ` of `Ψ`, and suppose that `ρ` is
the cocycle of `G₁`. If `k` is perfect and `ρ` has an open kernel, then such a form exists
(`TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_toAlgEquiv_eq_baseChangeAction`), and so does
the torus `T₁` (`TauCeti.HopfIdeal.twist`). The Galois action on the root datum of the torus `T₁` is
`φ`. If `φ` preserves `b`, then `φ` is also the Galois action on the based root datum, which
determines the L-group of `G₁`.

Affine groups are represented by their coordinate Hopf algebras. The form `G₁` is given by an
isomorphism `e`, from the coordinate algebra of `G₁` over the algebraic closure to that of `G`.

## Main definitions

* `TauCeti.AbsoluteRootData.ofTwist`: the absolute root datum of the form.

## Main results

* `TauCeti.AbsoluteRootData.baseChangeMap_mkQuotient_eq_val_characterEquiv_ofTwist`: the characters
  of the torus as restrictions of functions.
* `TauCeti.AbsoluteRootData.comparison_ofTwist`: the canonical comparison with the absolute root
  datum of `G` is the identity.
* `TauCeti.AbsoluteRootData.torusGaloisAction_ofTwist`: the Galois action on the root datum of
  the torus is `φ`.
* `TauCeti.AbsoluteRootData.autCongr_comparison_ofSplit`: for every absolute root datum of the form
  the canonical comparison with that of `G` carries `φ` to the Galois action, if `φ` preserves the
  base.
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
  {T₁ : HopfIdeal k H₁.obj}
  (hT₁ : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
    (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
      T.definingIdeal).comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2)
  (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
  (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E)
    (FiniteTypeCommHopfAlgCat.quotient H₁ T₁)))

/-- **The absolute root datum of a form of a split group**, for a torus over `k` which corresponds
to the split torus `T` over the algebraic closure and which splits over `E`, with the root datum and
the base of the split group. For a twist by an action which preserves `T`, such a torus exists if
`k` is perfect: it is `TauCeti.HopfIdeal.twist`. A field `E` exists by
`TauCeti.SplitMaximalTorus.isMaximalTorus_baseChangeHopfIdeal_of_eq_comapOfSurjective` and
`TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofTwist : AbsoluteRootData H₁ ι (ULift.{u} (Fin r) →₀ ℤ) Y :=
  (ofSplit hH T Ψ b hroot hrefl).transport
    (T.isMaximalTorus_baseChangeHopfIdeal_of_eq_comapOfSurjective e hT₁)
    (HopfIdeal.isCharacterConjugation_characterEquivOfComapEq e hT₁ _ _) E hE

/-- The torus of the absolute root datum is the given one. -/
@[simp]
theorem torus_ofTwist : (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).torus = T₁ :=
  (rfl)

/-- The splitting field of the absolute root datum is the given one. -/
@[simp]
theorem splittingField_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).splittingField = E :=
  (rfl)

/-- The root datum of the absolute root datum is that of the split group. -/
@[simp]
theorem rootDatum_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).rootDatum = Ψ := (rfl)

/-- The base of the absolute root datum is that of the split group. -/
@[simp]
theorem base_ofTwist : (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).base = b := (rfl)

/-- The character of a weight of the absolute root datum is the image under
`TauCeti.HopfIdeal.characterEquivOfComapEq` of the corresponding character of `T`. -/
@[simp]
theorem characterEquiv_ofTwist_apply (x : ULift.{u} (Fin r) →₀ ℤ) :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).characterEquiv x =
      .ofMul (HopfIdeal.characterEquivOfComapEq e hT₁ (T.characterEquiv x).toMul) :=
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
      (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).torus)).hom f =
        ((ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).characterEquiv x).toMul.val := by
  rw [characterEquiv_ofTwist_apply]
  -- The torus is `T₁` by definition (`torus_ofTwist`). The type of the characters depends on it, so
  -- it cannot be rewritten.
  exact HopfIdeal.baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq e hT₁ hf

/-- **The canonical comparison with the absolute root datum of the split group is the identity** of
the common root datum. -/
@[simp]
theorem comparison_ofTwist :
    (ofSplit hH T Ψ b hroot hrefl).comparison (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE) e =
      RootPairing.Equiv.id Ψ := by
  unfold ofTwist
  -- The lemma gives the identity of the root datum of `ofSplit`, which is `Ψ` by definition
  -- (`rootDatum_ofSplit`). The type of the comparison depends on it, so it cannot be rewritten.
  exact comparison_transport _ _ _ _ _

variable {ρ : Field.absoluteGaloisGroup k →* Aut H.obj} {φ : Field.absoluteGaloisGroup k →* Ψ.Aut}
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative
      (φ σ).weightEquiv.toAddEquiv.toAddMonoidHom)).comp T.coordinateMap.hom)

include he hρ

/-- **The absolute Galois group acts on the root datum of the torus of a twist through `φ`**, the
action on characters of the automorphisms by which the split group is twisted. -/
theorem torusGaloisAction_ofTwist :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).torusGaloisAction = φ := by
  let D := ofTwist hH T Ψ b hroot hrefl e hT₁ E hE
  -- The root datum of `D` is `Ψ` by definition (`rootDatum_ofTwist`), so an automorphism of it is
  -- one of `Ψ`, which is determined by its action on the characters.
  refine MonoidHom.ext fun σ ↦ RootPairing.Equiv.weightHom_injective Ψ (LinearEquiv.ext fun x ↦
    D.characterEquiv.injective ?_)
  refine (D.characterEquiv_torusGaloisAction_smul σ x).trans ?_
  rw [characterEquiv_ofTwist_apply]
  refine Eq.trans ?_ (characterEquiv_ofTwist_apply ..).symm
  refine Additive.toMul.injective ?_
  -- The type of the characters contains the torus of `D`, which is `T₁` by definition
  -- (`torus_ofTwist`), so `toMul_smul` cannot be used for rewriting.
  exact (CommHopfAlgCat.toMul_smul σ _).trans
    (T.smul_characterEquivOfComapEq e ρ _ he hρ hT₁ σ x)

omit he hρ in
/-- **An automorphism of a split group over the ground field which preserves the split torus**: if
`a` is the coordinate map of an automorphism of `G` which acts on the characters of `T` through an
automorphism `θ` of the root datum, then `θ⁻¹` is induced by conjugation through this automorphism.
The inverse appears because the isomorphism of characters is the pullback along the inverse
automorphism. -/
theorem isConjugation_ofSplit_mapIso (a : H.obj ≅ H.obj) (θ : Ψ.Aut)
    (ha : T.coordinateMap.hom.comp a.hom.hom =
      (MonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.toMultiplicative
        θ.weightEquiv.toAddEquiv.toAddMonoidHom)).comp T.coordinateMap.hom) :
    (ofSplit hH T Ψ b hroot hrefl).IsConjugation (ofSplit hH T Ψ b hroot hrefl)
      ((CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso a)
      (RootPairing.Equiv.symm _ _ θ) := by
  let D := ofSplit hH T Ψ b hroot hrefl
  have hI : T.definingIdeal = T.definingIdeal.comapOfSurjective a.hom.hom
      (ConcreteCategory.bijective_of_isIso a.hom).2 := HopfIdeal.ext fun x ↦ by
    rw [HopfIdeal.mem_comapOfSurjective, T.mem_definingIdeal, T.mem_definingIdeal,
      ← BialgHom.comp_apply, ha, BialgHom.comp_apply]
    -- The type tag `Multiplicative` does not change the function `θ.weightEquiv`, so its
    -- injectivity is that of the homomorphism of multiplicative groups.
    exact (map_eq_zero_iff _ (MonoidAlgebra.mapDomainBialgHom_injective_of_injective k
      θ.weightEquiv.injective)).symm
  have hI' := (congrArg (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)) hI).trans
    (CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective ..)
  have h := HopfIdeal.isCharacterConjugation_characterEquivOfComapEq
    ((CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso a) hI' D.isTorus D.isTorus
  -- From here on, the root datum of `D` is `Ψ`, its torus is `T.definingIdeal` and its
  -- identification of the characters is `T.characterEquiv`. These equations hold by definition
  -- (`rootDatum_ofSplit`, `torus_ofSplit`, `characterEquiv_ofSplit`). The types of the characters
  -- and of the automorphisms depend on them, so they cannot be rewritten.
  refine isConjugation_iff.mpr (((D.characterMulEquiv_eq_iff D).mpr fun x ↦ ?_).symm ▸ h)
  obtain ⟨x, rfl⟩ := θ.weightEquiv.surjective x
  -- The character of `x` extends to a function `h` on the group over `k`.
  obtain ⟨h, hh⟩ := T.surjective (MonoidAlgebra.single (.ofAdd x) 1)
  have hx : (RootPairing.Equiv.symm Ψ Ψ θ).weightEquiv (θ.weightEquiv x) = x := by
    rw [RootPairing.Equiv.weightEquiv_symm, LinearEquiv.symm_apply_apply]
  refine (congrArg (fun y ↦ (D.characterEquiv y).toMul) hx).trans ?_
  refine GroupLike.val_injective <|
    (T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv hh).symm.trans <|
      HopfIdeal.baseChangeMap_mkQuotient_eq_val_characterEquivOfComapEq _ hI' ?_
  rw [Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map,
    CommHopfAlgCat.baseChangeMap_apply_tmul]
  exact T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv
    (T.coordinateMap_apply_eq_single_of_comp_eq ha hh)

omit he in
/-- **The Galois action on the based root datum of a twist**: for every absolute root datum `D` of
a form, for an arbitrary maximal torus, the canonical comparison with the absolute root datum of the
split group carries `φ σ` to the Galois action of `σ`, if `φ σ` preserves the base. It is enough
that the cocycle of the form at `σ` is `ρ σ` up to an inner automorphism, so this applies to the
inner twists of the form with cocycle `ρ` too. -/
theorem autCongr_comparison_ofSplit {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    (D : AbsoluteRootData H₁ ι' X' Y') {σ : Field.absoluteGaloisGroup k}
    (he : e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) *
      (CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)⁻¹ ∈
        (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj).innerAut.range)
    (hφ : φ σ ∈ b.basedAut) :
    ((ofSplit hH T Ψ b hroot hrefl).comparison D e).autCongr (φ σ) = D.galoisAction σ := by
  let a := (e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ)).asIso
  have hσ : CommHopfAlgCat.scalarConjIso (Field.absoluteGaloisGroup.toAlgEquiv σ) e ≪≫ a = e := by
    ext1
    rw [Iso.trans_hom, Iso.formCocycle_asIso_hom, ← CommHopfAlgCat.scalarConjIso_inv,
      Iso.hom_inv_id_assoc]
  obtain ⟨g, hg⟩ := GaloisPoints.mem_range_innerAut_iff.mp he
  have ha : a = (CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso (ρ σ).asIso ≪≫
      GaloisPoints.conjIso g := by
    have hρσ : (CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ).asIso =
        (CommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k)).mapIso (ρ σ).asIso :=
      Iso.ext (CommHopfAlgCat.baseChangeAction_asIso_hom ..)
    rw [← hg, Aut.mul_asIso, Aut.inv_asIso, hρσ, Iso.self_symm_id_assoc]
  -- The root datum of the split group is `Ψ` and its base is `b` by definition
  -- (`rootDatum_ofSplit`, `base_ofSplit`), so `φ σ` is an automorphism of it which preserves the
  -- base.
  let D₀ := ofSplit hH T Ψ b hroot hrefl
  let θ : D₀.rootDatum.Aut := φ σ
  have h := (D₀.isConjugation_comparison D e).torusGaloisAction_mul_inv_autCongr_mul_mem_weylGroup
    (ha ▸ (isConjugation_trans_conjIso_iff g).mpr
      (isConjugation_ofSplit_mapIso hH T Ψ b hroot hrefl (ρ σ).asIso θ (hρ σ))) hσ
  rw [torusGaloisAction_ofSplit, one_apply, mul_one] at h
  exact D₀.autCongr_comparison_eq_galoisAction D e h hφ (mul_inv_cancel θ ▸ one_mem _)

/-- The absolute Galois group acts on the based root datum of a twist through `φ`, if the values of
`φ` preserve the base. In general it acts through the based parts of these values. -/
theorem galoisAction_ofTwist (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).galoisAction = φ := by
  refine MonoidHom.ext fun σ ↦
    (autCongr_comparison_ofSplit hH T Ψ b hroot hrefl e hρ _
      (by rw [he σ, mul_inv_cancel]; exact one_mem _) (hφ σ)).symm.trans ?_
  rw [comparison_ofTwist]
  -- The root datum of the twist is `Ψ` by definition (`rootDatum_ofTwist`), so the identity of `Ψ`
  -- induces the identity between the automorphism groups.
  exact DFunLike.congr_fun RootPairing.Equiv.autCongr_id (φ σ)

/-- The Galois action on the based root datum of a twist, with values in the based automorphisms, is
`φ`, if the values of `φ` preserve the base. -/
theorem basedGaloisAction_ofTwist (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofTwist hH T Ψ b hroot hrefl e hT₁ E hE).basedGaloisAction =
      φ.codRestrict b.basedAut hφ :=
  -- The based automorphisms of the base of the twist are those of `b` by definition
  -- (`base_ofTwist`), so the two sides have the same underlying automorphisms of `Ψ`.
  MonoidHom.ext fun σ ↦ Subtype.ext <|
    (coe_basedGaloisAction_apply _ σ).trans <|
      DFunLike.congr_fun (galoisAction_ofTwist hH T Ψ b hroot hrefl e hT₁ E hE he hρ hφ) σ

end TauCeti.AbsoluteRootData
