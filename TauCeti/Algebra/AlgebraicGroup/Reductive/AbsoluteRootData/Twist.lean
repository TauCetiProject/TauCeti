/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Transport
public import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# The absolute root datum of a twist of a split group

Let `G` be a split reductive group over a perfect field `k`, with split maximal torus `T`, and let
the absolute Galois group `Γ` of `k` act on `G` by automorphisms `ρ σ` over `k`, with open kernel.
Then `ρ` is the cocycle of a form `G₁` of `G`. Suppose that the automorphisms `ρ σ` preserve `T`,
and that `σ` acts on the characters of `T` through an automorphism `φ σ` of the root datum `Ψ` of
`G` for `T`. Then `T` descends to a maximal torus `T₁` of `G₁`, and the Galois action on the
characters of `T₁` is `φ`.

This file constructs the absolute root datum of `G₁` with torus `T₁`. Its root datum is `Ψ`, its
base is a given base `b` of `Ψ`, and its Galois action on the root datum of the torus is `φ`. If `φ`
preserves `b`, then `φ` is also the Galois action on the based root datum, which determines the
L-group of `G₁`.

Affine groups are represented by their coordinate Hopf algebras. The form `G₁` is given by an
isomorphism `e`, from the coordinate algebra of `G₁` over the algebraic closure to that of `G`,
with cocycle `ρ`.

## Main definitions

* `TauCeti.AbsoluteRootData.ofSplitForm`: the absolute root datum of the form.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction`: the form exists.
* `TauCeti.AbsoluteRootData.exists_isMaximalTorus_smul_characterEquiv_eq`: the torus descends, and
  the Galois group acts on its characters through `φ`.
* `TauCeti.AbsoluteRootData.torusGaloisAction_ofSplitForm`: the Galois action on the root datum of
  the torus is `φ`.
* `TauCeti.AbsoluteRootData.basedGaloisAction_ofSplitForm`: the Galois action on the based root
  datum is `φ`, if `φ` preserves the base.

## References

* T. A. Springer, *Reductive groups*, §3.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
-/

public section

open CategoryTheory
open scoped TensorProduct TauCeti.CommHopfAlgCat

universe u

/-- **The twist of an affine group by an action of the absolute Galois group.** Let the absolute
Galois group of a perfect field `k` act on an affine group `G` of finite type by automorphisms over
`k`, with open kernel. This action is the cocycle of a form of `G`, which is of finite type. -/
theorem TauCeti.FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction {k : Type u}
    [Field k] [PerfectField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (ρ : Field.absoluteGaloisGroup k →* Aut H.obj)
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup k))) :
    ∃ (H₁ : FiniteTypeCommHopfAlgCat.{u, u} k)
      (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
        CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj),
      ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
        CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ := by
  let ρ' := ρ.comp Field.absoluteGaloisGroup.toAlgEquiv.symm.toMonoidHom
  obtain ⟨H₁, e, he⟩ := CommHopfAlgCat.exists_formCocycle_eq_baseChangeAction
    (L := AlgebraicClosure k) (ρ := ρ') <| MonoidHom.continuous_of_isOpen_ker _ <|
      Subgroup.isOpen_mono (H₁ := ρ'.ker)
        (fun _ hσ ↦ CommHopfAlgCat.baseChangeAction_eq_one _ hσ) hρ
  have : Algebra.FiniteType k H₁ := e.finiteType_of_baseChange
  exact ⟨.of k H₁, e, fun σ ↦ he (Field.absoluteGaloisGroup.toAlgEquiv σ)⟩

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
  (he : ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
    CommHopfAlgCat.baseChangeAction (AlgebraicClosure k) ρ σ)
  (hρ : ∀ σ, T.coordinateMap.hom.comp (ρ σ).asIso.hom.hom =
    (MonoidAlgebra.mapDomainBialgHom k
      (AddMonoidHom.toMultiplicative (φ σ).weightEquiv.toAddMonoidHom)).comp T.coordinateMap.hom)

include he hρ in
/-- **The torus of a split group descends to the form, and the Galois group acts on its characters
through `φ`.** Let the form `G₁` of `G` be given by an isomorphism `ψ : G ≃ G₁` over the algebraic
closure whose cocycle is the action `ρ` of the Galois group on `G`, and let `ρ σ` act on the
characters of the split torus `T` through `φ σ`. Then there is a maximal torus `T₁` of `G₁` over `k`
which is `ψ(T)` over the algebraic closure, and an isomorphism `u` between the characters of `T` and
of `T₁`, induced by `ψ`, which carries the action of `φ σ` to that of `σ`. -/
theorem exists_isMaximalTorus_smul_characterEquiv_eq [PerfectField k] :
    ∃ (T₁ : HopfIdeal k H₁.obj) (hT₁ : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
        (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁))
      (u : CommHopfAlgCat.geometricCharacterGroup
          (CommHopfAlgCat.quotient H.obj T.definingIdeal) ≃*
        CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H₁.obj T₁)),
      CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁ =
        (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
          T.definingIdeal).comapOfSurjective e.hom.hom
            (ConcreteCategory.bijective_of_isIso e.hom).2 ∧
      HopfIdeal.IsCharacterConjugation e
        (T.isMaximalTorus_geometricFiber (AlgebraicClosure k)).of_baseChange_of_isAlgebraic.torus
        hT₁.of_baseChange_of_isAlgebraic.torus u ∧
      ∀ (σ : Field.absoluteGaloisGroup k) (x : ULift.{u} (Fin r) →₀ ℤ),
        σ • u (T.characterEquiv x).toMul = u (T.characterEquiv ((φ σ).weightEquiv x)).toMul := by
  have hT := T.isMaximalTorus_geometricFiber (AlgebraicClosure k)
  have hstable (σ : Field.absoluteGaloisGroup k) (h) (hh : h ∈ T.definingIdeal) :
      (ρ σ).asIso.hom.hom h ∈ T.definingIdeal := by
    rw [SplitMaximalTorus.mem_definingIdeal] at hh ⊢
    rw [← BialgHom.comp_apply, hρ, BialgHom.comp_apply, hh, map_zero]
  obtain ⟨T₁, hT₁, -⟩ := e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective T.definingIdeal
    fun σ x hx ↦ by
      obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
      rw [he]
      exact CommHopfAlgCat.baseChangeAction_asIso_hom_mem_baseChangeHopfIdeal (hstable σ) hx
  let ε : FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H := ObjectProperty.isoMk _ e
  have hmax : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T₁) :=
    hT₁ ▸ hT.comapOfIso ε
  obtain ⟨u, hu, hval⟩ := HopfIdeal.exists_isCharacterConjugation_forall_val_eq
    hT.of_baseChange_of_isAlgebraic.torus hmax.of_baseChange_of_isAlgebraic.torus hT₁
  refine ⟨T₁, hmax, u, hT₁, hu, fun σ x ↦ GroupLike.val_injective ?_⟩
  -- The character of `x` extends to a function `h` on the split group over `k`.
  obtain ⟨h, hh⟩ := T.surjective (MonoidAlgebra.single (.ofAdd x) 1)
  have hσh : T.coordinateMap.hom ((ρ σ).asIso.hom.hom h) =
      MonoidAlgebra.single (.ofAdd ((φ σ).weightEquiv x)) 1 := by
    rw [← BialgHom.comp_apply, hρ, BialgHom.comp_apply, hh]
    exact MonoidAlgebra.mapDomainBialgHom_single ..
  have hval' (x h) (hh : T.coordinateMap.hom h = MonoidAlgebra.single (.ofAdd x) 1) :=
    hval (T.characterEquiv x).toMul (e.inv.hom (1 ⊗ₜ h)) <|
      (congrArg _ (e.inv_hom_id_apply _)).trans
        (T.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv hh)
  -- On such functions the Galois group acts on the form through `ρ`.
  refine Eq.trans ?_ (hval' _ _ hσh)
  rw [CommHopfAlgCat.inv_hom_one_tmul_eq_smul (he σ)]
  refine Eq.trans ?_ (CommHopfAlgCat.baseChangeMap_hom_smul _ _ _).symm
  exact congrArg (Field.absoluteGaloisGroup.toAlgEquiv σ • ·) (hval' x h hh).symm

variable [PerfectField k]

/-- **The absolute root datum of a twist of a split group**, for the torus which comes from the
split torus `T`, with the root datum and the base of the split group. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofSplitForm : AbsoluteRootData H₁ ι (ULift.{u} (Fin r) →₀ ℤ) Y :=
  have h := exists_isMaximalTorus_smul_characterEquiv_eq T Ψ e ρ φ he hρ
  (ofSplit hH T Ψ b hroot hrefl).transport h.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.2.1 _
    h.choose_spec.choose.of_baseChange_of_isAlgebraic.torus.exists_finiteGalois_split.choose_spec

/-- Over the algebraic closure, the torus of the absolute root datum corresponds to `T` under the
isomorphism of the form with the split group. -/
theorem baseChangeHopfIdeal_torus_ofSplitForm :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).torus =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        T.definingIdeal).comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2 :=
  have h := exists_isMaximalTorus_smul_characterEquiv_eq T Ψ e ρ φ he hρ
  h.choose_spec.choose_spec.choose_spec.1

/-- The root datum of the absolute root datum is that of the split group. -/
@[simp]
theorem rootDatum_ofSplitForm :
    (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).rootDatum = Ψ := (rfl)

/-- The base of the absolute root datum is that of the split group. -/
@[simp]
theorem base_ofSplitForm : (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).base = b := (rfl)

/-- **The absolute Galois group acts on the root datum of the torus of a twist through `φ`**, the
action on characters of the automorphisms by which the split group is twisted. -/
@[simp]
theorem torusGaloisAction_ofSplitForm :
    (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).torusGaloisAction = φ := by
  have h := exists_isMaximalTorus_smul_characterEquiv_eq T Ψ e ρ φ he hρ
  refine MonoidHom.ext fun σ ↦ RootPairing.Equiv.weightHom_injective Ψ (LinearEquiv.ext fun x ↦
    (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).characterEquiv.injective ?_)
  refine ((ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).characterEquiv_torusGaloisAction_smul
    σ x).trans ?_
  exact congrArg Additive.ofMul (h.choose_spec.choose_spec.choose_spec.2.2 σ x)

/-- The absolute Galois group acts on the based root datum of a twist through `φ`, if the values of
`φ` preserve the base. In general it acts through the based parts of these values. -/
theorem galoisAction_ofSplitForm (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).galoisAction = φ :=
  (galoisAction_eq_torusGaloisAction _ fun σ ↦ by
    rw [torusGaloisAction_ofSplitForm]
    exact hφ σ).trans (torusGaloisAction_ofSplitForm ..)

/-- The Galois action on the based root datum of a twist, with values in the based automorphisms, is
`φ`, if the values of `φ` preserve the base. -/
theorem basedGaloisAction_ofSplitForm (hφ : ∀ σ, φ σ ∈ b.basedAut) :
    (ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ).basedGaloisAction =
      φ.codRestrict b.basedAut hφ :=
  MonoidHom.ext fun σ ↦ Subtype.ext <|
    (coe_basedGaloisAction_apply _ σ).trans <|
      DFunLike.congr_fun (galoisAction_ofSplitForm hH T Ψ b hroot hrefl e ρ φ he hρ hφ) σ

end TauCeti.AbsoluteRootData
