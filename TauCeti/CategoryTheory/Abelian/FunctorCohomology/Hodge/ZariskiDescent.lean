/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.LocalizationVanishing

/-!
# Zariski descent for the exterior algebra coefficients

Hodge cohomology of functors on commutative `k`-algebras is computed on the category of Hodge
pairs `(A, A^ι)`, with coefficients in the exterior algebras `⋀_A A^ι`. This file proves that these
coefficients satisfy Zariski descent.

* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_span_eq_top`: let `R` be
  corepresented by a pair `(A, A^ι)`, let `s ⊆ A` generate the unit ideal, and let `U ⊆ R` contain
  every point whose ring map `A → B` sends some element of `s` to a unit. Then the relative
  cohomology `Extⁿ(ℤ[R] / ℤ[U], ⋀)` is zero in every degree.
* `TauCeti.CommAlgCat.HodgePair.hasZariskiDescent_exteriorAddCommGrp`: the exterior algebra
  coefficients have Zariski descent for the square-zero extensions `A ⊕ A^ι`.
* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_uliftCoeff_exteriorAddCommGrp_of_span_eq_top`,
  `TauCeti.CommAlgCat.HodgePair.hasZariskiDescent_uliftCoeff_exteriorAddCommGrp`: the same for the
  coefficients raised to `AddCommGrpCat.{max u w}` along `Functor.uliftCoeff`, which excision on
  Hodge pairs needs.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` (declarations
  `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top` and
  `New.Variety.hasZariskiDescent_hodgeCoeff`). The statements and the choice of the finitely many
  elements that generate the unit ideal are adapted from there.
-/

public section

open CategoryTheory Abelian Limits

universe t w u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] {c : HodgePair.{u} k}

section Helpers

variable {R : HodgePair.{u} k ⥤ Type w}

/-- The exterior algebra `⋀_B B^κ` as a module over `A`, for a point `(A, A^ι) ⟶ (B, B^κ)` of a
functor corepresented by the pair `c = (A, A^ι)`. -/
private noncomputable def exteriorModuleObj (e : R.CorepresentableBy c) (p : R.Elements) :
    ModuleCat.{u} c.baseAlg :=
  (ModuleCat.restrictScalars (e.homEquiv.symm p.val).alg.hom.toRingHom).obj
    (ModuleCat.of p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)))

/-- The functor from the points of `R` to modules over `A` with values `exteriorModuleObj e`. -/
private noncomputable def exteriorModule (e : R.CorepresentableBy c) :
    R.Elements ⥤ ModuleCat.{u} c.baseAlg where
  obj := exteriorModuleObj e
  map {p q} f := ModuleCat.ofHom (X := exteriorModuleObj e p) (Y := exteriorModuleObj e q)
    { toFun := ExteriorAlgebra.semilinearMap f.hom.mod
      map_add' := map_add (ExteriorAlgebra.semilinearMap f.hom.mod)
      map_smul' a x := by
        have h : e.homEquiv.symm p.val ≫ f.hom = e.homEquiv.symm q.val := by
          rw [e.homEquiv_symm_comp, f.map_val]
        -- `a` acts on the two sides through the ring maps of the points `p` and `q`, by definition
        -- of `exteriorModuleObj`.
        exact (ExteriorAlgebra.semilinearMap_smul f.hom.mod _ _).trans
          (congrArg (fun g : c ⟶ q.obj ↦ g.alg a • ExteriorAlgebra.semilinearMap f.hom.mod x) h) }
  map_id p := by
    ext x
    exact DFunLike.congr_fun ExteriorAlgebra.semilinearMap_id x
  map_comp {p q r} f g := by
    have := instRingHomCompTripleComp f.hom g.hom
    ext x
    exact ExteriorAlgebra.semilinearMap_comp_apply g.hom.mod f.hom.mod x

/-- Forgetting the action of `A`, the functor `exteriorModule e` is the restriction of the exterior
algebra coefficients to the points of `R`. -/
private noncomputable def exteriorModuleIso (e : R.CorepresentableBy c) :
    Functor.Elements.π R ⋙ exteriorAddCommGrp ≅ Functor.moduleCoeff (exteriorModule e) :=
  NatIso.ofComponents (fun p ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.refl (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg))))
    fun f ↦ by
      ext x
      exact exteriorAddCommGrp_map_apply f.hom x

/-- For `a ∈ A`, the arrow `(B, B^κ) ⟶ (B[1/a], B[1/a]^κ)` is universal among the arrows between
points of `R` that make `a` a unit, and it induces a localization away from `a` on exterior
algebras. -/
private lemma exists_universal_arrow (e : R.CorepresentableBy c) (a : c.baseAlg)
    (p : R.Elements) :
    ∃ (p' : R.Elements) (η : p ⟶ p'), IsUnit ((e.homEquiv.symm p'.val).alg a) ∧
      (∀ ⦃q : R.Elements⦄, IsUnit ((e.homEquiv.symm q.val).alg a) →
        ∀ g : p ⟶ q, ∃! g' : p' ⟶ q, η ≫ g' = g) ∧
      IsLocalizedModule (.powers a) ((exteriorModule e).map η).hom := by
  let A := p.obj.baseAlg
  let φ : c ⟶ p.obj := e.homEquiv.symm p.val
  let b : A := φ.alg a
  let B := Localization.Away b
  let f : A ⟶ _root_.CommAlgCat.of k B := _root_.CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let η : p.obj ⟶ (withIndex p.obj.Index).obj (.of k B) := (withIndex p.obj.Index).map f
  have hf : (Submonoid.powers b).IsLocalizationMap f.hom.toRingHom :=
    (isLocalization_iff_isLocalizationMap (.powers b) B).1 inferInstance
  let p' : R.Elements := .mk (R.map η p.val)
  have hp' : e.homEquiv.symm p'.val = φ ≫ η := (e.homEquiv_symm_comp p.val η).symm
  refine ⟨p', Functor.Elements.homMk η rfl, ?_, fun q hq g ↦ ?_, ?_⟩
  · have hb : IsUnit (algebraMap A B b) := IsLocalization.Away.algebraMap_isUnit b
    rw [hp']
    -- `(φ ≫ η).alg a` is by definition the image of `b` in `B`.
    exact hb
  · have hg : φ ≫ g.hom = e.homEquiv.symm q.val := by rw [e.homEquiv_symm_comp, g.map_val]
    rw [← hg] at hq
    obtain ⟨y, hy, hy'⟩ : ∃! y : p'.obj ⟶ q.obj, η ≫ y = g.hom :=
      (existsUnique_lift_away_iff f b hf g.hom).2 hq
    refine ⟨Functor.Elements.homMk y ?_, Functor.Elements.hom_ext hy,
      fun z hz ↦ Functor.Elements.hom_ext (hy' _ (congrArg (·.hom) hz))⟩
    have h : R.map (η ≫ y) p.val = q.val := by rw [hy, g.map_val]
    rwa [Functor.map_comp_apply] at h
  · -- `η` is semilinear over `A → B` and sends a basis to a basis; the actions of `c.baseAlg` are
    -- those of `exteriorModuleObj`, through the points `p` and `p'`.
    let : Module c.baseAlg (ExteriorAlgebra A (p.obj.Index → A)) := (exteriorModuleObj e p).isModule
    let : Module c.baseAlg (ExteriorAlgebra B (p.obj.Index → B)) :=
      (exteriorModuleObj e p').isModule
    have : IsLocalization ((Submonoid.powers a).map φ.alg.hom.toRingHom) B := by
      rw [Submonoid.map_powers]
      exact (inferInstance : IsLocalization.Away b B)
    exact Module.Basis.isLocalizedModule_of_map_basis_of_smul_eq φ.alg.hom.toRingHom (.powers a)
      (fun _ _ ↦ rfl) (fun r x ↦ (congrArg (fun g : c ⟶ p'.obj ↦ (show B from g.alg r) • x) hp'))
      (Pi.basisFun A p.obj.Index).ExteriorAlgebra (Pi.basisFun B p.obj.Index).ExteriorAlgebra
      ((exteriorModule e).map (Functor.Elements.homMk η rfl : p ⟶ p')).hom
      (ExteriorAlgebra.semilinearMap_smul η.mod)
      fun s ↦ (semilinearMap_mod_basis η (RelEmbedding.refl _) (withIndex_map_mod_single f)
        s).trans (congrArg _ Finset.map_refl)

/-- For a subfunctor `U` of `Y` that is Zariski-locally everything on the square-zero extensions
and a point `y : R ⟶ Y` of `Y` from a functor corepresented by `c = (A, A^ι)`, some
elements of `A` generate the unit ideal, and every point of `R` whose ring map sends one of them to
a unit lies in `y⁻¹ U`. -/
private lemma exists_span_eq_top_of_isZariskiLocallyTop {Y : HodgePair.{u} k ⥤ Type w}
    {U : Subfunctor Y}
    (hU : U.IsZariskiLocallyTop (sqZeroExt ⋙ forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u}))
    (e : R.CorepresentableBy c) (y : R ⟶ Y) :
    ∃ s : Set c.baseAlg, Ideal.span s = ⊤ ∧ ∀ a ∈ s, ∀ ⦃d : HodgePair.{u} k⦄ (g : c ⟶ d),
      IsUnit (g.alg a) → e.homEquiv g ∈ (U.preimage y).obj d := by
  -- The elements of the square-zero extension whose inversion moves the universal point into `U`
  -- lie in no common maximal ideal.
  let G : Set (TrivSqZeroExt c.baseAlg (c.Index → c.baseAlg)) :=
    {z | ∀ ⦃d⦄ (g : c ⟶ d), IsUnit (g.alg z.fst) → e.homEquiv g ∈ (U.preimage y).obj d}
  have hG : Ideal.span G = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨z, hz, hzU⟩ := (U.isZariskiLocallyTop_iff _).1 hU c (y.app c (e.homEquiv (𝟙 c))) m hm
    refine hz (hle (Ideal.subset_span fun d g hg ↦ ?_))
    have hadd (r : d.baseAlg) (v : d.Index → d.baseAlg) :
        TrivSqZeroExt.fst (TrivSqZeroExt.inl r + TrivSqZeroExt.inr v) = r := by simp
    have hfst : TrivSqZeroExt.fst ((sqZeroExt.map g).hom z) = g.alg z.fst :=
      (congrArg TrivSqZeroExt.fst (sqZeroExt_map_hom_apply g z)).trans (hadd _ _)
    have := hzU d g (TrivSqZeroExt.isUnit_iff_isUnit_fst.2
      (by rwa [hfst] : IsUnit (TrivSqZeroExt.fst ((sqZeroExt.map g).hom z))))
    rwa [← NatTrans.naturality_apply, ← e.homEquiv_comp, Category.id_comp] at this
  refine ⟨(TrivSqZeroExt.fstHom k c.baseAlg (c.Index → c.baseAlg)).toRingHom '' G,
    (Ideal.map_span _ G).symm.trans (by rw [hG, Ideal.map_top]), ?_⟩
  rintro _ ⟨z, hz, rfl⟩ d g hg
  exact hz g hg

end Helpers

section

variable {R : HodgePair.{u} k ⥤ Type u}

/-- Let `R` be corepresented by the pair `c = (A, A^ι)`, and let `s ⊆ A` generate the unit ideal.
If a subfunctor `U` of `R` contains every point whose ring map `A → B` sends some element of `s` to
a unit, then the cohomology of `R` relative to `U` with exterior algebra coefficients is zero in
every degree. -/
theorem subsingleton_ext_exteriorAddCommGrp_of_span_eq_top
    [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] (e : R.CorepresentableBy c)
    (U : Subfunctor R) {s : Set c.baseAlg} (hs : Ideal.span s = ⊤)
    (hU : ∀ a ∈ s, ∀ ⦃d : HodgePair.{u} k⦄ (g : c ⟶ d), IsUnit (g.alg a) →
      e.homEquiv g ∈ U.obj d) (n : ℕ) :
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      exteriorAddCommGrp n) := by
  let := HasExt.standard (R.Elements ⥤ AddCommGrpCat.{u})
  refine @Function.Injective.subsingleton _ _ _
    (Functor.bijective_extComparison_relTautologicalSection R U exteriorAddCommGrp n).injective ?_
  have := Functor.subsingleton_ext_moduleCoeff_of_span_eq_top (exteriorModule e) hs
    (fun a p ↦ IsUnit ((e.homEquiv.symm p.val).alg a))
    (fun a ha p hp ↦ Subfunctor.subsingleton_cokernel_free_obj
      ((U.whiskerLeft (Functor.Elements.π R)).preimage (Functor.tautologicalSection R))
      fun x ↦ (Functor.mem_preimage_tautologicalSection_iff R U p x).2
        (by simpa using hU a ha _ hp))
    (fun a _ p ↦ exists_universal_arrow e a p) n
  exact (extAddEquivOfIso (Iso.refl _) (exteriorModuleIso e) n).injective.subsingleton

/-- **Zariski descent for the exterior algebra coefficients.** If a subfunctor `U` of a functor `Y`
on Hodge pairs contains every point of `Y` Zariski-locally on the square-zero extensions
`A ⊕ A^ι`, then `U` is dense in `Y` for the coefficients `(A, A^ι) ↦ ⋀_A A^ι`: for every map
`y : R ⟶ Y` from a corepresentable functor, `ℤ[y⁻¹ U] ⟶ ℤ[R]` induces isomorphisms on `Ext` with
these coefficients. -/
theorem hasZariskiDescent_exteriorAddCommGrp [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] :
    HasZariskiDescent.{t} (sqZeroExt ⋙ forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})
      (exteriorAddCommGrp (k := k)) := by
  refine (hasZariskiDescent_iff _ _).2 fun Y U hU ↦
    U.isDenseFor_iff_forall_subsingleton_ext.2 fun R _ y n ↦ ?_
  obtain ⟨s, hs, hsU⟩ := exists_span_eq_top_of_isZariskiLocallyTop hU R.corepresentableBy y
  exact subsingleton_ext_exteriorAddCommGrp_of_span_eq_top _ (U.preimage y) hs hsU n

end

/-! ### Raised coefficients

Excision and the local-to-global results for functors on Hodge pairs need coefficients in the
universe of the category of Hodge pairs. The exterior algebra coefficients raised to
`AddCommGrpCat.{max u w}` along `Functor.uliftCoeff` have Zariski descent as well. -/

section Ulift

variable {R : HodgePair.{u} k ⥤ Type (max u w)}

/-- `exteriorModule e` with values raised to `ModuleCat.{max u w}` over `ULift A`. -/
private noncomputable abbrev exteriorModuleUlift (e : R.CorepresentableBy c) :
    R.Elements ⥤ ModuleCat.{max u w} (ULift.{w} c.baseAlg) :=
  exteriorModule e ⋙ ModuleCat.uliftFunctor.{w} c.baseAlg ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := c.baseAlg)).toRingHom

/-- Forgetting the action of `ULift A`, the functor `exteriorModuleUlift e` is the restriction of
the raised exterior algebra coefficients to the points of `R`. -/
private noncomputable def exteriorModuleUliftIso (e : R.CorepresentableBy c) :
    Functor.Elements.π R ⋙ (Functor.uliftCoeff.{w} _).obj exteriorAddCommGrp ≅
      Functor.moduleCoeff (exteriorModuleUlift e) :=
  NatIso.ofComponents (fun p ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.refl (ULift.{w} (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)))))
    fun f ↦ by
      ext x
      exact congrArg ULift.up (exteriorAddCommGrp_map_apply f.hom x.down)

/-- `exists_universal_arrow` for `exteriorModuleUlift`. -/
private lemma exists_universal_arrow_ulift (e : R.CorepresentableBy c) (a : ULift.{w} c.baseAlg)
    (p : R.Elements) :
    ∃ (p' : R.Elements) (η : p ⟶ p'), IsUnit ((e.homEquiv.symm p'.val).alg a.down) ∧
      (∀ ⦃q : R.Elements⦄, IsUnit ((e.homEquiv.symm q.val).alg a.down) →
        ∀ g : p ⟶ q, ∃! g' : p' ⟶ q, η ≫ g' = g) ∧
      IsLocalizedModule (.powers a) ((exteriorModuleUlift e).map η).hom := by
  obtain ⟨p', η, h₁, h₂, h₃⟩ := exists_universal_arrow e a.down p
  exact ⟨p', η, h₁, h₂, ModuleCat.isLocalizedModule_restrictScalars_uliftFunctor_map _ h₃⟩

/-- `subsingleton_ext_exteriorAddCommGrp_of_span_eq_top` for the raised exterior algebra
coefficients. -/
theorem subsingleton_ext_uliftCoeff_exteriorAddCommGrp_of_span_eq_top
    [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{max u w})] (e : R.CorepresentableBy c)
    (U : Subfunctor R) {s : Set c.baseAlg} (hs : Ideal.span s = ⊤)
    (hU : ∀ a ∈ s, ∀ ⦃d : HodgePair.{u} k⦄ (g : c ⟶ d), IsUnit (g.alg a) →
      e.homEquiv g ∈ U.obj d) (n : ℕ) :
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      ((Functor.uliftCoeff.{w} _).obj exteriorAddCommGrp) n) := by
  let := HasExt.standard (R.Elements ⥤ AddCommGrpCat.{max u w})
  refine @Function.Injective.subsingleton _ _ _
    (Functor.bijective_extComparison_relTautologicalSection R U _ n).injective ?_
  have hs' : Ideal.span (ULift.down ⁻¹' s : Set (ULift.{w} c.baseAlg)) = ⊤ := by
    have h := congrArg (Ideal.map
      ((ULift.ringEquiv (R := c.baseAlg)).symm : c.baseAlg →+* ULift.{w} c.baseAlg)) hs
    rw [Ideal.map_span, Ideal.map_top] at h
    have hset : (ULift.down ⁻¹' s : Set (ULift.{w} c.baseAlg)) =
        ((ULift.ringEquiv (R := c.baseAlg)).symm : c.baseAlg →+* ULift.{w} c.baseAlg) '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨x.down, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
    rw [hset]
    exact h
  have := Functor.subsingleton_ext_moduleCoeff_of_span_eq_top (exteriorModuleUlift e) hs'
    (fun a p ↦ IsUnit ((e.homEquiv.symm p.val).alg a.down))
    (fun a ha p hp ↦ Subfunctor.subsingleton_cokernel_free_obj
      ((U.whiskerLeft (Functor.Elements.π R)).preimage (Functor.tautologicalSection R))
      fun x ↦ (Functor.mem_preimage_tautologicalSection_iff R U p x).2
        (by simpa using hU a.down ha _ hp))
    (fun a _ p ↦ exists_universal_arrow_ulift e a p) n
  exact (extAddEquivOfIso (Iso.refl _) (exteriorModuleUliftIso e) n).injective.subsingleton

end Ulift

/-- **Zariski descent for the raised exterior algebra coefficients.**
`hasZariskiDescent_exteriorAddCommGrp` for the coefficients `(A, A^ι) ↦ ULift (⋀_A A^ι)` in
`AddCommGrpCat.{max u w}`. -/
theorem hasZariskiDescent_uliftCoeff_exteriorAddCommGrp
    [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{max u w})] :
    HasZariskiDescent.{t} (sqZeroExt ⋙ forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})
      ((Functor.uliftCoeff.{w} _).obj (exteriorAddCommGrp (k := k))) := by
  refine (hasZariskiDescent_iff _ _).2 fun Y U hU ↦
    U.isDenseFor_iff_forall_subsingleton_ext.2 fun R _ y n ↦ ?_
  obtain ⟨s, hs, hsU⟩ := exists_span_eq_top_of_isZariskiLocallyTop hU R.corepresentableBy y
  exact subsingleton_ext_uliftCoeff_exteriorAddCommGrp_of_span_eq_top _ (U.preimage y) hs hsU n

end TauCeti.CommAlgCat.HodgePair
