/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.ExteriorModule
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.LocalizationVanishing
import TauCeti.CategoryTheory.Elements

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

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` (declarations
  `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top` and
  `New.Variety.hasZariskiDescent_hodgeCoeff`). The statements and the choice of the finitely many
  elements that generate the unit ideal are adapted from there.
-/

public section

open CategoryTheory Abelian Limits

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] {R : HodgePair.{u} k ⥤ Type u} {c : HodgePair.{u} k}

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
    (fun a _ p ↦ exists_universal_arrow_isUnit e a p) n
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
  let c := R.coreprX
  let e : R.CorepresentableBy c := R.corepresentableBy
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
  refine subsingleton_ext_exteriorAddCommGrp_of_span_eq_top e (U.preimage y)
    (s := (TrivSqZeroExt.fstHom k c.baseAlg (c.Index → c.baseAlg)).toRingHom '' G) ?_ ?_ n
  · exact (Ideal.map_span _ G).symm.trans (by rw [hG, Ideal.map_top])
  · rintro _ ⟨z, hz, rfl⟩ d g hg
    exact hz g hg

end TauCeti.CommAlgCat.HodgePair
