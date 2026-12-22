/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.LocalizationVanishing
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.DepthVanishing
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.RingTheory.Flat.Localization

/-!
# Zariski descent and vanishing below the depth for the exterior algebra coefficients

Hodge cohomology of functors on commutative `k`-algebras is computed on the category of Hodge
pairs `(A, A^ι)`, with coefficients in the exterior algebras `⋀_A A^ι`. This file proves that these
coefficients satisfy Zariski descent, and that the cohomology relative to the locus where one of
finitely many functions is a unit vanishes below the depth.

* `TauCeti.CommAlgCat.HodgePair.exteriorModule`: for `R` corepresented by `(A, A^ι)`, the
  exterior algebras `⋀_B B^κ` at the points `(A, A^ι) ⟶ (B, B^κ)` of `R`, as modules over `A`;
  `exteriorModuleIso` identifies their underlying groups with the coefficients `⋀`.
* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_span_eq_top`: let `R` be
  corepresented by a pair `(A, A^ι)`, let `s ⊆ A` generate the unit ideal, and let `U ⊆ R` contain
  every point whose ring map `A → B` sends some element of `s` to a unit. Then the relative
  cohomology `Extⁿ(ℤ[R] / ℤ[U], ⋀)` is zero in every degree.
* `TauCeti.CommAlgCat.HodgePair.hasZariskiDescent_exteriorAddCommGrp`: the exterior algebra
  coefficients have Zariski descent for the square-zero extensions `A ⊕ A^ι`.
* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_isWeaklyRegular`: let `U` be
  the points of `R` whose ring map sends one of `f_1, …, f_r ∈ A` to a unit. If the ideal
  `(f_1, …, f_r)` contains a weakly `A`-regular sequence of length greater than `n`, then
  `Extⁿ(ℤ[R] / ℤ[U], ⋀)` is zero.
* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_flat_aeval`: for the
  coordinate differences `x_i - x_{d+i}` of a flat evaluation `k[X_1, …, X_{2d}] → A`, the relative
  groups vanish in degrees below `d`.

The depth statements are computed on the points `(B, B^κ)` of `R`, as modules over `A`: the
relative chains vanish at every point with flat exterior algebra over `A`, which reduces them to
`CategoryTheory.Functor.subsingleton_ext_tensorCoeff_of_isWeaklyRegular`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` (declarations
  `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top`,
  `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular`,
  `New.Variety.hodge_vanishing_along_diagonal` and `New.Variety.hasZariskiDescent_hodgeCoeff`). The
  statements and the choice of the finitely many elements that generate the unit ideal are adapted
  from there.
-/

public section

open CategoryTheory Abelian Limits

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] {R : HodgePair.{u} k ⥤ Type u} {c : HodgePair.{u} k}

/-- The exterior algebra `⋀_B B^κ` as a module over `A`, for a point `(A, A^ι) ⟶ (B, B^κ)` of a
functor corepresented by the pair `c = (A, A^ι)`. -/
@[expose] noncomputable def exteriorModuleObj (e : R.CorepresentableBy c) (p : R.Elements) :
    ModuleCat.{u} c.baseAlg :=
  (ModuleCat.restrictScalars (e.homEquiv.symm p.val).alg.hom.toRingHom).obj
    (ModuleCat.of p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)))

/-- The functor from the points `(A, A^ι) ⟶ (B, B^κ)` of `R` to modules over `A` with values the
exterior algebras `⋀_B B^κ`, on which `A` acts through the ring map of the point
(`exteriorModule_obj`), and with the maps induced by the arrows of pairs
(`exteriorModule_map_apply`). -/
@[expose] noncomputable def exteriorModule (e : R.CorepresentableBy c) :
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

/-- The value of `exteriorModule e` at a point `p` is `⋀_B B^κ`, on which `A` acts through the ring
map `A → B` of `p`. -/
lemma exteriorModule_obj (e : R.CorepresentableBy c) (p : R.Elements) :
    (exteriorModule e).obj p =
      (ModuleCat.restrictScalars (e.homEquiv.symm p.val).alg.hom.toRingHom).obj (ModuleCat.of
        p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg))) :=
  (rfl)

/-- The map of `exteriorModule e` along an arrow of points is the map of exterior algebras induced
by the underlying arrow of pairs. -/
@[simp]
lemma exteriorModule_map_apply (e : R.CorepresentableBy c) {p q : R.Elements} (f : p ⟶ q)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    ((exteriorModule e).map f).hom x = ExteriorAlgebra.semilinearMap f.hom.mod x :=
  (rfl)

/-- Forgetting the action of `A`, the functor `exteriorModule e` is the restriction of the exterior
algebra coefficients to the points of `R`. Its components are identities
(`exteriorModuleIso_hom_app_apply`, `exteriorModuleIso_inv_app_apply`). -/
noncomputable def exteriorModuleIso (e : R.CorepresentableBy c) :
    Functor.Elements.π R ⋙ exteriorAddCommGrp ≅ Functor.moduleCoeff (exteriorModule e) :=
  NatIso.ofComponents (fun p ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.refl (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg))))
    fun f ↦ by
      ext x
      exact exteriorAddCommGrp_map_apply f.hom x

/-- The components of `exteriorModuleIso e` are identities. -/
lemma exteriorModuleIso_hom_app_apply (e : R.CorepresentableBy c) (p : R.Elements)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    (exteriorModuleIso e).hom.app p x = x :=
  (rfl)

/-- The components of the inverse of `exteriorModuleIso e` are identities. -/
lemma exteriorModuleIso_inv_app_apply (e : R.CorepresentableBy c) (p : R.Elements)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    (exteriorModuleIso e).inv.app p x = x :=
  (rfl)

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

/-- The exterior algebra of a point is flat over `A` when the ring map of the point is flat. -/
private lemma flat_exteriorModuleObj (e : R.CorepresentableBy c) (p : R.Elements)
    (h : (e.homEquiv.symm p.val).alg.hom.toRingHom.Flat) :
    Module.Flat c.baseAlg (exteriorModuleObj e p) :=
  have : Module.Free p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :=
    .of_basis (Pi.basisFun p.obj.baseAlg p.obj.Index).ExteriorAlgebra
  -- `exteriorModuleObj e p` is this exterior algebra with scalars restricted along the point.
  .of_free_of_smul_eq (M := ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) _ h
    (mS := (exteriorModuleObj e p).isModule) fun _ _ ↦ rfl

/-- The universal point `(A, A^ι)` of `R`, initial among the points of `R`. -/
private noncomputable abbrev initialElement (e : R.CorepresentableBy c) : R.Elements :=
  .mk (e.homEquiv (𝟙 c))

/-- The points of `R` are the maps out of the universal point. -/
private noncomputable abbrev initialElementCorepresentableBy (e : R.CorepresentableBy c) :
    ((Functor.const R.Elements).obj PUnit.{u + 1}).CorepresentableBy (initialElement e) where
  homEquiv {p} :=
    { toFun _ := PUnit.unit
      invFun _ := Functor.Elements.homMk (e.homEquiv.symm p.val)
        ((e.homEquiv_comp _ (𝟙 c)).symm.trans (by rw [Category.id_comp, Equiv.apply_symm_apply]))
      left_inv g := Functor.Elements.hom_ext <| e.homEquiv.injective <| by
        rw [Equiv.apply_symm_apply]
        exact g.map_val.symm.trans ((e.homEquiv_comp g.hom (𝟙 c)).symm.trans
          (congrArg e.homEquiv (Category.id_comp g.hom)))
      right_inv _ := rfl }

/-- The ring map of a point `p` of `R` after a map `p ⟶ q` of points is the ring map of `q`. -/
private lemma homEquiv_symm_comp_hom (e : R.CorepresentableBy c) {p q : R.Elements}
    (g : p ⟶ q) : e.homEquiv.symm p.val ≫ g.hom = e.homEquiv.symm q.val := by
  rw [e.homEquiv_symm_comp, g.map_val]

/-- The points of `R` whose ring map `A → B` sends `a` to a unit. -/
private def unitLocus (e : R.CorepresentableBy c) (a : c.baseAlg) :
    Subfunctor ((Functor.const R.Elements).obj PUnit.{u + 1}) where
  obj p := {_x | IsUnit ((e.homEquiv.symm p.val).alg a)}
  map {p q} g _ h := by
    -- Membership in the set defining `obj q` is the unit condition at `q`.
    change IsUnit ((e.homEquiv.symm q.val).alg a)
    rw [← homEquiv_symm_comp_hom e g, comp_alg]
    exact h.map g.hom.alg.hom

private lemma unitLocus_inf (e : R.CorepresentableBy c) (a b : c.baseAlg) :
    unitLocus e a ⊓ unitLocus e b = unitLocus e (a * b) := by
  ext p x
  -- The infimum of subfunctors is pointwise intersection, and membership is the unit condition.
  change x ∈ (unitLocus e a).obj p ∩ (unitLocus e b).obj p ↔ _
  rw [Set.mem_inter_iff]
  change IsUnit _ ∧ IsUnit _ ↔ IsUnit ((e.homEquiv.symm p.val).alg (a * b))
  rw [map_mul, IsUnit.mul_iff]

/-- The locus where `a` becomes a unit is corepresented by the localization of the universal
point away from `a`, and the exterior algebra coefficients vanish there when they vanish at every
point with a flat exterior algebra. -/
private lemma exists_unitLocus_corepresentableBy (e : R.CorepresentableBy c)
    (H : R.Elements ⥤ AddCommGrpCat.{u})
    (hH : ∀ p, Module.Flat c.baseAlg ((exteriorModule e).obj p) → Subsingleton (H.obj p))
    (a : c.baseAlg) :
    ∃ p, Nonempty ((unitLocus e a).toFunctor.CorepresentableBy p) ∧ Subsingleton (H.obj p) := by
  let e₀ := initialElementCorepresentableBy e
  obtain ⟨p, η, hp, hη, hloc⟩ := exists_universal_arrow e a (initialElement e)
  have hunit {q : R.Elements} (g : p ⟶ q) : IsUnit ((e.homEquiv.symm q.val).alg a) := by
    have h := (unitLocus e a).map g (show PUnit.unit ∈ (unitLocus e a).obj p from hp)
    exact h
  have h0 : Module.Flat c.baseAlg ((exteriorModule e).obj (initialElement e)) := by
    refine flat_exteriorModuleObj e _ ?_
    rw [(e.homEquiv.symm_apply_apply (𝟙 c) : e.homEquiv.symm (initialElement e).val = 𝟙 c),
      id_alg]
    exact RingHom.Flat.id _
  refine ⟨p, ⟨{ homEquiv {q} := ?_, homEquiv_comp _ _ := Subtype.ext rfl }⟩,
    hH p (IsLocalizedModule.flat (.powers a) ((exteriorModule e).map η).hom)⟩
  exact
    { toFun g := ⟨PUnit.unit, hunit g⟩
      invFun x := (hη x.property (e₀.homEquiv.symm PUnit.unit)).exists.choose
      left_inv g := (hη (hunit g) (η ≫ g)).unique
        ((hη (hunit g) (e₀.homEquiv.symm PUnit.unit)).exists.choose_spec.trans
          (e₀.homEquiv.injective rfl)) rfl
      right_inv _ := Subtype.ext rfl }

open RingTheory.Sequence in
/-- Let `R` be corepresented by the pair `c = (A, A^ι)`, let `f_i ∈ A` for finitely many `i`, and
let `U` be the subfunctor of `R` of points whose ring map `A → B` sends some `f_i` to a unit. If
the ideal generated by the `f_i` contains a weakly `A`-regular sequence `rs`, then the cohomology of
`R` relative to `U` with exterior algebra coefficients is zero in every degree `n` less than the
length of `rs`. -/
theorem subsingleton_ext_exteriorAddCommGrp_of_isWeaklyRegular
    [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] (e : R.CorepresentableBy c)
    (U : Subfunctor R) {ι : Type*} [Finite ι] (f : ι → c.baseAlg)
    (hU : ∀ ⦃d : HodgePair.{u} k⦄ (g : c ⟶ d), e.homEquiv g ∈ U.obj d ↔ ∃ i, IsUnit (g.alg (f i)))
    {rs : List c.baseAlg} (hrs : ∀ r ∈ rs, r ∈ Ideal.span (Set.range f))
    (hreg : IsWeaklyRegular c.baseAlg rs) {n : ℕ} (hn : n < rs.length) :
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      exteriorAddCommGrp n) := by
  let := HasExt.standard (R.Elements ⥤ AddCommGrpCat.{u})
  refine @Function.Injective.subsingleton _ _ _
    (Functor.bijective_extComparison_relTautologicalSection R U exteriorAddCommGrp n).injective ?_
  let U' := (U.whiskerLeft (Functor.Elements.π R)).preimage (Functor.tautologicalSection R)
  have hmem (p : R.Elements) (x : PUnit.{u + 1}) :
      x ∈ U'.obj p ↔ ∃ i, IsUnit ((e.homEquiv.symm p.val).alg (f i)) := by
    rw [Functor.mem_preimage_tautologicalSection_iff, ← hU, Equiv.apply_symm_apply]
  have hU' : U' = ⨆ i, unitLocus e (f i) := by
    ext p x
    rw [hmem, Subfunctor.iSup_obj, Set.mem_iUnion]
    exact Iff.rfl
  -- The relative chains vanish at the flat points, which compute the cohomology.
  have hNQ (H : R.Elements ⥤ AddCommGrpCat.{u})
      (hH : ∀ p, Module.Flat c.baseAlg ((exteriorModule e).obj p) → Subsingleton (H.obj p))
      (m : ℕ) :
      Subsingleton (Ext (cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free)) H m) := by
    rw [hU']
    refine Subfunctor.subsingleton_ext_cokernel_free_iSup (initialElementCorepresentableBy e)
      (hH _ ?_) (Set.range (unitLocus e)) ?_ ?_ _ (fun i ↦ ⟨f i, rfl⟩) m
    · refine flat_exteriorModuleObj e _ ?_
      rw [(e.homEquiv.symm_apply_apply (𝟙 c) : e.homEquiv.symm (initialElement e).val = 𝟙 c),
        id_alg]
      exact RingHom.Flat.id _
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, (unitLocus_inf e a b).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact exists_unitLocus_corepresentableBy e H hH a
  have := Functor.subsingleton_ext_tensorCoeff_of_isWeaklyRegular (exteriorModule e)
    (fun a p ↦ IsUnit ((e.homEquiv.symm p.val).alg a))
    (fun a ha p hp ↦ Subfunctor.subsingleton_cokernel_free_obj U' fun x ↦ (hmem p x).2
      (by obtain ⟨i, rfl⟩ := ha; exact ⟨i, hp⟩))
    (fun a _ p ↦ exists_universal_arrow e a p)
    (fun p ↦ Module.Flat c.baseAlg ((exteriorModule e).obj p))
    (fun _ h ↦ h) hNQ hrs c.baseAlg hreg hn
  exact (extAddEquivOfIso (Iso.refl _) (exteriorModuleIso e ≪≫
    Functor.moduleCoeffIsoTensorCoeffSelf _) n).injective.subsingleton

/-- **Vanishing along the diagonal.** Let `R` be corepresented by the pair `c = (A, A^ι)`, and let
`x : Fin (d + d) → A` induce a flat evaluation `k[X_1, …, X_{2d}] → A` (for example, étale
coordinates). Let `U` be the subfunctor of `R` of points whose ring map `A → B` sends some
coordinate difference `x_i - x_{d+i}` to a unit. Then the cohomology of `R` relative to `U` with
exterior algebra coefficients is zero in every degree `n < d`. -/
theorem subsingleton_ext_exteriorAddCommGrp_of_flat_aeval
    [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] (e : R.CorepresentableBy c)
    (U : Subfunctor R) {d : ℕ} {x : Fin (d + d) → c.baseAlg}
    (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Flat)
    (hU : ∀ ⦃c' : HodgePair.{u} k⦄ (g : c ⟶ c'), e.homEquiv g ∈ U.obj c' ↔
      ∃ i : Fin d, IsUnit (g.alg (x (Fin.castAdd d i) - x (Fin.natAdd d i))))
    {n : ℕ} (hn : n < d) :
    Subsingleton (Ext.{t} (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))
      exteriorAddCommGrp n) :=
  subsingleton_ext_exteriorAddCommGrp_of_isWeaklyRegular e U _ hU
    (fun _ hr ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact Ideal.subset_span ⟨i, rfl⟩)
    (MvPolynomial.isWeaklyRegular_ofFn_sub_of_flat hx) (by simpa using hn)

end TauCeti.CommAlgCat.HodgePair
