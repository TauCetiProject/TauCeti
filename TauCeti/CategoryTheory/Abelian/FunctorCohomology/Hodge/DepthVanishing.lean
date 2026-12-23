/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.ExteriorModule
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.DepthVanishing
import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.RingHom.Flat
import TauCeti.CategoryTheory.Elements
import TauCeti.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Vanishing of Hodge cohomology below the depth

Hodge cohomology of functors on commutative `k`-algebras is computed on the category of Hodge
pairs `(A, A^ι)`, with coefficients in the exterior algebras `⋀_A A^ι`. This file proves that the
cohomology relative to the locus where one of finitely many functions is a unit vanishes below the
depth.

* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_isWeaklyRegular`: let `U` be
  the points of `R` whose ring map sends one of `f_1, …, f_r ∈ A` to a unit. If the ideal
  `(f_1, …, f_r)` contains a weakly `A`-regular sequence of length greater than `n`, then
  `Extⁿ(ℤ[R] / ℤ[U], ⋀)` is zero.
* `TauCeti.CommAlgCat.HodgePair.subsingleton_ext_exteriorAddCommGrp_of_flat_aeval`: for the
  coordinate differences `x_i - x_{d+i}` of a flat evaluation `k[X_1, …, X_{2d}] → A`, the relative
  groups vanish in degrees below `d`.

The depth statements are computed on the points `(B, B^κ)` of `R`, as modules over `A`:
`Extⁿ(ℤ[R] / ℤ[U], H)` is zero for every `H` that vanishes at the points with flat exterior algebra
over `A`, which reduces them to
`CategoryTheory.Functor.subsingleton_ext_tensorCoeff_of_isWeaklyRegular`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` (declarations
  `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular` and
  `New.Variety.hodge_vanishing_along_diagonal`). The statements are adapted from there.
-/

public section

open CategoryTheory Abelian Limits

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] {R : HodgePair.{u} k ⥤ Type u} {c : HodgePair.{u} k}

/-- The exterior algebra of a point is flat over `A` when the ring map of the point is flat. -/
private lemma flat_exteriorModuleObj (e : R.CorepresentableBy c) (p : R.Elements)
    (h : (e.homEquiv.symm p.val).alg.hom.toRingHom.Flat) :
    Module.Flat c.baseAlg (exteriorModuleObj e p) :=
  have : Module.Free p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :=
    .of_basis (Pi.basisFun p.obj.baseAlg p.obj.Index).ExteriorAlgebra
  -- `exteriorModuleObj e p` is this exterior algebra with scalars restricted along the point.
  letI : Module c.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :=
    (exteriorModuleObj e p).isModule
  .of_flat_of_smul_eq (M := ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) _ h
    fun _ _ ↦ rfl

/-- The exterior algebra `⋀_A A^ι` at the universal point of `R` is flat over `A`. -/
private lemma flat_exteriorModuleObj_initial (e : R.CorepresentableBy c) :
    Module.Flat c.baseAlg
      ((exteriorModule e).obj (Functor.Elements.initialOfCorepresentableBy e)) := by
  have h : e.homEquiv.symm (Functor.Elements.initialOfCorepresentableBy e).val = 𝟙 c :=
    e.homEquiv.symm_apply_apply (𝟙 c)
  refine flat_exteriorModuleObj e _ ?_
  rw [h, id_alg]
  exact RingHom.Flat.id _

/-- The points of `R` whose ring map `A → B` sends `a` to a unit. -/
private def unitLocus (e : R.CorepresentableBy c) (a : c.baseAlg) :
    Subfunctor ((Functor.const R.Elements).obj PUnit.{u + 1}) where
  obj p := {_x | IsUnit ((e.homEquiv.symm p.val).alg a)}
  map {p q} g _ h := by
    -- Membership in the set defining `obj q` is the unit condition at `q`.
    change IsUnit ((e.homEquiv.symm q.val).alg a)
    rw [← Functor.Elements.homEquiv_symm_val_comp_hom e g, comp_alg]
    exact h.map g.hom.alg.hom

private lemma mem_unitLocus (e : R.CorepresentableBy c) (a : c.baseAlg) (p : R.Elements)
    (x : PUnit.{u + 1}) : x ∈ (unitLocus e a).obj p ↔ IsUnit ((e.homEquiv.symm p.val).alg a) :=
  Iff.rfl

private lemma unitLocus_inf (e : R.CorepresentableBy c) (a b : c.baseAlg) :
    unitLocus e a ⊓ unitLocus e b = unitLocus e (a * b) := by
  ext p x
  rw [Subfunctor.min_obj, Set.mem_inter_iff, mem_unitLocus, mem_unitLocus, mem_unitLocus, map_mul,
    IsUnit.mul_iff]

/-- The locus where `a` becomes a unit is corepresented by the localization of the universal
point away from `a`, and any `H` that vanishes at every point with an `A`-flat exterior algebra
vanishes there. -/
private lemma exists_unitLocus_corepresentableBy (e : R.CorepresentableBy c)
    (H : R.Elements ⥤ AddCommGrpCat.{u})
    (hH : ∀ p, Module.Flat c.baseAlg ((exteriorModule e).obj p) → Subsingleton (H.obj p))
    (a : c.baseAlg) :
    ∃ p, Nonempty ((unitLocus e a).toFunctor.CorepresentableBy p) ∧ Subsingleton (H.obj p) := by
  let e₀ : ((Functor.const R.Elements).obj PUnit.{u + 1}).CorepresentableBy
      (Functor.Elements.initialOfCorepresentableBy e) :=
    (Functor.Elements.isInitialOfCorepresentableBy e).corepresentableByConstPUnit
  obtain ⟨p, η, hp, hη, hloc⟩ :=
    exists_universal_arrow_isUnit e a (Functor.Elements.initialOfCorepresentableBy e)
  have hunit {q : R.Elements} (g : p ⟶ q) : IsUnit ((e.homEquiv.symm q.val).alg a) :=
    (mem_unitLocus e a q _).1 ((unitLocus e a).map g ((mem_unitLocus e a p PUnit.unit).2 hp))
  have := flat_exteriorModuleObj_initial e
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
    exact exists_congr fun i ↦ (mem_unitLocus e (f i) p x).symm
  -- The relative chains have no cohomology with coefficients in a functor that vanishes at the flat
  -- points.
  have hNQ (H : R.Elements ⥤ AddCommGrpCat.{u})
      (hH : ∀ p, Module.Flat c.baseAlg ((exteriorModule e).obj p) → Subsingleton (H.obj p))
      (m : ℕ) :
      Subsingleton (Ext (cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free)) H m) := by
    rw [hU']
    refine Subfunctor.subsingleton_ext_cokernel_free_iSup
      (Functor.Elements.isInitialOfCorepresentableBy e).corepresentableByConstPUnit
      (hH _ (flat_exteriorModuleObj_initial e)) (Set.range (unitLocus e)) ?_ ?_ _
      (fun i ↦ ⟨f i, rfl⟩) m
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, (unitLocus_inf e a b).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact exists_unitLocus_corepresentableBy e H hH a
  have := Functor.subsingleton_ext_tensorCoeff_of_isWeaklyRegular (exteriorModule e)
    (fun a p ↦ IsUnit ((e.homEquiv.symm p.val).alg a))
    (fun a ha p hp ↦ Subfunctor.subsingleton_cokernel_free_obj U' fun x ↦ (hmem p x).2
      (by obtain ⟨i, rfl⟩ := ha; exact ⟨i, hp⟩))
    (fun a _ p ↦ exists_universal_arrow_isUnit e a p)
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
