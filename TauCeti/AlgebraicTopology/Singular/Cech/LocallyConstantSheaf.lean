/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Cech.NerveTheorem
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import TauCeti.Topology.Sets.Opens

/-!
# Čech cohomology of the locally constant sheaf and singular cohomology

Let `U : ι → Opens X` be a family of open subsets of a topological space `X` and `R` a ring. In
degree `n`, the Čech complex (`CategoryTheory.cechComplexFunctor`) of the sheaf
`TopCat.locallyConstantAddCommGrpSheaf X R` of locally constant `R`-valued functions has one
factor `LocallyConstant (U (a 0) ∩ ⋯ ∩ U (a n)) R` for every ordered tuple `a` of indices.

When every such tuple intersection is preconnected, a locally constant function on it is constant,
and on an empty intersection it carries no information. So a Čech cochain is determined by one
value for each tuple with nonempty intersection, that is, for each `n`-simplex of the nerve
`TauCeti.TopCat.openCoverNerve U` (`TauCeti.TopCat.cechLocallyConstantValuesEquiv`). In these
values the Čech differential is the alternating sum over the faces of a simplex
(`TauCeti.TopCat.cechLocallyConstantValues_d`), which is the coboundary of the simplicial cochains
`Hom(C(N; ℤ), R)` of the nerve in the coordinates of `TauCeti.cochainValuesEquiv`. Hence the Čech
complex of the locally constant sheaf is isomorphic, as a cochain complex of abelian groups, to the
cochains of the nerve (`TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`).

If moreover `U` covers `X` and every nonempty intersection of finitely many of its members is
contractible, as for a good cover of a manifold, the nerve theorem
(`TauCeti.TopCat.singularCohomologyIsoOpenCoverNerveCohomology`) identifies the cohomology of the
nerve cochains with the singular cohomology of `X`. So the Čech cohomology of `U` with coefficients
in the locally constant sheaf `R_X` is the singular cohomology `Hⁿ(X; R)`
(`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`). This is the comparison through
which classes constructed in Čech cohomology, such as the transition class of a circle bundle in
`H²(U; ℤ_X)`, become singular cohomology classes.

## Main definitions and results

* `TauCeti.TopCat.cechLocallyConstantComponent`: the component of a Čech cochain of `R_X` at a
  tuple, a locally constant function on the tuple intersection.
* `TauCeti.TopCat.cechLocallyConstantValues`: the values of a Čech cochain of `R_X` on the
  simplices of the nerve.
* `TauCeti.TopCat.cechLocallyConstantValues_d`: the Čech differential in these values.
* `TauCeti.TopCat.cechLocallyConstantValuesEquiv`: for preconnected tuple intersections, the
  values identify the Čech cochains with the functions on nerve simplices.
* `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`: the Čech complex of `R_X` is the
  complex of cochains of the nerve.
* `TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`: for an open cover with
  contractible nonempty finite intersections, the Čech cohomology with coefficients in `R_X` is the
  singular cohomology with coefficients in `R`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §8 (the Čech complex of a good cover with constant coefficients as the
  cochains of its nerve) and §15 (Čech and singular cohomology of a good cover).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G, Corollary 4G.3
  (the nerve theorem).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory
open scoped Simplicial

universe u

namespace TauCeti.TopCat

section Values

variable {X : _root_.TopCat.{u}} {ι : Type u} (U : ι → Opens X) (R : Type u) [Ring R]

/-- A chosen point of the intersection of the members indexed by a simplex of the nerve, as a
point of the categorical product of these members in `Opens X`. -/
private def nerveSimplexPoint {n : ℕ} (σ : (openCoverNerve U) _⦋n⦌) :
    ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X) :=
  ⟨σ.property.some, by
    rw [← SetLike.mem_coe, coe_piObj_eq_openCoverTupleIntersection]
    exact σ.property.some_mem⟩

/-- The component at a tuple `a` of a Čech cochain of the sheaf of locally constant `R`-valued
functions: a locally constant function on the intersection `U (a 0) ∩ ⋯ ∩ U (a n)`. -/
def cechLocallyConstantComponent {n : ℕ} (a : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n →+
      LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens X) R :=
  ((cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).hom ≫
    Pi.π (fun a : Fin (n + 1) → ι ↦
      (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom

/-- The component at a tuple is the projection of the product coordinates of the cochain. -/
theorem cechLocallyConstantComponent_apply {n : ℕ} (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent U R a x = Pi.π (fun a : Fin (n + 1) → ι ↦
      (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).hom x) :=
  (rfl)

/-- The values of a Čech cochain of the sheaf of locally constant `R`-valued functions on the
simplices of the nerve: at a simplex, the value of its component at a chosen point of the
intersection. When the tuple intersections are preconnected, this does not depend on the point
(`TauCeti.TopCat.cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues`). -/
def cechLocallyConstantValues (n : ℕ) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n →+
      ((openCoverNerve U) _⦋n⦌ → R) :=
  AddMonoidHom.pi fun σ ↦ (FunLike.evalAddMonoidHom _ (nerveSimplexPoint U σ)).comp
    (cechLocallyConstantComponent U R σ.val)

variable {U}

/-- Two Čech cochains of the sheaf of locally constant functions with the same components are
equal. -/
theorem cechLocallyConstantComponent_ext {n : ℕ}
    {x y : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n}
    (h : ∀ a : Fin (n + 1) → ι,
      cechLocallyConstantComponent U R a x = cechLocallyConstantComponent U R a y) :
    x = y :=
  cechComplexFunctor_obj_X_ext U _ h

/-- **The Čech differential in components.** The component of `δx` at a tuple `k` is the
alternating sum of the components of `x` at the faces `k ∘ m.succAbove`, restricted to the
intersection indexed by `k`. -/
theorem cechLocallyConstantComponent_d {n : ℕ} (k : Fin (n + 2) → ι)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent U R k
        (((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).d n (n + 1) x) =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (cechLocallyConstantComponent U R (k ∘ m.succAbove) x).comap
          ⟨Set.inclusion (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x) :
            (∏ᶜ fun j ↦ U (k j) : Opens X) ⟶ ∏ᶜ fun j ↦ U (k (m.succAbove j))).le,
          continuous_inclusion _⟩ := by
  refine (congr($(cechComplexFunctor_obj_d_comp_cechXIso_hom_π U
    (X.locallyConstantAddCommGrpSheaf R).obj n k).hom x)).trans ?_
  refine (congrArg (· x) (map_sum (AddCommGrpCat.homAddEquiv
    (N := (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (k j))))) _ _)).trans ?_
  -- Each summand is the restriction map of the sheaf of locally constant functions, which is
  -- `LocallyConstant.comap` along the inclusion of opens by definition.
  exact (AddMonoidHom.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ rfl)

/-- On a preconnected tuple intersection, the component of a Čech cochain at a simplex of the
nerve is the constant function with the value of the cochain at that simplex. -/
theorem cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve U) _⦋n⦌) (p : ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X)) :
    cechLocallyConstantComponent U R σ.val x p = cechLocallyConstantValues U R n x σ := by
  have : PreconnectedSpace ↥((∏ᶜ fun j ↦ U (σ.val j) : Opens X) : Set X) :=
    isPreconnected_iff_preconnectedSpace.mp (hU σ.val)
  exact LocallyConstant.apply_eq_of_preconnectedSpace _ _ _

/-- **The Čech differential in nerve coordinates.** When the tuple intersections are preconnected,
the value of `δx` at an `(n + 1)`-simplex `σ` of the nerve is the alternating sum of the values of
`x` at the faces of `σ`: the simplicial coboundary of the nerve. -/
theorem cechLocallyConstantValues_d {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve U) _⦋n + 1⦌) :
    cechLocallyConstantValues U R (n + 1)
        (((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).d n (n + 1) x) σ =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        cechLocallyConstantValues U R n x ((openCoverNerve U).δ m σ) := by
  refine (congrArg (fun f ↦ f (nerveSimplexPoint U σ))
    (cechLocallyConstantComponent_d R σ.val x)).trans ?_
  refine (map_sum (FunLike.evalAddMonoidHom (LocallyConstant ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X) R)
    (nerveSimplexPoint U σ)) _ _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  -- Scalar multiples and `LocallyConstant.comap` are evaluated pointwise, and the tuple of the face
  -- `δ m σ` is `σ ∘ m.succAbove` by definition of the nerve.
  exact congrArg ((-1 : ℤ) ^ (m : ℕ) • ·)
    (cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x
      ((openCoverNerve U).δ m σ) _)

open Classical in
/-- The Čech cochain of the sheaf of locally constant functions whose component at a tuple with
nonempty intersection is the constant function with the prescribed value at that simplex of the
nerve. -/
private def cechLocallyConstantOfValues (n : ℕ) (v : (openCoverNerve U) _⦋n⦌ → R) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n :=
  (cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).inv
    ((Concrete.productEquiv _).symm fun a ↦
      if h : (openCoverTupleIntersection U a).Nonempty then
        (LocallyConstant.const _ (v ⟨a, h⟩) : LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens X) R)
      else 0)

open Classical in
private theorem cechLocallyConstantComponent_cechLocallyConstantOfValues (n : ℕ)
    (v : (openCoverNerve U) _⦋n⦌ → R) (a : Fin (n + 1) → ι) :
    cechLocallyConstantComponent U R a (cechLocallyConstantOfValues R n v) =
      if h : (openCoverTupleIntersection U a).Nonempty then LocallyConstant.const _ (v ⟨a, h⟩)
      else 0 := by
  rw [cechLocallyConstantComponent_apply, cechLocallyConstantOfValues, Iso.inv_hom_id_apply,
    Concrete.productEquiv_symm_apply_π]
  -- The two sides differ only in the reading of `0` as a section of the sheaf or as a locally
  -- constant function.
  rfl

/-- **Čech cochains of the locally constant sheaf as functions on the nerve.** When every tuple
intersection of the family is preconnected, as for a good cover, the degree-`n` Čech cochains of
the sheaf of locally constant `R`-valued functions are the `R`-valued functions on the
`n`-simplices of the nerve, by `TauCeti.TopCat.cechLocallyConstantValues`. -/
def cechLocallyConstantValuesEquiv {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n ≃+
      ((openCoverNerve U) _⦋n⦌ → R) where
  toFun := cechLocallyConstantValues U R n
  invFun := cechLocallyConstantOfValues R n
  left_inv x := cechLocallyConstantComponent_ext R fun a ↦ by
    rw [cechLocallyConstantComponent_cechLocallyConstantOfValues]
    split_ifs with h
    · ext p
      exact (cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x ⟨a, h⟩ p).symm
    · ext p
      refine absurd ⟨p.val, ?_⟩ h
      rw [← coe_piObj_eq_openCoverTupleIntersection]
      exact p.property
  right_inv v := funext fun σ ↦ by
    simp only [cechLocallyConstantValues, AddMonoidHom.pi_apply, AddMonoidHom.comp_apply,
      cechLocallyConstantComponent_cechLocallyConstantOfValues, σ.property, dite_true,
      FunLike.evalAddMonoidHom_apply, LocallyConstant.coe_const, Function.const_apply]
    -- `⟨σ.val, _⟩` is `σ` by eta for subtypes, the simplices of the nerve.
    rfl
  map_add' := map_add _

/-- The forward map of `TauCeti.TopCat.cechLocallyConstantValuesEquiv` reads off the values on the
simplices of the nerve. -/
@[simp]
theorem coe_cechLocallyConstantValuesEquiv {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    ⇑(cechLocallyConstantValuesEquiv R hU) = cechLocallyConstantValues U R n :=
  (rfl)

/-- The inverse of `TauCeti.TopCat.cechLocallyConstantValuesEquiv` has, at a simplex of the nerve,
the constant component with the prescribed value. -/
@[simp]
theorem cechLocallyConstantComponent_cechLocallyConstantValuesEquiv_symm {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (v : (openCoverNerve U) _⦋n⦌ → R) (σ : (openCoverNerve U) _⦋n⦌) :
    cechLocallyConstantComponent U R σ.val ((cechLocallyConstantValuesEquiv R hU).symm v) =
      LocallyConstant.const _ (v σ) := by
  ext p
  rw [cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU, ←
    coe_cechLocallyConstantValuesEquiv R hU, AddEquiv.apply_symm_apply]
  rfl

end Values

section Comparison

variable {X : _root_.TopCat.{0}} {ι : Type} {U : ι → Opens X} (R : Type) [Ring R]

/-- **The Čech complex of the locally constant sheaf is the cochain complex of the nerve.** When
every tuple intersection of the family `U` is preconnected, the Čech complex of the sheaf of
locally constant `R`-valued functions is isomorphic, as a cochain complex of abelian groups, to the
simplicial cochains `Hom(C(N; ℤ), R)` of the nerve `N` of `U`. In degree `n` a Čech cochain goes to
the cochain with the same values on the `n`-simplices of the nerve. -/
def cechComplexLocallyConstantIsoNerveCochains (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    (cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj ≅
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).obj
        (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
          (ModuleCat.of ℤ R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((cechLocallyConstantValuesEquiv R (hU n)).trans
      (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).symm.toAddEquiv
        ).toAddCommGrpIso)
    (by
      rintro n _ rfl
      ext x
      apply (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) (n + 1)).injective
      funext σ
      refine (cochainValuesEquiv_linearYonedaObj_d ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n
        ((cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).symm
          (cechLocallyConstantValues U R n x)) σ).trans ?_
      refine Eq.trans ?_ (congrFun ((cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U)
        (n + 1)).apply_symm_apply _) σ).symm
      simp only [LinearEquiv.apply_symm_apply]
      exact (cechLocallyConstantValues_d R (hU n) x σ).symm)

/-- The comparison `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains` preserves the
values on the simplices of the nerve. -/
theorem cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) (n : ℕ)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n
        ((cechComplexLocallyConstantIsoNerveCochains R hU).hom.f n x) =
      cechLocallyConstantValues U R n x :=
  (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).apply_symm_apply _

/-- The inverse comparison `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains` sends a
cochain of the nerve to the Čech cochain with the same values on the simplices of the nerve. -/
theorem cechLocallyConstantValues_cechComplexLocallyConstantIsoNerveCochains_inv_f
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) (n : ℕ)
    (φ : (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).X n) :
    cechLocallyConstantValues U R n ((cechComplexLocallyConstantIsoNerveCochains R hU).inv.f n φ) =
      cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n φ :=
  (cechLocallyConstantValuesEquiv R (hU n)).apply_symm_apply _

/-- If every nonempty tuple intersection is contractible, every tuple intersection is
preconnected. -/
private theorem isPreconnected_piObj_of_contractibleSpace
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) (a : Fin (n + 1) → ι) :
    IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) := by
  rw [coe_piObj_eq_openCoverTupleIntersection]
  rcases (openCoverTupleIntersection U a).eq_empty_or_nonempty with h | h
  · exact h ▸ isPreconnected_empty
  · have := hU n a h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- **Čech cohomology with locally constant coefficients is singular cohomology.** Let `U` be an
open cover of `X` such that every nonempty intersection of finitely many of its members is
contractible, such as a good cover of a manifold. Then the Čech cohomology of `U` with
coefficients in the sheaf `R_X` of locally constant `R`-valued functions is the singular
cohomology `Hⁿ(X; R)`. It is the composite of the identification of the Čech complex with the
cochains of the nerve and of the nerve theorem. -/
def cechHomologyLocallyConstantIsoSingularCohomology (hX : ⋃ i, (U i : Set X) = Set.univ)
    (hU : ∀ (p : ℕ) (a : Fin (p + 1) → ι), (openCoverTupleIntersection U a).Nonempty →
      ContractibleSpace (openCoverTupleIntersection U a)) (n : ℕ) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).homology n ≅
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        (_root_.TopCat.singularCohomology.{0} (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R) X n) :=
  have : Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  HomologicalComplex.homologyMapIso (cechComplexLocallyConstantIsoNerveCochains R
      (isPreconnected_piObj_of_contractibleSpace hU)) n ≪≫
    ((((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).sc n).mapHomologyIso (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) ≪≫
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapIso
      (singularCohomologyIsoOpenCoverNerveCohomology U (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
        hX hU n).symm

end Comparison

end TauCeti.TopCat
