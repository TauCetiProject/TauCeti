/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cech.LocallyConstantSheaf
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Geometry.Manifold.SmoothGoodCover.ConstantSheaf

/-!
# Čech cohomology of a smooth good cover and singular cohomology

Let `C` be a smooth good cover of a manifold `M` (`TauCeti.SmoothGoodCover`). Every nonempty
finite intersection of its members is contractible
(`TauCeti.SmoothGoodCover.contractibleSpace_openCoverTupleIntersection`), so by the nerve theorem
the Čech cohomology of `C` with coefficients in the sheaf `R_M` of locally constant `R`-valued
functions is the singular cohomology of `M` with coefficients in `R`
(`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology`).

For `R = ℤ` and in degree `2`, the source is the group `H²(C; ℤ_M)` in which the transition class
of a smooth principal circle bundle trivialized over the members of `C` lives
(`TauCeti.SmoothGoodCover.transitionClass`), so this isomorphism carries transition classes to
singular cohomology classes in `H²(M; ℤ)`.

The singular class of a transition class does not depend on the good cover: restricting a cocycle
to a refining good cover does not change it
(`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine`).
It is natural under smooth maps: pulling a cocycle back along `f : N → M` and restricting it to a
good cover of `N` gives the pullback `f^*` of its singular class
(`cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine_comap`).

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §8 and §15 (Čech, de Rham and singular cohomology of a good cover).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothGoodCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] (C : SmoothGoodCover I (M := M))

/-- Every nonempty intersection of the members of a smooth good cover indexed by a finite
nonempty family of indices, repetitions allowed, is contractible. -/
theorem contractibleSpace_openCoverTupleIntersection {J : Type} [Finite J] [Nonempty J]
    (a : J → C.Index)
    (hne : (TopCat.openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a).Nonempty) :
    ContractibleSpace (TopCat.openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a) :=
  have h := TopCat.coe_piObj_eq_openCoverTupleIntersection (X := _root_.TopCat.of M) C.openSet a
  have := C.contractibleSpace_pi_openSet a (h ▸ hne)
  (Homeomorph.setCongr h).symm.contractibleSpace

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] (C : SmoothGoodCover I (M := M))

/-- **The Čech cohomology of a smooth good cover is singular cohomology.** For a smooth good cover
`C` of `M` and a ring `R`, the Čech cohomology of `C` with coefficients in the sheaf of locally
constant `R`-valued functions is the singular cohomology `Hⁿ(M; R)`. -/
def cechHomologyLocallyConstantIsoSingularCohomology (R : Type) [Ring R] (n : ℕ) :
    ((cechComplexFunctor (C := Opens (_root_.TopCat.of M)) C.openSet).obj
        (_root_.TopCat.locallyConstantAddCommGrpSheaf (_root_.TopCat.of M) R).obj).homology n ≅
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
        (_root_.TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ R)
          (_root_.TopCat.of M) n) :=
  TopCat.cechHomologyLocallyConstantIsoSingularCohomology R C.iUnion_openSet
    (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) n

/-- `TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology` is the comparison
`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology` for the cover `C`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_def (R : Type) [Ring R] (n : ℕ) :
    C.cechHomologyLocallyConstantIsoSingularCohomology R n =
      TopCat.cechHomologyLocallyConstantIsoSingularCohomology R C.iUnion_openSet
        (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) n :=
  (rfl)

/-! ### Transition classes in singular cohomology -/

variable {C} in
/-- **The singular transition class does not depend on the good cover.** For a refinement `φ` of a
smooth good cover `C` by a smooth good cover `C'`, the singular class in `H²(M; ℤ)` of the
transition class of a cocycle on `C` is that of its restriction to `C'`. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine
    {C' : SmoothGoodCover I (M := M)}
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _ C.openSet)
    (x : NonabelianCechH1 I (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    (C'.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C'.transitionClass (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) x)) =
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom (C.transitionClass x) := by
  have h :=
    TopCat.homologyMap_cechComplexMap_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom ℤ φ
      C.iUnion_openSet (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a)
      C'.iUnion_openSet (fun _ a ↦ C'.contractibleSpace_openCoverTupleIntersection a) 2
  rw [← cechHomologyLocallyConstantIsoSingularCohomology_def,
    ← cechHomologyLocallyConstantIsoSingularCohomology_def] at h
  rw [transitionClass_refine, ← ConcreteCategory.comp_apply, h]

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N]
  [ChartedSpace HN N]

variable {C} in
/-- **The singular transition class is natural under smooth pullback.** Let `f : N → M` be a
smooth map, `C` and `C'` smooth good covers of `M` and `N`, and `φ` a refinement of the
inverse-image cover `f⁻¹(C)` by `C'`. Then the singular class in `H²(N; ℤ)` of the transition class
of a cocycle on `C`, pulled back along `f` and restricted along `φ`, is the pullback `f^*` of the
singular class in `H²(M; ℤ)` of its transition class. -/
theorem cechHomologyLocallyConstantIsoSingularCohomology_hom_transitionClass_refine_comap
    {C' : SmoothGoodCover IN (M := N)} {f : N → M} (hf : ContMDiff IN I ∞ f)
    (φ : Limits.FormalCoproduct.mk _ C'.openSet ⟶ Limits.FormalCoproduct.mk _
      fun i ↦ (Opens.map (_root_.TopCat.ofHom ⟨f, hf.continuous⟩)).obj (C.openSet i))
    (x : NonabelianCechH1 I (𝓡 1) ∞ Circle fun i ↦ (C.openSet i : Set M)) :
    (C'.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C'.transitionClass
          (NonabelianCechH1.refine φ.f (fun k ↦ leOfHom (φ.φ k)) (x.comap hf))) =
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) (_root_.TopCat.ofHom ⟨f, hf.continuous⟩) 2)
        ((C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom (C.transitionClass x)) := by
  have h :=
    TopCat.homologyMap_cechComplexPullback_comp_cechHomologyLocallyConstantIsoSingularCohomology_hom
      ℤ (_root_.TopCat.ofHom ⟨f, hf.continuous⟩) φ C.iUnion_openSet
      (fun _ a ↦ C.contractibleSpace_openCoverTupleIntersection a) C'.iUnion_openSet
      (fun _ a ↦ C'.contractibleSpace_openCoverTupleIntersection a) 2
  rw [← cechHomologyLocallyConstantIsoSingularCohomology_def,
    ← cechHomologyLocallyConstantIsoSingularCohomology_def] at h
  rw [transitionClass_refine_comap, ← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]

end SmoothGoodCover

end TauCeti
