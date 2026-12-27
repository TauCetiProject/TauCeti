/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FlatSection
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells

/-!
# Evaluation at the points of the fibres of a Serre fibration

Let `p : E → B` be a Serre fibration and `M` a module over a commutative ring `R`. Every point `e`
of `E` evaluates the zeroth cohomology `H⁰(p⁻¹(p e); R, M)` of its fibre, restricting a class to
the point `e` (`TauCeti.singularCohomologyZeroEvalHom`). Transport in the local system of fibre
cohomology `b ↦ H⁰(p⁻¹(b); R, M)` along the image of a path `γ` of `E`, followed by evaluation at
its end point, is evaluation at its starting point
(`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom`), since the lift `γ`
joins the two points in the base change of `p` along `p ∘ γ`. So evaluation is a flat section of
`Hom` from the pullback of this local system to `E` to the constant system `M`: a morphism from the
pullback to the constant system (`TauCeti.TopCat.serreFiberEvaluation`).

This section relates the cohomology of the base with values in `H⁰` of the fibres to the cohomology
of `E`: pulling cohomology with values in a local system back along it
(`TauCeti.LocalCoefficientSystem.sectionCohomologyMap`), a cochain `c` of the base goes to the
cochain of `E` whose value on a singular simplex `σ` is `c (p ∘ σ)`, a class on the fibre over the
initial vertex of `p ∘ σ`, evaluated at the initial vertex of `σ`.

For a relative CW complex `C ⊆ B` with skeleta `Xⁿ`, this gives the **fibre-evaluation maps**

`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`

(`TauCeti.TopCat.serreFiberEvaluationMap`) from the cellular cochains of `C` with values in the
local system `H⁰(F) : b ↦ H⁰(p⁻¹(b); R, M)` to the row `t = 0` of the first page of the
cohomological Serre spectral sequence of `p`, where the fibres need not be path connected. They
commute with the cellular coboundaries with these values and the first differentials, the
connecting morphisms of the triples `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`
(`TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`), so they form a map of cochain
complexes. This is the comparison of the cellular coboundary with the first differential on which
the identification `E₂^{n,0} ≅ Hⁿ(B; H⁰(F))` of the row `t = 0` of the second page rests; for
path-connected fibres `H⁰(F)` is the constant system `M` and this row is computed in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.BaseRow`. The fibre-class maps
`TauCeti.TopCat.serreFiberClassMap` are the homological counterpart.

## Main definitions

* `TauCeti.TopCat.serreFiberEvaluation`: evaluation at the points `φ x` of the classes of
  `H⁰(p⁻¹(g x); R, M)`, a morphism from the pullback along `g` of the local system
  `b ↦ H⁰(p⁻¹(b); R, M)` to the constant system `M`, for a map `φ : X ⟶ E` over `g : X ⟶ B`.
* `TauCeti.TopCat.serreSkeletonFiberEvaluation`: the evaluation over the skeletal pairs.
* `TauCeti.TopCat.serreFiberEvaluationMap`: `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`.

## Main results

* `TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom`: transport along a
  path of the base, followed by evaluation at the end of a lift, is evaluation at its start.
* `TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`: the fibre-evaluation maps
  commute with the cellular coboundaries with values in `H⁰(F)` and the first differentials.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)

section FiberEvaluation

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

include hp

/-- **Transport followed by evaluation at the end of a lift is evaluation at its start.** For a
Serre fibration `p`, a path `δ` in `B` from `b₀` to `b₁` and a lift `γ` of `δ` to `E`, from `e₀` to
`e₁`, transport in the local system of fibre cohomology along `δ`, followed by evaluation of
`H⁰(p⁻¹(b₁); R, M)` at `e₁`, is evaluation of `H⁰(p⁻¹(b₀); R, M)` at `e₀`: in the base change of
`p` along `δ`, the points `(0, e₀)` and `(1, e₁)` are joined by the lift `t ↦ (t, γ t)`. -/
theorem fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom {b₀ b₁ : B} (δ : Path b₀ b₁)
    {e₀ e₁ : E} (γ : Path e₀ e₁) (hγ : ∀ t, p (γ t) = δ t) (h₀ : p e₀ = b₀) (h₁ : p e₁ = b₁) :
    fiberCohomologyTransport hp (ModuleCat.of R R) R M 0 δ ≫
        singularCohomologyZeroEvalHom M (⟨e₁, h₁⟩ : p.fiber b₁) =
      singularCohomologyZeroEvalHom M (⟨e₀, h₀⟩ : p.fiber b₀) := by
  let g := (_root_.TopCat.pathEquiv.symm δ).hom
  have := isIso_singularCohomologyMap_pullbackFiberι hp (ModuleCat.of R R) R M 0 g
    (_root_.TopCat.pathEquiv.symm δ).hom₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
      (p.pullbackFiberι g (_root_.TopCat.pathEquiv.symm δ).hom₀) 0),
    singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport_assoc,
    singularCohomologyMap_comp_singularCohomologyZeroEvalHom,
    singularCohomologyMap_comp_singularCohomologyZeroEvalHom]
  refine (singularCohomologyZeroEvalHom_eq_of_joined M ⟨?_⟩).symm
  -- The lift `t ↦ (t, γ t)` of `δ` to its base change, reparametrized by `TopCat.I`.
  refine
    { toFun s := ⟨(_root_.TopCat.I.homeomorph.{u}.symm s, γ s), by
        rw [_root_.TopCat.pathEquiv_symm_hom_apply, Homeomorph.apply_symm_apply, hγ]⟩
      continuous_toFun := by fun_prop
      source' := ?_
      target' := ?_ }
  all_goals
    refine Subtype.ext ?_
    rw [TopCat.Hom.coe_pullbackFiberι_apply]
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.source
  · exact Prod.ext (_root_.TopCat.I.ext (by simp)) γ.target

/-- Evaluation of the zeroth cohomology of a fibre at one of its points does not depend on how the
fibre and the point are written: along an equation `b = b'` of base points, the transport between
the fibres of the local system `b ↦ H⁰(p⁻¹(b); R, M)`, followed by evaluation at a point `y'` of
the fibre over `b'`, is evaluation at the same point `y` of `E` in the fibre over `b`. -/
lemma eqToHom_comp_serreFiberCohomologyLocalSystemObjIso_hom_comp_singularCohomologyZeroEvalHom
    {b b' : B} (h : b = b') (y : p.fiber b) (y' : p.fiber b') (hy : (y : E) = y')
    (hL : (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).obj ⟨b⟩ =
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).obj ⟨b'⟩) :
    eqToHom hL ≫ (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨b'⟩).hom ≫
        singularCohomologyZeroEvalHom M y' =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨b⟩).hom ≫
        singularCohomologyZeroEvalHom M y := by
  subst h
  obtain rfl : y = y' := Subtype.ext hy
  rw [eqToHom_refl, Category.id_comp]

variable {X : _root_.TopCat.{u}} {φ : X ⟶ E} {g : X ⟶ B} (hφ : φ ≫ p = g)

omit hp in
include hφ in
private lemma apply_mem_fiber (x : X) : φ x ∈ p ⁻¹' {g x} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← ConcreteCategory.comp_apply, hφ]

include hφ in
/-- **Evaluation at the points of the fibres is a flat section.** For a Serre fibration `p` and a
map `φ : X ⟶ E` over `g : X ⟶ B`, the evaluations at `φ x` of the classes of
`H⁰(p⁻¹(g x); R, M)` form a morphism from the pullback along `g` of the local system of fibre
cohomology `b ↦ H⁰(p⁻¹(b); R, M)` to the constant local system `M` on `X`. For `φ` the identity of
`E` this is evaluation at the points of `E`. -/
def serreFiberEvaluation :
    (LocalCoefficientSystem.pullback g.hom).obj
        (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) ⟶
      (LocalCoefficientSystem.constantFunctor X).obj M where
  app x := (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨g x.as⟩).hom ≫
    singularCohomologyZeroEvalHom M
      (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as))
  naturality {x₀ x₁} f := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [LocalCoefficientSystem.constantFunctor_obj_map, LocalCoefficientSystem.pullback_obj_map]
    -- Transport along the image under `g` of a path of `X` is transport along the image of its
    -- lift `φ ∘ γ` under `p`. The constant system and the pullback are only matched up to
    -- unfolding their objects, hence `erw`.
    erw [Category.comp_id, serreFiberCohomologyLocalSystem_map_mk hp _ R M 0
        (γ.map g.hom.continuous), Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom hp M
        (γ.map g.hom.continuous) (γ.map φ.hom.continuous) (fun t ↦ apply_mem_fiber hφ (γ t))
        (apply_mem_fiber hφ x₀.as) (apply_mem_fiber hφ x₁.as)]
    -- The two sides now differ only in writing the points `φ x₀` and `g x₀` through
    -- `ConcreteCategory.hom` or through `TopCat.Hom.hom`.
    rfl

include hφ in
/-- The section `TauCeti.TopCat.serreFiberEvaluation` evaluates at `x` the classes of the zeroth
cohomology of the fibre over `g x` at the point `φ x`. -/
@[simp]
lemma serreFiberEvaluation_app (x : FundamentalGroupoid X) :
    (serreFiberEvaluation hp M hφ).app x =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨g x.as⟩).hom ≫
        singularCohomologyZeroEvalHom M
          (⟨φ x.as, ConcreteCategory.congr_hom hφ x.as⟩ : p.fiber (g x.as)) :=
  (rfl)

end FiberEvaluation

/-! ### The skeletal filtration -/

section Skeleton

variable {R : Type u} [CommRing R] (M : ModuleCat.{u} R) [T2Space B] (C : Set B) {D : Set B}
  [RelCWComplex C D]

include hp in
variable (p) in
/-- **Evaluation at the points of the fibres, over the skeletal pairs.** The evaluation of the
classes of `H⁰(p⁻¹(p x); R, M)` at `x`, for `x` in `p⁻¹(Xⁿ)`, as a morphism from the pullback along
the projection `p⁻¹(Xⁿ) ⟶ Xⁿ` of the restriction to `Xⁿ` of the local system
`b ↦ H⁰(p⁻¹(b); R, M)` to the constant system `M` (`TauCeti.TopCat.serreFiberEvaluation`, with the
comparisons of iterated pullbacks). -/
def serreSkeletonFiberEvaluation (n : ℕ) :
    (LocalCoefficientSystem.pullback (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom).obj
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) ⟶
      (LocalCoefficientSystem.constantFunctor (preimageSkeletonPair p C n).fst).obj M :=
  (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
          (ContinuousMap.subtypeVal C)).inv.app
            (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)) ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (preimageSkeletonPairProj p C n)).hom
      ((ContinuousMap.subtypeVal C).comp (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).inv ≫
    serreFiberEvaluation hp M
      (φ := _root_.TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
      (g := preimageSkeletonBaseMap p C n)
      rfl

include hp in
/-- The section `TauCeti.TopCat.serreSkeletonFiberEvaluation` evaluates at a point `x` of
`p⁻¹(Xⁿ)` the classes of the zeroth cohomology of the fibre over `p x` at `x`. -/
@[simp]
lemma serreSkeletonFiberEvaluation_app (n : ℕ)
    (x : FundamentalGroupoid (preimageSkeletonPair p C n).fst) :
    (serreSkeletonFiberEvaluation p hp M C n).app x =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0 ⟨p x.as.val⟩).hom ≫
        singularCohomologyZeroEvalHom M (⟨x.as.val, rfl⟩ : p.fiber (p x.as.val)) := by
  simp only [serreSkeletonFiberEvaluation]
  erw [NatTrans.comp_app, NatTrans.comp_app, serreFiberEvaluation_app,
    LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app]
  -- What remains composes with the two identities left by the comparisons of iterated pullbacks,
  -- which `Category.id_comp` cannot rewrite on these unfolded objects, and reads the point
  -- `Subtype.val x` in the fibre over `p x`, presented as the base point of `x` in `B`.
  rfl

include hp in
variable (p) in
/-- **The fibre-evaluation map to the row `t = 0` of the first page.** For a Serre fibration `p`
over a relative CW complex `C`, the map `Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` from
the cellular cochains of `C` with values in the local system of `H⁰` of the fibres: a cochain `c`
goes to the cochain whose value on a singular simplex `σ` of `p⁻¹(Xⁿ)` is the class `c (p ∘ σ)` on
the fibre over the initial vertex of `p ∘ σ`, evaluated at the initial vertex of `σ`. It is the
pullback of cohomology with values in a local system along the flat section
`TauCeti.TopCat.serreSkeletonFiberEvaluation`. -/
def serreFiberEvaluationMap (n : ℕ) :
    directCellularCochainGroup C (serreFiberCohomologyLocalSystemOn C R hp M 0) n ⟶
      (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M n :=
  TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _
    (serreSkeletonFiberEvaluation p hp M C n) n

include hp in
variable (p) in
/-- The fibre-evaluation map is the pullback of cohomology with values in a local system along the
flat section `TauCeti.TopCat.serreSkeletonFiberEvaluation`. -/
lemma serreFiberEvaluationMap_def (n : ℕ) :
    serreFiberEvaluationMap p hp M C n =
      TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _
        (serreSkeletonFiberEvaluation p hp M C n) n :=
  (rfl)

include hp in
/-- **The fibre-evaluation map commutes with the first differentials.** On the row `t = 0` of the
first page of the cohomological Serre spectral sequence, the first differential, the connecting
morphism of the triple `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, corresponds under the fibre-evaluation
maps `TauCeti.TopCat.serreFiberEvaluationMap` to the cellular coboundary with values in the local
system of `H⁰` of the fibres. So the fibre-evaluation maps form a map of cochain complexes from the
cellular cochains of `C` with these values to the row `t = 0` of the first page. -/
theorem serreFiberEvaluationMap_comp_singularCohomologyδ (n : ℕ) :
    serreFiberEvaluationMap p hp M C n ≫
        (preimageSkeletonTriple p C n).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1) =
      directCellularCoboundary C (serreFiberCohomologyLocalSystemOn C R hp M 0) n ≫
        serreFiberEvaluationMap p hp M C (n + 1) := by
  -- The cellular coboundary is a change of coefficients followed by the connecting morphism of the
  -- triple of skeleta, and the pullback along the evaluation over `p⁻¹(Xⁿ⁺¹)` commutes with the
  -- connecting morphisms of triples, the evaluation being restricted to `p⁻¹(Xⁿ)`.
  have h := TauCeti.TopTriple.sectionCohomologyMap_comp_singularCohomologyδ
    (preimageSkeletonTripleProj p C n)
    (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1 + 1))
    (serreSkeletonFiberEvaluation p hp M C (n + 1)) n (n + 1) rfl
  rw [directCellularCoboundary_eq_directCohomologyCoefficientMap_comp_directCohomologyδ,
    Category.assoc]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
  rw [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_
    (TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap _ _ _ _ _).symm
  refine congrArg (TopPair.sectionCohomologyMap (preimageSkeletonPairProj p C n) _ · n) ?_
  -- It remains to see that the restricted evaluation, read with the values of the `n`-th skeletal
  -- pair, is the evaluation over `p⁻¹(Xⁿ)`: both evaluate at each point. The restriction to the
  -- subspace adds the transport `eqToHom` between two definitionally equal fibres, which `rfl`
  -- absorbs. The objects are only matched up to unfolding the pullbacks, hence `erw`.
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [serreSkeletonFiberEvaluation_app]
  erw [NatTrans.comp_app, TopPair.subspaceCosection_app, LocalCoefficientSystem.pullback_map_app,
    skeletonPairSubspaceSystemIso_inv_app, TopPair.subspaceSystemPullbackIso_inv_app,
    serreSkeletonFiberEvaluation_app, Category.id_comp]
  rfl

end Skeleton

end TauCeti.TopCat
