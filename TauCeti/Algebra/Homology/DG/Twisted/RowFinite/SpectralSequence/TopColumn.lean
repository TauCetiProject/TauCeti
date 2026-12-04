/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.TopColumn
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TopIndex
import TauCeti.Algebra.Homology.Subobject

/-!
# The top column of the index spectral sequence of a row-finite twisted complex

Let `m` be a one-sided row-finite twisting cocycle on an arbitrary set `P` of generators whose
indices are all at most `q + 1`, and let `ℳ ⊗ ⟨P⟩` be its twisted complex on the finite-support
vectors `P →₀ M` (`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplex`). This file extends
to row-finite cocycles the description of the top column of the index spectral sequence that
`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff` gives for finitely many generators.

Restricting a vector to the generators of top index `q + 1` is a cochain map from the twisted
complex to the complex of finite-support families of coefficients on those generators
(`TauCeti.RowFiniteTwistingCocycle.topIndexRestriction`). It kills exactly the classes coming from
the generators of index at most `q`
(`TauCeti.RowFiniteTwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`), which is also the
kernel of the projection of the cohomology onto the top column `E∞` of the limit page of the index
spectral sequence (`TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`). So the
top column of the limit page embeds into the cohomology of the generators of top index
(`TauCeti.RowFiniteTwistingCocycle.indexTopColumnEInftyToHomology`).

Evaluating at one generator `x` of top index is again a cochain map
(`TauCeti.RowFiniteTwistingCocycle.topComponent`), and in cohomology it sends the class of a cycle
`f` to the class of `f x` in `H(ℳ)` (`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology`).
When `x` is the only generator of top index, a class vanishes on the top column of the limit page
exactly when its component at `x` vanishes in `H(ℳ)`
(`RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`).

For Brown's model of a CW complex with a single top cell this is the top-column form of the
characterization by Barraud, Damian, Humilière and Oancea of the classes living over the
fundamental class of the base (their Proposition 2.6); see
`TauCeti.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero_of_brownModel`.

## Main definitions

* `TauCeti.rowFiniteIndexGradedPieceEval`: evaluation of a finite-support family on the
  generators of index `p` at one of them, a cochain map to `TauCeti.shiftedModuleComplex`.
* `TauCeti.RowFiniteTwistingCocycle.topIndexRestriction`: restriction to the generators of top
  index, a cochain map from the twisted complex.
* `TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty`: the projection of the cohomology of
  the twisted complex onto the top column of the limit page of the index spectral sequence.
* `TauCeti.RowFiniteTwistingCocycle.indexTopColumnEInftyToHomology`: the embedding of that top
  column into the cohomology of the generators of top index.
* `TauCeti.RowFiniteTwistingCocycle.topComponent`: evaluation at a generator of top index.
* `TauCeti.RowFiniteTwistingCocycle.topComponentCohomology`: its map
  `Hᵏ(ℳ ⊗ ⟨P⟩) → H^{k + q + 1}(ℳ)` in cohomology.

## Main results

* `TauCeti.RowFiniteTwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`: a class
  restricts to zero on the generators of top index exactly when it comes from the generators of
  lower index.
* `TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`: a class vanishes on the
  top column of the limit page exactly when its restriction to the generators of top index does.
* `TauCeti.RowFiniteTwistingCocycle.topComponentCohomology_eq_zero_iff`: at the only generator of
  top index, a class has zero component exactly when it comes from the generators of lower index.
* `RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`:
  and exactly when it vanishes on the top column of the limit page.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}

/-! ### Evaluation of a graded piece at a generator -/

section GradedPieceEval

variable (hM : IsDGRightModule hA ℳ dM) {p : ℤ}

/-- The evaluation at a generator `x` of index `p`, from the degree-`n` term of the complex of
finite-support families on the generators of index `p` to `ℳ (n + p)`. -/
noncomputable def rowFiniteIndexGradedPieceEvalX (x : {x // ind x = p}) (n : ℤ) :
    (rowFiniteIndexGradedPieceComplex ind hM p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n :=
  (shiftedModuleComplexXEquiv hM p n).symm.toLinearMap ∘ₗ
    ((Finsupp.lapply x ∘ₗ
        (rowFiniteTotalGrading ℳ (fun x : {x // ind x = p} ↦ ind x) n).subtype).codRestrict
        (ℳ (n + p)) fun f ↦ by
      have hf := (mem_rowFiniteTotalGrading_iff ℳ _).1 f.property x
      rwa [x.property] at hf) ∘ₗ
    (rowFiniteIndexGradedPieceComplexXEquiv hM p n).toLinearMap

/-- `rowFiniteIndexGradedPieceEvalX` evaluates the underlying family at `x`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEvalX (x : {x // ind x = p}) (n : ℤ)
    (f : (rowFiniteIndexGradedPieceComplex ind hM p).X n) :
    (shiftedModuleComplexXEquiv hM p n (rowFiniteIndexGradedPieceEvalX hM x n f) : M) =
      (rowFiniteIndexGradedPieceComplexXEquiv hM p n f : {x // ind x = p} →₀ M) x := by
  simp only [rowFiniteIndexGradedPieceEvalX, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  -- The remaining equation holds by unfolding the corestriction of the codomain.
  rfl

/-- **The evaluation at a generator** `x` of index `p`, as a morphism of complexes from the
complex of finite-support families on the generators of index `p` to `shiftedModuleComplex hM p`.
-/
noncomputable def rowFiniteIndexGradedPieceEval (x : {x // ind x = p}) :
    rowFiniteIndexGradedPieceComplex ind hM p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hM p where
  f n := ModuleCat.ofHom (rowFiniteIndexGradedPieceEvalX hM x n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦
      (shiftedModuleComplexXEquiv hM p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEvalX,
      shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEvalX,
      rowFiniteIndexGradedPieceComplexXEquiv_d, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_apply]

/-- `rowFiniteIndexGradedPieceEval` evaluates the underlying family at `x`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEval_f (x : {x // ind x = p})
    (n : ℤ) (f : (rowFiniteIndexGradedPieceComplex ind hM p).X n) :
    (shiftedModuleComplexXEquiv hM p n (((rowFiniteIndexGradedPieceEval hM x).f n).hom f) : M) =
      (rowFiniteIndexGradedPieceComplexXEquiv hM p n f : {x // ind x = p} →₀ M) x :=
  shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEvalX hM x n f

/-- At the only generator of index `p`, the evaluation is an isomorphism of complexes: a family on
a single generator is its value there. -/
theorem isIso_rowFiniteIndexGradedPieceEval (x : {x // ind x = p})
    (hx : ∀ y : {x // ind x = p}, y = x) : IsIso (rowFiniteIndexGradedPieceEval hM x) := by
  suffices ∀ n, IsIso ((rowFiniteIndexGradedPieceEval hM x).f n) from Hom.isIso_of_components _
  refine fun n ↦ (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun f g hfg ↦ ?_, fun α ↦ ?_⟩
  · have h := congrArg (fun z ↦ (shiftedModuleComplexXEquiv hM p n z : M)) hfg
    simp only [shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEval_f] at h
    refine (rowFiniteIndexGradedPieceComplexXEquiv hM p n).injective (Subtype.ext ?_)
    ext y
    rw [hx y]
    exact h
  · -- The family with value `α` at `x`, the only generator of index `p`.
    have hmem : Finsupp.single x (shiftedModuleComplexXEquiv hM p n α : M) ∈
        rowFiniteTotalGrading ℳ (fun x : {x // ind x = p} ↦ ind x) n :=
      (mem_rowFiniteTotalGrading_iff ℳ _).2 fun y ↦ by
        rw [hx y, Finsupp.single_eq_same, x.property]
        exact (shiftedModuleComplexXEquiv hM p n α).property
    refine ⟨(rowFiniteIndexGradedPieceComplexXEquiv hM p n).symm ⟨_, hmem⟩,
      (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext ?_)⟩
    simp

/-- When `x` is the only generator of index `p`, the evaluation at `x` is injective on the
cohomology of the complex of families on the generators of index `p`. -/
theorem injective_homologyMap_rowFiniteIndexGradedPieceEval (x : {x // ind x = p})
    (hx : ∀ y : {x // ind x = p}, y = x) (n : ℤ) :
    Function.Injective (homologyMap (rowFiniteIndexGradedPieceEval hM x) n).hom := by
  have := isIso_rowFiniteIndexGradedPieceEval hM x hx
  exact (asIso (homologyMap (rowFiniteIndexGradedPieceEval hM x) n)).toLinearEquiv.injective

end GradedPieceEval

namespace RowFiniteTwistingCocycle

variable (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (hM : IsDGRightModule hA ℳ dM)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0) {q : ℤ} (hq : ∀ x, ind x ≤ q + 1)
include hm

/-! ### Restriction to the generators of top index -/

include hq in
/-- **Restriction to the generators of top index.** When every generator has index at most
`q + 1`, restricting a vector of `P →₀ M` to the generators of index `q + 1` is a cochain map from
the twisted complex `ℳ ⊗ ⟨P⟩` to the complex of finite-support families of coefficients on those
generators: no twisting term ends at a generator of top index. It is the projection
`indexCochainComplexProj` of the last stage `F_{q+1}` of the index filtration, which is the whole
twisted complex, onto its graded piece. -/
noncomputable def topIndexRestriction :
    m.coefficientCochainComplex hM ⟶ rowFiniteIndexGradedPieceComplex ind hM (q + 1) :=
  haveI := m.isIso_indexCochainComplexι hM hm hq
  inv (m.indexCochainComplexι hM hm (q + 1)) ≫ m.indexCochainComplexProj hM hm (q + 1)

/-- On the last stage `F_{q+1}` of the index filtration, which is the whole twisted complex,
`topIndexRestriction` is the restriction `indexCochainComplexProj` onto the graded piece of index
`q + 1`. -/
@[reassoc (attr := simp)]
theorem indexCochainComplexι_comp_topIndexRestriction :
    m.indexCochainComplexι hM hm (q + 1) ≫ m.topIndexRestriction hM hm hq =
      m.indexCochainComplexProj hM hm (q + 1) := by
  have := m.isIso_indexCochainComplexι hM hm hq
  rw [topIndexRestriction, IsIso.hom_inv_id_assoc]

/-- In each degree, `topIndexRestriction` restricts a vector to the generators of top index. -/
@[simp]
theorem topIndexRestriction_f_apply (n : ℤ) (f : (m.coefficientCochainComplex hM).X n) :
    (rowFiniteIndexGradedPieceComplexXEquiv hM (q + 1) n
        (((m.topIndexRestriction hM hm hq).f n).hom f) : {x // ind x = q + 1} →₀ M) =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M).subtypeDomain (ind · = q + 1) := by
  have := m.isIso_indexCochainComplexι hM hm hq
  -- Write `f` as the image of a vector `g` of the last stage `F_{q+1}` of the index filtration.
  obtain ⟨g, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((m.indexCochainComplexι hM hm (q + 1)).f n)) f
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    indexCochainComplexι_comp_topIndexRestriction, indexCochainComplexProj_f_apply,
    indexCochainComplexι_apply]
  ext x
  rw [rowFiniteIndexProjection_apply, Finsupp.subtypeDomain_apply]

/-- **The kernel of the restriction to the generators of top index.** A cohomology class of the
twisted complex restricts to zero on the generators of top index `q + 1` exactly when it comes
from the subcomplex `F_q` spanned by the generators of index at most `q`. -/
theorem homologyMap_topIndexRestriction_eq_zero_iff {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (homologyMap (m.topIndexRestriction hM hm hq) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  have := m.isIso_indexCochainComplexι hM hm hq
  set ι := m.indexCochainComplexι hM hm (q + 1)
  set e := homologyMapIso (asIso ι) k
  -- Through the isomorphism `ι : F_{q+1} ⟶ ℳ ⊗ ⟨P⟩`, the restriction is the projection of
  -- `F_{q+1}` onto its graded piece, whose kernel on cohomology is the image of `H^k(F_q)` by the
  -- long exact sequence of `F_q ⟶ F_{q+1} ⟶ ⊕_{ind x = q + 1} ℳ`.
  have hE : LinearMap.range
        (homologyMap (m.indexCochainComplexMap hM hm (Int.le_add_one le_rfl)) k).hom =
      LinearMap.ker (homologyMap (m.indexCochainComplexProj hM hm (q + 1)) k).hom :=
    ((m.indexShortComplex_shortExact hM hm q).homology_exact₂ k).moduleCat_range_eq_ker
  have hr : m.topIndexRestriction hM hm hq = inv ι ≫ m.indexCochainComplexProj hM hm (q + 1) := by
    rw [IsIso.eq_inv_comp, indexCochainComplexι_comp_topIndexRestriction]
  set j := homologyMap (m.indexCochainComplexMap hM hm (Int.le_add_one le_rfl)) k
  have hinv : homologyMap (inv ι) k = e.inv := by simp [e]
  have hj : homologyMap (m.indexCochainComplexι hM hm q) k = j ≫ e.hom := by
    simp [e, ι, j, ← homologyMap_comp]
  rw [hr, homologyMap_comp, hinv, ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.mem_ker,
    ← hE, hj, ModuleCat.mem_range_comp_iso_hom]

/-! ### The top column of the index spectral sequence -/

/-- **The projection onto the top column of the index spectral sequence.** When every generator
has index at most `q + 1`, the cohomology of the twisted complex is the last piece of the
filtration of the abutment of the index spectral sequence, and this is its projection onto the
limit object `E∞` at `q`, the top column of the limit page. -/
noncomputable abbrev indexToTopColumnEInfty (k : ℤ) :
    (m.coefficientCochainComplex hM).homology k ⟶
      (CochainComplex.spectralObject (m.indexFiltrationFunctor hM hm)).EInfty q k :=
  CochainComplex.filtrationToTopColumnEInfty _ _ (m.indexSubobject_eq_top hM hm hq) k

/-- **Classes detected on the top column.** A cohomology class of the twisted complex vanishes on
the top column of the limit page of the index spectral sequence exactly when its restriction to
the generators of top index vanishes in cohomology. -/
theorem indexToTopColumnEInfty_eq_zero_iff {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (m.indexToTopColumnEInfty hM hm hq k).hom α = 0 ↔
      (homologyMap (m.topIndexRestriction hM hm hq) k).hom α = 0 := by
  rw [CochainComplex.filtrationToTopColumnEInfty_eq_zero_iff,
    homologyMap_topIndexRestriction_eq_zero_iff, m.indexSubobject_eq_mk hM hm q,
    Subobject.range_homologyMap_mk_arrow_hom]

/-- **The top column of the limit page embeds in the top column of the first page.** The
restriction to the generators of top index factors through the projection onto the top column of
the limit page of the index spectral sequence, by a monomorphism into the cohomology of the
complex of families on the generators of top index. -/
noncomputable def indexTopColumnEInftyToHomology (k : ℤ) :
    (CochainComplex.spectralObject (m.indexFiltrationFunctor hM hm)).EInfty q k ⟶
      (rowFiniteIndexGradedPieceComplex ind hM (q + 1)).homology k :=
  Abelian.epiDesc (m.indexToTopColumnEInfty hM hm hq k)
    (homologyMap (m.topIndexRestriction hM hm hq) k) <| by
      ext x
      have hx := congrArg (fun f ↦ f.hom x) (kernel.condition (m.indexToTopColumnEInfty hM hm hq k))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hx ⊢
      exact (m.indexToTopColumnEInfty_eq_zero_iff hM hm hq _).1 hx

/-- The projection onto the top column of the limit page, followed by its embedding in the
cohomology of the generators of top index, is the restriction to those generators. -/
@[reassoc (attr := simp)]
theorem indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology (k : ℤ) :
    m.indexToTopColumnEInfty hM hm hq k ≫ m.indexTopColumnEInftyToHomology hM hm hq k =
      homologyMap (m.topIndexRestriction hM hm hq) k :=
  Abelian.comp_epiDesc _ _ _

instance (k : ℤ) : Mono (m.indexTopColumnEInftyToHomology hM hm hq k) := by
  refine (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨α, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (m.indexToTopColumnEInfty hM hm hq k)) x
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology] at hx
  exact (m.indexToTopColumnEInfty_eq_zero_iff hM hm hq α).2 hx

/-! ### The component at a generator of top index -/

/-- **The component at a generator of top index.** When every generator has index at most
`q + 1`, evaluating a vector of `P →₀ M` at a generator `x` of index `q + 1` is a cochain map from
the twisted complex `ℳ ⊗ ⟨P⟩` to the complex of `ℳ` reindexed so that its degree-`n` term is
`ℳ (n + q + 1)` (`TauCeti.shiftedModuleComplex`): no twisting term ends at `x`. It is the
restriction to the generators of top index followed by the evaluation at `x`. -/
noncomputable def topComponent (x : {x // ind x = q + 1}) :
    m.coefficientCochainComplex hM ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hM (q + 1) :=
  m.topIndexRestriction hM hm hq ≫ rowFiniteIndexGradedPieceEval hM x

/-- In each degree, `topComponent` evaluates a vector at the generator. -/
@[simp]
theorem shiftedModuleComplexXEquiv_topComponent_f (x : {x // ind x = q + 1}) (n : ℤ)
    (f : (m.coefficientCochainComplex hM).X n) :
    (shiftedModuleComplexXEquiv hM (q + 1) n (((m.topComponent hM hm hq x).f n).hom f) : M) =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M) x := by
  rw [topComponent, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEval_f, topIndexRestriction_f_apply,
    Finsupp.subtypeDomain_apply]

include hq in
/-- The component of a cycle of the twisted complex at a generator of top index is a cycle of
`ℳ`. -/
theorem dM_coefficientCochainComplexXEquiv_apply_eq_zero (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    dM ((m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x) = 0 := by
  refine dM_apply_eq_zero_of_coefficientDifferential_eq_zero (m := m) hM hm (p := q + 1) ?_ ?_
    x.property
  · rw [rowFiniteIndexFiltration_eq_top ind hq]
    exact Submodule.mem_top
  · rw [← coefficientCochainComplexXEquiv_d, hf, map_zero, ZeroMemClass.coe_zero]

/-- **The kernel of the component at the only generator of top index.** If `x` is the only
generator of index `q + 1`, a cohomology class of the twisted complex has zero component at `x` in
cohomology exactly when it comes from the subcomplex `F_q` spanned by the generators of index at
most `q`. -/
theorem homologyMap_topComponent_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (homologyMap (m.topComponent hM hm hq x) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  rw [← m.homologyMap_topIndexRestriction_eq_zero_iff hM hm hq, topComponent, homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ (injective_homologyMap_rowFiniteIndexGradedPieceEval hM x hx k)]

/-- **The component at a generator of top index in cohomology**, `Hᵏ(ℳ ⊗ ⟨P⟩) → H^{k + q + 1}(ℳ)`:
the class of a cycle `f` goes to the class in `H(ℳ)` of its component `f x`
(`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology_homologyπ`). -/
noncomputable def topComponentCohomology (x : {x // ind x = q + 1}) (k : ℤ) :
    (m.coefficientCochainComplex hM).homology k →ₗ[R] hM.cohomologyGrading (k + (q + 1)) :=
  (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM (q + 1) k).toLinearMap ∘ₗ
    (homologyMap (m.topComponent hM hm hq x) k).hom

/-- `topComponentCohomology` sends the class of a cycle `f` to the class in `H(ℳ)` of its
component at the generator. -/
@[simp]
theorem topComponentCohomology_homologyπ (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    (m.topComponentCohomology hM hm hq x k (((m.coefficientCochainComplex hM).homologyπ k).hom
        ((m.coefficientCochainComplex hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) :
        hM.Cohomology) =
      Submodule.Quotient.mk ⟨(m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x,
        hM.mem_cycles.mpr
          (m.dM_coefficientCochainComplexXEquiv_apply_eq_zero hM hm hq x f hf)⟩ := by
  rw [topComponentCohomology, LinearMap.comp_apply, homologyMap_homologyπ_moduleCatCyclesMk,
    LinearEquiv.coe_toLinearMap, shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- `topComponentCohomology` vanishes on the class of a cycle `f` exactly when the component `f x`
is a boundary of `ℳ`. -/
theorem topComponentCohomology_homologyπ_eq_zero_iff (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    m.topComponentCohomology hM hm hq x k (((m.coefficientCochainComplex hM).homologyπ k).hom
        ((m.coefficientCochainComplex hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) = 0 ↔
      (m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x ∈ LinearMap.range dM := by
  rw [← Submodule.coe_eq_zero, topComponentCohomology_homologyπ, hM.quotientMk_eq_zero_iff,
    hM.mem_boundaries]

/-- **The chain characterization of the classes coming from the lower generators.** If `x` is the
only generator of index `q + 1`, a cohomology class of the twisted complex has zero component at
`x` in `H(ℳ)` exactly when it comes from the subcomplex `F_q` spanned by the generators of index
at most `q`. -/
theorem topComponentCohomology_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    m.topComponentCohomology hM hm hq x k α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  rw [topComponentCohomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, m.homologyMap_topComponent_eq_zero_iff hM hm hq x hx]

/-- **Classes detected on the top column, by their component at the top generator.** If `x` is the
only generator of index `q + 1`, a cohomology class of the twisted complex vanishes on the top
column of the limit page of the index spectral sequence exactly when its component at `x` vanishes
in `H(ℳ)`. -/
theorem indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero
    (x : {x // ind x = q + 1}) (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (m.indexToTopColumnEInfty hM hm hq k).hom α = 0 ↔
      m.topComponentCohomology hM hm hq x k α = 0 := by
  rw [indexToTopColumnEInfty_eq_zero_iff, homologyMap_topIndexRestriction_eq_zero_iff,
    m.topComponentCohomology_eq_zero_iff hM hm hq x hx]

end RowFiniteTwistingCocycle

end TauCeti
