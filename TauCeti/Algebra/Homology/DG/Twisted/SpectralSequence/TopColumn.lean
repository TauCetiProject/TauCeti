/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.SecondPageMap
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Splitting
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.TopColumn
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.Subobject

/-!
# The top column of the index spectral sequence of a twisted complex

Let `m` be a twisting cocycle on a finite set `P` of generators whose indices are all at most
`q + 1`. The twisted differential never raises the index, and every twisting term strictly lowers
it, so restricting a family `P → M` to the generators of the top index `q + 1` is a cochain map
from the twisted complex `ℳ ⊗ ⟨P⟩` to the twisted complex `ℳ ⊗ ⟨P_{q+1}⟩` of the zero cocycle on
those generators (`TauCeti.TwistingCocycle.topIndexRestriction`): on a cycle it reads off the
components at the generators of top index, each of which is a cycle of `ℳ`.

The restriction kills exactly the classes coming from the generators of index at most `q`
(`TauCeti.TwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`), which is also the kernel
of the projection of the cohomology onto the top column `E∞` of the index spectral sequence. So
a class has nonzero restriction to the generators of top index exactly when it is detected on the
top column of the limit page
(`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`), and the top column of the limit
page embeds into the cohomology of `ℳ ⊗ ⟨P_{q+1}⟩`, the top column of the first page
(`TauCeti.TwistingCocycle.indexTopColumnEInftyToHomology`).

Evaluating at a single generator `x` of top index is again a cochain map
(`TauCeti.TwistingCocycle.topComponent`), to the complex of `ℳ` reindexed by `q + 1`, and in
cohomology it sends the class of a cycle `f` to the class of `f x` in `H(ℳ)`
(`TauCeti.TwistingCocycle.topComponentCohomology`,
`TauCeti.TwistingCocycle.topComponentCohomology_homologyπ`). When `x` is the only generator of
top index, the restriction is this evaluation, so a class comes from the generators of index at
most `q` exactly when its component at `x` vanishes in `H(ℳ)`
(`TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff`), exactly when it vanishes on the top
column of the limit page
(`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`).
If `x` is the only generator, every class of `H(ℳ)` is the component of a class, that of a cycle
`z ⊗ x` (`TauCeti.TwistingCocycle.surjective_topComponentCohomology_of_forall_eq`).

Both maps are natural in the coefficients. A morphism `f : ℳ → 𝒩` of DG right modules acts on the
twisted complexes coefficientwise (`TauCeti.TwistingCocycle.twistedCochainComplexMap`), which
commutes with the restriction to the generators of top index
(`TauCeti.TwistingCocycle.topIndexRestriction_twistedCochainComplexMap`); so the component at `x`
of the image of a class is the image under `f` of its component at `x`, in `H(𝒩)`
(`TauCeti.TwistingCocycle.coe_topComponentCohomology_homologyMap_twistedCochainComplexMap`).

The component at `x` also survives the passage to a quotient complex. Let `T` be a set of
generators which the twisted differential never enters from outside, so that the generators of
`T` span the quotient complex `ℳ ⊗ ⟨T⟩` of the restriction of `m` to `T`
(`TauCeti.TwistingCocycle.restrict`, `TauCeti.ContinuationCocycle.toRestrict`). If `x` lies in
`T`, it is again a generator of top index of the restriction, and the projection onto the quotient
complex followed by the component at `x` is the component at `x`
(`TauCeti.TwistingCocycle.toRestrict_continuationHom_comp_topComponent`,
`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_toRestrict`). For a Morse function and
the generators at or above a level, the quotient complex models the superlevel set, a manifold
with boundary containing the maximum, and this says that the component at the maximum of the
whole manifold factors through the restriction to the superlevel set.

The component at a generator of top index is compatible with continuation maps. Let
`ν : m → m'` be a continuation cocycle with no entries strictly increasing the index, as every
continuation cocycle over an algebra concentrated in cohomological degrees `≤ 0` is
(`TauCeti.ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`), between twisting cocycles whose
generators have index at most `q + 1`. Then the components at the generators of top index of the
image of a class are the image of its components under the classical continuation map
`TauCeti.ContinuationCocycle.indexCohomologyHom`: at a generator `y` of top index, the sum over the
generators `x` of top index of the actions of the classes of the entries `ν x y` in `H⁰(A)` on the
components at `x` (`TauCeti.TwistingCocycle.continuationHom_comp_topComponent`,
`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom`). The entries from
generators of lower index raise the index and vanish. When a single generator `x` has a nonzero
entry into `y`, the component at `y` is the action of the class of `ν x y` on the component at `x`
(`TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne`). For
the DG Morse complexes of different choices of data, compared by the continuation maps of
Barraud–Damian–Humilière–Oancea's book, Chapter 6, this says how the component at the maximum
changes with the choices.

For the twisted complex of a Morse function with a unique maximum `x_max` of index `n`, the
evaluation is the projection onto the coefficient of `x_max`, which the reference uses to compute
the shriek map of the inclusion of a point. The results here supply the algebraic input to its
characterization of the classes living over the fundamental class of the base, by their component
at the maximum (Proposition 2.5 of the reference) and by the top column `E^∞_{n,*}` of the spectral
sequence (Proposition 2.6). This file involves no Morse function, shriek map or fundamental class,
and does not prove the identification of the restriction with the shriek map.

## Main definitions

* `TauCeti.TwistingCocycle.topIndexRestriction`: restriction to the generators of top index, a
  cochain map from the twisted complex.
* `TauCeti.TwistingCocycle.indexToTopColumnEInfty`: the projection of the cohomology of the twisted
  complex onto the top column of the limit page of the index spectral sequence.
* `TauCeti.TwistingCocycle.indexTopColumnEInftyToHomology`: the embedding of that top column into
  the cohomology of the generators of top index.
* `TauCeti.TwistingCocycle.topComponent`: evaluation at a generator of top index, a cochain map
  from the twisted complex.
* `TauCeti.TwistingCocycle.topComponentCohomology`: its map `Hᵏ(ℳ ⊗ ⟨P⟩) → H^{k + q + 1}(ℳ)` in
  cohomology.

## Main results

* `TauCeti.TwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`: a class restricts to zero
  on the generators of top index exactly when it comes from the generators of lower index.
* `TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`: a class is detected on the top
  column of the limit page exactly when its restriction to the generators of top index is nonzero.
* `TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff`: at the only generator of top
  index, a class has zero component exactly when it comes from the generators of lower index.
* `TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`: and
  exactly when it vanishes on the top column of the limit page.
* `TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_of_indexToTopColumnEInfty_eq_zero`: with
  several generators of top index, a class vanishing on the top column has zero component at each.
* `TauCeti.TwistingCocycle.surjective_topComponentCohomology_of_forall_eq`: on a single generator,
  every class of `H(ℳ)` is a component.
* `TauCeti.TwistingCocycle.topComponentCohomology_eq_zero_iff_of_forall_eq`: on a single generator,
  only the zero class has zero component.
* `TauCeti.TwistingCocycle.coe_topComponentCohomology_congr`: the component at a generator of top
  index does not depend on how the top index is written.
* `TauCeti.TwistingCocycle.topIndexRestriction_twistedCochainComplexMap`,
  `TauCeti.TwistingCocycle.coe_topComponentCohomology_homologyMap_twistedCochainComplexMap`: the
  restriction to the generators of top index and the component at one of them are natural in the
  coefficients.
* `TauCeti.TwistingCocycle.toRestrict_continuationHom_comp_topComponent`,
  `TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_toRestrict`: the component at a
  generator of top index factors through the projection onto the quotient complex of a set of
  generators containing it.
* `TauCeti.TwistingCocycle.continuationHom_comp_topComponent`,
  `TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom`: under a
  continuation map, the components at the generators of top index transform by the classical
  continuation map.
* `TauCeti.TwistingCocycle.topComponentCohomology_homologyMap_continuationHom_of_forall_ne`:
  the component at `y` when a single generator has a nonzero entry into `y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (continuation maps).
-/

public section

open CategoryTheory Limits MulOpposite HomologicalComplex

universe uR uA uM uP

namespace TauCeti.TwistingCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  {P : Type uP} {ind : P → ℤ}
  [Fintype P] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (m : TwistingCocycle 𝒜 d P ind) (hM : IsDGRightModule h ℳ dM) {q : ℤ}
  (hq : ∀ x, ind x ≤ q + 1)

/-! ### Restriction to the generators of top index -/

include hq in
/-- **Restriction to the generators of top index.** When every generator has index at most
`q + 1`, restricting a family `P → M` to the generators of index `q + 1` is a cochain map from the
twisted complex `ℳ ⊗ ⟨P⟩` to the twisted complex `ℳ ⊗ ⟨P_{q+1}⟩` of the zero cocycle on those
generators: no twisting term ends at a generator of top index. It is the projection
`twistedIndexCochainComplexProj` of the last stage `F_{q+1}` of the index filtration, which is the
whole twisted complex, onto its graded piece. -/
noncomputable def topIndexRestriction :
    m.twistedCochainComplex dM hM ⟶
      (0 : TwistingCocycle 𝒜 d {x // ind x = q + 1} fun x ↦ ind x).twistedCochainComplex dM hM :=
  haveI := m.isIso_twistedIndexCochainComplexι hM hq
  inv (m.twistedIndexCochainComplexι hM (q + 1)) ≫ m.twistedIndexCochainComplexProj dM hM (q + 1)

/-- On the last stage `F_{q+1}` of the index filtration, which is the whole twisted complex,
`topIndexRestriction` is the restriction `twistedIndexCochainComplexProj` onto the graded piece
of index `q + 1`. -/
@[reassoc (attr := simp)]
theorem twistedIndexCochainComplexι_comp_topIndexRestriction :
    m.twistedIndexCochainComplexι hM (q + 1) ≫ m.topIndexRestriction dM hM hq =
      m.twistedIndexCochainComplexProj dM hM (q + 1) := by
  have := m.isIso_twistedIndexCochainComplexι hM hq
  rw [topIndexRestriction, IsIso.hom_inv_id_assoc]

/-- In each degree, `topIndexRestriction` restricts a family to the generators of top index. -/
@[simp]
theorem topIndexRestriction_f_apply (n : ℤ) (f : (m.twistedCochainComplex dM hM).X n) :
    (twistedCochainComplexXEquiv (TwistingCocycle.mem_graded 0) (TwistingCocycle.twisting 0) hM n
        (((m.topIndexRestriction dM hM hq).f n).hom f) : {x // ind x = q + 1} → M) =
      LinearMap.funLeft R M Subtype.val
        (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f) := by
  have := m.isIso_twistedIndexCochainComplexι hM hq
  -- Write `f` as the image of a family `g` of the last stage `F_{q+1}` of the index filtration.
  obtain ⟨g, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((m.twistedIndexCochainComplexι hM (q + 1)).f n)) f
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    twistedIndexCochainComplexι_comp_topIndexRestriction, twistedIndexCochainComplexProj_f_apply,
    twistedIndexCochainComplexι_apply]

/-- **The kernel of the restriction to the generators of top index.** A cohomology class of the
twisted complex restricts to zero on the generators of top index `q + 1` exactly when it comes
from the subcomplex `F_q` spanned by the generators of index at most `q`. -/
theorem homologyMap_topIndexRestriction_eq_zero_iff {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (homologyMap (m.topIndexRestriction dM hM hq) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.twistedIndexCochainComplexι hM q) k).hom := by
  have := m.isIso_twistedIndexCochainComplexι hM hq
  set ι := m.twistedIndexCochainComplexι hM (q + 1)
  set e := homologyMapIso (asIso ι) k
  -- Through the isomorphism `ι : F_{q+1} ⟶ ℳ ⊗ ⟨P⟩`, the restriction is the projection of
  -- `F_{q+1}` onto its graded piece, whose kernel on cohomology is the image of `H^k(F_q)` by the
  -- long exact sequence of `F_q ⟶ F_{q+1} ⟶ ℳ ⊗ ⟨P_{q+1}⟩`.
  have hS := m.twistedIndexShortComplex_shortExact dM hM q
  rw [twistedIndexShortComplex_def] at hS
  have hr : m.topIndexRestriction dM hM hq =
      inv ι ≫ m.twistedIndexCochainComplexProj dM hM (q + 1) := by
    rw [IsIso.eq_inv_comp, twistedIndexCochainComplexι_comp_topIndexRestriction]
  set j := homologyMap (m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl)) k
  have hinv : homologyMap (inv ι) k = e.inv := by simp [e]
  have hj : homologyMap (m.twistedIndexCochainComplexι hM q) k = j ≫ e.hom := by
    simp [e, ι, j, ← homologyMap_comp]
  rw [hr, homologyMap_comp, hinv, ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.mem_ker,
    ← (hS.homology_exact₂ k).moduleCat_range_eq_ker, hj, ModuleCat.mem_range_comp_iso_hom]

/-! ### The top column of the index spectral sequence -/

/-- **The projection onto the top column of the index spectral sequence.** When every generator
has index at most `q + 1`, the cohomology of the twisted complex is the last piece of the
filtration of the abutment of the index spectral sequence, and this is its projection onto the
limit object `E∞` at `q`, the top column of the limit page. -/
noncomputable abbrev indexToTopColumnEInfty (k : ℤ) :
    (m.twistedCochainComplex dM hM).homology k ⟶
      (CochainComplex.spectralObject (CochainComplex.filtrationFunctor
        (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM))).EInfty q k :=
  CochainComplex.filtrationToTopColumnEInfty _ _ (m.twistedIndexSubobject_eq_top hM hq) k

/-- **Classes detected on the top column.** A cohomology class of the twisted complex vanishes on
the top column of the limit page of the index spectral sequence exactly when its restriction to
the generators of top index vanishes in cohomology. -/
theorem indexToTopColumnEInfty_eq_zero_iff {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (m.indexToTopColumnEInfty dM hM hq k).hom α = 0 ↔
      (homologyMap (m.topIndexRestriction dM hM hq) k).hom α = 0 := by
  rw [CochainComplex.filtrationToTopColumnEInfty_eq_zero_iff,
    homologyMap_topIndexRestriction_eq_zero_iff, m.twistedIndexSubobject_eq_mk hM q,
    Subobject.range_homologyMap_mk_arrow_hom]

/-- **The top column of the limit page embeds in the top column of the first page.** The
restriction to the generators of top index factors through the projection onto the top column of
the limit page of the index spectral sequence, by a monomorphism into the cohomology of the twisted
complex `ℳ ⊗ ⟨P_{q+1}⟩` of the generators of top index. -/
noncomputable def indexTopColumnEInftyToHomology (k : ℤ) :
    (CochainComplex.spectralObject (CochainComplex.filtrationFunctor
        (m.twistedIndexSubobject hM) (m.twistedIndexSubobject_mono hM))).EInfty q k ⟶
      ((0 : TwistingCocycle 𝒜 d {x // ind x = q + 1} fun x ↦ ind x).twistedCochainComplex dM
        hM).homology k :=
  Abelian.epiDesc (m.indexToTopColumnEInfty dM hM hq k)
    (homologyMap (m.topIndexRestriction dM hM hq) k) <| by
      ext x
      have hx := congrArg (fun f ↦ f.hom x) (kernel.condition (m.indexToTopColumnEInfty dM hM hq k))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hx ⊢
      exact (m.indexToTopColumnEInfty_eq_zero_iff dM hM hq _).1 hx

/-- The projection onto the top column of the limit page, followed by its embedding in the
cohomology of the generators of top index, is the restriction to those generators. -/
@[reassoc (attr := simp)]
theorem indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology (k : ℤ) :
    m.indexToTopColumnEInfty dM hM hq k ≫ m.indexTopColumnEInftyToHomology dM hM hq k =
      homologyMap (m.topIndexRestriction dM hM hq) k :=
  Abelian.comp_epiDesc _ _ _

instance (k : ℤ) : Mono (m.indexTopColumnEInftyToHomology dM hM hq k) := by
  refine (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨α, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (m.indexToTopColumnEInfty dM hM hq k)) x
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology] at hx
  exact (m.indexToTopColumnEInfty_eq_zero_iff dM hM hq α).2 hx

/-! ### The component at a generator of top index -/

/-- **The component at a generator of top index.** When every generator has index at most
`q + 1`, evaluating a family `P → M` at a generator `x` of index `q + 1` is a cochain map from the
twisted complex `ℳ ⊗ ⟨P⟩` to the complex of `ℳ` reindexed so that its degree-`n` term is
`ℳ (n + q + 1)` (`TauCeti.shiftedModuleComplex`): no twisting term ends at `x`. It is the
restriction to the generators of top index followed by the evaluation at `x`. -/
noncomputable def topComponent (x : {x // ind x = q + 1}) :
    m.twistedCochainComplex dM hM ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hM (q + 1) :=
  m.topIndexRestriction dM hM hq ≫ indexGradedPieceEval hM ind x

/-- In each degree, `topComponent` evaluates a family at the generator. -/
@[simp]
theorem shiftedModuleComplexXEquiv_topComponent_f (x : {x // ind x = q + 1}) (n : ℤ)
    (f : (m.twistedCochainComplex dM hM).X n) :
    (shiftedModuleComplexXEquiv hM (q + 1) n (((m.topComponent dM hM hq x).f n).hom f) : M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n f : P → M) x := by
  rw [topComponent, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftedModuleComplexXEquiv_indexGradedPieceEval_f]
  exact congrFun (m.topIndexRestriction_f_apply dM hM hq n f) x

include hq in
/-- The component of a cycle of the twisted complex at a generator of top index is a cycle of
`ℳ`. -/
theorem dM_twistedCochainComplexXEquiv_apply_eq_zero (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.twistedCochainComplex dM hM).X k)
    (hf : ((m.twistedCochainComplex dM hM).d k (k + 1)).hom f = 0) :
    dM ((twistedCochainComplexXEquiv m.mem_graded m.twisting hM k f : P → M) x) = 0 := by
  rw [← m.shiftedModuleComplexXEquiv_topComponent_f dM hM hq x k f,
    ← shiftedModuleComplexXEquiv_d_eq_zero_iff, HomologicalComplex.Hom.comm_apply, hf, map_zero]

/-- **The kernel of the component at the only generator of top index.** If `x` is the only
generator of index `q + 1`, a cohomology class of the twisted complex has zero component at `x` in
cohomology exactly when it comes from the subcomplex `F_q` spanned by the generators of index at
most `q`. -/
theorem homologyMap_topComponent_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (homologyMap (m.topComponent dM hM hq x) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.twistedIndexCochainComplexι hM q) k).hom := by
  rw [← m.homologyMap_topIndexRestriction_eq_zero_iff dM hM hq, topComponent, homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ (injective_homologyMap_indexGradedPieceEval hM ind x hx k)]

/-- **The component at a generator of top index in cohomology**, `Hᵏ(ℳ ⊗ ⟨P⟩) → H^{k + q + 1}(ℳ)`:
the class of a cycle `f` goes to the class in `H(ℳ)` of its component `f x`
(`TauCeti.TwistingCocycle.topComponentCohomology_homologyπ`). -/
noncomputable def topComponentCohomology (x : {x // ind x = q + 1}) (k : ℤ) :
    (m.twistedCochainComplex dM hM).homology k →ₗ[R] hM.cohomologyGrading (k + (q + 1)) :=
  (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM (q + 1) k).toLinearMap ∘ₗ
    (homologyMap (m.topComponent dM hM hq x) k).hom

/-- `topComponentCohomology` sends the class of a cycle `f` to the class in `H(ℳ)` of its
component at the generator. -/
@[simp]
theorem topComponentCohomology_homologyπ (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.twistedCochainComplex dM hM).X k)
    (hf : ((m.twistedCochainComplex dM hM).d k (k + 1)).hom f = 0) :
    (m.topComponentCohomology dM hM hq x k (((m.twistedCochainComplex dM hM).homologyπ k).hom
        ((m.twistedCochainComplex dM hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) :
        hM.Cohomology) =
      Submodule.Quotient.mk ⟨(twistedCochainComplexXEquiv m.mem_graded m.twisting hM k f : P → M) x,
        hM.mem_cycles.mpr (m.dM_twistedCochainComplexXEquiv_apply_eq_zero dM hM hq x f hf)⟩ := by
  rw [topComponentCohomology, LinearMap.comp_apply, homologyMap_homologyπ_moduleCatCyclesMk,
    LinearEquiv.coe_toLinearMap, shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- `topComponentCohomology` vanishes on the class of a cycle `f` exactly when the component `f x`
is a boundary of `ℳ`. -/
theorem topComponentCohomology_homologyπ_eq_zero_iff (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.twistedCochainComplex dM hM).X k)
    (hf : ((m.twistedCochainComplex dM hM).d k (k + 1)).hom f = 0) :
    m.topComponentCohomology dM hM hq x k (((m.twistedCochainComplex dM hM).homologyπ k).hom
        ((m.twistedCochainComplex dM hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) = 0 ↔
      (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k f : P → M) x ∈
        LinearMap.range dM := by
  rw [← Submodule.coe_eq_zero, topComponentCohomology_homologyπ, hM.quotientMk_eq_zero_iff,
    hM.mem_boundaries]

/-- **The chain characterization of the classes coming from the lower generators.** If `x` is the
only generator of index `q + 1`, a cohomology class of the twisted complex has zero component at
`x` in `H(ℳ)` exactly when it comes from the subcomplex `F_q` spanned by the generators of index
at most `q`. -/
theorem topComponentCohomology_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    m.topComponentCohomology dM hM hq x k α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.twistedIndexCochainComplexι hM q) k).hom := by
  rw [topComponentCohomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, m.homologyMap_topComponent_eq_zero_iff dM hM hq x hx]

/-- **A class vanishing on the top column has zero component at every generator of top index.**
This needs no uniqueness of the generator of top index: the component at `x` factors through the
restriction to all the generators of top index, which vanishes with the top column. -/
theorem topComponentCohomology_eq_zero_of_indexToTopColumnEInfty_eq_zero
    (x : {x // ind x = q + 1}) {k : ℤ} {α : (m.twistedCochainComplex dM hM).homology k}
    (hα : (m.indexToTopColumnEInfty dM hM hq k).hom α = 0) :
    m.topComponentCohomology dM hM hq x k α = 0 := by
  rw [indexToTopColumnEInfty_eq_zero_iff] at hα
  rw [topComponentCohomology, LinearMap.comp_apply, topComponent, homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, hα, map_zero, map_zero]

/-- **Classes detected on the top column, by their component at the top generator.** If `x` is the
only generator of index `q + 1`, a cohomology class of the twisted complex vanishes on the top
column of the limit page of the index spectral sequence exactly when its component at `x` vanishes
in `H(ℳ)`. -/
theorem indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero
    (x : {x // ind x = q + 1}) (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (m.indexToTopColumnEInfty dM hM hq k).hom α = 0 ↔
      m.topComponentCohomology dM hM hq x k α = 0 := by
  rw [indexToTopColumnEInfty_eq_zero_iff, homologyMap_topIndexRestriction_eq_zero_iff,
    m.topComponentCohomology_eq_zero_iff dM hM hq x hx]

/-- **On a single generator the component in cohomology is surjective.** If `x` is the only
generator, a cycle `z` of `ℳ` of degree `k + q + 1` gives the cycle `z ⊗ x` of degree `k` of the
twisted complex, since there is no twisting term, and its component at `x` is the class of `z`. -/
theorem surjective_topComponentCohomology_of_forall_eq (x : {x // ind x = q + 1})
    (hall : ∀ y : P, y = x) (k : ℤ) :
    Function.Surjective (m.topComponentCohomology dM hM hq x k) := by
  classical
  have : Subsingleton P := ⟨fun y y' ↦ (hall y).trans (hall y').symm⟩
  rintro ⟨u, hu⟩
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.1 hu
  -- The chain `z ⊗ x` of degree `k`.
  have hzx : Pi.single (x : P) (z : M) ∈ twistedTotalGrading ℳ ind k := by
    refine mem_twistedTotalGrading_iff.2 fun p ↦ ?_
    rw [hall p, Pi.single_eq_same, x.property]
    exact hz
  set f := (twistedCochainComplexXEquiv m.mem_graded m.twisting hM k).symm ⟨_, hzx⟩
  -- With a single generator there is no twisting term, so `z ⊗ x` is a cycle.
  have hf : ((m.twistedCochainComplex dM hM).d k (k + 1)).hom f = 0 := by
    refine (twistedCochainComplex_d_eq_zero_iff m.mem_graded m.twisting hM rfl f).2 ?_
    rw [LinearEquiv.apply_symm_apply, m.twistedDifferential_of_subsingleton]
    funext p
    rw [hall p]
    simpa using hM.mem_cycles.1 z.property
  refine ⟨_, Subtype.ext ((m.topComponentCohomology_homologyπ dM hM hq x f hf).trans ?_)⟩
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp [f]

/-- **On a single generator the component in cohomology is injective.** If `x` is the only
generator, there are no generators of lower index for a class with zero component to come from, so
a class vanishes exactly when its component at `x` does. -/
theorem topComponentCohomology_eq_zero_iff_of_forall_eq (x : {x // ind x = q + 1})
    (hall : ∀ y : P, y = x) {k : ℤ} (α : (m.twistedCochainComplex dM hM).homology k) :
    m.topComponentCohomology dM hM hq x k α = 0 ↔ α = 0 := by
  rw [m.topComponentCohomology_eq_zero_iff dM hM hq x fun y ↦ Subtype.ext (hall y)]
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun h ↦ h ▸ Submodule.zero_mem _⟩
  -- Every generator has index `q + 1`, so the stage `F_q` of the index filtration is zero, and so
  -- is its cohomology.
  have hZ : IsZero ((m.twistedIndexCochainComplex hM q).homology k) :=
    (homologyFunctor _ _ k).map_isZero
      ((m.isZero_twistedIndexFiltrationFunctor_obj _ hM (p := q) fun y ↦ by
        rw [hall y, x.property]; omega).of_iso (m.twistedIndexFiltrationFunctorObjIso _ hM _).symm)
  rw [← hβ]
  exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ β) (hZ.eq_of_src _ 0)

/-- The class in `H(ℳ)` of the component at a generator of top index does not depend on how the
top index `q + 1` is written: for `q = q'`, the components at the same generator agree. -/
theorem coe_topComponentCohomology_congr {q' : ℤ} (hqq' : q = q') (hq' : ∀ x, ind x ≤ q' + 1)
    (x : {x // ind x = q + 1}) (x' : {x // ind x = q' + 1}) (hx : x.val = x'.val) (k : ℤ)
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (m.topComponentCohomology dM hM hq x k α : hM.Cohomology) =
      m.topComponentCohomology dM hM hq' x' k α := by
  subst hqq'
  obtain rfl : x = x' := Subtype.ext hx
  rfl

/-! ### Naturality in the coefficients -/

section Coefficients

variable {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [SMulCommClass R Aᵐᵒᵖ N] {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩] (dN : N →ₗ[R] N)
  (hN : IsDGRightModule h 𝒩 dN)

/-- **Restriction to the generators of top index is natural in the coefficients**: it commutes
with the morphisms of twisted complexes induced by a morphism `f : ℳ → 𝒩` of DG right modules,
which act on the coefficients. -/
@[reassoc]
theorem topIndexRestriction_twistedCochainComplexMap (f : DGRightModuleHom hM hN) :
    m.topIndexRestriction dM hM hq ≫
        (0 : TwistingCocycle 𝒜 d {x // ind x = q + 1} fun x ↦ ind x).twistedCochainComplexMap
          hM hN f =
      m.twistedCochainComplexMap hM hN f ≫ m.topIndexRestriction dN hN hq :=
  TwistingCocycle.twistedCochainComplex_hom_ext hN _ fun n g ↦ by
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply, topIndexRestriction_f_apply]
    funext y
    simp only [Function.comp_apply, LinearMap.funLeft_apply]

/-- **The component at a generator of top index is natural in the coefficients**: for a morphism
`f : ℳ → 𝒩` of DG right modules, the component at `x` of the image of a class under the induced
morphism of twisted complexes is the image under `f` of its component at `x`, in `H(𝒩)`. -/
@[simp]
theorem coe_topComponentCohomology_homologyMap_twistedCochainComplexMap
    (f : DGRightModuleHom hM hN) (x : {x // ind x = q + 1}) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    (m.topComponentCohomology dN hN hq x k
        ((homologyMap (m.twistedCochainComplexMap hM hN f) k).hom α) : hN.Cohomology) =
      f.cohomologyMap (m.topComponentCohomology dM hM hq x k α) := by
  obtain ⟨z, hz, rfl⟩ :=
    (m.twistedCochainComplex dM hM).exists_homologyπ_moduleCatCyclesMk_eq (k + 1) (by simp) α
  rw [homologyMap_homologyπ_moduleCatCyclesMk, topComponentCohomology_homologyπ,
    topComponentCohomology_homologyπ, DGRightModuleHom.cohomologyMap_mk]
  congr 1
  ext
  simp [DGRightModuleHom.cyclesMap_apply_coe]

end Coefficients

/-! ### Quotient complexes containing the generator -/

section Restrict

variable [DecidableEq P] (T : Set P) [DecidablePred (· ∈ T)]
  (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0)

/-- **The component at a generator of top index factors through a quotient complex containing
it.** Let `T` be a set of generators which the twisted differential never enters from outside,
and `x ∈ T` a generator of top index `q + 1`. Projecting the twisted complex `ℳ ⊗ ⟨P⟩` onto the
quotient complex `ℳ ⊗ ⟨T⟩` of the restriction of `m` to `T`, then taking the component at `x`,
is the component at `x`. -/
@[reassoc (attr := simp)]
theorem toRestrict_continuationHom_comp_topComponent (x : {x // ind x = q + 1}) (hx : x.val ∈ T) :
    (ContinuationCocycle.toRestrict m h.map_one_eq_zero T hT).continuationHom hM ≫
        (m.restrict T (m.mul_eq_zero_of_forall_eq_zero' hT)).topComponent dM hM
          (fun y ↦ hq y) ⟨⟨x, hx⟩, x.property⟩ =
      m.topComponent dM hM hq x := by
  ext n g
  apply (shiftedModuleComplexXEquiv hM (q + 1) n).injective
  apply Subtype.ext
  simp

/-- **The component at a generator of top index factors through a quotient complex containing
it**, in cohomology: the component at `x ∈ T` of the image of a class in the cohomology of the
quotient complex `ℳ ⊗ ⟨T⟩` is the component at `x` of the class. -/
@[simp]
theorem topComponentCohomology_homologyMap_toRestrict (x : {x // ind x = q + 1}) (hx : x.val ∈ T)
    {k : ℤ} (α : (m.twistedCochainComplex dM hM).homology k) :
    (m.restrict T (m.mul_eq_zero_of_forall_eq_zero' hT)).topComponentCohomology dM hM
        (fun y ↦ hq y) ⟨⟨x, hx⟩, x.property⟩ k
        ((homologyMap ((ContinuationCocycle.toRestrict m h.map_one_eq_zero T hT).continuationHom
          hM) k).hom α) =
      m.topComponentCohomology dM hM hq x k α := by
  simp only [topComponentCohomology,
    ← toRestrict_continuationHom_comp_topComponent dM m hM hq T hT x hx, homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

end Restrict

/-! ### Continuation maps -/

section Continuation

variable {Q : Type uP} {indQ : Q → ℤ} [Fintype Q] {mQ : TwistingCocycle 𝒜 d Q indQ}
  (hqQ : ∀ y, indQ y ≤ q + 1) {ν : ContinuationCocycle m mQ}
  (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)

include hq in
/-- **The component at a generator of top index under a continuation map.** Let `ν : m → mQ` be
a continuation cocycle with no entries strictly increasing the index, between twisting cocycles
whose generators have index at most `q + 1`. Then the continuation map followed by the component
at a generator `y` of top index is the sum, over the generators `x` of top index of `m`, of the
component at `x` followed by the right action of the cycle `ν x y` of degree zero: the entries
from generators of lower index vanish. -/
theorem continuationHom_comp_topComponent (y : {y // indQ y = q + 1}) :
    ν.continuationHom hM ≫ mQ.topComponent dM hM hqQ y =
      ∑ x : {x // ind x = q + 1}, m.topComponent dM hM hq x ≫ shiftedModuleComplexMul hM
        (ν.ν_mem_zero_of_eq (x.property.trans y.property.symm))
        (ν.d_ν_eq_zero_of_eq hν (x.property.trans y.property.symm)) (q + 1) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦
    (shiftedModuleComplexXEquiv hM (q + 1) n).injective (Subtype.ext ?_))
  rw [HomologicalComplex.sum_f, ModuleCat.hom_sum, LinearMap.sum_apply, map_sum,
    Submodule.coe_sum]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftedModuleComplexXEquiv_topComponent_f, ContinuationCocycle.continuationHom_f_apply,
    continuationMap_apply, shiftedModuleComplexXEquiv_shiftedModuleComplexMul_f]
  -- Only the generators of top index contribute: below it, `ν x y` raises the index.
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ ind x = q + 1), add_eq_left]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hν x.val y.val ((lt_of_le_of_ne (hq x.val) x.property).trans_eq y.property.symm),
    MulOpposite.op_zero, zero_smul]

include hq in
/-- **The component at a generator of top index under a continuation map**, in cohomology: for a
continuation cocycle `ν` with no entries strictly increasing the index, the components at the
generators of top index of the image of a class are the image of its components under the
classical continuation map `TauCeti.ContinuationCocycle.indexCohomologyHom`, the matrix of the
actions on `H(ℳ)` of the classes of the entries `ν x y` in `H⁰(A)`. -/
theorem topComponentCohomology_homologyMap_continuationHom (y : {y // indQ y = q + 1}) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    mQ.topComponentCohomology dM hM hqQ y k ((homologyMap (ν.continuationHom hM) k).hom α) =
      ContinuationCocycle.indexCohomologyHom hM hν (k + (q + 1)) (q + 1)
        (fun x ↦ m.topComponentCohomology dM hM hq x k α) y := by
  have hc := congrArg (fun φ ↦ ModuleCat.Hom.hom (homologyMap φ k) α)
    (continuationHom_comp_topComponent dM m hM hq hqQ hν y)
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, homologyMap_sum,
    ModuleCat.hom_sum, LinearMap.sum_apply] at hc
  apply Subtype.ext
  rw [topComponentCohomology, LinearMap.comp_apply, hc, map_sum, Submodule.coe_sum,
    ContinuationCocycle.indexCohomologyHom_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearEquiv.coe_toLinearMap,
    shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMul,
    ContinuationCocycle.coe_indexCohomologyEntry_apply, ContinuationCocycle.indexClassicalClass_def]
  -- The two cycles `ν x y` differ only in the proof that they are cycles.
  rfl

include hq in
/-- **The component at a generator of top index under a continuation map, from a single
generator.** If `x` is the only generator of top index of `m` with a nonzero entry `ν x y`, the
component at `y` of the image of a class is the action on `H(ℳ)` of the class of `ν x y` in
`H⁰(A)` (`TauCeti.ContinuationCocycle.indexCohomologyEntry`) on the component of the class at
`x`. -/
theorem topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    (x : {x // ind x = q + 1}) (y : {y // indQ y = q + 1})
    (hx : ∀ x' : {x // ind x = q + 1}, x' ≠ x → ν.ν x' y = 0) {k : ℤ}
    (α : (m.twistedCochainComplex dM hM).homology k) :
    mQ.topComponentCohomology dM hM hqQ y k ((homologyMap (ν.continuationHom hM) k).hom α) =
      ContinuationCocycle.indexCohomologyEntry hM hν (k + (q + 1))
        (x.property.trans y.property.symm) (m.topComponentCohomology dM hM hq x k α) := by
  rw [topComponentCohomology_homologyMap_continuationHom dM m hM hq hqQ hν,
    ContinuationCocycle.indexCohomologyHom_apply, Finset.sum_eq_single x _ (by simp)]
  intro x' _ hne
  -- The class of the zero entry acts by zero.
  have h0 : ContinuationCocycle.indexClassicalClass h hν (x'.property.trans y.property.symm) =
      0 := by
    rw [ContinuationCocycle.indexClassicalClass_def, ← map_zero (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (hx x' hne))
  apply Subtype.ext
  rw [ContinuationCocycle.coe_indexCohomologyEntry_apply, h0, map_zero, MulOpposite.unop_zero,
    LinearMap.zero_apply, ZeroMemClass.coe_zero]

end Continuation

end TauCeti.TwistingCocycle
