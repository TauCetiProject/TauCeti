/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.FiniteConvergence
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Functor
public import TauCeti.AlgebraicTopology.DGLocalSystem.SecondPage
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.DGComplex
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification.DegreeZero
import TauCeti.Topology.Order.OrderClosed

/-!
# The spectral sequence of the DG Floer complex

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian with
finitely many contractible one-periodic orbits, all nondegenerate, and `J` a one-periodic family of
`ω`-tame almost complex structures. Let `S` be a twisting chain system on the compactified moduli
spaces of Floer trajectories between these orbits, graded by `ind`, and let `𝓕` be a DG local system
on a pointed space `(Y, y₀)` into which the loops of `M` are evaluated by a map `θ` sending every
orbit to `y₀`. The DG Floer complex `𝓕 ⊗ ⟨P⟩` (`TauCeti.SmoothTwoForm.dgFloerComplex`) is filtered
by the index of the orbits: the stage `F_p` consists of the families supported on the orbits of
index at most `p` (`TauCeti.SmoothTwoForm.dgFloerIndexFiltration`). This is the canonical filtration
of Barraud, Damian, Humilière and Oancea. This file constructs its spectral sequence
(`TauCeti.SmoothTwoForm.dgFloerSpectralSequence`), identifies the second page and proves
convergence, as in their Theorem 3.39, and proves invariance.

* *Second page.* It is the homology of the classical complexes of `S` with coefficients in the
  cohomology `H^k(𝓕)` (`TauCeti.SmoothTwoForm.dgFloerClassicalComplex`,
  `TauCeti.SmoothTwoForm.dgFloerSpectralSequenceSecondPageXIso`). If the index drops along Floer
  trajectories, the differential of these complexes is `(-1)^k` times a sum over the trajectories
  `u` between orbits of consecutive index, each acting by its coefficient in the `0`-chains of `S`
  and by the monodromy of `H^k(𝓕)` along the path of loops traced by `u`
  (`TauCeti.SmoothTwoForm.dgFloerClassicalComplex_d_apply`). If moreover the trajectories between
  orbits of consecutive index are isolated and `S` represents the fundamental classes of the moduli
  spaces modulo two, all the coefficients are `1`. In the source the orbits are graded by the
  Conley–Zehnder index and the loops are evaluated in the free loop space, `S` represents the
  fundamental classes, and the second page is Floer homology with coefficients in the homology of
  `𝓕`, `E²_{p,q} ≅ FH_p(H; H_q(𝓕))` in homological grading, where `H_q = H^{-q}`. Here `ind`, `θ`
  and `S` are arbitrary, and the identification of these complexes with the Floer complex of a local
  system on the free loop space is not made.
* *Convergence.* The sequence converges strongly to DG Floer homology, with no condition on `𝓕`,
  since there are finitely many orbits
  (`TauCeti.SmoothTwoForm.dgFloerSpectralSequencePageXIsoGraded`). In particular DG Floer homology
  vanishes in degree `n` if, for every `q`, the classical complex with coefficients in
  `H^{n+q}(𝓕)` has no homology in index `q`
  (`isZero_homology_dgFloerComplex_of_isZero_dgFloerClassicalComplex_homology`).
* *Invariance.* The sequence is a functor of `𝓕`, and a quasi-isomorphism of DG local systems
  induces an isomorphism (`TauCeti.SmoothTwoForm.isIso_dgFloerSpectralSequenceFunctor_map`). A
  homotopy between two chain systems induces an isomorphism of their spectral sequences on every
  page, compatible with composition of homotopies and natural in `𝓕`
  (`TauCeti.SmoothTwoForm.dgFloerSpectralSequenceIsoOfHomotopy`).

The pages are numbered as in Mathlib: the first page is page `2` and the second is page `3`. The
object at `(a, b)` of a page has total cohomological degree `a + b` and comes from the orbits of
index `b + 1`; on the second page it is `E²_{p,q}` for `p = b + 1` and `q = -(a + 2b + 1)`.

The existence of chain systems representing the fundamental classes is not proved here: as for the
DG Floer complex itself, the chain system is a parameter, and nothing about it is assumed beyond the
twisting equation except where stated.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `dgFloerIndexFiltration`: the index filtration of the DG Floer complex.
* `dgFloerSpectralSequence`, `dgFloerSpectralSequenceFunctor`: its spectral sequence, and the same
  as a functor of the coefficients.
* `dgFloerClassicalComplex`: the classical complex of `S` with coefficients in `H^k(𝓕)`.
* `dgFloerSpectralSequenceSecondPageXIso`: the second page is the homology of these complexes.
* `dgFloerSpectralSequencePageXIsoGraded`: strong convergence to DG Floer homology.
* `dgFloerSpectralSequenceIsoOfHomotopy`, `dgFloerSpectralSequenceFunctorIsoOfHomotopy`: the
  isomorphism of spectral sequences of a homotopy of chain systems, and its naturality in `𝓕`.

## Main results

* `mem_range_dgFloerIndexFiltration_arrow_f_iff`: the stages of the index filtration.
* `dgFloerIndexFiltration_eq_bot`, `dgFloerIndexFiltration_eq_top`: the index filtration is finite.
* `dgFloerClassicalComplex_d_apply`, `dgFloerClassicalComplex_d_apply_of_forall_zeroEquiv_eq_one`:
  if the index drops along Floer trajectories, the differential of the classical complex with
  coefficients in `H^k(𝓕)` counts Floer trajectories with monodromy.
* `isZero_homology_dgFloerComplex_of_isZero_dgFloerClassicalComplex_homology`: vanishing of DG
  Floer homology where the second page vanishes.
* `isIso_dgFloerSpectralSequenceFunctor_map`: invariance under quasi-isomorphisms of DG local
  systems.
* `dgFloerSpectralSequenceFunctorIsoOfHomotopy_refl`,
  `dgFloerSpectralSequenceFunctorIsoOfHomotopy_trans`: the natural isomorphisms of the zero homotopy
  and of a composite of homotopies.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definitions 3.12 and 3.38, Theorem 3.39.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

noncomputable section

open CategoryTheory Function Limits Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

universe u uM

variable {E G : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ι : Type*} {c : ι → ℝ}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
  (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
  (hdense : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))
  [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ}

/-! ### The index filtration and its spectral sequence -/

section SpectralSequence

variable {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  {R : Type*} [CommRing R]
  (S : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)
  (𝓕 : DGLocalSystem.{uM} Y y₀ R)

/-- **The index filtration of the DG Floer complex** (the canonical filtration of the source): the
subcomplex `F_p` of `𝓕 ⊗ ⟨P⟩` of the families supported on the orbits of index at most `p`. Its
body is exposed because the statement of `dgFloerSpectralSequencePageXIsoGraded_eq` identifies the
pages of `dgFloerSpectralSequence` with those of the spectral sequence of this filtration. To
rewrite a stage, use `dgFloerIndexFiltration_def`. -/
@[expose] def dgFloerIndexFiltration (p : ℤ) :
    Subobject (dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedIndexSubobject 𝓕.isDGRightModule p

/-- The index filtration of the DG Floer complex is the index filtration of the twisted complex of
its Barraud–Cornea cocycle. -/
theorem dgFloerIndexFiltration_def (p : ℤ) :
    dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 p =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).twistedIndexSubobject 𝓕.isDGRightModule p :=
  (rfl)

/-- The index filtration of the DG Floer complex is increasing. -/
theorem dgFloerIndexFiltration_mono :
    Monotone (dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedIndexSubobject_mono 𝓕.isDGRightModule

/-- The stage `F_a` of the index filtration of the DG Floer complex vanishes if every orbit has
index greater than `a`. -/
theorem dgFloerIndexFiltration_eq_bot {a : ℤ} (ha : ∀ x, a < ind x) :
    dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 a = ⊥ :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedIndexSubobject_eq_bot 𝓕.isDGRightModule ha

/-- The stage `F_b` of the index filtration is the whole DG Floer complex if every orbit has index
at most `b`. -/
theorem dgFloerIndexFiltration_eq_top {b : ℤ} (hb : ∀ x, ind x ≤ b) :
    dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 b = ⊤ :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).twistedIndexSubobject_eq_top 𝓕.isDGRightModule hb

/-- A family of coefficients lies in the stage `F_p` of the index filtration of the DG Floer complex
exactly when it vanishes at every orbit of index greater than `p`. -/
theorem mem_range_dgFloerIndexFiltration_arrow_f_iff (p n : ℤ)
    (a : (dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).X n) :
    a ∈ LinearMap.range ((dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      S 𝓕 p).arrow.f n).hom ↔
      ∀ y, p < ind y → (twistedCochainComplexXEquiv
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).mem_graded
        (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).twisting
        𝓕.isDGRightModule n a).val y = 0 :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).mem_range_twistedIndexSubobject_arrow_f_iff 𝓕.isDGRightModule p n a

/-- **The spectral sequence of the DG Floer complex**: the spectral sequence of its index
filtration. In Mathlib's numbering its first page is page `2` and its second page is page `3`. Its
body is exposed so that the generic results on the index spectral sequence apply to it. -/
@[expose] def dgFloerSpectralSequence : CohomologicalSpectralSequence (ModuleCat R) 2 :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).indexSpectralSequence 𝓕.differential 𝓕.isDGRightModule

/-- The spectral sequence of the DG Floer complex is the spectral sequence of its index
filtration. -/
theorem dgFloerSpectralSequence_def :
    dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 =
      CochainComplex.spectralSequence (CochainComplex.filtrationFunctor
        (dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕)
        (dgFloerIndexFiltration_mono hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕)) :=
  (rfl)

/-- **Strong convergence of the spectral sequence of the DG Floer complex.** If the orbits have
index in `(a, b]`, which holds for some `a` and `b` since there are finitely many of them, then on
every page `r ≥ 2` with `q - r + 2 ≤ a` and `b ≤ q + r - 1` the object at `(p, q)` is the graded
piece `F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtration of DG Floer homology by the images of the
homology of the stages of the index filtration. There is no condition on `𝓕`. -/
def dgFloerSpectralSequencePageXIsoGraded {a b : ℤ} (ha : ∀ x, a < ind x) (hb : ∀ x, ind x ≤ b)
    (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a) (hrb : b ≤ pq.2 + r - 1) :
    ((dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).page r).X pq ≅
      cokernel ((CochainComplex.spectralObject (CochainComplex.filtrationFunctor
        (dgFloerIndexFiltration hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕)
        (dgFloerIndexFiltration_mono hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          S 𝓕))).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :=
  CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite _
    (dgFloerIndexFiltration_mono hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕)
    (dgFloerIndexFiltration_eq_bot hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 ha)
    (dgFloerIndexFiltration_eq_top hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 hb)
    r hr pq hra hrb

/-- The convergence isomorphism of the DG Floer complex is the strong convergence isomorphism of its
index filtration, which is finite. -/
theorem dgFloerSpectralSequencePageXIsoGraded_eq {a b : ℤ} (ha : ∀ x, a < ind x)
    (hb : ∀ x, ind x ≤ b) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 - r + 2 ≤ a)
    (hrb : b ≤ pq.2 + r - 1) :
    dgFloerSpectralSequencePageXIsoGraded hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕
        ha hb r hr pq hra hrb =
      CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite _
        (dgFloerIndexFiltration_mono hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕)
        (dgFloerIndexFiltration_eq_bot hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 ha)
        (dgFloerIndexFiltration_eq_top hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 hb)
        r hr pq hra hrb :=
  (rfl)

/-! ### The second page -/

/-- **The classical complex of `S` with coefficients in `H^k(𝓕)`**: in degree `q`, the families
indexed by the orbits of index `q` with values in the cohomology `H^k(𝓕)`, with differential
`(-1)^k` times the matrix of the actions of the classes of the entries of the Barraud–Cornea cocycle
of `S` between orbits of consecutive index. If the index drops along Floer trajectories, the
differential is `(-1)^k` times a sum over Floer trajectories, weighted by their coefficients in the
`0`-chains of `S`, with monodromy (`TauCeti.SmoothTwoForm.dgFloerClassicalComplex_d_apply`). No
comparison with the Floer complex of a local system is made here. The body is exposed so that the
terms of the complex are the modules of families. -/
@[expose] def dgFloerClassicalComplex (k : ℤ) : ChainComplex (ModuleCat R) ℤ :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).indexCohomologyComplex 𝓕.isDGRightModule k

/-- The classical complex of `S` with coefficients in `H^k(𝓕)` is the classical complex of the
Barraud–Cornea cocycle. -/
theorem dgFloerClassicalComplex_def (k : ℤ) :
    dgFloerClassicalComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 k =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).indexCohomologyComplex 𝓕.isDGRightModule k :=
  (rfl)

/-- **The second page of the spectral sequence of the DG Floer complex**: the object at `(a, b)` of
the second page (page `3` in Mathlib's numbering) is the homology in index `b + 1` of the classical
complex of `S` with coefficients in `H^{a + 2b + 1}(𝓕)`. In homological grading this is `E²_{p,q}`
for `p = b + 1` and `q = -(a + 2b + 1)`. The source identifies it with `FH_p(H; H_q(𝓕))` for its own
grading of the orbits, evaluation of the loops and representing chain system; that comparison is not
made here, where `ind`, `θ` and `S` are arbitrary. -/
def dgFloerSpectralSequenceSecondPageXIso
    [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
    (a b : ℤ) :
    ((dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).page 3).X
        (a, b) ≅
      (dgFloerClassicalComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕
        (a + 2 * b + 1)).homology (b + 1) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).indexSpectralSequenceSecondPageXIsoCohomology 𝓕.isDGRightModule a b

/-- The second-page isomorphism of the DG Floer complex is that of the index spectral sequence of
its Barraud–Cornea cocycle. -/
theorem dgFloerSpectralSequenceSecondPageXIso_eq
    [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
    (a b : ℤ) :
    dgFloerSpectralSequenceSecondPageXIso hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕
        a b =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).indexSpectralSequenceSecondPageXIsoCohomology 𝓕.isDGRightModule a b :=
  (rfl)

/-- **DG Floer homology vanishes where the second page does.** If, for every `q`, the classical
complex of `S` with coefficients in `H^{n+q}(𝓕)` has no homology in index `q`, then the DG Floer
complex has no cohomology in degree `n`. -/
theorem isZero_homology_dgFloerComplex_of_isZero_dgFloerClassicalComplex_homology {n : ℤ}
    (hn : ∀ q, IsZero ((dgFloerClassicalComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      S 𝓕 (n + q)).homology q)) :
    IsZero ((dgFloerComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕).homology n) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).isZero_homology_of_isZero_indexCohomologyComplex_homology 𝓕.isDGRightModule hn

/-! ### Functoriality in the coefficients -/

/-- **The spectral sequence of the DG Floer complex as a functor of the coefficients**: a DG local
system `𝓕` on `(Y, y₀)` goes to the spectral sequence of `𝓕 ⊗ ⟨P⟩`, and a morphism of DG local
systems acts on the coefficient of every orbit, which preserves the index filtration. -/
@[expose] def dgFloerSpectralSequenceFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CohomologicalSpectralSequence (ModuleCat R) 2 :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).indexSpectralSequenceFunctor (loopChain_isDGAlgebra Y y₀ R)

/-- The functor sends a DG local system to the spectral sequence of its DG Floer complex. -/
@[simp]
theorem dgFloerSpectralSequenceFunctor_obj :
    (dgFloerSpectralSequenceFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).obj 𝓕 =
      dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 :=
  (rfl)

variable {𝓕} in
/-- A morphism of DG local systems acts through the morphism of index spectral sequences of the
Barraud–Cornea cocycle. -/
@[simp]
theorem dgFloerSpectralSequenceFunctor_map {𝓖 : DGLocalSystem.{uM} Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    (dgFloerSpectralSequenceFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S).map φ =
      (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        S).indexSpectralSequenceCoefficientMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ :=
  (rfl)

variable {𝓕} in
/-- **The spectral sequence of the DG Floer complex is invariant under quasi-isomorphisms of DG
local systems**: a quasi-isomorphism `𝓕 → 𝓖` induces an isomorphism of spectral sequences, from the
first page on. -/
theorem isIso_dgFloerSpectralSequenceFunctor_map {𝓖 : DGLocalSystem.{uM} Y y₀ R} {φ : 𝓕 ⟶ 𝓖}
    (hφ : DGRightModuleCat.IsQuasiIso φ) :
    IsIso ((dgFloerSpectralSequenceFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      S).map φ) :=
  (floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    S).isIso_indexSpectralSequenceFunctor_map hφ

end SpectralSequence

/-! ### The differential of the classical complex as a count of trajectories -/

section Trajectories

variable {Y : Type u} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  {R : Type u} [CommRing R]
  (S : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R)
  (𝓕 : DGLocalSystem.{uM} Y y₀ R)
  (hind : ∀ ⦃x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄,
    x ≠ y → (floerTrajectorySpace ω H J x y).Nonempty → ind y < ind x)

include hind in
/-- **The differential of the classical complex with coefficients in `H^k(𝓕)` counts Floer
trajectories with monodromy.** Let the index drop along every Floer trajectory between different
orbits, as it does for regular data. Then the component at an orbit `y` of index `q` of the
differential of a family `b` is

`(-1)^k ∑ₓ ∑ᵤ r_u • ρ([θ ∘ u]⁻¹) (b x)`,

over the orbits `x` of index `q + 1` and the Floer trajectories `u` from `x` to `y` up to
translation. Here `r_u` is the coefficient of `u` in the `0`-chain of `S`, `[θ ∘ u]` is the class in
`π₁(Y, y₀)` of the image under `θ` of the path of loops traced by `u`, and `ρ` is the representation
of `π₁(Y, y₀)` on `H^k(𝓕)`. -/
theorem dgFloerClassicalComplex_d_apply (k q : ℤ)
    (b : {x // ind x = q + 1} → 𝓕.isDGRightModule.cohomologyGrading k) (y : {y // ind y = q}) :
    (((dgFloerClassicalComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 k).d
        (q + 1) q).hom b : {y // ind y = q} → 𝓕.isDGRightModule.cohomologyGrading k) y =
      k.negOnePow • ∑ x : {x // ind x = q + 1}, ∑ᶠ v : FloerModuliSpace ω H J x.val y.val,
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x.val y.val 0)
            (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c
              (Subtype.coe_ne_coe.2 (ne_of_apply_ne ind (by simp [x.property, y.property]))) v) •
          𝓕.isDGRightModule.cohomologyGradingRepresentation k
            (MooreLoopSpace.fundamentalGroupHom y₀
              (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x.val y.val
                (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c
                  (Subtype.coe_ne_coe.2 (ne_of_apply_ne ind (by simp [x.property, y.property])))
                  v)))⁻¹ (b x) := by
  let m := floerBarraudCorneaCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S
  -- The goal is checked against `m.indexCohomologyComplex_d_hom_apply` by unfolding the exposed
  -- `dgFloerClassicalComplex` and the terms `X` of the complex, which are the modules of families.
  -- A `rw [dgFloerClassicalComplex_def]` is rejected: the statement types `b` as a family, not as
  -- an element of the term `X (q + 1)` of the complex, so the rewrite motive is not type-correct.
  refine ((congrFun (m.indexCohomologyComplex_d_hom_apply 𝓕.isDGRightModule k q b) y).trans
    (m.indexCohomologyD_apply_eq_smul_sum 𝓕.isDGRightModule k q b y)).trans ?_
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  have hm : (m.map (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m x.val y.val =
      loopChainToGroupAlgebra Y y₀ R (m.m x.val y.val) := by
    rw [TwistingCocycle.map_m, loopChainToGroupAlgebraDGAlgHom_apply]
  rw [hm, loopChainToGroupAlgebra_floerBarraudCorneaCocycle_m, MonoidAlgebra.coeff_finsuppSum,
    map_finsuppSum, zeroEquiv_sum_eq_finsum hω hωe hH hHper hJ hJper hJt hJ₀ hind
      (fun hlt ↦ exists_mem_Ioo_of_Ioo_subset_closure_range (c := c) hlt (hdense x.val y.val))
      (Subtype.coe_ne_coe.2 (ne_of_apply_ne ind (by simp [x.property, y.property])))
      (by rw [x.property, y.property]) _ _ fun _ ↦ by simp]
  refine finsum_congr fun v ↦ ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

include hind in
/-- **The differential with unit coefficients.** If moreover the chains of `S` give the coefficient
`1` to every trajectory ending at the orbit `y` of index `q` from an orbit of index `q + 1`, as
representing chain systems do over a ring whose only unit is `1`, such as `ZMod 2`, when the
trajectories are isolated
(`TauCeti.SmoothTwoForm.zeroEquiv_chain_apply_eq_one_of_isRepresenting_floerBrokenTrajectorySpace`),
then the component at `y` of the differential of the classical complex with coefficients in
`H^k(𝓕)` is `(-1)^k` times the sum, over these trajectories, of the monodromies of their paths of
loops. -/
theorem dgFloerClassicalComplex_d_apply_of_forall_zeroEquiv_eq_one
    (k q : ℤ) (b : {x // ind x = q + 1} → 𝓕.isDGRightModule.cohomologyGrading k)
    (y : {y // ind y = q})
    (hS : ∀ x, ind x = q + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x y.val 0) w = 1) :
    (((dgFloerClassicalComplex hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 k).d
        (q + 1) q).hom b : {y // ind y = q} → 𝓕.isDGRightModule.cohomologyGrading k) y =
      k.negOnePow • ∑ x : {x // ind x = q + 1}, ∑ᶠ v : FloerModuliSpace ω H J x.val y.val,
        𝓕.isDGRightModule.cohomologyGradingRepresentation k
          (MooreLoopSpace.fundamentalGroupHom y₀
            (floerLoopEvaluation hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ x.val y.val
              (floerModuliSpaceRecord hω hωe hH hHper hJ hJper hJt hJ₀ c
                (Subtype.coe_ne_coe.2 (ne_of_apply_ne ind (by simp [x.property, y.property])))
                v)))⁻¹ (b x) := by
  rw [dgFloerClassicalComplex_d_apply hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 hind k q
      b y]
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ finsum_congr fun v ↦ ?_)
  rw [hS x.val x.property]
  exact one_smul R _

end Trajectories

/-! ### Homotopic chain systems -/

section Homotopy

variable [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
  {Y : Type*} [TopologicalSpace Y] {θ : C(C(AddCircle (1 : ℝ), M), Y)} {y₀ : Y}
  (hθ : ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    θ (orbitCircleLoop x) = y₀)
  {R : Type*} [CommRing R]
  {S S' S'' : TwistingChainSystem ind
    (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc) R}

/-- **Homotopic chain systems give isomorphic spectral sequences**: the isomorphism, on every page,
of the spectral sequences of the DG Floer complexes of `S` and `S'` induced by a homotopy `T` from
`S` to `S'`. The continuation isomorphism `TauCeti.SmoothTwoForm.dgFloerComplexIsoOfHomotopy` and
its inverse both preserve the index filtration, because the chains on Moore loops live in
cohomological degrees `≤ 0`. -/
def dgFloerSpectralSequenceIsoOfHomotopy (T : S.Homotopy S') (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S 𝓕 ≅
        dgFloerSpectralSequence hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S' 𝓕 :=
  (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    T).indexSpectralSequenceIsoOfIsUnit
    (fun _ hn ↦ cubicalChainGrading_eq_bot _ _ hn)
    (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T) 𝓕.isDGRightModule

/-- The isomorphism of spectral sequences of a homotopy is the morphism of index spectral sequences
of its continuation cocycle. -/
@[simp]
theorem dgFloerSpectralSequenceIsoOfHomotopy_hom (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).hom
      =
      (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T).indexSpectralSequenceMap 𝓕.isDGRightModule
        fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _
          fun _ hn ↦ cubicalChainGrading_eq_bot _ _ hn :=
  ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_hom ..

/-- The inverse of the isomorphism of spectral sequences of a homotopy is the morphism of index
spectral sequences of the inverse matrix of its continuation cocycle. -/
@[simp]
theorem dgFloerSpectralSequenceIsoOfHomotopy_inv (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕).inv
      =
      ((floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T).inverse (loopChain_isDGAlgebra Y y₀ R)
        ↑(isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
          hdense hθ T).unit⁻¹
        (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
          hθ T).mul_val_inv
        (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
          hθ T).val_inv_mul).indexSpectralSequenceMap 𝓕.isDGRightModule
        fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _
          fun _ hn ↦ cubicalChainGrading_eq_bot _ _ hn :=
  ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_inv ..

/-- The isomorphism of spectral sequences of the zero homotopy is the identity. -/
@[simp]
theorem dgFloerSpectralSequenceIsoOfHomotopy_refl (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (TwistingChainSystem.Homotopy.refl S) 𝓕 =
      Iso.refl _ := by
  simp only [dgFloerSpectralSequenceIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_refl _ _ _

/-- **The isomorphisms of spectral sequences compose**: the isomorphism of a composite of homotopies
of chain systems is the composite of their isomorphisms. -/
@[simp]
theorem dgFloerSpectralSequenceIsoOfHomotopy_trans (T : S.Homotopy S') (T' : S'.Homotopy S'')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        (T.trans T'
          (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)) 𝓕 =
      dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕 ≪≫
        dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          T' 𝓕 := by
  simp only [dgFloerSpectralSequenceIsoOfHomotopy, floerBarraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.indexSpectralSequenceIsoOfIsUnit_comp ..

/-- **The isomorphisms of spectral sequences of a homotopy of chain systems are natural in the
coefficients**: they form a natural isomorphism between the functors of `S` and `S'`. -/
def dgFloerSpectralSequenceFunctorIsoOfHomotopy (T : S.Homotopy S') :
    dgFloerSpectralSequenceFunctor.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S ≅
        dgFloerSpectralSequenceFunctor hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ S' :=
  (floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
    T).indexSpectralSequenceNatIsoOfIsUnit
    (loopChain_isDGAlgebra Y y₀ R) (fun _ hn ↦ cubicalChainGrading_eq_bot _ _ hn)
    (isUnit_floerBarraudCorneaContinuationCocycle hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T)

/-- At a DG local system `𝓕`, the natural isomorphism of a homotopy is the isomorphism of spectral
sequences with coefficients in `𝓕`. -/
@[simp]
theorem dgFloerSpectralSequenceFunctorIsoOfHomotopy_app (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerSpectralSequenceFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).app 𝓕 =
      dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ T 𝓕 :=
  ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit_app ..

/-- At a DG local system `𝓕`, the natural isomorphism of a homotopy is the morphism of spectral
sequences with coefficients in `𝓕`. -/
@[simp]
theorem dgFloerSpectralSequenceFunctorIsoOfHomotopy_hom_app (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerSpectralSequenceFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).hom.app 𝓕 =
      (dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T 𝓕).hom :=
  congrArg Iso.hom (dgFloerSpectralSequenceFunctorIsoOfHomotopy_app hω hωe hH hHper hJ hJper hJt hJ₀
    hc hnd hdense hθ T 𝓕)

/-- At a DG local system `𝓕`, the inverse of the natural isomorphism of a homotopy is the inverse of
the isomorphism of spectral sequences with coefficients in `𝓕`. -/
@[simp]
theorem dgFloerSpectralSequenceFunctorIsoOfHomotopy_inv_app (T : S.Homotopy S')
    (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (dgFloerSpectralSequenceFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
      T).inv.app 𝓕 =
      (dgFloerSpectralSequenceIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
        T 𝓕).inv :=
  congrArg Iso.inv (dgFloerSpectralSequenceFunctorIsoOfHomotopy_app hω hωe hH hHper hJ hJper hJt hJ₀
    hc hnd hdense hθ T 𝓕)

variable (S) in
/-- The natural isomorphism of spectral sequences of the zero homotopy is the identity. -/
@[simp]
theorem dgFloerSpectralSequenceFunctorIsoOfHomotopy_refl :
    dgFloerSpectralSequenceFunctorIsoOfHomotopy.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
        hθ (TwistingChainSystem.Homotopy.refl S) =
      Iso.refl _ := by
  simp only [dgFloerSpectralSequenceFunctorIsoOfHomotopy,
    floerBarraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit_refl _ _

/-- **The natural isomorphisms of spectral sequences compose**: the natural isomorphism of a
composite of homotopies of chain systems is the composite of their natural isomorphisms. -/
@[simp]
theorem dgFloerSpectralSequenceFunctorIsoOfHomotopy_trans (T : S.Homotopy S')
    (T' : S'.Homotopy S'') :
    dgFloerSpectralSequenceFunctorIsoOfHomotopy.{uM} hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
        hθ (T.trans T'
          (floerBrokenTrajectorySpaceOrbitComp_assoc hω hωe hH hHper hJ hJper hJt hJ₀ hc)) =
      dgFloerSpectralSequenceFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense hθ
          T ≪≫
        dgFloerSpectralSequenceFunctorIsoOfHomotopy hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense
          hθ T' := by
  simp only [dgFloerSpectralSequenceFunctorIsoOfHomotopy,
    floerBarraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.indexSpectralSequenceNatIsoOfIsUnit_comp ..

end Homotopy

end TauCeti.SmoothTwoForm
