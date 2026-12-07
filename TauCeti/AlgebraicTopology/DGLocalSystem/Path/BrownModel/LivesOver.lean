/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.TopCell
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.TopColumn
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell

/-!
# Classes living over the fundamental class, read on Brown's twisted complex

Let `C ⊆ B` be a CW complex whose `n`-skeleton is all of `B` and which has a single `n`-cell `j`,
as for a closed connected `n`-manifold with a suitable CW structure, and let `p : E → B` be a map
with Moore-path replacement `E' → B` and fibre `F'_b` over the base point. Brown's model `M` of the
chains on the Moore paths from `b` (`TauCeti.brownModel`) gives the fibration comparison

`Ψ : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,

a quasi-isomorphism from the twisted complex with coefficients in the chains on the fibre to the
cubical chains of `E'`. This file identifies, on a cycle `u` of the twisted complex, the classes of
the total space living over the fundamental class of the base
(`TauCeti.LivesOverFundamentalClass`, localization at the fibre over the centre of the top cell):
the class of `Ψ u` lives over the fundamental class exactly when the component of `u` at the top
cell is not a boundary of `C_*(F'_b)`
(`TauCeti.livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel`). For a Hurewicz
fibration `p` the inclusion `E → E'` is a fibre homotopy equivalence over `B`, which preserves and
reflects living over the fundamental class, so the same criterion holds for the classes of `E`
itself (`TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`). This is the chain
characterization of Barraud, Damian, Humilière and Oancea (Proposition 2.5) for the DG local system
of chains on the fibre (their Example 2.4), over an arbitrary commutative ring.

The criterion holds for every Brown model `M` at `b` whose generators have index at most `n`, with a
single generator `x` of index `n` in place of the top cell: the class of `Ψ_M u` lives over the
fundamental class exactly when the component of `u` at `x` is not a boundary
(`TauCeti.BrownModel.livesOverFundamentalClass_endpoint_iff_notMem_range`,
`TauCeti.BrownModel.livesOverFundamentalClass_iff_notMem_range`). The generators of `M` need not be
the cells of `C`; for the Barraud–Cornea cocycle of a Morse function with a unique maximum they are
its critical points, and `x` is the maximum. Brown's model of `C` is the case `x = j`.

The proof joins three statements. Brown's theorem in the form
`TauCeti.BrownModel.mem_range_iff_exists_sub_fibrationComparison_mem` says that `Ψ_M u` is
homologous to a chain over the preimage of the `(n - 1)`-skeleton exactly when the component of `u`
at `x` is a boundary. The comparison of cubical and singular relative homology
(`TopPair.singularHomologyπ_singularCubicalHomologyIso_inv_eq_zero_iff`) reads this as the
vanishing of the singular class of `Ψ u` relative to that preimage. Finally, for a Serre fibration
over such a complex, a class lives over the fundamental class at the centre of `j` exactly when it
does not vanish relative to the preimage of the `(n - 1)`-skeleton
(`TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero`); the end point map of
the Moore-path replacement is a Hurewicz fibration, hence a Serre fibration.

The same classes are those detected on the top column `E^∞_{n,*}` of the limit page of the index
spectral sequence of the twisted complex: the component of a cycle `u` at the only top cell `j` is
a boundary exactly when the class of `u` vanishes there
(`RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`).
So a class lives over the fundamental class exactly when it is detected on that top column
(`TauCeti.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero_of_brownModel`), the
characterization of Barraud, Damian, Humilière and Oancea (Proposition 2.6) read on Brown's model,
and the same holds on every Brown model with a single generator of top index
(`TauCeti.BrownModel.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero`).

## Main results

* `TauCeti.BrownModel.livesOverFundamentalClass_endpoint_iff_notMem_range`,
  `TauCeti.BrownModel.livesOverFundamentalClass_iff_notMem_range`: the criterion for every Brown
  model with a single generator of top index, for the classes of `E'` and of `E`.
* `TauCeti.BrownModel.livesOverFundamentalClass_endpoint_iff_indexToTopColumnEInfty_ne_zero`,
  `TauCeti.BrownModel.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero`: the same
  classes are those detected on the top column of the index spectral sequence of such a model.
* `TauCeti.livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel`: the criterion for
  the classes of the Moore-path replacement `E'`, for any map `p`.
* `TauCeti.livesOverFundamentalClass_iff_notMem_range_of_brownModel`: the criterion for the classes
  of `E`, for a Hurewicz fibration `p`.
* `TauCeti.livesOverFundamentalClass_endpoint_iff_indexToTopColumnEInfty_ne_zero_of_brownModel`,
  `TauCeti.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero_of_brownModel`: the
  same classes are those detected on the top column of the index spectral sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Propositions 2.5
  and 2.6, and Lemma 2.9.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

namespace TauCeti

section TopCell

open MooreReplacement

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

include τ hC in
/-- **The chain characterization of classes living over the fundamental class, on the Moore-path
replacement, for every Brown model** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the
chains on the fibre). Let `C ⊆ B` be a CW complex whose `n`-skeleton is all of `B`, with a single
`n`-cell `j`, containing the path component of `b`, and `p : E → B` a map. Let `M` be a Brown model
at `b` whose generators have index at most `n`, with a single generator `x` of index `n`, such as
the Barraud–Cornea cocycle of a Morse function with a unique maximum. Let `u` be a cycle of the
twisted complex of `M` with coefficients in the chains on the fibre `F'_b`, whose image under the
fibration comparison `Ψ_M` is a cubical `k`-cycle `z` of the Moore-path replacement `E'`. Then the
singular class of `z` lives over the fundamental class at the centre of `j`, for the end point map
`E' → B`, exactly when the component of `u` at `x` is not a boundary of the chains on `F'_b`. -/
theorem BrownModel.livesOverFundamentalClass_endpoint_iff_notMem_range {P : Type*} {ind : P → ℤ}
    (M : BrownModel B b H R P ind) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n)
    (hxu : ∀ x', ind x' = n → x' = x)
    {u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : M.fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      u x ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  have hBC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) ⊆ C :=
    (skeletonLT_mono le_top).trans skeletonLT_top.subset
  have hn (x : Σ k, cell C k) : x.1 ≤ n := le_of_subset_skeletonLT (hB ▸ subset_univ _) x.2
  have hpC : range (endpoint p) ⊆ C := (hB ▸ subset_univ _).trans hBC
  refine (TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero
    (p := TopCat.ofHom (endpoint p)) (j := j)
    (IsHurewiczFibration.mem_serreFibrations (isHurewiczFibration_endpoint.{0} p)) _ hB _).trans
    (not_congr ?_)
  refine (TopPair.singularHomologyπ_singularCubicalHomologyIso_inv_eq_zero_iff
    (X := MooreReplacement p) _ z).trans ?_
  rw [M.mem_range_iff_exists_sub_fibrationComparison_mem τ hC hpC hn hind hx hxu hu, hz,
    preimageSkeleton_eq_preimage_skeletonLT _ n _ rfl,
    exists_cubicalChainModuleLof_sub_differential_mem_cubicalChainModuleSupportedIn_iff]
  simp only [TopCat.hom_ofHom]

include τ hC in
/-- **The chain characterization of classes living over the fundamental class, for every Brown
model** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Let
`p : E → B` be a Hurewicz fibration and `C ⊆ B` a CW complex whose `n`-skeleton is all of `B`, with
a single `n`-cell `j`, containing the path component of `b`. Let `M` be a Brown model at `b` whose
generators have index at most `n`, with a single generator `x` of index `n`. Let `u` be a cycle of
the twisted complex of `M` with coefficients in the chains on the fibre `F'_b` of the Moore-path
replacement `E'`, whose image under the fibration comparison is a cubical `k`-cycle `z` of `E'`. A
class `α ∈ Hₖ(E)` whose image under the inclusion `E → E'` is the singular class of `z` lives over
the fundamental class at the centre of `j` exactly when the component of `u` at `x` is not a
boundary of the chains on `F'_b`, that is, when its class in the homology of the fibre is
nonzero. -/
theorem BrownModel.livesOverFundamentalClass_iff_notMem_range {P : Type*} {ind : P → ℤ}
    (M : BrownModel B b H R P ind) (hp : IsHurewiczFibration.{0} p) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n)
    (hxu : ∀ x', ind x' = n → x' = x)
    {u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : M.fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      u x ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  refine ((fiberHomotopyEquiv hp).livesOverFundamentalClass_homologyMap_iff _).symm.trans ?_
  rw [fiberHomotopyEquiv_toFun, hα]
  exact M.livesOverFundamentalClass_endpoint_iff_notMem_range τ hC hB j hind hx hxu hu z hz

/-- The cells of a CW complex lying in its `n`-skeleton, as generators of Brown's model, have index
at most `n`. -/
private theorem brownModel_ind_le {n : ℕ} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
    (x : Σ k, cell C k) : (x.1 : ℤ) ≤ n :=
  Int.ofNat_le.2 (le_of_subset_skeletonLT (hB ▸ subset_univ _) x.2)

omit [T2Space B] in
/-- With a single `n`-cell `j`, it is the only generator of Brown's model of index `n`. -/
private theorem brownModel_eq_of_ind_eq {n : ℕ} [Subsingleton (cell C n)] (j : cell C n)
    (x : Σ k, cell C k) (hx : (x.1 : ℤ) = n) : x = ⟨n, j⟩ := by
  obtain ⟨k, j'⟩ := x
  obtain rfl : k = n := by exact_mod_cast hx
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim j' j))

/-- **The chain characterization of classes living over the fundamental class, on the Moore-path
replacement** (Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Let
`C ⊆ B` be a CW complex whose `n`-skeleton is all of `B`, with a single `n`-cell `j`, containing the
path component of `b`, and `p : E → B` a map. Let `u` be a cycle of the twisted complex of Brown's
model with coefficients in the chains on the fibre `F'_b`, whose image under the fibration
comparison `Ψ` is a cubical `k`-cycle `z` of the Moore-path replacement `E'`. Then the singular
class of `z` lives over the fundamental class at the centre of `j`, for the end point map
`E' → B`, exactly when the component of `u` at `j` is not a boundary of the chains on `F'_b`. -/
theorem livesOverFundamentalClass_endpoint_iff_notMem_range_of_brownModel {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      u ⟨n, j⟩ ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) :=
  (brownModel H R τ hC).livesOverFundamentalClass_endpoint_iff_notMem_range τ hC hB j
    (brownModel_ind_le hB) rfl (brownModel_eq_of_ind_eq j) hu z hz

/-- **The chain characterization of classes living over the fundamental class**
(Barraud–Damian–Humilière–Oancea, Proposition 2.5, for the chains on the fibre). Let `p : E → B`
be a Hurewicz
fibration and `C ⊆ B` a CW complex whose `n`-skeleton is all of `B`, with a single `n`-cell `j`,
containing the path component of `b`. Let `u` be a cycle of the twisted complex of Brown's model
with coefficients in the chains on the fibre `F'_b` of the Moore-path replacement `E'`, whose image
under the fibration comparison is a cubical `k`-cycle `z` of `E'`. A class `α ∈ Hₖ(E)` whose image
under the inclusion `E → E'` is the singular class of `z` lives over the fundamental class at the
centre of `j` exactly when the component of `u` at `j` is not a boundary of the chains on `F'_b`,
that is, when its class in the homology of the fibre is nonzero. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_brownModel (hp : IsHurewiczFibration.{0} p)
    {n : ℕ} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n)
    {u : (Σ n, cell C n) →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R}
    (hu : (brownModel H R τ hC).cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0) {k : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p u =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      u ⟨n, j⟩ ∉
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) :=
  (brownModel H R τ hC).livesOverFundamentalClass_iff_notMem_range τ hC hp hB j
    (brownModel_ind_le hB) rfl (brownModel_eq_of_ind_eq j) hu z hz hα

end TopCell

/-! ### The top column of the index spectral sequence -/

section TopColumn

open MooreReplacement RowFiniteTwistingCocycle

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
  {p : C(E, B)}

/-- If `C` lies in its `n`-skeleton, every generator of Brown's model, a cell of `C` of index its
dimension, has index at most `(n - 1) + 1`: the bound under which the top column of the index
spectral sequence sits at `n - 1`. -/
theorem brownModel_ind_le_of_subset_skeletonLT {n : ℕ}
    (hCn : C ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B)) (x : Σ k, cell C k) :
    (x.1 : ℤ) ≤ (n : ℤ) - 1 + 1 :=
  (Nat.cast_le.2 (le_of_subset_skeletonLT hCn x.2)).trans (Int.sub_add_cancel _ 1).ge

omit [T2Space B] in
/-- On a Brown model whose generators have index at most `n`, with a single generator `x` of index
`n`, a cycle of the twisted complex vanishes on the top column of the limit page of the index
spectral sequence exactly when its component at `x` is a boundary of the chains on the fibre. -/
private theorem BrownModel.indexToTopColumnEInfty_eq_zero_iff {P : Type*} {ind : P → ℤ}
    (M : BrownModel B b H R P ind) {n : ℕ} (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n)
    (hxu : ∀ x', ind x' = n → x' = x) {i : ℤ}
    (u : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X i)
    (hu : ((M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).d i (i + 1)).hom
        u = 0) :
    (M.cocycle.indexToTopColumnEInfty
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
        (fun _ _ ↦ M.cocycle_m_eq_zero_of_le)
        (fun x ↦ (hind x).trans (Int.sub_add_cancel (n : ℤ) 1).ge) i).hom
        (((M.cocycle.coefficientCochainComplex _).homologyπ i).hom
          ((M.cocycle.coefficientCochainComplex _).moduleCatCyclesMk u (i + 1) (by simp) hu)) = 0 ↔
      (M.cocycle.coefficientCochainComplexXEquiv _ i u :
          P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) x ∈
        LinearMap.range (cubicalChainModuleDifferential (Fiber p b) (MooreLoopSpace B b) R) := by
  -- The generator `x` is the only one of top index `n = (n - 1) + 1`.
  let x' : {x : P // ind x = (n : ℤ) - 1 + 1} := ⟨x, hx.trans (Int.sub_add_cancel _ 1).symm⟩
  have hx' (y : {x : P // ind x = (n : ℤ) - 1 + 1}) : y = x' :=
    Subtype.ext (hxu y.val (y.property.trans (Int.sub_add_cancel _ 1)))
  rw [indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero _ _ _ _ x' hx',
    topComponentCohomology_homologyπ_eq_zero_iff]

include τ hC in
/-- **Classes living over the fundamental class, on the top column of the index spectral
sequence, for the Moore-path replacement and every Brown model** (Barraud–Damian–Humilière–Oancea,
Proposition 2.6, for the chains on the fibre). Let `C ⊆ B` be a CW complex whose `n`-skeleton is
all of `B`, with a single `n`-cell `j`, containing the path component of `b`, and `p : E → B` a map.
Let `M` be a Brown model at `b` whose generators have index at most `n`, with a single generator of
index `n`. Let `u` be a cycle of degree `-k` of the twisted complex of `M` with coefficients in the
chains on the fibre `F'_b`, whose image under the fibration comparison is a cubical `k`-cycle `z` of
the Moore-path replacement `E'`. Then the singular class of `z` lives over the fundamental class at
the centre of `j`, for the end point map `E' → B`, exactly when the class of `u` does not vanish on
the top column `E^∞_{n,*}` of the limit page of the index spectral sequence. -/
theorem BrownModel.livesOverFundamentalClass_endpoint_iff_indexToTopColumnEInfty_ne_zero
    {P : Type*} {ind : P → ℤ} (M : BrownModel B b H R P ind) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n)
    (hxu : ∀ x', ind x' = n → x' = x) {k : ℕ}
    (u : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X (-k))
    (hu : ((M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).d (-k)
        (-k + 1)).hom u = 0)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : M.fibrationComparison p (M.cocycle.coefficientCochainComplexXEquiv _ (-k) u) =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      (M.cocycle.indexToTopColumnEInfty
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (fun _ _ ↦ M.cocycle_m_eq_zero_of_le)
          (fun x ↦ (hind x).trans (Int.sub_add_cancel (n : ℤ) 1).ge) (-k)).hom
          (((M.cocycle.coefficientCochainComplex _).homologyπ (-k)).hom
            ((M.cocycle.coefficientCochainComplex _).moduleCatCyclesMk u (-k + 1) (by simp) hu)) ≠
        0 := by
  have hu' := (M.cocycle.coefficientCochainComplex_d_eq_zero_iff _ rfl u).1 hu
  rw [M.livesOverFundamentalClass_endpoint_iff_notMem_range τ hC hB j hind hx hxu hu' z hz,
    ne_eq, M.indexToTopColumnEInfty_eq_zero_iff hind hx hxu u hu]

include τ hC in
/-- **Classes living over the fundamental class, on the top column of the index spectral
sequence, for every Brown model** (Barraud–Damian–Humilière–Oancea, Proposition 2.6, for the chains
on the fibre). Let `p : E → B` be a Hurewicz fibration and `C ⊆ B` a CW complex whose `n`-skeleton
is all of `B`, with a single `n`-cell `j`, containing the path component of `b`. Let `M` be a Brown
model at `b` whose generators have index at most `n`, with a single generator of index `n`. Let `u`
be a cycle of degree `-k` of the twisted complex of `M` with coefficients in the chains on the fibre
`F'_b` of the Moore-path replacement `E'`, whose image under the fibration comparison is a cubical
`k`-cycle `z` of `E'`. A class `α ∈ Hₖ(E)` whose image under the inclusion `E → E'` is the singular
class of `z` lives over the fundamental class at the centre of `j` exactly when the class of `u`
does not vanish on the top column `E^∞_{n,*}` of the limit page of the index spectral sequence. -/
theorem BrownModel.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero {P : Type*}
    {ind : P → ℤ} (M : BrownModel B b H R P ind) (hp : IsHurewiczFibration.{0} p) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) (hind : ∀ x, ind x ≤ n) {x : P} (hx : ind x = n)
    (hxu : ∀ x', ind x' = n → x' = x) {k : ℕ}
    (u : (M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X (-k))
    (hu : ((M.cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).d (-k)
        (-k + 1)).hom u = 0)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : M.fibrationComparison p (M.cocycle.coefficientCochainComplexXEquiv _ (-k) u) =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      (M.cocycle.indexToTopColumnEInfty
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (fun _ _ ↦ M.cocycle_m_eq_zero_of_le)
          (fun x ↦ (hind x).trans (Int.sub_add_cancel (n : ℤ) 1).ge) (-k)).hom
          (((M.cocycle.coefficientCochainComplex _).homologyπ (-k)).hom
            ((M.cocycle.coefficientCochainComplex _).moduleCatCyclesMk u (-k + 1) (by simp) hu)) ≠
        0 := by
  have hu' := (M.cocycle.coefficientCochainComplex_d_eq_zero_iff _ rfl u).1 hu
  rw [M.livesOverFundamentalClass_iff_notMem_range τ hC hp hB j hind hx hxu hu' z hz hα,
    ne_eq, M.indexToTopColumnEInfty_eq_zero_iff hind hx hxu u hu]

/-- **Classes living over the fundamental class, on the top column of the index spectral
sequence, for the Moore-path replacement** (Barraud–Damian–Humilière–Oancea, Proposition 2.6, for
the chains on the fibre). Let `C ⊆ B` be a CW complex whose `n`-skeleton is all of `B`, with a
single `n`-cell `j`, containing the path component of `b`, and `p : E → B` a map. Let `u` be a
cycle of degree `-k` of the twisted complex of Brown's model with coefficients in the chains on the
fibre `F'_b`, whose image under the fibration comparison is a cubical `k`-cycle `z` of the
Moore-path replacement `E'`. Then the singular class of `z` lives over the fundamental class at
the centre of `j`, for the end point map `E' → B`, exactly when the class of `u` does not vanish on
the top column `E^∞_{n,*}` of the limit page of the index spectral sequence. -/
theorem livesOverFundamentalClass_endpoint_iff_indexToTopColumnEInfty_ne_zero_of_brownModel
    {n : ℕ} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) {k : ℕ}
    (u : ((brownModel H R τ hC).cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X (-k))
    (hu : (((brownModel H R τ hC).cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).d (-k)
        (-k + 1)).hom u = 0)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p
        ((brownModel H R τ hC).cocycle.coefficientCochainComplexXEquiv _ (-k) u) =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z))) :
    LivesOverFundamentalClass (ModuleCat.of R R) (endpoint p) (map n j 0)
        ((singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
          ((((normalizedCubicalChainComplex R).obj
            (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) ↔
      ((brownModel H R τ hC).cocycle.indexToTopColumnEInfty
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (fun _ _ ↦ brownModel_cocycle_m_eq_zero τ hC)
          (brownModel_ind_le_of_subset_skeletonLT (hB ▸ subset_univ _)) (-k)).hom
          ((((brownModel H R τ hC).cocycle.coefficientCochainComplex _).homologyπ (-k)).hom
            (((brownModel H R τ hC).cocycle.coefficientCochainComplex _).moduleCatCyclesMk u
              (-k + 1) (by simp) hu)) ≠ 0 :=
  (brownModel H R τ hC).livesOverFundamentalClass_endpoint_iff_indexToTopColumnEInfty_ne_zero τ hC
    hB j (brownModel_ind_le hB) rfl (brownModel_eq_of_ind_eq j) u hu z hz

/-- **Classes living over the fundamental class, on the top column of the index spectral
sequence** (Barraud–Damian–Humilière–Oancea, Proposition 2.6, for the chains on the fibre). Let
`p : E → B` be a Hurewicz fibration and `C ⊆ B` a CW complex whose `n`-skeleton is all of `B`, with
a single `n`-cell `j`, containing the path component of `b`. Let `u` be a cycle of degree `-k` of
the twisted complex of Brown's model with coefficients in the chains on the fibre `F'_b` of the
Moore-path replacement `E'`, whose image under the fibration comparison is a cubical `k`-cycle `z`
of `E'`. A class `α ∈ Hₖ(E)` whose image under the inclusion `E → E'` is the singular class of `z`
lives over the fundamental class at the centre of `j` exactly when the class of `u` does not vanish
on the top column `E^∞_{n,*}` of the limit page of the index spectral sequence. -/
theorem livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero_of_brownModel
    (hp : IsHurewiczFibration.{0} p) {n : ℕ}
    (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ) [Subsingleton (cell C n)]
    (j : cell C n) {k : ℕ}
    (u : ((brownModel H R τ hC).cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).X (-k))
    (hu : (((brownModel H R τ hC).cocycle.coefficientCochainComplex
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)).d (-k)
        (-k + 1)).hom u = 0)
    (z : ((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).cycles k)
    (hz : (brownModel H R τ hC).fibrationComparison p
        ((brownModel H R τ hC).cocycle.coefficientCochainComplexXEquiv _ (-k) u) =
      cubicalChainModuleLof (MooreReplacement p) H R k
        (normalizedCubicalChainComplexXEquiv _ k
          ((((normalizedCubicalChainComplex R).obj (TopCat.of (MooreReplacement p))).iCycles k).hom
            z)))
    {α : ((TopCat.toSSet.obj (TopCat.of E)).homology (ModuleCat.of R R) k : ModuleCat R)}
    (hα : (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (incl p))) (ModuleCat.of R R) k).hom
        α =
      (singularCubicalHomologyIso R (TopCat.of (MooreReplacement p)) k).inv.hom
        ((((normalizedCubicalChainComplex R).obj
          (TopCat.of (MooreReplacement p))).homologyπ k).hom z)) :
    LivesOverFundamentalClass (ModuleCat.of R R) p (map n j 0) α ↔
      ((brownModel H R τ hC).cocycle.indexToTopColumnEInfty
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R)
          (fun _ _ ↦ brownModel_cocycle_m_eq_zero τ hC)
          (brownModel_ind_le_of_subset_skeletonLT (hB ▸ subset_univ _)) (-k)).hom
          ((((brownModel H R τ hC).cocycle.coefficientCochainComplex _).homologyπ (-k)).hom
            (((brownModel H R τ hC).cocycle.coefficientCochainComplex _).moduleCatCyclesMk u
              (-k + 1) (by simp) hu)) ≠ 0 :=
  (brownModel H R τ hC).livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero τ hC hp hB j
    (brownModel_ind_le hB) rfl (brownModel_eq_of_ind_eq j) u hu z hz hα

end TopColumn

end TauCeti
