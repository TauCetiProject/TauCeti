/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.IntegralHomology

/-!
# Equivariant formality of Hamiltonian torus manifolds with isolated fixed points

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and moment map `μ`, all of whose fixed points are isolated,
and let `ξ` be an element of the Lie algebra such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the
whole group. The component `μ^ξ = ⟨μ, ξ⟩` is then a Morse function whose critical points are the
fixed points, all of even index, and `M` has the homology of a finite CW complex with one even
cell for each fixed point
(`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_iso_sigma`). Write `F_d` for the set
of fixed points at which `μ^ξ` has Morse index `d`.

This file works over an arbitrary commutative ring `k` in the universe of `M`, rather than over
the integers alone as in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.IntegralHomology`.

* The homology `H_d(M; k)` is the free `k`-module `k^(F_d)` on the fixed points of index `d`
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`).
* Hence, by the universal coefficient theorem, `H^d(M; k, A) ≃ A^(F_d)` for every `k`-module `A`
  (`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularCohomology_linearEquiv_pi`), and for a
  torus the cohomology vanishes in odd degrees
  (`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_of_odd`).

**Equivariant formality.** Let the torus `T = (S¹)^ι` act continuously on `M`, for instance
through a continuous homomorphism to `G`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th finite
Borel construction (`TauCeti.ComplexProjectiveSpace.TorusBorel`), with total space
`ETₙ = (S²ⁿ⁺¹)^ι`. Since `M` has no odd cohomology, neither does `ETₙ ×_T M`
(`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd`). Moreover the
Leray–Hirsch theorem holds with classes indexed by the fixed points: there are a basis `b_p` of
`H^*(M; k)`, indexed by the fixed points `p` and with `b_p` of degree the index of `p`, and lifts
`e_p ∈ H^{ind p}(ETₙ ×_T M; k)` of these classes along the fibre inclusion `v ↦ [x₀, v]`, such that

`⨁_{d + q = m} ⨁_{p ∈ F_d} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`,
`(a_p) ↦ ∑ π^* a_p ⌣ e_p`,

is bijective in every degree `m`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_lerayHirsch_torusBorel_bijective`). So at every finite
stage the equivariant cohomology of `M` is a free module over the cohomology of `(CPⁿ)^ι`, with
one generator in degree `2j` for each fixed point of index `2j`. For `k` the integers, lifted to
the universe of `M`, this is integral equivariant formality. The isolation of the fixed points
cannot be dropped: a trivial action on a symplectic two-torus has one fixed component, and `H¹` of
the two-torus has rank two.

The Borel construction only uses the continuous action of `(S¹)^ι`. The Hamiltonian action of `G`
enters through the cohomology of `M`: freeness of `H_*(M; k)` and vanishing of `H^odd(M; k)` are
the inputs of `TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective` and
`TauCeti.ComplexProjectiveSpace.surjective_singularCohomologyMap_torusBorelFiberInclusion`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`: homology over
  `k` is free on the fixed points.
* `TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularCohomology_linearEquiv_pi`: cohomology over
  `k` is a product over the fixed points.
* `TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_of_odd`: odd cohomology over `k`
  vanishes for a torus.
* `TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd`: the finite Borel
  constructions have no odd cohomology.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_lerayHirsch_torusBorel_bijective`: equivariant
  formality at the finite stages, with Leray–Hirsch classes indexed by the fixed points.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984),
  1–28, §2 and §3.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §5.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, § 27.1 and Homework 21.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Metric Module MonoidalCategory Set Topology
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  {k : Type u} [CommRing k]

include h hσ hσG

/-! ### Homology and cohomology over a commutative ring -/

omit hσG in
/-- There are finitely many fixed points of each index: they are the critical points of a Morse
function on a compact manifold. -/
private theorem finite_fixedPoints_manifoldMorseIndex_eq
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (d : ℕ) :
    Finite ↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = d} := by
  rw [← h.criticalPoints_eq_fixedPoints_of_eq_top hσ hξ]
  exact ((h.isMorse_of_eq_top hσ hξ hiso).finite_criticalPoints.subset (sep_subset _ _)).to_subtype

/-- **Homology is free on the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
homology `Hₙ(M; k)` over a commutative ring `k` is the free `k`-module on the fixed points at which
`μ^ξ` has Morse index `n`. -/
theorem nonempty_singularHomology_linearEquiv_finsupp (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj
        (TopCat.of M) ≃ₗ[k]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} →₀ k)) := by
  obtain ⟨e⟩ := h.nonempty_singularHomology_iso_sigma hσ hσG hξ hiso (𝟙_ (ModuleCat.{u} k)) n
  exact ⟨e.toLinearEquiv ≪≫ₗ ModuleCat.coprodLinearEquivFinsupp _ _⟩

/-- Homology over `k` is projective in every degree, being free on the fixed points. -/
private theorem projective_singularHomology (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj
      (TopCat.of M)) := by
  obtain ⟨e⟩ := h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG hξ hiso k n
  have := Module.Free.of_equiv e.symm
  infer_instance

/-- **Cohomology is a product over the fixed points.** For a compact Lie group acting smoothly by
symplectomorphisms of a compact manifold, with moment map `μ`, all of whose fixed points are
isolated, and for `ξ` such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group, the
cohomology `Hⁿ(M; k, A)` over a commutative ring `k`, with coefficients in a `k`-module `A`, is the
module `A^F` of functions on the set `F` of fixed points at which `μ^ξ` has Morse index `n`. -/
theorem nonempty_singularCohomology_linearEquiv_pi (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) (n : ℕ) :
    Nonempty ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n ≃ₗ[k]
      (↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = n} → A)) := by
  have := h.projective_singularHomology hσ hσG (k := k) hξ hiso
  obtain ⟨e⟩ := h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG hξ hiso k n
  exact ⟨(TopCat.of M).singularKroneckerLinearEquivOfProjectiveHomology _ A n ≪≫ₗ
    e.arrowCongr (LinearEquiv.refl k A) ≪≫ₗ (Finsupp.llift A k k _).symm⟩

/-- Odd cohomology over `k` vanishes when the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group:
all fixed points have even index. -/
private theorem isZero_singularCohomology_of_odd_of_eq_top
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n) :=
  TopCat.isZero_singularCohomology_of_projective_homology_lt _ _
    (fun j _ ↦ h.projective_singularHomology hσ hσG hξ hiso j)
    ((h.isMorse_of_eq_top hσ hξ hiso).isZero_singularHomology_of_odd
      (fun _ hp ↦ h.even_manifoldMorseIndex hσ hσG hp) _ hn)

/-- **Odd cohomology vanishes.** For a torus acting smoothly by symplectomorphisms of a compact
manifold, with a moment map and isolated fixed points, the cohomology `Hⁿ(M; k, A)` vanishes in odd
degrees `n`, over every commutative ring `k` and for every `k`-module `A`. -/
theorem isZero_singularCohomology_of_odd [IsMulCommutative G] [PreconnectedSpace G]
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (A : ModuleCat.{u} k) {n : ℕ} (hn : Odd n) :
    IsZero ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k A n) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso A hn

/-! ### The finite Borel constructions -/

variable {ι : Type u} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **The Borel constructions have no odd cohomology.** Let a torus act smoothly by
symplectomorphisms of a compact manifold `M`, with a moment map and isolated fixed points. For
every continuous action of `(S¹)^ι` on `M`, the finite Borel construction `ETₙ ×_T M` has no
cohomology in odd degrees, over every commutative ring `k` and for every `k`-module `A`. -/
theorem isZero_singularCohomology_torusBorel_of_odd [IsMulCommutative G] [PreconnectedSpace G]
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) (A : ModuleCat.{u} k) {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k A m) :=
  ComplexProjectiveSpace.isZero_singularCohomology_torusBorel_of_odd
    (fun _ hq ↦ h.isZero_singularCohomology_of_odd hσ hσG hiso A hq) hm

open scoped Classical in
/-- **Equivariant formality of a Hamiltonian manifold with isolated fixed points.** Let a compact
Lie group act smoothly by symplectomorphisms of a compact manifold `M`, with moment map `μ`, all of
whose fixed points are isolated, and let `ξ` be such that the closure of `{exp (t ξ) | t ∈ ℝ}` is
the whole group. Let `(S¹)^ι` act continuously on `M`. Then over every commutative ring `k` there
are a basis `b d` of `Hᵈ(M; k)` indexed by the fixed points at which `μ^ξ` has Morse index `d`, and
lifts `e d p` of these classes along the fibre inclusion `v ↦ [x₀, v]` to the finite Borel
construction `ETₙ ×_T M`, such that the Leray–Hirsch map
`⨁_{d + q = m} ⨁_{p} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`, `(a_p) ↦ ∑ π^* a_p ⌣ e_p`, is bijective
in every degree `m`. -/
theorem exists_lerayHirsch_torusBorel_bijective (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (k : Type u) [CommRing k] (n : ℕ) (x₀ : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ (b : ∀ d, Basis
        ↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = d} k
        ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d))
      (e : ∀ d,
        ↥{p ∈ MulAction.fixedPoints G M | manifoldMorseIndex I' (fun y ↦ μ y ξ) p = d} →
          (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
            (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d),
      (∀ d p, TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d
        (e d p) = b d p) ∧
      ∀ m, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  have := h.finite_fixedPoints_manifoldMorseIndex_eq hσ hξ hiso
  have := h.projective_singularHomology hσ hσG (k := k) hξ hiso
  -- A basis of `Hᵈ(M; k)` indexed by the fixed points of index `d`.
  let b d := (Pi.basisFun k _).map
    (h.nonempty_singularCohomology_linearEquiv_pi hσ hσG hξ hiso (𝟙_ (ModuleCat.{u} k)) d).some.symm
  -- Every class of `M` lifts to the Borel construction, since `M` has no odd cohomology.
  have hsurj (d : ℕ) := surjective_singularCohomologyMap_torusBorelFiberInclusion (n := n)
    (fun _ hq ↦ h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso
      (𝟙_ (ModuleCat.{u} k)) hq) x₀ d
  have he (d : ℕ) : (fun p ↦ TopCat.singularCohomologyMap
      (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (Function.surjInv (hsurj d) (b d p))) =
        ⇑(b d) :=
    funext fun p ↦ Function.surjInv_eq (hsurj d) (b d p)
  refine ⟨b, fun d p ↦ Function.surjInv (hsurj d) (b d p), fun d p ↦ congrFun (he d) p,
    fun m ↦ lerayHirsch_torusBorel_bijective m (fun d _ ↦ ?_) _ x₀ (fun d _ ↦ ?_) m le_rfl⟩
  · obtain ⟨e⟩ := h.nonempty_singularHomology_linearEquiv_finsupp hσ hσG hξ hiso k d
    exact Module.Finite.equiv e.symm
  · convert And.intro (b d).linearIndependent (b d).span_eq.ge using 3
    exacts [congrFun (he d) _, congrArg range (he d)]

end TauCeti.SmoothTwoForm.IsMomentMap
