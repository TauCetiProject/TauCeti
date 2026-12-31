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

Over an arbitrary commutative ring `k` in the universe of `M`, the homology `H_d(M; k)` is then
free on `F_d` and the cohomology `H^d(M; k)` is a product over `F_d`, vanishing in odd degrees
(`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularHomology_linearEquiv_finsupp`,
`TauCeti.SmoothTwoForm.IsMomentMap.nonempty_singularCohomology_linearEquiv_pi`,
`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_of_odd_of_eq_top`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.IntegralHomology`). This file transfers these
facts to the finite Borel constructions.

**Equivariant formality.** Let the torus `T = (S¹)^ι` act continuously on `M`, for instance
through a continuous homomorphism to `G`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th finite
Borel construction (`TauCeti.ComplexProjectiveSpace.TorusBorel`), with total space
`ETₙ = (S²ⁿ⁺¹)^ι`. Since `M` has no odd cohomology, neither does `ETₙ ×_T M`
(`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd_of_eq_top`, and
`TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd` for a torus
`G`). Moreover the Leray–Hirsch theorem holds with classes indexed by the fixed points: there are a
basis `b_p` of `H^*(M; k)`, indexed by the fixed points `p` and with `b_p` of degree the index of
`p`, and lifts `e_p ∈ H^{ind p}(ETₙ ×_T M; k)` of these classes along the fibre inclusion
`v ↦ [x₀, v]`, such that

`⨁_{d + q = m} ⨁_{p ∈ F_d} H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`,
`(a_p) ↦ ∑ π^* a_p ⌣ e_p`,

is bijective in every degree `m`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_lerayHirsch_torusBorel_bijective`). So at every finite
stage the equivariant cohomology of `M` is a free module over the cohomology of `(CPⁿ)^ι`, with
one generator in degree `2j` for each fixed point of index `2j`. For `k` the integers, lifted to
the universe of `M`, this is integral equivariant formality. The isolation of the fixed points
cannot be dropped: a trivial action on a symplectic two-torus has one fixed component, and `H¹` of
the two-torus has rank two. Over a field of characteristic zero, if `T` acts through a continuous
homomorphism to `G`, equivariant formality holds with no assumption on the fixed points, with lifts
of any basis of `H^*(M; k)` (`exists_lerayHirsch_torusBorel_bijective_of_charZero`, in the
namespace `TauCeti.SmoothTwoForm.IsMomentMap`).

The Borel construction only uses the continuous action of `(S¹)^ι`. The Hamiltonian action of `G`
enters through the cohomology of `M`: freeness of `H_*(M; k)` and vanishing of `H^odd(M; k)` are
the inputs of `TauCeti.ComplexProjectiveSpace.exists_lerayHirsch_torusBorel_bijective` and
`TauCeti.ComplexProjectiveSpace.lerayHirsch_torusBorel_bijective`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd_of_eq_top`: the
  finite Borel constructions have no odd cohomology.
* `TauCeti.SmoothTwoForm.IsMomentMap.isZero_singularCohomology_torusBorel_of_odd`: the same for a
  torus acting with isolated fixed points.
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

/-! ### The finite Borel constructions -/

variable {ι : Type u} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **The Borel constructions have no odd cohomology.** Let a compact Lie group act smoothly by
symplectomorphisms of a compact manifold `M`, with moment map `μ`, all of whose fixed points are
isolated, and let `ξ` be such that the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group. For
every continuous action of `(S¹)^ι` on `M`, the finite Borel construction `ETₙ ×_T M` has no
cohomology in odd degrees, over every commutative ring `k` and for every `k`-module `A`. -/
theorem isZero_singularCohomology_torusBorel_of_odd_of_eq_top
    (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) (A : ModuleCat.{u} k) {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k A m) :=
  ComplexProjectiveSpace.isZero_singularCohomology_torusBorel_of_odd
    (fun _ hq ↦ h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso A hq) hm

/-- **The Borel constructions of a torus manifold have no odd cohomology.** Let a torus act
smoothly by symplectomorphisms of a compact manifold `M`, with a moment map and isolated fixed
points. For every continuous action of `(S¹)^ι` on `M`, the finite Borel construction `ETₙ ×_T M`
has no cohomology in odd degrees, over every commutative ring `k` and for every `k`-module `A`. -/
theorem isZero_singularCohomology_torusBorel_of_odd [IsMulCommutative G] [PreconnectedSpace G]
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p)
    (n : ℕ) (A : ModuleCat.{u} k) {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k A m) := by
  obtain ⟨ξ, hξ⟩ := (Lie.dense_setOf_closedOneParameterSubgroup_eq_top I G).nonempty
  exact h.isZero_singularCohomology_torusBorel_of_odd_of_eq_top hσ hσG hξ hiso n A hm

variable (k) in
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
    (n : ℕ) (x₀ : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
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
  have := h.projective_singularHomology hσ hσG k hξ hiso
  have hM := h.finite_singularHomology hσ hσG k hξ hiso
  -- A basis of `Hᵈ(M; k)` indexed by the fixed points of index `d`.
  let b d := (Pi.basisFun k _).map
    (h.nonempty_singularCohomology_linearEquiv_pi hσ hσG hξ hiso (𝟙_ (ModuleCat.{u} k)) d).some.symm
  have hb (d : ℕ) : LinearIndependent k (b d) ∧ ⊤ ≤ Submodule.span k (range (b d)) :=
    ⟨(b d).linearIndependent, (b d).span_eq.ge⟩
  -- Lift the basis to the Borel construction, since `M` has no odd cohomology.
  obtain ⟨e, he, -⟩ := ComplexProjectiveSpace.exists_lerayHirsch_torusBorel_bijective 0
    (fun d _ ↦ hM d) (fun _ hq ↦ h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso
      (𝟙_ (ModuleCat.{u} k)) hq) (fun d ↦ ⇑(b d)) (fun d _ ↦ hb d) x₀
  refine ⟨b, e, he, fun m ↦ lerayHirsch_torusBorel_bijective m (fun d _ ↦ hM d) e x₀
    (fun d _ ↦ ?_) m le_rfl⟩
  simp only [he]
  exact hb d

end TauCeti.SmoothTwoForm.IsMomentMap
