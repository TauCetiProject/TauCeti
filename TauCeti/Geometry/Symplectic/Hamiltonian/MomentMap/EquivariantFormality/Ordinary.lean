/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Torus.Free
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality.Rational
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.EquivariantFormality.Perfect

/-!
# Ordinary cohomology of a Hamiltonian torus manifold from equivariant cohomology

Let a compact Lie group `G` act smoothly by symplectomorphisms on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and a moment map, and let the torus `T = (S¹)^ι` act
continuously on `M`. Write `uᵢ ∈ H²(BT; k)` for the classes of the coordinate characters of `T`.
This file proves that `H_T^*(M; k)` is a free module over `H^*(BT; k)` and that it determines the
ordinary cohomology ring, by setting the classes `uᵢ` to zero:

`H_T^*(M; k) ⧸ (uᵢ) ≃ H^*(M; k)`.

There are two cases.

* The fixed points of `G` are isolated, and the closure of some one-parameter subgroup is the whole
  of `G`. Then `k` is any commutative ring, for instance the integers.
* `T` acts through a continuous homomorphism to `G`, and `k = K` is a field of characteristic zero.
  Nothing is assumed on the fixed points.

In both cases every class of `M` lifts to an equivariant class, which is the hypothesis of the
corresponding statements for torus spaces in
`TauCeti.AlgebraicTopology.EquivariantCohomology.Torus.Free`. Closedness of `σ` and equivariance of
the moment map are not used.

## Main results

All are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `surjective_forget`, `surjective_forget_of_charZero`: the forgetful homomorphism
  `H_T^*(M; k) → H^*(M; k)` is surjective.
* `free_equivariantCohomology`, `free_equivariantCohomology_of_charZero`: `H_T^*(M; k)` is free
  over `H^*(BT; k)`.
* `exists_quotient_torusClass_algEquiv`, `exists_quotient_torusClass_algEquiv_of_charZero`: the
  forgetful homomorphism induces an isomorphism `H_T^*(M; k) ⧸ (uᵢ) ≃ H^*(M; k)`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Proposition 5.8.
* V. Guillemin and S. Sternberg, *Supersymmetry and Equivariant de Rham Theory*, Springer, 1999,
  Chapter 6.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory DirectSum Metric MonoidalCategory Topology
open TauCeti.EquivariantCohomology
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Isolated fixed points -/

section Isolated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]

section Surjective

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (k : Type u) [CommRing k]
  (ι : Type u) [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

include h hσ hσG

/-- **Every class of a Hamiltonian manifold with isolated fixed points is the restriction of an
equivariant class.** Let a compact Lie group act smoothly by symplectomorphisms of a compact
manifold `M`, with a moment map, all of whose fixed points are isolated, and let `ξ` be such that
the closure of `{exp (t ξ) | t ∈ ℝ}` is the whole group. For every continuous action of the torus
`T = (S¹)^ι` on `M` and every commutative ring `k`, the forgetful homomorphism
`H_T^*(M; k) → H^*(M; k)` is surjective. -/
theorem surjective_forget (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    Function.Surjective (forget (ι → sphere (0 : ℂ) 1) M k) :=
  have := h.projective_singularHomology hσ hσG k hξ hiso
  surjective_forget_torus_of_isZero_odd fun _ hq ↦
    h.isZero_singularCohomology_of_odd_of_eq_top hσ hσG hξ hiso _ hq

end Surjective

variable {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {ξ : GroupLieAlgebra I G}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (k : Type) [CommRing k]
  (ι : Type) [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

include h hσ hσG

/-- **The equivariant cohomology of a Hamiltonian manifold with isolated fixed points is free.**
Under the hypotheses of `TauCeti.SmoothTwoForm.IsMomentMap.surjective_forget`, the equivariant
cohomology `H_T^*(M; k)` is a free module over `H^*(BT; k)`, for every commutative ring `k`. -/
theorem free_equivariantCohomology (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    Module.Free (EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k)
      (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M k) :=
  have := h.free_singularHomology hσ hσG k hξ hiso
  have := h.finite_singularHomology hσ hσG k hξ hiso
  free_of_surjective_forget (h.surjective_forget hσ hσG k ι hξ hiso)

/-- **The ordinary cohomology of a Hamiltonian manifold with isolated fixed points is its
equivariant cohomology modulo the linear classes.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.surjective_forget`, the forgetful homomorphism induces an
isomorphism of algebras from the quotient of `H_T^*(M; k)` by the ideal generated by the classes
`uᵢ ∈ H²(BT; k)` of the coordinate characters onto `H^*(M; k)`, for every commutative ring `k`. -/
theorem exists_quotient_torusClass_algEquiv (hξ : Lie.closedOneParameterSubgroup ξ = ⊤)
    (hiso : ∀ p ∈ MulAction.fixedPoints G M, ∀ᶠ q in 𝓝 p, q ∈ MulAction.fixedPoints G M → q = p) :
    ∃ Φ : (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M k ⧸
          (Ideal.span (Set.range (torusClass k (ι := ι)))).map
            (algebraMap _ (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M k))) ≃ₐ[k]
        ⨁ n, ((TopCat.of M).singularCohomology
          (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type),
      ∀ y, Φ (Ideal.Quotient.mk _ y) = forget _ M k y :=
  have := h.free_singularHomology hσ hσG k hξ hiso
  have := h.finite_singularHomology hσ hσG k hξ hiso
  ⟨quotientEquivOfSurjectiveForget (h.surjective_forget hσ hσG k ι hξ hiso),
    quotientEquivOfSurjectiveForget_mk _⟩

end Isolated

/-! ### Characteristic zero -/

section CharZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

section Surjective

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (K : Type u) [Field K] [CharZero K]
  {ι : Type u} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  (φ : (ι → sphere (0 : ℂ) 1) →* G) (hφ : Continuous φ)
  (hφM : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x)

include h hσ hσG hφ hφM

/-- **Every rational class of a Hamiltonian torus manifold is the restriction of an equivariant
class.** Let a compact Lie group `G` act smoothly by symplectomorphisms of a compact manifold `M`,
with a moment map, and let the torus `T = (S¹)^ι` act on `M` through a continuous homomorphism to
`G`. Over every field `K` of characteristic zero, the forgetful homomorphism
`H_T^*(M; K) → H^*(M; K)` is surjective. -/
theorem surjective_forget_of_charZero :
    Function.Surjective (forget (ι → sphere (0 : ℂ) 1) M K) :=
  (surjective_forget_iff (Classical.arbitrary _)).2
    (h.surjective_singularCohomologyMap_fiberInclusion_of_charZero hσ hσG K φ hφ hφM _)

end Surjective

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
  (hσG : ∀ (a : G) (x : M) (u v : TangentSpace I' x),
    σ.eval₂ (a • x) (mfderiv I' I' (a • ·) x u) (mfderiv I' I' (a • ·) x v) = σ.eval₂ x u v)
  (K : Type) [Field K] [CharZero K]
  {ι : Type} [Finite ι] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  (φ : (ι → sphere (0 : ℂ) 1) →* G) (hφ : Continuous φ)
  (hφM : ∀ (t : ι → sphere (0 : ℂ) 1) (x : M), t • x = φ t • x)

include h hσ hσG hφ hφM

/-- **The rational equivariant cohomology of a Hamiltonian torus manifold is free.** Under the
hypotheses of `TauCeti.SmoothTwoForm.IsMomentMap.surjective_forget_of_charZero`, the equivariant
cohomology `H_T^*(M; K)` is a free module over `H^*(BT; K)`. -/
theorem free_equivariantCohomology_of_charZero :
    Module.Free (EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) K)
      (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M K) :=
  have := FiniteCWType.of_isManifold M I'
  have (d : ℕ) : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) d).obj
      (𝟙_ (ModuleCat.{0} K))).obj (TopCat.of M)) :=
    finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) d
  free_of_surjective_forget (h.surjective_forget_of_charZero hσ hσG K φ hφ hφM)

/-- **The rational cohomology of a Hamiltonian torus manifold is its equivariant cohomology modulo
the linear classes.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsMomentMap.surjective_forget_of_charZero`, the forgetful homomorphism
induces an isomorphism of algebras from the quotient of `H_T^*(M; K)` by the ideal generated by the
classes `uᵢ ∈ H²(BT; K)` of the coordinate characters onto `H^*(M; K)`. -/
theorem exists_quotient_torusClass_algEquiv_of_charZero :
    ∃ Φ : (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M K ⧸
          (Ideal.span (Set.range (torusClass K (ι := ι)))).map
            (algebraMap _ (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M K))) ≃ₐ[K]
        ⨁ n, ((TopCat.of M).singularCohomology
          (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type),
      ∀ y, Φ (Ideal.Quotient.mk _ y) = forget _ M K y :=
  have := FiniteCWType.of_isManifold M I'
  have (d : ℕ) : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) d).obj
      (𝟙_ (ModuleCat.{0} K))).obj (TopCat.of M)) :=
    finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) d
  ⟨quotientEquivOfSurjectiveForget (h.surjective_forget_of_charZero hσ hσG K φ hφ hφM),
    quotientEquivOfSurjectiveForget_mk _⟩

end CharZero

end TauCeti.SmoothTwoForm.IsMomentMap
