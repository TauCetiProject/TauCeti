/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification
public import TauCeti.Geometry.Symplectic.Liouville.Floer.Continuation.Basic
import TauCeti.Geometry.Symplectic.Floer.Continuation.AlmostComplex.Manifold
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Liouville.AlmostComplex
import TauCeti.Geometry.Symplectic.Liouville.Floer.Breaking
import TauCeti.Order.Interval.Set.Infinite

/-!
# Compactified moduli spaces of continuation cylinders on Liouville completions

Let `M` be a completion of the Liouville domain `W ⊆ M` for the symplectic form `ω = dα`, with
radial coordinate `r = TauCeti.liouvilleRadialCoordinate Z W` on its cylindrical end, and let
`R ≥ 1`. Symplectic homology is the direct limit of the Floer homologies of Hamiltonians linear at
infinity as the slope grows. The maps of this direct system, from slope `a₀` to slope `a₁ ≥ a₀`,
count continuation cylinders for a homotopy `G(s, t)` from `H₀` to `H₁`, whose slope on `{r > R}`
does not decrease in `s`. This file compactifies the moduli spaces of these cylinders by broken
cylinders, although `M` is not compact.

By the maximum principle, a continuation cylinder between two loops in `{r ≤ R}` stays in
`{r ≤ R}` (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_isContinuationCylinder`).
This set is compact, so the construction for cylinders with values in a compact subset of an exact
manifold (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactification`) applies with
`Q = {r ≤ R}`, and it compactifies the space of all continuation cylinders, with no condition on
their values. The one-periodic orbits in `{r ≤ R}` are assumed to be nondegenerate at both ends, so
that there are finitely many. They are all one-periodic orbits if the slopes `a₀, a₁ ≠ 0` are not
periods of the radial field `X_r`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_le_of_periodic`), but this is not
assumed.

The data of the construction are collected in
`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`: the homotopy, the levels of the
action at its two ends, and a large tilt. They exist between any two Hamiltonians of slopes
`a₀ ≤ a₁`: take the continuation homotopy `H₀ + β(s) (H₁ - H₀)`
(`TauCeti.Floer.continuationHomotopy`), whose slope is `a₀ + β(s) (a₁ - a₀)`, and a homotopy of
almost complex structures that stay of contact type on `{r > R}`. The associativity of the
composition maps, and the description of the boundary as the union of their images, need no
condition at infinity and hold for these data by the results for exact manifolds.

No transversality is assumed, and nothing is said about gluing.

## Main results

In the namespace `TauCeti.IsLiouvilleCompletion`:

* `continuationCylinderSpace_setOf_liouvilleRadialCoordinate_le`: the continuation cylinders with
  values in `{r ≤ R}` are all continuation cylinders between two loops in `{r ≤ R}`.
* `isCompact_brokenContinuationSpace`: the compactified moduli space is compact.
* `isClosedEmbedding_brokenContinuationSpaceSourceComp`,
  `isClosedEmbedding_brokenContinuationSpaceTargetComp`: the composition maps, breaking over `-∞`
  and over `+∞`, are closed embeddings.
* `isClosed_brokenContinuationSpaceBoundary`: the boundary is closed.
* `isOpenEmbedding_continuationCylinderRecord`: the space of all continuation cylinders is an open
  subspace of the compactified moduli space.
* `exists_continuationHomotopy_eq_mul_add`,
  `exists_isTiltedFloerHomotopy_continuationHomotopy`: the data exist between any two Hamiltonians
  of slopes `a₀ ≤ a₁`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (continuation maps for Hamiltonians linear at infinity).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3 (continuation maps, compactness up to breaking).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3 (the moduli spaces of
  continuation cylinders and their boundary).
-/

public section

open Filter Function Set Topology Bundle
open scoped Manifold NNReal

namespace TauCeti.IsLiouvilleCompletion

open SmoothTwoForm Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {R : ℝ} {H₀ H₁ : ℝ → M → ℝ}

/-! ### All continuation cylinders -/

section NoEscape

variable {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → SmoothAlmostComplexStructure I M} {c d : ℝ × ℝ → ℝ}

/-- **The continuation cylinders with values in `{r ≤ R}` are all continuation cylinders** between
two loops in `{r ≤ R}`, for a homotopy of Hamiltonians `G_z = c(z) r + d(z)` on `{r > R}` whose
slope `c` is nondecreasing in `s`, and almost complex structures of contact type there. -/
theorem continuationCylinderSpace_setOf_liouvilleRadialCoordinate_le
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G))
    (hGlin : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      G z x = c z * liouvilleRadialCoordinate Z W x + d z)
    (hc : Differentiable ℝ c) (hcs : ∀ t, Monotone fun s ↦ c (s, t))
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞)
      (almostComplexInChartAt I β fun z ↦ (J z).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I β).target))
    (hJt : ∀ z, ω.Tames (J z))
    (hJc : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v])
    {x₀ x₁ : ℝ → M}
    (hx₀R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₀ t) ≤ R)
    (hx₁R : ∀ t ∈ Icc (0 : ℝ) 1, liouvilleRadialCoordinate Z W (x₁ t) ≤ R) :
    continuationCylinderSpace ω G (fun z ↦ (J z).almostComplexStructureAt)
        {x | liouvilleRadialCoordinate Z W x ≤ R} x₀ x₁ =
      continuationCylinderSpace ω G (fun z ↦ (J z).almostComplexStructureAt) univ x₀ x₁ := by
  ext u
  simp only [mem_continuationCylinderSpace, mem_univ, implies_true, and_true,
    and_iff_left_iff_imp]
  exact h.liouvilleRadialCoordinate_le_of_isContinuationCylinder hZ hR hG hGlin hc hcs hJ hJt hJc
    hx₀R hx₁R

end NoEscape

/-! ### The compactified moduli spaces -/

section Compactification

variable {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {ρ : ℝ≥0} {m : ℝ}
  {ι₀ ι₁ : Type*} {c₀ : ι₀ → ℝ} {c₁ : ι₁ → ℝ}

/-- Finiteness of the orbits in `{r ≤ R}` at an end of a homotopy. -/
private theorem finite_setOf_mem_periodicSolutions_of_isFloerEnd
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hF : h.isNondegenerate.IsFloerHomotopy ρ G J) {σ : EReal} {H' : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hE : IsFloerEnd ρ G J σ H' J')
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1 |
      ∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R}.Finite :=
  h.finite_setOf_mem_periodicSolutions_liouvilleRadialCoordinate_le hZ
    ((hF.contMDiff_of_isFloerEnd hE).of_le (by simp)) hnd

variable [Countable ι₀] [Countable ι₁]
  (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
  (hT : h.isNondegenerate.IsTiltedFloerHomotopy α ρ G J {x | liouvilleRadialCoordinate Z W x ≤ R}
    H₀ J₀ H₁ J₁ c₀ c₁ m)
  (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
    (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
  (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
    (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1) (x 0))

include hZ hnd₀ hnd₁

section

variable {p : floerCylinderSpace ω H₀ J₀ {x | liouvilleRadialCoordinate Z W x ≤ R}}
  {q : floerCylinderSpace ω H₁ J₁ {x | liouvilleRadialCoordinate Z W x ≤ R}}

/-- **The compactified moduli space of continuation cylinders on a Liouville completion is
compact**, in every index difference, if the one-periodic orbits in `{r ≤ R}` are nondegenerate at
both ends and there are countably many levels. -/
theorem isCompact_brokenContinuationSpace : IsCompact (hT.brokenContinuationSpace p q) :=
  hT.isCompact_brokenContinuationSpace
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.left hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.right hnd₁)

/-- **The composition maps breaking over `-∞` are closed embeddings**, for the compactified moduli
spaces of continuation cylinders on a Liouville completion, if the one-periodic orbits in `{r ≤ R}`
are nondegenerate at both ends. -/
theorem isClosedEmbedding_brokenContinuationSpaceSourceComp
    (z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ {x | liouvilleRadialCoordinate Z W x ≤ R} c z = z}) :
    IsClosedEmbedding (hT.brokenContinuationSpaceSourceComp p z q) :=
  hT.isClosedEmbedding_brokenContinuationSpaceSourceComp
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.left hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.right hnd₁) z

/-- **The composition maps breaking over `+∞` are closed embeddings**, for the compactified moduli
spaces of continuation cylinders on a Liouville completion, if the one-periodic orbits in `{r ≤ R}`
are nondegenerate at both ends. -/
theorem isClosedEmbedding_brokenContinuationSpaceTargetComp
    (z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ {x | liouvilleRadialCoordinate Z W x ≤ R} c z = z}) :
    IsClosedEmbedding (hT.brokenContinuationSpaceTargetComp p z q) :=
  hT.isClosedEmbedding_brokenContinuationSpaceTargetComp
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.left hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.right hnd₁) z

end

variable
  (hsep₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
    (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
        (∀ t, liouvilleRadialCoordinate Z W (y t) ≤ R) →
          exactLoopAction α.val H₀ x < exactLoopAction α.val H₀ y →
            ∃ i, c₀ i ∈ Ioo (exactLoopAction α.val H₀ x) (exactLoopAction α.val H₀ y))
  (hsep₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
    (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
      ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        (∀ t, liouvilleRadialCoordinate Z W (y t) ≤ R) →
          exactLoopAction α.val H₁ x < exactLoopAction α.val H₁ y →
            ∃ i, c₁ i ∈ Ioo (exactLoopAction α.val H₁ x) (exactLoopAction α.val H₁ y))

include hsep₀ hsep₁

/-- **The boundary is closed** in the compactified moduli space of continuation cylinders on a
Liouville completion, if moreover the levels separate the actions of the orbits in `{r ≤ R}` at each
end. It is the union of the images of the composition maps, by
`brokenContinuationSpaceBoundary_eq_iUnion_range` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`. -/
theorem isClosed_brokenContinuationSpaceBoundary
    {p : floerCylinderSpace ω H₀ J₀ {x | liouvilleRadialCoordinate Z W x ≤ R}}
    {q : floerCylinderSpace ω H₁ J₁ {x | liouvilleRadialCoordinate Z W x ≤ R}} :
    IsClosed (hT.brokenContinuationSpaceBoundary p q) :=
  hT.isClosed_brokenContinuationSpaceBoundary hsep₀ hsep₁
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.left hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT.toIsFloerHomotopy hT.right hnd₁)

/-- **The moduli space of all continuation cylinders is an open subspace of its compactification.**
Let `p` and `q` be stationary cylinders of the two ends in `{r ≤ R}`. On a Liouville completion, for
Hamiltonians of slope nondecreasing in `s` and almost complex structures of contact type on
`{r > R}`, if the one-periodic orbits in `{r ≤ R}` are nondegenerate at both ends and the levels
separate their actions, the map from the space of all continuation cylinders from the loop of `p` to
the loop of `q`, with no condition on their values, to the compactified space is an open embedding.
Its image is the complement of the boundary, by `range_continuationCylinderRecord` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy`. -/
theorem isOpenEmbedding_continuationCylinderRecord
    {J' : ℝ × ℝ → SmoothAlmostComplexStructure I M} {c d : ℝ × ℝ → ℝ}
    (hT' : h.isNondegenerate.IsTiltedFloerHomotopy α ρ G (fun z ↦ (J' z).almostComplexStructureAt)
      {x | liouvilleRadialCoordinate Z W x ≤ R} H₀ J₀ H₁ J₁ c₀ c₁ m)
    (hR : 1 ≤ R)
    (hGlin : ∀ z x, R < liouvilleRadialCoordinate Z W x →
      G z x = c z * liouvilleRadialCoordinate Z W x + d z)
    (hc : Differentiable ℝ c) (hcs : ∀ t, Monotone fun s ↦ c (s, t))
    (hJc : ∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J' z x v) = -α.val x ![v])
    (p : {z | ∀ c, floerCylinderFlow ω H₀ J₀ {x | liouvilleRadialCoordinate Z W x ≤ R} c z = z})
    (q : {z | ∀ c, floerCylinderFlow ω H₁ J₁ {x | liouvilleRadialCoordinate Z W x ≤ R} c z = z}) :
    IsOpenEmbedding (hT'.continuationCylinderRecord p q ∘ Homeomorph.setCongr
      (h.continuationCylinderSpace_setOf_liouvilleRadialCoordinate_le hZ hR hT'.contMDiff hGlin hc
        hcs hT'.contDiffOn (fun z ↦ h.isNondegenerate.tames_iff.2 (hT'.tames z)) hJc
        (fun t _ ↦ (mem_floerCylinderSpace.1 p.val.property).2 (0, t))
        fun t _ ↦ (mem_floerCylinderSpace.1 q.val.property).2 (0, t)).symm) :=
  (hT'.isOpenEmbedding_continuationCylinderRecord p q
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT'.toIsFloerHomotopy hT'.left hnd₀)
    (h.finite_setOf_mem_periodicSolutions_of_isFloerEnd hZ hT'.toIsFloerHomotopy hT'.right hnd₁)
    hsep₀ hsep₁).comp (Homeomorph.isOpenEmbedding _)

end Compactification

/-! ### Homotopies between Hamiltonians of different slopes -/

section Slope

variable {a₀ a₁ : ℝ} {b₀ b₁ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- **The continuation homotopy between Hamiltonians of slopes `a₀ ≤ a₁` has nondecreasing slope.**
If `H₀ = a₀ r + b₀(t)` and `H₁ = a₁ r + b₁(t)` on `{r > R}`, then on `{r > R}` the homotopy
`H₀ + β(s) (H₁ - H₀)` is `c(z) r + d(z)` for a smooth slope `c`, nondecreasing in `s`. -/
theorem exists_continuationHomotopy_eq_mul_add
    (hlin₀ : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      H₀ t x = a₀ * liouvilleRadialCoordinate Z W x + b₀ t)
    (hlin₁ : ∀ t x, R < liouvilleRadialCoordinate Z W x →
      H₁ t x = a₁ * liouvilleRadialCoordinate Z W x + b₁ t) (ha : a₀ ≤ a₁) :
    ∃ c d : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) c ∧ (∀ t, Monotone fun s ↦ c (s, t)) ∧
      ∀ z x, R < liouvilleRadialCoordinate Z W x →
        continuationHomotopy H₀ H₁ z x = c z * liouvilleRadialCoordinate Z W x + d z := by
  refine ⟨fun z ↦ a₀ + Real.smoothTransition z.1 * (a₁ - a₀),
    fun z ↦ b₀ z.2 + Real.smoothTransition z.1 * (b₁ z.2 - b₀ z.2),
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const),
    fun _ ↦ (Real.smoothTransition.monotone.mul_const (sub_nonneg.2 ha)).const_add a₀,
    fun z x hx ↦ ?_⟩
  rw [continuationHomotopy_def, hlin₀ _ x hx, hlin₁ _ x hx]
  ring

/-- Finitely many levels avoid and separate the actions of the one-periodic orbits in `{r ≤ R}`, if
these are nondegenerate. -/
private theorem exists_finite_separating_exactLoopAction_of_le
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) {H' : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H'))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    ∃ C : Set ℝ, C.Finite ∧
      (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
        (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
          ∀ i : C, (i : ℝ) ≠ exactLoopAction α.val H' x) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
        (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
          ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
            (∀ t, liouvilleRadialCoordinate Z W (y t) ≤ R) →
              exactLoopAction α.val H' x < exactLoopAction α.val H' y →
                ∃ i : C,
                  (i : ℝ) ∈ Ioo (exactLoopAction α.val H' x) (exactLoopAction α.val H' y) := by
  obtain ⟨C, hC, hav, hsep⟩ :=
    (h.finite_setOf_mem_periodicSolutions_liouvilleRadialCoordinate_le hZ hH
      hnd).exists_finite_separating_exactLoopAction α H'
  refine ⟨C, hC, fun x hx hxR i he ↦ hav x ⟨hx, hxR⟩ (he ▸ i.property),
    fun x hx hxR y hy hyR hxy ↦ ?_⟩
  obtain ⟨i, hi, hi'⟩ := hsep x ⟨hx, hxR⟩ y ⟨hy, hyR⟩ hxy
  exact ⟨⟨i, hi⟩, hi'⟩

variable {J₀ J₁ : ℝ → SmoothAlmostComplexStructure I M}

/-- **Homotopies of Floer data on a Liouville completion exist.** Let `R > 1`, and let `H₀` and `H₁`
be smooth time-dependent Hamiltonians whose one-periodic orbits in `{r ≤ R}` are nondegenerate. Let
`J₀` and `J₁` be jointly smooth families of almost complex structures, tamed by `ω` and of contact
type on `{r > R}`. Then there are a homotopy `J` from `J₀` to `J₁` of contact type on `{r > R}`, and
finite sets of levels `C₀` and `C₁` that separate the actions of the orbits in `{r ≤ R}` of `H₀` and
of `H₁`, such that the continuation homotopy from `H₀` to `H₁`, with `J` and these levels, satisfies
`TauCeti.SmoothTwoForm.IsNondegenerate.IsTiltedFloerHomotopy` for every large tilt `m`. In
particular `J` is tame and no level is the action of an orbit in `{r ≤ R}`.

The Hamiltonians need not be linear at infinity here. If they are, of slopes `a₀ ≤ a₁`, the
continuation homotopy has nondecreasing slope by
`TauCeti.IsLiouvilleCompletion.exists_continuationHomotopy_eq_mul_add`, so that
`TauCeti.IsLiouvilleCompletion.isOpenEmbedding_continuationCylinderRecord` applies. -/
theorem exists_isTiltedFloerHomotopy_continuationHomotopy
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 < R)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H₁))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1) (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
        IsNondegenerateFixedPt I
          (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1) (x 0))
    (hJ₀ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₀ p.1).toEndomorphism p.2)))
    (hJ₁ : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ p.1).toEndomorphism p.2)))
    (hJt₀ : ∀ t, ω.Tames (J₀ t)) (hJt₁ : ∀ t, ω.Tames (J₁ t))
    (hJc₀ : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J₀ t x v) = -α.val x ![v])
    (hJc₁ : ∀ t x, R < liouvilleRadialCoordinate Z W x → ∀ v,
      mvfderiv I (liouvilleRadialCoordinate Z W) x (J₁ t x v) = -α.val x ![v]) :
    ∃ J : ℝ × ℝ → SmoothAlmostComplexStructure I M,
      (∀ z x, R < liouvilleRadialCoordinate Z W x → ∀ v,
        mvfderiv I (liouvilleRadialCoordinate Z W) x (J z x v) = -α.val x ![v]) ∧
      ∃ C₀ C₁ : Set ℝ, C₀.Finite ∧ C₁.Finite ∧
        (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
          (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
            ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
              (∀ t, liouvilleRadialCoordinate Z W (y t) ≤ R) →
                exactLoopAction α.val H₀ x < exactLoopAction α.val H₀ y →
                  ∃ i : C₀, (i : ℝ) ∈
                    Ioo (exactLoopAction α.val H₀ x) (exactLoopAction α.val H₀ y)) ∧
        (∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          (∀ t, liouvilleRadialCoordinate Z W (x t) ≤ R) →
            ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
              (∀ t, liouvilleRadialCoordinate Z W (y t) ≤ R) →
                exactLoopAction α.val H₁ x < exactLoopAction α.val H₁ y →
                  ∃ i : C₁, (i : ℝ) ∈
                    Ioo (exactLoopAction α.val H₁ x) (exactLoopAction α.val H₁ y)) ∧
        ∃ (ρ : ℝ≥0) (m₀ : ℝ), ∀ m > m₀, h.isNondegenerate.IsTiltedFloerHomotopy α ρ
          (continuationHomotopy H₀ H₁) (fun z ↦ (J z).almostComplexStructureAt)
          {x | liouvilleRadialCoordinate Z W x ≤ R} H₀ (fun t ↦ (J₀ t).almostComplexStructureAt)
          H₁ (fun t ↦ (J₁ t).almostComplexStructureAt) ((↑) : C₀ → ℝ) ((↑) : C₁ → ℝ) m := by
  have hω := h.isNondegenerate
  -- The homotopy of almost complex structures, relative to a compatible one of contact type.
  obtain ⟨Jb, hJb, hJbc⟩ := h.exists_compatible_mvfderiv_apply_eq_neg hZ hR
  obtain ⟨ρ, hρ, h₀, h₁⟩ := hω.exists_isFloerHomotopy
    (contMDiff_uncurry_continuationHomotopy hH₀ hH₁)
    (fun s hs t ↦ funext (continuationHomotopy_of_nonpos (z := (s, t)) hs))
    (fun s hs t ↦ funext (continuationHomotopy_of_one_le (z := (s, t)) hs))
    (hJb.contDiffOn_almostComplexInChartAt_continuationAlmostComplex J₀ J₁ hJt₀ hJt₁ hJ₀ hJ₁)
    (J₀ := fun t ↦ (J₀ t).almostComplexStructureAt) (J₁ := fun t ↦ (J₁ t).almostComplexStructureAt)
    (fun s hs t ↦ by rw [hJb.continuationAlmostComplex_of_nonpos J₀ J₁ hJt₀ hJt₁ (z := (s, t)) hs])
    (fun s hs t ↦ by rw [hJb.continuationAlmostComplex_of_one_le J₀ J₁ hJt₀ hJt₁ (z := (s, t)) hs])
    fun z ↦ hω.tames_iff.1 (hJb.tames_continuationAlmostComplex J₀ J₁ hJt₀ hJt₁ z)
  -- Finitely many levels avoid and separate the actions at each end.
  obtain ⟨C₀, hC₀, hav₀, hsep₀⟩ :=
    h.exists_finite_separating_exactLoopAction_of_le hZ (hH₀.of_le (by simp)) hnd₀
  obtain ⟨C₁, hC₁, hav₁, hsep₁⟩ :=
    h.exists_finite_separating_exactLoopAction_of_le hZ (hH₁.of_le (by simp)) hnd₁
  exact ⟨hJb.continuationAlmostComplex J₀ J₁ hJt₀ hJt₁, fun z x hx ↦
    hJb.mvfderiv_continuationAlmostComplex_apply_eq_neg J₀ J₁ hJt₀ hJt₁ (hJbc x hx)
      (fun t ↦ hJc₀ t x hx) (fun t ↦ hJc₁ t x hx) z, C₀, C₁, hC₀, hC₁, hsep₀, hsep₁, ρ,
    hρ.exists_forall_isTiltedFloerHomotopy ⟨.inl rfl, h₀.1, h₀.2⟩ ⟨.inr rfl, h₁.1, h₁.2⟩
      h.mextDeriv_eq (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R) hav₀ hav₁
      (by simpa using hC₀.isBounded) (by simpa using hC₁.isBounded)⟩

end Slope

end TauCeti.IsLiouvilleCompletion
