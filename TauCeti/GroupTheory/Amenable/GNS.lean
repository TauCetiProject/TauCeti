/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import TauCeti.Analysis.CStarAlgebra.Action.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.GNS
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.GroupTheory.Amenable.Content
public import TauCeti.RepresentationTheory.Continuous.Unitary.MeanValue
public import TauCeti.Topology.ContinuousMap.Bounded.StarOrdered

/-!
# The GNS space of a mean on a discrete group

On a discrete group `G` a complex mean `M` is a positive functional on the C⋆-algebra `G →ᵇ ℂ` of
all bounded functions (`TauCeti.ComplexMean.toPositiveLinearMap`). Its GNS space
`M.toPositiveLinearMap.GNS` is the Hilbert space completion of `G →ᵇ ℂ` for the semi-inner product
`⟪u, v⟫ = M (conj u * v)`. When `M` is left invariant, left translation of functions extends to a
unitary representation of `G` on this space, the left regular representation
`TauCeti.ComplexMean.gnsRepresentation`. The class of the constant function `1` is an invariant unit
vector.

Positivity refers to the pointwise order on `G →ᵇ ℂ`. Like the order on `ℂ`, it is an instance only
after `open scoped ComplexOrder`, which files using this API need.

For a real mean `m` write `m(A)` for the value of its content `m.toContent` at `A ⊆ G`, and
`[1_A]` for the class of the indicator function of `A`. Then `⟪[1_A], [1_B]⟫ = m(A ∩ B)`, and
translation by `g` sends `[1_A]` to `[1_{g A}]`. So the function `x ↦ m(x A ∩ A)` is the diagonal
coefficient of `[1_A]`, and the invariant vector `[1]` shows that its mean is at least `m(A)²`.

## Main definitions

* `TauCeti.ComplexMean.toPositiveLinearMap`: a complex mean as a positive functional.
* `TauCeti.ComplexMean.gnsRepresentation`: the left regular representation on the GNS space.
* `TauCeti.Mean.gnsIndicator`: the class of an indicator function.

## Main results

* `TauCeti.ComplexMean.gnsRepresentation_def`: the left regular representation is the GNS
  implementing group of the translation action of `G` on `G →ᵇ ℂ`.
* `TauCeti.ComplexMean.isUnitary_gnsRepresentation`: the left regular representation is unitary.
* `TauCeti.Mean.inner_gnsIndicator`, `TauCeti.Mean.gnsRepresentation_gnsIndicator`: inner products
  and translates of the classes of indicator functions.
* `TauCeti.Mean.sq_toReal_toContent_le_apply_matrixCoeffComplexUCB`: the mean of
  `x ↦ m(x A ∩ A)` is at least `m(A)²`.

## References

* B. Bekka, P. de la Harpe, A. Valette, *Kazhdan's Property (T)*, Appendix G.1, for invariant means.
-/

public section

noncomputable section

open scoped BoundedContinuousFunction ComplexOrder InnerProductSpace Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

namespace ComplexMean

/-- A complex mean on a discrete group, as a positive functional on the C⋆-algebra `G →ᵇ ℂ` of all
bounded functions with the pointwise order. -/
def toPositiveLinearMap (M : ComplexMean G) : (G →ᵇ ℂ) →ₚ[ℂ] ℂ :=
  .mk₀ (M.toLinearMap ∘ₗ (ComplexUCB.discreteAlgEquiv G).symm.toLinearMap) fun f hf ↦
    M.apply_nonneg fun x ↦ by simpa using BoundedContinuousFunction.complex_le_def.1 hf x

/-- The positive functional of a complex mean has the same values as the mean. -/
@[simp]
theorem toPositiveLinearMap_apply (M : ComplexMean G) (f : G →ᵇ ℂ) :
    M.toPositiveLinearMap f = M ((ComplexUCB.discreteAlgEquiv G).symm f) :=
  (rfl)

/-- The cyclic vector of the GNS space of a mean, the class of the constant function `1`, is a unit
vector. -/
@[simp]
theorem norm_gnsVector (M : ComplexMean G) : ‖M.toPositiveLinearMap.gnsVector‖ = 1 :=
  M.toPositiveLinearMap.norm_gnsVector (by simp)

variable {M : ComplexMean G}

/-- The positive functional of a left-invariant mean is invariant under the translation action of
`G` on `G →ᵇ ℂ`. -/
theorem IsLeftInvariant.toPositiveLinearMap_ofMulActionBounded (hM : M.IsLeftInvariant) (g : G)
    (f : G →ᵇ ℂ) :
    M.toPositiveLinearMap (CStarAction.ofMulActionBounded G G g f) =
      M.toPositiveLinearMap f := by
  rw [CStarAction.ofMulActionBounded_self_apply, toPositiveLinearMap_apply,
    toPositiveLinearMap_apply, ComplexUCB.discreteAlgEquiv_symm_compContinuous_mulLeft,
    hM.apply_leftTranslation]

/-- The left regular representation on the GNS space of a left-invariant mean: `g` sends the class
of `f` to the class of the left translate `x ↦ f (g⁻¹ * x)`. -/
def gnsRepresentation (hM : M.IsLeftInvariant) :
    ContRepresentation ℂ G M.toPositiveLinearMap.GNS :=
  (CStarAction.ofMulActionBounded G G).gnsImplementingGroup
    hM.toPositiveLinearMap_ofMulActionBounded

/-- The left regular representation is the GNS implementing group of the translation action of `G`
on `G →ᵇ ℂ`, so the results on `CStarAction.gnsImplementingGroup` apply to it. -/
theorem gnsRepresentation_def (hM : M.IsLeftInvariant) :
    gnsRepresentation hM = (CStarAction.ofMulActionBounded G G).gnsImplementingGroup
      hM.toPositiveLinearMap_ofMulActionBounded :=
  (rfl)

/-- The left regular representation sends the class of `b` in the completion to the class of
`x ↦ b (g⁻¹ * x)`. -/
@[simp]
theorem gnsRepresentation_apply_coe (hM : M.IsLeftInvariant) (g : G)
    (b : M.toPositiveLinearMap.PreGNS) :
    gnsRepresentation hM g b =
      (M.toPositiveLinearMap.toPreGNS ((M.toPositiveLinearMap.ofPreGNS b).compContinuous
        (ContinuousMap.mulLeft g⁻¹)) : M.toPositiveLinearMap.GNS) := by
  rw [gnsRepresentation_def, CStarAction.gnsImplementingGroup_apply_coe,
    CStarAction.ofMulActionBounded_self_apply]

/-- The left regular representation sends the class of `f` to the class of `x ↦ f (g⁻¹ * x)`. -/
-- Not a simp lemma: `toGNS_apply` already rewrites the class map to the completion embedding.
theorem gnsRepresentation_toGNS (hM : M.IsLeftInvariant) (g : G) (f : G →ᵇ ℂ) :
    gnsRepresentation hM g (M.toPositiveLinearMap.toGNS f) =
      M.toPositiveLinearMap.toGNS (f.compContinuous (ContinuousMap.mulLeft g⁻¹)) := by
  simp [PositiveLinearMap.toGNS_apply]

/-- The left regular representation on the GNS space of a left-invariant mean is unitary. -/
theorem isUnitary_gnsRepresentation (hM : M.IsLeftInvariant) :
    (gnsRepresentation hM).IsUnitary :=
  (CStarAction.ofMulActionBounded G G).isUnitary_gnsImplementingGroup
    hM.toPositiveLinearMap_ofMulActionBounded

/-- The cyclic vector, the class of the constant function `1`, is invariant under the left regular
representation. -/
theorem gnsVector_mem_invariants (hM : M.IsLeftInvariant) :
    M.toPositiveLinearMap.gnsVector ∈ (gnsRepresentation hM).invariants :=
  (ContRepresentation.mem_invariants _).2 fun g ↦ by
    rw [PositiveLinearMap.gnsVector_eq_toGNS_one, gnsRepresentation_toGNS]
    exact congrArg M.toPositiveLinearMap.toGNS (BoundedContinuousFunction.ext fun x ↦ by simp)

end ComplexMean

namespace Mean

variable (m : Mean G)

/-- The class of the indicator function of `A` in the GNS space of a mean. -/
def gnsIndicator (A : Set G) : m.toComplexMean.toPositiveLinearMap.GNS :=
  m.toComplexMean.toPositiveLinearMap.toGNS <| Complex.ofRealCLM.compLeftContinuousBounded G
    (BoundedContinuousFunction.indicator A (isClopen_discrete A))

/-- The class of the indicator function of `A`, in terms of the class map of the GNS space. -/
theorem gnsIndicator_def (A : Set G) :
    m.gnsIndicator A = m.toComplexMean.toPositiveLinearMap.toGNS
      (Complex.ofRealCLM.compLeftContinuousBounded G
        (BoundedContinuousFunction.indicator A (isClopen_discrete A))) :=
  (rfl)

/-- The inner product of the classes of two indicator functions is the mean of the indicator
function of the intersection. -/
@[simp]
theorem inner_gnsIndicator (A B : Set G) :
    ⟪m.gnsIndicator A, m.gnsIndicator B⟫_ℂ = ((m.toContent (A ∩ B)).toReal : ℂ) := by
  rw [gnsIndicator_def, gnsIndicator_def, PositiveLinearMap.inner_toGNS,
    ComplexMean.toPositiveLinearMap_apply, toReal_toContent]
  trans m.toComplexMean (ComplexUCB.ofReal ((UCB.discreteAlgEquiv G).symm
    (BoundedContinuousFunction.indicator (A ∩ B) (isClopen_discrete _))))
  · refine congrArg m.toComplexMean (ComplexUCB.ext fun x ↦ ?_)
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  · rw [ComplexMean.apply_ofReal, toMean_toComplexMean]

/-- The class of the indicator function of `G` is the cyclic vector, the class of the constant
function `1`. -/
@[simp]
theorem gnsIndicator_univ :
    m.gnsIndicator Set.univ = m.toComplexMean.toPositiveLinearMap.gnsVector := by
  rw [gnsIndicator_def, PositiveLinearMap.gnsVector_eq_toGNS_one]
  exact congrArg m.toComplexMean.toPositiveLinearMap.toGNS
    (BoundedContinuousFunction.ext fun x ↦ by simp)

variable {m}

/-- The left regular representation sends the class of the indicator function of `A` to that of its
translate `g • A`. -/
@[simp]
theorem gnsRepresentation_gnsIndicator (hm : m.toComplexMean.IsLeftInvariant) (g : G)
    (A : Set G) :
    ComplexMean.gnsRepresentation hm g (m.gnsIndicator A) = m.gnsIndicator (g • A) := by
  rw [gnsIndicator_def, gnsIndicator_def, ComplexMean.gnsRepresentation_toGNS]
  refine congrArg m.toComplexMean.toPositiveLinearMap.toGNS
    (BoundedContinuousFunction.ext fun x ↦ ?_)
  by_cases h : g⁻¹ * x ∈ A
  · have h' : x ∈ g • A := Set.mem_smul_set_iff_inv_smul_mem.2 h
    simp [h, h']
  · have h' : x ∉ g • A := fun hx ↦ h (Set.mem_smul_set_iff_inv_smul_mem.1 hx)
    simp [h, h']

/-- The mean of `x ↦ m(x A ∩ A)` is at least `m(A)²`. This function is the diagonal coefficient of
the class of the indicator function of `A`, by `gnsRepresentation_gnsIndicator` and
`inner_gnsIndicator`. -/
theorem sq_toReal_toContent_le_apply_matrixCoeffComplexUCB (hm : m.toComplexMean.IsLeftInvariant)
    (A : Set G) :
    (((m.toContent A).toReal ^ 2 : ℝ) : ℂ) ≤
      m.toComplexMean ((ComplexMean.isUnitary_gnsRepresentation hm).matrixCoeffComplexUCB
        (fun _ ↦ continuous_of_discreteTopology) (m.gnsIndicator A) (m.gnsIndicator A)) := by
  have hπ := ComplexMean.isUnitary_gnsRepresentation hm
  have h := hπ.norm_inner_sq_le_apply_matrixCoeffComplexUCB
    (fun _ ↦ continuous_of_discreteTopology) hm (ComplexMean.gnsVector_mem_invariants hm)
    (ComplexMean.norm_gnsVector _) (m.gnsIndicator A)
  rwa [← gnsIndicator_univ, inner_gnsIndicator, Set.univ_inter, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg] at h

end Mean

end TauCeti
