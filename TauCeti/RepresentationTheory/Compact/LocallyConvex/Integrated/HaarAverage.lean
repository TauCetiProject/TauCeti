/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Invariants
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Banach
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# The Haar average of a strongly continuous representation

Let `G` be a compact group with a jointly continuous linear action `π` on a complete Hausdorff
locally convex space `E`, for instance a strongly continuous representation on a Banach space
(`ContRepresentation.continuous_apply_prod`). The Haar average `P v = ∫ g, π g v` is a continuous
projection of `E` onto the invariant vectors, which absorbs the action on both sides and commutes
with intertwining operators. For a representation continuous in the operator norm it is
`ContRepresentation.haarAverageMap`. Translations of function spaces are strongly continuous but
not continuous in the operator norm, so they need the version here.

The reflection `2 P - 1` is a continuous involution. Its `1`-eigenspace consists of the invariant
vectors and its `-1`-eigenspace of the vectors with average zero, so a statement about operators
commuting with an involution applies to the splitting of `E` into invariant vectors and vectors of
average zero. For the rotations of a circle factor, this is the splitting into the zeroth Fourier
mode and the sum of the others.

## Main definitions

* `ContRepresentation.locallyConvexHaarAverageMap`: the Haar average `P v = ∫ g, π g v`.
* `ContRepresentation.haarReflection`: the involution `2 P - 1`.

## Main results

* `ContRepresentation.isProj_locallyConvexHaarAverageMap`: `P` is a projection onto the invariant
  vectors.
* `ContRepresentation.apply_locallyConvexHaarAverageMap_apply`: `P` commutes with intertwining
  operators.
* `ContRepresentation.haarReflection_involutive`,
  `ContRepresentation.eigenspace_haarReflection_one`,
  `ContRepresentation.mem_eigenspace_haarReflection_neg_one_iff`: the involution `2 P - 1` and its
  eigenspaces.
* `ContRepresentation.bijective_restrictEigenspace_haarReflection_neg_one_iff`: when an
  intertwining operator is bijective on the vectors of average zero.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter III.
-/

public section

noncomputable section

open MeasureTheory TauCeti Module.End

namespace ContRepresentation

section LocallyConvex

variable {k G E : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup E] [Module k E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul k E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

variable (π : ContRepresentation k G E) (hπ : Continuous fun p : G × E ↦ π p.1 p.2)

/-- The **Haar average** `P v = ∫ g, π g v` of a jointly continuous action of a compact group on a
complete locally convex space: the integrated operator of the constant function `1`. -/
def locallyConvexHaarAverageMap : E →L[k] E :=
  locallyConvexIntegratedOperator π hπ 1

/-- The Haar average is the integrated operator of the constant function `1`. -/
theorem locallyConvexHaarAverageMap_def :
    locallyConvexHaarAverageMap π hπ = locallyConvexIntegratedOperator π hπ 1 :=
  (rfl)

/-- The Haar average absorbs the action on the left: `π g (P v) = P v`. -/
@[simp]
theorem apply_locallyConvexHaarAverageMap (g : G) (v : E) :
    π g (locallyConvexHaarAverageMap π hπ v) = locallyConvexHaarAverageMap π hπ v := by
  rw [locallyConvexHaarAverageMap, apply_locallyConvexIntegratedOperator, ContinuousMap.one_comp]

/-- The Haar average absorbs the action on the right: `P (π g v) = P v`. -/
@[simp]
theorem locallyConvexHaarAverageMap_apply_apply (g : G) (v : E) :
    locallyConvexHaarAverageMap π hπ (π g v) = locallyConvexHaarAverageMap π hπ v :=
  (DFunLike.congr_fun (locallyConvexIntegratedOperator_comp π hπ (f := 1) (by simp) g) v).trans
    (apply_locallyConvexHaarAverageMap π hπ g v)

/-- The Haar average of a vector is invariant. -/
theorem locallyConvexHaarAverageMap_mem_invariants (v : E) :
    locallyConvexHaarAverageMap π hπ v ∈ π.invariants :=
  fun g ↦ apply_locallyConvexHaarAverageMap π hπ g v

/-- The Haar average fixes exactly the invariant vectors. -/
theorem locallyConvexHaarAverageMap_apply_eq_self_iff {v : E} :
    locallyConvexHaarAverageMap π hπ v = v ↔ v ∈ π.invariants := by
  refine ⟨fun h ↦ h ▸ locallyConvexHaarAverageMap_mem_invariants π hπ v, fun hv ↦ ?_⟩
  have hconst : (⟨fun g ↦ (1 : C(G, k)) g • π g v, (1 : C(G, k)).continuous.smul
      (continuous_apply_of_continuous_apply_prod hπ v)⟩ : C(G, E)) = .const G v := by
    ext g
    simpa using hv g
  rw [locallyConvexHaarAverageMap, locallyConvexIntegratedOperator_apply, hconst,
    ContinuousMap.compactIntegral_const, probReal_univ, one_smul]

/-- The Haar average fixes the invariant vectors. -/
@[simp]
theorem locallyConvexHaarAverageMap_apply_of_mem_invariants {v : E} (hv : v ∈ π.invariants) :
    locallyConvexHaarAverageMap π hπ v = v :=
  (locallyConvexHaarAverageMap_apply_eq_self_iff π hπ).2 hv

/-- The Haar average is idempotent. -/
@[simp]
theorem locallyConvexHaarAverageMap_comp_self :
    (locallyConvexHaarAverageMap π hπ).comp (locallyConvexHaarAverageMap π hπ) =
      locallyConvexHaarAverageMap π hπ :=
  ContinuousLinearMap.ext fun v ↦ locallyConvexHaarAverageMap_apply_of_mem_invariants π hπ
    (locallyConvexHaarAverageMap_mem_invariants π hπ v)

/-- An invariant vector of average zero is zero. -/
theorem eq_zero_of_mem_invariants_of_locallyConvexHaarAverageMap_eq_zero {v : E}
    (hv : v ∈ π.invariants) (h0 : locallyConvexHaarAverageMap π hπ v = 0) : v = 0 :=
  (locallyConvexHaarAverageMap_apply_of_mem_invariants π hπ hv).symm.trans h0

/-- **The Haar average is a projection onto the invariant vectors.** -/
theorem isProj_locallyConvexHaarAverageMap :
    LinearMap.IsProj π.invariants (locallyConvexHaarAverageMap π hπ : E →ₗ[k] E) where
  map_mem := locallyConvexHaarAverageMap_mem_invariants π hπ
  map_id _ hv := (locallyConvexHaarAverageMap_apply_eq_self_iff π hπ).2 hv

/-- The range of the Haar average is the space of invariant vectors. -/
@[simp]
theorem range_locallyConvexHaarAverageMap :
    LinearMap.range (locallyConvexHaarAverageMap π hπ : E →ₗ[k] E) = π.invariants :=
  (isProj_locallyConvexHaarAverageMap π hπ).range

/-- **Haar averages commute with intertwining operators.** -/
theorem apply_locallyConvexHaarAverageMap_apply {F : Type*} [AddCommGroup F] [Module k F]
    [Module ℝ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul k F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [CompleteSpace F] [T2Space F]
    (ρ : ContRepresentation k G F) (hρ : Continuous fun p : G × F ↦ ρ p.1 p.2) (T : F →L[k] E)
    (hT : ∀ g x, T (ρ g x) = π g (T x)) (x : F) :
    T (locallyConvexHaarAverageMap ρ hρ x) = locallyConvexHaarAverageMap π hπ (T x) :=
  apply_locallyConvexIntegratedOperator_apply π hπ ρ hρ T hT 1 x

/-! ### The reflection in the invariant vectors -/

/-- The **Haar reflection** `2 P - 1`, for the Haar average `P`
(`ContRepresentation.locallyConvexHaarAverageMap`): the continuous involution fixing the invariant
vectors and negating the vectors of average zero. -/
def haarReflection : E →L[k] E :=
  2 * locallyConvexHaarAverageMap π hπ - 1

/-- The Haar reflection is `2 P - 1`, for the Haar average `P`. -/
theorem haarReflection_def :
    haarReflection π hπ = 2 * locallyConvexHaarAverageMap π hπ - 1 :=
  (rfl)

/-- The Haar reflection maps `v` to `2 P v - v`. -/
theorem haarReflection_apply (v : E) :
    haarReflection π hπ v = (2 : k) • locallyConvexHaarAverageMap π hπ v - v := by
  simp [haarReflection, two_mul, two_smul]

/-- The Haar reflection is an involution. -/
theorem haarReflection_involutive : Function.Involutive (haarReflection π hπ) := fun v ↦ by
  have hP : IsIdempotentElem (locallyConvexHaarAverageMap π hπ) :=
    locallyConvexHaarAverageMap_comp_self π hπ
  rw [← mul_apply_eq_comp, haarReflection, hP.two_mul_sub_one_mul_self, one_apply_eq_self]

/-- The `1`-eigenspace of the Haar reflection is the space of invariant vectors. -/
theorem eigenspace_haarReflection_one :
    eigenspace (haarReflection π hπ : Module.End k E) 1 = π.invariants := by
  ext v
  rw [mem_eigenspace_iff, one_smul, ContinuousLinearMap.coe_coe, haarReflection_apply,
    sub_eq_iff_eq_add, ← two_smul k v, smul_right_inj two_ne_zero,
    locallyConvexHaarAverageMap_apply_eq_self_iff]

/-- The `-1`-eigenspace of the Haar reflection consists of the vectors of average zero. -/
theorem mem_eigenspace_haarReflection_neg_one_iff {v : E} :
    v ∈ eigenspace (haarReflection π hπ : Module.End k E) (-1) ↔
      locallyConvexHaarAverageMap π hπ v = 0 := by
  rw [mem_eigenspace_iff, neg_one_smul, ContinuousLinearMap.coe_coe, haarReflection_apply,
    sub_eq_neg_self, smul_eq_zero, or_iff_right two_ne_zero]

/-- The action preserves the vectors of average zero, the `-1`-eigenspace of the Haar reflection. -/
theorem apply_mem_eigenspace_haarReflection_neg_one (g : G) {v : E}
    (hv : v ∈ eigenspace (haarReflection π hπ : Module.End k E) (-1)) :
    π g v ∈ eigenspace (haarReflection π hπ : Module.End k E) (-1) := by
  rw [mem_eigenspace_haarReflection_neg_one_iff] at hv ⊢
  rw [locallyConvexHaarAverageMap_apply_apply, hv]

section Intertwining

variable {F : Type*} [AddCommGroup F] [Module k F] [Module ℝ F] [UniformSpace F]
  [IsUniformAddGroup F] [ContinuousSMul k F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  [CompleteSpace F] [T2Space F] {π}
  {ρ : ContRepresentation k G F} (hρ : Continuous fun p : G × F ↦ ρ p.1 p.2) {B : E →L[k] F}

/-- An operator intertwining two actions intertwines their Haar reflections. -/
theorem comp_haarReflection_eq_haarReflection_comp (hB : ∀ g, B.comp (π g) = (ρ g).comp B) :
    B.comp (haarReflection π hπ) = (haarReflection ρ hρ).comp B := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, haarReflection_apply, map_sub, map_smul,
    apply_locallyConvexHaarAverageMap_apply ρ hρ π hπ B fun g ↦ DFunLike.congr_fun (hB g)]

/-- **Bijectivity on the vectors of average zero.** An operator `B` intertwining two actions of a
compact group restricts to a bijection between the vectors of average zero, the `-1`-eigenspaces of
the Haar reflections, if and only if its kernel consists of invariant vectors and its range
contains the vectors of average zero. -/
theorem bijective_restrictEigenspace_haarReflection_neg_one_iff
    (hB : ∀ g, B.comp (π g) = (ρ g).comp B) :
    Function.Bijective
        (B.restrictEigenspace (comp_haarReflection_eq_haarReflection_comp hπ hρ hB) (-1)) ↔
      (∀ x, B x = 0 → x ∈ π.invariants) ∧
        ∀ y, locallyConvexHaarAverageMap ρ hρ y = 0 → ∃ x, B x = y := by
  set P := locallyConvexHaarAverageMap π hπ
  have hP (x : E) : B (P x) = locallyConvexHaarAverageMap ρ hρ (B x) :=
    apply_locallyConvexHaarAverageMap_apply ρ hρ π hπ B (fun g ↦ DFunLike.congr_fun (hB g)) x
  -- Subtracting its average from a vector gives a vector of average zero.
  have hsub (x : E) : x - P x ∈ eigenspace (haarReflection π hπ : Module.End k E) (-1) := by
    rw [mem_eigenspace_haarReflection_neg_one_iff, map_sub, sub_eq_zero]
    exact ((locallyConvexHaarAverageMap_apply_eq_self_iff π hπ).2
      (locallyConvexHaarAverageMap_mem_invariants π hπ x)).symm
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun h ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · have h0 : (⟨x - P x, hsub x⟩ : eigenspace (haarReflection π hπ : Module.End k E) (-1)) = 0 :=
      h.1 (Subtype.ext (by simp [hP, hx]))
    exact (locallyConvexHaarAverageMap_apply_eq_self_iff π hπ).1
      (sub_eq_zero.1 congr(($h0 : E))).symm
  · obtain ⟨x, hx⟩ := h.2 ⟨y, (mem_eigenspace_haarReflection_neg_one_iff ρ hρ).2 hy⟩
    exact ⟨x, by simpa using congr(($hx : F))⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
    exact eq_zero_of_mem_invariants_of_locallyConvexHaarAverageMap_eq_zero π hπ
      (h.1 x (by simpa using congr(($hx : F))))
      ((mem_eigenspace_haarReflection_neg_one_iff π hπ).1 x.property)
  · have hy := (mem_eigenspace_haarReflection_neg_one_iff ρ hρ).1 y.property
    obtain ⟨x, hx⟩ := h.2 y hy
    exact ⟨⟨x - P x, hsub x⟩, Subtype.ext (by simp [hP, hx, hy])⟩

end Intertwining

/-- The Haar reflection commutes with every continuous linear endomorphism commuting with the
action. The endomorphism is a linear map with a continuity hypothesis, so that the lemma applies
directly to structures whose underlying map is a `LinearMap`, such as
`TauCeti.AlmostComplexStructure`. -/
theorem haarReflection_apply_comm {C : E →ₗ[k] E} (hC : Continuous C)
    (hCπ : ∀ g x, π g (C x) = C (π g x)) (v : E) :
    haarReflection π hπ (C v) = C (haarReflection π hπ v) := by
  have h := comp_haarReflection_eq_haarReflection_comp hπ hπ (B := ⟨C, hC⟩) fun g ↦
    ContinuousLinearMap.ext fun x ↦ by simp [hCπ]
  simpa using congr($h v).symm

end LocallyConvex

section Banach

variable {k G V : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [CompleteSpace V]
  (π : ContRepresentation k G V) (hπ : Continuous fun p : G × V ↦ π p.1 p.2)

/-- On a Banach space the Haar average is the Bochner integral of the orbit. -/
theorem locallyConvexHaarAverageMap_apply_eq_integral (v : V) :
    locallyConvexHaarAverageMap π hπ v = ∫ g, π g v ∂haarProb G := by
  simp [locallyConvexHaarAverageMap, locallyConvexIntegratedOperator_apply_eq_integral]

/-- For a representation continuous in the operator norm, the Haar average is
`ContRepresentation.haarAverageMap`. -/
theorem locallyConvexHaarAverageMap_eq_haarAverageMap [SMulCommClass ℝ k V] (hπ' : Continuous π) :
    locallyConvexHaarAverageMap π hπ = haarAverageMap π hπ' := by
  ext v
  rw [locallyConvexHaarAverageMap_apply_eq_integral, haarAverageMap_apply]

end Banach

end ContRepresentation
