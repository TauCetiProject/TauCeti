/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Smooth
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Transitivity

/-!
# Cuspidal functions for a family of subgroups

Let `Γ` be a subgroup of `G × D` and let `N i` be a family of subgroups for which constant terms are
defined. A left `Γ`-invariant smooth function of finite level is *cuspidal* for the family when its
constant term along each `N i` vanishes. When `Γ` is the group of rational points of a reductive
group and the `N i` are the adelic points of the unipotent radicals of its proper rational parabolic
subgroups, these are the cuspidal functions in the usual sense; no growth or finiteness condition is
imposed here, so a cusp form is an automorphic form that is cuspidal.

The cuspidal functions form a complex subspace `cuspidalFunctions I Γ N`, stable under right
translation and under the enveloping algebra. A larger family imposes more conditions
(`cuspidalFunctions_le_comp`), and only the `Γ`-conjugacy classes of the subgroups matter
(`cuspidalFunctions_le_of_conj`): for a reductive group it is enough to test one parabolic subgroup
in each class of rational conjugacy. A member of the family may also be omitted when it contains
another member that its rational points normalise (`cuspidalFunctions_comp_eq_of_le`): for a
reductive group it is enough to test the maximal proper parabolic subgroups, which have the smallest
unipotent radicals.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4, p. 196.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {Γ : Subgroup (G × D)} {ι : Type*} {N : ι → Subgroup (G × D)}
  [∀ i, LocallyCompactSpace (N i)] [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

variable (I Γ N) in
/-- The left `Γ`-invariant smooth functions of finite level that are **cuspidal** for the family
`N`: those whose constant term along every `N i` vanishes. -/
def cuspidalFunctions : Submodule ℂ (leftInvariant I Γ) :=
  ⨅ i, LinearMap.ker (constantTerm I Γ (N i))

@[simp]
theorem mem_cuspidalFunctions_iff {f : leftInvariant I Γ} :
    f ∈ cuspidalFunctions I Γ N ↔ ∀ i, constantTerm I Γ (N i) f = 0 := by
  simp [cuspidalFunctions]

/-- Cuspidality in terms of the integrals `∫ f (n * g) dn` over `(Γ ∩ N i) \ N i`. -/
theorem mem_cuspidalFunctions_iff_forall_apply {f : leftInvariant I Γ} :
    f ∈ cuspidalFunctions I Γ N ↔ ∀ i g, Γ.constantTerm (N i) f.val.val g = 0 := by
  simp only [mem_cuspidalFunctions_iff, Subtype.ext_iff, funext_iff, coe_constantTerm,
    ZeroMemClass.coe_zero, Pi.zero_apply]

/-- Passing to a subfamily, or repeating members of the family, weakens the cuspidality
condition. -/
theorem cuspidalFunctions_le_comp {κ : Type*} (j : κ → ι) :
    cuspidalFunctions I Γ N ≤ cuspidalFunctions I Γ fun k ↦ N (j k) := fun _ hf ↦
  mem_cuspidalFunctions_iff.mpr fun k ↦ mem_cuspidalFunctions_iff.mp hf (j k)

/-- **Cuspidality depends only on `Γ`-conjugacy classes.** If every member of the family `N'` is
conjugate under `Γ` to a member of `N`, then functions cuspidal for `N` are cuspidal for `N'`. -/
theorem cuspidalFunctions_le_of_conj {κ : Type*} {N' : κ → Subgroup (G × D)}
    [∀ i, LocallyCompactSpace (N' i)] [∀ i, SecondCountableTopology (N' i)] [∀ i, T2Space (N' i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N' i))] [∀ i, CompactSpace (N' i ⧸ Γ.subgroupOf (N' i))]
    (h : ∀ k, ∃ i, ∃ γ ∈ Γ, (N i).map (MulAut.conj γ) = N' k) :
    cuspidalFunctions I Γ N ≤ cuspidalFunctions I Γ N' := by
  intro f hf
  rw [mem_cuspidalFunctions_iff_forall_apply] at hf ⊢
  intro k g
  obtain ⟨i, γ, hγ, hN⟩ := h k
  have hfg := Γ.constantTerm_mul_left_of_map_conj_eq (N i) (Subgroup.le_normalizer hγ) hN
    (adelicSmoothFunctions.continuous f.val).borel_measurable
    (mem_leftInvariant_iff.mp f.property γ hγ)
    (fun δ hδ ↦ mem_leftInvariant_iff.mp f.property δ hδ.1) (γ⁻¹ * g)
  rw [mul_inv_cancel_left] at hfg
  exact hfg.trans (hf i _)

/-- **Cuspidality passes to larger subgroups.** If every member of the family `N'` contains a member
`N i` of `N` normalised by `Γ ∩ N' k`, then functions cuspidal for `N` are cuspidal for `N'`, by
transitivity of constant terms. -/
theorem cuspidalFunctions_le_of_le {κ : Type*} {N' : κ → Subgroup (G × D)}
    [∀ i, LocallyCompactSpace (N' i)] [∀ i, SecondCountableTopology (N' i)] [∀ i, T2Space (N' i)]
    [∀ i, DiscreteTopology (Γ.subgroupOf (N' i))] [∀ i, CompactSpace (N' i ⧸ Γ.subgroupOf (N' i))]
    (h : ∀ k, ∃ i, N i ≤ N' k ∧ Γ ⊓ N' k ≤ Subgroup.normalizer (N i : Set (G × D))) :
    cuspidalFunctions I Γ N ≤ cuspidalFunctions I Γ N' := by
  intro f hf
  rw [mem_cuspidalFunctions_iff_forall_apply] at hf ⊢
  intro k
  obtain ⟨i, hi, hΓ⟩ := h k
  exact congrFun <| Γ.constantTerm_eq_zero_of_le hi hΓ
    (adelicSmoothFunctions.continuous f.val).borel_measurable
    (fun γ hγ ↦ mem_leftInvariant_iff.mp f.property γ hγ.1) (funext (hf i))

/-- **Cuspidality can be tested on the smallest subgroups of a family.** Let `j` select a subfamily
of `N` such that every member `N i` contains a selected member normalised by `Γ ∩ N i`. Then a
function is cuspidal for the subfamily exactly when it is cuspidal for `N`. -/
theorem cuspidalFunctions_comp_eq_of_le {κ : Type*} (j : κ → ι)
    (h : ∀ i, ∃ k, N (j k) ≤ N i ∧ Γ ⊓ N i ≤ Subgroup.normalizer (N (j k) : Set (G × D))) :
    cuspidalFunctions I Γ (fun k ↦ N (j k)) = cuspidalFunctions I Γ N :=
  (cuspidalFunctions_le_of_le h).antisymm (cuspidalFunctions_le_comp j)

/-- Constant functions other than zero are not cuspidal. -/
theorem algebraMap_mem_cuspidalFunctions_iff [Nonempty ι] {c : ℂ} :
    (⟨algebraMap ℂ _ c, algebraMap_mem_leftInvariant Γ c⟩ : leftInvariant I Γ) ∈
      cuspidalFunctions I Γ N ↔ c = 0 := by
  have hval : (algebraMap ℂ (adelicSmoothFunctions I G D) c).val = fun _ ↦ c := by
    rw [Subalgebra.coe_algebraMap, Pi.algebraMap_def, Algebra.algebraMap_self_apply]
  simp only [mem_cuspidalFunctions_iff_forall_apply, hval, Subgroup.constantTerm_const,
    forall_const]

/-- Cuspidal functions are stable under right translation. -/
theorem rightTranslate_mem_cuspidalFunctions {f : leftInvariant I Γ}
    (hf : f ∈ cuspidalFunctions I Γ N) (y : G × D) :
    ⟨rightTranslate I G D y f, rightTranslate_mem_leftInvariant f.property y⟩ ∈
      cuspidalFunctions I Γ N := by
  rw [mem_cuspidalFunctions_iff] at hf ⊢
  intro i
  rw [← rightTranslate_constantTerm, hf i, map_zero]

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open TauCeti.UniversalEnvelopingAlgebra

/-- Cuspidal functions are stable under the differentiated right action. -/
theorem derivedAction_mem_cuspidalFunctions {f : leftInvariant I Γ}
    (hf : f ∈ cuspidalFunctions I Γ N) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    ⟨derivedAction I G D X f, derivedAction_mem_leftInvariant f.property X⟩ ∈
      cuspidalFunctions I Γ N := by
  rw [mem_cuspidalFunctions_iff] at hf ⊢
  intro i
  rw [← derivedAction_constantTerm, hf i, map_zero]

/-- Cuspidal functions are stable under the enveloping algebra. -/
theorem representation_mem_cuspidalFunctions {f : leftInvariant I Γ}
    (hf : f ∈ cuspidalFunctions I Γ N)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    ⟨representation ℂ _ (adelicSmoothFunctions I G D) u f,
      representation_mem_leftInvariant f.property u⟩ ∈ cuspidalFunctions I Γ N := by
  rw [mem_cuspidalFunctions_iff] at hf ⊢
  intro i
  rw [← representation_constantTerm, hf i, map_zero]

end TauCeti.adelicSmoothFunctions
