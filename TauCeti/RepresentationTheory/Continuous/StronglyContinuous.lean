/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Baire.Lemmas

/-!
# Strong continuity of continuous representations

A continuous representation `π` of a topological monoid is *strongly continuous* when every orbit
`g ↦ π g v` is continuous. This is weaker than continuity of `g ↦ π g` into the continuous linear
endomorphisms, which carry the topology of uniform convergence on bounded sets (the operator norm
topology on a normed space): translation by `ℝ` on `L²(ℝ)` is strongly continuous but not
continuous. In finite dimensions the two notions agree by Mathlib's `continuous_clm_apply`,
which is how finite-dimensional pieces of a strongly continuous representation become genuine
continuous representations.

## Main results

* `ContRepresentation.continuous_subrepresentation_apply` and
  `ContRepresentation.continuous_quotient_apply`: restriction to an invariant submodule and descent
  to the quotient by it preserve strong continuity.
* `ContRepresentation.exists_norm_le_of_isCompact`: the operators of a strongly continuous
  representation on a Banach space are uniformly bounded on compact sets.
* `ContRepresentation.exists_norm_apply_le_of_isCompact`: the same bound in the form
  `‖π g v‖ ≤ C * ‖v‖`, for a real Banach space and any normed scalar field.
* `ContRepresentation.continuous_subrepresentation_of_finiteDimensional`: the restriction of a
  strongly continuous representation to a finite-dimensional invariant subspace is continuous.
* `ContRepresentation.exists_norm_apply_le_of_isCompact_of_baire`: the application bound
  over a Baire topological group with a possibly incomplete normed target.
-/

public section

namespace ContRepresentation

section StrongContinuity

variable {R G V : Type*} [Ring R] [Monoid G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  {π : ContRepresentation R G V} {W : Submodule R V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- Restricting a strongly continuous representation to an invariant submodule gives a strongly
continuous representation. -/
theorem continuous_subrepresentation_apply (hπ : ∀ v, Continuous fun g ↦ π g v) (w : W) :
    Continuous fun g ↦ subrepresentation π W hW g w := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  simpa only [Function.comp_def, coe_subrepresentation_apply] using hπ w

/-- Descending a strongly continuous representation to the quotient by an invariant submodule
gives a strongly continuous representation. -/
theorem continuous_quotient_apply (hπ : ∀ v, Continuous fun g ↦ π g v) (x : V ⧸ W) :
    Continuous fun g ↦ quotient π W hW g x := by
  obtain ⟨v, rfl⟩ := W.mkQ_surjective x
  simp only [Submodule.mkQ_apply, quotient_apply_mk]
  exact W.mkQL.continuous.comp (hπ v)

end StrongContinuity

section LocalBound

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V] {π : ContRepresentation 𝕜 G V}

/-- **Local uniform boundedness.** The operators of a strongly continuous representation on a
Banach space are uniformly bounded on every compact set, by the Banach–Steinhaus theorem. -/
theorem exists_norm_le_of_isCompact (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G}
    (hK : IsCompact K) : ∃ C, ∀ y ∈ K, ‖(π y : V →L[𝕜] V)‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun y : K ↦ (π y : V →L[𝕜] V)) fun v ↦ by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨C, fun y ↦ hC y y.property⟩
  exact ⟨C, fun y hy ↦ hC ⟨y, hy⟩⟩

end LocalBound

section LocalBoundReal

variable {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
  {π : ContRepresentation 𝕜 G V}

/-- **Local uniform boundedness, over `ℝ`.** The operators of a strongly continuous
representation on a real Banach space are uniformly bounded on every compact set. Unlike
`ContRepresentation.exists_norm_le_of_isCompact`, the scalar field `𝕜` may be any normed field
(for instance a trivially normed one): the operators are bounded as real-linear maps. -/
theorem exists_norm_apply_le_of_isCompact (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ g ∈ K, ∀ v, ‖π g v‖ ≤ C * ‖v‖ := by
  -- The continuity proof is stated for the additive map itself, so that the coercion lemma
  -- `AddMonoidHom.coe_toRealLinearMap` applies to `L`.
  let L (g : K) : V →L[ℝ] V :=
    (π g).toLinearMap.toAddMonoidHom.toRealLinearMap (by simpa using (π g).continuous)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) fun v ↦ by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hπ v).continuousOn
    exact ⟨C, fun g ↦ hC g g.property⟩
  refine ⟨max C 0, le_max_right _ _, fun g hg v ↦ ?_⟩
  calc ‖π g v‖ = ‖L ⟨g, hg⟩ v‖ := by simp [L]
    _ ≤ ‖L ⟨g, hg⟩‖ * ‖v‖ := (L ⟨g, hg⟩).le_opNorm v
    _ ≤ max C 0 * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((hC ⟨g, hg⟩).trans (le_max_left _ _)) (norm_nonneg v)

end LocalBoundReal

section BaireGroupBound
open Set

variable {𝕜 G V : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [BaireSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

/-- Strongly continuous group representations are norm-bounded on compact sets when the
group is Baire. This uses the topology of the group and also applies to incomplete targets. -/
theorem exists_norm_apply_le_of_isCompact_of_baire
    (hπ : ∀ v, Continuous fun g ↦ π g v) {K : Set G} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ g ∈ K, ∀ v, ‖π g v‖ ≤ C * ‖v‖ := by
  classical
  let L (g : G) : V →L[ℝ] V :=
    (π g).toLinearMap.toAddMonoidHom.toRealLinearMap (by simpa using (π g).continuous)
  have hL (g : G) (v : V) : L g v = π g v := by simp [L]
  let A (n : ℕ) := {g : G | ∀ v, ‖π g v‖ ≤ n * ‖v‖}
  have hclosed (n : ℕ) : IsClosed (A n) := by
    have hA : A n = ⋂ v, {g : G | ‖π g v‖ ≤ n * ‖v‖} := by
      ext g
      simp [A]
    rw [hA]
    exact isClosed_iInter fun v ↦ isClosed_le (hπ v).norm continuous_const
  have hcover : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖L g‖
    refine mem_iUnion.2 ⟨n, fun v ↦ ?_⟩
    rw [← hL]
    exact (L g).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let U (g : G) := (fun y ↦ x * g⁻¹ * y) ⁻¹' interior (A n)
  have hU (g : G) : IsOpen (U g) :=
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hself (g : G) : g ∈ U g := by simpa [U, mul_assoc] using hx
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU
    (fun g _ ↦ mem_iUnion.2 ⟨g, hself g⟩)
  let C (g : G) := ‖L (g * x⁻¹)‖ * (n : ℝ)
  have hc (g : G) : 0 ≤ C g := by dsimp [C]; positivity
  refine ⟨∑ g ∈ S, C g, Finset.sum_nonneg fun g _ ↦ hc g, fun y hy v ↦ ?_⟩
  obtain ⟨g, hg, hyU⟩ := mem_iUnion₂.1 (hS hy)
  have hA : x * g⁻¹ * y ∈ A n := interior_subset hyU
  have hmul : (g * x⁻¹) * (x * g⁻¹ * y) = y := by simp [mul_assoc]
  calc
    ‖π y v‖ = ‖L (g * x⁻¹) (π (x * g⁻¹ * y) v)‖ := by
      rw [hL, ← mul_apply_eq_comp, ← map_mul, hmul]
    _ ≤ ‖L (g * x⁻¹)‖ * ‖π (x * g⁻¹ * y) v‖ := (L _).le_opNorm _
    _ ≤ ‖L (g * x⁻¹)‖ * ((n : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hA v) (norm_nonneg (L (g * x⁻¹)))
    _ = C g * ‖v‖ := (mul_assoc _ _ _).symm
    _ ≤ (∑ g ∈ S, C g) * ‖v‖ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun z _ ↦ hc z) hg) (norm_nonneg v)

end BaireGroupBound

section FiniteDimensional

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {W : Submodule 𝕜 V} {hW : ∀ g, ∀ v ∈ W, π g v ∈ W}

/-- Restricting a strongly continuous representation to a finite-dimensional invariant subspace
gives a representation that is continuous in the operator norm: on a finite-dimensional space,
strong and operator-norm continuity agree. -/
theorem continuous_subrepresentation_of_finiteDimensional (hπ : ∀ v, Continuous fun g ↦ π g v)
    [FiniteDimensional 𝕜 W] : Continuous (subrepresentation π W hW) :=
  continuous_clm_apply.2 (continuous_subrepresentation_apply hπ)

end FiniteDimensional

end ContRepresentation
