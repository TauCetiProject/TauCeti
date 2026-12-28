/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Algebra.Group.Action.Pointwise.Finset
import TauCeti.Analysis.InnerProductSpace.Adjoint.Contraction
import TauCeti.Analysis.Normed.Group.FiniteSum
import TauCeti.GroupTheory.Amenable.Foelner
import TauCeti.MeasureTheory.Group.Foelner.Basic

/-!
# The Følner mean ergodic theorem

Let `π` be a unitary representation of a group `G` on a Hilbert space `H`, and let `F i ⊆ G` be
finite sets forming a left Følner family along a filter `l`: `|gF i ∆ F i| / |F i| → 0` for every
`g`. Then for every `v ∈ H`

```text
|F i|⁻¹ ∑_{g ∈ F i} π(g⁻¹) v ⟶ P v        in norm,
```

where `P` is the orthogonal projection onto the invariant vectors.

The inverse makes `g ↦ π(g⁻¹)` reverse products, and this is all that is used: the theorem is proved
for a representation `ρ` by contractions of the opposite `Mᵐᵒᵖ` of a left cancellative monoid `M`,
with averages `|F i|⁻¹ ∑_{m ∈ F i} ρ(m) v`. Besides groups this covers the powers of a single
contraction, averaged over finite sets of natural numbers.

The proof is von Neumann's. The averages of an invariant vector are constant. The orthogonal
complement of the invariant vectors is the closed span of the vectors `ρ(m) v - v`
(`ContRepresentation.orthogonal_invariants_eq_topologicalClosure`), and the average of such a vector
over `F i` has norm at most `‖v‖ |mF i ∆ F i| / |F i|`. The averages are contractions, so the set of
vectors whose averages tend to `0` is closed.

The argument adapts Mathlib's proof for the averages over `{0, …, N - 1}` of the powers of a single
contraction (`LinearMap.tendsto_birkhoffAverage_of_ker_subset_closure` and
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`) to Følner families.
`ContinuousLinearMap.tendsto_average_pow` generalises the latter theorem to other finite sets of
times.

## Main results

* `ContRepresentation.orthogonal_invariants_eq_topologicalClosure`: for a representation by
  contractions, the orthogonal complement of the invariant vectors is the closed span of the ranges
  of the operators `ρ(m) - 1`.
* `ContRepresentation.tendsto_average_op`: the mean ergodic theorem for a representation of `Mᵐᵒᵖ`
  by contractions.
* `ContRepresentation.IsUnitary.tendsto_foelner_average`: the Følner mean ergodic theorem for a
  unitary representation of a group; `ContRepresentation.IsUnitary.tendsto_addFoelner_average` is
  its form for an additive group.
* `ContinuousLinearMap.tendsto_average_pow`: averages of the powers of a contraction over finite
  sets of natural numbers.

## References

* Mathlib, `Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean` (von Neumann's mean ergodic theorem
  for a single contraction).
* D. Creutz, [*Ergodic Theory of Group
  Actions*](https://www.dcreutz.com/publications/Ergodic_Theory_of_Group_Actions.pdf), Theorem 12.2
  (for the Koopman representation of an ergodic action and a Følner sequence).
-/

public section

open Filter Finset MeasureTheory MulOpposite Topology
open scoped Pointwise symmDiff InnerProductSpace

/-! ## The orthogonal complement of the invariant vectors -/

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

namespace ContRepresentation

/-- **The complement of the invariant vectors.** For a representation `ρ` of a monoid by
contractions of a Hilbert space, the orthogonal complement of the invariant vectors is the closed
span of the ranges of the operators `ρ m - 1`. -/
theorem orthogonal_invariants_eq_topologicalClosure {M : Type*} [Monoid M]
    (ρ : ContRepresentation 𝕜 M H) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ρ.invariantsᗮ = (⨆ m, (ρ m - 1).range).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
  congr 1
  ext x
  simp only [Submodule.mem_iInf, ContinuousLinearMap.orthogonal_range_sub_one (hρ _),
    mem_invariants, LinearMap.mem_eqLocus]
  simp

/-! ## The mean ergodic theorem -/

section Monoid

variable {M ι : Type*} [Monoid M] [IsLeftCancelMul M] [DecidableEq M] {l : Filter ι}
  {F : ι → Finset M}

omit [CompleteSpace H] in
/-- Averages of `ρ m v - v` over finite sets with vanishing relative boundary tend to zero. -/
private theorem tendsto_average_op_apply_sub (ρ : ContRepresentation 𝕜 Mᵐᵒᵖ H)
    (hρ : ∀ m, ‖ρ m‖ ≤ 1)
    (hF : ∀ m : M, Tendsto (fun i ↦ (#((m • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0)) (m : M) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ n ∈ F i, ρ (op n) (ρ (op m) v - v)) l (𝓝 0) := by
  refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using (hF m).mul_const ‖v‖)
  have hv (n : M) : ‖ρ (op n) v‖ ≤ ‖v‖ := by simpa using (ρ (op n)).le_of_opNorm_le (hρ _) v
  have h := norm_sum_mul_left_sub_sum_le hv (F i) m
  simp only [op_mul, map_mul, mul_apply_eq_comp] at h
  simp only [map_sub, sum_sub_distrib]
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_mul_eq_mul_div, inv_mul_eq_div]
  gcongr

/-- **Mean ergodic theorem for a monoid of contractions.** Let `M` be a left cancellative monoid,
`ρ` a representation of `Mᵐᵒᵖ` by contractions of a Hilbert space, and `F i ⊆ M` finite sets,
eventually nonempty along `l`, with `|mF i ∆ F i| / |F i| → 0` for every `m`. Then the averages
`|F i|⁻¹ ∑ m ∈ F i, ρ m v` converge to the orthogonal projection of `v` onto the invariant
vectors. -/
theorem tendsto_average_op (ρ : ContRepresentation 𝕜 Mᵐᵒᵖ H) (hρ : ∀ m, ‖ρ m‖ ≤ 1)
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ m : M, Tendsto (fun i ↦ (#((m • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0)) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ m ∈ F i, ρ (op m) v) l
      (𝓝 (ρ.invariants.starProjection v)) := by
  set A : ι → H →L[𝕜] H := fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ m ∈ F i, ρ (op m) with hA
  have hAv (i : ι) (w : H) : A i w = (#(F i) : 𝕜)⁻¹ • ∑ m ∈ F i, ρ (op m) w := by simp [hA]
  have hA1 (i : ι) : ‖A i‖ ≤ 1 := by
    have h : ‖∑ m ∈ F i, ρ (op m)‖ ≤ #(F i) := by
      simpa using norm_sum_le_of_le (F i) fun m _ ↦ hρ (op m)
    rw [hA, norm_smul, norm_inv, RCLike.norm_natCast]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one
  -- The vectors whose averages tend to zero form a closed subspace.
  let N : Submodule 𝕜 H :=
    { carrier := {w | Tendsto (A · w) l (𝓝 0)}
      zero_mem' := by simpa using tendsto_const_nhds
      add_mem' := fun {a b} ha hb ↦ by simpa using ha.add hb
      smul_mem' := fun c w hw ↦ by simpa using hw.const_smul c }
  have hNc : IsClosed (N : Set H) := by
    have hequi : Equicontinuous fun i ↦ (A i : H → H) :=
      (LipschitzWith.uniformEquicontinuous (fun i ↦ (A i : H → H)) 1 fun i ↦
        (A i).lipschitzWith.weaken (hA1 i)).equicontinuous
    exact hequi.isClosed_setOfPred_tendsto continuous_const
  -- It contains the orthogonal complement of the invariant vectors.
  have hN : ρ.invariantsᗮ ≤ N := by
    rw [ρ.orthogonal_invariants_eq_topologicalClosure hρ]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun m ↦ ?_) hNc
    rintro _ ⟨w, rfl⟩
    simpa [N, hAv] using ρ.tendsto_average_op_apply_sub hρ hF m.unop w
  have h0 : Tendsto (A · (v - ρ.invariants.starProjection v)) l (𝓝 0) :=
    hN (Submodule.sub_starProjection_mem_orthogonal v)
  -- On an invariant vector the averages are eventually constant.
  have h1 : Tendsto (A · (ρ.invariants.starProjection v)) l
      (𝓝 (ρ.invariants.starProjection v)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne] with i hi
    have hinv := (mem_invariants _).1 (ρ.invariants.starProjection_apply_mem v)
    have hcard : (#(F i) : 𝕜) ≠ 0 := by exact_mod_cast hi.card_pos.ne'
    simp [hAv, hinv, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hcard]
  simpa only [map_sub, sub_add_cancel, zero_add, ← hAv] using h0.add h1

end Monoid

/-- **Mean ergodic theorem for an additive monoid of contractions**: `tendsto_average_op` for the
multiplicative form of a left cancellative additive monoid `A`, with finite sets in `A`. -/
theorem tendsto_average_op_ofAdd {A ι : Type*} [AddMonoid A] [IsLeftCancelAdd A] [DecidableEq A]
    {l : Filter ι} {F : ι → Finset A} (ρ : ContRepresentation 𝕜 (Multiplicative A)ᵐᵒᵖ H)
    (hρ : ∀ m, ‖ρ m‖ ≤ 1) (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ a : A, Tendsto (fun i ↦ (#((a +ᵥ F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0)) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ a ∈ F i, ρ (op (.ofAdd a)) v) l
      (𝓝 (ρ.invariants.starProjection v)) := by
  classical
  have h := ρ.tendsto_average_op (F := fun i ↦ (F i).map Multiplicative.ofAdd.toEmbedding) hρ
    (by simpa using hne) (fun m ↦ (hF m.toAdd).congr fun i ↦ by
      rw [card_map, card_smul_finset_map_symmDiff (a := m.toAdd)]
      simp [ofAdd_add]) v
  simpa using h

section Group

variable {G ι : Type*} [Group G] {l : Filter ι} {π : ContRepresentation 𝕜 G H}

/-- **The Følner mean ergodic theorem.** Let `π` be a unitary representation of a group `G` on a
Hilbert space and `F` a family of finite subsets of `G` that is Følner for left translation along
`l`. Then the averages `|F i|⁻¹ ∑ g ∈ F i, π g⁻¹ v` converge to the orthogonal projection of `v`
onto the invariant vectors. -/
theorem IsUnitary.tendsto_foelner_average [MeasurableSpace G] (hπ : IsUnitary π)
    {F : ι → Finset G} (hF : IsFoelner G Measure.count l fun i ↦ (F i : Set G)) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ g ∈ F i, π g⁻¹ v) l
      (𝓝 (π.invariants.starProjection v)) := by
  classical
  have hinv := π.invariants_restrict_of_surjective (f := (MulEquiv.inv' G).symm.toMonoidHom)
    (MulEquiv.inv' G).symm.surjective
  simpa [← hinv, restrict_apply] using
    (π.restrict (MulEquiv.inv' G).symm.toMonoidHom).tendsto_average_op
      (fun m ↦ (hπ.restrict _).norm_le_one m) (by simpa using hF.eventually_nonempty)
      hF.tendsto_card_smul_symmDiff_div_card v

/-- **The Følner mean ergodic theorem for an additive group.** Let `π` be a unitary representation
of the multiplicative form of an additive group `A` on a Hilbert space and `F` a family of finite
subsets of `A` that is Følner for left translation along `l`. Then the averages
`|F i|⁻¹ ∑ a ∈ F i, π (-a) v` converge to the orthogonal projection of `v` onto the invariant
vectors. -/
theorem IsUnitary.tendsto_addFoelner_average {A : Type*} [AddGroup A] [MeasurableSpace A]
    {π : ContRepresentation 𝕜 (Multiplicative A) H} (hπ : IsUnitary π) {F : ι → Finset A}
    (hF : IsAddFoelner A Measure.count l fun i ↦ (F i : Set A)) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ a ∈ F i, π (.ofAdd (-a)) v) l
      (𝓝 (π.invariants.starProjection v)) := by
  classical
  have hinv := π.invariants_restrict_of_surjective
    (f := (MulEquiv.inv' (Multiplicative A)).symm.toMonoidHom)
    (MulEquiv.inv' (Multiplicative A)).symm.surjective
  simpa [← hinv, restrict_apply] using
    (π.restrict (MulEquiv.inv' _).symm.toMonoidHom).tendsto_average_op_ofAdd
      (fun m ↦ (hπ.restrict _).norm_le_one m) (by simpa using hF.eventually_nonempty)
      hF.tendsto_card_vadd_symmDiff_div_card v

end Group

end ContRepresentation

/-- **Mean ergodic theorem along finite sets of times.** For a contraction `T` of a Hilbert space
and finite sets `F i ⊆ ℕ`, eventually nonempty along `l`, with `|(k + F i) ∆ F i| / |F i| → 0` for
every `k`, the averages `|F i|⁻¹ ∑ n ∈ F i, T ^ n v` converge to the orthogonal projection of `v`
onto the vectors fixed by `T`. -/
theorem ContinuousLinearMap.tendsto_average_pow {ι : Type*} {l : Filter ι} {F : ι → Finset ℕ}
    (T : H →L[𝕜] H) (hT : ‖T‖ ≤ 1) (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ k : ℕ, Tendsto (fun i ↦ (#((k +ᵥ F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0)) (v : H) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ n ∈ F i, (T ^ n) v) l
      (𝓝 ((T.eqLocus (1 : H →L[𝕜] H)).starProjection v)) := by
  let ρ : ContRepresentation 𝕜 (Multiplicative ℕ)ᵐᵒᵖ H :=
    .ofMonoidHom ((powersHom _ T).comp MulOpposite.opMulEquiv.symm.toMonoidHom)
  have hρ (m) : ρ m = T ^ m.unop.toAdd := by
    simp [ρ, ← ContRepresentation.toMonoidHom_apply]
  have hinv : ρ.invariants = T.eqLocus (1 : H →L[𝕜] H) := by
    ext w
    rw [ContRepresentation.mem_invariants, LinearMap.mem_eqLocus]
    refine ⟨fun h ↦ by simpa [hρ] using h (op (.ofAdd 1)), fun h m ↦ ?_⟩
    rw [hρ]
    induction m.unop.toAdd with
    | zero => simp
    | succ n ih => rwa [pow_succ, mul_apply_eq_comp, show T w = w from h]
  have hnorm (m) : ‖ρ m‖ ≤ 1 := by
    rw [hρ]
    rcases Nat.eq_zero_or_pos m.unop.toAdd with h | h
    · rw [h, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' T h).trans (pow_le_one₀ (norm_nonneg _) hT)
  simpa only [hinv, hρ, unop_op, toAdd_ofAdd] using ρ.tendsto_average_op_ofAdd hnorm hne hF v
