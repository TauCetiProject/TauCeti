/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Grading
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Quasicentral.Basic
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Even quasicentral approximate units

Averaging under the grading preserves positivity and contractivity
(`TauCeti.StarGrading.evenPart_nonneg` and `TauCeti.StarGrading.norm_evenPart_le`).
For a grading-stable subalgebra,
`TauCeti.StarGrading.exists_mem_even_norm_mul_sub_lt_norm_commutator_lt`
gives an even positive contraction approximating the identity on a prescribed finite set
and approximately commuting with homogeneous graded derivations.
For a grading-stable ideal, `TauCeti.StarGrading.exists_seq_even_norm_mul_sub_lt_norm_commutator_lt`
gives an increasing sequence of even positive strict contractions in the ideal starting at zero,
with approximation bounds on prescribed finite subsets of the ideal and commutator bounds on
prescribed finite subsets of the algebra at each subsequent step.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Theorem 12.4.2.
* Nigel Higson, *On a technical theorem of Kasparov*, J. Funct. Anal. 73 (1987), 107–112.
-/

public section

open Filter Topology

namespace TauCeti.StarGrading

section Algebra

variable {E : Type*} [NonUnitalCStarAlgebra E] (γ : StarGrading E)

private theorem norm_average_lt {a b : E} {ε : ℝ} (ha : ‖a‖ < ε) (hb : ‖b‖ < ε) :
    ‖(2 : ℂ)⁻¹ • (a + γ b)‖ < ε := by
  rw [norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith [norm_add_le a (γ b), StarAlgEquiv.norm_map γ b]

private theorem norm_evenPart_mul_sub_lt {e b : E} {ε : ℝ} (h₁ : ‖e * b - b‖ < ε)
    (h₂ : ‖e * γ b - γ b‖ < ε) : ‖γ.evenPart e * b - b‖ < ε := by
  have h : γ.evenPart e * b - b = (2 : ℂ)⁻¹ • ((e * b - b) + (γ e * b - b)) := by
    rw [evenPart_apply, smul_mul_assoc, add_mul]
    module
  have h' : γ e * b - b = γ (e * γ b - γ b) := by simp
  rw [h, h']
  exact γ.norm_average_lt h₁ h₂

private theorem norm_evenPart_commutator_lt {e x : E} {ε : ℝ} (h₁ : ‖e * x - x * e‖ < ε)
    (h₂ : ‖e * γ x - γ x * e‖ < ε) : ‖γ.evenPart e * x - x * γ.evenPart e‖ < ε := by
  have h : γ.evenPart e * x - x * γ.evenPart e =
      (2 : ℂ)⁻¹ • ((e * x - x * e) + (γ e * x - x * γ e)) := by
    rw [evenPart_apply, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    module
  have h' : γ e * x - x * γ e = γ (e * γ x - γ x * e) := by simp
  rw [h, h']
  exact γ.norm_average_lt h₁ h₂

/-- The even part of an element of a grading-stable ⋆-subalgebra, as an element of it. -/
private noncomputable def evenPartIn (B : NonUnitalStarSubalgebra ℂ E) (hγ : ∀ b ∈ B, γ b ∈ B)
    (e : B) : B :=
  ⟨γ.evenPart e, by
    rw [evenPart_apply]
    exact SMulMemClass.smul_mem _ (add_mem e.property (hγ _ e.property))⟩

private theorem coe_evenPartIn (B : NonUnitalStarSubalgebra ℂ E) (hγ : ∀ b ∈ B, γ b ∈ B)
    (e : B) : (γ.evenPartIn B hγ e : E) = γ.evenPart e := (rfl)

private theorem tendsto_evenPartIn_mul {ι : Type*} {l : Filter ι} {e : ι → E}
    (B : NonUnitalStarSubalgebra ℂ E) (he : ∀ x ∈ B, Tendsto (fun i => e i * x) l (𝓝 x))
    (hγ : ∀ b ∈ B, γ b ∈ B) {b : E} (hb : b ∈ B) :
    Tendsto (fun i => γ.evenPart (e i) * b) l (𝓝 b) := by
  have h₃ := ((StarAlgEquiv.isometry γ).continuous.tendsto _).comp (he _ (hγ b hb))
  simp only [Function.comp_def, map_mul, apply_apply] at h₃
  have h := ((he b hb).add h₃).const_smul (2 : ℂ)⁻¹
  rw [show (2 : ℂ)⁻¹ • (b + b) = b by module] at h
  simpa only [evenPart_apply, smul_mul_assoc, add_mul] using h

variable [PartialOrder E] [StarOrderedRing E]

private theorem convex_even_contractions (B : NonUnitalStarSubalgebra ℂ E) :
    Convex ℝ {e : E | e ∈ B ∧ e ∈ γ.even ∧ 0 ≤ e ∧ ‖e‖ ≤ 1} := by
  have h := (B.toSubmodule.restrictScalars ℝ).convex.inter <|
    (γ.even.toSubmodule.restrictScalars ℝ).convex.inter <|
      (convex_Ici (0 : E)).inter (convex_closedBall (0 : E) 1)
  simpa only [Submodule.coe_restrictScalars, NonUnitalSubalgebra.coe_toSubmodule,
    NonUnitalStarSubalgebra.coe_toNonUnitalSubalgebra, Set.inter_def, Set.mem_Ici,
    Set.mem_ofPred_eq, SetLike.mem_coe, mem_closedBall_zero_iff] using h

/-- Along the even parts of the canonical approximate unit of a grading-stable subalgebra `B`,
the commutators with an element graded-deriving `B` converge weakly to `0`. -/
private theorem tendsto_toWeakSpace_evenPartIn (B : NonUnitalStarSubalgebra ℂ E)
    [IsClosed (B : Set E)] (hγ : ∀ b ∈ B, γ b ∈ B)
    (hmul : ∀ b : B, Tendsto (fun e => γ.evenPartIn B hγ e * b)
      (CStarAlgebra.approximateUnit B) (𝓝 b)) {d : E} (hd : γ.GradedDerives B d) :
    Tendsto (fun e : B => toWeakSpace ℂ E
        (d * γ.evenPartIn B hγ e - γ.evenPartIn B hγ e * d))
      (CStarAlgebra.approximateUnit B) (𝓝 (toWeakSpace ℂ E 0)) := by
  rcases gradedDerives_iff.mp hd with ⟨_, hB⟩ | ⟨_, hB⟩
  · exact B.tendsto_toWeakSpace_commutator hmul (σ := id) Function.surjective_id.denseRange
      (fun b => hB b b.property)
  · exact B.tendsto_toWeakSpace_commutator hmul (σ := fun b => ⟨γ b, hγ _ b.property⟩)
      (Function.Surjective.denseRange fun b =>
        ⟨⟨γ b, hγ _ b.property⟩, Subtype.ext (γ.apply_apply _)⟩)
      (fun b => hB b b.property)

/-- **Even approximate units which approximately commute with graded derivations.**
Let `B` be a closed
⋆-subalgebra of a graded C⋆-algebra which is stable under the grading. Given finitely many elements
`F` graded-deriving `B`, finitely many elements `H` of `B` and `ε > 0`, there is an even positive
contraction `e ∈ B` with `‖e * b - b‖ < ε` for `b ∈ H` and `‖e * d - d * e‖ < ε` for `d ∈ F`. -/
theorem exists_mem_even_norm_mul_sub_lt_norm_commutator_lt (B : NonUnitalStarSubalgebra ℂ E)
    [IsClosed (B : Set E)]
    (hγ : ∀ b ∈ B, γ b ∈ B) (F H : Finset E) (hF : ∀ d ∈ F, γ.GradedDerives B d)
    (hH : ∀ b ∈ H, b ∈ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ B, e ∈ γ.even ∧ 0 ≤ e ∧ ‖e‖ ≤ 1 ∧ (∀ b ∈ H, ‖e * b - b‖ < ε) ∧
      ∀ d ∈ F, ‖e * d - d * e‖ < ε := by
  let S : Set E := {e | e ∈ B ∧ e ∈ γ.even ∧ 0 ≤ e ∧ ‖e‖ ≤ 1}
  let f : B → B := γ.evenPartIn B hγ
  have hu := CStarAlgebra.increasingApproximateUnit B
  have := hu.neBot
  have hfS : ∀ᶠ e in CStarAlgebra.approximateUnit B, (f e : E) ∈ S := by
    filter_upwards [hu.eventually_nonneg, hu.eventually_norm] with e he0 he1
    have heB := (f e).property
    simp only [f, coe_evenPartIn] at heB ⊢
    exact ⟨heB, γ.evenPart_mem_even _, γ.evenPart_nonneg (by exact_mod_cast he0),
      (γ.norm_evenPart_le _).trans (by simpa using he1)⟩
  have hmul : ∀ b : B, Tendsto (fun e => f e * b) (CStarAlgebra.approximateUnit B) (𝓝 b) := by
    intro b
    apply tendsto_subtype_rng.mpr
    simp only [f, MulMemClass.coe_mul, coe_evenPartIn]
    exact γ.tendsto_evenPartIn_mul B (e := fun e : B => (e : E))
      (fun x hx => (continuous_subtypeVal.tendsto _).comp (hu.tendsto_mul_right ⟨x, hx⟩))
      hγ b.property
  let L : E →ₗ[ℝ] (F ⊕ H → E) := LinearMap.pi
    (Sum.elim (fun d : F => LinearMap.mulLeft ℝ (d : E) - LinearMap.mulRight ℝ (d : E))
      (fun b : H => LinearMap.mulRight ℝ (b : E)))
  have hL : ∀ e : E, L e =
      Sum.elim (fun d : F => (d : E) * e - e * d) (fun b : H => e * (b : E)) := fun e => by
    ext (d | b) <;> simp [L]
  let target : F ⊕ H → E := Sum.elim (fun _ => 0) (fun b : H => (b : E))
  have hweak : Tendsto (fun e : B => toWeakSpace ℂ (F ⊕ H → E) (L (f e)))
      (CStarAlgebra.approximateUnit B) (𝓝 (toWeakSpace ℂ (F ⊕ H → E) target)) := by
    simp only [hL]
    refine TauCeti.tendsto_toWeakSpace_pi_iff.mpr ?_
    rintro (⟨d, hd⟩ | ⟨b, hb⟩)
    · exact γ.tendsto_toWeakSpace_evenPartIn B hγ hmul (hF d hd)
    · exact ((toWeakSpaceCLM ℂ E).continuous.tendsto _).comp
        ((continuous_subtypeVal.tendsto _).comp (hmul ⟨b, hH b hb⟩))
  have hmem : target ∈ closure (L '' S) := by
    have h : toWeakSpace ℂ (F ⊕ H → E) target ∈
        closure (toWeakSpace ℂ (F ⊕ H → E) '' (L '' S)) :=
      mem_closure_of_tendsto hweak <| hfS.mono fun e he =>
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ he)
    rw [← ((γ.convex_even_contractions B).linear_image L).toWeakSpace_closure ℂ] at h
    exact (toWeakSpace ℂ _).injective.mem_set_image.mp h
  obtain ⟨_, ⟨e, he, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  rw [dist_pi_lt_iff hε] at hdist
  refine ⟨e, he.1, he.2.1, he.2.2.1, he.2.2.2, fun b hb => ?_, fun d hd => ?_⟩
  · simpa [target, hL, dist_eq_norm'] using hdist (.inr ⟨b, hb⟩)
  · have h := hdist (.inl ⟨d, hd⟩)
    simp only [target, hL, Sum.elim_inl, dist_zero_left] at h
    rwa [norm_sub_rev]

/-- For a closed ideal `I` stable under the grading `γ`, finite subsets `H n` of `I` and
arbitrary finite subsets `X n` of `E`, there is an increasing sequence with `v 0 = 0`. Each
`v n` belongs to `I`, is even and positive, and satisfies `‖v n‖ < 1`. At step `n + 1`,
`v (n + 1)` acts as a left identity on `H n` within `ε n` and commutes with every element of
`X n` within `η n`. -/
theorem exists_seq_even_norm_mul_sub_lt_norm_commutator_lt
    (I : TwoSidedIdeal E) [IsClosed (I : Set E)]
    (hI : ∀ a ∈ I, γ a ∈ I) (H X : ℕ → Finset E) (hH : ∀ n, ∀ b ∈ H n, b ∈ I) {ε η : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hη : ∀ n, 0 < η n) :
    ∃ v : ℕ → E, v 0 = 0 ∧ (∀ n, v n ∈ I ∧ v n ∈ γ.even ∧ 0 ≤ v n ∧ ‖v n‖ < 1) ∧
      (∀ n, v n ≤ v (n + 1)) ∧ (∀ n, ∀ b ∈ H n, ‖v (n + 1) * b - b‖ < ε n) ∧
      ∀ n, ∀ x ∈ X n, ‖v (n + 1) * x - x * v (n + 1)‖ < η n := by
  classical
  have hH' : ∀ n, ∀ b ∈ H n ∪ (H n).image γ, b ∈ I := by
    intro n b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hH n b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hI _ (hH n _ ha)
  obtain ⟨v, hv0, hv, hm, ha, hc⟩ := I.exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt _
    (fun n => X n ∪ (X n).image γ) hH' hε hη
  refine ⟨fun n => γ.evenPart (v n), by simp only [hv0, map_zero], fun n =>
    ⟨?_, γ.evenPart_mem_even _, γ.evenPart_nonneg (hv n).2.1,
      (γ.norm_evenPart_le _).trans_lt (hv n).2.2⟩, fun n => ?_, fun n b hb => ?_, fun n x hx => ?_⟩
  · dsimp only
    rw [I.mem_toNonUnitalStarSubalgebra.symm, evenPart_apply]
    exact SMulMemClass.smul_mem _ (add_mem (I.mem_toNonUnitalStarSubalgebra.mpr (hv n).1)
      (I.mem_toNonUnitalStarSubalgebra.mpr (hI _ (hv n).1)))
  · exact sub_nonneg.mp (by
      rw [← map_sub]
      exact γ.evenPart_nonneg (sub_nonneg.mpr (hm (Nat.le_succ n))))
  · exact γ.norm_evenPart_mul_sub_lt (ha n _ (Finset.mem_union_left _ hb))
      (ha n _ (Finset.mem_union_right _ (Finset.mem_image_of_mem γ hb)))
  · exact γ.norm_evenPart_commutator_lt (hc n _ (Finset.mem_union_left _ hx))
      (hc n _ (Finset.mem_union_right _ (Finset.mem_image_of_mem γ hx)))

end Algebra

end TauCeti.StarGrading
