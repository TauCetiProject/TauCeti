/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Quasicentral.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional.Decomposition
import TauCeti.Analysis.CStarAlgebra.Representation.Factorization
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Pi

/-!
# Quasicentral approximate units asymptotically invariant under automorphisms

Let `I` be a closed two-sided ideal of a C⋆-algebra `A` and let `τ i` be `⋆`-endomorphisms of `A`
mapping `I` onto `I`, for instance `⋆`-automorphisms preserving `I`. Then `I` has a quasicentral
approximate unit `e` with `τ i e - e → 0` in norm for every `i`. With finitely many of the `τ i` at
a time this gives the quasicentral approximate units used in equivariant KK-theory. No group
structure on the `τ i` is assumed.

The argument is the one for quasicentral approximate units: `τ i e - e` tends weakly to `0` along a
left approximate unit of `I`, because `τ i e` is again a left approximate unit and in a GNS
representation both converge strongly to the projection onto the essential subspace. Mazur's lemma
then gives convex combinations which are small in norm.

## Main declarations

* `NonUnitalStarAlgHom.tendsto_toWeakSpace_map_sub`: along a left approximate unit `e`,
  `σ e - e` tends weakly to `0` for a surjective `⋆`-endomorphism `σ`.
* `TwoSidedIdeal.tendsto_toWeakSpace_map_sub`: the same for a `⋆`-endomorphism mapping a closed
  two-sided ideal onto itself.
* `TwoSidedIdeal.exists_ge_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt`: a positive strict
  contraction in `I` above a given one which approximates a left identity on a finite subset of
  `I`, nearly commutes with a finite subset of `A` and is nearly fixed by finitely many of the
  `⋆`-endomorphisms.
* `TwoSidedIdeal.exists_isQuasicentralApproximateUnit_tendsto_map_sub`: a quasicentral approximate
  unit asymptotically invariant under an arbitrary family of them.
* `TwoSidedIdeal.exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt`: a
  monotone sequence with prescribed bounds at every step.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Section 20.1.
* G. G. Kasparov, *Equivariant KK-theory and the Novikov conjecture*, Invent. Math. 91 (1988),
  147–201, Lemma 1.4.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace NonUnitalStarAlgHom

variable {B ι : Type*} [NonUnitalCStarAlgebra B]

/-- Along a left approximate unit `e` of a C⋆-algebra, `σ e - e` tends weakly to `0` for every
surjective `⋆`-endomorphism `σ`. -/
theorem tendsto_toWeakSpace_map_sub (σ : B →⋆ₙₐ[ℂ] B) (hσ : Function.Surjective σ)
    {l : Filter ι} {e : ι → B} (he : ∀ x : B, Tendsto (fun i => e i * x) l (𝓝 x)) :
    Tendsto (fun i => toWeakSpace ℂ B (σ (e i) - e i)) l (𝓝 (toWeakSpace ℂ B 0)) := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  rw [TauCeti.CStarAlgebra.tendsto_toWeakSpace_iff_forall_positiveContinuousLinearMap]
  intro ω
  rw [map_zero]
  let π := ω.gnsNonUnitalStarAlgHom
  let ξ := ω.gnsNonUnitalVector
  have hvec : ∀ b : B, ⟪ξ, π b ξ⟫_ℂ = ω b := fun b => by simp [π, ξ]
  have hσe : ∀ x : B, Tendsto (fun i => σ (e i) * x) l (𝓝 x) := fun x => by
    obtain ⟨y, rfl⟩ := hσ x
    simpa only [Function.comp_def, map_mul] using ((map_continuous σ).tendsto y).comp (he y)
  have h := (π.tendsto_apply_starProjection_essentialSubspace hσe ξ).sub
    (π.tendsto_apply_starProjection_essentialSubspace he ξ)
  have hinner := (tendsto_const_nhds (x := ξ)).inner (𝕜 := ℂ) h
  simpa only [inner_sub_right, hvec, ← map_sub, sub_self, inner_zero_right] using hinner

end NonUnitalStarAlgHom

namespace TwoSidedIdeal

section WeakConvergence

variable {A F : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A)
  [hI : IsClosed (I : Set A)] [FunLike F A A] [NonUnitalAlgHomClass F ℂ A A] [StarHomClass F A A]

/-- Along a left approximate unit `e` of a closed two-sided ideal `I`, `τ e - e` tends weakly to
`0` in `A` for every `⋆`-endomorphism `τ` of `A` mapping `I` onto `I`. -/
theorem tendsto_toWeakSpace_map_sub (τ : F) (hτ : τ '' (I : Set A) = I)
    {l : Filter I.toNonUnitalStarSubalgebra}
    (hl : ∀ x : I.toNonUnitalStarSubalgebra, Tendsto (· * x) l (𝓝 x)) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra => toWeakSpace ℂ A (τ e - e)) l
      (𝓝 (toWeakSpace ℂ A 0)) := by
  let S := I.toNonUnitalStarSubalgebra
  have hS : ∀ a, a ∈ S ↔ a ∈ I := fun _ => I.mem_toNonUnitalStarSubalgebra
  let σ : S →⋆ₙₐ[ℂ] S := NonUnitalStarAlgHom.codRestrict
    ((NonUnitalStarAlgHom.ofClass τ).comp (NonUnitalStarSubalgebraClass.subtype S)) S
    fun x => (hS _).mpr <| hτ.subset <| Set.mem_image_of_mem τ <| (hS _).mp x.property
  have hσ : Function.Surjective σ := fun y => by
    obtain ⟨x, hx, hxy⟩ := hτ.superset ((hS _).mp y.property)
    exact ⟨⟨x, (hS _).mpr hx⟩, Subtype.ext hxy⟩
  exact S.toNonUnitalSubalgebra.toSubmodule.subtypeL.tendsto_toWeakSpace_comp
    (σ.tendsto_toWeakSpace_map_sub hσ (e := id) hl)

end WeakConvergence

variable {A F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (I : TwoSidedIdeal A) [hI : IsClosed (I : Set A)] [FunLike F A A]
  [NonUnitalAlgHomClass F ℂ A A] [StarHomClass F A A]

/-- Given a positive strict contraction `p` in a closed two-sided ideal `I`, a finite set `H` of
elements of `I`, a finite set `F` of elements of `A`, finitely many `⋆`-endomorphisms `τ i` of `A`
mapping `I` onto `I`, and `ε > 0`, there is a positive strict contraction `e ∈ I` above `p` with
`‖e * b - b‖ < ε` on `H`, `‖e * a - a * e‖ < ε` on `F` and `‖τ i e - e‖ < ε`. -/
theorem exists_ge_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt {ι : Type*} [Finite ι]
    (τ : ι → F) (hτ : ∀ i, τ i '' (I : Set A) = I) {p : A} (hpI : p ∈ I) (hp₀ : 0 ≤ p)
    (hp₁ : ‖p‖ < 1) (H F : Finset A) (hH : ∀ b ∈ H, b ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ I, p ≤ e ∧ ‖e‖ < 1 ∧ (∀ b ∈ H, ‖e * b - b‖ < ε) ∧
      (∀ a ∈ F, ‖e * a - a * e‖ < ε) ∧ ∀ i, ‖τ i e - e‖ < ε :=
  I.exists_ge_norm_mul_sub_lt_norm_commutator_lt_norm_apply_lt
    (fun i => (NonUnitalStarAlgHom.ofClass (τ i) : A →ₗ[ℂ] A).restrictScalars ℝ - .id)
    (fun i => I.tendsto_toWeakSpace_map_sub (τ i) (hτ i)
      (CStarAlgebra.increasingApproximateUnit _).tendsto_mul_right)
    hpI hp₀ hp₁ H F hH hε

/-- Every closed two-sided ideal `I` has a quasicentral approximate unit `e`, refining the canonical
one, such that `τ i e - e → 0` for each of a family of `⋆`-endomorphisms `τ i` mapping `I` onto
`I`. -/
theorem exists_isQuasicentralApproximateUnit_tendsto_map_sub {ι : Type*} (τ : ι → F)
    (hτ : ∀ i, τ i '' (I : Set A) = I) :
    ∃ l ≤ I.quasicentralApproximateUnit, I.IsQuasicentralApproximateUnit l ∧
      ∀ i, Tendsto (fun e => τ i e - e) l (𝓝 0) := by
  let g : A → ι → A := fun e i => τ i e - e
  let l := I.quasicentralApproximateUnit ⊓ Filter.comap g (𝓝 0)
  have : l.NeBot := by
    refine inf_neBot_iff.mpr fun {s} hs {t} ⟨u, hu, hut⟩ => ?_
    obtain ⟨e₀, he₀I, he₀₀, he₀₁, F, ε, hε, hsub⟩ := I.mem_quasicentralApproximateUnit_iff.mp hs
    obtain ⟨⟨J, δ⟩, hδ, hball⟩ :=
      (Topology.IsInducing.id.hasBasis_nhds_pi_dist (0 : ι → A)).mem_iff.mp hu
    obtain ⟨e, heI, hle, he₁, -, hcomm, hmap⟩ :=
      I.exists_ge_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt
        (fun i : J => τ i) (fun i => hτ i) he₀I he₀₀ he₀₁ ∅ F (by simp) (lt_min hε hδ)
    refine ⟨e, hsub ⟨heI, hle, he₁.le, fun a ha => (hcomm a ha).trans_le (min_le_left _ _)⟩,
      hut <| hball fun i hi => ?_⟩
    simpa only [g, id_eq, Pi.zero_apply, dist_zero_right] using
      (hmap ⟨i, hi⟩).trans_le (min_le_right _ _)
  exact ⟨l, inf_le_left,
    I.isQuasicentralApproximateUnit_quasicentralApproximateUnit.mono inf_le_left,
    tendsto_pi_nhds.mp <| tendsto_comap.mono_left inf_le_right⟩

/-- At step `n + 1`, the positive strict contraction `v (n + 1)` approximates a left identity on
`H n` within `ε n`, commutes with `X n` within `η n` and is fixed by the `⋆`-endomorphisms in `T n`
within `ζ n`. The sequence starts at zero and is increasing. -/
theorem exists_seq_monotone_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt
    (H X : ℕ → Finset A) (hH : ∀ n, ∀ b ∈ H n, b ∈ I) (T : ℕ → Finset F)
    (hT : ∀ n, ∀ τ ∈ T n, τ '' (I : Set A) = I) {ε η ζ : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hη : ∀ n, 0 < η n) (hζ : ∀ n, 0 < ζ n) :
    ∃ v : ℕ → A, v 0 = 0 ∧ (∀ n, v n ∈ I ∧ 0 ≤ v n ∧ ‖v n‖ < 1) ∧ Monotone v ∧
      (∀ n, ∀ b ∈ H n, ‖v (n + 1) * b - b‖ < ε n) ∧
      (∀ n, ∀ x ∈ X n, ‖v (n + 1) * x - x * v (n + 1)‖ < η n) ∧
      ∀ n, ∀ τ ∈ T n, ‖τ (v (n + 1)) - v (n + 1)‖ < ζ n := by
  obtain ⟨v, h0, hv, hm, h⟩ := I.exists_seq_monotone_of_forall_exists_ge
    (P := fun n w => (∀ b ∈ H n, ‖w * b - b‖ < ε n) ∧ (∀ x ∈ X n, ‖w * x - x * w‖ < η n) ∧
      ∀ τ ∈ T n, ‖τ w - w‖ < ζ n)
    fun n p hpI hp₀ hp₁ => by
      obtain ⟨e, heI, hle, he₁, happ, hcomm, hmap⟩ :=
        I.exists_ge_norm_mul_sub_lt_norm_commutator_lt_norm_map_sub_lt
          (fun τ : T n => τ.val) (fun τ => hT n τ τ.property) hpI hp₀ hp₁ (H n) (X n) (hH n)
          (lt_min (hε n) (lt_min (hη n) (hζ n)))
      exact ⟨e, heI, hle, he₁, fun b hb => (happ b hb).trans_le (min_le_left _ _),
        fun x hx => (hcomm x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        fun τ hτ => (hmap ⟨τ, hτ⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact ⟨v, h0, hv, hm, fun n => (h n).1, fun n => (h n).2.1, fun n => (h n).2.2⟩

end TwoSidedIdeal
