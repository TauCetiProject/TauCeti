/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
import TauCeti.LinearAlgebra.Span.Pi

/-!
# Pointwise conditions and spanning by delta forms

For a free double coset, a pointwise condition on a delta form reduces to the same condition on
its coefficient at the base point (`TauCeti.forall_deltaForm_mem_iff`). A family of admissible
coefficient sets can encode both local integral conditions and archimedean norm bounds (such as
the seminorm bounds of `DeltaForm/Norm.lean`): it must contain zero
and be preserved by transport on the double coset. At a finite free level, spanning by admissible
coefficients at each representative then gives spanning by forms satisfying the pointwise
conditions everywhere (`TauCeti.mem_span_setOf_forall_apply_mem_of_forall_mem_span`).
The delta forms lift the one-coordinate families in
`LinearMap.mem_span_of_forall_apply_mem_span`.

This is the delta-form step of `New.isShort_deltaForm` and `New.span_isShort_eq_top` in
`New/UpperBound/Size/ShortColumns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted from Tau Ceti PR #50373 by sqrt-of-2.

## Main results

* `TauCeti.forall_deltaForm_mem_iff`: for a free base point, a transport-compatible pointwise
  condition holds for the delta form everywhere if and only if it holds for its coefficient.
* `TauCeti.mem_span_setOf_forall_apply_mem_of_forall_mem_span`: at a finite free level, a form
  whose values at the representatives lie in the spans of the admissible sets is in the span of
  the forms with admissible values everywhere.
-/

public section

namespace TauCeti

variable {G M W : Type*} [Group G] {Γ K : Subgroup G} [AddCommMonoid W]

/-- For a delta form at a free double coset, a transport-compatible pointwise condition holds
at every point if and only if it holds for the coefficient at the base point. The sets at
points off the double coset need only contain zero. -/
theorem forall_deltaForm_mem_iff [Monoid M] [MulAction M W] [MulAction Γ W] (χ : K →* M)
    {x : G} {v : W} (hx : mackeySubgroup x K Γ = ⊥) {S : G → Set W}
    (hzero : ∀ g, DoubleCoset.mk Γ K g ≠ DoubleCoset.mk Γ K x → 0 ∈ S g)
    (htransport : ∀ (γ : Γ) (k : K), v ∈ S x → χ k • γ • v ∈ S ((γ : G) * x * k)) :
    (∀ g, deltaForm Γ χ x v g ∈ S g) ↔ v ∈ S x := by
  refine ⟨fun h ↦ deltaForm_self_of_eq_bot χ v hx ▸ h x, fun hv g ↦ ?_⟩
  by_cases hg : DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K x
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.mp hg.symm
    exact (deltaForm_apply_mul_mul_of_eq_bot χ v hx ⟨a, ha⟩ ⟨b, hb⟩).symm ▸
      htransport ⟨a, ha⟩ ⟨b, hb⟩ hv
  · simpa only [deltaForm_eq_zero_of_mk_ne χ v hg] using hzero g hg

/-- The level laws turn a span of admissible coefficients at each representative into a span
of admissible level forms: `f` lies in the span of the functions `u` satisfying the level law
with `u g ∈ S g` for every `g`. The pointwise restrictions can be different at different
points; they do not have to be closed under linear combinations, and `0` is only required at
the representatives. Only the class set, not `G`, needs to be finite. -/
theorem mem_span_setOf_forall_apply_mem_of_forall_mem_span {R : Type*} [Semiring R]
    [Module R W] [Monoid M] [DistribMulAction M W] [DistribMulAction Γ W]
    [SMulCommClass M Γ W] [SMulCommClass R M W] [SMulCommClass R Γ W]
    (χ : K →* M) (hχ : ∀ k k', Commute (χ k) (χ k'))
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K Γ = ⊥) {S : G → Set W} (hzero : ∀ q, 0 ∈ S (c q))
    (htransport : ∀ q (γ : Γ) (k : K) {v : W},
      v ∈ S (c q) → χ k • γ • v ∈ S ((γ : G) * c q * k))
    {f : G → W} (hf : ∀ g (γ : Γ) (k : K), f ((γ : G) * g * k) = χ k • γ • f g)
    (hspan : ∀ q, f (c q) ∈ Submodule.span R (S (c q))) :
    f ∈ Submodule.span R {u : G → W | (∀ g (γ : Γ) (k : K),
      u ((γ : G) * g * k) = χ k • γ • u g) ∧ ∀ g, u g ∈ S g} := by
  classical
  let U : Submodule R (G → W) :=
    { carrier := {u | ∀ g (γ : Γ) (k : K), u ((γ : G) * g * k) = χ k • γ • u g}
      zero_mem' := fun g γ k ↦ by simp
      add_mem' := fun {u w} hu hw g γ k ↦ by
        simp only [Pi.add_apply, hu g γ k, hw g γ k, smul_add]
      smul_mem' := fun r {u} hu g γ k ↦ by
        simp only [Pi.smul_apply, hu g γ k, smul_comm r (χ k), smul_comm r γ] }
  let E : U →ₗ[R] (DoubleCoset.Quotient (Γ : Set G) K → W) :=
    LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp U.subtype
  have hE : Function.Injective E := by
    intro u w he
    apply Subtype.ext
    funext g
    obtain ⟨⟨γ, k⟩, hg⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
    rw [hg, u.property _ γ k, w.property _ γ k]
    exact congrArg (fun z ↦ χ k • γ • z) (congrFun he _)
  have hzero' (g : G) : 0 ∈ S g := by
    obtain ⟨⟨γ, k⟩, hg⟩ := Γ.exists_eq_mul_doubleCosetRep_mul hc g
    rw [hg]
    simpa only [smul_zero] using htransport _ γ k (hzero _)
  -- Each admissible delta form lifts a family supported on its own class.
  let T : Set U := {u | ∀ g, u.val g ∈ S g}
  have hmem : (⟨f, hf⟩ : U) ∈ Submodule.span R T := by
    refine E.mem_span_of_forall_apply_mem_span hE (S := fun q ↦ S (c q)) ?_ hspan
    intro q v hv
    let d : U := ⟨deltaForm Γ χ (c q) v, fun g γ k ↦ by
      rw [deltaForm_mul_right χ _ _ _ k (hχ k), deltaForm_mul_left]⟩
    refine ⟨d, (forall_deltaForm_mem_iff χ (hfree q) (fun g _ ↦ hzero' g)
      (fun γ k ↦ htransport q γ k)).2 hv, ?_⟩
    funext q'
    have heval : E d q' = deltaForm Γ χ (c q) v (c q') := by
      simp only [E, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Submodule.subtype_apply, d]
    rw [heval]
    by_cases he : q' = q
    · subst q'
      rw [Pi.single_eq_same, deltaForm_self_of_eq_bot χ v (hfree q)]
    · rw [Pi.single_eq_of_ne he, deltaForm_eq_zero_of_mk_ne χ v (by simpa only [hc] using he)]
  have himage := Submodule.mem_map_of_mem (f := U.subtype) hmem
  rw [Submodule.map_span] at himage
  refine Submodule.span_mono ?_ himage
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.property, hu⟩

end TauCeti
