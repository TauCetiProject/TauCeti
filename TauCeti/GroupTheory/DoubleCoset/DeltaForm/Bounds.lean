/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Pointwise bounds and spanning by delta forms

For a free double coset, bounds on a delta form reduce to bounds on its coefficient at the
base point. A family of admissible coefficient sets can encode both local integral conditions
and archimedean norm bounds: it must contain zero and be preserved by transport on the double
coset. At a finite free level, spanning by admissible coefficients at each representative
then gives spanning by forms satisfying the pointwise conditions everywhere.

This is the delta-form step of `New.isShort_deltaForm` and `New.span_isShort_eq_top` in
[lsernau/grh-lean, `New/UpperBound/Size/ShortColumns.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

namespace TauCeti

variable {G M W : Type*} [Group G] {Γ K : Subgroup G} [AddCommMonoid W]

/-- On a free double coset the delta form with coefficient `v`, evaluated at `γ * x * k`, is
obtained by applying the two level actions to `v`. This only uses the singleton index set,
not the action laws or commutation of the two scalar operations. -/
theorem deltaForm_apply_mul_mul_of_eq_bot [Monoid M] [SMul M W] [SMul Γ W]
    (χ : K →* M) {x : G} (v : W) (hx : mackeySubgroup x K Γ = ⊥) (γ : Γ) (k : K) :
    deltaForm Γ χ x v ((γ : G) * x * k) = χ k • γ • v := by
  let y := (γ : G) * x * k
  have hy : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K y :=
    DoubleCoset.eq.mpr ⟨γ, γ.property, k, k.property, rfl⟩
  have hcard : Nat.card {δ : Γ // x⁻¹ * δ * y ∈ K} = 1 := by
    rw [natCard_inv_mul_mul_mem hy, hx, Subgroup.card_bot]
  let := (Nat.card_eq_one_iff_unique.mp hcard).1
  have hval : x⁻¹ * (↑(γ⁻¹) : G) * y = k := by simp [y, mul_assoc]
  let δ : {δ : Γ // x⁻¹ * δ * y ∈ K} := ⟨γ⁻¹, hval ▸ k.property⟩
  rw [deltaForm_def, finsum_eq_single _ δ (fun i hi ↦ (hi (Subsingleton.elim i δ)).elim)]
  have hk : (⟨_, δ.property⟩ : K) = k := Subtype.ext hval
  rw [hk]
  simp [δ]

section Pointwise

variable [Monoid M] [MulAction M W] [MulAction Γ W]

/-- For a delta form at a free double coset, a transport-compatible pointwise condition holds
at every point if and only if it holds for the coefficient at the base point. The sets at
points off the double coset need only contain zero. -/
theorem forall_deltaForm_mem_iff (χ : K →* M) {x : G} {v : W}
    (hx : mackeySubgroup x K Γ = ⊥) {S : G → Set W}
    (hzero : ∀ g, DoubleCoset.mk Γ K g ≠ DoubleCoset.mk Γ K x → 0 ∈ S g)
    (htransport : ∀ (γ : Γ) (k : K), v ∈ S x → χ k • γ • v ∈ S ((γ : G) * x * k)) :
    (∀ g, deltaForm Γ χ x v g ∈ S g) ↔ v ∈ S x := by
  refine ⟨fun h ↦ deltaForm_self_of_eq_bot χ v hx ▸ h x, fun hv g ↦ ?_⟩
  by_cases hg : DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K x
  · obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.eq.mp hg.symm
    exact (deltaForm_apply_mul_mul_of_eq_bot χ v hx ⟨a, ha⟩ ⟨b, hb⟩).symm ▸
      htransport ⟨a, ha⟩ ⟨b, hb⟩ hv
  · simpa only [deltaForm_eq_zero_of_mk_ne χ v hg] using hzero g hg

end Pointwise

/-- The level laws turn a span of admissible coefficients at each representative into a span
of admissible level forms. The pointwise restrictions can be different at different points;
they do not have to be closed under linear combinations. Only the class set, not `G`, needs
to be finite. -/
theorem mem_span_levelForms_of_forall_mem_span_values {R : Type*} [Semiring R] [Module R W]
    [CommMonoid M] [DistribMulAction M W] [DistribMulAction Γ W] [SMulCommClass M Γ W]
    [SMulCommClass R M W] [SMulCommClass R Γ W]
    (χ : K →* M) [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G) (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K Γ = ⊥) {S : G → Set W} (hzero : ∀ g, 0 ∈ S g)
    (htransport : ∀ q (γ : Γ) (k : K) {v : W},
      v ∈ S (c q) → χ k • γ • v ∈ S ((γ : G) * c q * k))
    {f : G → W} (hf : ∀ g (γ : Γ) (k : K), f ((γ : G) * g * k) = χ k • γ • f g)
    (hspan : ∀ q, f (c q) ∈ Submodule.span R (S (c q))) :
    f ∈ Submodule.span R {u : G → W | (∀ g (γ : Γ) (k : K),
      u ((γ : G) * g * k) = χ k • γ • u g) ∧ ∀ g, u g ∈ S g} := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  let D (q : DoubleCoset.Quotient (Γ : Set G) K) : W →ₗ[R] (G → W) :=
    { toFun := deltaForm Γ χ (c q)
      map_add' := deltaForm_add χ _
      map_smul' := deltaForm_smul χ _ }
  -- At each point only the chosen representative of its class contributes.
  have hf_sum : (∑ q, D q (f (c q))) = f := by
    funext g
    rw [Finset.sum_apply, Finset.sum_eq_single (DoubleCoset.mk Γ K g)]
    · exact (deltaForm_eq_natCard_smul_of_mk_eq χ hf (hc _)).trans (by
        simp [hfree])
    · intro q _ hq
      exact deltaForm_eq_zero_of_mk_ne χ _ (by simpa only [hc] using hq.symm)
    · simp
  rw [← hf_sum]
  apply Submodule.sum_mem
  intro q _
  have himage : D q (f (c q)) ∈ (Submodule.span R (S (c q))).map (D q) :=
    Submodule.mem_map_of_mem (hspan q)
  rw [Submodule.map_span] at himage
  refine (Submodule.span_mono ?_) himage
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨fun g γ k ↦ by
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk]
    rw [deltaForm_mul_right χ _ _ _ k (fun _ ↦ Commute.all _ _), deltaForm_mul_left],
    (forall_deltaForm_mem_iff χ (hfree q) (fun g _ ↦ hzero g)
      (fun γ k ↦ htransport q γ k)).2 hv⟩

end TauCeti
