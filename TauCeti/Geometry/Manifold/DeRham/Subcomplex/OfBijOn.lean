/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Subcomplex

/-!
# Subcomplexes identified with the de Rham complex of another manifold

Let `f : M → B` be a smooth map whose pullback is a bijection from all the real forms on `B` onto
the forms of a subcomplex `S` of the de Rham complex of `M`, in every degree. Then pullback along
`f` is an isomorphism from the de Rham cohomology of `B` to the cohomology of `S`
(`TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`). This is how the forms on a quotient of `M` are read
on `M`: the invariant forms of a free action of a discrete group, or the basic forms of a free
proper action of a Lie group, are the pullbacks of the forms on the orbit space.

The analogous statement comparing two subcomplexes is `TauCeti.DeRhamSubcomplex.equivOfBijOn`; here
the source is the full de Rham complex, whose cohomology is `TauCeti.deRhamCohomology`.

## Main definitions

* `TauCeti.DeRhamSubcomplex.deRhamEquivOfBijOn`: the isomorphism `H^k(B) ≃ H^k(S)` given by
  pullback along `f`.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace TauCeti

namespace DeRhamSubcomplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {S : DeRhamSubcomplex I M}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {B : Type*} [TopologicalSpace B] [ChartedSpace K B]
  [IsManifold J 2 B]

/-- The pullback along `f` of a closed form on `B` is a closed form of `S`, if `f` pulls every form
back to a form of `S`. -/
theorem mpullback_mem_closedForms {f : M → B} {hf : ContMDiff I J ∞ f} {k : ℕ}
    (h : ∀ β : SmoothForm J B ℝ k, SmoothForm.mpullback f hf β ∈ S.forms k)
    (φ : TauCeti.closedForms J B k) : SmoothForm.mpullback f hf φ.val ∈ S.closedForms k :=
  mem_closedForms.2 ⟨h φ.val, by rw [SmoothForm.mextDerivₗ_mpullback,
    (mem_closedForms_iff_mextDerivₗ_eq_zero J φ.val).1 φ.property, map_zero]⟩

/-- The class in the cohomology of `S` of the pullback of a closed form on `B`. -/
private def pullbackClass (f : M → B) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (h : ∀ β : SmoothForm J B ℝ k, SmoothForm.mpullback f hf β ∈ S.forms k) :
    TauCeti.closedForms J B k →ₗ[ℝ] S.cohomology k :=
  cohomology.mk S k ∘ₗ ((SmoothForm.mpullback f hf).domRestrict _).codRestrict _
    (mpullback_mem_closedForms h)

private theorem pullbackClass_apply (f : M → B) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (h : ∀ β : SmoothForm J B ℝ k, SmoothForm.mpullback f hf β ∈ S.forms k)
    (φ : TauCeti.closedForms J B k) :
    pullbackClass f hf k h φ = cohomology.mk S k ⟨_, mpullback_mem_closedForms h φ⟩ :=
  rfl

/-- When pullback along `f` is bijective onto the forms of `S`, a closed form on `B` is exact
exactly when its pullback is the derivative of a form of `S`. -/
private theorem pullbackClass_eq_zero_iff (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ)
    (φ : TauCeti.closedForms J B k) :
    pullbackClass f hf k (fun β ↦ (h k).mapsTo (mem_univ β)) φ = 0 ↔
      φ.val ∈ TauCeti.exactForms J B k := by
  rw [pullbackClass_apply, cohomology.mk_eq_zero_iff]
  cases k with
  | zero =>
    rw [exactForms_zero, TauCeti.exactForms_zero, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun hφ ↦ (h 0).injOn (mem_univ _) (mem_univ _) (hφ.trans (map_zero _).symm),
      fun hφ ↦ (congrArg _ hφ).trans (map_zero (SmoothForm.mpullback f hf))⟩
  | succ k =>
    rw [exactForms_succ, TauCeti.exactForms_succ, Submodule.mem_map, LinearMap.mem_range]
    refine ⟨fun ⟨γ, hγ, hdγ⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ⟨_, (h k).mapsTo (mem_univ β), ?_⟩⟩
    · obtain ⟨β, -, rfl⟩ := (h k).surjOn hγ
      exact ⟨β, (h (k + 1)).injOn (mem_univ _) (mem_univ _)
        ((SmoothForm.mextDerivₗ_mpullback _ _ _ β).symm.trans hdγ)⟩
    · rw [SmoothForm.mextDerivₗ_mpullback, hβ]

/-- When pullback along `f` is bijective onto the forms of `S`, every class of `S` is the class of
the pullback of a closed form on `B`. -/
private theorem pullbackClass_surjective (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    Surjective (pullbackClass f hf k fun β ↦ (h k).mapsTo (mem_univ β)) := fun c ↦ by
  obtain ⟨ψ, rfl⟩ := cohomology.mk_surjective S k c
  obtain ⟨hψ, hdψ⟩ := mem_closedForms.1 ψ.property
  obtain ⟨φ, -, hφψ⟩ := (h k).surjOn hψ
  have hdφ : mextDerivₗ J k φ = 0 := (h (k + 1)).injOn (mem_univ _) (mem_univ _) (by
    rw [← SmoothForm.mextDerivₗ_mpullback, hφψ, hdψ, map_zero])
  exact ⟨⟨φ, (mem_closedForms_iff_mextDerivₗ_eq_zero J φ).2 hdφ⟩,
    congrArg (cohomology.mk S k) (Subtype.ext hφψ)⟩

private theorem ker_mk_le_ker_pullbackClass (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    LinearMap.ker (deRhamCohomology.mk J (M := B) k) ≤
      LinearMap.ker (pullbackClass f hf k fun β ↦ (h k).mapsTo (mem_univ β)) := fun φ hφ ↦ by
  rw [LinearMap.mem_ker, deRhamCohomology.mk_eq_zero_iff] at hφ
  exact LinearMap.mem_ker.2 ((pullbackClass_eq_zero_iff f hf h k φ).2 hφ)

/-- Pullback along `f` on cohomology, from the de Rham cohomology of `B` to that of `S`. -/
private def deRhamMapOfBijOn (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    deRhamCohomology J B k →ₗ[ℝ] S.cohomology k := by
  let q := deRhamCohomology.mk J (M := B) k
  exact (LinearMap.liftOfSurjective (R := ℝ) (M := TauCeti.closedForms J B k)
    (M₂ := deRhamCohomology J B k) (M₃ := S.cohomology k) (f := q)
    (deRhamCohomology.mk_surjective J (M := B) k))
      (⟨pullbackClass f hf k fun β ↦ (h k).mapsTo (mem_univ β),
        ker_mk_le_ker_pullbackClass f hf h k⟩ :
        {g : TauCeti.closedForms J B k →ₗ[ℝ] S.cohomology k //
          LinearMap.ker q ≤ LinearMap.ker g})

private theorem deRhamMapOfBijOn_mk (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ)
    (φ : TauCeti.closedForms J B k) :
    deRhamMapOfBijOn f hf h k (deRhamCohomology.mk J k φ) =
      pullbackClass f hf k (fun β ↦ (h k).mapsTo (mem_univ β)) φ := by
  rw [deRhamMapOfBijOn, LinearMap.equivOfSurjective_apply]

/-- **A manifold whose forms are the forms of a subcomplex.** If pullback along a smooth map
`f : M → B` is a bijection from the forms on `B` onto the forms of a subcomplex `S` of the de Rham
complex of `M` in every degree, it induces an isomorphism `H^k(B) ≃ H^k(S)`. -/
def deRhamEquivOfBijOn (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ) :
    deRhamCohomology J B k ≃ₗ[ℝ] S.cohomology k :=
  LinearEquiv.ofBijective (deRhamMapOfBijOn f hf h k) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k c
      rw [deRhamMapOfBijOn_mk, pullbackClass_eq_zero_iff f hf h] at hc
      exact (deRhamCohomology.mk_eq_zero_iff J k φ).2 hc
    · obtain ⟨φ, rfl⟩ := pullbackClass_surjective f hf h k c
      exact ⟨_, deRhamMapOfBijOn_mk f hf h k φ⟩

/-- The isomorphism `H^k(B) ≃ H^k(S)` sends the class of a closed form to the class of its
pullback. -/
@[simp]
theorem deRhamEquivOfBijOn_mk (f : M → B) (hf : ContMDiff I J ∞ f)
    (h : ∀ k, BijOn (SmoothForm.mpullback (F := ℝ) (k := k) f hf) univ (S.forms k)) (k : ℕ)
    (φ : TauCeti.closedForms J B k) :
    deRhamEquivOfBijOn f hf h k (deRhamCohomology.mk J k φ) =
      cohomology.mk S k ⟨SmoothForm.mpullback f hf φ.val,
        mpullback_mem_closedForms (fun β ↦ (h k).mapsTo (mem_univ β)) φ⟩ :=
  deRhamMapOfBijOn_mk f hf h k φ

end DeRhamSubcomplex

end TauCeti
