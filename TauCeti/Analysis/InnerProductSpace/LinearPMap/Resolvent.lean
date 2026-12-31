/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Resolvents of self-adjoint partial linear maps

A scalar `z` at which the shift `x ↦ z • x - A x` of a self-adjoint partial linear map is
bounded below by `c‖x‖`, with `c > 0`, is a resolvent point, and `‖R(z)‖ ≤ c⁻¹`; at a real `z`
this is the quantitative form of `z ∉ σ(A)`; in particular, a real number strictly below a lower
bound `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` is a resolvent point. Every nonreal scalar `z` is such a point with
`c = |im z|`, which gives the sharp upper bound `‖R(z)‖ ≤ |im z|⁻¹`. The spectrum is therefore
real. Taking the adjoint of a resolvent conjugates its scalar parameter; in particular, resolvents
at real points are self-adjoint. These facts provide the bounded inverses used in Cayley
transforms and imaginary-shift approximations of unbounded self-adjoint operators.

The off-real estimates and surjectivity come from
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`; the bounded inverse uses
`LinearPMap.mem_continuousResolventSet_of_surjective_of_norm_le`. The scalar field may be any
`RCLike` field, with no finite-dimensionality assumption.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Chapter VIII.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapter 5.
-/

public section

namespace TauCeti

open _root_.LinearPMap
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A B : E →ₗ.[𝕜] E} {z : 𝕜}

/-- Symmetry alone gives the sharp off-real bound for the resolvent. It holds at every nonreal `z`:
off the resolvent set the resolvent is `0`. -/
theorem _root_.LinearPMap.IsFormalAdjoint.norm_resolvent_le
    (hA : A.IsFormalAdjoint A) (him : RCLike.im z ≠ 0) :
    ‖A.resolvent z‖ ≤ |RCLike.im z|⁻¹ := by
  by_cases hz : z ∈ A.continuousResolventSet
  · exact (isResolventAt_resolvent hz).norm_le_inv (abs_pos.mpr him)
      (hA.abs_im_mul_norm_le_norm_smul_sub z)
  · rw [resolvent_of_notMem_continuousResolventSet hz, norm_zero]
    positivity

variable [CompleteSpace E]

/-- **Resolvent from a lower bound.** If the shift `x ↦ z • x - A x` of a self-adjoint partial
linear map dominates `c * ‖x‖` on the domain for some `c > 0`, then `z` is a resolvent point. -/
theorem _root_.IsSelfAdjoint.mem_continuousResolventSet_of_norm_le (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖) :
    z ∈ A.continuousResolventSet :=
  mem_continuousResolventSet_of_surjective_of_norm_le
    (hA.smul_sub_surjective_of_norm_le hc hbound) hc hbound

/-- **A real number below a lower bound is a resolvent point.** If a self-adjoint partial linear
map `A` satisfies `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on its domain and `t < γ`, then `t` lies in the
resolvent set of `A`. -/
theorem _root_.IsSelfAdjoint.ofReal_mem_continuousResolventSet_of_lt (hA : IsSelfAdjoint A)
    {γ t : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜) (ht : t < γ) :
    (t : 𝕜) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le (sub_pos.2 ht) (sub_mul_norm_le_norm_smul_sub hγ t)

/-- **Resolvent bound from a lower bound.** If the shift `x ↦ z • x - A x` of a self-adjoint
partial linear map dominates `c * ‖x‖` on the domain for some `c > 0`, then the resolvent at `z`
has norm at most `c⁻¹`. -/
theorem _root_.IsSelfAdjoint.norm_resolvent_le_of_norm_le (hA : IsSelfAdjoint A) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x : A.domain, c * ‖(x : E)‖ ≤ ‖z • (x : E) - A x‖) :
    ‖A.resolvent z‖ ≤ c⁻¹ :=
  (isResolventAt_resolvent (hA.mem_continuousResolventSet_of_norm_le hc hbound)).norm_le_inv hc
    hbound

/-- Every nonreal scalar is a resolvent point of a self-adjoint partial linear map. -/
theorem _root_.IsSelfAdjoint.mem_continuousResolventSet_of_im_ne_zero
    (hA : IsSelfAdjoint A) (him : RCLike.im z ≠ 0) : z ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le (abs_pos.mpr him)
    (hA.isFormalAdjoint.abs_im_mul_norm_le_norm_smul_sub z)

/-- The spectrum of a self-adjoint partial linear map is contained in the real axis. -/
theorem _root_.IsSelfAdjoint.spectrum_subset_im_eq_zero (hA : IsSelfAdjoint A) :
    A.spectrum ⊆ {z | RCLike.im z = 0} := by
  intro z hz
  by_contra him
  exact (A.mem_spectrum_iff z).mp hz (hA.mem_continuousResolventSet_of_im_ne_zero him)

/-- Every point of the spectrum of a self-adjoint partial linear map is a real number. -/
theorem _root_.IsSelfAdjoint.spectrum_subset_range_ofReal (hA : IsSelfAdjoint A) :
    A.spectrum ⊆ Set.range ((↑) : ℝ → 𝕜) := fun z hz ↦
  ⟨RCLike.re z, RCLike.ext (by simp) (by simpa using (hA.spectrum_subset_im_eq_zero hz).symm)⟩

/-- The spectrum of a self-adjoint partial linear map is the image of any set of reals that has the
same real points. -/
theorem _root_.IsSelfAdjoint.spectrum_eq_image_of_forall_ofReal_mem_iff (hA : IsSelfAdjoint A)
    {S : Set ℝ} (h : ∀ t : ℝ, (t : 𝕜) ∈ A.spectrum ↔ t ∈ S) :
    A.spectrum = ((↑) : ℝ → 𝕜) '' S := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have him : RCLike.im z = 0 := hA.spectrum_subset_im_eq_zero hz
    have hz' : ((RCLike.re z : ℝ) : 𝕜) = z := RCLike.ext (by simp) (by simp [him])
    exact ⟨_, (h _).1 (by rwa [hz']), hz'⟩
  · rintro ⟨t, ht, rfl⟩
    exact (h t).2 ht

/-- The resolvent of a self-adjoint partial linear map obeys the sharp off-real norm bound. -/
theorem _root_.IsSelfAdjoint.norm_resolvent_le (hA : IsSelfAdjoint A)
    (him : RCLike.im z ≠ 0) : ‖A.resolvent z‖ ≤ |RCLike.im z|⁻¹ :=
  hA.isFormalAdjoint.norm_resolvent_le him

/-- Every nonzero imaginary shift is a resolvent point of a self-adjoint partial operator. -/
theorem _root_.IsSelfAdjoint.mem_continuousResolventSet_I_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {r : ℝ} (hr : r ≠ 0) :
    Complex.I * (r : ℂ) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_im_ne_zero (by simpa using hr)

/-- The resolvent at a nonzero imaginary shift has norm at most the inverse shift size. -/
theorem _root_.IsSelfAdjoint.norm_resolvent_I_mul_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {r : ℝ} (hr : r ≠ 0) :
    ‖A.resolvent (Complex.I * r)‖ ≤ |r|⁻¹ := by
  simpa using hA.norm_resolvent_le (by simpa using hr : RCLike.im (Complex.I * (r : ℂ)) ≠ 0)

/-- Resolvents of formally adjoint partial operators are adjoints at conjugate parameters,
whenever both resolvents exist. -/
theorem _root_.LinearPMap.IsFormalAdjoint.adjoint_resolvent_eq
    (hAB : A.IsFormalAdjoint B) (hz : z ∈ A.continuousResolventSet)
    (hconj : (starRingEnd 𝕜) z ∈ B.continuousResolventSet) :
    (A.resolvent z).adjoint = B.resolvent ((starRingEnd 𝕜) z) := by
  have hpair (u : A.domain) (v : B.domain) :
      ⟪z • (u : E) - A u, (v : E)⟫_𝕜 =
        ⟪(u : E), (starRingEnd 𝕜) z • (v : E) - B v⟫_𝕜 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hAB u v]
  ext y
  apply ext_inner_left 𝕜
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := hpair ⟨A.resolvent z x, A.resolvent_mem_domain z x⟩
    ⟨B.resolvent ((starRingEnd 𝕜) z) y, B.resolvent_mem_domain ((starRingEnd 𝕜) z) y⟩
  simpa only [smul_sub_apply_resolvent hz, smul_sub_apply_resolvent hconj] using h.symm

/-- The resolvent set of a self-adjoint partial linear map is stable under conjugation. -/
@[simp]
theorem _root_.IsSelfAdjoint.conj_mem_continuousResolventSet_iff (hA : IsSelfAdjoint A) :
    (starRingEnd 𝕜) z ∈ A.continuousResolventSet ↔ z ∈ A.continuousResolventSet := by
  by_cases him : RCLike.im z = 0
  · rw [RCLike.conj_eq_iff_im.mpr him]
  · exact iff_of_true
      (hA.mem_continuousResolventSet_of_im_ne_zero (by rwa [RCLike.conj_im, neg_ne_zero]))
      (hA.mem_continuousResolventSet_of_im_ne_zero him)

/-- Taking the adjoint of a self-adjoint operator's resolvent conjugates the parameter. This holds
at every `z`: off the resolvent set, which is stable under conjugation, both sides are `0`. -/
@[simp]
theorem _root_.IsSelfAdjoint.adjoint_resolvent (hA : IsSelfAdjoint A) (z : 𝕜) :
    (A.resolvent z).adjoint = A.resolvent ((starRingEnd 𝕜) z) := by
  by_cases hz : z ∈ A.continuousResolventSet
  · exact hA.isFormalAdjoint.adjoint_resolvent_eq hz
      (hA.conj_mem_continuousResolventSet_iff.mpr hz)
  · rw [resolvent_of_notMem_continuousResolventSet hz, _root_.map_zero,
      resolvent_of_notMem_continuousResolventSet
        (mt hA.conj_mem_continuousResolventSet_iff.mp hz)]

/-- At a real point, the resolvent of a self-adjoint operator is self-adjoint. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_resolvent (hA : IsSelfAdjoint A)
    (him : RCLike.im z = 0) : IsSelfAdjoint (A.resolvent z) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', hA.adjoint_resolvent, RCLike.conj_eq_iff_im.mpr him]

section Complex

open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- `i` lies in the resolvent set of a self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.I_mem_continuousResolventSet (hA : IsSelfAdjoint A) :
    I ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_im_ne_zero (by simp)

/-- `-i` lies in the resolvent set of a self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.neg_I_mem_continuousResolventSet (hA : IsSelfAdjoint A) :
    -I ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_im_ne_zero (by simp)

end Complex

end TauCeti
