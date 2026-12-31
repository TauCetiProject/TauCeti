/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.InnerProductSpace.Spectral.AEOrthogonal
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.ODE.ScalarLinear.Vanishing
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Cokernel
import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Transversality of the trajectory operator of a path of shifts, on a common domain

Let `ι : D →L[ℝ] H` be a compact operator from a Banach space into a real Hilbert space and
`B : D →L[ℝ] H` an operator symmetric through `ι`, such as the asymptotic operator `J ∂ₜ` with
Lagrangian boundary conditions, with `D = H¹` and `H = L²`. Let `λ` be a continuous real function
with limits `c₋` at `-∞` and `c₊` at `∞`, at which `B - c₋ ι` and `B - c₊ ι` are invertible. The
trajectory operator `u ↦ (ι ∘ u)' + (B - λ(s) ι) u` of the path of shifts is Fredholm, and its
index is the signed number of eigenvalues of the pencil `B x = c ι x` between `c₋` and `c₊`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`). This
file shows that no cancellation takes place:

* if `c₋ ≤ c₊`, the operator is injective;
* if `c₊ ≤ c₋`, it is onto, and the dimension of its kernel is the number of eigenvalues in
  `(c₊, c₋)`, counted with multiplicity.

No monotonicity of `λ` between its limits is needed.

**The eigenmodes.** If `B x = c ι x` and `u` is in the kernel, then `φ(s) = ⟪ι x, ι u(s)⟫` solves
the scalar equation `φ' = (λ(s) - c) φ`, by the symmetry of `B`, and is square integrable. A
nonzero solution can only be square integrable if `λ - c` is not positive near `∞` and not
negative near `-∞`, that is if `c₊ < c < c₋`. So if `c₋ ≤ c₊` every eigenmode of `u` vanishes. The
operator `K = ι (B - c₊ ι)⁻¹` of `H` is compact and self-adjoint, its eigenvectors with nonzero
eigenvalue are the `ι x` with `B x = c ι x` and `c ≠ c₊`, and `ι u(s)` is orthogonal to its
kernel; so by the spectral theorem `ι ∘ u = 0`, and then `B u = 0` and `u = 0`. Injectivity only
needs the invertibility of `B - c₊ ι`.

**The cokernel** of the operator is the kernel of the trajectory operator of the paths
`-(B - λ(s) ι) = (-B) - (-λ(s)) ι`
(`TauCeti.WeakDerivStep.orthogonal_range_familyDomainTrajectoryOperator_eq_map_ker`), whose
slope runs from `-c₋` to `-c₊`. It is zero when `c₊ ≤ c₋`, by the first case.

This is a model case of automatic transversality: for a path of scalar shifts of a fixed operator,
the kernel or the cokernel is zero, whichever the index allows.

## Main results

In the namespace `TauCeti.WeakDerivStep`:

* `ker_familyDomainTrajectoryOperator_sub_smul_eq_bot`: for `c₋ ≤ c₊`, the trajectory operator of
  `B - λ(s) ι` is injective.
* `surjective_familyDomainTrajectoryOperator_sub_smul`: for `c₊ ≤ c₋`, it is onto.
* `finrank_ker_familyDomainTrajectoryOperator_sub_smul_eq_finsum`: for `c₊ ≤ c₋`, the dimension of
  its kernel is the number of eigenvalues of the pencil in `(c₊, c₋)`.
* `isInvertible_familyDomainTrajectoryOperator_sub_smul`: if no eigenvalue of the pencil lies
  between `c₋` and `c₊`, in either order, it is invertible.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §§3–4.
* H. Hofer, V. Lizan and J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. **7** (1997), 149–159 (automatic transversality).
-/

public section

namespace TauCeti.WeakDerivStep

open ContinuousLinearMap Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι B : D →L[ℝ] H} {lam : ℝ → ℝ} {cbot ctop : ℝ}
  {AL : Lp (D →L[ℝ] H) ∞ μ₀}

/-! ### The eigenmodes of a solution -/

section Modes

variable [CompleteSpace H]

/-- **Eigenmodes of the kernel solve a scalar equation.** If `B x = c ι x` and `u` lies in the
kernel of the trajectory operator of `B - λ(s) ι`, then `s ↦ ⟪ι x, ι u(s)⟫` agrees almost
everywhere with a square-integrable classical solution `φ` of `φ' = (λ(s) - c) φ`. -/
private theorem exists_hasDerivAt_inner_prev (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) {u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀)}
    (hu : familyDomainTrajectoryOperator ι AL u = 0) {c : ℝ} {x : D} (hx : B x = c • ι x) :
    ∃ φ : ℝ → ℝ, (∀ s, HasDerivAt φ ((lam s - c) • φ s) s) ∧ MemLp φ 2 ∧
      (fun s ↦ ⟪ι x, ι (prev (ι.compLpL 2 μ₀) u s)⟫_ℝ) =ᵐ[μ₀] φ := by
  set U := ι.compLpL 2 μ₀ (prev (ι.compLpL 2 μ₀) u)
  set y : Lp ℝ 2 μ₀ := (innerSL ℝ (ι x)).compLpL 2 μ₀ U
  have hy : y =ᵐ[μ₀] fun s ↦ ⟪ι x, ι (prev (ι.compLpL 2 μ₀) u s)⟫_ℝ := by
    filter_upwards [(innerSL ℝ (ι x)).coeFn_compLpL (p := 2) (μ := μ₀) U,
      ι.coeFn_compLpL (p := 2) (μ := μ₀) (prev (ι.compLpL 2 μ₀) u)] with s h₁ h₂
    rw [h₁, h₂, innerSL_apply_apply]
  set A : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ -(lam s - c) • ContinuousLinearMap.id ℝ ℝ
  have hA : Continuous A := by fun_prop
  have hAm : MemLp A ∞ μ₀ := hA.memLp_top_of_tendsto
    (((hbot.sub_const c).neg).smul_const _) (((htop.sub_const c).neg).smul_const _) μ₀
  -- The weak derivative of `y` is `⟪ι x, λ ι u - B u⟫ = (λ - c) ⟪ι x, ι u⟫`.
  have hyw : HasWeakLineDerivOn volume ⊤ y
      (fun s ↦ (0 : Lp ℝ 2 μ₀) s - hAm.toLp A s (y s)) 1 := by
    have h := ((familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn ι AL u 0).1 hu).clm_comp
      (innerSL ℝ (ι x))
    refine (h.congr_ae ((innerSL ℝ (ι x)).coeFn_compLpL (p := 2) (μ := μ₀) U).symm).congr_ae_deriv
      ?_
    filter_upwards [hy, hAL, hAm.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ₀, Lp.coeFn_zero H 2 μ₀]
      with s h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, h₄, h₅]
    have hs := hSymm x (prev (ι.compLpL 2 μ₀) u s)
    rw [hx, inner_smul_left] at hs
    simp only [Pi.zero_apply, zero_sub, innerSL_apply_apply, inner_neg_right, sub_apply,
      smul_apply, inner_sub_right, inner_smul_right, ← hs, A, id_apply, smul_eq_mul,
      RCLike.conj_to_real]
    ring
  obtain ⟨z, hz, hz0⟩ := exists_prev_eq_and_trajectoryOperator_eq_of_hasWeakLineDerivOn _ hyw
  obtain ⟨φ, hφ, hzφ⟩ := exists_hasDerivAt_of_trajectoryOperator_eq_zero hA hAm.coeFn_toLp hz0
  rw [hz] at hzφ
  refine ⟨φ, fun s ↦ ?_, ?_, hy.symm.trans hzφ⟩
  · convert hφ s using 1
    simp only [A, smul_apply, id_apply, smul_eq_mul]
    ring
  · simpa using (Lp.memLp y).ae_eq hzφ

/-- **Eigenmodes of the kernel vanish when the slope does not decrease.** If `c₋ ≤ c₊` and
`c ≠ c₊`, then `ι ∘ u` is orthogonal to the solutions of `B x = c ι x`, for `u` in the kernel of
the trajectory operator of `B - λ(s) ι`. -/
private theorem inner_prev_ae_eq_zero (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) {u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀)}
    (hu : familyDomainTrajectoryOperator ι AL u = 0) (hle : cbot ≤ ctop) {c : ℝ} {x : D}
    (hx : B x = c • ι x) (hctop : c ≠ ctop) :
    (fun s ↦ ⟪ι x, ι (prev (ι.compLpL 2 μ₀) u s)⟫_ℝ) =ᵐ[μ₀] 0 := by
  obtain ⟨φ, hφ, hφ2, hae⟩ := exists_hasDerivAt_inner_prev hSymm hlam hbot htop hAL hu hx
  have hcont : Continuous fun s ↦ lam s - c := by fun_prop
  suffices φ = 0 by rwa [this] at hae
  rcases hctop.lt_or_gt with h | h
  · exact eq_zero_of_hasDerivAt_of_memLp_of_eventually_nonneg_atTop hcont hφ hφ2
      ((htop.eventually_const_lt h).mono fun _ hs ↦ (sub_pos.2 hs).le)
  · exact eq_zero_of_hasDerivAt_of_memLp_of_eventually_nonpos_atBot hcont hφ hφ2
      ((hbot.eventually_lt_const (hle.trans_lt h)).mono fun _ hs ↦ (sub_neg.2 hs).le)

end Modes

/-! ### Injectivity and surjectivity -/

variable [CompleteSpace D] [CompleteSpace H]

omit [CompleteSpace D] in
/-- For `u` in the kernel of the trajectory operator of `B - λ(s) ι`, with `c₋ ≤ c₊`, the path
`ι ∘ u` vanishes: it is orthogonal to every eigenspace of `K = ι (B - c₊ ι)⁻¹`. -/
private theorem compLpL_prev_eq_zero (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    (hlam : Continuous lam) (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBtop : (B - ctop • ι).IsInvertible) (hle : cbot ≤ ctop)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) {u : WeakDerivStep volume ⊤ 2 (ι.compLpL 2 μ₀)}
    (hu : familyDomainTrajectoryOperator ι AL u = 0) :
    ⇑(ι.compLpL 2 μ₀ (prev (ι.compLpL 2 μ₀) u)) =ᵐ[μ₀] 0 := by
  set U := ι.compLpL 2 μ₀ (prev (ι.compLpL 2 μ₀) u)
  have hU : U =ᵐ[μ₀] fun s ↦ ι (prev (ι.compLpL 2 μ₀) u s) := ι.coeFn_compLpL _
  obtain ⟨e, he⟩ := hBtop
  have heB (x : D) : e x = B x - ctop • ι x := by
    simpa using congrArg (fun T : D →L[ℝ] H ↦ T x) he
  set K : H →L[ℝ] H := ι.comp (e.symm : H →L[ℝ] D)
  have hK (v : H) : K v = ι (e.symm v) := rfl
  have hKe (x : D) (v : H) : ⟪K v, e x⟫_ℝ = ⟪v, ι x⟫_ℝ := by
    have h := inner_sub_smul_apply_comm hSymm ctop (e.symm v) x
    rw [← he] at h
    simpa [hK] using h.symm
  have hKs : (K : H →ₗ[ℝ] H).IsSymmetric := fun v w ↦ by
    simpa [hK] using hKe (e.symm w) v
  have hev (κ : ℝ) (v : H) (hv : K v = κ • v) : (fun s ↦ ⟪v, U s⟫_ℝ) =ᵐ[μ₀] 0 := by
    by_cases hκ : κ = 0
    · filter_upwards [hU] with s hs
      rw [hs, ← hKe, hv, hκ, zero_smul, inner_zero_left, Pi.zero_apply]
    set x := e.symm v
    have hιx : ι x = κ • v := hv
    have hBx : B x = (ctop + κ⁻¹) • ι x := by
      rw [add_smul, hιx, inv_smul_smul₀ hκ, ← hιx, ← sub_eq_iff_eq_add', ← heB,
        e.apply_symm_apply]
    have hctop : ctop + κ⁻¹ ≠ ctop := by simpa using hκ
    have h := inner_prev_ae_eq_zero hSymm hlam hbot htop hAL hu hle hBx hctop
    filter_upwards [h, hU] with s hs hUs
    rw [hιx, inner_smul_left, Pi.zero_apply] at hs
    rw [hUs]
    exact (mul_eq_zero.1 hs).resolve_left (by simpa using hκ)
  exact ae_eq_zero_of_forall_inner_eigenvector_ae_eq_zero
    (hι.comp_clm (e.symm : H →L[ℝ] D)) hKs (Lp.aestronglyMeasurable U) hev

omit [CompleteSpace D] in
/-- **No kernel when the slope does not decrease.** Let `ι : D → H` be a compact operator from a
Banach space into a real Hilbert space and `B : D → H` an operator symmetric through `ι`. Let `λ`
be a continuous real function with limits `c₋ ≤ c₊` at `-∞` and `∞`, such that the shift
`B - c₊ • ι` is invertible. Then `u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` from
`L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` is injective. -/
theorem ker_familyDomainTrajectoryOperator_sub_smul_eq_bot (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBtop : (B - ctop • ι).IsInvertible) (hle : cbot ≤ ctop)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_
  replace hu : familyDomainTrajectoryOperator ι AL u = 0 := hu
  have hU := compLpL_prev_eq_zero hι hSymm hlam hbot htop hBtop hle hAL hu
  -- The weak derivative of `ι ∘ u = 0` vanishes, so `B u = 0` as well.
  have hderiv := ((familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn ι AL u 0).1 hu).ae_eq
    (hasWeakLineDerivOn_zero.congr_ae hU.symm)
  refine ext (Lp.ext ?_)
  rw [prev_zero]
  filter_upwards [hU, hderiv, hAL, ι.coeFn_compLpL (p := 2) (μ := μ₀) (prev (ι.compLpL 2 μ₀) u),
    Lp.coeFn_zero H 2 μ₀, Lp.coeFn_zero D 2 μ₀] with s h₁ h₂ h₃ h₄ h₅ h₆
  have hιu : ι (prev (ι.compLpL 2 μ₀) u s) = 0 := by rw [← h₄, h₁, Pi.zero_apply]
  rw [h₃, h₅] at h₂
  have hBu : B (prev (ι.compLpL 2 μ₀) u s) = 0 := by
    simpa only [sub_apply, smul_apply, hιu, smul_zero, sub_zero, Pi.zero_apply, zero_sub,
      neg_eq_zero] using h₂
  rw [h₆]
  exact hBtop.injective (by
    simp only [sub_apply, smul_apply, hιu, hBu, Pi.zero_apply, map_zero, smul_zero, sub_zero])

/-- **Transversality when the slope does not increase.** Let `ι : D → H` be a compact operator from
a Banach space into a real Hilbert space and `B : D → H` an operator symmetric through `ι`. Let `λ`
be a continuous real function with limits `c₋` at `-∞` and `c₊ ≤ c₋` at `∞`, at which the shifts
`B - c₋ • ι` and `B - c₊ • ι` are invertible. Then `u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` from
`L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` is onto. -/
theorem surjective_familyDomainTrajectoryOperator_sub_smul (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    (hle : ctop ≤ cbot) (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    Surjective (familyDomainTrajectoryOperator (p := 2) ι AL) := by
  set T := familyDomainTrajectoryOperator (p := 2) ι AL
  have hclosed : IsClosed (T.range : Set (Lp H 2 μ₀)) :=
    (isFredholm_familyDomainTrajectoryOperator_sub_smul hι hSymm hlam hbot htop hBbot hBtop
      hAL).isClosed_range
  have := hclosed.completeSpace_coe
  obtain ⟨M, hM⟩ := hlam.exists_forall_norm_le_of_tendsto hbot htop
  -- The cokernel is the kernel for the path of shifts of `-B` with slope `-λ`.
  have horth := orthogonal_range_familyDomainTrajectoryOperator_eq_map_ker
    (inner_sub_smul_apply_comm hSymm ctop) hBtop
    (AL := AL) (hAL.mono fun s hs ↦ hs ▸ inner_sub_smul_apply_comm hSymm (lam s))
    (c := |ctop| + M) <| hAL.mono fun s hs x ↦ by
      rw [hs, show ((B - lam s • ι) - (B - ctop • ι)) x = (ctop - lam s) • ι x by
        simp only [sub_apply, smul_apply]; module, norm_smul]
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exacts [le_rfl, hM s])
  have hneg (c : ℝ) : -B - (-c) • ι = -(B - c • ι) := by module
  have hker := ker_familyDomainTrajectoryOperator_sub_smul_eq_bot (B := -B) (AL := -AL) hι
    (fun x y ↦ by simpa using hSymm x y) hlam.neg hbot.neg htop.neg
    (hneg ctop ▸ isInvertible_neg_iff.2 hBtop) (neg_le_neg hle) (by
      filter_upwards [Lp.coeFn_neg AL, hAL] with s h₁ h₂
      rw [h₁, Pi.neg_apply, h₂, Pi.neg_apply, hneg])
  rw [hker, Submodule.map_bot, Submodule.orthogonal_eq_bot_iff] at horth
  exact LinearMap.range_eq_top.1 horth

/-- **The kernel when the slope does not increase.** Let `ι : D → H` be a compact operator from a
Banach space into a real Hilbert space and `B : D → H` an operator symmetric through `ι`. Let `λ`
be a continuous real function with limits `c₋` at `-∞` and `c₊ ≤ c₋` at `∞`, at which the shifts
`B - c₋ • ι` and `B - c₊ • ι` are invertible. Then the dimension of the kernel of
`u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` is the number of eigenvalues of the pencil `B x = c • ι x` in
`(c₊, c₋)`, counted with multiplicity. -/
theorem finrank_ker_familyDomainTrajectoryOperator_sub_smul_eq_finsum (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    (hle : ctop ≤ cbot) (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (finrank ℝ (familyDomainTrajectoryOperator (p := 2) ι AL).ker : ℤ) =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ (B - c • ι).ker : ℤ) := by
  have hsurj := surjective_familyDomainTrajectoryOperator_sub_smul hι hSymm hlam hbot htop hBbot
    hBtop hle hAL
  have h := index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot
    htop hBbot hBtop AL hAL
  have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hsurj)
  rwa [Ioo_eq_empty_of_le hle, finsum_mem_empty, sub_zero, index_eq_finrank_sub,
    finrank_zero_of_subsingleton (M := Lp H 2 μ₀ ⧸ _), Nat.cast_zero, sub_zero] at h

/-- **No eigenvalue between the limits.** Let `ι : D → H` be a compact operator from a Banach space
into a real Hilbert space and `B : D → H` an operator symmetric through `ι`. Let `λ` be a
continuous real function with limits `c₋` at `-∞` and `c₊` at `∞`, in either order, such that
`B - c • ι` is invertible for every `c` between them. Then `u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` is
invertible. The values of `λ` may leave the interval between its limits. -/
theorem isInvertible_familyDomainTrajectoryOperator_sub_smul (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hB : ∀ c ∈ uIcc cbot ctop, (B - c • ι).IsInvertible) (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).IsInvertible := by
  have hBbot := hB cbot left_mem_uIcc
  have hBtop := hB ctop right_mem_uIcc
  have hF := isFredholm_familyDomainTrajectoryOperator_sub_smul hι hSymm hlam hbot htop hBbot
    hBtop hAL
  have hsum {a b : ℝ} (hab : Ioo a b ⊆ uIcc cbot ctop) :
      ∑ᶠ c ∈ Ioo a b, (finrank ℝ (B - c • ι).ker : ℤ) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun c hc ↦ by
      rw [LinearMap.ker_eq_bot.2 (hB c (hab hc)).injective, finrank_bot, Nat.cast_zero]
  rcases le_total cbot ctop with hle | hle
  · have h := index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot
      htop hBbot hBtop AL hAL
    rw [Ioo_eq_empty_of_le hle, finsum_mem_empty,
      hsum (Ioo_subset_Icc_self.trans Icc_subset_uIcc), sub_zero] at h
    exact hF.isInvertible_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.1
      (ker_familyDomainTrajectoryOperator_sub_smul_eq_bot hι hSymm hlam hbot htop hBtop hle hAL)) h
  · have hsurj := surjective_familyDomainTrajectoryOperator_sub_smul hι hSymm hlam hbot htop hBbot
      hBtop hle hAL
    have h := finrank_ker_familyDomainTrajectoryOperator_sub_smul_eq_finsum hι hSymm hlam hbot htop
      hBbot hBtop hle hAL
    rw [hsum (Ioo_subset_Icc_self.trans Icc_subset_uIcc'), Nat.cast_eq_zero] at h
    have := hF.finite_ker
    exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2
      ⟨hF, LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h), hsurj⟩

end TauCeti.WeakDerivStep
