/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.MixedGalerkin
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Well-posedness and quasi-optimality of mixed Galerkin methods

Let `A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆` bundle bounded bilinear forms `a(u, v) = A u v` and
`b(v, q) = B v q`, and let `V_h ⊆ V` and `Q_h ⊆ Q` be subspaces with discrete kernel
`K_h = {v ∈ V_h | b(v, q) = 0 for q ∈ Q_h}` (`TauCeti.discreteKernel`). This file shows that for
finite-dimensional `V_h` the discrete saddle-point problem
(`TauCeti.IsDiscreteMixedSolution`) is uniquely solvable for all data exactly when `a` satisfies
an inf-sup condition on `K_h` and `b` the discrete inf-sup condition on `V_h × Q_h`, and that
uniform inf-sup constants make the method quasi-optimal with a constant independent of the
subspaces.

## Main results

* `TauCeti.IsDiscreteMixedSolution.unique`: uniqueness when `a(z, ·)` vanishes on `K_h` only for
  `z = 0` and `b(·, q)` vanishes on `V_h` only for `q = 0`.
* `TauCeti.exists_mem_forall_apply_eq_of_forall_mem_discreteKernel`: for finite-dimensional
  `Q_h`, a functional vanishing on `K_h` agrees on `V_h` with `b(·, q)` for some `q ∈ Q_h`.
* `TauCeti.finiteDimensional_of_forall_apply_eq_zero`: for finite-dimensional `V_h`, the second
  condition forces `Q_h` to be finite-dimensional.
* `TauCeti.exists_isDiscreteMixedSolution`: existence for finite-dimensional `V_h` under the same
  two conditions.
* `TauCeti.existsUnique_isDiscreteMixedSolution_iff`: **discrete well-posedness**. For
  finite-dimensional `V_h` over a complete field, the discrete problem is uniquely solvable for
  all data if and only if `α_h ‖v‖ ≤ ‖a(v, ·)|_{K_h}‖` on `K_h` and `β_h ‖q‖ ≤ ‖b(·, q)|_{V_h}‖`
  on `Q_h` for some `α_h, β_h > 0`.
* `TauCeti.norm_sub_add_norm_sub_le_infDist`: with inf-sup constants `α_h, β_h > 0` and
  reflexive `V_h`, the error `‖u - u_h‖ + ‖p - p_h‖` is bounded by explicit multiples of
  `infDist u V_h` and `infDist p Q_h`.
* `TauCeti.exists_mixed_quasi_optimal_constant`: **uniform quasi-optimality**. For constants
  `α₀, β₀ > 0` there is `C` with `‖u - u_h‖ + ‖p - p_h‖ ≤ C (infDist u V_h + infDist p Q_h)` for
  all reflexive (for instance finite-dimensional) `V_h` and all `Q_h` with inf-sup constants `α₀`
  and `β₀`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Proposition 50.1 and Corollary 50.5.
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, §5.2.
-/

public section

open Function Metric Module NormedSpace

namespace TauCeti

section WellPosedness

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f f' : StrongDual 𝕜 V} {g g' : StrongDual 𝕜 Q} {u u' : V} {p p' : Q}

/-- The discrete saddle-point problem is linear: the difference of two discrete solutions solves
the discrete problem with the difference of the data. -/
theorem IsDiscreteMixedSolution.sub (h : IsDiscreteMixedSolution A B Vh Qh f g u p)
    (h' : IsDiscreteMixedSolution A B Vh Qh f' g' u' p') :
    IsDiscreteMixedSolution A B Vh Qh (f - f') (g - g') (u - u') (p - p') where
  mem_left := Vh.sub_mem h.mem_left h'.mem_left
  mem_right := Qh.sub_mem h.mem_right h'.mem_right
  first v hv := by
    simp only [map_sub, sub_apply, ← h.first v hv, ← h'.first v hv]
    ring
  second q hq := by simp [h.second q hq, h'.second q hq]

/-- `(0, 0)` solves the discrete problem with zero data. -/
@[simp]
theorem isDiscreteMixedSolution_zero : IsDiscreteMixedSolution A B Vh Qh 0 0 0 0 where
  mem_left := Vh.zero_mem
  mem_right := Qh.zero_mem
  first _ _ := by simp
  second _ _ := by simp

/-- **Uniqueness for the discrete saddle-point problem.** If `z ∈ K_h` with `a(z, v) = 0` for all
`v ∈ K_h` forces `z = 0`, and `q ∈ Q_h` with `b(v, q) = 0` for all `v ∈ V_h` forces `q = 0`,
then the discrete problem has at most one solution for given data. -/
theorem IsDiscreteMixedSolution.unique
    (hA : ∀ z ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A z v = 0) → z = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0)
    (h : IsDiscreteMixedSolution A B Vh Qh f g u p)
    (h' : IsDiscreteMixedSolution A B Vh Qh f g u' p') : u = u' ∧ p = p' := by
  have hd := h.sub h'
  rw [sub_self, sub_self] at hd
  have hker : u - u' ∈ discreteKernel B Vh Qh :=
    mem_discreteKernel.2 ⟨hd.mem_left, fun q hq ↦ by simpa using hd.second q hq⟩
  -- On `K_h`, `b(v, p - p') = 0` since `p - p' ∈ Q_h`, so the first equation gives `a = 0`.
  have hu : u - u' = 0 := hA _ hker fun v hv ↦ by
    have h₁ := hd.first v (mem_discreteKernel.1 hv).1
    rwa [(mem_discreteKernel.1 hv).2 _ hd.mem_right, add_zero] at h₁
  refine ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (hB _ hd.mem_right fun v hv ↦ ?_)⟩
  simpa [hu] using hd.first v hv

variable (B Vh Qh) in
/-- For finite-dimensional `Q_h`, a functional `φ` vanishing on the discrete kernel `K_h` agrees
on `V_h` with `b(·, q)` for some `q ∈ Q_h`: the functionals `b(·, q)|_{V_h}`, `q ∈ Q_h`, are the
annihilator of `K_h` in the dual of `V_h`. -/
theorem exists_mem_forall_apply_eq_of_forall_mem_discreteKernel [FiniteDimensional 𝕜 Qh]
    (φ : StrongDual 𝕜 V) (hφ : ∀ v ∈ discreteKernel B Vh Qh, φ v = 0) :
    ∃ q ∈ Qh, ∀ v ∈ Vh, φ v = B v q := by
  -- `b` as a linear map from `V_h` to the algebraic dual of `Q_h`; its kernel is `K_h`.
  let b : Vh →ₗ[𝕜] Dual 𝕜 Qh := ContinuousLinearMap.coeLM 𝕜 ∘ₗ
    (ContinuousLinearMap.precomp 𝕜 Qh.subtypeL ∘L B ∘L Vh.subtypeL).toLinearMap
  have hb (v : Vh) (q : Qh) : b v q = B v q := by simp [b]
  have hmem : (φ.toLinearMap ∘ₗ Vh.subtype) ∈ (LinearMap.ker b).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ hφ v (mem_discreteKernel.2
      ⟨v.property, fun q hq ↦ ?_⟩)
    rw [← hb v ⟨q, hq⟩, LinearMap.mem_ker.1 hv, LinearMap.zero_apply]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  obtain ⟨q, rfl⟩ := (evalEquiv 𝕜 Qh).surjective ψ
  refine ⟨q, q.property, fun v hv ↦ ?_⟩
  have := LinearMap.congr_fun hψ ⟨v, hv⟩
  simp only [evalEquiv_apply, LinearMap.dualMap_apply, Dual.eval_apply, hb] at this
  exact this.symm

variable (B) in
/-- If `V_h` is finite-dimensional and `q ∈ Q_h` with `b(v, q) = 0` for all `v ∈ V_h` forces
`q = 0`, then `Q_h` is finite-dimensional: `q ↦ b(·, q)` embeds `Q_h` into the dual of `V_h`. -/
theorem finiteDimensional_of_forall_apply_eq_zero [FiniteDimensional 𝕜 Vh]
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0) : FiniteDimensional 𝕜 Qh := by
  refine FiniteDimensional.of_injective (ContinuousLinearMap.coeLM 𝕜 ∘ₗ
    (ContinuousLinearMap.precomp 𝕜 Vh.subtypeL ∘L B.flip ∘L Qh.subtypeL).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun q hq ↦ Subtype.ext (hB q q.property fun v hv ↦ ?_))
  simpa using LinearMap.congr_fun hq ⟨v, hv⟩

/-- **Existence for the discrete saddle-point problem.** For finite-dimensional `V_h`, if
`z ∈ K_h` with `a(z, v) = 0` for all `v ∈ K_h` forces `z = 0`, and `q ∈ Q_h` with `b(v, q) = 0`
for all `v ∈ V_h` forces `q = 0`, then the discrete problem has a solution for all data: the
discrete operator is injective, hence surjective by dimension. -/
theorem exists_isDiscreteMixedSolution [FiniteDimensional 𝕜 Vh]
    (hA : ∀ z ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A z v = 0) → z = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0) (f : StrongDual 𝕜 V)
    (g : StrongDual 𝕜 Q) : ∃ uh ph, IsDiscreteMixedSolution A B Vh Qh f g uh ph := by
  have := finiteDimensional_of_forall_apply_eq_zero B hB
  -- The discrete operator `(u, p) ↦ (a(u, ·) + b(·, p), b(u, ·))` from `V_h × Q_h` to the
  -- algebraic dual of `V_h × Q_h`.
  let T : Vh × Qh →ₗ[𝕜] Dual 𝕜 Vh × Dual 𝕜 Qh :=
    ((ContinuousLinearMap.coeLM 𝕜).prodMap (ContinuousLinearMap.coeLM 𝕜)) ∘ₗ
      ((((ContinuousLinearMap.precomp 𝕜 Vh.subtypeL ∘L A ∘L Vh.subtypeL).coprod
        (ContinuousLinearMap.precomp 𝕜 Vh.subtypeL ∘L B.flip ∘L Qh.subtypeL)).prod
        (ContinuousLinearMap.precomp 𝕜 Qh.subtypeL ∘L B ∘L Vh.subtypeL ∘L
          ContinuousLinearMap.fst 𝕜 Vh Qh)) : Vh × Qh →L[𝕜] _).toLinearMap
  -- `T x` is the restriction of the data `(f, g)` exactly when `x` solves the discrete problem.
  have hT (x : Vh × Qh) (f : StrongDual 𝕜 V) (g : StrongDual 𝕜 Q) :
      T x = ((f.comp Vh.subtypeL).toLinearMap, (g.comp Qh.subtypeL).toLinearMap) ↔
        IsDiscreteMixedSolution A B Vh Qh f g x.1 x.2 := by
    simp only [T, Prod.ext_iff, LinearMap.ext_iff, Subtype.forall, LinearMap.comp_apply,
      LinearMap.prodMap_apply, ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.flip_apply]
    exact ⟨fun h ↦ ⟨x.1.property, x.2.property, h.1, h.2⟩, fun h ↦ ⟨h.first, h.second⟩⟩
  have hinj : Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx ↦ ?_
    have hx' := (hT x 0 0).1 (by rw [hx]; ext <;> simp)
    obtain ⟨h₁, h₂⟩ := hx'.unique hA hB isDiscreteMixedSolution_zero
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have hdim : finrank 𝕜 (Vh × Qh) = finrank 𝕜 (Dual 𝕜 Vh × Dual 𝕜 Qh) := by
    simp only [finrank_prod, Subspace.dual_finrank_eq]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    ((f.comp Vh.subtypeL).toLinearMap, (g.comp Qh.subtypeL).toLinearMap)
  exact ⟨x.1, x.2, (hT x f g).1 hx⟩

variable (A B Vh Qh) in
/-- **Discrete well-posedness.** For finite-dimensional `V_h` over a complete field, the discrete
saddle-point problem has exactly one solution for all data `(f, g)` if and only if
`a` satisfies the inf-sup condition `α_h ‖v‖ ≤ ‖a(v, ·)|_{K_h}‖` on the discrete kernel `K_h`
and `b` the discrete inf-sup condition `β_h ‖q‖ ≤ ‖b(·, q)|_{V_h}‖` on `Q_h`, for some
`α_h, β_h > 0`. Each side forces `Q_h` to be finite-dimensional, since `q ↦ b(·, q)` then
embeds `Q_h` into the dual of `V_h`. Ern–Guermond II, Proposition 50.1. -/
theorem existsUnique_isDiscreteMixedSolution_iff [CompleteSpace 𝕜] [FiniteDimensional 𝕜 Vh] :
    (∀ f g, ∃! up : V × Q, IsDiscreteMixedSolution A B Vh Qh f g up.1 up.2) ↔
      (∃ αh > (0 : ℝ), ∀ v : discreteKernel B Vh Qh,
          αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) ∧
        ∃ βh > (0 : ℝ), ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖ := by
  have : FiniteDimensional 𝕜 (discreteKernel B Vh Qh) :=
    Submodule.finiteDimensional_of_le (S₂ := Vh) fun _ hv ↦ (mem_discreteKernel.1 hv).1
  -- The inf-sup conditions say that the restricted forms are nondegenerate; for `b` this makes
  -- `Q_h` finite-dimensional.
  have hβ : (∃ βh > (0 : ℝ), ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) ↔
      ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0 := by
    refine ⟨fun ⟨βh, hβh, h⟩ q hq hq0 ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (B.flip (⟨q, hq⟩ : Qh)).comp Vh.subtypeL = 0 := by
        ext v
        simpa using hq0 v v.property
      have hle := h ⟨q, hq⟩
      rw [h0, norm_zero] at hle
      simpa using le_antisymm (nonpos_of_mul_nonpos_right hle hβh) (norm_nonneg _)
    · have := finiteDimensional_of_forall_apply_eq_zero B h
      rw [ContinuousLinearMap.exists_infSup_restrict_iff]
      simpa [ContinuousLinearMap.ext_iff] using h
  rw [hβ, ContinuousLinearMap.exists_infSup_restrict_iff]
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, zero_apply, Subtype.forall, Submodule.mk_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ f g ↦ ?_⟩
  · -- The discrete problem with zero data has only the zero solution.
    have h0 (u : V) (p : Q) (hup : IsDiscreteMixedSolution A B Vh Qh 0 0 u p) : u = 0 ∧ p = 0 :=
      Prod.ext_iff.1 ((h 0 0).unique (y₁ := (u, p)) (y₂ := (0, 0)) hup
        isDiscreteMixedSolution_zero)
    have hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0 := fun q hq hBq ↦
      (h0 0 q ⟨Vh.zero_mem, hq, fun v hv ↦ by simpa using hBq v hv, by simp⟩).2
    have := finiteDimensional_of_forall_apply_eq_zero B hB
    refine ⟨fun z hz hAz ↦ ?_, hB⟩
    -- `a(z, ·)` vanishes on `K_h`, so it agrees on `V_h` with `b(·, q)` for some `q ∈ Q_h`.
    obtain ⟨q, hq, hφ⟩ :=
      exists_mem_forall_apply_eq_of_forall_mem_discreteKernel B Vh Qh (A z) hAz
    refine (h0 z (-q) ⟨(mem_discreteKernel.1 hz).1, Qh.neg_mem hq, fun v hv ↦ ?_,
      fun q' hq' ↦ ?_⟩).1
    · simp [hφ v hv]
    · simpa using (mem_discreteKernel.1 hz).2 q' hq'
  · obtain ⟨uh, ph, h⟩ := exists_isDiscreteMixedSolution hA hB f g
    exact ⟨(uh, ph), h, fun up hup ↦ Prod.ext_iff.2 (hup.unique hA hB h)⟩

end WellPosedness

section QuasiOptimality

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u uh : V} {p ph : Q}

/-- **Quasi-optimality of mixed Galerkin approximation.** Let `V_h` be reflexive (for instance
finite-dimensional), let `a` satisfy the inf-sup condition with constant `α_h > 0` on the
discrete kernel `K_h` and `b` the discrete inf-sup condition with constant `β_h > 0` on
`V_h × Q_h`. If `(u, p)` solves the saddle-point problem and `(uh, ph)` the discrete problem with
the same data, then
`‖u - uh‖ + ‖p - ph‖ ≤ (1 + ‖A‖ / α_h) (1 + ‖A‖ / β_h) (1 + ‖B‖ / β_h) infDist u V_h
  + (1 + ‖B‖ / α_h + ‖B‖ / β_h + (‖B‖ / α_h) (‖A‖ / β_h)) infDist p Q_h`.
Ern–Guermond II, Lemmas 50.2 and 50.3. -/
theorem norm_sub_add_norm_sub_le_infDist (hVh : Surjective (inclusionInDoubleDual 𝕜 Vh))
    {αh βh : ℝ} (hαh : 0 < αh) (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph) :
    ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        (1 + ‖B‖ / αh + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * infDist p (Qh : Set Q) := by
  set cp := 1 + ‖B‖ / αh + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh
  -- The error bounds against a corrected `vh` of each `wh ∈ V_h`, and against each `qh ∈ Q_h`.
  have key (wh : V) (hwh : wh ∈ Vh) (qh : Q) (hqh : qh ∈ Qh) : ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * ‖u - wh‖ + cp * ‖p - qh‖ := by
    obtain ⟨vh, hvh, hZ, hvn⟩ := exists_mem_discreteConstraint_norm_sub_le B hVh hβh hB u hwh
    obtain ⟨h₁, h₂⟩ := norm_sub_le_of_isDiscreteMixedSolution hαh hβh hA hB hu huh hvh hZ hqh
    calc ‖u - uh‖ + ‖p - ph‖
        ≤ (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * ‖u - vh‖ + cp * ‖p - qh‖ := by
          linear_combination h₁ + h₂
      _ ≤ (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * ((1 + ‖B‖ / βh) * ‖u - wh‖) + cp * ‖p - qh‖ := by
          gcongr
      _ = _ := by ring
  have hstep (qh : Q) (hqh : qh ∈ Qh) : ‖u - uh‖ + ‖p - ph‖ ≤
      (1 + ‖A‖ / αh) * (1 + ‖A‖ / βh) * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        cp * ‖p - qh‖ := by
    rw [← sub_le_iff_le_add]
    refine le_mul_infDist ⟨0, Vh.zero_mem⟩ fun wh hwh ↦ ?_
    rw [sub_le_iff_le_add, dist_eq_norm]
    exact key wh hwh qh hqh
  rw [← sub_le_iff_le_add']
  refine le_mul_infDist ⟨0, Qh.zero_mem⟩ fun qh hqh ↦ ?_
  rw [sub_le_iff_le_add', dist_eq_norm]
  exact hstep qh hqh

variable (A B) in
/-- **Quasi-optimality under uniform inf-sup constants.** For constants `α₀, β₀ > 0` there is
`C ≥ 0` such that for every reflexive (for instance finite-dimensional) `V_h` and every `Q_h` on
which `a` satisfies the inf-sup condition with constant `α₀` on the discrete kernel and `b` the
discrete inf-sup condition with constant `β₀`, the Galerkin approximation `(uh, ph)` of a
solution `(u, p)` satisfies
`‖u - uh‖ + ‖p - ph‖ ≤ C (infDist u V_h + infDist p Q_h)`. Ern–Guermond II, Corollary 50.5. -/
theorem exists_mixed_quasi_optimal_constant {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ C ≥ (0 : ℝ), ∀ (Vh : Submodule 𝕜 V) (Qh : Submodule 𝕜 Q),
      Surjective (inclusionInDoubleDual 𝕜 Vh) →
      (∀ v : discreteKernel B Vh Qh,
        α₀ * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) →
      (∀ q : Qh, β₀ * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) →
      ∀ {f g u uh p ph}, IsMixedSolution A B f g u p →
        IsDiscreteMixedSolution A B Vh Qh f g uh ph →
        ‖u - uh‖ + ‖p - ph‖ ≤ C * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by
  set cu := (1 + ‖A‖ / α₀) * (1 + ‖A‖ / β₀) * (1 + ‖B‖ / β₀)
  set cp := 1 + ‖B‖ / α₀ + ‖B‖ / β₀ + ‖B‖ / α₀ * ‖A‖ / β₀
  refine ⟨cu + cp, by positivity, fun Vh Qh hVh hA hB f g u uh p ph hu huh ↦ ?_⟩
  have hdU : 0 ≤ infDist u (Vh : Set V) := infDist_nonneg
  have hdP : 0 ≤ infDist p (Qh : Set Q) := infDist_nonneg
  calc ‖u - uh‖ + ‖p - ph‖ ≤ cu * infDist u (Vh : Set V) + cp * infDist p (Qh : Set Q) :=
        norm_sub_add_norm_sub_le_infDist hVh hα₀ hβ₀ hA hB hu huh
    _ ≤ (cu + cp) * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by
        nlinarith [show 0 ≤ cu by positivity, show 0 ≤ cp by positivity]

end QuasiOptimality

end TauCeti
