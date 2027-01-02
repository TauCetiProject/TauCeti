/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.NumericalAnalysis.Galerkin.SaddlePoint
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Mixed Galerkin approximation of saddle-point problems

Let `A : V →L[𝕜] V⋆` and `B : V →L[𝕜] Q⋆` bundle bounded bilinear forms `a(u, v) = A u v` and
`b(v, q) = B v q`, as in `TauCeti.IsMixedSolution`. A mixed Galerkin method poses the
saddle-point problem on a pair of subspaces `V_h ⊆ V` and `Q_h ⊆ Q`, with test functions in the
same subspaces: find `(u_h, p_h) ∈ V_h × Q_h` with

* `a(u_h, v) + b(v, p_h) = f(v)` for all `v ∈ V_h`, and
* `b(u_h, q) = g(q)` for all `q ∈ Q_h`.

Its stability is governed by the discrete kernel
`K_h = {v ∈ V_h | b(v, q) = 0 for all q ∈ Q_h}`: by an inf-sup condition
`α_h ‖v‖ ≤ ‖a(v, ·)|_{K_h}‖` on `K_h`, and by the discrete inf-sup condition
`β_h ‖q‖ ≤ ‖b(·, q)|_{V_h}‖` on `Q_h`. This file shows that for finite-dimensional `V_h` and
`Q_h` these two conditions characterise unique solvability of the discrete problem, and proves the
error estimates of the method in terms of the two constants, which reduce the error analysis of
mixed finite element methods to approximation estimates.

## Main definitions and results

* `TauCeti.discreteKernel B Vh Qh`: the discrete kernel `K_h`.
* `TauCeti.IsDiscreteMixedSolution A B Vh Qh f g uh ph`: `(uh, ph)` solves the discrete problem.
* `TauCeti.existsUnique_isDiscreteMixedSolution_iff`: **discrete well-posedness**. For
  finite-dimensional `V_h` and `Q_h`, the discrete problem has exactly one solution for all data
  if and only if both inf-sup conditions hold with positive constants. The sufficiency half,
  `TauCeti.existsUnique_isDiscreteMixedSolution_of_infSup`, holds over any complete nontrivially
  normed field; the equivalence is stated over `ℝ` or `ℂ` (`RCLike`), where every functional on
  `K_h` extends to `V` by the Hahn–Banach theorem.
* `TauCeti.norm_sub_le_of_isDiscreteMixedSolution`: for every `vh ∈ V_h` with
  `b(vh, q) = b(u, q)` for `q ∈ Q_h` and every `qh ∈ Q_h`,
  `‖u - u_h‖ ≤ (1 + ‖A‖ / α_h) ‖u - vh‖ + (‖B‖ / α_h) ‖p - qh‖` and
  `‖p - p_h‖ ≤ (1 + ‖A‖ / α_h) (‖A‖ / β_h) ‖u - vh‖
    + (1 + ‖B‖ / β_h + (‖B‖ / α_h) (‖A‖ / β_h)) ‖p - qh‖`.
* `TauCeti.norm_sub_le_of_isDiscreteMixedSolution_of_le_ker`: when `K_h ⊆ ker B`, the pressure
  term drops out of the velocity bound.
* `TauCeti.exists_mem_discreteConstraint_norm_sub_le`: when `V_h` is reflexive (for instance
  finite-dimensional), every `wh ∈ V_h` can be corrected to some `vh ∈ V_h` with
  `b(vh, q) = b(u, q)` for `q ∈ Q_h` and `‖u - vh‖ ≤ (1 + ‖B‖ / β_h) ‖u - wh‖`, so the error
  bounds above control the error by best approximation from `V_h` and `Q_h`.
* `TauCeti.norm_sub_le_infDist_of_isDiscreteMixedSolution`: **quasi-optimality**. Combining the
  two, the errors `‖u - u_h‖` and `‖p - p_h‖` are bounded by explicit multiples of the best
  approximation errors `infDist u V_h` and `infDist p Q_h`.
* `ContinuousLinearMap.exists_mixed_quasi_optimal_constant`: when the two inf-sup conditions hold
  with fixed constants `α₀, β₀ > 0`, one constant `C`, depending only on `α₀`, `β₀`, `‖A‖` and
  `‖B‖`, gives `‖u - u_h‖ + ‖p - p_h‖ ≤ C (infDist u V_h + infDist p Q_h)` for every admissible
  pair of subspaces, so convergence of the best approximation errors gives convergence of the
  method.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Proposition 50.1, Lemmas 50.2 and 50.3, Corollary 50.5 and Remark 50.6.
* D. Boffi, F. Brezzi and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer, 2013, §5.2.
* An earlier formalization of a uniform quasi-optimality constant is
  `exists_mixed_quasi_optimal_constant` in B. Braams, `lean-NASC`,
  `NASC/Galerkin/VariationalAndMixed.lean`, <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Function Metric NormedSpace

namespace TauCeti

section Basic

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u uh : V} {p ph : Q}

variable (B Vh Qh) in
/-- The discrete kernel `K_h = {v ∈ V_h | b(v, q) = 0 for all q ∈ Q_h}` of the bilinear form
`b(v, q) = B v q` on the pair of subspaces `V_h ⊆ V` and `Q_h ⊆ Q`
(`TauCeti.mem_discreteKernel`). -/
noncomputable def discreteKernel : Submodule 𝕜 V :=
  Vh ⊓ ⨅ q : Qh, (B.flip (q : Q)).ker

/-- Membership in the discrete kernel: `v ∈ V_h` and `b(v, q) = 0` for all `q ∈ Q_h`. -/
@[simp]
theorem mem_discreteKernel {v : V} :
    v ∈ discreteKernel B Vh Qh ↔ v ∈ Vh ∧ ∀ q ∈ Qh, B v q = 0 := by
  simp [discreteKernel]

/-- The discrete kernel lies in the discrete velocity space. -/
theorem discreteKernel_le : discreteKernel B Vh Qh ≤ Vh :=
  inf_le_left

/-- The discrete kernel of a finite-dimensional velocity space is finite-dimensional. -/
instance [FiniteDimensional 𝕜 Vh] : FiniteDimensional 𝕜 (discreteKernel B Vh Qh) :=
  Submodule.finiteDimensional_of_le discreteKernel_le

/-- For the full spaces, the discrete kernel is the kernel of `B`. -/
@[simp]
theorem discreteKernel_top_top : discreteKernel B ⊤ ⊤ = B.ker := by
  ext v
  simp [ContinuousLinearMap.ext_iff]

variable (A B Vh Qh f g uh ph) in
/-- `(uh, ph)` solves the saddle-point problem with data `(f, g)` posed on the pair of subspaces
`V_h ⊆ V` and `Q_h ⊆ Q`: `uh ∈ V_h`, `ph ∈ Q_h`, `a(uh, v) + b(v, ph) = f(v)` for all `v ∈ V_h`
and `b(uh, q) = g(q)` for all `q ∈ Q_h`. -/
structure IsDiscreteMixedSolution : Prop where
  /-- The discrete velocity lies in `V_h`. -/
  mem_left : uh ∈ Vh
  /-- The discrete pressure lies in `Q_h`. -/
  mem_right : ph ∈ Qh
  /-- The first equation, `a(uh, v) + b(v, ph) = f(v)`, tested on `V_h`. -/
  first : ∀ v ∈ Vh, A uh v + B v ph = f v
  /-- The second equation, `b(uh, q) = g(q)`, tested on `Q_h`. -/
  second : ∀ q ∈ Qh, B uh q = g q

/-- On the full spaces, the discrete problem is the saddle-point problem itself. -/
@[simp]
theorem isDiscreteMixedSolution_top_top_iff :
    IsDiscreteMixedSolution A B ⊤ ⊤ f g uh ph ↔ IsMixedSolution A B f g uh ph := by
  rw [isMixedSolution_iff]
  exact ⟨fun h ↦ ⟨fun v ↦ h.first v trivial, fun q ↦ h.second q trivial⟩,
    fun h ↦ ⟨trivial, trivial, fun v _ ↦ h.1 v, fun q _ ↦ h.2 q⟩⟩

/-- **Galerkin orthogonality** for mixed problems: the error `(u - uh, p - ph)` of a discrete
solution satisfies the homogeneous equations when tested on `V_h × Q_h`. -/
theorem IsDiscreteMixedSolution.galerkin_orthogonality (hu : IsMixedSolution A B f g u p)
    (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph) :
    (∀ v ∈ Vh, A (u - uh) v + B v (p - ph) = 0) ∧ ∀ q ∈ Qh, B (u - uh) q = 0 := by
  rw [isMixedSolution_iff] at hu
  refine ⟨fun v hv ↦ ?_, fun q hq ↦ ?_⟩
  · have h₁ := hu.1 v
    have h₂ := huh.first v hv
    simp only [map_sub, sub_apply]
    linear_combination h₁ - h₂
  · simp [hu.2 q, huh.second q hq]

/-- The discrete problem is linear: the difference of two discrete solutions solves the discrete
problem with the difference of the data. -/
theorem IsDiscreteMixedSolution.sub {f' : StrongDual 𝕜 V} {g' : StrongDual 𝕜 Q} {uh' : V}
    {ph' : Q} (h : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    (h' : IsDiscreteMixedSolution A B Vh Qh f' g' uh' ph') :
    IsDiscreteMixedSolution A B Vh Qh (f - f') (g - g') (uh - uh') (ph - ph') where
  mem_left := Vh.sub_mem h.mem_left h'.mem_left
  mem_right := Qh.sub_mem h.mem_right h'.mem_right
  first v hv := by
    simp only [map_sub, sub_apply, ← h.first v hv, ← h'.first v hv]
    abel
  second q hq := by simp [h.second q hq, h'.second q hq]

/-- **Uniqueness for the discrete problem.** If `w ∈ K_h` with `a(w, v) = 0` for all `v ∈ K_h`
forces `w = 0`, and `q ∈ Q_h` with `b(v, q) = 0` for all `v ∈ V_h` forces `q = 0`, then the
discrete problem has at most one solution for given data. -/
theorem IsDiscreteMixedSolution.unique
    (hA : ∀ w ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A w v = 0) → w = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0) {uh' : V} {ph' : Q}
    (h : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    (h' : IsDiscreteMixedSolution A B Vh Qh f g uh' ph') : uh = uh' ∧ ph = ph' := by
  have hd := h.sub h'
  rw [sub_self, sub_self] at hd
  have hker : uh - uh' ∈ discreteKernel B Vh Qh :=
    mem_discreteKernel.2 ⟨hd.mem_left, fun q hq ↦ by simpa using hd.second q hq⟩
  -- On `K_h` the pressure term `b(v, ph - ph')` vanishes, so `a(uh - uh', ·) = 0` there.
  have hu : uh - uh' = 0 := hA _ hker fun v hv ↦ by
    simpa [(mem_discreteKernel.1 hv).2 _ hd.mem_right] using hd.first v (discreteKernel_le hv)
  refine ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (hB _ hd.mem_right fun v hv ↦ ?_)⟩
  simpa [hu] using hd.first v hv

/-- The velocity part of the error analysis. If `vh ∈ V_h` satisfies the discrete constraint of
`u` and the functionals `b(z, ·)`, `z ∈ K_h`, agree on `q'` and `ph`, then
`α_h ‖uh - vh‖ ≤ ‖A‖ ‖u - vh‖ + ‖B‖ ‖p - q'‖`. -/
private theorem mul_norm_sub_le_aux {αh : ℝ}
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    {vh : V} (hvh : vh ∈ Vh) (hZ : ∀ q ∈ Qh, B vh q = B u q) {q' : Q}
    (hq' : ∀ z ∈ discreteKernel B Vh Qh, B z q' = B z ph) :
    αh * ‖uh - vh‖ ≤ ‖A‖ * ‖u - vh‖ + ‖B‖ * ‖p - q'‖ := by
  have hw : uh - vh ∈ discreteKernel B Vh Qh := by
    refine mem_discreteKernel.2 ⟨Vh.sub_mem huh.mem_left hvh, fun q hq ↦ ?_⟩
    have h₁ := (huh.galerkin_orthogonality hu).2 q hq
    simp only [map_sub, sub_apply] at h₁ ⊢
    rw [hZ q hq]
    linear_combination -h₁
  refine (hA ⟨_, hw⟩).trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_)
  -- On `K_h`, `a(uh - vh, z) = a(u - vh, z) + b(z, p - q')` by Galerkin orthogonality.
  have hz := (huh.galerkin_orthogonality hu).1 z (mem_discreteKernel.1 z.property).1
  have hq'z := hq' z z.property
  have key : A (uh - vh) z = A (u - vh) z + B z (p - q') := by
    simp only [map_sub, sub_apply] at hz ⊢
    linear_combination -hz + hq'z
  calc ‖(A (uh - vh)).comp (discreteKernel B Vh Qh).subtypeL z‖
      = ‖A (u - vh) z + B z (p - q')‖ := by
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, key]
    _ ≤ ‖A (u - vh) z‖ + ‖B z (p - q')‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖u - vh‖ * ‖(z : V)‖ + ‖B‖ * ‖(z : V)‖ * ‖p - q'‖ := by
      grw [A.le_opNorm₂, B.le_opNorm₂]
    _ = (‖A‖ * ‖u - vh‖ + ‖B‖ * ‖p - q'‖) * ‖z‖ := by rw [Submodule.norm_coe]; ring

/-- The pressure part of the error analysis:
`‖p - ph‖ ≤ (‖A‖ / β_h) ‖u - uh‖ + (1 + ‖B‖ / β_h) ‖p - qh‖` for every `qh ∈ Q_h`. -/
private theorem norm_sub_le_aux {βh : ℝ} (hβh : 0 < βh)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    {qh : Q} (hqh : qh ∈ Qh) :
    ‖p - ph‖ ≤ ‖A‖ / βh * ‖u - uh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖ := by
  -- `b(v, ph - qh) = a(u - uh, v) + b(v, p - qh)` on `V_h`, so `β_h ‖ph - qh‖` is bounded.
  have hr : βh * ‖ph - qh‖ ≤ ‖A‖ * ‖u - uh‖ + ‖B‖ * ‖p - qh‖ := by
    refine (hB ⟨_, Qh.sub_mem huh.mem_right hqh⟩).trans
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    have hv := (huh.galerkin_orthogonality hu).1 v v.property
    have key : B v (ph - qh) = A (u - uh) v + B v (p - qh) := by
      simp only [map_sub] at hv ⊢
      linear_combination -hv
    calc ‖(B.flip (ph - qh)).comp Vh.subtypeL v‖ = ‖A (u - uh) v + B v (p - qh)‖ := by
          rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
            ContinuousLinearMap.flip_apply, key]
      _ ≤ ‖A (u - uh) v‖ + ‖B v (p - qh)‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖u - uh‖ * ‖(v : V)‖ + ‖B‖ * ‖(v : V)‖ * ‖p - qh‖ := by
        grw [A.le_opNorm₂, B.le_opNorm₂]
      _ = (‖A‖ * ‖u - uh‖ + ‖B‖ * ‖p - qh‖) * ‖v‖ := by rw [Submodule.norm_coe]; ring
  have hr' : ‖ph - qh‖ ≤ (‖A‖ * ‖u - uh‖ + ‖B‖ * ‖p - qh‖) / βh := by
    rwa [le_div_iff₀' hβh]
  calc ‖p - ph‖ ≤ ‖p - qh‖ + ‖qh - ph‖ := norm_sub_le_norm_sub_add_norm_sub p qh ph
    _ = ‖p - qh‖ + ‖ph - qh‖ := by rw [norm_sub_rev qh ph]
    _ ≤ ‖p - qh‖ + (‖A‖ * ‖u - uh‖ + ‖B‖ * ‖p - qh‖) / βh := by grw [hr']
    _ = ‖A‖ / βh * ‖u - uh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖ := by ring

/-- **Error bounds for mixed Galerkin approximation.** Let `(u, p)` solve the saddle-point
problem and `(uh, ph)` its Galerkin approximation on `V_h × Q_h`, where `a` satisfies the
inf-sup condition with constant `α_h > 0` on the discrete kernel `K_h` and `b` the discrete
inf-sup condition with constant `β_h > 0`. Then for every `vh ∈ V_h` with `b(vh, q) = b(u, q)`
for `q ∈ Q_h`, and every `qh ∈ Q_h`,
`‖u - uh‖ ≤ (1 + ‖A‖ / α_h) ‖u - vh‖ + (‖B‖ / α_h) ‖p - qh‖` and
`‖p - ph‖ ≤ (1 + ‖A‖ / α_h) (‖A‖ / β_h) ‖u - vh‖
  + (1 + ‖B‖ / β_h + (‖B‖ / α_h) (‖A‖ / β_h)) ‖p - qh‖`.
Ern–Guermond II, Lemma 50.2. -/
theorem norm_sub_le_of_isDiscreteMixedSolution {αh βh : ℝ} (hαh : 0 < αh) (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    {vh : V} (hvh : vh ∈ Vh) (hZ : ∀ q ∈ Qh, B vh q = B u q) {qh : Q} (hqh : qh ∈ Qh) :
    ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * ‖u - vh‖ + ‖B‖ / αh * ‖p - qh‖ ∧
      ‖p - ph‖ ≤ (1 + ‖A‖ / αh) * ‖A‖ / βh * ‖u - vh‖ +
        (1 + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * ‖p - qh‖ := by
  -- On `K_h`, `b(z, qh) = 0 = b(z, ph)` since both lie in `Q_h`.
  have hw := mul_norm_sub_le_aux hA hu huh hvh hZ (q' := qh) fun z hz ↦ by
    rw [(mem_discreteKernel.1 hz).2 _ hqh, (mem_discreteKernel.1 hz).2 _ huh.mem_right]
  have hw' : ‖uh - vh‖ ≤ (‖A‖ * ‖u - vh‖ + ‖B‖ * ‖p - qh‖) / αh := by rwa [le_div_iff₀' hαh]
  have hu' : ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * ‖u - vh‖ + ‖B‖ / αh * ‖p - qh‖ :=
    calc ‖u - uh‖ ≤ ‖u - vh‖ + ‖vh - uh‖ := norm_sub_le_norm_sub_add_norm_sub u vh uh
      _ = ‖u - vh‖ + ‖uh - vh‖ := by rw [norm_sub_rev vh uh]
      _ ≤ ‖u - vh‖ + (‖A‖ * ‖u - vh‖ + ‖B‖ * ‖p - qh‖) / αh := by grw [hw']
      _ = (1 + ‖A‖ / αh) * ‖u - vh‖ + ‖B‖ / αh * ‖p - qh‖ := by ring
  refine ⟨hu', (norm_sub_le_aux hβh hB hu huh hqh).trans ?_⟩
  calc ‖A‖ / βh * ‖u - uh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖
      ≤ ‖A‖ / βh * ((1 + ‖A‖ / αh) * ‖u - vh‖ + ‖B‖ / αh * ‖p - qh‖) +
        (1 + ‖B‖ / βh) * ‖p - qh‖ := by grw [hu']
    _ = (1 + ‖A‖ / αh) * ‖A‖ / βh * ‖u - vh‖ +
        (1 + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * ‖p - qh‖ := by ring

/-- **Error bounds for a conforming discrete kernel.** If, in addition to the hypotheses of
`TauCeti.norm_sub_le_of_isDiscreteMixedSolution`, the discrete kernel lies in `ker B`, the
pressure term drops out of the velocity bound:
`‖u - uh‖ ≤ (1 + ‖A‖ / α_h) ‖u - vh‖` and
`‖p - ph‖ ≤ (1 + ‖A‖ / α_h) (‖A‖ / β_h) ‖u - vh‖ + (1 + ‖B‖ / β_h) ‖p - qh‖`.
Ern–Guermond II, Lemma 50.2. -/
theorem norm_sub_le_of_isDiscreteMixedSolution_of_le_ker {αh βh : ℝ}
    (hker : discreteKernel B Vh Qh ≤ B.ker) (hαh : 0 < αh) (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph)
    {vh : V} (hvh : vh ∈ Vh) (hZ : ∀ q ∈ Qh, B vh q = B u q) {qh : Q} (hqh : qh ∈ Qh) :
    ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * ‖u - vh‖ ∧
      ‖p - ph‖ ≤ (1 + ‖A‖ / αh) * ‖A‖ / βh * ‖u - vh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖ := by
  -- On `K_h ⊆ ker B`, `b(z, ·) = 0`, so `p` itself is an admissible comparison pressure.
  have hw := mul_norm_sub_le_aux hA hu huh hvh hZ (q' := p) fun z hz ↦ by
    have hz : B z = 0 := hker hz
    simp [hz]
  rw [sub_self, norm_zero, mul_zero, add_zero] at hw
  have hw' : ‖uh - vh‖ ≤ ‖A‖ * ‖u - vh‖ / αh := by rwa [le_div_iff₀' hαh]
  have hu' : ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * ‖u - vh‖ :=
    calc ‖u - uh‖ ≤ ‖u - vh‖ + ‖vh - uh‖ := norm_sub_le_norm_sub_add_norm_sub u vh uh
      _ = ‖u - vh‖ + ‖uh - vh‖ := by rw [norm_sub_rev vh uh]
      _ ≤ ‖u - vh‖ + ‖A‖ * ‖u - vh‖ / αh := by grw [hw']
      _ = (1 + ‖A‖ / αh) * ‖u - vh‖ := by ring
  refine ⟨hu', (norm_sub_le_aux hβh hB hu huh hqh).trans ?_⟩
  calc ‖A‖ / βh * ‖u - uh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖
      ≤ ‖A‖ / βh * ((1 + ‖A‖ / αh) * ‖u - vh‖) + (1 + ‖B‖ / βh) * ‖p - qh‖ := by grw [hu']
    _ = (1 + ‖A‖ / αh) * ‖A‖ / βh * ‖u - vh‖ + (1 + ‖B‖ / βh) * ‖p - qh‖ := by ring

end Basic

section WellPosedness

variable {𝕜 V Q : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- On finite-dimensional trial spaces, injectivity of the first pairing on the
discrete kernel and of the transposed constraint pairing on the pressure space
give a unique discrete mixed solution for every pair of loads. -/
theorem existsUnique_isDiscreteMixedSolution_of_injective {A : V →L[𝕜] StrongDual 𝕜 V}
    {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V} {Qh : Submodule 𝕜 Q}
    [FiniteDimensional 𝕜 Vh] [FiniteDimensional 𝕜 Qh]
    (hA : ∀ w ∈ discreteKernel B Vh Qh, (∀ v ∈ discreteKernel B Vh Qh, A w v = 0) → w = 0)
    (hB : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0)
    (f : StrongDual 𝕜 V) (g : StrongDual 𝕜 Q) :
    ∃! up : V × Q, IsDiscreteMixedSolution A B Vh Qh f g up.1 up.2 := by
  -- The discrete operator `(u, p) ↦ (a(u, ·) + b(·, p), b(u, ·))` from `V_h × Q_h` to
  -- `V_h⋆ × Q_h⋆` is injective, hence onto, since both sides have the same dimension.
  let L : (Vh × Qh) →ₗ[𝕜] StrongDual 𝕜 Vh × StrongDual 𝕜 Qh :=
    (((ContinuousLinearMap.precomp 𝕜 Vh.subtypeL ∘L A ∘L Vh.subtypeL).coprod
      (ContinuousLinearMap.precomp 𝕜 Vh.subtypeL ∘L B.flip ∘L Qh.subtypeL)).prod
      (ContinuousLinearMap.precomp 𝕜 Qh.subtypeL ∘L B ∘L Vh.subtypeL ∘L
        ContinuousLinearMap.fst 𝕜 Vh Qh) : (Vh × Qh) →L[𝕜] StrongDual 𝕜 Vh × StrongDual 𝕜 Qh)
  have hL (f' : StrongDual 𝕜 V) (g' : StrongDual 𝕜 Q) (x : Vh × Qh) :
      L x = (f'.comp Vh.subtypeL, g'.comp Qh.subtypeL) ↔
        IsDiscreteMixedSolution A B Vh Qh f' g' x.1 x.2 := by
    simp only [L, Prod.ext_iff, ContinuousLinearMap.ext_iff]
    exact ⟨fun h ↦ ⟨x.1.property, x.2.property, fun v hv ↦ by simpa using h.1 ⟨v, hv⟩,
        fun q hq ↦ by simpa using h.2 ⟨q, hq⟩⟩,
      fun h ↦ ⟨fun v ↦ by simpa using h.first v v.property,
        fun q ↦ by simpa using h.second q q.property⟩⟩
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := (hL 0 0 x).1 (by simp [hx, Prod.zero_eq_mk])
    obtain ⟨h₁, h₂⟩ := h0.unique hA hB (uh' := 0) (ph' := 0)
      ⟨Vh.zero_mem, Qh.zero_mem, by simp, by simp⟩
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  have hdim : Module.finrank 𝕜 (Vh × Qh) =
      Module.finrank 𝕜 (StrongDual 𝕜 Vh × StrongDual 𝕜 Qh) := by
    simp only [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq]
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj
    (f.comp Vh.subtypeL, g.comp Qh.subtypeL)
  exact ⟨((x.1 : V), (x.2 : Q)), (hL f g x).1 hx, fun y hy ↦ by
    obtain ⟨h₁, h₂⟩ := hy.unique hA hB ((hL f g x).1 hx)
    exact Prod.ext h₁ h₂⟩

/-- **Discrete well-posedness, sufficiency.** Let `V_h` and `Q_h` be finite-dimensional, let `a`
satisfy the inf-sup condition with constant `α_h > 0` on the discrete kernel `K_h` and `b` the
discrete inf-sup condition with constant `β_h > 0` on `V_h × Q_h`. Then the discrete problem has
exactly one solution for all data. Ern–Guermond II, Proposition 50.1. -/
theorem existsUnique_isDiscreteMixedSolution_of_infSup (A : V →L[𝕜] StrongDual 𝕜 V)
    (B : V →L[𝕜] StrongDual 𝕜 Q) {Vh : Submodule 𝕜 V} {Qh : Submodule 𝕜 Q}
    [FiniteDimensional 𝕜 Vh] [FiniteDimensional 𝕜 Qh] {αh βh : ℝ} (hαh : 0 < αh)
    (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) (f : StrongDual 𝕜 V)
    (g : StrongDual 𝕜 Q) :
    ∃! up : V × Q, IsDiscreteMixedSolution A B Vh Qh f g up.1 up.2 := by
  -- The two inf-sup conditions give the injectivity hypotheses of the uniqueness theorem.
  have hA' : ∀ w ∈ discreteKernel B Vh Qh,
      (∀ v ∈ discreteKernel B Vh Qh, A w v = 0) → w = 0 := fun w hw h ↦ by
    simpa using eq_zero_of_mul_norm_le_norm hαh (hA ⟨w, hw⟩) (by ext v; exact h v v.property)
  have hB' : ∀ q ∈ Qh, (∀ v ∈ Vh, B v q = 0) → q = 0 := fun q hq h ↦ by
    simpa using eq_zero_of_mul_norm_le_norm hβh (hB ⟨q, hq⟩) (by ext v; exact h v v.property)
  exact existsUnique_isDiscreteMixedSolution_of_injective hA' hB' f g

end WellPosedness

section WellPosednessIff

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- **Discrete well-posedness.** For finite-dimensional `V_h` and `Q_h`, the discrete problem has
exactly one solution for all data if and only if `a` satisfies the inf-sup condition with some
constant `α_h > 0` on the discrete kernel `K_h` and `b` the discrete inf-sup condition with some
constant `β_h > 0` on `V_h × Q_h`. Ern–Guermond II, Proposition 50.1. -/
theorem existsUnique_isDiscreteMixedSolution_iff (A : V →L[𝕜] StrongDual 𝕜 V)
    (B : V →L[𝕜] StrongDual 𝕜 Q) (Vh : Submodule 𝕜 V) (Qh : Submodule 𝕜 Q)
    [FiniteDimensional 𝕜 Vh] [FiniteDimensional 𝕜 Qh] :
    (∀ f g, ∃! up : V × Q, IsDiscreteMixedSolution A B Vh Qh f g up.1 up.2) ↔
      (∃ αh > (0 : ℝ), ∀ v : discreteKernel B Vh Qh,
          αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) ∧
        ∃ βh > (0 : ℝ), ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨⟨αh, hαh, hA⟩, βh, hβh, hB⟩ ↦
    existsUnique_isDiscreteMixedSolution_of_infSup A B hαh hβh hA hB⟩
  · -- `v ↦ a(v, ·)` maps `K_h` onto `K_h⋆`: extend a functional on `K_h` to `V` by Hahn–Banach
    -- and solve with `g = 0`. In finite dimension it is then bijective.
    set K := discreteKernel B Vh Qh
    let T : K →ₗ[𝕜] StrongDual 𝕜 K :=
      (ContinuousLinearMap.precomp 𝕜 K.subtypeL ∘L A ∘L K.subtypeL : K →L[𝕜] StrongDual 𝕜 K)
    have hT : (fun v : K ↦ (A v).comp K.subtypeL) = T := funext fun v ↦ by ext; simp [T]
    have hsurj : Function.Surjective T := fun φ ↦ by
      obtain ⟨f, hf, -⟩ := exists_extension_norm_eq K φ
      obtain ⟨⟨u, p⟩, hup, -⟩ := h f 0
      have hu : u ∈ K :=
        mem_discreteKernel.2 ⟨hup.mem_left, fun q hq ↦ by simpa using hup.second q hq⟩
      refine ⟨⟨u, hu⟩, ContinuousLinearMap.ext fun z ↦ ?_⟩
      have hz := hup.first z (discreteKernel_le z.property)
      rw [(mem_discreteKernel.1 z.property).2 p hup.mem_right, add_zero, hf] at hz
      simpa [T] using hz
    refine ((ContinuousLinearMap.bijective_restrict_iff A K K).1 ?_).2
    rw [hT]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ContinuousLinearMap.dual_finrank_eq.symm).2 hsurj, hsurj⟩
  · -- `q ↦ b(·, q)|_{V_h}` is injective on `Q_h`: if `b(·, q₁)` and `b(·, q₂)` agree on `V_h`,
    -- then `(0, q₁)` and `(0, q₂)` solve the same problem. In finite dimension it is then
    -- bounded below.
    refine (ContinuousLinearMap.injective_restrict_iff B.flip Qh Vh).1 fun q₁ q₂ hq ↦ ?_
    have hsol (q : Qh) (hq : (B.flip q).comp Vh.subtypeL = (B.flip q₁).comp Vh.subtypeL) :
        IsDiscreteMixedSolution A B Vh Qh (B.flip q₁) 0 0 q :=
      ⟨Vh.zero_mem, q.property, fun v hv ↦ by simpa using congr($hq ⟨v, hv⟩),
        fun _ _ ↦ by simp⟩
    exact Subtype.ext (congrArg Prod.snd
      ((h _ 0).unique (y₁ := (0, q₁)) (y₂ := (0, q₂)) (hsol q₁ rfl) (hsol q₂ hq.symm)))

end WellPosednessIff

section BestApproximation

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]

/-- **Best approximation under the discrete constraint.** Let `V_h` be reflexive (for instance
finite-dimensional) and let `b` satisfy the discrete inf-sup condition with constant
`β_h > 0` on `V_h × Q_h`. Then every `wh ∈ V_h` can be corrected to some `vh ∈ V_h` with
`b(vh, q) = b(u, q)` for all `q ∈ Q_h` and `‖u - vh‖ ≤ (1 + ‖B‖ / β_h) ‖u - wh‖`.
Ern–Guermond II, Lemma 50.3 and Remark 50.6; the correction is the lifting of
`q ↦ b(u - wh, q)` on `Q_h` through `b` restricted to `V_h × Q_h`. -/
theorem exists_mem_discreteConstraint_norm_sub_le (B : V →L[𝕜] StrongDual 𝕜 Q)
    {Vh : Submodule 𝕜 V} {Qh : Submodule 𝕜 Q} (hVh : Surjective (inclusionInDoubleDual 𝕜 Vh))
    {βh : ℝ} (hβh : 0 < βh) (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) (u : V)
    {wh : V} (hwh : wh ∈ Vh) :
    ∃ vh ∈ Vh, (∀ q ∈ Qh, B vh q = B u q) ∧ ‖u - vh‖ ≤ (1 + ‖B‖ / βh) * ‖u - wh‖ := by
  -- The form `b` restricted to `V_h × Q_h`.
  let Bh : Vh →L[𝕜] StrongDual 𝕜 Qh :=
    ContinuousLinearMap.precomp 𝕜 Qh.subtypeL ∘L B ∘L Vh.subtypeL
  have hBh : ∀ q, βh * ‖q‖ ≤ ‖Bh.flip q‖ := fun q ↦ by
    have hq : Bh.flip q = (B.flip q).comp Vh.subtypeL := by
      ext v
      simp [Bh]
    exact hq ▸ hB q
  -- Lift the residual `q ↦ b(u - wh, q)` on `Q_h` to a correction `z ∈ V_h`.
  obtain ⟨z, hz, hzn⟩ := exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip hVh Bh hβh hBh
    ((B (u - wh)).comp Qh.subtypeL)
  have hres : ‖(B (u - wh)).comp Qh.subtypeL‖ ≤ ‖B‖ * ‖u - wh‖ :=
    calc ‖(B (u - wh)).comp Qh.subtypeL‖ ≤ ‖B (u - wh)‖ * ‖Qh.subtypeL‖ := by
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B‖ * ‖u - wh‖ * 1 := by
          grw [B.le_opNorm, Submodule.norm_subtypeL_le]
      _ = ‖B‖ * ‖u - wh‖ := mul_one _
  have hz' : ‖(z : V)‖ ≤ ‖B‖ * ‖u - wh‖ / βh := by
    rw [Submodule.norm_coe, le_div_iff₀' hβh]
    exact hzn.trans hres
  refine ⟨wh + z, Vh.add_mem hwh z.property, fun q hq ↦ ?_, ?_⟩
  · have := congr($hz ⟨q, hq⟩)
    simp only [Bh, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.precomp_apply] at this
    rw [map_add, add_apply, this, map_sub, sub_apply]
    ring
  · calc ‖u - (wh + z)‖ = ‖(u - wh) - z‖ := by rw [sub_add_eq_sub_sub]
      _ ≤ ‖u - wh‖ + ‖(z : V)‖ := norm_sub_le _ _
      _ ≤ ‖u - wh‖ + ‖B‖ * ‖u - wh‖ / βh := by grw [hz']
      _ = (1 + ‖B‖ / βh) * ‖u - wh‖ := by ring

end BestApproximation

section QuasiOptimality

variable {𝕜 V Q : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
  {A : V →L[𝕜] StrongDual 𝕜 V} {B : V →L[𝕜] StrongDual 𝕜 Q} {Vh : Submodule 𝕜 V}
  {Qh : Submodule 𝕜 Q} {f : StrongDual 𝕜 V} {g : StrongDual 𝕜 Q} {u uh : V} {p ph : Q}

/-- **Quasi-optimality of mixed Galerkin approximation.** Let `(u, p)` solve the saddle-point
problem and `(uh, ph)` its Galerkin approximation on `V_h × Q_h`, with `V_h` reflexive (for
instance finite-dimensional), `a` satisfying the inf-sup condition with constant `α_h > 0` on the
discrete kernel `K_h` and `b` the discrete inf-sup condition with constant `β_h > 0`. Then the
errors are bounded by the best approximation errors `infDist u V_h` and `infDist p Q_h`:
`‖u - uh‖ ≤ (1 + ‖A‖ / α_h) (1 + ‖B‖ / β_h) infDist u V_h + (‖B‖ / α_h) infDist p Q_h` and
`‖p - ph‖ ≤ (1 + ‖A‖ / α_h) (‖A‖ / β_h) (1 + ‖B‖ / β_h) infDist u V_h
  + (1 + ‖B‖ / β_h + (‖B‖ / α_h) (‖A‖ / β_h)) infDist p Q_h`.
Ern–Guermond II, Lemmas 50.2 and 50.3. -/
theorem norm_sub_le_infDist_of_isDiscreteMixedSolution
    (hVh : Surjective (inclusionInDoubleDual 𝕜 Vh)) {αh βh : ℝ} (hαh : 0 < αh) (hβh : 0 < βh)
    (hA : ∀ v : discreteKernel B Vh Qh,
      αh * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖)
    (hB : ∀ q : Qh, βh * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖)
    (hu : IsMixedSolution A B f g u p) (huh : IsDiscreteMixedSolution A B Vh Qh f g uh ph) :
    ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        ‖B‖ / αh * infDist p (Qh : Set Q) ∧
      ‖p - ph‖ ≤ (1 + ‖A‖ / αh) * ‖A‖ / βh * (1 + ‖B‖ / βh) * infDist u (Vh : Set V) +
        (1 + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * infDist p (Qh : Set Q) := by
  -- Against every `wh ∈ V_h` and `qh ∈ Q_h`: correct `wh` to satisfy the discrete constraint,
  -- then apply the error bounds.
  have key : ∀ wh ∈ Vh, ∀ qh ∈ Qh,
      ‖u - uh‖ ≤ (1 + ‖A‖ / αh) * (1 + ‖B‖ / βh) * dist u wh + ‖B‖ / αh * dist p qh ∧
        ‖p - ph‖ ≤ (1 + ‖A‖ / αh) * ‖A‖ / βh * (1 + ‖B‖ / βh) * dist u wh +
          (1 + ‖B‖ / βh + ‖B‖ / αh * ‖A‖ / βh) * dist p qh := fun wh hwh qh hqh ↦ by
    obtain ⟨vh, hvh, hZ, hv⟩ := exists_mem_discreteConstraint_norm_sub_le B hVh hβh hB u hwh
    obtain ⟨h₁, h₂⟩ :=
      norm_sub_le_of_isDiscreteMixedSolution hαh hβh hA hB hu huh hvh hZ hqh
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · grw [h₁, hv]
      exact le_of_eq (by ring)
    · grw [h₂, hv]
      exact le_of_eq (by ring)
  exact ⟨le_mul_infDist_add_mul_infDist ⟨0, Vh.zero_mem⟩ ⟨0, Qh.zero_mem⟩
      fun wh hwh qh hqh ↦ (key wh hwh qh hqh).1,
    le_mul_infDist_add_mul_infDist ⟨0, Vh.zero_mem⟩ ⟨0, Qh.zero_mem⟩
      fun wh hwh qh hqh ↦ (key wh hwh qh hqh).2⟩

variable (A B) in
/-- **Quasi-optimality under uniform inf-sup constants.** Given `α₀, β₀ > 0`, there is a constant
`C`, depending only on `α₀`, `β₀`, `‖A‖` and `‖B‖`, such that for every pair of subspaces
`V_h ⊆ V` and `Q_h ⊆ Q`, with `V_h` reflexive (for instance finite-dimensional, by
`TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional`), on which `a` satisfies the
inf-sup condition with constant `α₀` on the discrete kernel and `b` the discrete inf-sup condition
with constant `β₀`, every discrete solution `(uh, ph)` satisfies
`‖u - uh‖ + ‖p - ph‖ ≤ C (infDist u V_h + infDist p Q_h)`. Ern–Guermond II, Corollary 50.5. -/
theorem _root_.ContinuousLinearMap.exists_mixed_quasi_optimal_constant {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ C ≥ (0 : ℝ), ∀ (Vh : Submodule 𝕜 V) (Qh : Submodule 𝕜 Q),
      Surjective (inclusionInDoubleDual 𝕜 Vh) →
      (∀ v : discreteKernel B Vh Qh,
        α₀ * ‖v‖ ≤ ‖(A v).comp (discreteKernel B Vh Qh).subtypeL‖) →
      (∀ q : Qh, β₀ * ‖q‖ ≤ ‖(B.flip q).comp Vh.subtypeL‖) →
      ∀ {f g u uh p ph}, IsMixedSolution A B f g u p →
        IsDiscreteMixedSolution A B Vh Qh f g uh ph →
        ‖u - uh‖ + ‖p - ph‖ ≤ C * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by
  -- The coefficients of `infDist u V_h` and `infDist p Q_h` in the sum of the velocity and
  -- pressure bounds of `TauCeti.norm_sub_le_infDist_of_isDiscreteMixedSolution`.
  set Cu := (1 + ‖A‖ / α₀) * (1 + ‖B‖ / β₀) * (1 + ‖A‖ / β₀)
  set Cp := 1 + ‖B‖ / β₀ + ‖B‖ / α₀ * (1 + ‖A‖ / β₀)
  refine ⟨max Cu Cp, le_max_of_le_right (by positivity), fun Vh Qh hVh hA hB f g u uh p ph hu
    huh ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := norm_sub_le_infDist_of_isDiscreteMixedSolution hVh hα₀ hβ₀ hA hB hu huh
  have hdu := infDist_nonneg (x := u) (s := (Vh : Set V))
  have hdp := infDist_nonneg (x := p) (s := (Qh : Set Q))
  calc ‖u - uh‖ + ‖p - ph‖ ≤ Cu * infDist u (Vh : Set V) + Cp * infDist p (Qh : Set Q) := by
        grw [h₁, h₂]
        exact le_of_eq (by ring)
    _ ≤ max Cu Cp * infDist u (Vh : Set V) + max Cu Cp * infDist p (Qh : Set Q) := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = max Cu Cp * (infDist u (Vh : Set V) + infDist p (Qh : Set Q)) := by ring

end QuasiOptimality

end TauCeti
