/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.LinearAlgebra.Determinant.Endomorphism
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Data.SignType.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Instances.Real.TwistedExtension

/-!
# Linear equations on sections of a flat bundle over the circle

Let `Q : X →L[ℝ] X` be a bounded operator on a Banach space `X` and `d` a period. The sections of
the flat bundle over the circle `ℝ / dℤ` with fibre `X` and monodromy `Q`, read on the universal
cover, are the maps `w : ℝ → X` with `w (t + d) = Q (w t)`. Let `M : ℝ → (X →L[ℝ] X)` be a
continuous path of bounded operators compatible with the monodromy,
`M (t + d) ∘ Q = Q ∘ M t`, so that `M` is an endomorphism of the flat bundle, and let
`Ψ = TauCeti.dysonSeriesLeft M` be the propagator of `w' = M w`. On sections the first-order
operator

`L w = w' - M w`

(`TauCeti.monodromyLinearOperator`) maps the `C¹` sections (`TauCeti.monodromyContDiff`) to the
continuous sections (`TauCeti.monodromyContinuous`). This file computes its kernel and cokernel in
terms of the finite complex `Q - Ψ(d) : X → X`.

By variation of constants, a solution of `w' = M w + f` satisfies `w d = Ψ(d) (w 0) + E f`, where

`E f = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`

(`TauCeti.monodromyEndpoint`) is the value at time `d` of the solution with zero initial value.
Such a solution is a section exactly when `w d = Q (w 0)`
(`TauCeti.forall_add_eq_apply_iff_apply_eq_apply`): the difference `w (t + d) - Q (w t)` solves
`v' = M (t + d) v` by the compatibility of `M` with `Q`, and vanishes at `0`. So a solution is a
section exactly when `(Q - Ψ(d)) (w 0) = E f`. Hence:

* evaluation at `0` is a linear equivalence from the kernel of `L` onto the kernel of `Q - Ψ(d)`
  (`TauCeti.kerMonodromyLinearOperatorEquiv`), with inverse `x ↦ (t ↦ Ψ t x)`;
* `f` lies in the range of `L` exactly when `E f` lies in the range of `Q - Ψ(d)`
  (`TauCeti.mem_range_monodromyLinearOperator_iff`);
* for `d > 0` and `Q` bijective the endpoint map `E` is surjective
  (`TauCeti.monodromyEndpoint_surjective`), since a forcing on `[0, d]` vanishing at both ends
  extends to a section (`TauCeti.exists_continuous_add_eq_apply_eqOn`), so it induces a linear
  equivalence from the cokernel of `L` onto the cokernel of `Q - Ψ(d)`
  (`TauCeti.quotientRangeMonodromyLinearOperatorEquiv`).

In finite dimension, for `d ≠ 0` and every `Q`, the kernel and cokernel of `L` have the same
dimension (`TauCeti.finrank_ker_monodromyLinearOperator_eq_finrank_quotient_range`): `Q` is
nilpotent on one summand of its Fitting decomposition, which lies in the range of `Q - Ψ(d)`, and
bijective on the other. In finite dimension, for every `d` and `Q`, `L` is bijective exactly when
`det (Q - Ψ(d)) ≠ 0`
(`TauCeti.bijective_monodromyLinearOperator_iff_det_ne_zero`).
The two identifications identify the determinant line `det L = det (ker L) ⊗ (det (coker L))^*`
with that of `Q - Ψ(d)` (`TauCeti.detLineMonodromyLinearOperatorEquiv`), with no assumption on the
kernel: when `Q - Ψ(d)` is not invertible, the whole determinant line of its kernel and cokernel is
kept, with no choice of complement. When `L` is bijective, the canonical trivialization of
the determinant line of the endomorphism `Q - Ψ(d)` and the trivialization of `det L` given by
bijectivity differ by `det (Q - Ψ(d))`
(`TauCeti.detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`), so the two orientations differ by
its sign (`TauCeti.sign_detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`).

**The trivial connection (`M = 0`).** For `M = 0` the propagator is the identity, so `L = d/dt` on
sections of the flat bundle, and its kernel, the flat sections, is the space of fixed vectors of
`Q`. For `d > 0` and `Q` bijective its cokernel is the cokernel of `Q - 1`, through the integral
`f ↦ ∫₀ᵈ f` (`TauCeti.monodromyEndpoint_const_zero_apply`). For the
monodromy `Q = φ^*` of the mapping torus of a surface diffeomorphism `φ` acting on `H¹(F; ℝ)`,
this is the Wang complex `1 - φ^*` up to sign.

**Scalar twists.** For `Q = ε • 1` and a `d`-periodic `M`, these are the maps twisted by `ε` of
`TauCeti.Analysis.ODE.Periodic`, and the complex is `ε - Ψ(d)`.

## Main definitions

* `TauCeti.monodromyContinuous X d Q`, `TauCeti.monodromyContDiff X d Q`: the continuous and the
  `C¹` maps `w : ℝ → X` with `w (t + d) = Q (w t)`.
* `TauCeti.monodromyLinearOperator hM hMQ`: the operator `w ↦ w' - M w` between them.
* `TauCeti.monodromyEndpoint hM d Q`: the endpoint map `f ↦ Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`.
* `TauCeti.kerMonodromyLinearOperatorEquiv`: `ker L ≃ ker (Q - Ψ(d))`.
* `TauCeti.quotientRangeMonodromyLinearOperatorEquiv`: `coker L ≃ coker (Q - Ψ(d))`.
* `TauCeti.detLineMonodromyLinearOperatorEquiv`: `det L ≃ det (Q - Ψ(d))`.

## Main results

* `TauCeti.exists_monodromy_solution_iff`: the equation `w' = M w + f` has a solution which is a
  section exactly when `E f` lies in the range of `Q - Ψ(d)`.
* `TauCeti.range_monodromyLinearOperator_eq_top_iff_det_ne_zero`,
  `TauCeti.ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero`,
  `TauCeti.bijective_monodromyLinearOperator_iff_det_ne_zero`: the Fredholm alternative.
* `TauCeti.sign_detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`: for bijective `L`, the two
  orientations of `det L` differ by the sign of `det (Q - Ψ(d))`.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, McGraw–Hill
  (1955), Chapter 3, for linear systems with periodic coefficients and their monodromy.
-/

public section

noncomputable section

open Set intervalIntegral

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Spaces

variable (X) in
/-- The continuous maps `f : ℝ → X` with `f (t + d) = Q (f t)`: the continuous sections of the
flat bundle over `ℝ / dℤ` with fibre `X` and monodromy `Q`, read on the universal cover. -/
def monodromyContinuous (d : ℝ) (Q : X →L[ℝ] X) : Submodule ℝ (ℝ → X) where
  carrier := {f | Continuous f ∧ ∀ t, f (t + d) = Q (f t)}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun t => by
    rw [Pi.add_apply, Pi.add_apply, hf.2 t, hg.2 t, map_add]⟩
  zero_mem' := ⟨continuous_const, fun t => by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun t => by
    rw [Pi.smul_apply, Pi.smul_apply, hf.2 t, map_smul]⟩

variable (X) in
/-- The `C¹` maps `w : ℝ → X` with `w (t + d) = Q (w t)`: the `C¹` sections of the flat bundle
over `ℝ / dℤ` with fibre `X` and monodromy `Q`, read on the universal cover. -/
def monodromyContDiff (d : ℝ) (Q : X →L[ℝ] X) : Submodule ℝ (ℝ → X) where
  carrier := {w | ContDiff ℝ 1 w ∧ ∀ t, w (t + d) = Q (w t)}
  add_mem' {w v} hw hv := ⟨hw.1.add hv.1, fun t => by
    rw [Pi.add_apply, Pi.add_apply, hw.2 t, hv.2 t, map_add]⟩
  zero_mem' := ⟨contDiff_const, fun t => by simp⟩
  smul_mem' c w hw := ⟨hw.1.const_smul c, fun t => by
    rw [Pi.smul_apply, Pi.smul_apply, hw.2 t, map_smul]⟩

variable {d : ℝ} {Q : X →L[ℝ] X}

@[simp]
theorem mem_monodromyContinuous {f : ℝ → X} :
    f ∈ monodromyContinuous X d Q ↔ Continuous f ∧ ∀ t, f (t + d) = Q (f t) :=
  Iff.rfl

@[simp]
theorem mem_monodromyContDiff {w : ℝ → X} :
    w ∈ monodromyContDiff X d Q ↔ ContDiff ℝ 1 w ∧ ∀ t, w (t + d) = Q (w t) :=
  Iff.rfl

/-- The `C¹` sections are continuous sections. -/
theorem monodromyContDiff_le_monodromyContinuous :
    monodromyContDiff X d Q ≤ monodromyContinuous X d Q :=
  fun _ hw => ⟨hw.1.continuous, hw.2⟩

/-- The derivative of a `C¹` section is a continuous section. -/
theorem deriv_mem_monodromyContinuous (w : monodromyContDiff X d Q) :
    deriv (w : ℝ → X) ∈ monodromyContinuous X d Q := by
  have hw : Differentiable ℝ (w : ℝ → X) := w.property.1.differentiable one_ne_zero
  refine ⟨w.property.1.continuous_deriv le_rfl, fun t => ?_⟩
  -- Differentiate both sides of `w (s + d) = Q (w s)` at `t`.
  have h₁ : HasDerivAt (fun s => (w : ℝ → X) (s + d)) (deriv (w : ℝ → X) (t + d)) t :=
    (hw (t + d)).hasDerivAt.comp_add_const t d
  have h₂ : HasDerivAt (fun s => (w : ℝ → X) (s + d)) (Q (deriv (w : ℝ → X) t)) t := by
    simp_rw [w.property.2]
    exact Q.hasFDerivAt.comp_hasDerivAt t (hw t).hasDerivAt
  exact h₁.unique h₂

end Spaces

variable {M : ℝ → X →L[ℝ] X} {d : ℝ} {Q : X →L[ℝ] X}

section Operator

/-- The operator `L w = w' - M w` from the `C¹` sections to the continuous sections of the flat
bundle with monodromy `Q`, for a continuous path `M` compatible with the monodromy,
`M (t + d) ∘ Q = Q ∘ M t`. -/
def monodromyLinearOperator (hM : Continuous M) (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    monodromyContDiff X d Q →ₗ[ℝ] monodromyContinuous X d Q where
  toFun w := ⟨fun t => deriv (w : ℝ → X) t - M t ((w : ℝ → X) t),
    (deriv_mem_monodromyContinuous w).1.sub (hM.clm_apply w.property.1.continuous), fun t => by
      simp only [(deriv_mem_monodromyContinuous w).2 t, w.property.2 t, hMQ, map_sub]⟩
  map_add' w v := by
    ext t
    simp [deriv_add (w.property.1.differentiable one_ne_zero t)
        (v.property.1.differentiable one_ne_zero t)]
    abel
  map_smul' c w := by
    ext t
    simp [deriv_const_smul c (w.property.1.differentiable one_ne_zero t), smul_sub]

@[simp]
theorem monodromyLinearOperator_apply (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (w : monodromyContDiff X d Q) (t : ℝ) :
    (monodromyLinearOperator hM hMQ w : ℝ → X) t =
      deriv (w : ℝ → X) t - M t ((w : ℝ → X) t) :=
  (rfl)

/-- A `C¹` section `w` solves `w' = M w + f` exactly when `L w = f`. -/
theorem monodromyLinearOperator_eq_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (w : monodromyContDiff X d Q)
    (f : monodromyContinuous X d Q) :
    monodromyLinearOperator hM hMQ w = f ↔
      ∀ t, HasDerivAt (w : ℝ → X) (M t ((w : ℝ → X) t) + (f : ℝ → X) t) t := by
  have hd (t : ℝ) := (w.property.1.differentiable one_ne_zero t).hasDerivAt
  constructor
  · rintro rfl t
    simpa [monodromyLinearOperator_apply] using hd t
  · intro h
    ext t
    rw [monodromyLinearOperator_apply, (h t).deriv, add_sub_cancel_left]

/-- A `C¹` section lies in the kernel of `L` exactly when it solves `w' = M w`. -/
theorem mem_ker_monodromyLinearOperator_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (w : monodromyContDiff X d Q) :
    w ∈ LinearMap.ker (monodromyLinearOperator hM hMQ) ↔
      ∀ t, HasDerivAt (w : ℝ → X) (M t ((w : ℝ → X) t)) t := by
  rw [LinearMap.mem_ker, monodromyLinearOperator_eq_iff]
  simp

end Operator

section Criterion

/-- A solution of `w' = M w + f`, with `M` compatible with the monodromy `Q` and `f` a section,
is a section exactly when `w d = Q (w 0)`. -/
theorem forall_add_eq_apply_iff_apply_eq_apply (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) {f : ℝ → X} (hf : ∀ t, f (t + d) = Q (f t))
    {w : ℝ → X} (hw : ∀ t, HasDerivAt w (M t (w t) + f t) t) :
    (∀ t, w (t + d) = Q (w t)) ↔ w d = Q (w 0) := by
  refine ⟨fun h => by simpa using h 0, fun h t => ?_⟩
  -- `t ↦ w (t + d) - Q (w t)` solves `v' = M (t + d) v` and vanishes at `0`.
  have hv (t : ℝ) :
      HasDerivAt (fun t => w (t + d) - Q (w t)) (M (t + d) (w (t + d) - Q (w t))) t :=
    (((hw (t + d)).comp_add_const t d).sub (Q.hasFDerivAt.comp_hasDerivAt t (hw t))).congr_deriv
      (by rw [hf t, map_add, map_sub, hMQ]; abel)
  have h0 := congrFun ((hM.comp (continuous_id.add continuous_const)).eq_of_hasDerivAt_clm_apply
    (B := fun t => M (t + d)) hv (w := fun _ => 0)
    (fun t => by simpa using hasDerivAt_const t (0 : X)) (t₀ := 0) (by simp [h])) t
  exact sub_eq_zero.1 h0

end Criterion

variable [CompleteSpace X]

section Solutions

/-- A solution of `w' = M w + f`, with `M` compatible with the monodromy `Q` and `f` a continuous
section, is a section exactly when `(Q - Ψ(d)) (w 0) = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)`. -/
theorem forall_add_eq_apply_iff_sub_apply_eq (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) {f : ℝ → X} (hfc : Continuous f)
    (hf : ∀ t, f (t + d) = Q (f t)) {w : ℝ → X} (hw : ∀ t, HasDerivAt w (M t (w t) + f t) t) :
    (∀ t, w (t + d) = Q (w t)) ↔
      (Q - dysonSeriesLeft M d) (w 0) =
        dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s (f s)) := by
  rw [forall_add_eq_apply_iff_apply_eq_apply hM hMQ hf hw,
    apply_eq_dysonSeriesLeft_apply_add hM hfc hw d, sub_apply,
    sub_eq_iff_eq_add', eq_comm]

/-- **Solvability on sections.** For `M` compatible with the monodromy `Q` and `f` a continuous
section, the equation `w' = M w + f` has a solution which is a section exactly when
`Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)` lies in the range of `Q - Ψ(d)`. -/
theorem exists_monodromy_solution_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) {f : ℝ → X} (hfc : Continuous f)
    (hf : ∀ t, f (t + d) = Q (f t)) :
    (∃ w : ℝ → X, (∀ t, HasDerivAt w (M t (w t) + f t) t) ∧ ∀ t, w (t + d) = Q (w t)) ↔
      dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s (f s)) ∈
        LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) := by
  constructor
  · rintro ⟨w, hw, hsec⟩
    exact ⟨w 0, (forall_add_eq_apply_iff_sub_apply_eq hM hMQ hfc hf hw).1 hsec⟩
  · rintro ⟨x, hx⟩
    have hw := hasDerivAt_dysonSeriesLeft_apply_add_integral hM hfc x
    refine ⟨_, hw, (forall_add_eq_apply_iff_sub_apply_eq hM hMQ hfc hf hw).2 ?_⟩
    simpa using hx

end Solutions

section Endpoint

/-- The endpoint map `E f = Ψ(d) (∫₀ᵈ Ψ(s)⁻¹ (f s) ds)` on continuous sections, where
`Ψ = dysonSeriesLeft M` and `Ψ(s)⁻¹ = dysonSeries (-M) s`: the value at time `d` of the solution
of `w' = M w + f` with `w 0 = 0` (`TauCeti.apply_eq_dysonSeriesLeft_apply_add`). -/
def monodromyEndpoint (hM : Continuous M) (d : ℝ) (Q : X →L[ℝ] X) :
    monodromyContinuous X d Q →ₗ[ℝ] X where
  toFun f := dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s ((f : ℝ → X) s))
  map_add' f g := by
    have hi (h : monodromyContinuous X d Q) :
        IntervalIntegrable (fun s => dysonSeries (-M) s ((h : ℝ → X) s))
          MeasureTheory.volume 0 d :=
      ((continuous_dysonSeries hM.neg).clm_apply h.property.1).intervalIntegrable 0 d
    simp only [Submodule.coe_add, Pi.add_apply, map_add, integral_add (hi f) (hi g)]
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, integral_smul, RingHom.id_apply]

@[simp]
theorem monodromyEndpoint_apply (hM : Continuous M) (f : monodromyContinuous X d Q) :
    monodromyEndpoint hM d Q f =
      dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s ((f : ℝ → X) s)) :=
  (rfl)

/-- The range of `L = d/dt - M` on sections: `f = L w` for a `C¹` section `w` exactly when the
endpoint value `E f` lies in the range of `Q - Ψ(d)`. -/
theorem mem_range_monodromyLinearOperator_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (f : monodromyContinuous X d Q) :
    f ∈ LinearMap.range (monodromyLinearOperator hM hMQ) ↔
      monodromyEndpoint hM d Q f ∈
        LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) := by
  rw [monodromyEndpoint_apply, ← exists_monodromy_solution_iff hM hMQ f.property.1 f.property.2]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (monodromyLinearOperator_eq_iff hM hMQ w f).1 hw, w.property.2⟩
  · rintro ⟨w, hw, hsec⟩
    have hc : ContDiff ℝ 1 w := contDiff_one_of_hasDerivAt (X := fun t v => M t v + (f : ℝ → X) t)
      (((hM.comp continuous_fst).clm_apply continuous_snd).add (f.property.1.comp continuous_fst))
          hw
    exact ⟨⟨w, hc, hsec⟩, (monodromyLinearOperator_eq_iff hM hMQ ⟨w, hc, hsec⟩ f).2 hw⟩

/-- For `d ≠ 0` and a bijective monodromy `Q`, a continuous map `g` vanishing at `0` and `d`
agrees between `0` and `d` with a continuous section. -/
private theorem exists_mem_monodromyContinuous_eqOn (hd : d ≠ 0) (hQ : Function.Bijective Q)
    {g : ℝ → X} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g d = 0) :
    ∃ h ∈ monodromyContinuous X d Q, EqOn h g (uIcc 0 d) := by
  set e : X ≃L[ℝ] X := .ofBijective Q (LinearMap.ker_eq_bot.2 hQ.1) (LinearMap.range_eq_top.2 hQ.2)
  have he (x : X) : e x = Q x := rfl
  rcases hd.lt_or_gt with hd | hd
  · -- A negative period `d` is the period `-d` with the inverse monodromy.
    obtain ⟨h, hh, hhd, hhg⟩ := exists_continuous_add_eq_apply_eqOn (neg_pos.2 hd)
      e.symm.toHomeomorph (f := fun u => e.symm (g (u + d)))
      (e.symm.continuous.comp (hg.comp (continuous_add_const d))).continuousOn (by simp [h0, h1])
    have hsec (t : ℝ) : h (t + d) = Q (h t) := by
      have ht : h t = e.symm (h (t + d)) := by simpa using hhd (t + d)
      rw [ht, ← he, e.apply_symm_apply]
    refine ⟨h, ⟨hh, hsec⟩, fun s hs => ?_⟩
    rw [uIcc_of_ge hd.le] at hs
    have hs' : s - d ∈ Icc 0 (-d) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsd := hsec (s - d)
    rw [sub_add_cancel] at hsd
    rw [hsd, hhg hs']
    simp only [sub_add_cancel]
    rw [← he, e.apply_symm_apply]
  · obtain ⟨h, hh, hhd, hhg⟩ := exists_continuous_add_eq_apply_eqOn hd e.toHomeomorph
      hg.continuousOn (by simp [h0, h1])
    exact ⟨h, ⟨hh, fun t => by simpa [he] using hhd t⟩, by rwa [uIcc_of_le hd.le]⟩

/-- For `d ≠ 0` and a bijective monodromy `Q`, every vector `y` is `∫₀ᵈ Ψ(s)⁻¹ (f s) ds` for some
continuous section `f`. -/
theorem exists_mem_monodromyContinuous_integral_eq (hM : Continuous M) (hd : d ≠ 0)
    (hQ : Function.Bijective Q) (y : X) :
    ∃ f ∈ monodromyContinuous X d Q, ∫ s in 0..d, dysonSeries (-M) s (f s) = y := by
  -- Between `0` and `d`, `g s = θ s • Ψ s y` with `θ s = s (d - s)` vanishes at both ends, so it
  -- agrees there with a continuous section `h`.
  set θ : ℝ → ℝ := fun s => s * (d - s)
  set g : ℝ → X := fun s => θ s • dysonSeriesLeft M s y
  have hg : Continuous g := (by fun_prop : Continuous θ).smul
    ((continuous_dysonSeriesLeft hM).clm_apply continuous_const)
  obtain ⟨h, hh, hhg⟩ := exists_mem_monodromyContinuous_eqOn hd hQ hg (by simp [g, θ])
    (by simp [g, θ])
  -- The section `h`, normalized by `c = ∫₀ᵈ θ`, which is not zero.
  set c : ℝ := ∫ s in 0..d, θ s
  have hθ : Continuous θ := by fun_prop
  have hc : c ≠ 0 := by
    rcases hd.lt_or_gt with hd | hd
    · have hpos : 0 < ∫ s in d..0, θ s :=
        intervalIntegral_pos_of_pos_on (hθ.intervalIntegrable d 0)
          (fun s hs => mul_pos_of_neg_of_neg hs.2 (sub_neg.2 hs.1)) hd
      simpa [c, integral_symm d 0] using hpos.ne'
    · exact (intervalIntegral_pos_of_pos_on (hθ.intervalIntegrable 0 d)
        (fun s hs => mul_pos hs.1 (sub_pos.2 hs.2)) hd).ne'
  refine ⟨c⁻¹ • h, Submodule.smul_mem _ _ hh, ?_⟩
  have hint : ∫ s in 0..d, dysonSeries (-M) s ((c⁻¹ • h) s) =
      ∫ s in 0..d, (c⁻¹ * θ s) • y := by
    refine integral_congr fun s hs => ?_
    simp only [Pi.smul_apply, hhg hs, g, map_smul, ← mul_apply_eq_comp,
      dysonSeries_neg_mul_dysonSeriesLeft hM, one_apply_eq_self, smul_smul]
  rw [hint, intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    inv_mul_cancel₀ hc, one_smul]

/-- For `d > 0` and a bijective monodromy `Q`, the endpoint map is surjective. -/
theorem monodromyEndpoint_surjective (hM : Continuous M) (hd : 0 < d)
    (hQ : Function.Bijective Q) :
    Function.Surjective (monodromyEndpoint hM d Q) := by
  intro v
  obtain ⟨f, hf, hfy⟩ :=
    exists_mem_monodromyContinuous_integral_eq hM hd.ne' hQ (dysonSeries (-M) d v)
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [monodromyEndpoint_apply, hfy, ← mul_apply_eq_comp, dysonSeriesLeft_mul_dysonSeries_neg hM,
    one_apply_eq_self]

/-- **The endpoint map for `M = 0`.** For `M = 0` the endpoint map on sections of the flat bundle
is the integral over one period, `E f = ∫₀ᵈ f`. -/
theorem monodromyEndpoint_const_zero_apply (f : monodromyContinuous X d Q) :
    monodromyEndpoint (continuous_const (y := (0 : X →L[ℝ] X))) d Q f =
      ∫ s in 0..d, (f : ℝ → X) s := by
  have hΨ (t : ℝ) : dysonSeriesLeft (fun _ : ℝ => (0 : X →L[ℝ] X)) t = 1 := by simp
  have hΨ' (t : ℝ) : dysonSeries (-fun _ : ℝ => (0 : X →L[ℝ] X)) t = 1 := by
    simpa [hΨ] using dysonSeries_neg_mul_dysonSeriesLeft
      (continuous_const (y := (0 : X →L[ℝ] X))) t
  simp [hΨ, hΨ']

end Endpoint

section KernelCokernel

/-- `t ↦ Ψ t x` is a section when `Ψ(d) x = Q x`. -/
private theorem dysonSeriesLeft_apply_mem_monodromyContDiff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) {x : X}
    (hx : x ∈ LinearMap.ker ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))) :
    (fun t => dysonSeriesLeft M t x) ∈ monodromyContDiff X d Q := by
  have hPx : dysonSeriesLeft M d x = Q x := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, sub_eq_zero] at hx
    exact hx.symm
  have hΨ (t : ℝ) := hasDerivAt_dysonSeriesLeft_apply hM x t
  refine ⟨contDiff_one_of_hasDerivAt (X := fun t v => M t v)
    ((hM.comp continuous_fst).clm_apply continuous_snd) hΨ, ?_⟩
  exact (forall_add_eq_apply_iff_apply_eq_apply hM hMQ (f := 0) (fun t => by simp)
    (fun t => by simpa using hΨ t)).2 (by simpa [dysonSeriesLeft_zero] using hPx)

/-- **The kernel of `L` is the kernel of `Q - Ψ(d)`.** Evaluation at `0` is a linear equivalence
from the solutions of `w' = M w` which are sections onto the vectors `x` with `Ψ(d) x = Q x`; the
inverse sends `x` to `t ↦ Ψ t x`. -/
def kerMonodromyLinearOperatorEquiv (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    LinearMap.ker (monodromyLinearOperator hM hMQ) ≃ₗ[ℝ]
      LinearMap.ker ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) where
  toFun w := ⟨(w.val : ℝ → X) 0, by
    have hw := (mem_ker_monodromyLinearOperator_iff hM hMQ w.val).1 w.property
    have h := (forall_add_eq_apply_iff_sub_apply_eq hM hMQ continuous_const
      (f := 0) (by simp) (w := w.val) (by simpa using hw)).1 w.val.property.2
    simpa using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨⟨_, dysonSeriesLeft_apply_mem_monodromyContDiff hM hMQ x.property⟩,
    (mem_ker_monodromyLinearOperator_iff hM hMQ _).2 (hasDerivAt_dysonSeriesLeft_apply hM x)⟩
  left_inv w := by
    have hw := (mem_ker_monodromyLinearOperator_iff hM hMQ w.val).1 w.property
    ext t
    exact (eq_dysonSeriesLeft_apply hM hw t).symm
  right_inv x := by
    ext
    simp

@[simp]
theorem kerMonodromyLinearOperatorEquiv_apply (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x))
    (w : LinearMap.ker (monodromyLinearOperator hM hMQ)) :
    (kerMonodromyLinearOperatorEquiv hM hMQ w : X) = (w.val : ℝ → X) 0 :=
  (rfl)

@[simp]
theorem kerMonodromyLinearOperatorEquiv_symm_apply (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x))
    (x : LinearMap.ker ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))) (t : ℝ) :
    (((kerMonodromyLinearOperatorEquiv hM hMQ).symm x).val : ℝ → X) t = dysonSeriesLeft M t x :=
  (rfl)

/-- The range of `L` is the kernel of the endpoint map followed by the projection onto the
cokernel of `Q - Ψ(d)`. -/
private theorem range_monodromyLinearOperator_eq_ker (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    LinearMap.range (monodromyLinearOperator hM hMQ) =
      LinearMap.ker
        ((LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))).mkQ ∘ₗ
          monodromyEndpoint hM d Q) := by
  ext f
  rw [mem_range_monodromyLinearOperator_iff, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- **The cokernel of `L` is the cokernel of `Q - Ψ(d)`.** For `d > 0` and a bijective monodromy
`Q`, the endpoint map induces a linear equivalence from the cokernel of `L = d/dt - M` on sections
onto the cokernel of `Q - Ψ(d)`. -/
def quotientRangeMonodromyLinearOperatorEquiv (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q) :
    (monodromyContinuous X d Q ⧸ LinearMap.range (monodromyLinearOperator hM hMQ)) ≃ₗ[ℝ]
      X ⧸ LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) :=
  (Submodule.quotEquivOfEq _ _ (range_monodromyLinearOperator_eq_ker hM hMQ)).trans
    (LinearMap.quotKerEquivOfSurjective
      ((LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))).mkQ ∘ₗ
        monodromyEndpoint hM d Q)
      ((Submodule.mkQ_surjective _).comp (monodromyEndpoint_surjective hM hd hQ)))

@[simp]
theorem quotientRangeMonodromyLinearOperatorEquiv_mk (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q)
    (f : monodromyContinuous X d Q) :
    quotientRangeMonodromyLinearOperatorEquiv hM hMQ hd hQ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (monodromyEndpoint hM d Q f) :=
  (rfl)

/-- `L` is injective exactly when `Q - Ψ(d)` is. -/
theorem ker_monodromyLinearOperator_eq_bot_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    LinearMap.ker (monodromyLinearOperator hM hMQ) = ⊥ ↔
      LinearMap.ker ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    (kerMonodromyLinearOperatorEquiv hM hMQ).subsingleton_congr]

/-- For `d > 0` and a bijective monodromy `Q`, `L` is surjective exactly when `Q - Ψ(d)` is. -/
theorem range_monodromyLinearOperator_eq_top_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q) :
    LinearMap.range (monodromyLinearOperator hM hMQ) = ⊤ ↔
      LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff,
    (quotientRangeMonodromyLinearOperatorEquiv hM hMQ hd hQ).subsingleton_congr]

/-- For `d > 0` and a bijective monodromy `Q`, `L` is bijective exactly when `Q - Ψ(d)` is. -/
theorem bijective_monodromyLinearOperator_iff (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q) :
    Function.Bijective (monodromyLinearOperator hM hMQ) ↔
      Function.Bijective ⇑((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) :=
  and_congr
    (LinearMap.ker_eq_bot.symm.trans
      ((ker_monodromyLinearOperator_eq_bot_iff hM hMQ).trans LinearMap.ker_eq_bot))
    (LinearMap.range_eq_top.symm.trans
      ((range_monodromyLinearOperator_eq_top_iff hM hMQ hd hQ).trans LinearMap.range_eq_top))

end KernelCokernel

section FiniteDimensional

variable [FiniteDimensional ℝ X]

omit [CompleteSpace X] in
/-- In finite dimension, the kernel of `L = d/dt - M` on sections is finite-dimensional. -/
instance finiteDimensional_ker_monodromyLinearOperator (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    FiniteDimensional ℝ (LinearMap.ker (monodromyLinearOperator hM hMQ)) :=
  have := FiniteDimensional.completeSpace ℝ X
  (kerMonodromyLinearOperatorEquiv hM hMQ).symm.finiteDimensional

omit [CompleteSpace X] in
/-- In finite dimension, the cokernel of `L = d/dt - M` on sections is finite-dimensional, for every
`d` and every linear map `Q`. -/
instance finiteDimensional_quotient_range_monodromyLinearOperator (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    FiniteDimensional ℝ
      (monodromyContinuous X d Q ⧸ LinearMap.range (monodromyLinearOperator hM hMQ)) := by
  have := FiniteDimensional.completeSpace ℝ X
  -- The range is the kernel of a linear map into a quotient of `X`.
  rw [range_monodromyLinearOperator_eq_ker hM hMQ]
  exact Submodule.CoFG.ker _

omit [CompleteSpace X] in
/-- **Fredholm alternative, injectivity.** In finite dimension, `L` is injective exactly when
`det (Q - Ψ(d)) ≠ 0`. -/
theorem ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    LinearMap.ker (monodromyLinearOperator hM hMQ) = ⊥ ↔
      LinearMap.det ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) ≠ 0 := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [ker_monodromyLinearOperator_eq_bot_iff, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]

/-- The propagator of a path preserving a subspace `p` preserves `p`, as does its inverse, and
both are computed by the restricted path. -/
private theorem exists_restrict_dysonSeries (hM : Continuous M) (p : Submodule ℝ X)
    (hp : ∀ t, ∀ x ∈ p, M t x ∈ p) :
    ∃ N : ℝ → p →L[ℝ] p, Continuous N ∧ (∀ t x, (N t x : X) = M t x) ∧
      (∀ t (x : p), (dysonSeriesLeft N t x : X) = (dysonSeriesLeft M t : X →L[ℝ] X) x) ∧
      ∀ t (x : p), (dysonSeries (-N) t x : X) = (dysonSeries (-M) t : X →L[ℝ] X) x := by
  have := FiniteDimensional.completeSpace ℝ p
  set N : ℝ → p →L[ℝ] p := fun t => (M t).restrict (hp t)
  have hN : Continuous N := continuous_clm_apply.2 fun x =>
    (hM.clm_apply continuous_const).subtype_mk _
  have hΨ (t : ℝ) (x : p) : (dysonSeriesLeft N t x : X) = (dysonSeriesLeft M t : X →L[ℝ] X) x := by
    have h := eq_dysonSeriesLeft_apply hM (w := fun s => (dysonSeriesLeft N s x : X))
      (fun s => p.subtypeL.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_dysonSeriesLeft_apply hN x s))
      t
    simpa [dysonSeriesLeft_zero] using h
  refine ⟨N, hN, fun _ _ => rfl, hΨ, fun t x => ?_⟩
  have h := congrArg (fun v => (dysonSeries (-M) t : X →L[ℝ] X) v) (hΨ t (dysonSeries (-N) t x))
  rwa [dysonSeriesLeft_apply_dysonSeries_neg_apply hN,
    dysonSeries_neg_apply_dysonSeriesLeft_apply hM, eq_comm] at h

omit [CompleteSpace X] [FiniteDimensional ℝ X] in
/-- The compatibility of `M` with the monodromy, iterated: `M (t + k d) ∘ Q ^ k = Q ^ k ∘ M t`. -/
private theorem apply_add_natCast_mul_pow (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (k : ℕ)
    (t : ℝ) (x : X) :
    M (t + k * d) (((Q : Module.End ℝ X) ^ k) x) = ((Q : Module.End ℝ X) ^ k) (M t x) := by
  induction k generalizing t x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      show t + (k + 1 : ℕ) * d = t + k * d + d by push_cast; ring,
      ContinuousLinearMap.coe_coe, hMQ, ih]

omit [FiniteDimensional ℝ X] in
/-- A vector with `Q x = Ψ(d) x` lies in the range of every power of `Q`, being a value of the
section `t ↦ Ψ t x`. -/
private theorem ker_sub_dysonSeriesLeft_le_range_pow (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (n : ℕ) :
    LinearMap.ker ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) ≤
      LinearMap.range ((Q : Module.End ℝ X) ^ n) := by
  intro x hx
  have hw : ∀ t : ℝ, dysonSeriesLeft M (t + d) x = Q (dysonSeriesLeft M t x) :=
    (dysonSeriesLeft_apply_mem_monodromyContDiff hM hMQ hx).right
  have hiter (k : ℕ) (t : ℝ) : dysonSeriesLeft M (t + k * d) x =
      ((Q : Module.End ℝ X) ^ k) (dysonSeriesLeft M t x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show t + (k + 1 : ℕ) * d = t + k * d + d by push_cast; ring, hw, ih, pow_succ',
        mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
  exact ⟨dysonSeriesLeft M (-(n * d)) x, by
    rw [← hiter, neg_add_cancel, dysonSeriesLeft_zero, one_apply_eq_self]⟩

/-- On the generalised kernel of `Q`, the map `Q - Ψ(d)` is invertible, so that the kernel of `Q ^ n`
lies in its range. -/
private theorem ker_pow_le_range_sub_dysonSeriesLeft (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) {n : ℕ}
    (hn : Disjoint (LinearMap.ker ((Q : Module.End ℝ X) ^ n))
      (LinearMap.range ((Q : Module.End ℝ X) ^ n))) :
    LinearMap.ker ((Q : Module.End ℝ X) ^ n) ≤
      LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) := by
  set P := (Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)
  set K := LinearMap.ker ((Q : Module.End ℝ X) ^ n) with hK
  have hMK (t : ℝ) (x : X) (hx : x ∈ K) : M t x ∈ K := by
    rw [hK, LinearMap.mem_ker] at hx ⊢
    rw [← apply_add_natCast_mul_pow hMQ, hx, map_zero]
  obtain ⟨N, -, -, hΨ, -⟩ := exists_restrict_dysonSeries hM K hMK
  have hPK : ∀ x ∈ K, P x ∈ K := fun x hx => by
    refine K.sub_mem ?_ ?_
    · rw [hK, LinearMap.mem_ker] at hx ⊢
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
    · rw [ContinuousLinearMap.coe_coe, ← hΨ d ⟨x, hx⟩]
      exact Subtype.coe_prop _
  have hinj : Function.Injective (P.restrict hPK) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
    have hx' : (x : X) ∈ LinearMap.ker P := congrArg Subtype.val hx
    exact Subtype.ext (Submodule.disjoint_def.1 hn _ x.property
      (ker_sub_dysonSeriesLeft_le_range_pow hM hMQ n hx'))
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- For `d ≠ 0`, every vector of the stable range of `Q` is an endpoint value, `Q` being bijective
there. -/
private theorem range_pow_le_range_monodromyEndpoint (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : d ≠ 0) {n : ℕ}
    (hn : LinearMap.range ((Q : Module.End ℝ X) ^ (n + 1)) =
      LinearMap.range ((Q : Module.End ℝ X) ^ n)) :
    LinearMap.range ((Q : Module.End ℝ X) ^ n) ≤
      LinearMap.range (monodromyEndpoint hM d Q) := by
  set V := LinearMap.range ((Q : Module.End ℝ X) ^ n)
  have hMV (t : ℝ) (x : X) (hx : x ∈ V) : M t x ∈ V := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨M (t - n * d) y, by rw [← apply_add_natCast_mul_pow hMQ, sub_add_cancel]⟩
  obtain ⟨N, hN, -, hΨ, hΨ'⟩ := exists_restrict_dysonSeries hM V hMV
  have := FiniteDimensional.completeSpace ℝ V
  have hQV : ∀ x ∈ V, (Q : X →ₗ[ℝ] X) x ∈ V := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(Q : X →ₗ[ℝ] X) y, by
      rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
  set R : V →L[ℝ] V := (Q : X →L[ℝ] X).restrict hQV
  have hRsurj : Function.Surjective R := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := hn.symm ▸ hy
    exact ⟨⟨((Q : Module.End ℝ X) ^ n) z, z, rfl⟩,
      Subtype.ext (by simp [R, pow_succ', mul_apply_eq_comp])⟩
  have hR : Function.Bijective R :=
    ⟨(LinearMap.injective_iff_surjective (f := (R : V →ₗ[ℝ] V))).2 hRsurj, hRsurj⟩
  intro y hy
  obtain ⟨f, hf, hfy⟩ := exists_mem_monodromyContinuous_integral_eq (M := N) hN hd hR
    (dysonSeries (-N) d ⟨y, hy⟩)
  have hfX : (fun t => (f t : X)) ∈ monodromyContinuous X d Q :=
    ⟨continuous_subtypeVal.comp hf.1, fun t => congrArg Subtype.val (hf.2 t)⟩
  refine ⟨⟨_, hfX⟩, ?_⟩
  have hint : ∫ s in 0..d, dysonSeries (-M) s (f s) =
      V.subtypeL (∫ s in 0..d, dysonSeries (-N) s (f s)) := by
    rw [← V.subtypeL.intervalIntegral_comp_comm
      (((continuous_dysonSeries hN.neg).clm_apply hf.1).intervalIntegrable 0 d)]
    exact integral_congr fun s _ => (hΨ' s (f s)).symm
  rw [monodromyEndpoint_apply]
  change dysonSeriesLeft M d (∫ s in 0..d, dysonSeries (-M) s (f s)) = y
  rw [hint, hfy, Submodule.subtypeL_apply, ← hΨ, dysonSeriesLeft_apply_dysonSeries_neg_apply hN]

/-- For `d ≠ 0`, every vector is the endpoint value `E f` of a continuous section `f` modulo the
range of `Q - Ψ(d)`, whether or not `Q` is invertible. -/
private theorem surjective_mkQ_comp_monodromyEndpoint (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : d ≠ 0) :
    Function.Surjective
      ((LinearMap.range ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))).mkQ ∘ₗ
        monodromyEndpoint hM d Q) := by
  -- Fitting decomposition of `X` for `Q`: nilpotent on one summand, bijective on the other.
  obtain ⟨n, h⟩ := Filter.eventually_atTop.1
    ((Q : Module.End ℝ X).eventually_isCompl_ker_pow_range_pow.and
      (Q : Module.End ℝ X).eventually_iInf_range_pow_eq)
  have hn := (h n le_rfl).left
  have hKP := ker_pow_le_range_sub_dysonSeriesLeft hM hMQ hn.disjoint
  have hVE := range_pow_le_range_monodromyEndpoint hM hMQ hd
    ((h (n + 1) n.le_succ).right.symm.trans (h n le_rfl).right)
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (hn.sup_eq_top.symm ▸ Submodule.mem_top (x := x))
  obtain ⟨f, rfl⟩ := hVE hb
  refine ⟨f, (Submodule.Quotient.eq _).2 ?_⟩
  simpa using (LinearMap.range _).neg_mem (hKP ha)

omit [CompleteSpace X] in
/-- **Index zero.** In finite dimension, for `d ≠ 0` and every monodromy `Q`, the kernel and the
cokernel of `L = d/dt - M` on sections have the same dimension. -/
theorem finrank_ker_monodromyLinearOperator_eq_finrank_quotient_range (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : d ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (monodromyLinearOperator hM hMQ)) =
      Module.finrank ℝ
        (monodromyContinuous X d Q ⧸ LinearMap.range (monodromyLinearOperator hM hMQ)) := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [(kerMonodromyLinearOperatorEquiv hM hMQ).finrank_eq,
    (Submodule.quotEquivOfEq _ _ (range_monodromyLinearOperator_eq_ker hM hMQ)).finrank_eq,
    (LinearMap.quotKerEquivOfSurjective _
      (surjective_mkQ_comp_monodromyEndpoint hM hMQ hd)).finrank_eq,
    LinearMap.finrank_quotient_range_eq_finrank_ker]

omit [CompleteSpace X] in
/-- **Fredholm alternative.** In finite dimension, for `d ≠ 0` and every monodromy `Q`, the
equation `w' = M w + f` has a solution which is a section for every continuous section `f`
exactly when `det (Q - Ψ(d)) ≠ 0`, that is, exactly when `w' = M w` has no nonzero solution
which is a section. -/
theorem range_monodromyLinearOperator_eq_top_iff_det_ne_zero (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : d ≠ 0) :
    LinearMap.range (monodromyLinearOperator hM hMQ) = ⊤ ↔
      LinearMap.det ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) ≠ 0 := by
  rw [← ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero hM hMQ,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.subsingleton_iff_eq_bot,
    ← Module.finrank_zero_iff (R := ℝ), ← Module.finrank_zero_iff (R := ℝ),
    finrank_ker_monodromyLinearOperator_eq_finrank_quotient_range hM hMQ hd]

omit [CompleteSpace X] in
/-- **Fredholm alternative, bijectivity.** In finite dimension, `L` is bijective exactly when
`det (Q - Ψ(d)) ≠ 0`. -/
theorem bijective_monodromyLinearOperator_iff_det_ne_zero (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) :
    Function.Bijective (monodromyLinearOperator hM hMQ) ↔
      LinearMap.det ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)) ≠ 0 := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [← ker_monodromyLinearOperator_eq_bot_iff_det_ne_zero hM hMQ, LinearMap.ker_eq_bot]
  refine ⟨And.left, fun h ↦ ⟨h, fun f ↦ ?_⟩⟩
  rw [← LinearMap.ker_eq_bot, ker_monodromyLinearOperator_eq_bot_iff, LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective] at h
  exact (mem_range_monodromyLinearOperator_iff hM hMQ f).2 (LinearMap.mem_range.2 (h _))

end FiniteDimensional

section DeterminantLine

/-- **The determinant line of `L` is that of `Q - Ψ(d)`.** For `d > 0` and a bijective monodromy
`Q`, evaluation at `0` on the kernel (`TauCeti.kerMonodromyLinearOperatorEquiv`) and the endpoint
map on the cokernel (`TauCeti.quotientRangeMonodromyLinearOperatorEquiv`) identify the
determinant line `det (ker L) ⊗ (det (coker L))^*` of `L = d/dt - M` on sections with the
determinant line of the operator `Q - Ψ(d)` on `X`. -/
def detLineMonodromyLinearOperatorEquiv (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q) :
    (monodromyLinearOperator hM hMQ).detLine ≃ₗ[ℝ]
      ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)).detLine :=
  LinearMap.detLineCongrKerCoker (kerMonodromyLinearOperatorEquiv hM hMQ)
    (quotientRangeMonodromyLinearOperatorEquiv hM hMQ hd hQ)

open TensorProduct in
/-- On pure tensors, `TauCeti.detLineMonodromyLinearOperatorEquiv` transports the kernel factor
along evaluation at `0` and the cokernel functional along the inverse of the endpoint map. -/
@[simp]
theorem detLineMonodromyLinearOperatorEquiv_tmul (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q)
    (x : detLine ℝ (LinearMap.ker (monodromyLinearOperator hM hMQ)))
    (φ : Module.Dual ℝ
      (detLine ℝ (monodromyContinuous X d Q ⧸ LinearMap.range (monodromyLinearOperator hM hMQ)))) :
    detLineMonodromyLinearOperatorEquiv hM hMQ hd hQ (x ⊗ₜ φ) =
      LinearEquiv.detLineCongr (kerMonodromyLinearOperatorEquiv hM hMQ) x ⊗ₜ
        (φ ∘ₗ (LinearEquiv.detLineCongr
          (quotientRangeMonodromyLinearOperatorEquiv hM hMQ hd hQ)).symm.toLinearMap) :=
  LinearMap.detLineCongrKerCoker_tmul _ _ x φ

variable [FiniteDimensional ℝ X]

/-- **The determinant line of a nondegenerate problem on sections.** In finite dimension, for
`d > 0` and a bijective monodromy `Q`, let `L = d/dt - M` on sections be bijective, equivalently
`det (Q - Ψ(d)) ≠ 0`. Transporting the determinant line of `L` to that of `Q - Ψ(d)` and applying
the canonical trivialization of the determinant line of an endomorphism
(`LinearMap.detLineEndEquiv`) gives `(det (Q - Ψ(d)))⁻¹` times the trivialization of the
determinant line of the bijective operator `L` (`LinearMap.detLineEquivOfBijective`). -/
theorem detLineEndEquiv_detLineMonodromyLinearOperatorEquiv (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q)
    (hL : Function.Bijective (monodromyLinearOperator hM hMQ))
    (x : (monodromyLinearOperator hM hMQ).detLine) :
    ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)).detLineEndEquiv
        (detLineMonodromyLinearOperatorEquiv hM hMQ hd hQ x) =
      (LinearMap.det ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)))⁻¹ *
        (monodromyLinearOperator hM hMQ).detLineEquivOfBijective hL x := by
  have hP := (bijective_monodromyLinearOperator_iff hM hMQ hd hQ).1 hL
  rw [LinearMap.detLineEndEquiv_eq_inv_det_mul _ hP, detLineMonodromyLinearOperatorEquiv,
    LinearMap.detLineEquivOfBijective_detLineCongrKerCoker hL hP]

/-- **The orientation sign of a nondegenerate problem on sections.** In the situation of
`TauCeti.detLineEndEquiv_detLineMonodromyLinearOperatorEquiv`, the orientation of the determinant
line of `L` induced by the canonical trivialization for `Q - Ψ(d)` and the orientation given by
bijectivity of `L` differ by the sign of `det (Q - Ψ(d))`. -/
theorem sign_detLineEndEquiv_detLineMonodromyLinearOperatorEquiv (hM : Continuous M)
    (hMQ : ∀ t x, M (t + d) (Q x) = Q (M t x)) (hd : 0 < d) (hQ : Function.Bijective Q)
    (hL : Function.Bijective (monodromyLinearOperator hM hMQ))
    (x : (monodromyLinearOperator hM hMQ).detLine) :
    SignType.sign (((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X)).detLineEndEquiv
        (detLineMonodromyLinearOperatorEquiv hM hMQ hd hQ x)) =
      SignType.sign (LinearMap.det ((Q : X →ₗ[ℝ] X) - (↑(dysonSeriesLeft M d) : X →ₗ[ℝ] X))) *
        SignType.sign ((monodromyLinearOperator hM hMQ).detLineEquivOfBijective hL x) := by
  rw [detLineEndEquiv_detLineMonodromyLinearOperatorEquiv hM hMQ hd hQ hL, sign_mul,
    TauCeti.sign_inv]

end DeterminantLine

end TauCeti
