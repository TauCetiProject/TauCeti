/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.CompactFamily
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Periodicity of the derivative and the logarithmic derivative

Differentiation commutes with translation of the domain, so the Fréchet and the
one-variable derivative of a periodic function are periodic with the same period, and
hence so are the iterated and the logarithmic derivatives. All these statements are
unconditional: `fderiv`, `deriv`, and with them `iteratedDeriv` and `logDeriv` take their junk
values at non-differentiable points, and the translation identities hold there too.

These extensions of Mathlib's periodicity API live in the root `Function` namespace as
`Periodic.*`, so that `hf.deriv` and its analogues resolve by receiver notation. They remain
protected so that opening `Function.Periodic` does not shadow `deriv` and `logDeriv` themselves.

## Main declarations

* `Function.Periodic.fderiv`: the Fréchet derivative of a periodic function is
  periodic.
* `Function.Periodic.iteratedFDeriv`: the iterated Fréchet derivatives of a periodic function are
  periodic.
* `Function.Periodic.of_hasFDerivAt`: if a family of maps is periodic in its parameter, so is the
  family of its Fréchet derivatives.
* `TauCeti.periodic_fderiv_of_apply_add_eq_add`: the Fréchet derivative of a function with
  `f (x + c) = f x + d` is `c`-periodic.
* `TauCeti.fderiv_add_fst_of_apply_add_eq_add`: its form on a product, for a translation of the
  first coordinate.
* `TauCeti.fderiv_add_eq_of_eventually_apply_add_eq_add`: its local form, for `f` satisfying
  `f (y + c) = f y + d` only near a point `x`: the derivatives at `x + c` and `x` agree.
* `TauCeti.periodic_deriv_of_apply_add_eq_add`: its one-variable form; for instance the derivative
  of a lift of a degree one circle map is `1`-periodic.
* `TauCeti.comp_deriv_add_eq`: differentiating a seam identity `P ∘ Φ(t + d) = G(t)` for
  operator-valued maps gives `P ∘ Φ'(t + d) = G'(t)`.
* `Function.deriv_add_eq_mul_of_forall_add_eq_mul`: the derivative of a function with a
  multiplier under translation has the same multiplier.
* `Function.Periodic.deriv`: the derivative of a periodic function is periodic.
* `Function.Periodic.iteratedDeriv`: the iterated derivatives of a periodic function are
  periodic.
* `Function.Periodic.iteratedDerivWithin_Icc_left_eq_right`: the iterated derivatives within
  `[a, b]` of a `C^n`, `(b - a)`-periodic function agree at `a` and at `b`.
* `Function.Periodic.logDeriv`: the logarithmic derivative of a periodic
  function is periodic.
* `Function.Periodic.exists_lipschitzWith`: a continuously differentiable periodic function of a
  real variable is Lipschitz.
* `Function.Periodic.exists_lipschitzWith_of_isCompact`: a continuously differentiable periodic
  map whose support lies in the translates of a compact set by the multiples of its period is
  Lipschitz.
* `Function.Periodic.exists_forall_lipschitzWith_of_isCompact`: a `C¹` family `f_t` of maps,
  periodic in `t` and vanishing off a compact set independent of `t`, is uniformly Lipschitz.
* `Function.Periodic.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact`: such a `C²`
  family is uniformly bounded, with uniformly bounded and Lipschitz derivatives.
* `Function.Periodic.exists_forall_norm_le_and_norm_fderiv_uncurry_le_of_isCompact`: a `C¹` family
  `f_t` of maps, periodic in `t`, is bounded over a compact set, uniformly in `t`, with bounded
  derivative in `(t, y)`.
* `Function.Periodic.exists_forall_norm_le_comp_snd`: a `C¹` periodic function of a real
  variable, read on `E × ℝ` through the second coordinate, is bounded together with its Fréchet
  derivative.
* `TauCeti.fderiv_add_eq_smul`: a scalar twist `f (x + c) = a • f x` under translation, by a
  scalar from any division semiring acting on the codomain, passes to the Fréchet derivative.
* `TauCeti.fderiv_apply_eq_zero_of_forall_periodic_smul`: a function invariant under all
  translations along a vector `v` has derivative vanishing on `v`.
* `TauCeti.fderiv_add_snd_of_eventually_periodic_snd`: a map on a product which has period `c` in
  the second coordinate, for first coordinates near `x`, has a Fréchet derivative of period `c` in
  it at the points over `x`.
* `TauCeti.fderiv_add_snd_of_periodic_snd`: its global form.
* `TauCeti.exists_mem_Ico_fderiv_comp_add_right_eq`: for such a map on `E × ℝ`, translation in
  the first coordinate moves every point to `{0} × [0, c)` without changing the derivative.
* `TauCeti.exists_eventually_forall_norm_fderiv_le`: the derivative of a map on `E × ℝ` of period
  `c` in the second coordinate, converging uniformly on one period to a continuous family of
  linear maps, is eventually bounded.
* `TauCeti.hasDerivAt_of_periodic_of_hasDerivWithinAt`: a periodic function solving `x' = Y` for a
  periodic `Y` within a single closed period interval `[a, a + T]` solves it everywhere.
-/

public section

namespace TauCeti

/-- The Fréchet derivative of a function with `f (x + c) = f x + d` is `c`-periodic: translating
the argument by `c` only adds the constant `d`. For `d = 0` this is `Function.Periodic.fderiv`. -/
theorem periodic_fderiv_of_apply_add_eq_add {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {c : E} {d : F} (h : ∀ x, f (x + c) = f x + d) :
    Function.Periodic (fderiv 𝕜 f) c := fun x ↦ by
  rw [← fderiv_comp_add_right, funext h, fderiv_add_const]

/-- If `f (y + c) = f y + d` for all `y` near `x`, the Fréchet derivative of `f` at `x + c` is its
derivative at `x`. This is the local form of `TauCeti.periodic_fderiv_of_apply_add_eq_add`, for a
map commuting with translations only on an open set, such as a collar of the strip. -/
theorem fderiv_add_eq_of_eventually_apply_add_eq_add {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {c x : E} {d : F} (h : ∀ᶠ y in nhds x, f (y + c) = f y + d) :
    fderiv 𝕜 f (x + c) = fderiv 𝕜 f x := by
  rw [← fderiv_comp_add_right,
    Filter.EventuallyEq.fderiv_eq (h : (fun y ↦ f (y + c)) =ᶠ[nhds x] fun y ↦ f y + d),
    fderiv_add_const]

/-- A map on a product with `f (p + (c, 0)) = f p + d`, such as a map of the strip commuting with
the deck translations, has a Fréchet derivative of period `c` in the first coordinate. This is
`TauCeti.periodic_fderiv_of_apply_add_eq_add` for the translation `(c, 0)`. -/
theorem fderiv_add_fst_of_apply_add_eq_add {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E × F → G} {c : E} {d : G}
    (h : ∀ p, f (p + (c, 0)) = f p + d) (x : E) (y : F) :
    fderiv 𝕜 f (x + c, y) = fderiv 𝕜 f (x, y) := by
  simpa using periodic_fderiv_of_apply_add_eq_add (𝕜 := 𝕜) h (x, y)

/-- The derivative of a function with `f (x + c) = f x + d`, such as a lift of a degree one circle
map (`c = d = 1`), is `c`-periodic. This is the one-variable form of
`TauCeti.periodic_fderiv_of_apply_add_eq_add`; for `d = 0` it is `Function.Periodic.deriv`. -/
theorem periodic_deriv_of_apply_add_eq_add {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {c : 𝕜} {d : F}
    (h : ∀ x, f (x + c) = f x + d) : Function.Periodic (deriv f) c := fun x ↦ by
  simp only [← fderiv_apply_one_eq_deriv, periodic_fderiv_of_apply_add_eq_add h x]

/-- Differentiating a seam identity `P Φ(t + d) = G(t)` gives `P Φ'(t + d) = G'(t)`. -/
theorem comp_deriv_add_eq {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : ℝ → F →L[ℝ] V} {P : V →L[ℝ] V} {d t : ℝ}
    {G : ℝ → F →L[ℝ] V} {G' : F →L[ℝ] V} (hΦd : DifferentiableAt ℝ Φ (t + d))
    (hG : HasDerivAt G G' t) (hseam : ∀ t, P ∘L Φ (t + d) = G t) : P ∘L deriv Φ (t + d) = G' := by
  have h : HasDerivAt (fun s => P ∘L Φ (s + d)) (P ∘L deriv Φ (t + d)) t := by
    simpa using (hasDerivAt_const t P).clm_comp (hΦd.hasDerivAt.comp_add_const t d)
  rw [funext hseam] at h
  exact h.unique hG

end TauCeti

namespace Function

/-- If `u(x + T) = ρ u(x)` for all `x`, then also `u'(x + T) = ρ u'(x)`. -/
theorem deriv_add_eq_mul_of_forall_add_eq_mul {T : ℝ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {u : ℝ → 𝕜} {ρ : 𝕜} (h : ∀ x, u (x + T) = ρ * u x) (x : ℝ) :
    deriv u (x + T) = ρ * deriv u x := by
  simpa only [deriv_comp_add_const, deriv_const_mul_field'] using
    congrArg (fun f ↦ deriv f x) (funext h)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The Fréchet derivative of a periodic function is periodic. -/
protected theorem Periodic.fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {c : E}
    (hf : Periodic f c) : Periodic (fderiv 𝕜 f) c := fun x ↦ by
  rw [← fderiv_comp_add_right, hf.funext]

/-- The iterated Fréchet derivatives of a periodic function are periodic. -/
protected theorem Periodic.iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {c : E}
    (hf : Periodic f c) (n : ℕ) : Periodic (iteratedFDeriv 𝕜 n f) c := fun x ↦ by
  rw [← congr_fun (iteratedFDeriv_comp_add_right' n c) x, hf.funext]

/-- If a family of maps `f t : E → F` is `c`-periodic in the parameter `t`, then so is the family
`Df` of its Fréchet derivatives in the variable of `E`. -/
theorem Periodic.of_hasFDerivAt {T E F : Type*} [Add T] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : T → E → F} {Df : T → E → E →L[𝕜] F} {c : T}
    (hf : Periodic f c) (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x) : Periodic Df c := fun t ↦
  funext fun x ↦ (hf t ▸ hderiv (t + c) x).unique (hderiv t x)

/-- The derivative of a periodic function is periodic. -/
protected theorem Periodic.deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {c : 𝕜} (hf : Periodic f c) : Periodic (deriv f) c :=
  TauCeti.periodic_deriv_of_apply_add_eq_add (d := 0) fun x ↦ by rw [hf x, add_zero]

/-- The iterated derivatives of a periodic function are periodic. -/
protected theorem Periodic.iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {c : 𝕜} (hf : Periodic f c) (n : ℕ) : Periodic (iteratedDeriv n f) c := fun x ↦ by
  simp only [iteratedDeriv_eq_iteratedFDeriv, hf.iteratedFDeriv n x]

/-- For `a < b` and a `(b - a)`-periodic `f` of class `C^n` on `ℝ`, the iterated derivatives of `f`
of order `k ≤ n` within `[a, b]` agree at `a` and at `b`. -/
theorem Periodic.iteratedDerivWithin_Icc_left_eq_right {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ} (hper : Periodic f (b - a)) (hab : a < b) {n : ℕ}
    (hf : ContDiff ℝ n f) {k : ℕ} (hk : k ≤ n) :
    iteratedDerivWithin k f (Set.Icc a b) a = iteratedDerivWithin k f (Set.Icc a b) b := by
  have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast hk)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hfk.contDiffAt
      (Set.left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hfk.contDiffAt
      (Set.right_mem_Icc.mpr hab.le), ← (hper.iteratedDeriv _) a, add_sub_cancel]

/-- The logarithmic derivative of a periodic function is periodic. -/
protected theorem Periodic.logDeriv {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] {f : 𝕜 → 𝕜'} {c : 𝕜} (hf : Periodic f c) :
    Periodic (logDeriv f) c :=
  hf.deriv.div hf

/-- **A periodic `C¹` function is Lipschitz.** A continuously differentiable periodic function of
a real variable with nonzero period is Lipschitz. -/
theorem Periodic.exists_lipschitzWith {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {c : ℝ} (hf : Periodic f c) (hc : c ≠ 0) (hf₁ : ContDiff ℝ 1 f) :
    ∃ K, LipschitzWith K f := by
  obtain ⟨C, hC⟩ :=
    (hf.deriv.isBounded_of_continuous hc (hf₁.continuous_deriv le_rfl)).exists_norm_le
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnNorm_deriv_le (hf₁.differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC _ (Set.mem_range_self x)).trans (Real.le_coe_toNNReal C)

/-- **A periodic `C¹` map with compact support modulo its period is Lipschitz.** Let `f` be a
continuously differentiable map with period `c` whose topological support lies in the integer
translates `K - m • c` of a compact set `K`. Then `f` is globally Lipschitz: its derivative is
periodic, bounded on `K`, and zero off the support. -/
theorem Periodic.exists_lipschitzWith_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : E}
    (hf : Periodic f c) (hf₁ : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ x ∈ tsupport f, ∃ m : ℤ, x + m • c ∈ K) : ∃ C, LipschitzWith C f := by
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (hf₁.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnNorm_fderiv_le (hf₁.differentiable one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  by_cases hx : x ∈ tsupport f
  · obtain ⟨m, hm⟩ := hsupp x hx
    rw [← (hf.zsmul m).fderiv x]
    exact (hC _ hm).trans (Real.le_coe_toNNReal C)
  · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
    exact NNReal.coe_nonneg _

/-- **Periodic families with compact support are uniformly Lipschitz.** Let `f_t` be a family of
maps `E → F` that is `C¹` jointly in `(t, y)`, of period `c > 0` in `t`, and zero off a compact set
`S` independent of `t`. Then the maps `f_t` are Lipschitz with a common constant. -/
theorem Periodic.exists_forall_lipschitzWith_of_isCompact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {c : ℝ}
    (hper : Periodic f c) (hc : 0 < c) (hf : ContDiff ℝ 1 (uncurry f)) {S : Set E}
    (hS : IsCompact S) (h0 : ∀ t, ∀ y ∉ S, f t y = 0) : ∃ C, ∀ t, LipschitzWith C (f t) := by
  have hp : Periodic (uncurry f) ((c, 0) : ℝ × E) := fun p ↦ by
    simp [uncurry_def, hper p.1]
  obtain ⟨C, hC⟩ := hp.exists_lipschitzWith_of_isCompact hf (isCompact_Icc.prod hS)
    (K := Set.Icc (0 : ℝ) c ×ˢ S) fun p hp ↦ by
      have hsub : support (uncurry f) ⊆ Prod.snd ⁻¹' S :=
        fun q hq ↦ by_contra fun hqS ↦ hq (h0 q.1 q.2 hqS)
      have hpS : p.2 ∈ S := closure_minimal hsub (hS.isClosed.preimage continuous_snd) hp
      -- Translate `p` by a multiple of the period into `[0, c) × S`.
      obtain ⟨m, ⟨h₁, h₂⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hc p.1 0
      simp only [zsmul_eq_mul, zero_add] at h₁ h₂
      refine ⟨m, ⟨?_, ?_⟩, by simpa using hpS⟩ <;> simp <;> linarith
  refine ⟨C, fun t ↦ ?_⟩
  have h := hC.comp (LipschitzWith.prodMk_left t)
  rwa [mul_one] at h

/-- **Periodic families with compact support are uniformly bounded in `C²`.** Let `f_t` be a
family of maps `E → F` that is `C²` jointly in `(t, y)`, of period `c > 0` in `t`, and zero off a
compact set `S` independent of `t`. Then the maps `f_t` are bounded, with bounded and Lipschitz
derivatives, uniformly in `t`. -/
theorem Periodic.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {c : ℝ} (hper : Periodic f c) (hc : 0 < c) (hf : ContDiff ℝ 2 (uncurry f))
    {S : Set E} (hS : IsCompact S) (h0 : ∀ t, ∀ y ∉ S, f t y = 0) :
    ∃ C : NNReal, ∀ t, (∀ y, ‖f t y‖ ≤ C) ∧ (∀ y, ‖fderiv ℝ (f t) y‖ ≤ C) ∧
      LipschitzWith C (fderiv ℝ (f t)) := by
  obtain ⟨C, hC⟩ := hf.exists_forall_norm_le_and_lipschitzWith_fderiv_of_isCompact
    (isCompact_Icc (a := 0) (b := c)) hS fun t _ ↦ h0 t
  refine ⟨C, fun t ↦ ?_⟩
  -- Reduce `t` modulo the period to `[0, c)`.
  obtain ⟨t', ht', hft⟩ := hper.exists_mem_Ico₀ hc t
  rw [hft]
  exact hC t' (Set.Ico_subset_Icc_self ht')

/-- **Periodic families are uniformly bounded in `C¹` over compact sets.** Let `f_t` be a family of
maps `E → F` that is `C¹` jointly in `(t, y)`, of period `c ≠ 0` in `t`. Then over a compact set of
`y` the values `f_t(y)` and the derivatives of `(t, y) ↦ f_t(y)` are bounded, uniformly in `t`. -/
theorem Periodic.exists_forall_norm_le_and_norm_fderiv_uncurry_le_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} {c : ℝ} (hper : Periodic f c) (hc : c ≠ 0) (hf : ContDiff ℝ 1 (uncurry f))
    {S : Set E} (hS : IsCompact S) :
    ∃ C, ∀ t, ∀ y ∈ S, ‖f t y‖ ≤ C ∧ ‖fderiv ℝ (uncurry f) (t, y)‖ ≤ C := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hp : Periodic (uncurry f) ((c, 0) : ℝ × E) := fun p ↦ by simp [uncurry_def, hper p.1]
  have hp' : Periodic (fun t (y : S) ↦ (f t y, fderiv ℝ (uncurry f) (t, y))) c := fun t ↦
    funext fun y ↦ Prod.ext (congrFun (hper t) y) (by simpa using hp.fderiv (𝕜 := ℝ) (t, (y : E)))
  have hι : Continuous fun p : ℝ × S ↦ (p.1, (p.2 : E)) := by fun_prop
  obtain ⟨C, hC⟩ := hp'.exists_bound_of_continuous_uncurry hc
    ((hf.continuous.comp hι).prodMk ((hf.continuous_fderiv one_ne_zero).comp hι))
  exact ⟨C, fun t y hy ↦
    ⟨(norm_fst_le _).trans (hC t ⟨y, hy⟩), (norm_snd_le _).trans (hC t ⟨y, hy⟩)⟩⟩

/-- A continuously differentiable periodic function `f` of a real variable with nonzero period,
read on a product `E × ℝ` through the second coordinate, is bounded together with its Fréchet
derivative there. -/
theorem Periodic.exists_forall_norm_le_comp_snd {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {c : ℝ}
    (hf : Periodic f c) (hc : c ≠ 0) (hf₁ : ContDiff ℝ 1 f) :
    ∃ B, ∀ z : E × ℝ, ‖f z.2‖ ≤ B ∧ ‖fderiv ℝ (fun w : E × ℝ ↦ f w.2) z‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (hf.isBounded_of_continuous hc hf₁.continuous).exists_norm_le
  obtain ⟨B₁, hB₁⟩ :=
    (hf.deriv.isBounded_of_continuous hc (hf₁.continuous_deriv le_rfl)).exists_norm_le
  refine ⟨max B₀ B₁, fun z ↦ ⟨(hB₀ _ (Set.mem_range_self _)).trans (le_max_left _ _), ?_⟩⟩
  refine (TauCeti.norm_fderiv_comp_snd_le f z).trans ?_
  rw [← norm_deriv_eq_norm_fderiv]
  exact (hB₁ _ (Set.mem_range_self _)).trans (le_max_right _ _)

end Function

namespace TauCeti

/-- A scalar twist under translation, `f (x + c) = a • f x`, passes to the Fréchet derivative.
The scalar `a` may come from any division semiring `R` acting on `F` compatibly with `𝕜`, such as
a phase `a : ℂ` for a complex-valued function differentiated over `ℝ`. For `a = 1` this is
`Function.Periodic.fderiv`, and for `a = -1` it covers antiperiodic maps. -/
theorem fderiv_add_eq_smul {𝕜 R E F : Type*} [NontriviallyNormedField 𝕜] [DivisionSemiring R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] {f : E → F} {c : E} {a : R}
    (h : ∀ x, f (x + c) = a • f x) (x : E) : fderiv 𝕜 f (x + c) = a • fderiv 𝕜 f x := by
  have hfun : (fun y ↦ f (y + c)) = a • f := funext h
  rw [← fderiv_comp_add_right, hfun, fderiv_const_smul_field, Pi.smul_apply]

/-- A function invariant under all translations along a vector `v`, that is periodic with every
period `τ • v`, has Fréchet derivative vanishing on `v` at every point. Since `fderiv` is again
invariant (`Function.Periodic.fderiv`), the same holds for the iterated derivatives. -/
theorem fderiv_apply_eq_zero_of_forall_periodic_smul {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {v : E} (h : ∀ τ : 𝕜, Function.Periodic f (τ • v)) (x : E) :
    fderiv 𝕜 f x v = 0 := by
  by_cases hd : DifferentiableAt 𝕜 f x
  · -- Along the line `τ ↦ x + τ • v` the function `f` is constant, so its line derivative is `0`.
    have hline : HasLineDerivAt 𝕜 f 0 x v := by
      simpa [HasLineDerivAt, fun τ : 𝕜 ↦ h τ x] using hasDerivAt_const (0 : 𝕜) (f x)
    exact (hd.hasFDerivAt.hasLineDerivAt v).unique hline
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **The derivative of a map on a product which is locally periodic in the second coordinate.** If
`f (x', ·)` has period `c` for all `x'` near `x`, the Fréchet derivative of `f` at the points
`(x, y)` has period `c` in `y`. -/
theorem fderiv_add_snd_of_eventually_periodic_snd {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E × F → G} {c : F} {x : E}
    (hf : ∀ᶠ x' in nhds x, Function.Periodic (fun y ↦ f (x', y)) c) (y : F) :
    fderiv 𝕜 f (x, y + c) = fderiv 𝕜 f (x, y) := by
  have h : ∀ᶠ z in nhds (x, y), f (z + (0, c)) = f z + 0 :=
    (continuousAt_fst.eventually hf).mono fun ⟨x', y'⟩ hz ↦ by simpa using hz y'
  simpa using fderiv_add_eq_of_eventually_apply_add_eq_add (𝕜 := 𝕜) h

/-- A map on a product of period `c` in the second coordinate has a Fréchet derivative of period
`c` in it. This is `Function.Periodic.fderiv` for the period `(0, c)`, and the global form of
`TauCeti.fderiv_add_snd_of_eventually_periodic_snd`. -/
theorem fderiv_add_snd_of_periodic_snd {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E × F → G} {c : F}
    (hf : ∀ x y, f (x, y + c) = f (x, y)) (x : E) (y : F) :
    fderiv 𝕜 f (x, y + c) = fderiv 𝕜 f (x, y) :=
  fderiv_add_snd_of_eventually_periodic_snd (.of_forall hf) y

/-- **Moving a point of a periodic map into one period.** For a map `u` on `E × ℝ` of period
`c > 0` in the second coordinate, every point `z` is moved, by translation in the first coordinate
and periodicity in the second, to a point `(0, t)` with `t ∈ [0, c)` at which the translate
`w ↦ u (w + (z.1, 0))` has the same Fréchet derivative as `u` at `z`. -/
theorem exists_mem_Ico_fderiv_comp_add_right_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E × ℝ → F} {c : ℝ}
    (hc : 0 < c) (hu : ∀ x y, u (x, y + c) = u (x, y)) (z : E × ℝ) :
    ∃ t ∈ Set.Ico 0 c, fderiv ℝ (fun w ↦ u (w + (z.1, 0))) (0, t) = fderiv ℝ u z := by
  have hpd : Function.Periodic (fun t ↦ fderiv ℝ u (z.1, t)) c :=
    fun t ↦ fderiv_add_snd_of_periodic_snd hu _ t
  obtain ⟨t, ht, heq⟩ := hpd.exists_mem_Ico₀ hc z.2
  refine ⟨t, ht, ?_⟩
  rw [fderiv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero]
  exact heq.symm

/-- **A derivative converging uniformly on one period is bounded.** If a map `f` on `E × ℝ` of
period `c > 0` in the second coordinate has derivative within `g s` of `A t` at `(s, t)`, for
`t ∈ [0, c]`, where `A` is continuous on `[0, c]` and `g s → 0` along `l`, then its derivative is
eventually bounded along `l`, uniformly for all `t ∈ ℝ`. -/
theorem exists_eventually_forall_norm_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} {c : ℝ}
    (hc : 0 < c) (hf : ∀ x t, f (x, t + c) = f (x, t)) {A : ℝ → E × ℝ →L[ℝ] F}
    (hA : ContinuousOn A (Set.Icc 0 c)) {g : E → ℝ} {l : Filter E}
    (hg : Filter.Tendsto g l (nhds 0))
    (h : ∀ᶠ s in l, ∀ t ∈ Set.Icc 0 c, ‖fderiv ℝ f (s, t) - A t‖ ≤ g s) :
    ∃ C, ∀ᶠ s in l, ∀ t, ‖fderiv ℝ f (s, t)‖ ≤ C := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  refine ⟨1 + D, (h.and (hg.eventually (ge_mem_nhds one_pos))).mono fun s hs t ↦ ?_⟩
  have hper : Function.Periodic (fun t ↦ fderiv ℝ f (s, t)) c := fderiv_add_snd_of_periodic_snd hf s
  obtain ⟨t', ht', heq⟩ := hper.exists_mem_Ico₀ hc t
  have ht'c : t' ∈ Set.Icc 0 c := Set.Ico_subset_Icc_self ht'
  rw [heq]
  exact (norm_le_norm_sub_add _ (A t')).trans (add_le_add ((hs.1 _ ht'c).trans hs.2) (hD _ ht'c))

open Set in
/-- **Periodic solutions of a differential equation on one period.** Let `x` and `Y` be
`T`-periodic, with `T > 0`. If `x` has derivative `Y t` within `[a, a + T]` at every
`t ∈ [a, a + T]`, then `x` has derivative `Y t` at every `t`. -/
theorem hasDerivAt_of_periodic_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x Y : ℝ → E} {T : ℝ} (hT : 0 < T) (hxper : Function.Periodic x T)
    (hYper : Function.Periodic Y T) (a : ℝ)
    (hx : ∀ t ∈ Icc a (a + T), HasDerivWithinAt x (Y t) (Icc a (a + T)) t)
    (t : ℝ) : HasDerivAt x (Y t) t := by
  -- Translating by a multiple of the period, it suffices to treat `t ∈ [a, a + T)`.
  obtain ⟨r, hr, n, rfl⟩ : ∃ r ∈ Ico a (a + T), ∃ n : ℤ, t = r + n • T :=
    ⟨toIcoMod hT a t, toIcoMod_mem_Ico hT a t, toIcoDiv hT a t,
      (toIcoMod_add_toIcoDiv_zsmul hT a t).symm⟩
  suffices h : HasDerivAt x (Y r) r by
    have h' := HasDerivAt.comp_add_const (r + n • T) (-(n • T)) (by simpa using h)
    have hxn : (fun s ↦ x (s + -(n • T))) = x :=
      funext fun s ↦ by rw [← sub_eq_add_neg]; exact (hxper.zsmul n).sub_eq s
    rwa [hxn, ← (hYper.zsmul n) r] at h'
  have haT : a < a + T := lt_add_of_pos_right a hT
  rcases hr.1.eq_or_lt with rfl | h0
  · -- At `a`, glue the derivative from the right at `a` to the derivative from the left at `a + T`.
    have hright := (hx a ⟨le_rfl, haT.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE haT)
    have hleft := ((hx (a + T) ⟨haT.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE haT)).scomp_of_eq a
      (((hasDerivAt_id' a).add_const T).hasDerivWithinAt (s := Iic a))
      (fun s hs ↦ by simpa using hs) rfl
    have hxT : (x ∘ fun s ↦ s + T) = x := funext fun s ↦ hxper s
    rw [hxT, one_smul, hYper a] at hleft
    simpa using hleft.union hright
  · exact (hx r ⟨hr.1, hr.2.le⟩).hasDerivAt (Icc_mem_nhds h0 hr.2)

end TauCeti

end
