/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf.Cubic
public import TauCeti.Analysis.Calculus.Morse.Cerf.Isolated
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Persistence and genericity of families with only birth–death degeneracies

Let `f t : E → ℝ` be a one-parameter family of functions on a finite-dimensional real normed
space. Cerf's theorem describes the degenerate critical points of a generic family: at each of
them the family is *transverse*, that is the derivative of the parametrized differential
`(t, x) ↦ d(f t)_x` is onto, and along a nonzero vector `v` of the kernel of the Hessian the third
derivative `D³(f t)_x (v, v, v)` does not vanish. These are the birth–death points, where a pair of
critical points of adjacent indices is born or dies (`TauCeti.Analysis.Calculus.Morse.Cerf.Fold`).
At a nondegenerate critical point of a jointly `C²` family both conditions hold automatically. A
family **has only birth–death degeneracies** on a set `s ⊆ ℝ × E`
(`TauCeti.HasBirthDeathCriticalPointsOn f s`) when both conditions hold at every critical point
in `s`; in particular a family that is jointly `C²` at its critical points in `s`, all of which
are nondegenerate, has only birth–death degeneracies there
(`TauCeti.hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint`). The condition only
depends on the germs of `(t, x) ↦ f t x` at the points of `s`
(`TauCeti.HasBirthDeathCriticalPointsOn.congr_of_eventuallyEq`). If such a family is jointly `C³`
at every point of a compact set `K`, it has only finitely many degenerate critical points in `K`
(`HasBirthDeathCriticalPointsOn.finite_setOf_fderiv_eq_zero_and_not_isNondegenerateCriticalPoint`).

This file proves that having only birth–death degeneracies on a compact set `K` is an open
condition, and combines it with the density statements of `TauCeti.Analysis.Calculus.Morse.Cerf`
and `TauCeti.Analysis.Calculus.Morse.Cerf.Cubic`.

* **Persistence.** If `f` has only birth–death degeneracies on `K`, with differential and
  derivative of the parametrized differential continuous on `K`, and Hessian and third derivative
  along unit vectors continuous on `K × sphere 0 1`, then so does every family `g` whose
  corresponding derivatives are uniformly close to those of `f` there
  (`TauCeti.HasBirthDeathCriticalPointsOn.exists_pos_forall_hasBirthDeathCriticalPointsOn`).
  Both conditions are open, and compactness makes them uniform: transversality, because
  surjective operators onto a finite-dimensional space form an open set
  (`TauCeti.isOpen_setOf_surjective`), and the cubic condition, because it only needs to be
  tested on the unit sphere of `E`, which is compact. Both alternatives are handled by
  `IsCompact.exists_pos_forall_mem_of_norm_le`, applied on `K` and on `K × sphere 0 1`.
* **Joint `C³` closeness.** The four derivatives are slices along `E` of the joint derivatives of
  `(t, x) ↦ f t x` through order three. So if `f` is jointly `C³` at the points of `K`, the same
  persistence holds for every family `g`, jointly `C³` there, whose joint iterated derivatives
  through order three are within some `δ > 0` of those of `f` at the points of `K`
  (`exists_pos_forall_hasBirthDeathCriticalPointsOn_of_norm_iteratedFDeriv_sub_le` in the namespace
  `TauCeti.HasBirthDeathCriticalPointsOn`). This is the form of closeness given, in a chart, by a
  neighbourhood in the weak Whitney topology of families on a manifold.
* **Families of families.** For families `f p` depending jointly `C³` on a parameter `p` in a
  normed space, the parameters `p` for which `f p` has only birth–death degeneracies on `K` form an
  open set (`TauCeti.HasBirthDeathCriticalPointsOn.eventually_hasBirthDeathCriticalPointsOn`).
* **Polynomial perturbations.** For a family `f` jointly `C⁴` near `K`, the coefficients `p` of
  the polynomials of degree at most three for which `f t - cubicPerturbation p` has only
  birth–death degeneracies on `K` form an open
  (`TauCeti.isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`, and more generally
  for the perturbations `f t - χ t * cubicPerturbation p` with a `C³` factor `χ` depending on the
  parameter, `TauCeti.isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`) and
  dense (`TauCeti.dense_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`) set, whose
  complement is Haar null
  (`TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`). Intersecting
  these sets over the closed balls of integer radius, for a family jointly `C⁴` everywhere, the
  coefficients for which `f t - cubicPerturbation p` has only birth–death degeneracies on all of
  `ℝ × E` form a residual set
  (`TauCeti.mem_residual_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`).

## Main declarations

* `TauCeti.HasBirthDeathCriticalPointsOn`: every critical point of the family in a set is
  nondegenerate or a birth–death point.
* `TauCeti.HasBirthDeathCriticalPointsOn.congr_of_eventuallyEq`: the condition depends only on the
  germs of the family.
* `TauCeti.hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint`: nondegenerate critical
  points satisfy it.
* `HasBirthDeathCriticalPointsOn.finite_setOf_fderiv_eq_zero_and_not_isNondegenerateCriticalPoint`:
  finitely many degenerate critical points in a compact set.
* `TauCeti.HasBirthDeathCriticalPointsOn.eventually_isNondegenerateCriticalPoint`: near a point
  with only birth–death degeneracies, every other critical point is nondegenerate.
* `TauCeti.HasBirthDeathCriticalPointsOn.exists_ker_eq_span_singleton_and_mul_ne_zero`: a
  degenerate critical point is a birth–death point, in the form used by Cerf's normal form.
* `TauCeti.HasBirthDeathCriticalPointsOn.exists_pos_forall_hasBirthDeathCriticalPointsOn`:
  persistence under perturbations that are small up to third derivatives on a compact set.
* `exists_pos_forall_hasBirthDeathCriticalPointsOn_of_norm_iteratedFDeriv_sub_le` (in the namespace
  `TauCeti.HasBirthDeathCriticalPointsOn`): persistence under perturbations that are small in the
  joint `C³` norm on a compact set.
* `TauCeti.HasBirthDeathCriticalPointsOn.eventually_hasBirthDeathCriticalPointsOn`: openness in a
  jointly `C³` parameter.
* `TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`: almost every cubic
  perturbation leaves only birth–death degeneracies.
* `TauCeti.isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`,
  `TauCeti.dense_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`: the good cubic
  perturbations form an open dense set.
* `TauCeti.isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation`: the good cubic
  perturbations multiplied by a function of the parameter form an open set.
* `TauCeti.mem_residual_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`: a generic cubic
  perturbation leaves only birth–death degeneracies.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Function Metric Set Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A one-parameter family `f t : E → ℝ` **has only birth–death degeneracies** on a set
`s ⊆ ℝ × E` when at every point `(t, x) ∈ s` at which `x` is a critical point of `f t`, the family
is transverse, that is the derivative of the parametrized differential `(t, x) ↦ d(f t)_x` is onto,
and no nonzero vector `v` in the kernel of the Hessian of `f t` at `x` has
`D³(f t)_x (v, v, v) = 0`.

If the family is jointly `C²` at such a point, the critical point is either nondegenerate, or a
birth–death point: the Hessian has a one-dimensional kernel
(`TauCeti.finrank_ker_fderiv_fderiv_le_one`), along which the third derivative and the parameter
derivative of the differential (`TauCeti.surjective_fderiv_fderiv_iff`) do not vanish. -/
def HasBirthDeathCriticalPointsOn (f : ℝ → E → ℝ) (s : Set (ℝ × E)) : Prop :=
  ∀ ⦃z : ℝ × E⦄, z ∈ s → fderiv ℝ (f z.1) z.2 = 0 →
    Surjective (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) ∧
      ∀ v, fderiv ℝ (fderiv ℝ (f z.1)) z.2 v = 0 →
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f z.1))) z.2 v v v = 0 → v = 0

/-- The introduction and elimination rule for `HasBirthDeathCriticalPointsOn`. Like
`TauCeti.hasNondegenerateCriticalPointsOn_iff`, it is not a `simp` lemma, so that the predicate
keeps its API. -/
theorem hasBirthDeathCriticalPointsOn_iff {f : ℝ → E → ℝ} {s : Set (ℝ × E)} :
    HasBirthDeathCriticalPointsOn f s ↔ ∀ ⦃z : ℝ × E⦄, z ∈ s → fderiv ℝ (f z.1) z.2 = 0 →
      Surjective (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) ∧
        ∀ v, fderiv ℝ (fderiv ℝ (f z.1)) z.2 v = 0 →
          fderiv ℝ (fderiv ℝ (fderiv ℝ (f z.1))) z.2 v v v = 0 → v = 0 :=
  Iff.rfl

/-- Having only birth–death degeneracies passes to subsets. -/
theorem HasBirthDeathCriticalPointsOn.mono {f : ℝ → E → ℝ} {s t : Set (ℝ × E)}
    (h : HasBirthDeathCriticalPointsOn f s) (hts : t ⊆ s) : HasBirthDeathCriticalPointsOn f t :=
  fun _ hz ↦ h (hts hz)

/-- Having only birth–death degeneracies on a set is having them at each of its points. -/
theorem hasBirthDeathCriticalPointsOn_iff_forall_singleton {f : ℝ → E → ℝ} {s : Set (ℝ × E)} :
    HasBirthDeathCriticalPointsOn f s ↔ ∀ z ∈ s, HasBirthDeathCriticalPointsOn f {z} := by
  simp only [hasBirthDeathCriticalPointsOn_iff, mem_singleton_iff, forall_eq]

/-- **Having only birth–death degeneracies is local.** If `f` has only birth–death degeneracies on
`s` and the family `g` agrees with `f`, as a function of `(t, x)`, near every point of `s`, then
`g` has only birth–death degeneracies on `s`. -/
theorem HasBirthDeathCriticalPointsOn.congr_of_eventuallyEq {f g : ℝ → E → ℝ} {s : Set (ℝ × E)}
    (h : HasBirthDeathCriticalPointsOn f s) (hfg : ∀ z ∈ s, uncurry f =ᶠ[𝓝 z] uncurry g) :
    HasBirthDeathCriticalPointsOn g s := by
  rw [hasBirthDeathCriticalPointsOn_iff] at h ⊢
  intro z hz hz₀
  -- Near `z`, the members of the two families agree near the corresponding points of `E`: the
  -- restriction of `uncurry f` to the slice through `w` is `f w.1` by definition.
  have hloc : ∀ᶠ w in 𝓝 z, f w.1 =ᶠ[𝓝 w.2] g w.1 :=
    (hfg z hz).eventually_nhds.mono fun w (hw : uncurry f =ᶠ[𝓝 w] uncurry g) ↦
      hw.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto' w.2 w rfl)
  have h₀ : f z.1 =ᶠ[𝓝 z.2] g z.1 := hloc.self_of_nhds
  have hD : (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (g w.1) w.2 :=
    hloc.mono fun w hw ↦ hw.fderiv_eq
  rw [← h₀.fderiv_eq] at hz₀
  rw [← hD.fderiv_eq, ← h₀.fderiv.fderiv_eq, ← h₀.fderiv.fderiv.fderiv_eq]
  exact h hz hz₀

/-- **Nondegenerate critical points are birth–death admissible.** If the family is jointly `C²` at
each point `(t, x) ∈ s` at which `x` is a critical point of `f t`, and every such critical point
is nondegenerate, then `f` has only birth–death degeneracies on `s`: the Hessian of `f t` at `x`
is invertible, so it alone makes the derivative of the parametrized differential onto, and no
nonzero vector lies in its kernel. -/
theorem hasBirthDeathCriticalPointsOn_of_isNondegenerateCriticalPoint {f : ℝ → E → ℝ}
    {s : Set (ℝ × E)} (hf : ∀ z ∈ s, fderiv ℝ (f z.1) z.2 = 0 → ContDiffAt ℝ 2 (uncurry f) z)
    (h : ∀ z ∈ s, fderiv ℝ (f z.1) z.2 = 0 → IsNondegenerateCriticalPoint (f z.1) z.2) :
    HasBirthDeathCriticalPointsOn f s := by
  refine hasBirthDeathCriticalPointsOn_iff.2 ?_
  rintro ⟨t, x⟩ hz hz₀
  obtain ⟨e, he⟩ := (h _ hz hz₀).isInvertible
  refine ⟨fun ℓ ↦ ⟨(0, e.symm ℓ), ?_⟩, fun v hv _ ↦ e.map_eq_zero_iff.1 ?_⟩
  · rw [fderiv_fderiv_apply (hf _ hz hz₀), ← he]
    simp
  · rw [← he] at hv
    simpa using hv

/-- The family `x³ / 3 - s x` has only birth–death degeneracies at `(0, 0)`: it is transverse
there, and its third derivative there is `2`. -/
theorem hasBirthDeathCriticalPointsOn_birthDeathPotential :
    HasBirthDeathCriticalPointsOn birthDeathPotential {(0, 0)} := by
  simp only [hasBirthDeathCriticalPointsOn_iff, mem_singleton_iff, forall_eq]
  refine fun _ ↦ ⟨surjective_fderiv_fderiv_birthDeathPotential, fun v _ hv ↦ ?_⟩
  rw [fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_three_birthDeathPotential,
    smul_eq_mul] at hv
  simpa using hv

namespace HasBirthDeathCriticalPointsOn

/-- **A family with only birth–death degeneracies has finitely many of them in a compact set.** If
`f` has only birth–death degeneracies on a compact set `K ⊆ ℝ × E` and is jointly `C³` at every
point of `K`, then only finitely many points `(t, x) ∈ K` are degenerate critical points of
`f t`. -/
theorem finite_setOf_fderiv_eq_zero_and_not_isNondegenerateCriticalPoint [FiniteDimensional ℝ E]
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)} (h : HasBirthDeathCriticalPointsOn f K) (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (uncurry f) z) :
    {z ∈ K | fderiv ℝ (f z.1) z.2 = 0 ∧ ¬ IsNondegenerateCriticalPoint (f z.1) z.2}.Finite :=
  TauCeti.finite_setOf_fderiv_eq_zero_and_not_isNondegenerateCriticalPoint hK hf
    (fun _ hz hz₀ ↦ (h hz hz₀).1) fun _ hz hz₀ ↦ (h hz hz₀).2

/-- **Degeneracies are isolated at a point where only birth–death degeneracies occur.** If `f` has
only birth–death degeneracies at `z` and is jointly `C³` there, then every critical point of the
family near `z`, other than `z` itself, is nondegenerate. At a critical point `z` this is
`TauCeti.eventually_isNondegenerateCriticalPoint_of_fderiv_eq_zero`; otherwise the family has no
critical point near `z` at all. -/
theorem eventually_isNondegenerateCriticalPoint [FiniteDimensional ℝ E] {f : ℝ → E → ℝ}
    {z : ℝ × E} (h : HasBirthDeathCriticalPointsOn f {z})
    (hf : ContDiffAt ℝ 3 (uncurry f) z) :
    ∀ᶠ w in 𝓝[≠] z, fderiv ℝ (f w.1) w.2 = 0 → IsNondegenerateCriticalPoint (f w.1) w.2 := by
  by_cases hz : fderiv ℝ (f z.1) z.2 = 0
  · obtain ⟨hs, h3⟩ := h (mem_singleton z) hz
    exact TauCeti.eventually_isNondegenerateCriticalPoint_of_fderiv_eq_zero hf hs h3
  · have hG : ContinuousAt (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z :=
      (hf.fderiv_slice (m := 2) le_rfl).continuousAt
    filter_upwards [nhdsWithin_le_nhds (hG.eventually_ne hz)] with w hw hw₀
    exact absurd hw₀ hw

/-- **A degenerate critical point of a family with only birth–death degeneracies is a birth–death
point.** Let `f` have only birth–death degeneracies at `(t, x)` and be jointly `C²` there, and let
`x` be a degenerate critical point of `f t`. Then the kernel of the Hessian of `f t` at `x` is a
line `ℝ v`, along which neither the third derivative nor the parameter derivative of the
differential vanishes:

`D³(f t)_x (v, v, v) · ∂ₜ (d(f t)_x) v ≠ 0`.

These are the hypotheses of Cerf's normal form `TauCeti.exists_birthDeathPotential_chart`. -/
theorem exists_ker_eq_span_singleton_and_mul_ne_zero [FiniteDimensional ℝ E] {f : ℝ → E → ℝ}
    {t : ℝ} {x : E} (h : HasBirthDeathCriticalPointsOn f {(t, x)})
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) (hc : fderiv ℝ (f t) x = 0)
    (hdeg : ¬ IsNondegenerateCriticalPoint (f t) x) :
    ∃ v, (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v * deriv (fun s ↦ fderiv ℝ (f s) x) t v ≠ 0 := by
  obtain ⟨hs, h3⟩ := h (mem_singleton (t, x)) hc
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (StrongDual ℝ E) := by
    simp [ContinuousLinearMap.dual_finrank_eq]
  -- The Hessian of a degenerate critical point is not injective.
  obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℝ (fderiv ℝ (f t)) x v = 0 ∧ v ≠ 0 := by
    by_contra! hk
    exact hdeg ⟨hf.comp x (contDiffAt_const.prodMk contDiffAt_id), hc,
      (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2
        ((injective_iff_map_eq_zero _).2 hk)⟩
  exact ⟨v, ker_fderiv_fderiv_eq_span_singleton hf hs hv0 hv,
    mul_ne_zero (fun h0 ↦ hv0 (h3 v hv h0))
      fun h0 ↦ hv0 ((surjective_fderiv_fderiv_iff hf).1 hs v hv h0)⟩

end HasBirthDeathCriticalPointsOn

/-! ### Persistence on compact sets -/

section Persistence

variable [FiniteDimensional ℝ E]

/-- The cubic condition of a family with only birth–death degeneracies is uniform on a compact set:
at points of `K` where the differential is small, along unit vectors on which the Hessian is
small, every number close to the third derivative is nonzero. -/
private theorem exists_pos_forall_ne_zero_of_norm_le {f : ℝ → E → ℝ} {K : Set (ℝ × E)}
    (hK : IsCompact K) (hf₁ : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (f z.1) z.2) K)
    (hfH : ContinuousOn (fun q : (ℝ × E) × E ↦ fderiv ℝ (fderiv ℝ (f q.1.1)) q.1.2 q.2)
      (K ×ˢ sphere 0 1))
    (hf₃ : ContinuousOn (fun q : (ℝ × E) × E ↦
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f q.1.1))) q.1.2 q.2 q.2 q.2) (K ×ˢ sphere 0 1))
    (h : HasBirthDeathCriticalPointsOn f K) :
    ∃ δ > 0, ∀ z ∈ K, ∀ u ∈ sphere (0 : E) 1, ∀ c : ℝ, ‖fderiv ℝ (f z.1) z.2‖ ≤ δ →
      ‖fderiv ℝ (fderiv ℝ (f z.1)) z.2 u‖ ≤ δ →
        dist c (fderiv ℝ (fderiv ℝ (fderiv ℝ (f z.1))) z.2 u u u) ≤ δ → c ≠ 0 := by
  have hfst : MapsTo Prod.fst (K ×ˢ sphere (0 : E) 1) K := fun _ hq ↦ hq.1
  obtain ⟨δ, hδ, hO⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_pos_forall_mem_of_norm_le
    (d := fun q : (ℝ × E) × E ↦
      (fderiv ℝ (f q.1.1) q.1.2, fderiv ℝ (fderiv ℝ (f q.1.1)) q.1.2 q.2))
    ((hf₁.comp continuousOn_fst hfst).prodMk hfH) hf₃ (isOpen_ne (x := (0 : ℝ)))
    fun q hq hq₀ hA ↦ by
      -- At a zero of `d`, the cubic condition forbids a vanishing third derivative.
      have hu : q.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩
      exact hu ((h hq.1 (congrArg Prod.fst hq₀)).2 q.2 (congrArg Prod.snd hq₀) hA)
  refine ⟨δ, hδ, fun z hz u hu c hG hH hc ↦ hO (z, u) ⟨hz, hu⟩ c ?_ hc⟩
  exact norm_prod_le_iff.2 ⟨hG, hH⟩

/-- **Only birth–death degeneracies persist under small perturbations on a compact set.**

Let `f` be a one-parameter family of functions on a finite-dimensional real normed space with only
birth–death degeneracies on a compact set `K ⊆ ℝ × E`. Suppose that its differential and the
derivative of its parametrized differential are continuous on `K`, and that its Hessian and its
third derivative, evaluated along unit vectors `u` as `Hess(f t)_x u` and `D³(f t)_x (u, u, u)`,
are continuous on `K × sphere 0 1`. Then there is `δ > 0` such that every family `g` whose
differential and derivative of the parametrized differential are within `δ` of those of `f`, and
whose Hessian and third derivative along unit vectors are within `δ` of those of `f`, at every
point of `K`, again has only birth–death degeneracies on `K`. -/
theorem HasBirthDeathCriticalPointsOn.exists_pos_forall_hasBirthDeathCriticalPointsOn
    {f : ℝ → E → ℝ} {K : Set (ℝ × E)} (hK : IsCompact K)
    (hf₁ : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (f z.1) z.2) K)
    (hf₂ : ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) K)
    (hfH : ContinuousOn (fun q : (ℝ × E) × E ↦ fderiv ℝ (fderiv ℝ (f q.1.1)) q.1.2 q.2)
      (K ×ˢ sphere 0 1))
    (hf₃ : ContinuousOn (fun q : (ℝ × E) × E ↦
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f q.1.1))) q.1.2 q.2 q.2 q.2) (K ×ˢ sphere 0 1))
    (h : HasBirthDeathCriticalPointsOn f K) :
    ∃ δ > 0, ∀ g : ℝ → E → ℝ,
      (∀ z ∈ K, dist (fderiv ℝ (g z.1) z.2) (fderiv ℝ (f z.1) z.2) ≤ δ) →
      (∀ z ∈ K, dist (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (g w.1) w.2) z)
        (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) ≤ δ) →
      (∀ z ∈ K, ∀ u ∈ sphere (0 : E) 1,
        dist (fderiv ℝ (fderiv ℝ (g z.1)) z.2 u) (fderiv ℝ (fderiv ℝ (f z.1)) z.2 u) ≤ δ) →
      (∀ z ∈ K, ∀ u ∈ sphere (0 : E) 1, dist (fderiv ℝ (fderiv ℝ (fderiv ℝ (g z.1))) z.2 u u u)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (f z.1))) z.2 u u u) ≤ δ) →
      HasBirthDeathCriticalPointsOn g K := by
  -- Transversality is uniform near the critical points of `f` in `K`, and so is the cubic
  -- condition along unit vectors.
  obtain ⟨δ₁, hδ₁, hs⟩ := hK.exists_pos_forall_mem_of_norm_le hf₁ hf₂
    (O := {A : ℝ × E →L[ℝ] StrongDual ℝ E | Surjective A}) isOpen_setOf_surjective
    fun z hz hz₀ ↦ (h hz hz₀).1
  obtain ⟨δ₂, hδ₂, hc⟩ := exists_pos_forall_ne_zero_of_norm_le hK hf₁ hfH hf₃ h
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg₁ hg₂ hgH hg₃ z hz hgz ↦ ?_⟩
  -- At a critical point of `g`, the differential of `f` is small.
  have hG : ‖fderiv ℝ (f z.1) z.2‖ ≤ min δ₁ δ₂ := by
    simpa [hgz] using hg₁ z hz
  refine ⟨hs z hz _ (hG.trans (min_le_left _ _)) ((hg₂ z hz).trans (min_le_left _ _)),
    fun v hv hv₃ ↦ ?_⟩
  -- A nonzero kernel vector with vanishing third derivative would give a unit one, on which the
  -- Hessian of `f` is small, since that of `g` kills it.
  by_contra hv₀
  set u : E := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : E) 1 := by simp [u, norm_smul, hv₀]
  have hHu : ‖fderiv ℝ (fderiv ℝ (f z.1)) z.2 u‖ ≤ min δ₁ δ₂ := by
    simpa [u, hv] using hgH z hz u hu
  have h₃u : fderiv ℝ (fderiv ℝ (fderiv ℝ (g z.1))) z.2 u u u = 0 := by simp [u, hv₃]
  exact hc z hz u hu _ (hG.trans (min_le_right _ _)) (hHu.trans (min_le_right _ _))
    ((hg₃ z hz u hu).trans (min_le_right _ _)) h₃u

end Persistence

/-! ### Openness in a parameter -/

section Parameter

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The derivatives entering `HasBirthDeathCriticalPointsOn`, read off a family of families
`f p t x` that is jointly `C³` at `(p, z)`, depend continuously on `(p, z)` there; the Hessian and
the third derivative along a vector `u`, `Hess(f p t)_x u` and `D³(f p t)_x (u, u, u)`, depend
continuously on `(p, z, u)`. -/
private theorem continuousAt_derivatives {f : Λ → ℝ → E → ℝ} {p : Λ} {z : ℝ × E}
    (hf : ContDiffAt ℝ 3 (fun q : Λ × (ℝ × E) ↦ f q.1 q.2.1 q.2.2) (p, z)) (u : E) :
    ContinuousAt (fun q : Λ × (ℝ × E) ↦ fderiv ℝ (f q.1 q.2.1) q.2.2) (p, z) ∧
      ContinuousAt (fun q : Λ × (ℝ × E) ↦
        fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f q.1 w.1) w.2) q.2) (p, z) ∧
      ContinuousAt (fun q : Λ × ((ℝ × E) × E) ↦ fderiv ℝ (fderiv ℝ (f q.1 q.2.1.1)) q.2.1.2 q.2.2)
        (p, (z, u)) ∧
      ContinuousAt (fun q : Λ × ((ℝ × E) × E) ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f q.1 q.2.1.1))) q.2.1.2 q.2.2 q.2.2 q.2.2) (p, (z, u)) := by
  -- Cache the operator-space instances of the Hessians before the third derivative layer.
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  -- Regroup the variables as `((p, t), x)`, so that the spatial derivatives are slices.
  have he : ContDiffAt ℝ 3 (fun q : Λ × (ℝ × E) ↦ ((q.1, q.2.1), q.2.2)) (p, z) := by fun_prop
  have hF : ContDiffAt ℝ 3 (fun r : (Λ × ℝ) × E ↦ f r.1.1 r.1.2 r.2) ((p, z.1), z.2) :=
    hf.comp ((p, z.1), z.2) (f := fun r : (Λ × ℝ) × E ↦ (r.1.1, (r.1.2, r.2))) (by fun_prop)
  have h₁ := hF.fderiv_slice (m := 2) (by norm_num)
  have hH := h₁.fderiv_slice (m := 1) (by norm_num)
  have h₃ := hH.fderiv_slice (m := 0) (by norm_num)
  have hG : ContDiffAt ℝ 2 (fun q : Λ × (ℝ × E) ↦ fderiv ℝ (f q.1 q.2.1) q.2.2) (p, z) :=
    ContDiffAt.comp (g := fun r : (Λ × ℝ) × E ↦ fderiv ℝ (fun y ↦ f r.1.1 r.1.2 y) r.2) (p, z)
      h₁ (he.of_le (by norm_num))
  have hH' : ContDiffAt ℝ 1 (fun q : Λ × (ℝ × E) ↦ fderiv ℝ (fderiv ℝ (f q.1 q.2.1)) q.2.2)
      (p, z) :=
    ContDiffAt.comp
      (g := fun r : (Λ × ℝ) × E ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f r.1.1 r.1.2 y)) r.2) (p, z)
      hH (he.of_le (by norm_num))
  have h₂ : ContDiffAt ℝ 1 (fun q : Λ × (ℝ × E) ↦
      fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f q.1 w.1) w.2) q.2) (p, z) :=
    hG.fderiv_slice (m := 1) (by norm_num)
  have hu : ContinuousAt (fun q : Λ × ((ℝ × E) × E) ↦ q.2.2) (p, (z, u)) := by fun_prop
  refine ⟨hG.continuousAt, h₂.continuousAt,
    (hH'.continuousAt.comp_of_eq (f := fun q : Λ × ((ℝ × E) × E) ↦ (q.1, q.2.1)) (by fun_prop)
      rfl).clm_apply hu, ?_⟩
  have hc := h₃.continuousAt.comp_of_eq (x := (p, (z, u)))
    (f := fun q : Λ × ((ℝ × E) × E) ↦ ((q.1, q.2.1.1), q.2.1.2)) (by fun_prop) rfl
  exact ((hc.clm_apply hu).clm_apply hu).clm_apply hu

variable [FiniteDimensional ℝ E]

/-- **Only birth–death degeneracies on a compact set is an open condition in a parameter.** Let
`f p` be one-parameter families of functions on a finite-dimensional real normed space, depending
on a parameter `p` in a real normed space, jointly `C³` in `p`, `t` and `x` at every point of
`{p₀} × K` for a compact set `K ⊆ ℝ × E`. If `f p₀` has only birth–death degeneracies on `K`, then
so does `f p` for every `p` close to `p₀`. -/
theorem HasBirthDeathCriticalPointsOn.eventually_hasBirthDeathCriticalPointsOn
    {f : Λ → ℝ → E → ℝ} {p₀ : Λ} {K : Set (ℝ × E)} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (fun q : Λ × (ℝ × E) ↦ f q.1 q.2.1 q.2.2) (p₀, z))
    (h : HasBirthDeathCriticalPointsOn (f p₀) K) :
    ∀ᶠ p in 𝓝 p₀, HasBirthDeathCriticalPointsOn (f p) K := by
  have hc (z : ℝ × E) (hz : z ∈ K) (u : E) := continuousAt_derivatives (hf z hz) u
  have hKS : IsCompact (K ×ˢ sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
  have hH (q : (ℝ × E) × E) (hq : q ∈ K ×ˢ sphere (0 : E) 1) :
      ContinuousAt (fun r : Λ × ((ℝ × E) × E) ↦
        fderiv ℝ (fderiv ℝ (f r.1 r.2.1.1)) r.2.1.2 r.2.2) (p₀, q) :=
    (hc q.1 hq.1 q.2).2.2.1
  have h₃ (q : (ℝ × E) × E) (hq : q ∈ K ×ˢ sphere (0 : E) 1) :
      ContinuousAt (fun r : Λ × ((ℝ × E) × E) ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f r.1 r.2.1.1))) r.2.1.2 r.2.2 r.2.2 r.2.2) (p₀, q) :=
    (hc q.1 hq.1 q.2).2.2.2
  -- The slices at `p₀` of the jointly continuous derivatives are continuous.
  obtain ⟨δ, hδ, hpers⟩ := h.exists_pos_forall_hasBirthDeathCriticalPointsOn (f := f p₀) hK
    (fun z hz ↦ ((hc z hz 0).1.comp_of_eq (f := fun y ↦ (p₀, y)) (by fun_prop) rfl)
      |>.continuousWithinAt)
    (fun z hz ↦ ((hc z hz 0).2.1.comp_of_eq (f := fun y ↦ (p₀, y)) (by fun_prop) rfl)
      |>.continuousWithinAt)
    (fun q hq ↦ ((hH q hq).comp_of_eq (f := fun y ↦ (p₀, y)) (by fun_prop) rfl)
      |>.continuousWithinAt)
    (fun q hq ↦ ((h₃ q hq).comp_of_eq (f := fun y ↦ (p₀, y)) (by fun_prop) rfl)
      |>.continuousWithinAt)
  -- Near `p₀`, the four derivatives stay within `δ` of their values at `p₀`, uniformly.
  filter_upwards [(Metric.tendstoUniformlyOn_iff
      (F := fun (p : Λ) (z : ℝ × E) ↦ fderiv ℝ (f p z.1) z.2)).1
      (hK.tendstoUniformlyOn_of_continuousAt fun z hz ↦ (hc z hz 0).1) δ hδ,
    (Metric.tendstoUniformlyOn_iff
      (F := fun (p : Λ) (z : ℝ × E) ↦ fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f p w.1) w.2) z)).1
      (hK.tendstoUniformlyOn_of_continuousAt fun z hz ↦ (hc z hz 0).2.1) δ hδ,
    (Metric.tendstoUniformlyOn_iff (F := fun (p : Λ) (q : (ℝ × E) × E) ↦
      fderiv ℝ (fderiv ℝ (f p q.1.1)) q.1.2 q.2)).1
      (hKS.tendstoUniformlyOn_of_continuousAt hH) δ hδ,
    (Metric.tendstoUniformlyOn_iff (F := fun (p : Λ) (q : (ℝ × E) × E) ↦
      fderiv ℝ (fderiv ℝ (fderiv ℝ (f p q.1.1))) q.1.2 q.2 q.2 q.2)).1
      (hKS.tendstoUniformlyOn_of_continuousAt h₃) δ hδ]
    with p h₁ h₂ hH h₃
  refine hpers (f p) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz u hu ↦ ?_) fun z hz u hu ↦ ?_
  · rw [dist_comm]
    exact (h₁ z hz).le
  · rw [dist_comm]
    exact (h₂ z hz).le
  · rw [dist_comm]
    exact (hH (z, u) ⟨hz, hu⟩).le
  · rw [dist_comm]
    exact (h₃ (z, u) ⟨hz, hu⟩).le

end Parameter

/-! ### Perturbations close in the joint `C³` norm -/

section Joint

variable {f g : ℝ → E → ℝ}

/-- The derivatives entering `HasBirthDeathCriticalPointsOn`, read off a family `f` jointly `C³` at
the points of `K`, are continuous on `K`; the Hessian and the third derivative along a vector `u`
are continuous on `K ×ˢ S` for every set `S` of vectors. -/
private theorem continuousOn_derivatives {K : Set (ℝ × E)}
    (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (uncurry f) z) (S : Set E) :
    ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (f z.1) z.2) K ∧
      ContinuousOn (fun z : ℝ × E ↦ fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) K ∧
      ContinuousOn (fun q : (ℝ × E) × E ↦ fderiv ℝ (fderiv ℝ (f q.1.1)) q.1.2 q.2) (K ×ˢ S) ∧
      ContinuousOn (fun q : (ℝ × E) × E ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f q.1.1))) q.1.2 q.2 q.2 q.2) (K ×ˢ S) := by
  -- Read `f` as a family of families with a constant real parameter, restricted to the parameter
  -- `0`.
  have hc (z : ℝ × E) (hz : z ∈ K) (u : E) :=
    continuousAt_derivatives (f := fun (_ : ℝ) ↦ f) (p := 0)
      ((hf z hz).comp (0, z) contDiffAt_snd) u
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h₁, -, -, -⟩ := hc z hz 0
    exact (h₁.comp_of_eq (by fun_prop) rfl).continuousWithinAt
  · obtain ⟨-, h₂, -, -⟩ := hc z hz 0
    exact (h₂.comp_of_eq (by fun_prop) rfl).continuousWithinAt
  · obtain ⟨-, -, hH, -⟩ := hc q.1 hq.1 q.2
    exact (hH.comp_of_eq (by fun_prop) rfl).continuousWithinAt
  · obtain ⟨-, -, -, h₃⟩ := hc q.1 hq.1 q.2
    exact (h₃.comp_of_eq (by fun_prop) rfl).continuousWithinAt

/-- The differentials of the slices of two families jointly `C³` at `(t, x)` differ at most by
their joint first derivatives. -/
private theorem dist_fderiv_slice_le {t : ℝ} {x : E} (hf : ContDiffAt ℝ 3 (uncurry f) (t, x))
    (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) :
    dist (fderiv ℝ (g t) x) (fderiv ℝ (f t) x) ≤
      ‖iteratedFDeriv ℝ 1 (uncurry g) (t, x) - iteratedFDeriv ℝ 1 (uncurry f) (t, x)‖ := by
  have h₁ : ‖iteratedFDeriv ℝ 1 (g t) x - iteratedFDeriv ℝ 1 (f t) x‖ ≤ _ :=
    hg.norm_iteratedFDeriv_prod_right_sub_le hf 1 (by norm_num)
  rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin1 ℝ E ℝ), map_sub,
    continuousMultilinearCurryFin1_iteratedFDeriv_one,
    continuousMultilinearCurryFin1_iteratedFDeriv_one] at h₁
  rwa [dist_eq_norm]

/-- The derivatives of the parametrized differentials of two families jointly `C²` at `z` differ
at most by their joint second derivatives. -/
private theorem dist_fderiv_fderiv_slice_le {z : ℝ × E} (hf : ContDiffAt ℝ 2 (uncurry f) z)
    (hg : ContDiffAt ℝ 2 (uncurry g) z) :
    dist (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (g w.1) w.2) z)
        (fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z) ≤
      ‖iteratedFDeriv ℝ 2 (uncurry g) z - iteratedFDeriv ℝ 2 (uncurry f) z‖ := by
  refine (dist_eq_norm (E := ℝ × E →L[ℝ] E →L[ℝ] ℝ) _ _).trans_le ?_
  have hf' : fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) z = _ :=
    (hasFDerivAt_fderiv_slice_right hf).fderiv
  have hg' : fderiv ℝ (fun w : ℝ × E ↦ fderiv ℝ (g w.1) w.2) z = _ :=
    (hasFDerivAt_fderiv_slice_right hg).fderiv
  rw [hf', hg', ← ContinuousLinearMap.comp_sub]
  -- Currying identifies the second iterated derivatives with the curried second derivatives.
  have hcurry : ‖fderiv ℝ (fderiv ℝ (uncurry g)) z - fderiv ℝ (fderiv ℝ (uncurry f)) z‖ =
      ‖iteratedFDeriv ℝ 2 (uncurry g) z - iteratedFDeriv ℝ 2 (uncurry f) z‖ := by
    rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two,
      ← continuousMultilinearCurryFin2_iteratedFDeriv_two, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map]
  refine le_trans ?_ hcurry.le
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
  -- Restricting a linear form to directions in `E` does not increase its norm.
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))).trans ?_
  exact ContinuousLinearMap.le_opNorm _ v

/-- Along a unit vector, the Hessians of the slices of two families jointly `C³` at `(t, x)`
differ at most by their joint second derivatives. -/
private theorem dist_fderiv_fderiv_apply_le {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 (uncurry f) (t, x)) (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) {u : E}
    (hu : ‖u‖ = 1) :
    dist (fderiv ℝ (fderiv ℝ (g t)) x u) (fderiv ℝ (fderiv ℝ (f t)) x u) ≤
      ‖iteratedFDeriv ℝ 2 (uncurry g) (t, x) - iteratedFDeriv ℝ 2 (uncurry f) (t, x)‖ := by
  have h₂ : ‖iteratedFDeriv ℝ 2 (g t) x - iteratedFDeriv ℝ 2 (f t) x‖ ≤ _ :=
    hg.norm_iteratedFDeriv_prod_right_sub_le hf 2 (by norm_num)
  rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin2 ℝ E ℝ),
    LinearIsometryEquiv.map_sub, continuousMultilinearCurryFin2_iteratedFDeriv_two,
    continuousMultilinearCurryFin2_iteratedFDeriv_two] at h₂
  rw [dist_eq_norm, ← sub_apply]
  exact ((ContinuousLinearMap.le_opNorm _ u).trans_eq (by rw [hu, mul_one])).trans h₂

/-- Along a unit vector, the third derivatives of the slices of two families jointly `C³` at
`(t, x)` differ at most by their joint third derivatives. -/
private theorem dist_fderiv_fderiv_fderiv_apply_le {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 (uncurry f) (t, x)) (hg : ContDiffAt ℝ 3 (uncurry g) (t, x)) {u : E}
    (hu : ‖u‖ = 1) :
    dist (fderiv ℝ (fderiv ℝ (fderiv ℝ (g t))) x u u u)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x u u u) ≤
      ‖iteratedFDeriv ℝ 3 (uncurry g) (t, x) - iteratedFDeriv ℝ 3 (uncurry f) (t, x)‖ := by
  have e₃ (φ : E → ℝ) : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) x u u u =
      iteratedFDeriv ℝ 3 φ x ![u, u, u] := by
    simp [iteratedFDeriv_three_apply]
  rw [dist_eq_norm, e₃, e₃, ← sub_apply]
  refine ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_).trans
    (hg.norm_iteratedFDeriv_prod_right_sub_le hf 3 (by norm_num))
  simp [hu, Fin.prod_univ_succ]

variable [FiniteDimensional ℝ E]

namespace HasBirthDeathCriticalPointsOn

/-- **Only birth–death degeneracies persist under perturbations small in the joint `C³` norm.**

Let `f` be a one-parameter family of functions on a finite-dimensional real normed space, jointly
`C³` at every point of a compact set `K ⊆ ℝ × E`, with only birth–death degeneracies on `K`. Then
there is `δ > 0` such that every family `g`, jointly `C³` at the points of `K`, whose joint
iterated derivatives of order at most three are within `δ` of those of `f` at every point of `K`,
again has only birth–death degeneracies on `K`. -/
theorem exists_pos_forall_hasBirthDeathCriticalPointsOn_of_norm_iteratedFDeriv_sub_le
    {K : Set (ℝ × E)} (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (uncurry f) z)
    (h : HasBirthDeathCriticalPointsOn f K) :
    ∃ δ > 0, ∀ g : ℝ → E → ℝ, (∀ z ∈ K, ContDiffAt ℝ 3 (uncurry g) z) →
      (∀ z ∈ K, ∀ k ≤ 3,
        ‖iteratedFDeriv ℝ k (uncurry g) z - iteratedFDeriv ℝ k (uncurry f) z‖ ≤ δ) →
      HasBirthDeathCriticalPointsOn g K := by
  obtain ⟨hf₁, hf₂, hfH, hf₃⟩ := continuousOn_derivatives hf (sphere (0 : E) 1)
  obtain ⟨δ, hδ, hpers⟩ :=
    h.exists_pos_forall_hasBirthDeathCriticalPointsOn hK hf₁ hf₂ hfH hf₃
  -- Each of the four derivatives of `g` is within `δ` of that of `f`.
  refine ⟨δ, hδ, fun g hg hgδ ↦ hpers g (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz u hu ↦ ?_)
    fun z hz u hu ↦ ?_⟩
  · exact (dist_fderiv_slice_le (hf z hz) (hg z hz)).trans (hgδ z hz 1 (by norm_num))
  · exact (dist_fderiv_fderiv_slice_le ((hf z hz).of_le (by norm_num))
      ((hg z hz).of_le (by norm_num))).trans (hgδ z hz 2 (by norm_num))
  · exact (dist_fderiv_fderiv_apply_le (hf z hz) (hg z hz) (mem_sphere_zero_iff_norm.1 hu)).trans
      (hgδ z hz 2 (by norm_num))
  · exact (dist_fderiv_fderiv_fderiv_apply_le (hf z hz) (hg z hz)
      (mem_sphere_zero_iff_norm.1 hu)).trans (hgδ z hz 3 le_rfl)

end HasBirthDeathCriticalPointsOn

end Joint

/-! ### Polynomial perturbations -/

section Cubic

variable [FiniteDimensional ℝ E] {f : ℝ → E → ℝ}

/-- **The cubic perturbations multiplied by a function of the parameter and keeping only
birth–death degeneracies form an open set.** Let `f` be a one-parameter family of functions on a
finite-dimensional real normed space, jointly `C³` at every point of a compact set `K ⊆ ℝ × E`,
and `χ` a function of the parameter, `C³` at the parameters of the points of `K`. The coefficients
`p` of the polynomials of degree at most three for which `f t - χ t * cubicPerturbation p` has only
birth–death degeneracies on `K` form an open set. -/
theorem isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation {K : Set (ℝ × E)}
    {χ : ℝ → ℝ} (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (uncurry f) z)
    (hχ : ∀ z ∈ K, ContDiffAt ℝ 3 χ z.1) :
    IsOpen {p : CubicCoefficients E |
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - χ t * cubicPerturbation p y) K} := by
  refine isOpen_iff_mem_nhds.2 fun p₀ hp₀ ↦
    HasBirthDeathCriticalPointsOn.eventually_hasBirthDeathCriticalPointsOn
      (f := fun p t y ↦ f t y - χ t * cubicPerturbation p y) hK (fun z hz ↦ ?_) hp₀
  have hP : ContDiffAt ℝ 3 (fun q : CubicCoefficients E × (ℝ × E) ↦
      cubicPerturbation q.1 q.2.2) (p₀, z) :=
    (contDiff_cubicPerturbation.comp (contDiff_fst.prodMk contDiff_snd.snd)).contDiffAt
  have hχ' : ContDiffAt ℝ 3 (fun q : CubicCoefficients E × (ℝ × E) ↦ χ q.2.1) (p₀, z) :=
    (hχ z hz).comp (p₀, z) contDiffAt_snd.fst
  exact ((hf z hz).comp (p₀, z) contDiffAt_snd).sub (hχ'.mul hP)

/-- **The cubic perturbations keeping only birth–death degeneracies form an open set.** Let `f` be
a one-parameter family of functions on a finite-dimensional real normed space, jointly `C³` at
every point of a compact set `K ⊆ ℝ × E`. The coefficients `p` of the polynomials of degree at
most three for which `f t - cubicPerturbation p` has only birth–death degeneracies on `K` form an
open set. -/
theorem isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation {K : Set (ℝ × E)}
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (uncurry f) z) :
    IsOpen {p : CubicCoefficients E |
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - cubicPerturbation p y) K} := by
  simpa using isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_mul_cubicPerturbation hK hf
    (χ := 1) fun _ _ ↦ contDiffAt_const

/-- **Almost every cubic perturbation leaves only birth–death degeneracies.** Let `f` be a
one-parameter family of functions on a finite-dimensional real normed space, jointly `C⁴` at every
point of a set `W ⊆ ℝ × E`. For a Haar measure `ν` on the coefficients and `ν`-almost every `p`,
the family `f t - cubicPerturbation p` has only birth–death degeneracies on `W`. This combines
`TauCeti.ae_forall_surjective_fderiv_fderiv_sub_cubicPerturbation` and
`TauCeti.ae_forall_fderiv_fderiv_fderiv_sub_cubicPerturbation_apply_ne_zero`. -/
theorem ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation
    [MeasurableSpace (CubicCoefficients E)] [BorelSpace (CubicCoefficients E)]
    (ν : MeasureTheory.Measure (CubicCoefficients E)) [ν.IsAddHaarMeasure] {W : Set (ℝ × E)}
    (hf : ∀ z ∈ W, ContDiffAt ℝ 4 (uncurry f) z) :
    ∀ᵐ p ∂ν, HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - cubicPerturbation p y) W := by
  filter_upwards [ae_forall_surjective_fderiv_fderiv_sub_cubicPerturbation ν
      fun z hz ↦ (hf z hz).of_le (by norm_num),
    ae_forall_fderiv_fderiv_fderiv_sub_cubicPerturbation_apply_ne_zero ν hf]
    with p hs h₃ z hz hz₀
  refine ⟨hs z hz hz₀, fun v hv hv₃ ↦ ?_⟩
  by_contra hv₀
  exact h₃ z hz hz₀ v hv₀ hv hv₃

/-- **The cubic perturbations leaving only birth–death degeneracies form a dense set.** Let `f` be
a one-parameter family of functions on a finite-dimensional real normed space, jointly `C⁴` at
every point of a set `W ⊆ ℝ × E`. The coefficients `p` of the polynomials of degree at most three
for which `f t - cubicPerturbation p` has only birth–death degeneracies on `W` form a dense set:
by `TauCeti.ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation`, their complement is a Haar
null set. -/
theorem dense_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation {W : Set (ℝ × E)}
    (hf : ∀ z ∈ W, ContDiffAt ℝ 4 (uncurry f) z) :
    Dense {p : CubicCoefficients E |
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - cubicPerturbation p y) W} := by
  borelize (CubicCoefficients E)
  exact MeasureTheory.Measure.dense_of_ae
    (ae_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation MeasureTheory.Measure.addHaar hf)

/-- **Generic cubic perturbations leave only birth–death degeneracies.** Let `f` be a jointly `C⁴`
one-parameter family of functions on a finite-dimensional real normed space. For a residual set of
coefficients `p`, the family `f t - cubicPerturbation p` has only birth–death degeneracies on all
of `ℝ × E`: the good coefficients for each closed ball form an open dense set, and countably many
balls exhaust `ℝ × E`. -/
theorem mem_residual_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation
    (hf : ContDiff ℝ 4 (uncurry f)) :
    {p : CubicCoefficients E |
      HasBirthDeathCriticalPointsOn (fun t y ↦ f t y - cubicPerturbation p y) univ} ∈
      residual (CubicCoefficients E) := by
  have hball (n : ℕ) : {p : CubicCoefficients E | HasBirthDeathCriticalPointsOn
      (fun t y ↦ f t y - cubicPerturbation p y) (closedBall 0 n)} ∈ residual _ :=
    residual_of_dense_open (isOpen_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation
      (isCompact_closedBall 0 n) fun z _ ↦ (hf.of_le (by norm_num)).contDiffAt)
      (dense_setOf_hasBirthDeathCriticalPointsOn_sub_cubicPerturbation fun z _ ↦ hf.contDiffAt)
  refine Filter.mem_of_superset (countable_iInter_mem.2 hball) fun p hp z _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (dist z 0)
  exact mem_iInter.1 hp n (mem_closedBall.2 hn)

end Cubic

end TauCeti
