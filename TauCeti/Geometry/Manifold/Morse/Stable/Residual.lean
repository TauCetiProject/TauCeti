/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.ConnectingMap
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import Mathlib.Topology.GDelta.Basic
import TauCeti.Geometry.Manifold.Morse.Exhaustion
import TauCeti.Geometry.Manifold.Morse.Stable.Density
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.Riemannian.Gradient.OpenCondition

/-!
# Generic metrics are Morse–Smale

Let `f` be a Morse function on a compact boundaryless manifold `M`, and `g₀` a smooth Riemannian
metric whose negative gradient field is a pseudo-gradient adapted to `f`: it is linear in a Morse
chart near each critical point, as when `g₀` is Euclidean in Morse charts there. Let `S` be a closed
set which is a neighbourhood of every critical point. This file proves that for a generic smooth
metric `g` equal to `g₀` on `S`, the negative gradient field `-grad_g f` satisfies the Morse–Smale
condition: these metrics form a residual set in `Bundle.ContMDiffRiemannianMetric.fixedOn g₀ S`,
with the `C^∞` topology (`TauCeti.IsMorse.mem_residual_setOf_isMorseSmale_fixedOn`). The set `S`
must not meet a finite set of regular levels separating the critical values, so that the metric can
be changed near these levels. This holds for all sufficiently small `S`
(`TauCeti.IsMorse.exists_isOpen_forall_mem_residual_setOf_isMorseSmale_fixedOn`). Since
`fixedOn g₀ S` is a Baire space (`Bundle.ContMDiffRiemannianMetric.baireSpace_fixedOn`), countably
many further generic conditions can be imposed on `g` at the same time.

## The proof

Density is `TauCeti.IsMorse.dense_setOf_isMorseSmale_fixedOn`. It remains to see that the
Morse–Smale metrics form a `Gδ` set (`TauCeti.IsMorse.isGδ_setOf_isMorseSmale_fixedOn`), which needs
no hypothesis on the levels.

All metrics in `fixedOn g₀ S` have the same negative gradient on `S`, so it is linear in the same
Morse charts, one for each of the finitely many critical points. For two critical points `a` and `b`
and a time `n : ℕ`, consider the condition that the connecting map of the two charts at time `n` has
surjective derivative at its zeros in fixed closed discs
(`TauCeti.MorseChart.IsTransverseConnectingMap`). The metrics satisfying it form an open set, even
for the topology of `C¹` convergence of metrics
(`TauCeti.MorseChart.isOpen_setOf_isTransverseConnectingMap_neg_mgradient`), and the Morse–Smale
condition is the conjunction of these countably many conditions
(`TauCeti.IsAdaptedPseudoGradient.forall_isTransverseConnectingMap_iff`).

## Main results

* `TauCeti.MorseChart.isOpen_setOf_isTransverseConnectingMap_neg_mgradient`: transversality of the
  connecting map at a given time is an open condition on the metric.
* `TauCeti.IsMorse.isGδ_setOf_isMorseSmale_fixedOn`: among the metrics equal to `g₀` near the
  critical points, the Morse–Smale ones form a `Gδ` set.
* `TauCeti.IsMorse.mem_residual_setOf_isMorseSmale_fixedOn`: they form a residual set.
* `TauCeti.IsMorse.exists_isOpen_forall_mem_residual_setOf_isMorseSmale_fixedOn`: this holds for all
  sufficiently small closed neighbourhoods `S` of the critical points.

## References

* S. Smale, *On gradient dynamical systems*, Annals of Mathematics **74** (1961), 199–206.
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.2.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 3, for
  the residual set as a countable intersection of open conditions on compact pieces of the
  invariant manifolds.
-/

public section

open Bundle Bundle.ContMDiffRiemannianMetric Set Topology
open scoped ContDiff Manifold TauCeti.MetricCInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {f : M → ℝ}

namespace TauCeti

/-- **Transversality of the connecting map is an open condition on the metric.** Let `f` be a `C²`
function on a compact manifold. The smooth metrics `g` for which the connecting map of `-grad_g f`
between two fixed Morse charts satisfies the transversality condition at a given time form an open
set in the chart `C^k` topology, for every `k ≥ 1`. -/
theorem MorseChart.isOpen_setOf_isTransverseConnectingMap_neg_mgradient [FiniteDimensional ℝ E]
    [CompactSpace M] [T2Space M] {k : ℕ∞} (hk : 1 ≤ k) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {f₀ f₁ : M → ℝ} {a b : M} (φ : MorseChart E f₀ a) (ψ : MorseChart E f₁ b) (t : ℝ) {ρ σ : ℝ}
    (hρ : ∀ z, ‖z‖ ≤ ρ → φ.coord.symm z ∈ φ.toChart.target)
    (hσ : ∀ z, ‖z‖ ≤ σ → ψ.coord.symm z ∈ ψ.toChart.target) :
    IsOpen[chartCkTopology k]
      {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) |
        letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
        φ.IsTransverseConnectingMap ψ (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y) t ρ σ} := by
  simpa only [← Manifold.mgradient_neg] using isOpen_setOf_mgradient_of_forall_isOpen hk
    (f := -f) hf.neg (P := fun Y ↦ φ.IsTransverseConnectingMap ψ Y t ρ σ)
    fun v hv ↦ φ.isOpen_setOf_isTransverseConnectingMap ψ hv t hρ hσ

variable [FiniteDimensional ℝ E]
  {g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- If the negative gradient of `f` for `g₀` is adapted to `f` and `S` is a neighbourhood of the
critical point `x`, there is one Morse chart at `x` in which the negative gradient is linear for
every metric equal to `g₀` on `S`. -/
theorem exists_morseChart_forall_mem_fixedOn
    (hg₀ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    {S : Set M} {x : M} (hS : S ∈ 𝓝 x) (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    ∃ φ : MorseChart E f x, ∀ g ∈ fixedOn g₀ S,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ y ∈ φ.toChart.source,
        φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (-Manifold.mgradient 𝓘(ℝ, E) f y)) =
          fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i) := by
  obtain ⟨X₀, hX₀, hinner⟩ : ∃ X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x,
      IsAdaptedPseudoGradient f X₀ ∧
        ∀ y w, g₀.inner y (X₀ y) w = -mvfderiv 𝓘(ℝ, E) f y w :=
    ⟨_, hg₀, inner_neg_mgradient_apply g₀ f⟩
  obtain ⟨φ, hφ⟩ := hX₀.exists_morseChart x hx
  refine ⟨φ.restr isOpen_interior (mem_interior_iff_mem_nhds.2 hS), fun g hg ↦ ?_⟩
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  refine φ.coord_mfderiv_restr hφ isOpen_interior _ fun y hy ↦ ?_
  exact g.neg_mgradient_eq_of_inner_eq_neg_mvfderiv fun w ↦ by
    rw [mem_fixedOn.1 hg y (interior_subset hy), hinner]

variable [CompactSpace M] [T2Space M]

/-- **The Morse–Smale metrics form a `Gδ` set.** Let `f` be a Morse function on a compact manifold,
`g₀` a smooth metric whose negative gradient field is adapted to `f`, and `S` a neighbourhood of
every critical point. Among the smooth metrics equal to `g₀` on `S`, those whose negative gradient
field is a Morse–Smale pseudo-gradient adapted to `f` form a `Gδ` set for the `C^∞` topology. -/
theorem IsMorse.isGδ_setOf_isMorseSmale_fixedOn (hf : IsMorse 𝓘(ℝ, E) f)
    (hg₀ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    {S : Set M} (hS : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → S ∈ 𝓝 x) :
    IsGδ {g : fixedOn g₀ S |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.val.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale} := by
  let Z := {x // mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}
  have : Finite Z := hf.finite_setOf_mfderiv_eq_zero
  -- Choose a chart at each critical point, and a radius `ρ` for which the local criterion applies.
  choose φ hφ using fun x : Z ↦
    exists_morseChart_forall_mem_fixedOn hg₀ (hS x x.property) x.property
  choose r hr hrT using fun x ↦ (φ x).exists_pos_forall_norm_lt_mem_target
  let N : ℝ := 4 * (Module.finrank ℝ E + 1)
  have hN : 1 < N := by linarith [(Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  have hrN (x : Z) : 0 < r x / N := div_pos (hr x) (one_pos.trans hN)
  let ρ (x : Z) : ℝ := r x / N / 2
  have hρT (x : Z) (z) (hz : ‖z‖ ≤ ρ x) : (φ x).coord.symm z ∈ (φ x).toChart.target :=
    hrT x z (hz.trans_lt ((half_lt_self (hrN x)).trans (div_lt_self (hr x) hN)))
  convert IsGδ.iInter_of_isOpen fun p : Z × Z × ℕ ↦
    ((φ p.1).isOpen_setOf_isTransverseConnectingMap_neg_mgradient le_top
      (hf.contMDiff.of_le (by simp)) (φ p.2.1) p.2.2 (hρT p.1) (hρT p.2.1)).preimage
        (continuous_subtypeVal (p := (· ∈ fixedOn g₀ S))) using 1
  ext g
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.val.toRiemannianMetric⟩
  have hX := isAdaptedPseudoGradient_neg_mgradient_of_mem_fixedOn hf.contMDiff hS hg₀ g.property
  have hiff (x y : Z) := hX.forall_isTransverseConnectingMap_iff (φ x) (φ y) (hφ y g g.property)
    (hrT y) (hφ x g g.property) (hrT x) hf (half_pos (hrN x)) (half_lt_self (hrN x))
    (half_pos (hrN y)) (half_lt_self (hrN y))
  simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Prod.forall]
  exact ⟨fun ⟨_, h⟩ x y ↦ (hiff x y).2 fun _ hz ↦ h.span_mtangentConeAt_sup_eq_top hz,
    fun h ↦ ⟨hX, .of_forall fun x y z hx hy hz ↦
      (hiff ⟨x, hx⟩ ⟨y, hy⟩).1 (h ⟨x, hx⟩ ⟨y, hy⟩) z hz⟩⟩

/-- **Generic metrics fixed near the critical points are Morse–Smale.** Let `f` be a Morse function
on a compact manifold, and `C` a finite set of regular values of `f` separating any two different
critical values. Let `S` be a closed set which is a neighbourhood of every critical point and does
not meet the levels in `C`, and let `g₀` be a smooth metric whose negative gradient field is adapted
to `f`. Among the smooth metrics equal to `g₀` on `S`, those whose negative gradient field is a
Morse–Smale pseudo-gradient adapted to `f` form a residual set for the `C^∞` topology. -/
theorem IsMorse.mem_residual_setOf_isMorseSmale_fixedOn (hf : IsMorse 𝓘(ℝ, E) f)
    (hg₀ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g₀.toRiemannianMetric⟩
      IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y)
    {C : Set ℝ} (hC : C.Finite) (hreg : ∀ c ∈ C, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c)
    (hsep : ∀ a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 → f b < f a →
      (C ∩ Ioo (f b) (f a)).Nonempty) {S : Set M} (hSc : IsClosed S)
    (hS : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → S ∈ 𝓝 x) (hSC : ∀ x ∈ S, f x ∉ C) :
    {g : fixedOn g₀ S |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.val.toRiemannianMetric⟩
      ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
        h.IsMorseSmale} ∈ residual (fixedOn g₀ S) :=
  residual_of_dense_Gδ (hf.isGδ_setOf_isMorseSmale_fixedOn hg₀ hS)
    (hf.dense_setOf_isMorseSmale_fixedOn hg₀ hC hreg hsep hSc hS hSC)

/-- **Generic metrics fixed on small neighbourhoods of the critical points are Morse–Smale.** A
Morse function `f` on a compact manifold has an open neighbourhood `U` of its critical points with
the following property. Let `S ⊆ U` be a closed neighbourhood of every critical point, for instance
a union of small closed balls in Morse charts, and let `g₀` be a smooth metric whose negative
gradient field is adapted to `f`. Among the smooth metrics equal to `g₀` on `S`, those whose
negative gradient field is a Morse–Smale pseudo-gradient adapted to `f` form a residual set for the
`C^∞` topology. -/
theorem IsMorse.exists_isOpen_forall_mem_residual_setOf_isMorseSmale_fixedOn
    (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ U : Set M, IsOpen U ∧ (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → x ∈ U) ∧
      ∀ (g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)),
        (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g₀.toRiemannianMetric⟩
         IsAdaptedPseudoGradient f fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y) →
        ∀ S ⊆ U, IsClosed S → (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → S ∈ 𝓝 x) →
          {g : fixedOn g₀ S |
            letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
              ⟨g.val.toRiemannianMetric⟩
            ∃ h : IsAdaptedPseudoGradient f (fun y ↦ -Manifold.mgradient 𝓘(ℝ, E) f y),
              h.IsMorseSmale} ∈ residual (fixedOn g₀ S) := by
  obtain ⟨C, hC, hreg, hsep⟩ := hf.exists_finite_isRegularValue_inter_Ioo_nonempty
  exact ⟨(f ⁻¹' C)ᶜ, (hC.isClosed.preimage hf.contMDiff.continuous).isOpen_compl,
    fun x hx hxC ↦ (hreg _ hxC).mfderiv_ne_zero rfl hx,
    fun _ hg₀ _ hSU hSc hS ↦ hf.mem_residual_setOf_isMorseSmale_fixedOn hg₀ hC hreg hsep hSc hS hSU⟩

end TauCeti
