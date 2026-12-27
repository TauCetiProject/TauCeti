/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Energy
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.Morse.CWModel.RegularSublevel
import TauCeti.Geometry.Manifold.Morse.Generic.PartialSmooth
import TauCeti.Geometry.Manifold.Sard.Countable

/-!
# Morse functions on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold and `r > 0` a radius whose tangent balls are normal
domains. The closed broken geodesics with `n + 1` breaks and energy below `a` are recorded by the
energy carrier `{E < a}` in the closed manifold `Mⁿ⁺¹`, where
`E(q) = ½ ∑ᵢ dist(q i, q (i - 1))² / τ i` is the cyclic discrete energy
(`TauCeti.cyclicDiscreteEnergy`). These carriers are the finite-dimensional approximations on which
the Morse homology of the free loop space is computed. The energy `E` is smooth on the carriers with
`2 a τᵢ ≤ r²`, but in general not on all of `Mⁿ⁺¹`, and it is not Morse when `M` is nonempty of
positive dimension: its minimum set is the diagonal copy of `M` formed by the constant loops.

This file replaces `E` by Morse functions on the closed manifold `Mⁿ⁺¹` with the same carriers. If
`a` is a regular value of `E` below the cut-off, there is a Morse function `f` on `Mⁿ⁺¹`, as close
to `E` on `{E ≤ a}` as desired, with `{f < a} = {E < a}` and `{f ≤ a} = {E ≤ a}`
(`TauCeti.Manifold.exists_isMorse_sublevel_eq_cyclicDiscreteEnergy`). So the Morse complexes of
strict sublevels of functions on closed manifolds apply to the energy carriers, with no manifold
with boundary. In particular the closed carrier `{E ≤ a}` has the homotopy type of a finite CW
complex
(`TauCeti.Manifold.finiteCWType_setOf_cyclicDiscreteEnergy_le`).

The approximations are used together, along the maps `ιⁿ : (q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)` that
repeat the base vertex. With all steps equal to `1` these maps are defined on the whole of `Mⁿ⁺¹`
and preserve the energy. By Sard's theorem the energies on all the `Mⁿ⁺¹` have a common regular
value `t` in every interval below `r² / 2`, and for it there are Morse functions `fₙ` on `Mⁿ⁺¹` with
`{fₙ < t} = {E < t}`, so that `ιⁿ` maps `{fₙ < t}` into `{fₙ₊₁ < t}`
(`TauCeti.Manifold.exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one`).

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {n : ℕ} {r : ℝ}

/-- **Morse functions with the energy carriers as sublevels.** Let `M` be a closed Riemannian
manifold whose tangent balls of radius `r` are normal domains, let the steps `τ` be positive with
`2 c τᵢ ≤ r²`, and let `a < c` be a regular value of the cyclic discrete energy `E`. For every
`δ > 0` there is a Morse function `f` on the closed manifold `Mⁿ⁺¹`, within `δ` of `E` on
`{E ≤ a}`, for which `a` is a regular value, whose strict sublevel `{f < a}` is the energy carrier
`{E < a}` and whose closed sublevel `{f ≤ a}` is `{E ≤ a}`. -/
theorem exists_isMorse_sublevel_eq_cyclicDiscreteEnergy
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {τ : Fin (n + 1) → ℝ} (hτ : ∀ i, 0 < τ i)
    {a c : ℝ} (hc : ∀ i, 2 * c * τ i ≤ r ^ 2) (hac : a < c)
    (ha : IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
      (cyclicDiscreteEnergy (X := M) τ) a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (Fin (n + 1) → M) → ℝ,
      IsMorse (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) f ∧
      IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) f a ∧
      {q | f q < a} = cyclicDiscreteEnergyStrictSublevel τ a ∧
      {q | f q ≤ a} = {q | cyclicDiscreteEnergy τ q ≤ a} ∧
      ∀ q, cyclicDiscreteEnergy τ q ≤ a → |f q - cyclicDiscreteEnergy τ q| < δ := by
  obtain ⟨f, hf, hfδ, hfa⟩ := exists_isMorse_sublevel_eq_of_contMDiffOn
    (continuous_cyclicDiscreteEnergy τ)
    (cyclicDiscreteEnergyStrictSublevel_def (X := M) τ c ▸
      contMDiffOn_cyclicDiscreteEnergy_strictSublevel hr hτ hc) hac hδ {a} (by simp) (by simpa)
  obtain ⟨hreg, hle, hlt⟩ := hfa a (by simp)
  exact ⟨f, hf, hreg, hlt.trans (cyclicDiscreteEnergyStrictSublevel_def τ a).symm, hle, hfδ⟩

/-- **The energy carriers have finite CW type.** On a closed Riemannian manifold whose tangent balls
of radius `r` are normal domains, let the steps `τ` be positive with `2 c τᵢ ≤ r²`. For every
regular value `a < c` of the cyclic discrete energy `E`, the space `{E ≤ a}` of closed broken
geodesics has the homotopy type of a finite CW complex. -/
theorem finiteCWType_setOf_cyclicDiscreteEnergy_le
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {τ : Fin (n + 1) → ℝ} (hτ : ∀ i, 0 < τ i)
    {a c : ℝ} (hc : ∀ i, 2 * c * τ i ≤ r ^ 2) (hac : a < c)
    (ha : IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
      (cyclicDiscreteEnergy (X := M) τ) a) :
    FiniteCWType {q : Fin (n + 1) → M | cyclicDiscreteEnergy τ q ≤ a} :=
  .of_regularSublevel_of_contMDiffOn (continuous_cyclicDiscreteEnergy τ)
    (cyclicDiscreteEnergyStrictSublevel_def (X := M) τ c ▸
      contMDiffOn_cyclicDiscreteEnergy_strictSublevel hr hτ hc) hac ha

/-- **Compatible Morse functions on all finite approximations of the free loop space.** Let `M` be a
closed Riemannian manifold whose tangent balls of radius `r` are normal domains, and give every edge
of a closed broken geodesic the step `1`, so that `E(q) = ½ ∑ᵢ dist(q i, q (i - 1))²`. Every
interval `(a, b)` with `2 b ≤ r²` contains a common regular value `t` of the energies on all the
closed manifolds `Mⁿ⁺¹`, and there are Morse functions `f n` on `Mⁿ⁺¹`, within `δ` of `E` on
`{E ≤ t}` and with regular value `t`, whose strict and closed sublevels at `t` are those of `E`. The
map `(q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)` sends `{f n < t}` into `{f (n + 1) < t}`. -/
theorem exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one
    (hr : ∀ x : M, IsNormalDomain I M x (ball 0 r)) {a b : ℝ} (hab : a < b) (hb : 2 * b ≤ r ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo a b, ∃ f : ∀ n, (Fin (n + 1) → M) → ℝ, ∀ n,
      IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ)
        (cyclicDiscreteEnergy (X := M) (1 : Fin (n + 1) → ℝ)) t ∧
      IsMorse (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (f n) ∧
      IsRegularValue (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) 𝓘(ℝ) (f n) t ∧
      {q | f n q < t} = cyclicDiscreteEnergyStrictSublevel 1 t ∧
      {q | f n q ≤ t} = {q | cyclicDiscreteEnergy 1 q ≤ t} ∧
      (∀ q, cyclicDiscreteEnergy 1 q ≤ t → |f n q - cyclicDiscreteEnergy 1 q| < δ) ∧
      MapsTo (fun q ↦ (Fin.cons (q 0) q : Fin (n + 2) → M)) {q | f n q < t}
        {q | f (n + 1) q < t} := by
  have hb' (n : ℕ) (i : Fin (n + 1)) : 2 * b * (1 : Fin (n + 1) → ℝ) i ≤ r ^ 2 := by simpa
  obtain ⟨t, ht, hreg⟩ := exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn
    (I := fun n : ℕ ↦ ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
    (fun n ↦ continuous_cyclicDiscreteEnergy (X := M) (1 : Fin (n + 1) → ℝ))
    (fun n ↦ cyclicDiscreteEnergyStrictSublevel_def (X := M) (1 : Fin (n + 1) → ℝ) b ▸
      contMDiffOn_cyclicDiscreteEnergy_strictSublevel hr (fun _ ↦ one_pos) (hb' n))
    hab
  choose f hf hft hlt hle hfδ using fun n ↦
    exists_isMorse_sublevel_eq_cyclicDiscreteEnergy hr (τ := 1) (fun _ ↦ one_pos) (hb' n) ht.2
      (hreg n) hδ
  refine ⟨t, ht, f, fun n ↦ ⟨hreg n, hf n, hft n, hlt n, hle n, hfδ n, ?_⟩⟩
  rw [hlt n, hlt (n + 1)]
  intro q hq
  simpa using hq

end TauCeti.Manifold
