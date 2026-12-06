/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient
public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Restrict
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Sublevel and band Morse complexes with coefficients in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, `𝔬` orientations of the unstable manifolds and `L` a local coefficient system of
`R`-modules on `M`. Suppose that the Morse boundary with coefficients in `L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) squares to zero, so that it is the
differential of the Morse complex with coefficients in `L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`). This file filters that complex by
critical values, as `TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.Basic` does for scalar
boundary coefficients.

* **The boundary lowers the critical value.** A trajectory from `p` to `q` has `f q < f p`, so the
  component `L(p) → L(q)` of the twisted boundary vanishes as soon as `f p ≤ f q`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap_eq_zero_of_value_le`). This needs no
  Morse–Smale hypothesis.
* **Chains with values in a set.** For a set `s` of real numbers, the chains with values in `s`
  (`TauCeti.twistedMorseChainsOn`) are the families vanishing at the critical points whose value
  lies outside `s`, and `TauCeti.twistedMorseRestrict` projects onto them. The boundary with values
  in `s` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryOn`) is the twisted boundary followed
  by this projection. For an order-connected `s` it squares to zero on the chains with values in
  `s`, because a composite `p → q → r` of nonzero components has `f r < f q < f p`. So the chains
  with values in `s`, graded by Morse index (`TauCeti.twistedMorseGradingOn`), form the **Morse
  complex with values in `s`** (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexOn`), in the
  cohomological grading `C^{-n} = C_n` of `twistedMorseComplex`. For `s = univ` it is the whole
  Morse complex with coefficients in `L`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexOnUnivIso`).
* **Inclusions and restrictions.** The chains with values in a lower part of `t` form a subcomplex
  of those with values in `t` (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexOnInclusion`),
  and projecting onto an upper part of `t` is a chain map
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexOnRestriction`).
* **Sublevels and bands.** For `a ≤ b`, the sequence `0 → C(Iic a) → C(Iic b) → C(Ioc a b) → 0` of
  the sublevel of `a`, the sublevel of `b` and the band between them is short exact
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBandSequence_shortExact`). When all critical
  values in a set agree, its Morse complex has zero differential
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseComplexOn_d_eq_zero`).

When `a` and `b` are regular values, the band complex has the generators and trajectories of the
relative Morse complex of the pair `({f ≤ b}, {f ≤ a})` with coefficients in `L`, whose
trajectories leave through the lower boundary `{f = a}`. Comparing it with relative singular
homology with local coefficients is not part of this file.

The projection onto the chains with values in `s` is the projection
`TauCeti.BottChainData.restrictProj` onto a set of components, for the critical points with value
in `s`, with classical decidability.

## Main declarations

In the namespace `TauCeti`:

* `twistedMorseChainsOn`, `twistedMorseRestrict`: the chains with values in a set, and the
  projection onto them.
* `twistedMorseGradingOn`: their grading by Morse index.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedMorseBoundaryMap_eq_zero_of_value_le`: the twisted boundary lowers the critical value.
* `twistedMorseBoundaryOn`: the twisted boundary with values in a set.
* `twistedMorseComplexOn`: the Morse complex with coefficients in `L` and values in a set.
* `twistedMorseComplexOnUnivIso`: with all values, it is `twistedMorseComplex`.
* `twistedMorseComplexOnInclusion`, `twistedMorseComplexOnRestriction`: the chain maps for a lower
  and for an upper part.
* `twistedMorseBandSequence`, `twistedMorseBandSequence_shortExact`: the short exact sequence of a
  sublevel, a larger sublevel and the band between them.
* `twistedMorseComplexOn_d_eq_zero`: with a single critical value, the differential vanishes.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtration of the Morse complex by critical values).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

/-! ### Chains with values in a set -/

section Chains

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

variable {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

variable (f L) in
/-- **The chains with values in `s`**: the families `c` with `c p ∈ L(p)` that vanish at every
critical point `p` whose critical value lies outside `s`. -/
def twistedMorseChainsOn (s : Set ℝ) :
    Submodule R ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  Submodule.pi {p | f p ∉ s} fun _ ↦ ⊥

@[simp]
theorem mem_twistedMorseChainsOn_iff {s : Set ℝ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    c ∈ twistedMorseChainsOn f L s ↔ ∀ p : criticalPoints 𝓘(ℝ, E) f, f p ∉ s → c p = 0 := by
  simp [twistedMorseChainsOn, Submodule.mem_pi]

/-- The chains with values in `s` are chains with values in any larger set. -/
theorem twistedMorseChainsOn_mono {s t : Set ℝ} (hst : s ⊆ t) :
    twistedMorseChainsOn (E := E) f L s ≤ twistedMorseChainsOn f L t :=
  fun _ hc ↦ mem_twistedMorseChainsOn_iff.2 fun p hp ↦
    mem_twistedMorseChainsOn_iff.1 hc p fun hs ↦ hp (hst hs)

/-- Every chain has values in `univ`. -/
@[simp]
theorem twistedMorseChainsOn_univ : twistedMorseChainsOn (E := E) f L univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_twistedMorseChainsOn_iff.2 fun _ hp ↦ (hp (mem_univ _)).elim

variable (f L) in
/-- **The projection onto the chains with values in `s`**, which keeps the value of a chain at the
critical points with value in `s` and replaces the others by zero. -/
def twistedMorseRestrict (s : Set ℝ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  letI := Classical.decPred fun p : criticalPoints 𝓘(ℝ, E) f ↦ f p ∈ s
  BottChainData.restrictProj R fun p : criticalPoints 𝓘(ℝ, E) f ↦ f p ∈ s

@[simp]
theorem twistedMorseRestrict_apply_of_mem {s : Set ℝ}
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : f p ∈ s) : twistedMorseRestrict f L s c p = c p := by
  simp [twistedMorseRestrict, hp]

@[simp]
theorem twistedMorseRestrict_apply_of_notMem {s : Set ℝ}
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : f p ∉ s) : twistedMorseRestrict f L s c p = 0 := by
  simp [twistedMorseRestrict, hp]

/-- The projection onto the chains with values in `s` lands in them. -/
theorem twistedMorseRestrict_mem_twistedMorseChainsOn (s : Set ℝ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    twistedMorseRestrict f L s c ∈ twistedMorseChainsOn f L s :=
  mem_twistedMorseChainsOn_iff.2 fun _ hp ↦ twistedMorseRestrict_apply_of_notMem c hp

/-- A chain has values in `s` exactly when the projection onto the chains with values in `s` fixes
it. -/
theorem twistedMorseRestrict_eq_self_iff {s : Set ℝ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    twistedMorseRestrict f L s c = c ↔ c ∈ twistedMorseChainsOn f L s := by
  refine ⟨fun h ↦ h ▸ twistedMorseRestrict_mem_twistedMorseChainsOn s c, fun hc ↦ funext fun p ↦ ?_⟩
  by_cases hp : f p ∈ s
  · exact twistedMorseRestrict_apply_of_mem c hp
  · rw [twistedMorseRestrict_apply_of_notMem c hp, mem_twistedMorseChainsOn_iff.1 hc p hp]

/-- Projecting onto the chains with values in `univ` is the identity. -/
@[simp]
theorem twistedMorseRestrict_univ : twistedMorseRestrict (E := E) f L univ = LinearMap.id :=
  LinearMap.ext fun c ↦ twistedMorseRestrict_eq_self_iff.2 (by simp)

/-- The projection onto the chains with values in `s` preserves the Morse-index grading. -/
theorem twistedMorseRestrict_mem_twistedMorseGrading (s : Set ℝ) {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n) :
    twistedMorseRestrict f L s c ∈ twistedMorseGrading f L n := by
  rw [mem_twistedMorseGrading_iff] at hc ⊢
  intro p hp
  by_cases hps : f p ∈ s
  · rw [twistedMorseRestrict_apply_of_mem c hps, hc p hp]
  · exact twistedMorseRestrict_apply_of_notMem c hps

variable (f L) in
/-- **The Morse-index grading of the chains with values in `s`.** In cohomological degree `n`, the
chains with values in `s` supported on the critical points of Morse index `-n`. -/
def twistedMorseGradingOn (s : Set ℝ) (n : ℤ) :
    Submodule R ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  twistedMorseGrading f L n ⊓ twistedMorseChainsOn f L s

theorem mem_twistedMorseGradingOn_iff {s : Set ℝ} {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))} :
    c ∈ twistedMorseGradingOn f L s n ↔
      c ∈ twistedMorseGrading f L n ∧ c ∈ twistedMorseChainsOn f L s :=
  Submodule.mem_inf

/-- With all values, the grading of the chains with values in `s` is the Morse-index grading. -/
@[simp]
theorem twistedMorseGradingOn_univ :
    twistedMorseGradingOn (E := E) f L univ = twistedMorseGrading f L := by
  funext n
  simp [twistedMorseGradingOn]

/-- The projection onto the chains with values in `s` sends the chains of degree `n` to the chains
of degree `n` with values in `s`. -/
theorem twistedMorseRestrict_mem_twistedMorseGradingOn (s : Set ℝ) {n : ℤ}
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseGrading f L n) :
    twistedMorseRestrict f L s c ∈ twistedMorseGradingOn f L s n :=
  mem_twistedMorseGradingOn_iff.2 ⟨twistedMorseRestrict_mem_twistedMorseGrading s hc,
    twistedMorseRestrict_mem_twistedMorseChainsOn s c⟩

end Chains

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

/-! ### The twisted boundary lowers the critical value -/

/-- **A nonzero component of the twisted boundary lowers the critical value**: a trajectory from
`p` to `q` has `f q < f p`. -/
theorem value_lt_of_twistedMorseBoundaryMap_ne_zero {p q : criticalPoints 𝓘(ℝ, E) f}
    (h : hX.twistedMorseBoundaryMap 𝔬 L p q ≠ 0) : f q < f p := by
  by_contra hle
  refine h ?_
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · rw [twistedMorseBoundaryMap_of_morseIndex_eq_add_one hpq]
    refine finsum_eq_zero_of_forall_eq_zero fun y ↦ (hle ?_).elim
    refine hX.value_lt_of_mem_morseTrajectorySlice (fun he ↦ ?_) y.property
    obtain rfl : p = q := Subtype.ext he
    omega
  · exact twistedMorseBoundaryMap_of_not_morseIndex_eq_add_one hpq

/-- **The component of the twisted boundary from `p` to `q` vanishes unless the critical value
drops.** -/
theorem twistedMorseBoundaryMap_eq_zero_of_value_le {p q : criticalPoints 𝓘(ℝ, E) f}
    (hpq : f p ≤ f q) : hX.twistedMorseBoundaryMap 𝔬 L p q = 0 := by
  by_contra hne
  exact (value_lt_of_twistedMorseBoundaryMap_ne_zero hne).not_ge hpq

variable (hf : IsMorse 𝓘(ℝ, E) f)

/-- The `q`-component of the twisted boundary of a chain only depends on its values at the
critical points above `q`: two chains whose values differ only at critical points with value at
most `f q` have the same `q`-component of their boundaries. -/
theorem twistedMorseBoundary_apply_eq_of_forall
    {c d : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    {q : criticalPoints 𝓘(ℝ, E) f} (h : ∀ p, c p ≠ d p → f p ≤ f q) :
    hX.twistedMorseBoundary 𝔬 L hf c q = hX.twistedMorseBoundary 𝔬 L hf d q := by
  rw [twistedMorseBoundary_apply, twistedMorseBoundary_apply]
  refine finsum_congr fun p ↦ ?_
  by_cases hcd : c p = d p
  · rw [hcd]
  · rw [twistedMorseBoundaryMap_eq_zero_of_value_le (h p hcd), LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- The `q`-component of the twisted boundary of a chain vanishing at every critical point above
`q` is zero. -/
theorem twistedMorseBoundary_apply_eq_zero_of_forall
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    {q : criticalPoints 𝓘(ℝ, E) f} (h : ∀ p, c p ≠ 0 → f p ≤ f q) :
    hX.twistedMorseBoundary 𝔬 L hf c q = 0 := by
  rw [twistedMorseBoundary_apply_eq_of_forall hf (d := 0) h, map_zero, Pi.zero_apply]

/-! ### The twisted boundary with values in a set -/

variable (hX 𝔬 L) in
/-- **The twisted boundary with values in `s`**: the Morse boundary with coefficients in `L`
followed by the projection onto the chains with values in `s`. -/
def twistedMorseBoundaryOn (s : Set ℝ) :
    ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :=
  twistedMorseRestrict f L s ∘ₗ hX.twistedMorseBoundary 𝔬 L hf

theorem twistedMorseBoundaryOn_apply (s : Set ℝ)
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) :
    hX.twistedMorseBoundaryOn 𝔬 L hf s c =
      twistedMorseRestrict f L s (hX.twistedMorseBoundary 𝔬 L hf c) :=
  (rfl)

/-- At a critical point with value in `s`, the twisted boundary with values in `s` is the twisted
boundary. -/
theorem twistedMorseBoundaryOn_apply_of_mem {s : Set ℝ}
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : f q ∈ s) :
    hX.twistedMorseBoundaryOn 𝔬 L hf s c q = hX.twistedMorseBoundary 𝔬 L hf c q :=
  twistedMorseRestrict_apply_of_mem _ hq

/-- At a critical point with value outside `s`, the twisted boundary with values in `s` vanishes. -/
@[simp]
theorem twistedMorseBoundaryOn_apply_of_notMem {s : Set ℝ}
    (c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : f q ∉ s) :
    hX.twistedMorseBoundaryOn 𝔬 L hf s c q = 0 :=
  twistedMorseRestrict_apply_of_notMem _ hq

/-- With all values, the twisted boundary with values in `s` is the twisted boundary. -/
@[simp]
theorem twistedMorseBoundaryOn_univ :
    hX.twistedMorseBoundaryOn 𝔬 L hf univ = hX.twistedMorseBoundary 𝔬 L hf := by
  rw [twistedMorseBoundaryOn, twistedMorseRestrict_univ, LinearMap.id_comp]

/-- **The twisted boundary with values in `s` has degree one** on the chains with values in `s`,
in the cohomological grading. -/
theorem isHomogeneous_twistedMorseBoundaryOn (s : Set ℝ) :
    LinearMap.IsHomogeneous (hX.twistedMorseBoundaryOn 𝔬 L hf s) (twistedMorseGradingOn f L s)
      (twistedMorseGradingOn f L s) 1 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hc ↦ twistedMorseRestrict_mem_twistedMorseGradingOn s
    ((isHomogeneous_twistedMorseBoundary hf).map_mem (mem_twistedMorseGradingOn_iff.1 hc).1)

/-- **The twisted boundary with values in an order-connected set squares to zero** on the chains
with values in `s`, when the twisted boundary does. A composite `p → q → r` of nonzero components
has `f r < f q < f p`, so if the values of `p` and `r` lie in `s`, so does that of `q`. -/
theorem twistedMorseBoundaryOn_twistedMorseBoundaryOn
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
    {s : Set ℝ} [s.OrdConnected]
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseChainsOn f L s) :
    hX.twistedMorseBoundaryOn 𝔬 L hf s (hX.twistedMorseBoundaryOn 𝔬 L hf s c) = 0 := by
  funext r
  by_cases hr : f r ∈ s
  · rw [twistedMorseBoundaryOn_apply_of_mem hf _ hr, twistedMorseBoundaryOn_apply,
      twistedMorseBoundary_apply_eq_of_forall hf (d := hX.twistedMorseBoundary 𝔬 L hf c),
      ← LinearMap.comp_apply, hsq, LinearMap.zero_apply]
    -- The projection only changes the boundary of `c` at critical points `q` with value outside
    -- `s`, and there the boundary of `c` vanishes unless `f q ≤ f r`.
    intro q hq
    by_contra hrq
    have hqs : f q ∉ s := fun hqs ↦ hq (twistedMorseRestrict_apply_of_mem _ hqs)
    refine hq ?_
    rw [twistedMorseRestrict_apply_of_notMem _ hqs, twistedMorseBoundary_apply_eq_zero_of_forall hf]
    intro p hp
    have hps : f p ∈ s := by_contra fun hps ↦ hp (mem_twistedMorseChainsOn_iff.1 hc p hps)
    exact not_lt.1 fun hqp ↦ hqs (Set.OrdConnected.out ‹_› hr hps ⟨(not_le.1 hrq).le, hqp.le⟩)
  · exact twistedMorseBoundaryOn_apply_of_notMem hf _ hr

/-- With all critical values in `s` equal, the twisted boundary with values in `s` vanishes on the
chains with values in `s`. -/
theorem twistedMorseBoundaryOn_eq_zero {s : Set ℝ}
    (hs : ∀ p q : criticalPoints 𝓘(ℝ, E) f, f p ∈ s → f q ∈ s → f p = f q)
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseChainsOn f L s) : hX.twistedMorseBoundaryOn 𝔬 L hf s c = 0 := by
  funext q
  by_cases hq : f q ∈ s
  · rw [twistedMorseBoundaryOn_apply_of_mem hf _ hq,
      twistedMorseBoundary_apply_eq_zero_of_forall hf fun p hp ↦ ?_, Pi.zero_apply]
    have hps : f p ∈ s := by_contra fun hps ↦ hp (mem_twistedMorseChainsOn_iff.1 hc p hps)
    exact (hs p q hps hq).le
  · exact twistedMorseBoundaryOn_apply_of_notMem hf _ hq

/-- On the chains with values in a lower part `s` of `t`, the twisted boundaries with values in `s`
and in `t` agree: no nonzero component leaves `s` within `t`. -/
theorem twistedMorseBoundaryOn_eq_of_lower {s t : Set ℝ} (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s)
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseChainsOn f L s) :
    hX.twistedMorseBoundaryOn 𝔬 L hf t c = hX.twistedMorseBoundaryOn 𝔬 L hf s c := by
  funext q
  by_cases hqs : f q ∈ s
  · rw [twistedMorseBoundaryOn_apply_of_mem hf _ hqs, twistedMorseBoundaryOn_apply_of_mem hf _
      (hst hqs)]
  by_cases hqt : f q ∈ t
  · rw [twistedMorseBoundaryOn_apply_of_notMem hf _ hqs, twistedMorseBoundaryOn_apply_of_mem hf _
      hqt, twistedMorseBoundary_apply_eq_zero_of_forall hf]
    intro p hp
    have hps : f p ∈ s := by_contra fun hps ↦ hp (mem_twistedMorseChainsOn_iff.1 hc p hps)
    exact not_lt.1 fun hqp ↦ hqs (hlow _ hqt _ hps hqp)
  · rw [twistedMorseBoundaryOn_apply_of_notMem hf _ hqs,
      twistedMorseBoundaryOn_apply_of_notMem hf _ hqt]

/-- On the chains with values in `t`, projecting onto an upper part `s` of `t` commutes with the
twisted boundaries with values in `t` and in `s`: no nonzero component enters `s` from outside
within `t`. -/
theorem twistedMorseBoundaryOn_twistedMorseRestrict_of_upper {s t : Set ℝ} (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s)
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    (hc : c ∈ twistedMorseChainsOn f L t) :
    hX.twistedMorseBoundaryOn 𝔬 L hf s (twistedMorseRestrict f L s c) =
      twistedMorseRestrict f L s (hX.twistedMorseBoundaryOn 𝔬 L hf t c) := by
  funext r
  by_cases hrs : f r ∈ s
  · rw [twistedMorseBoundaryOn_apply_of_mem hf _ hrs, twistedMorseRestrict_apply_of_mem _ hrs]
    rw [twistedMorseBoundaryOn_apply_of_mem hf _ (hst hrs)]
    refine twistedMorseBoundary_apply_eq_of_forall hf fun p hp ↦ ?_
    have hps : f p ∉ s := fun hps ↦ hp (twistedMorseRestrict_apply_of_mem _ hps)
    have hpt : f p ∈ t := by_contra fun hpt ↦ hp (by
      rw [twistedMorseRestrict_apply_of_notMem _ hps, mem_twistedMorseChainsOn_iff.1 hc p hpt])
    exact not_lt.1 fun hrp ↦ hps (hup _ hpt _ hrs hrp)
  · rw [twistedMorseBoundaryOn_apply_of_notMem hf _ hrs, twistedMorseRestrict_apply_of_notMem _ hrs]

/-! ### The Morse complex with values in a set -/

variable (hX 𝔬 L) in
/-- **The Morse complex with coefficients in `L` and values in `s`**, for an order-connected set
`s`, when the twisted boundary squares to zero. Its term of degree `n` is the module of chains with
values in `s` supported on the critical points of Morse index `-n`
(`TauCeti.twistedMorseGradingOn`), and its differential is the twisted boundary with values in
`s`. For `s = univ` it is `TauCeti.IsAdaptedPseudoGradient.twistedMorseComplex`
(`twistedMorseComplexOnUnivIso`). -/
def twistedMorseComplexOn
    (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
    (s : Set ℝ) [s.OrdConnected] : CochainComplex (ModuleCat.{max v w} R) ℤ :=
  gradedCochainComplex _ (hX.twistedMorseBoundaryOn 𝔬 L hf s)
    (isHomogeneous_twistedMorseBoundaryOn hf s) fun _ c ↦
      twistedMorseBoundaryOn_twistedMorseBoundaryOn hf hsq
        (mem_twistedMorseGradingOn_iff.1 c.property).2

variable (hsq : hX.twistedMorseBoundary 𝔬 L hf ∘ₗ hX.twistedMorseBoundary 𝔬 L hf = 0)
  (s t u : Set ℝ) [s.OrdConnected] [t.OrdConnected] [u.OrdConnected]

/-- The term of degree `n` of the Morse complex with values in `s` is the module of chains with
values in `s` supported on the critical points of Morse index `-n`. -/
def twistedMorseComplexOnXEquiv (n : ℤ) :
    (hX.twistedMorseComplexOn 𝔬 L hf hsq s).X n ≃ₗ[R] twistedMorseGradingOn (E := E) f L s n :=
  gradedCochainComplexXEquiv n

/-- Under `twistedMorseComplexOnXEquiv`, the differential of the Morse complex with values in `s`
between any two consecutive degrees is the twisted boundary with values in `s`. -/
theorem twistedMorseComplexOnXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (c : (hX.twistedMorseComplexOn 𝔬 L hf hsq s).X n) :
    (twistedMorseComplexOnXEquiv hf hsq s n'
        (((hX.twistedMorseComplexOn 𝔬 L hf hsq s).d n n').hom c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      hX.twistedMorseBoundaryOn 𝔬 L hf s (twistedMorseComplexOnXEquiv hf hsq s n c) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn c

/-- **With a single critical value, the Morse complex has zero differential.** If all critical
values of critical points in `s` agree, every differential of the Morse complex with values in `s`
vanishes. -/
theorem twistedMorseComplexOn_d_eq_zero
    (hs : ∀ p q : criticalPoints 𝓘(ℝ, E) f, f p ∈ s → f q ∈ s → f p = f q) (i j : ℤ) :
    (hX.twistedMorseComplexOn 𝔬 L hf hsq s).d i j = 0 := by
  by_cases hij : i + 1 = j
  · ext c
    refine (twistedMorseComplexOnXEquiv hf hsq s j).injective (Subtype.ext ?_)
    rw [twistedMorseComplexOnXEquiv_d_of_add_one_eq hf hsq s hij,
      twistedMorseBoundaryOn_eq_zero hf hs
        (mem_twistedMorseGradingOn_iff.1 (twistedMorseComplexOnXEquiv hf hsq s i c).property).2]
    simp
  · exact (hX.twistedMorseComplexOn 𝔬 L hf hsq s).shape i j hij

/-- **The Morse complex with all critical values is the Morse complex with coefficients in `L`.**
In each degree it is the identity on chains. -/
def twistedMorseComplexOnUnivIso :
    hX.twistedMorseComplexOn 𝔬 L hf hsq univ ≅ hX.twistedMorseComplex 𝔬 L hf hsq :=
  Hom.isoOfComponents (fun n ↦ ((twistedMorseComplexOnXEquiv hf hsq univ n).trans
      ((LinearEquiv.ofEq _ _ (by rw [twistedMorseGradingOn_univ])).trans
        (twistedMorseComplexXEquiv hf hsq n).symm)).toModuleIso) <| by
    rintro i j (rfl : i + 1 = j)
    ext c
    refine (twistedMorseComplexXEquiv hf hsq (i + 1)).injective (Subtype.ext ?_)
    simp [twistedMorseComplexXEquiv_d_of_add_one_eq, twistedMorseComplexOnXEquiv_d_of_add_one_eq]

/-- The identification of the Morse complex with all critical values with the Morse complex with
coefficients in `L` sends a chain to the same chain. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexOnUnivIso_hom_f_apply (n : ℤ)
    (c : (hX.twistedMorseComplexOn 𝔬 L hf hsq univ).X n) :
    (twistedMorseComplexXEquiv hf hsq n ((twistedMorseComplexOnUnivIso hf hsq).hom.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      twistedMorseComplexOnXEquiv hf hsq univ n c := by
  simp [twistedMorseComplexOnUnivIso]

/-- The inverse identification of the Morse complex with coefficients in `L` with the Morse complex
with all critical values sends a chain to the same chain. -/
@[simp]
theorem twistedMorseComplexOnXEquiv_twistedMorseComplexOnUnivIso_inv_f_apply (n : ℤ)
    (c : (hX.twistedMorseComplex 𝔬 L hf hsq).X n) :
    (twistedMorseComplexOnXEquiv hf hsq univ n ((twistedMorseComplexOnUnivIso hf hsq).inv.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      twistedMorseComplexXEquiv hf hsq n c := by
  simp [twistedMorseComplexOnUnivIso]

/-- Two cochain maps into the Morse complex with values in `s` agree when they agree on chains,
under `twistedMorseComplexOnXEquiv`. -/
theorem twistedMorseComplexOn_hom_ext {C : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {φ ψ : C ⟶ hX.twistedMorseComplexOn 𝔬 L hf hsq s}
    (hφψ : ∀ n (x : C.X n),
      (twistedMorseComplexOnXEquiv hf hsq s n ((φ.f n).hom x) :
          (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
        twistedMorseComplexOnXEquiv hf hsq s n ((ψ.f n).hom x)) : φ = ψ := by
  ext n x
  exact (twistedMorseComplexOnXEquiv hf hsq s n).injective (Subtype.ext (hφψ n x))

/-! ### Inclusions and restrictions -/

variable {s t u}

/-- **The inclusion of a lower part.** If `s ⊆ t` and every value in `t` below a value of `s` lies
in `s`, the chains with values in `s` form a subcomplex of those with values in `t`: no nonzero
component of the twisted boundary leaves `s` within `t`. -/
def twistedMorseComplexOnInclusion (hst : s ⊆ t) (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) :
    hX.twistedMorseComplexOn 𝔬 L hf hsq s ⟶ hX.twistedMorseComplexOn 𝔬 L hf hsq t :=
  gradedCochainComplexHom LinearMap.id
    (LinearMap.isHomogeneous_def.2 fun _ c hc ↦ by
      rw [add_zero, LinearMap.id_apply]
      exact mem_twistedMorseGradingOn_iff.2 ⟨(mem_twistedMorseGradingOn_iff.1 hc).1,
        twistedMorseChainsOn_mono hst (mem_twistedMorseGradingOn_iff.1 hc).2⟩)
    fun _ c ↦ by
      rw [LinearMap.id_apply, LinearMap.id_apply, twistedMorseBoundaryOn_eq_of_lower hf hst hlow
        (mem_twistedMorseGradingOn_iff.1 c.property).2]

/-- The inclusion of a lower part sends a chain to the same chain. -/
@[simp]
theorem twistedMorseComplexOnXEquiv_twistedMorseComplexOnInclusion_f_apply (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) (n : ℤ)
    (c : (hX.twistedMorseComplexOn 𝔬 L hf hsq s).X n) :
    (twistedMorseComplexOnXEquiv hf hsq t n
        (((hX.twistedMorseComplexOnInclusion hf hsq hst hlow).f n).hom c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      twistedMorseComplexOnXEquiv hf hsq s n c :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c

/-- The inclusions of lower parts compose. -/
@[reassoc (attr := simp)]
theorem twistedMorseComplexOnInclusion_comp_twistedMorseComplexOnInclusion (hst : s ⊆ t)
    (htu : t ⊆ u) (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s)
    (hlow' : ∀ x ∈ u, ∀ y ∈ t, x < y → x ∈ t) :
    hX.twistedMorseComplexOnInclusion hf hsq hst hlow ≫
        hX.twistedMorseComplexOnInclusion hf hsq htu hlow' =
      hX.twistedMorseComplexOnInclusion hf hsq (hst.trans htu)
        (fun x hx y hy hxy ↦ hlow x (hlow' x hx y (hst hy) hxy) y hy hxy) :=
  twistedMorseComplexOn_hom_ext hf hsq u fun _ _ ↦ by simp

/-- The inclusion of a lower part is injective in every degree. -/
theorem twistedMorseComplexOnInclusion_f_injective (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) (n : ℤ) :
    Function.Injective ((hX.twistedMorseComplexOnInclusion hf hsq hst hlow).f n).hom :=
  fun c d hcd ↦ (twistedMorseComplexOnXEquiv hf hsq s n).injective <| Subtype.ext <| by
    simpa using congrArg (fun x ↦ (twistedMorseComplexOnXEquiv hf hsq t n x :
      (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))) hcd

instance mono_twistedMorseComplexOnInclusion (hst : s ⊆ t)
    (hlow : ∀ x ∈ t, ∀ y ∈ s, x < y → x ∈ s) :
    Mono (hX.twistedMorseComplexOnInclusion hf hsq hst hlow) :=
  mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 <|
    twistedMorseComplexOnInclusion_f_injective hf hsq hst hlow n

/-- **The restriction to an upper part.** If `s ⊆ t` and every value in `t` above a value of `s`
lies in `s`, projecting the chains with values in `t` onto those with values in `s` is a chain map:
no nonzero component of the twisted boundary enters `s` from outside within `t`. -/
def twistedMorseComplexOnRestriction (hst : s ⊆ t) (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) :
    hX.twistedMorseComplexOn 𝔬 L hf hsq t ⟶ hX.twistedMorseComplexOn 𝔬 L hf hsq s :=
  gradedCochainComplexHom (twistedMorseRestrict f L s)
    (LinearMap.isHomogeneous_def.2 fun _ _ hc ↦ by
      rw [add_zero]
      exact twistedMorseRestrict_mem_twistedMorseGradingOn s (mem_twistedMorseGradingOn_iff.1 hc).1)
    fun _ c ↦ twistedMorseBoundaryOn_twistedMorseRestrict_of_upper hf hst hup
      (mem_twistedMorseGradingOn_iff.1 c.property).2

/-- The restriction to an upper part projects a chain onto the critical points with value in
`s`. -/
@[simp]
theorem twistedMorseComplexOnXEquiv_twistedMorseComplexOnRestriction_f_apply (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) (n : ℤ)
    (c : (hX.twistedMorseComplexOn 𝔬 L hf hsq t).X n) :
    (twistedMorseComplexOnXEquiv hf hsq s n
        (((hX.twistedMorseComplexOnRestriction hf hsq hst hup).f n).hom c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      twistedMorseRestrict f L s (twistedMorseComplexOnXEquiv hf hsq t n c) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c

/-- The restriction to an upper part is surjective in every degree: a chain with values in `s` is
the restriction of itself, read as a chain with values in `t`. -/
theorem twistedMorseComplexOnRestriction_f_surjective (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) (n : ℤ) :
    Function.Surjective ((hX.twistedMorseComplexOnRestriction hf hsq hst hup).f n).hom := by
  intro c
  have hc := mem_twistedMorseGradingOn_iff.1 (twistedMorseComplexOnXEquiv hf hsq s n c).property
  refine ⟨(twistedMorseComplexOnXEquiv hf hsq t n).symm ⟨_, mem_twistedMorseGradingOn_iff.2
    ⟨hc.1, twistedMorseChainsOn_mono hst hc.2⟩⟩, (twistedMorseComplexOnXEquiv hf hsq s n).injective
      (Subtype.ext ?_)⟩
  rw [twistedMorseComplexOnXEquiv_twistedMorseComplexOnRestriction_f_apply,
    LinearEquiv.apply_symm_apply, twistedMorseRestrict_eq_self_iff.2 hc.2]

instance epi_twistedMorseComplexOnRestriction (hst : s ⊆ t)
    (hup : ∀ x ∈ t, ∀ y ∈ s, y < x → x ∈ s) :
    Epi (hX.twistedMorseComplexOnRestriction hf hsq hst hup) :=
  epi_of_epi_f _ fun n ↦ (ModuleCat.epi_iff_surjective _).2 <|
    twistedMorseComplexOnRestriction_f_surjective hf hsq hst hup n

/-! ### Sublevels and bands -/

/-- **The sublevel–band sequence with coefficients in `L`.** For `a ≤ b`, the short complex of chain
maps `C(Iic a) → C(Iic b) → C(Ioc a b)` including the chains of the sublevel of `a` into those of
the sublevel of `b`, and projecting these onto the band between them. -/
-- The body is exposed so that the terms and maps of the sequence compute to the sublevel and band
-- complexes and the inclusion and restriction between them, which the `@[simps]` lemmas state.
@[expose, simps]
def twistedMorseBandSequence {a b : ℝ} (hab : a ≤ b) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℤ) :=
  ShortComplex.mk
    (hX.twistedMorseComplexOnInclusion hf hsq (Iic_subset_Iic.2 hab)
      fun _ _ _ hy hxy ↦ hxy.le.trans hy)
    (hX.twistedMorseComplexOnRestriction hf hsq (s := Ioc a b) Ioc_subset_Iic_self
      fun _ hx _ hy hyx ↦ ⟨hy.1.trans hyx, hx⟩) <|
    twistedMorseComplexOn_hom_ext hf hsq _ fun n c ↦ by
      have hc := (mem_twistedMorseGradingOn_iff.1
        (twistedMorseComplexOnXEquiv hf hsq (Iic a) n c).property).2
      refine funext fun p ↦ ?_
      by_cases hp : f p ∈ Ioc a b
      · simp [twistedMorseRestrict_apply_of_mem _ hp,
          mem_twistedMorseChainsOn_iff.1 hc p (not_le.2 hp.1)]
      · simp [twistedMorseRestrict_apply_of_notMem _ hp]

/-- A chain of the sublevel of `b` whose restriction to the band `Ioc a b` vanishes comes from the
sublevel of `a`. -/
private theorem exists_twistedMorseComplexOnInclusion_f_eq {a b : ℝ} (hab : a ≤ b) (n : ℤ)
    (c : (hX.twistedMorseComplexOn 𝔬 L hf hsq (Iic b)).X n)
    (hc : ((hX.twistedMorseComplexOnRestriction hf hsq (s := Ioc a b) Ioc_subset_Iic_self
      fun _ hx _ hy hyx ↦ ⟨hy.1.trans hyx, hx⟩).f n).hom c = 0) :
    ∃ d, ((hX.twistedMorseComplexOnInclusion hf hsq (Iic_subset_Iic.2 hab)
      fun _ _ _ hy hxy ↦ hxy.le.trans hy).f n).hom d = c := by
  have hc' : twistedMorseRestrict (E := E) f L (Ioc a b)
      (twistedMorseComplexOnXEquiv hf hsq (Iic b) n c) = 0 := by
    simpa using congrArg (fun x ↦ (twistedMorseComplexOnXEquiv hf hsq (Ioc a b) n x :
      (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M)))) hc
  have hb := mem_twistedMorseGradingOn_iff.1
    (twistedMorseComplexOnXEquiv hf hsq (Iic b) n c).property
  -- The chain vanishes outside the sublevel of `b`, and on the band by `hc'`.
  have ha : (twistedMorseComplexOnXEquiv hf hsq (Iic b) n c :
      (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) ∈
        twistedMorseChainsOn f L (Iic a) :=
    mem_twistedMorseChainsOn_iff.2 fun p hp ↦ by
      by_cases hpb : f p ∈ Iic b
      · rw [← twistedMorseRestrict_apply_of_mem (s := Ioc a b)
          (twistedMorseComplexOnXEquiv hf hsq (Iic b) n c : (p : criticalPoints 𝓘(ℝ, E) f) →
            L.obj (FundamentalGroupoid.mk (p : M))) ⟨not_le.1 hp, hpb⟩, hc', Pi.zero_apply]
      · exact mem_twistedMorseChainsOn_iff.1 hb.2 p hpb
  refine ⟨(twistedMorseComplexOnXEquiv hf hsq (Iic a) n).symm
    ⟨_, mem_twistedMorseGradingOn_iff.2 ⟨hb.1, ha⟩⟩,
      (twistedMorseComplexOnXEquiv hf hsq (Iic b) n).injective (Subtype.ext ?_)⟩
  simp

/-- **The sublevel–band sequence with coefficients in `L` is short exact.** For `a ≤ b`, the chains
of the sublevel of `a` are the chains of the sublevel of `b` which vanish on the band `Ioc a b`. -/
theorem twistedMorseBandSequence_shortExact {a b : ℝ} (hab : a ≤ b) :
    (hX.twistedMorseBandSequence hf hsq hab).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n ↦ .mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun c ↦ ⟨fun hc ↦ ?_, ?_⟩)
    ((ModuleCat.mono_iff_injective _).2
      (twistedMorseComplexOnInclusion_f_injective hf hsq _ _ n))
    ((ModuleCat.epi_iff_surjective _).2
      (twistedMorseComplexOnRestriction_f_surjective hf hsq _ _ n))
  · -- A chain of the sublevel of `b` vanishing on the band is a chain of the sublevel of `a`.
    exact exists_twistedMorseComplexOnInclusion_f_eq hf hsq hab n c hc
  · rintro ⟨d, rfl⟩
    exact congrArg (fun φ ↦ (φ.f n).hom d) (hX.twistedMorseBandSequence hf hsq hab).zero

end IsAdaptedPseudoGradient

end TauCeti
