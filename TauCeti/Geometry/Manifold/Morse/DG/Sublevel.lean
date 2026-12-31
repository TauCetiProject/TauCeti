/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Geometry.Manifold.Morse.DG.Cochain
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Strict sublevel and superlevel DG Morse complexes

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
`S` a twisting chain system on its trajectory spaces, graded by the Morse index, and `𝓕` a DG local
system on `(Y, y₀)`. The DG Morse complex `𝓕 ⊗ ⟨Crit f⟩`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) is the twisted complex of the Barraud–Cornea
cocycle `m` of `S`.

`f` decreases strictly along every broken trajectory, so the trajectory space from `x` to `y` is
empty unless `f y < f x`, and `m x y = 0` as soon as `f x ≤ f y`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_m_eq_zero_of_le`). Hence, for every real
`b`, the critical points below `b` span a subcomplex and those at or above `b` a quotient complex:

* the **strict sublevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplex`), the twisted complex of the
  entries of `m` between critical points below `b`;
* the **superlevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`), the twisted complex of the entries
  of `m` between critical points at or above `b`.

They form a short exact sequence `0 → 𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩ → 𝓕 ⊗ ⟨Crit f⟩ →
𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩ → 0` (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex_shortExact`). Its homology long
exact sequence relates the DG Morse homology of the strict sublevel, that of `M`, and that of `M`
relative to the strict sublevel.

When `b` is a regular value, `W = {f ≤ b}` and `W' = {f ≥ b}` are compact manifolds with common
boundary the level `f⁻¹(b)`. Since `f` decreases along broken trajectories, the generators and the
trajectory spaces of the strict sublevel complex are the critical points and the broken
trajectories of `f` inside `W`, and those of the superlevel complex are the critical points and the
broken trajectories of `f` inside `W'`. These are the data of the absolute DG Morse complex of `W`
and of the relative DG Morse complex of `(W', ∂W')` of Barraud, Damian, Humilière and Oancea.
Compact manifolds with boundary that are not presented as a sublevel or a superlevel of a Morse
function on a closed manifold are not treated here.

On the cochain side the Barraud–Cornea cochain cocycle
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle`) runs up `f`: its entry from `y`
to `x` vanishes unless `f y < f x`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle_m_eq_zero_of_le`). So the critical
points above `b` span a subcomplex of the DG Morse cochain complex, the **strict superlevel DG Morse
cochain complex** (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`), the
cochains of `M` relative to `{f ≤ b}`, and those at or below `b` span the quotient, the **sublevel
DG Morse cochain complex** (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`), the
cochains of `{f ≤ b}`. They form a short exact sequence
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplex_shortExact`).

The chain-side complexes do not depend on the chain system. A homotopy `T` of chain systems gives a
continuation cocycle between the Barraud–Cornea cocycles which does not raise `f` either
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaContinuationCocycle_ν_eq_zero_of_lt`), and which
under the Morse–Smale condition is the Kronecker symbol between critical points of nondecreasing
index (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaContinuationCocycle_ν_eq_one_of_le`). Its
restrictions are therefore invertible and give isomorphisms of strict sublevel and of superlevel
complexes (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexIsoOfHomotopy`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexIsoOfHomotopy`), compatible with the
inclusion and the projection, so that the short exact sequences of homotopic chain systems are
isomorphic (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexIsoOfHomotopy`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplex`: the DG Morse complex of the
  critical points below `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`: the DG Morse complex of the critical
  points at or above `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexFunctor`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexFunctor`: these complexes as functors of
  the DG local system.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex`: the inclusion of the strict
  sublevel complex followed by the projection onto the superlevel complex.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexFunctor`: this short complex as
  a functor of the DG local system.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`: the DG Morse cochain complexes
  of the critical points above `b` and at or below `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplexFunctor`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplexFunctor`: the same complexes as
  functors of the coefficients.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplex`: the inclusion of
  the first followed by the projection onto the second.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplexIsoOfHomotopy`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexIsoOfHomotopy`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexIsoOfHomotopy`: the continuation
  isomorphisms of a homotopy of chain systems.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex_shortExact`: the strict
  sublevel complex, the DG Morse complex and the superlevel complex form a short exact sequence.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseStrictSublevelComplexFunctor_map`,
  `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseSuperlevelComplexFunctor_map`:
  quasi-isomorphisms of DG local systems induce quasi-isomorphisms of both complexes.
* `TauCeti.IsAdaptedPseudoGradient.isIso_dgMorseStrictSublevelShortComplex_g`: the projection onto
  the superlevel complex is an isomorphism when no critical value is below `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplex_shortExact`: the
  strict superlevel cochain complex, the DG Morse cochain complex and the sublevel cochain complex
  form a short exact sequence.
* `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseStrictSuperlevelCochainComplexFunctor_map`,
  `TauCeti.IsAdaptedPseudoGradient.quasiIso_dgMorseSublevelCochainComplexFunctor_map`: a
  quasi-isomorphism of DG local systems induces quasi-isomorphisms of these cochain complexes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 6.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-! ### The strict sublevel and superlevel complexes -/

section Complexes

variable (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) (b : ℝ)

/-- The Barraud–Cornea cocycle never leaves the critical points below `b`. -/
theorem barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt :
    ∀ x y, x ∈ {x : criticalPoints 𝓘(ℝ, E) f | f x < b} →
      y ∉ {x : criticalPoints 𝓘(ℝ, E) f | f x < b} →
        (hX.barraudCorneaCocycle hf hdense hθ hc S).m x y = 0 :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).m_eq_zero_of_mem_setOf_lt (act := fun x ↦ f x)
    fun _ _ h ↦ hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le

/-- The Barraud–Cornea cocycle never enters the critical points at or above `b` from outside. -/
theorem barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le :
    ∀ x y, x ∉ {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} →
      y ∈ {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} →
        (hX.barraudCorneaCocycle hf hdense hθ hc S).m x y = 0 :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).m_eq_zero_of_notMem_setOf_le (act := fun x ↦ f x)
    fun _ _ h ↦ hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le

/-- **The strict sublevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩`: the twisted complex of the
entries of the Barraud–Cornea cocycle between the critical points of `f` below `b`, the subcomplex
of the DG Morse complex they span. For a regular value `b`, its generators and trajectory spaces
are the critical points and broken trajectories of `f` inside the compact manifold with boundary
`{f ≤ b}`. -/
@[expose] def dgMorseStrictSublevelComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | f x < b}
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
        (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

/-- The strict sublevel DG Morse complex is the twisted complex of the restriction of the
Barraud–Cornea cocycle to the critical points below `b`. -/
theorem dgMorseStrictSublevelComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b 𝓕 =
      TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | f x < b}
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
            (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
        𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- **The superlevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩`: the twisted complex of the entries
of the Barraud–Cornea cocycle between the critical points of `f` at or above `b`, the quotient of
the DG Morse complex by the strict sublevel complex. For a regular value `b`, its generators and
trajectory spaces are the critical points and broken trajectories of `f` inside the compact
manifold with boundary `{f ≥ b}`. -/
@[expose] def dgMorseSuperlevelComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
        (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

/-- The superlevel DG Morse complex is the twisted complex of the restriction of the Barraud–Cornea
cocycle to the critical points at or above `b`. -/
theorem dgMorseSuperlevelComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕 =
      TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
            (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
        𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- **The strict sublevel DG Morse complex as a functor of the coefficients**: a morphism of DG
local systems acts on the coefficient of every critical point below `b`. -/
@[expose] def dgMorseStrictSublevelComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | f x < b}
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
      (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S
        b))).twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ R)

@[simp]
theorem dgMorseStrictSublevelComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).obj 𝓕 =
      hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the strict sublevel DG Morse complexes through the
morphism of twisted complexes of the restricted Barraud–Cornea cocycle. -/
@[simp]
theorem dgMorseStrictSublevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map ψ =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict
        {x : criticalPoints 𝓘(ℝ, E) f | f x < b}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
          (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S
            b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- **DG Morse homology of a strict sublevel is invariant under quasi-isomorphisms of DG local
systems**: a quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of the strict sublevel
complexes. -/
theorem quasiIso_dgMorseStrictSublevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    {ψ : 𝓕 ⟶ 𝓖} (hψ : DGRightModuleCat.IsQuasiIso ψ) :
    QuasiIso ((hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map ψ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hψ

/-- **The superlevel DG Morse complex as a functor of the coefficients**: a morphism of DG local
systems acts on the coefficient of every critical point at or above `b`. -/
@[expose] def dgMorseSuperlevelComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
      (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
        b))).twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ R)

@[simp]
theorem dgMorseSuperlevelComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).obj 𝓕 =
      hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the superlevel DG Morse complexes through the morphism of
twisted complexes of the restricted Barraud–Cornea cocycle. -/
@[simp]
theorem dgMorseSuperlevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map ψ =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict
        {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
            b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule ψ :=
  (rfl)

/-- **DG Morse homology relative to a strict sublevel is invariant under quasi-isomorphisms of DG
local systems**: a quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of the superlevel
complexes. -/
theorem quasiIso_dgMorseSuperlevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    {ψ : 𝓕 ⟶ 𝓖} (hψ : DGRightModuleCat.IsQuasiIso ψ) :
    QuasiIso ((hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map ψ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hψ

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The short complex of the strict sublevel `{f < b}`**: the inclusion of the strict sublevel DG
Morse complex into the DG Morse complex (extension by zero), followed by the projection onto the
superlevel DG Morse complex (restriction to the critical points at or above `b`). It is short exact
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplex_shortExact`). -/
@[expose] def dgMorseStrictSublevelShortComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).actionShortComplex (act := fun x ↦ f x)
    (fun _ _ h ↦ hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le)
    𝓕.isDGRightModule b

@[simp]
theorem dgMorseStrictSublevelShortComplex_X₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).X₁ =
      hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplex_X₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).X₂ =
      hX.dgMorseComplex hf hdense hθ hc S 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplex_X₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).X₃ =
      hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplex_f (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).f =
      (ContinuationCocycle.ofRestrict (hX.barraudCorneaCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | f x < b}
        (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)).continuationHom
        𝓕.isDGRightModule :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplex_g (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).g =
      (ContinuationCocycle.toRestrict (hX.barraudCorneaCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | b ≤ f x}
        (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)).continuationHom
        𝓕.isDGRightModule :=
  (rfl)

/-- The projection of the DG Morse complex onto its superlevel complex at `b` restricts a family on
the critical points to those at or above `b`. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelShortComplex_g_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) (u : (hX.dgMorseComplex hf hdense hθ hc S 𝓕).X k)
    (x : {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).g.f k).hom u) :
          {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} → 𝓕) x =
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k u :
        criticalPoints 𝓘(ℝ, E) f → 𝓕) x := by
  rw [dgMorseStrictSublevelShortComplex_g]
  -- `continuationHom_f_apply` is stated for twisted complexes, to which `dgMorseComplex` and
  -- `dgMorseSuperlevelComplex` unfold, so `rw` does not find its left-hand side here.
  refine (congrFun (ContinuationCocycle.continuationHom_f_apply _ _ k u) x).trans ?_
  exact ContinuationCocycle.continuationMap_toRestrict_apply _ _ _ _ _ _

/-- **The strict sublevel, the whole and the superlevel DG Morse complexes form a short exact
sequence** `0 → 𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩ → 𝓕 ⊗ ⟨Crit f⟩ → 𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩ → 0`. -/
theorem dgMorseStrictSublevelShortComplex_shortExact (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).ShortExact :=
  TwistingCocycle.actionShortComplex_shortExact _ _ _ _

/-- **The short complex of the strict sublevel `{f < b}` as a functor of the coefficients**: a
morphism of DG local systems acts on the coefficient of every critical point, compatibly with the
inclusion of the strict sublevel complex and the projection onto the superlevel complex. -/
@[expose] def dgMorseStrictSublevelShortComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ ShortComplex (CochainComplex (ModuleCat R) ℤ) where
  obj 𝓕 := hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕
  map ψ :=
    { τ₁ := (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map ψ
      τ₂ := (hX.dgMorseComplexFunctor hf hdense hθ hc S).map ψ
      τ₃ := (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map ψ
      comm₁₂ := by
        rw [dgMorseStrictSublevelShortComplex_f, dgMorseStrictSublevelShortComplex_f,
          dgMorseStrictSublevelComplexFunctor_map, dgMorseComplexFunctor_map]
        exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm
      comm₂₃ := by
        rw [dgMorseStrictSublevelShortComplex_g, dgMorseStrictSublevelShortComplex_g,
          dgMorseComplexFunctor_map, dgMorseSuperlevelComplexFunctor_map]
        exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm }
  map_id 𝓕 := ShortComplex.hom_ext _ _
    ((hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map_id 𝓕)
    ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map_id 𝓕)
    ((hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map_id 𝓕)
  map_comp ψ χ := ShortComplex.hom_ext _ _
    ((hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map_comp ψ χ)
    ((hX.dgMorseComplexFunctor hf hdense hθ hc S).map_comp ψ χ)
    ((hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map_comp ψ χ)

@[simp]
theorem dgMorseStrictSublevelShortComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc S b).obj 𝓕 =
      hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexFunctor_map_τ₁ {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc S b).map ψ).τ₁ =
      (hX.dgMorseStrictSublevelComplexFunctor hf hdense hθ hc S b).map ψ :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexFunctor_map_τ₂ {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc S b).map ψ).τ₂ =
      (hX.dgMorseComplexFunctor hf hdense hθ hc S).map ψ :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexFunctor_map_τ₃ {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (ψ : 𝓕 ⟶ 𝓖) :
    ((hX.dgMorseStrictSublevelShortComplexFunctor hf hdense hθ hc S b).map ψ).τ₃ =
      (hX.dgMorseSuperlevelComplexFunctor hf hdense hθ hc S b).map ψ :=
  (rfl)

/-- When no critical value is below `b`, the projection of the DG Morse complex onto its superlevel
complex at `b` is an isomorphism. -/
theorem isIso_dgMorseStrictSublevelShortComplex_g
    (h : ∀ x : criticalPoints 𝓘(ℝ, E) f, b ≤ f x) (𝓕 : DGLocalSystem Y y₀ R) :
    IsIso (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).g := by
  have : IsEmpty {x : criticalPoints 𝓘(ℝ, E) f | f x < b} := ⟨fun x ↦ (h x).not_gt x.property⟩
  exact (hX.barraudCorneaCocycle hf hdense hθ hc S).isIso_restrictShortComplex_g 𝓕.isDGRightModule
    _ _ (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b) fun _ ↦ not_lt.symm

end Complexes

/-! ### The sublevel and superlevel DG Morse cochain complexes -/

section Cochain

variable (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) (b : ℝ)

/-- The Barraud–Cornea cochain cocycle never leaves the critical points above `b`. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt :
    ∀ y x, y ∈ {x : criticalPoints 𝓘(ℝ, E) f | b < f x} →
      x ∉ {x : criticalPoints 𝓘(ℝ, E) f | b < f x} →
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 :=
  -- The cochain cocycle does not raise the action `toDual ∘ f`, and `{x | toDual (f x) < toDual b}`
  -- is `{x | b < f x}` by definition of the order on `ℝᵒᵈ`.
  (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m_eq_zero_of_mem_setOf_lt
    (act := fun x ↦ OrderDual.toDual (f x)) (a := OrderDual.toDual b)
    fun _ _ h ↦ hX.barraudCorneaCochainCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le

/-- The Barraud–Cornea cochain cocycle never enters the critical points at or below `b` from
outside. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le :
    ∀ y x, y ∉ {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} →
      x ∈ {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} →
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 :=
  (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m_eq_zero_of_notMem_setOf_le
    (act := fun x ↦ OrderDual.toDual (f x)) (a := OrderDual.toDual b)
    fun _ _ h ↦ hX.barraudCorneaCochainCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le

/-- **The strict superlevel DG Morse cochain complex**: the twisted complex of the entries of the
Barraud–Cornea cochain cocycle between the critical points of `f` above `b`, the subcomplex of the
DG Morse cochain complex they span. For a regular value `b` it computes the DG Morse cohomology of
`M` relative to the sublevel `{f ≤ b}`. -/
@[expose] def dgMorseStrictSuperlevelCochainComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
      {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

/-- The strict superlevel DG Morse cochain complex is the twisted complex of the restriction of the
Barraud–Cornea cochain cocycle to the critical points above `b`. -/
theorem dgMorseStrictSuperlevelCochainComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕 =
      TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
          ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
            (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
        𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- **The sublevel DG Morse cochain complex**: the twisted complex of the entries of the
Barraud–Cornea cochain cocycle between the critical points of `f` at or below `b`, the quotient of
the DG Morse cochain complex by the strict superlevel cochain complex. For a regular value `b` it
computes the DG Morse cohomology of the sublevel `{f ≤ b}`. -/
@[expose] def dgMorseSublevelCochainComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
      {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

/-- The sublevel DG Morse cochain complex is the twisted complex of the restriction of the
Barraud–Cornea cochain cocycle to the critical points at or below `b`. -/
theorem dgMorseSublevelCochainComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕 =
      TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}
          ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
            (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
        𝓕.differential 𝓕.isDGRightModule :=
  (rfl)

/-- **The strict superlevel DG Morse cochain complex as a functor of the coefficients**: a morphism
of DG local systems acts on the coefficient of every critical point above `b`. -/
@[expose] def dgMorseStrictSuperlevelCochainComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
    {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S
          b))).twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ R)

@[simp]
theorem dgMorseStrictSuperlevelCochainComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainComplexFunctor hf hdense hθ hc S b).obj 𝓕 =
      hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the strict superlevel DG Morse cochain complexes through
the morphism of twisted complexes of the restricted Barraud–Cornea cochain cocycle. -/
@[simp]
theorem dgMorseStrictSuperlevelCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseStrictSuperlevelCochainComplexFunctor hf hdense hθ hc S b).map φ =
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
        {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
          (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S
            b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ :=
  (rfl)

/-- **DG Morse cohomology relative to a sublevel is invariant under quasi-isomorphisms of DG local
systems**: a quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of the cochain complexes. -/
theorem quasiIso_dgMorseStrictSuperlevelCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    {φ : 𝓕 ⟶ 𝓖} (hφ : DGRightModuleCat.IsQuasiIso φ) :
    QuasiIso ((hX.dgMorseStrictSuperlevelCochainComplexFunctor hf hdense hθ hc S b).map φ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hφ

/-- **The sublevel DG Morse cochain complex as a functor of the coefficients**: a morphism of
DG local systems acts on the coefficient of every critical point at or below `b`. -/
@[expose] def dgMorseSublevelCochainComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ :=
  ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
    {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
          b))).twistedCochainComplexFunctor (loopChain_isDGAlgebra Y y₀ R)

@[simp]
theorem dgMorseSublevelCochainComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseSublevelCochainComplexFunctor hf hdense hθ hc S b).obj 𝓕 =
      hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the sublevel DG Morse cochain complexes through the
morphism of twisted complexes of the restricted Barraud–Cornea cochain cocycle. -/
@[simp]
theorem dgMorseSublevelCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseSublevelCochainComplexFunctor hf hdense hθ hc S b).map φ =
      ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
        {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
          (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
            b))).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ :=
  (rfl)

/-- **DG Morse cohomology of a sublevel is invariant under quasi-isomorphisms of DG local
systems**: a quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of the cochain complexes. -/
theorem quasiIso_dgMorseSublevelCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R}
    {φ : 𝓕 ⟶ 𝓖} (hφ : DGRightModuleCat.IsQuasiIso φ) :
    QuasiIso ((hX.dgMorseSublevelCochainComplexFunctor hf hdense hθ hc S b).map φ) :=
  TwistingCocycle.quasiIso_twistedCochainComplexMap _ _ _ hφ

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The short complex of the strict superlevel cochains `{f > b}`**: the inclusion of the strict
superlevel DG Morse cochain complex into the DG Morse cochain complex (extension by zero), followed
by the projection onto the sublevel DG Morse cochain complex (restriction to the critical points at
or below `b`). It is short exact
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplex_shortExact`). -/
@[expose] def dgMorseStrictSuperlevelCochainShortComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrictShortComplex 𝓕.isDGRightModule
    {x | b < f x} {x | f x ≤ b}
    (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)
    fun _ ↦ by simp only [mem_ofPred_eq, not_lt]

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplex_X₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).X₁ =
      hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplex_X₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).X₂ =
      hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplex_X₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).X₃ =
      hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplex_f (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).f =
      (ContinuationCocycle.ofRestrict (hX.barraudCorneaCochainCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | b < f x}
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S
          b)).continuationHom 𝓕.isDGRightModule :=
  (rfl)

@[simp]
theorem dgMorseStrictSuperlevelCochainShortComplex_g (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).g =
      (ContinuationCocycle.toRestrict (hX.barraudCorneaCochainCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | f x ≤ b}
        (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S
          b)).continuationHom 𝓕.isDGRightModule :=
  (rfl)

/-- **The strict superlevel, the whole and the sublevel DG Morse cochain complexes form a short
exact sequence** `0 → C^*(f; 𝓕)|_{f > b} → C^*(f; 𝓕) → C^*(f; 𝓕)|_{f ≤ b} → 0`. -/
theorem dgMorseStrictSuperlevelCochainShortComplex_shortExact (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).ShortExact :=
  TwistingCocycle.restrictShortComplex_shortExact _ _ _ _ _ _

end Cochain

/-! ### Independence of the chain system -/

section Invariance

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]
  {S S' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (T : S.Homotopy S') (b : ℝ)

/-- The continuation cocycle of a homotopy of chain systems never leaves the critical points
below `b`. -/
theorem barraudCorneaContinuationCocycle_ν_eq_zero_of_mem_setOf_lt :
    ∀ x y, x ∈ {x : criticalPoints 𝓘(ℝ, E) f | f x < b} →
      y ∉ {x : criticalPoints 𝓘(ℝ, E) f | f x < b} →
        (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x y = 0 :=
  fun _ _ hx hy ↦ hX.barraudCorneaContinuationCocycle_ν_eq_zero_of_lt hf hdense hθ hc T
    (lt_of_lt_of_le hx (not_lt.1 hy))

/-- The continuation cocycle of a homotopy of chain systems never enters the critical points at or
above `b` from outside. -/
theorem barraudCorneaContinuationCocycle_ν_eq_zero_of_notMem_setOf_le :
    ∀ x y, x ∉ {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} →
      y ∈ {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} →
        (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x y = 0 :=
  fun _ _ hx hy ↦ hX.barraudCorneaContinuationCocycle_ν_eq_zero_of_lt hf hdense hθ hc T
    (lt_of_lt_of_le (not_le.1 hx) hy)

/-- **The strict sublevel continuation cocycle of a homotopy of chain systems**: the restriction of
`barraudCorneaContinuationCocycle T` to the critical points below `b`, a continuation cocycle
between the restrictions of the Barraud–Cornea cocycles. -/
def barraudCorneaStrictSublevelContinuationCocycle :=
  (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).restrictSubcomplex _
    (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b) _
    (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S' b)
    (hX.barraudCorneaContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hf hdense hθ hc T b)

@[simp]
theorem barraudCorneaStrictSublevelContinuationCocycle_ν
    (x y : {x : criticalPoints 𝓘(ℝ, E) f | f x < b}) :
    (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).ν x y =
      (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x y :=
  ContinuationCocycle.restrictSubcomplex_ν ..

/-- **The superlevel continuation cocycle of a homotopy of chain systems**: the restriction of
`barraudCorneaContinuationCocycle T` to the critical points at or above `b`, a continuation cocycle
between the restrictions of the Barraud–Cornea cocycles. -/
def barraudCorneaSuperlevelContinuationCocycle :=
  (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).restrictQuotient _
    (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b) _
    (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S' b)
    (hX.barraudCorneaContinuationCocycle_ν_eq_zero_of_notMem_setOf_le hf hdense hθ hc T b)

@[simp]
theorem barraudCorneaSuperlevelContinuationCocycle_ν
    (x y : {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}) :
    (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).ν x y =
      (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).ν x y :=
  ContinuationCocycle.restrictQuotient_ν ..

/-- The strict sublevel continuation cocycle of the zero homotopy is the Kronecker cocycle. -/
@[simp]
theorem barraudCorneaStrictSublevelContinuationCocycle_refl :
    hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc
        (TwistingChainSystem.Homotopy.refl S) b =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ := by
  simp only [barraudCorneaStrictSublevelContinuationCocycle, barraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.restrictSubcomplex_refl ..

/-- The superlevel continuation cocycle of the zero homotopy is the Kronecker cocycle. -/
@[simp]
theorem barraudCorneaSuperlevelContinuationCocycle_refl :
    hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc
        (TwistingChainSystem.Homotopy.refl S) b =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ := by
  simp only [barraudCorneaSuperlevelContinuationCocycle, barraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.restrictQuotient_refl ..

/-- The strict sublevel continuation cocycle of a composite of homotopies of chain systems is the
product of their strict sublevel continuation cocycles. -/
@[simp]
theorem barraudCorneaStrictSublevelContinuationCocycle_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') :
    hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b =
      (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).comp
        (loopChain_isDGAlgebra Y y₀ R)
        (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T' b) := by
  simp only [barraudCorneaStrictSublevelContinuationCocycle, barraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.restrictSubcomplex_comp ..

/-- The superlevel continuation cocycle of a composite of homotopies of chain systems is the
product of their superlevel continuation cocycles. -/
@[simp]
theorem barraudCorneaSuperlevelContinuationCocycle_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') :
    hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b =
      (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).comp
        (loopChain_isDGAlgebra Y y₀ R)
        (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T' b) := by
  simp only [barraudCorneaSuperlevelContinuationCocycle, barraudCorneaContinuationCocycle_trans]
  exact ContinuationCocycle.restrictQuotient_comp ..

variable (hMS : hX.IsMorseSmale)

include hMS in
/-- **The strict sublevel continuation cocycle of a homotopy is invertible** under the Morse–Smale
condition: it is unitriangular for the order by index. -/
theorem isUnit_barraudCorneaStrictSublevelContinuationCocycle :
    IsUnit (Matrix.of (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).ν) :=
  Matrix.isUnit_of_apply_eq_one_of_le
    (fun x : {x : criticalPoints 𝓘(ℝ, E) f | f x < b} ↦ manifoldMorseIndex 𝓘(ℝ, E) f x)
    fun x y hxy ↦ by
      rw [Matrix.of_apply, barraudCorneaStrictSublevelContinuationCocycle_ν,
        hX.barraudCorneaContinuationCocycle_ν_eq_one_of_le hf hdense hθ hc hMS T
          (by exact_mod_cast hxy)]
      simp only [Matrix.one_apply, Subtype.val_inj]

include hMS in
/-- **The superlevel continuation cocycle of a homotopy is invertible** under the Morse–Smale
condition: it is unitriangular for the order by index. -/
theorem isUnit_barraudCorneaSuperlevelContinuationCocycle :
    IsUnit (Matrix.of (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).ν) :=
  Matrix.isUnit_of_apply_eq_one_of_le
    (fun x : {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x} ↦ manifoldMorseIndex 𝓘(ℝ, E) f x)
    fun x y hxy ↦ by
      rw [Matrix.of_apply, barraudCorneaSuperlevelContinuationCocycle_ν,
        hX.barraudCorneaContinuationCocycle_ν_eq_one_of_le hf hdense hθ hc hMS T
          (by exact_mod_cast hxy)]
      simp only [Matrix.one_apply, Subtype.val_inj]

/-- **The continuation isomorphism of strict sublevel DG Morse complexes** induced by a homotopy
`T` from the chain system `S` to `S'`, under the Morse–Smale condition: the continuation map of the
strict sublevel continuation cocycle of `T`. -/
def dgMorseStrictSublevelComplexIsoOfHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSublevelComplex hf hdense hθ hc S b 𝓕 ≅
      hX.dgMorseStrictSublevelComplex hf hdense hθ hc S' b 𝓕 :=
  (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).continuationIsoOfIsUnit
    (hX.isUnit_barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b hMS)
    𝓕.isDGRightModule

/-- The continuation isomorphism of strict sublevel complexes of a homotopy is the continuation map
of its strict sublevel continuation cocycle. -/
@[simp]
theorem dgMorseStrictSublevelComplexIsoOfHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom =
      (hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).continuationHom
        𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_hom ..

/-- The inverse of the continuation isomorphism of strict sublevel complexes of a homotopy is the
continuation map of the inverse matrix of its strict sublevel continuation cocycle. -/
@[simp]
theorem dgMorseStrictSublevelComplexIsoOfHomotopy_inv (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).inv =
      ContinuationCocycle.continuationHom
        ((hX.barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b).inverse
          (loopChain_isDGAlgebra Y y₀ R)
          ↑(hX.isUnit_barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b hMS).unit⁻¹
          (hX.isUnit_barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b
            hMS).mul_val_inv
          (hX.isUnit_barraudCorneaStrictSublevelContinuationCocycle hf hdense hθ hc T b
            hMS).val_inv_mul)
        𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_inv ..

/-- **The continuation isomorphism of superlevel DG Morse complexes** induced by a homotopy `T`
from the chain system `S` to `S'`, under the Morse–Smale condition: the continuation map of the
superlevel continuation cocycle of `T`. -/
def dgMorseSuperlevelComplexIsoOfHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕 ≅
      hX.dgMorseSuperlevelComplex hf hdense hθ hc S' b 𝓕 :=
  (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).continuationIsoOfIsUnit
    (hX.isUnit_barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b hMS)
    𝓕.isDGRightModule

/-- The continuation isomorphism of superlevel complexes of a homotopy is the continuation map of
its superlevel continuation cocycle. -/
@[simp]
theorem dgMorseSuperlevelComplexIsoOfHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom =
      (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).continuationHom
        𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_hom ..

/-- The inverse of the continuation isomorphism of superlevel complexes of a homotopy is the
continuation map of the inverse matrix of its superlevel continuation cocycle. -/
@[simp]
theorem dgMorseSuperlevelComplexIsoOfHomotopy_inv (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).inv =
      ContinuationCocycle.continuationHom
        ((hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).inverse
          (loopChain_isDGAlgebra Y y₀ R)
          ↑(hX.isUnit_barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b hMS).unit⁻¹
          (hX.isUnit_barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b
            hMS).mul_val_inv
          (hX.isUnit_barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b
            hMS).val_inv_mul)
        𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_inv ..

/-- The continuation isomorphism of strict sublevel complexes of the zero homotopy is the
identity. -/
@[simp]
theorem dgMorseStrictSublevelComplexIsoOfHomotopy_refl (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc
      (TwistingChainSystem.Homotopy.refl S) b hMS 𝓕 = Iso.refl _ := by
  ext : 1
  rw [dgMorseStrictSublevelComplexIsoOfHomotopy_hom,
    barraudCorneaStrictSublevelContinuationCocycle_refl,
    ContinuationCocycle.continuationHom_refl, Iso.refl_hom]
  -- `dgMorseStrictSublevelComplex` is by definition the twisted complex
  -- (`dgMorseStrictSublevelComplex_def`), so the two identities agree.
  rfl

/-- The continuation isomorphism of superlevel complexes of the zero homotopy is the identity. -/
@[simp]
theorem dgMorseSuperlevelComplexIsoOfHomotopy_refl (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc (TwistingChainSystem.Homotopy.refl S)
      b hMS 𝓕 = Iso.refl _ := by
  ext : 1
  rw [dgMorseSuperlevelComplexIsoOfHomotopy_hom, barraudCorneaSuperlevelContinuationCocycle_refl,
    ContinuationCocycle.continuationHom_refl, Iso.refl_hom]
  -- `dgMorseSuperlevelComplex` is by definition the twisted complex
  -- (`dgMorseSuperlevelComplex_def`), so the two identities agree.
  rfl

/-- **The continuation isomorphisms of strict sublevel complexes compose**: the continuation
isomorphism of a composite of homotopies is the composite of their continuation isomorphisms. -/
@[simp]
theorem dgMorseStrictSublevelComplexIsoOfHomotopy_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b hMS 𝓕 =
      hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕 ≪≫
        hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T' b hMS 𝓕 := by
  ext : 1
  rw [dgMorseStrictSublevelComplexIsoOfHomotopy_hom,
    barraudCorneaStrictSublevelContinuationCocycle_trans,
    ContinuationCocycle.continuationHom_comp, Iso.trans_hom,
    dgMorseStrictSublevelComplexIsoOfHomotopy_hom, dgMorseStrictSublevelComplexIsoOfHomotopy_hom]
  -- The two sides compose the same maps, in the category of twisted complexes on the left and
  -- through `dgMorseStrictSublevelComplex`, by definition the twisted complex
  -- (`dgMorseStrictSublevelComplex_def`), on the right.
  rfl

/-- **The continuation isomorphisms of superlevel complexes compose**: the continuation
isomorphism of a composite of homotopies is the composite of their continuation isomorphisms. -/
@[simp]
theorem dgMorseSuperlevelComplexIsoOfHomotopy_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b hMS 𝓕 =
      hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕 ≪≫
        hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T' b hMS 𝓕 := by
  ext : 1
  rw [dgMorseSuperlevelComplexIsoOfHomotopy_hom, barraudCorneaSuperlevelContinuationCocycle_trans,
    ContinuationCocycle.continuationHom_comp, Iso.trans_hom,
    dgMorseSuperlevelComplexIsoOfHomotopy_hom, dgMorseSuperlevelComplexIsoOfHomotopy_hom]
  -- The two sides compose the same maps, in the category of twisted complexes on the left and
  -- through `dgMorseSuperlevelComplex`, by definition the twisted complex
  -- (`dgMorseSuperlevelComplex_def`), on the right.
  rfl

/-- The continuation isomorphism of strict sublevel complexes commutes with the inclusions into the
DG Morse complexes and the continuation isomorphism of the DG Morse complexes. -/
@[reassoc]
theorem dgMorseStrictSublevelComplexIsoOfHomotopy_hom_comp_dgMorseStrictSublevelShortComplex_f
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom ≫
        (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S' b 𝓕).f =
      (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).f ≫
        (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕).hom := by
  rw [dgMorseStrictSublevelComplexIsoOfHomotopy_hom, dgMorseComplexIsoOfHomotopy_hom]
  exact (ContinuationCocycle.ofRestrict_continuationHom_comp ..).symm

/-- The continuation isomorphism of superlevel complexes commutes with the projections from the DG
Morse complexes and the continuation isomorphism of the DG Morse complexes. -/
@[reassoc]
theorem dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseStrictSublevelShortComplex_g
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕).hom ≫
        (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S' b 𝓕).g =
      (hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕).g ≫
        (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom := by
  rw [dgMorseSuperlevelComplexIsoOfHomotopy_hom, dgMorseComplexIsoOfHomotopy_hom]
  exact (ContinuationCocycle.toRestrict_continuationHom_comp ..).symm

/-- **The continuation isomorphism of the short exact sequences of the strict sublevel below `b`**
induced by a homotopy `T` from the chain system `S` to `S'`, under the Morse–Smale condition:
the continuation isomorphisms of the strict sublevel, whole and superlevel DG Morse complexes, which
commute with the inclusions and the projections. -/
@[simps! hom_τ₁ hom_τ₂ hom_τ₃]
def dgMorseStrictSublevelShortComplexIsoOfHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S b 𝓕 ≅
      hX.dgMorseStrictSublevelShortComplex hf hdense hθ hc S' b 𝓕 :=
  ShortComplex.isoMk (hX.dgMorseStrictSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕)
    (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseStrictSublevelComplexIsoOfHomotopy_hom_comp_dgMorseStrictSublevelShortComplex_f hf
      hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseComplexIsoOfHomotopy_hom_comp_dgMorseStrictSublevelShortComplex_g hf hdense hθ hc T
      b hMS 𝓕)

end Invariance

end IsAdaptedPseudoGradient

end TauCeti
