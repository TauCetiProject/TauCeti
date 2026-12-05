/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Geometry.Manifold.Morse.DG.TwistedComplex

/-!
# Sublevel and superlevel DG Morse complexes

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted pseudo-gradient,
`S` a twisting chain system on its trajectory spaces, graded by the Morse index, and `𝓕` a DG local
system on `(Y, y₀)`. The DG Morse complex `𝓕 ⊗ ⟨Crit f⟩`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`) is the twisted complex of the Barraud–Cornea
cocycle `m` of `S`.

`f` decreases strictly along every broken trajectory, so the trajectory space from `x` to `y` is
empty unless `f y < f x`, and `m x y = 0` as soon as `f x ≤ f y`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle_m_eq_zero_of_le`). Hence, for every real
`b`, the critical points below `b` span a subcomplex and those at or above `b` a quotient complex:

* the **sublevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelComplex`), the twisted complex of the entries of
  `m` between critical points below `b`;
* the **superlevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`), the twisted complex of the entries
  of `m` between critical points at or above `b`.

They form a short exact sequence `0 → 𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩ → 𝓕 ⊗ ⟨Crit f⟩ →
𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩ → 0` (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplex`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplex_shortExact`). Its homology long exact
sequence relates the DG Morse homology of the sublevel, that of `M`, and that of `M` relative to
the sublevel.

When `b` is a regular value, `W = {f ≤ b}` and `W' = {f ≥ b}` are compact manifolds with common
boundary the level `f⁻¹(b)`. Since `f` decreases along broken trajectories, the generators and the
trajectory spaces of the sublevel complex are the critical points and the broken trajectories of
`f` inside `W`, and those of the superlevel complex are the critical points and the broken
trajectories of `f` inside `W'`. These are the data of the absolute DG Morse complex of `W` and of
the relative DG Morse complex of `(W', ∂W')` of Barraud, Damian, Humilière and Oancea. Compact
manifolds with boundary that are not presented as a sublevel or a superlevel of a Morse function on
a closed manifold are not treated here.

These complexes do not depend on the chain system. A homotopy `T` of chain systems gives a
continuation cocycle between the Barraud–Cornea cocycles which does not raise `f` either
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaContinuationCocycle_ν_eq_zero_of_lt`), and which
under the Morse–Smale condition is the Kronecker symbol between critical points of nondecreasing
index (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaContinuationCocycle_ν_eq_one_of_le`). Its
restrictions are therefore invertible and give isomorphisms of sublevel and of superlevel
complexes (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelComplexIsoOfHomotopy`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexIsoOfHomotopy`), compatible with the
inclusion and the projection, so that the short exact sequences of homotopic chain systems are
isomorphic (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplexIsoOfHomotopy`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelComplex`: the DG Morse complex of the critical
  points below `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`: the DG Morse complex of the critical
  points at or above `b`.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplex`: the inclusion of the sublevel
  complex followed by the projection onto the superlevel complex.
* `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelComplexIsoOfHomotopy`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplexIsoOfHomotopy`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplexIsoOfHomotopy`: the continuation
  isomorphisms of a homotopy of chain systems.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplex_shortExact`: the sublevel complex,
  the DG Morse complex and the superlevel complex form a short exact sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 6.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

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

/-! ### The sublevel and superlevel complexes -/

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

/-- **The sublevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩`: the twisted complex of the entries
of the Barraud–Cornea cocycle between the critical points of `f` below `b`, the subcomplex of the
DG Morse complex they span. For a regular value `b`, its generators and trajectory spaces are the
critical points and broken trajectories of `f` inside the compact manifold with boundary
`{f ≤ b}`. -/
@[expose] def dgMorseSublevelComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | f x < b}
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
        (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

/-- **The superlevel DG Morse complex** `𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩`: the twisted complex of the entries
of the Barraud–Cornea cocycle between the critical points of `f` at or above `b`, the quotient of
the DG Morse complex by the sublevel complex. For a regular value `b`, its generators and
trajectory spaces are the critical points and broken trajectories of `f` inside the compact
manifold with boundary `{f ≥ b}`. -/
@[expose] def dgMorseSuperlevelComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  TwistingCocycle.twistedCochainComplex
    ((hX.barraudCorneaCocycle hf hdense hθ hc S).restrict {x : criticalPoints 𝓘(ℝ, E) f | b ≤ f x}
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
        (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
    𝓕.differential 𝓕.isDGRightModule

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)]

/-- **The short complex of the sublevel below `b`**: the inclusion of the sublevel DG Morse complex
into the DG Morse complex (extension by zero), followed by the projection onto the superlevel DG
Morse complex (restriction to the critical points at or above `b`). It is short exact
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelShortComplex_shortExact`). -/
@[expose] def dgMorseSublevelShortComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (hX.barraudCorneaCocycle hf hdense hθ hc S).actionShortComplex (act := fun x ↦ f x)
    (fun _ _ h ↦ hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S h.le)
    𝓕.isDGRightModule b

@[simp]
theorem dgMorseSublevelShortComplex_X₁ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).X₁ =
      hX.dgMorseSublevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseSublevelShortComplex_X₂ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).X₂ =
      hX.dgMorseComplex hf hdense hθ hc S 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseSublevelShortComplex_X₃ (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).X₃ =
      hX.dgMorseSuperlevelComplex hf hdense hθ hc S b 𝓕 :=
  (rfl)

@[simp]
theorem dgMorseSublevelShortComplex_f (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).f =
      (ContinuationCocycle.ofRestrict (hX.barraudCorneaCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | f x < b}
        (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)).continuationHom
        𝓕.isDGRightModule :=
  (rfl)

@[simp]
theorem dgMorseSublevelShortComplex_g (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).g =
      (ContinuationCocycle.toRestrict (hX.barraudCorneaCocycle hf hdense hθ hc S)
        (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero {x | b ≤ f x}
        (hX.barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)).continuationHom
        𝓕.isDGRightModule :=
  (rfl)

/-- **The sublevel, the whole and the superlevel DG Morse complexes form a short exact
sequence** `0 → 𝓕 ⊗ ⟨Crit f ∩ {f < b}⟩ → 𝓕 ⊗ ⟨Crit f⟩ → 𝓕 ⊗ ⟨Crit f ∩ {b ≤ f}⟩ → 0`. -/
theorem dgMorseSublevelShortComplex_shortExact (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).ShortExact :=
  TwistingCocycle.actionShortComplex_shortExact _ _ _ _

end Complexes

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

/-- **The sublevel continuation cocycle of a homotopy of chain systems**: the restriction of
`barraudCorneaContinuationCocycle T` to the critical points below `b`, a continuation cocycle
between the restrictions of the Barraud–Cornea cocycles. -/
def barraudCorneaSublevelContinuationCocycle :=
  (hX.barraudCorneaContinuationCocycle hf hdense hθ hc T).restrictSubcomplex _
    (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b) _
    (hX.barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S' b)
    (hX.barraudCorneaContinuationCocycle_ν_eq_zero_of_mem_setOf_lt hf hdense hθ hc T b)

@[simp]
theorem barraudCorneaSublevelContinuationCocycle_ν
    (x y : {x : criticalPoints 𝓘(ℝ, E) f | f x < b}) :
    (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).ν x y =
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

/-- The sublevel continuation cocycle of the zero homotopy is the Kronecker cocycle. -/
@[simp]
theorem barraudCorneaSublevelContinuationCocycle_refl :
    hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc
        (TwistingChainSystem.Homotopy.refl S) b =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ := by
  simp only [barraudCorneaSublevelContinuationCocycle, barraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.restrictSubcomplex_refl ..

/-- The superlevel continuation cocycle of the zero homotopy is the Kronecker cocycle. -/
@[simp]
theorem barraudCorneaSuperlevelContinuationCocycle_refl :
    hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc
        (TwistingChainSystem.Homotopy.refl S) b =
      .refl (loopChain_isDGAlgebra Y y₀ R).map_one_eq_zero _ := by
  simp only [barraudCorneaSuperlevelContinuationCocycle, barraudCorneaContinuationCocycle_refl]
  exact ContinuationCocycle.restrictQuotient_refl ..

/-- The sublevel continuation cocycle of a composite of homotopies of chain systems is the product
of their sublevel continuation cocycles. -/
@[simp]
theorem barraudCorneaSublevelContinuationCocycle_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') :
    hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b =
      (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).comp
        (loopChain_isDGAlgebra Y y₀ R)
        (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T' b) := by
  simp only [barraudCorneaSublevelContinuationCocycle, barraudCorneaContinuationCocycle_trans]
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
/-- **The sublevel continuation cocycle of a homotopy is invertible** under the Morse–Smale
condition: it is unitriangular for the order by index. -/
theorem isUnit_barraudCorneaSublevelContinuationCocycle :
    IsUnit (Matrix.of (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).ν) :=
  ContinuationCocycle.isUnit_of_eq_one_of_le _ fun x y hxy ↦ by
    rw [barraudCorneaSublevelContinuationCocycle_ν,
      hX.barraudCorneaContinuationCocycle_ν_eq_one_of_le hf hdense hθ hc hMS T
        (by exact_mod_cast hxy)]
    simp only [Matrix.one_apply, Subtype.val_inj]

include hMS in
/-- **The superlevel continuation cocycle of a homotopy is invertible** under the Morse–Smale
condition: it is unitriangular for the order by index. -/
theorem isUnit_barraudCorneaSuperlevelContinuationCocycle :
    IsUnit (Matrix.of (hX.barraudCorneaSuperlevelContinuationCocycle hf hdense hθ hc T b).ν) :=
  ContinuationCocycle.isUnit_of_eq_one_of_le _ fun x y hxy ↦ by
    rw [barraudCorneaSuperlevelContinuationCocycle_ν,
      hX.barraudCorneaContinuationCocycle_ν_eq_one_of_le hf hdense hθ hc hMS T
        (by exact_mod_cast hxy)]
    simp only [Matrix.one_apply, Subtype.val_inj]

/-- **The continuation isomorphism of sublevel DG Morse complexes** induced by a homotopy `T` from
the chain system `S` to `S'`, under the Morse–Smale condition: the continuation map of the
sublevel continuation cocycle of `T`. -/
def dgMorseSublevelComplexIsoOfHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSublevelComplex hf hdense hθ hc S b 𝓕 ≅
      hX.dgMorseSublevelComplex hf hdense hθ hc S' b 𝓕 :=
  (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).continuationIsoOfIsUnit
    (hX.isUnit_barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b hMS)
    𝓕.isDGRightModule

/-- The continuation isomorphism of sublevel complexes of a homotopy is the continuation map of its
sublevel continuation cocycle. -/
@[simp]
theorem dgMorseSublevelComplexIsoOfHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom =
      (hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).continuationHom
        𝓕.isDGRightModule :=
  ContinuationCocycle.continuationIsoOfIsUnit_hom ..

/-- The inverse of the continuation isomorphism of sublevel complexes of a homotopy is the
continuation map of the inverse matrix of its sublevel continuation cocycle. -/
@[simp]
theorem dgMorseSublevelComplexIsoOfHomotopy_inv (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).inv =
      ContinuationCocycle.continuationHom
        ((hX.barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b).inverse
          (loopChain_isDGAlgebra Y y₀ R)
          ↑(hX.isUnit_barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b hMS).unit⁻¹
          (hX.isUnit_barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b
            hMS).mul_val_inv
          (hX.isUnit_barraudCorneaSublevelContinuationCocycle hf hdense hθ hc T b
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

/-- The continuation isomorphism of sublevel complexes of the zero homotopy is the identity. -/
@[simp]
theorem dgMorseSublevelComplexIsoOfHomotopy_refl (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc (TwistingChainSystem.Homotopy.refl S) b
      hMS 𝓕 = Iso.refl _ := by
  ext : 1
  rw [dgMorseSublevelComplexIsoOfHomotopy_hom, barraudCorneaSublevelContinuationCocycle_refl,
    ContinuationCocycle.continuationHom_refl, Iso.refl_hom]
  -- `dgMorseSublevelComplex` is by definition the twisted complex, so the two identities agree.
  rfl

/-- The continuation isomorphism of superlevel complexes of the zero homotopy is the identity. -/
@[simp]
theorem dgMorseSuperlevelComplexIsoOfHomotopy_refl (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc (TwistingChainSystem.Homotopy.refl S)
      b hMS 𝓕 = Iso.refl _ := by
  ext : 1
  rw [dgMorseSuperlevelComplexIsoOfHomotopy_hom, barraudCorneaSuperlevelContinuationCocycle_refl,
    ContinuationCocycle.continuationHom_refl, Iso.refl_hom]
  -- `dgMorseSuperlevelComplex` is by definition the twisted complex, so the two identities agree.
  rfl

/-- **The continuation isomorphisms of sublevel complexes compose**: the continuation isomorphism
of a composite of homotopies is the composite of their continuation isomorphisms. -/
@[simp]
theorem dgMorseSublevelComplexIsoOfHomotopy_trans
    {S'' : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
    (T' : S'.Homotopy S'') (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc
        (T.trans T' (hX.morseBrokenTrajectorySpaceComp_assoc hc)) b hMS 𝓕 =
      hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕 ≪≫
        hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T' b hMS 𝓕 := by
  ext : 1
  rw [dgMorseSublevelComplexIsoOfHomotopy_hom, barraudCorneaSublevelContinuationCocycle_trans,
    ContinuationCocycle.continuationHom_comp, Iso.trans_hom,
    dgMorseSublevelComplexIsoOfHomotopy_hom, dgMorseSublevelComplexIsoOfHomotopy_hom]
  -- The two sides compose the same maps, in the category of twisted complexes on the left and
  -- through `dgMorseSublevelComplex`, by definition the twisted complex, on the right.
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
  -- through `dgMorseSuperlevelComplex`, by definition the twisted complex, on the right.
  rfl

/-- The continuation isomorphism of sublevel complexes commutes with the inclusions into the DG
Morse complexes and the continuation isomorphism of the DG Morse complexes. -/
@[reassoc]
theorem dgMorseSublevelComplexIsoOfHomotopy_hom_comp_f (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom ≫
        (hX.dgMorseSublevelShortComplex hf hdense hθ hc S' b 𝓕).f =
      (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).f ≫
        (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕).hom := by
  rw [dgMorseSublevelComplexIsoOfHomotopy_hom, dgMorseComplexIsoOfHomotopy_hom]
  exact (ContinuationCocycle.ofRestrict_continuationHom_comp ..).symm

/-- The continuation isomorphism of superlevel complexes commutes with the projections from the DG
Morse complexes and the continuation isomorphism of the DG Morse complexes. -/
@[reassoc]
theorem dgMorseComplexIsoOfHomotopy_hom_comp_g (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕).hom ≫
        (hX.dgMorseSublevelShortComplex hf hdense hθ hc S' b 𝓕).g =
      (hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕).g ≫
        (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕).hom := by
  rw [dgMorseSuperlevelComplexIsoOfHomotopy_hom, dgMorseComplexIsoOfHomotopy_hom]
  exact (ContinuationCocycle.toRestrict_continuationHom_comp ..).symm

/-- **The continuation isomorphism of the short exact sequences of the sublevel below `b`**
induced by a homotopy `T` from the chain system `S` to `S'`, under the Morse–Smale condition:
the continuation isomorphisms of the sublevel, whole and superlevel DG Morse complexes, which
commute with the inclusions and the projections. -/
@[simps! hom_τ₁ hom_τ₂ hom_τ₃]
def dgMorseSublevelShortComplexIsoOfHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseSublevelShortComplex hf hdense hθ hc S b 𝓕 ≅
      hX.dgMorseSublevelShortComplex hf hdense hθ hc S' b 𝓕 :=
  ShortComplex.isoMk (hX.dgMorseSublevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseComplexIsoOfHomotopy hf hdense hθ hc hMS T 𝓕)
    (hX.dgMorseSuperlevelComplexIsoOfHomotopy hf hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseSublevelComplexIsoOfHomotopy_hom_comp_f hf hdense hθ hc T b hMS 𝓕)
    (hX.dgMorseComplexIsoOfHomotopy_hom_comp_g hf hdense hθ hc T b hMS 𝓕)

end Invariance

end IsAdaptedPseudoGradient

end TauCeti
