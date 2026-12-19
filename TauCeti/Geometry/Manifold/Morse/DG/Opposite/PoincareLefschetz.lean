/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.PoincareDuality
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel

/-!
# Chain-level Poincaré–Lefschetz duality for sublevels in DG Morse homology

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
pseudo-gradient adapted to `f`, `S` a twisting chain system on the trajectory spaces of `X`, graded
by the Morse index of `f`, and `b` a real number. For a regular value `b`, the sublevel
`W = {f ≤ b}` and the superlevel `W' = {f ≥ b}` are compact manifolds with common boundary
`f⁻¹(b)`, and Lefschetz duality reads `H_k(W, ∂W) ≅ H^{n-k}(W)` and `H_k(W') ≅ H^{n-k}(W', ∂W')`.
This file proves both at chain level, with coefficients in a DG local system `𝓕`, and assembles
them with Poincaré duality into an isomorphism of the short exact sequences of the pairs.

**The cochain side.** The Barraud–Cornea cochain cocycle of `S`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle`) runs up `f`: its entry from `y`
to `x` vanishes unless `f y < f x`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle_m_eq_zero_of_le`). So the critical
points above `b` span a subcomplex of the DG Morse cochain complex, the **strict superlevel DG Morse
cochain complex** (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`), the
cochains of `M` relative to `W`, and those at or below `b` span the quotient, the **sublevel DG
Morse cochain complex** (`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`), the
cochains of `W`. They form a short exact sequence
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainShortComplex_shortExact`).

**The chain side.** For `-f` and the backward reading `negMorseTwistingChainSystem S` of `S`, the
critical points with `-f < -b`, that is `f > b`, span the strict sublevel DG Morse complex of `-f`
at `-b` (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelComplex`), whose trajectories lie in
`W'`, and those with `-b ≤ -f`, that is `f ≤ b`, span its superlevel complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelComplex`), the DG Morse complex of `W` relative
to its boundary for the function `-f`.

**Duality.** Chain-level Poincaré duality
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`) identifies the DG Morse complex of
`-f` with the DG Morse cochain complex of `f` shifted by `n`, through the identity of the
coefficients times `(-1)^(n k)` in degree `k`. It matches the generators on the two sides of `b`,
so it restricts to

* `C_*(-f; 𝓕)|_{f > b} ≅ C^{n - *}(f; 𝓕)|_{f > b}`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelPoincareLefschetzIso`), the chain-level
  form of `H_k(W') ≅ H^{n-k}(W', ∂W')`;
* `C_*(-f; 𝓕)|_{f ≤ b} ≅ C^{n - *}(f; 𝓕)|_{f ≤ b}`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelPoincareLefschetzIso`), the chain-level form of
  `H_k(W, ∂W) ≅ H^{n-k}(W)`.

Both are again the identity of the coefficients times `(-1)^(n k)` in degree `k`
(`twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_hom_f_apply` and
`twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`), and together with Poincaré duality they form an isomorphism
between the short exact sequence of the strict sublevel of `-f` at `-b` and the shifted short exact
sequence of the strict superlevel cochains of `f` at `b`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexPoincareLefschetzIso`). Through
`HomologicalComplex.HomologySequence.δ_naturality`, such an isomorphism makes the duality
isomorphisms commute with the connecting maps of the two homology long exact sequences. On homology
the two restrictions give `H_{-k}` of the complexes of `-f` as `H^{n+k}` of the cochain complexes of
`f` (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelPoincareLefschetzHomologyIso`,
`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelPoincareLefschetzHomologyIso`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSuperlevelCochainComplex`, `dgMorseSublevelCochainComplex`: the DG Morse cochain
  complexes of the critical points above `b` and at or below `b`.
* `dgMorseStrictSuperlevelCochainShortComplex`: the inclusion of the first followed by the
  projection onto the second.
* `dgMorseStrictSublevelPoincareLefschetzIso`, `dgMorseSuperlevelPoincareLefschetzIso`: the
  restrictions of chain-level Poincaré duality to the two sides of `b`, with their forms on
  homology `dgMorseStrictSublevelPoincareLefschetzHomologyIso` and
  `dgMorseSuperlevelPoincareLefschetzHomologyIso`.
* `dgMorseStrictSublevelShortComplexPoincareLefschetzIso`: duality as an isomorphism of short
  exact sequences.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 9.
-/

public section

noncomputable section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The critical points of `-f` on the two sides of `-b` -/

section Equiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℝ}

variable (f) in
/-- The critical points of `-f` below `-b` are the critical points of `f` above `b`. -/
def criticalPointsLtNegEquiv (b : ℝ) :
    {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} ≃ {x : criticalPoints 𝓘(ℝ, E) f | b < f x} :=
  (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff

variable (f) in
/-- The critical points of `-f` at or above `-b` are the critical points of `f` at or below `b`. -/
def criticalPointsLeNegEquiv (b : ℝ) :
    {x : criticalPoints 𝓘(ℝ, E) (-f) | -b ≤ (-f) x} ≃ {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} :=
  (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff

/-- `TauCeti.criticalPointsLtNegEquiv` does not move the critical point. -/
@[simp]
theorem coe_criticalPointsLtNegEquiv_apply (b : ℝ)
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b}) :
    (criticalPointsLtNegEquiv f b x : criticalPoints 𝓘(ℝ, E) f) =
      Set.equivOfEq criticalPoints_neg x :=
  (rfl)

/-- The inverse of `TauCeti.criticalPointsLtNegEquiv` does not move the critical point. -/
@[simp]
theorem coe_criticalPointsLtNegEquiv_symm_apply (b : ℝ)
    (x : {x : criticalPoints 𝓘(ℝ, E) f | b < f x}) :
    ((criticalPointsLtNegEquiv f b).symm x : criticalPoints 𝓘(ℝ, E) (-f)) =
      (Set.equivOfEq criticalPoints_neg).symm x :=
  (rfl)

/-- `TauCeti.criticalPointsLeNegEquiv` does not move the critical point. -/
@[simp]
theorem coe_criticalPointsLeNegEquiv_apply (b : ℝ)
    (x : {x : criticalPoints 𝓘(ℝ, E) (-f) | -b ≤ (-f) x}) :
    (criticalPointsLeNegEquiv f b x : criticalPoints 𝓘(ℝ, E) f) =
      Set.equivOfEq criticalPoints_neg x :=
  (rfl)

/-- The inverse of `TauCeti.criticalPointsLeNegEquiv` does not move the critical point. -/
@[simp]
theorem coe_criticalPointsLeNegEquiv_symm_apply (b : ℝ)
    (x : {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}) :
    ((criticalPointsLeNegEquiv f b).symm x : criticalPoints 𝓘(ℝ, E) (-f)) =
      (Set.equivOfEq criticalPoints_neg).symm x :=
  (rfl)

end Equiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]

/-! ### The sublevel and superlevel DG Morse cochain complexes -/

section Cochain

/-- **The Barraud–Cornea cochain cocycle runs up `f`**: its entry from `y` to `x` vanishes unless
`f y < f x`, since the trajectory spaces from `x` down to `y` are then empty. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_le {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {y x : criticalPoints 𝓘(ℝ, E) f} (hxy : f x ≤ f y) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 := by
  rw [barraudCorneaCochainCocycle_m, hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S hxy]
  simp

variable (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) (b : ℝ)

/-- The Barraud–Cornea cochain cocycle never leaves the critical points above `b`. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt :
    ∀ y x, y ∈ {x : criticalPoints 𝓘(ℝ, E) f | b < f x} →
      x ∉ {x : criticalPoints 𝓘(ℝ, E) f | b < f x} →
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 :=
  fun _ _ hy hx ↦
    hX.barraudCorneaCochainCocycle_m_eq_zero_of_le hf hdense hθ hc S ((not_lt.1 hx).trans hy.le)

/-- The Barraud–Cornea cochain cocycle never enters the critical points at or below `b` from
outside. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le :
    ∀ y x, y ∉ {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} →
      x ∈ {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} →
        (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 :=
  fun _ _ hy hx ↦
    hX.barraudCorneaCochainCocycle_m_eq_zero_of_le hf hdense hθ hc S (hx.trans (not_le.1 hy).le)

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


/-! ### Poincaré–Lefschetz duality -/

section Duality

variable [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R) (b : ℝ)

/-- On a set of critical points of `-f` that both cocycles can be restricted to, the restriction of
the Barraud–Cornea cocycle of `negMorseTwistingChainSystem S`, graded by the Morse index of `-f`,
is the restriction of that of `negTwistingChainSystem S`, graded by `-ind`, regraded by the
dimension. -/
private theorem restrict_barraudCorneaCocycle_negMorseTwistingChainSystem
    (s : Set (criticalPoints 𝓘(ℝ, E) (-f))) [DecidablePred (· ∈ s)] {h₁ h₂} :
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).restrict s h₁ =
      (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negTwistingChainSystem hf hc S)).restrict s h₂).regrade (Module.finrank ℝ E)
        fun x ↦ hf.natCast_manifoldMorseIndex_neg_eq_neg_add_finrank x :=
  TwistingCocycle.ext fun x y ↦ by
    rw [TwistingCocycle.restrict_m]
    refine (congrFun (congrFun (congrArg TwistingCocycle.m
      (hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S)) x) y).trans ?_
    simp only [TwistingCocycle.regrade_m, TwistingCocycle.restrict_m]

/-- **Poincaré–Lefschetz duality above `b`.** The strict sublevel DG Morse complex of `-f` at
`-b`, of the backward reading `negMorseTwistingChainSystem S`, on the critical points with
`f > b`, is isomorphic to the strict superlevel DG Morse cochain complex of `f` at `b`, shifted by
the dimension `n` of `M`. For a regular value `b` this is the chain-level form of
`H_k({f ≥ b}) ≅ H^{n-k}({f ≥ b}, f⁻¹(b))`. In degree `k` the isomorphism is the identity of the
coefficients times `(-1)^(n k)`
(`twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_hom_f_apply`). -/
noncomputable def dgMorseStrictSublevelPoincareLefschetzIso (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseStrictSublevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕 ≅
      (hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕)⟦(Module.finrank ℝ E :
        ℤ)⟧ := by
  classical
  -- The restriction of the cocycle of `-f` graded by its Morse index is the restriction of the
  -- cocycle of the backward reading graded by `-ind`, regraded by the dimension; the regrading
  -- shifts the twisted complex, and the critical points of `-f` below `-b` are relabelled as those
  -- of `f` above `b`, carrying the entries to those of the cochain cocycle.
  refine eqToIso (congrArg (TwistingCocycle.twistedCochainComplex · 𝓕.differential
      𝓕.isDGRightModule) (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ
        hc S _ (h₂ := TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
          (TwistingCocycle.m_eq_zero_of_mem_setOf_lt _
            (act := fun x : criticalPoints 𝓘(ℝ, E) (-f) ↦ (-f) x)
            fun _ _ h ↦ (hX.neg hf).barraudCorneaCocycle_m_eq_zero_of_le hf.neg _ _ _ _ h.le)))) ≪≫
    TwistingCocycle.twistedCochainComplexRegradeIso _ 𝓕 _ _ ≪≫
    (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)).mapIso
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv
        (mQ := (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
          ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero
            (hX.barraudCorneaCochainCocycle_m_eq_zero_of_mem_setOf_lt hf hdense hθ hc S b)))
        (criticalPointsLtNegEquiv f b) (fun _ ↦ rfl) (fun x y ↦ ?_) 𝓕.isDGRightModule)
  rw [TwistingCocycle.restrict_m, TwistingCocycle.restrict_m, barraudCorneaCochainCocycle_def,
    TwistingCocycle.map_m, coe_criticalPointsLtNegEquiv_apply, coe_criticalPointsLtNegEquiv_apply,
    hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S]

/-- **The components of Poincaré–Lefschetz duality above `b`.** In degree `k`,
`dgMorseStrictSublevelPoincareLefschetzIso` sends a family `g` on the critical points of `-f`
below `-b` to the family `(-1)^(n k) • g` on the same points, the critical points of `f` above
`b`, in degree `k + n` of the strict superlevel DG Morse cochain complex. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_hom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.neg hf).dgMorseStrictSublevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)
        (((hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom.f k).hom g) :
          {x : criticalPoints 𝓘(ℝ, E) f | b < f x} → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g :
          {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} → 𝓕) ∘
            (criticalPointsLtNegEquiv f b).symm) := by
  classical
  rw [dgMorseStrictSublevelPoincareLefschetzIso, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    _ _ _ _ _ _).trans ?_
  rw [← Pi.smul_comp]
  refine congrArg (· ∘ (criticalPointsLtNegEquiv f b).symm) ?_
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply
    _ 𝓕 _ _ k _).trans ?_
  exact congrArg (((Module.finrank ℝ E : ℤ) * k).negOnePow • ·)
    (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
      (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _)
      𝓕.isDGRightModule k g)

/-- **The inverse components of Poincaré–Lefschetz duality above `b`.** In degree `k`, the inverse
of `dgMorseStrictSublevelPoincareLefschetzIso` sends a family `g` on the critical points of `f`
above `b`, in degree `k + n` of the strict superlevel DG Morse cochain complex, to the family
`(-1)^(n k) • g` on the critical points of `-f` below `-b`. -/
theorem twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_inv_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕)⟦(Module.finrank ℝ E :
      ℤ)⟧).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).inv.f k).hom g) :
          {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E) g :
          {x : criticalPoints 𝓘(ℝ, E) f | b < f x} → 𝓕) ∘ criticalPointsLtNegEquiv f b) := by
  classical
  rw [dgMorseStrictSublevelPoincareLefschetzIso, Iso.trans_inv, Iso.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _).symm
    𝓕.isDGRightModule k _).trans ?_
  rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  exact congrArg _
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply
      _ _ _ _ _ _)

/-- **Poincaré–Lefschetz duality below `b`.** The superlevel DG Morse complex of `-f` at `-b`, of
the backward reading `negMorseTwistingChainSystem S`, on the critical points with `f ≤ b`, is
isomorphic to the sublevel DG Morse cochain complex of `f` at `b`, shifted by the dimension `n` of
`M`. For a regular value `b` this is the chain-level form of
`H_k({f ≤ b}, f⁻¹(b)) ≅ H^{n-k}({f ≤ b})`. In degree `k` the isomorphism is the identity of the
coefficients times `(-1)^(n k)`
(`twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply`). -/
noncomputable def dgMorseSuperlevelPoincareLefschetzIso (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseSuperlevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕 ≅
      (hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕)⟦(Module.finrank ℝ E : ℤ)⟧ := by
  classical
  -- The restriction of the cocycle of `-f` graded by its Morse index is the restriction of the
  -- cocycle of the backward reading graded by `-ind`, regraded by the dimension; the regrading
  -- shifts the twisted complex, and the critical points of `-f` at or above `-b` are relabelled as
  -- those of `f` at or below `b`, carrying the entries to those of the cochain cocycle.
  refine eqToIso (congrArg (TwistingCocycle.twistedCochainComplex · 𝓕.differential
      𝓕.isDGRightModule) (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ
        hc S _ (h₂ := TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
          (TwistingCocycle.m_eq_zero_of_notMem_setOf_le _
            (act := fun x : criticalPoints 𝓘(ℝ, E) (-f) ↦ (-f) x)
            fun _ _ h ↦ (hX.neg hf).barraudCorneaCocycle_m_eq_zero_of_le hf.neg _ _ _ _ h.le)))) ≪≫
    TwistingCocycle.twistedCochainComplexRegradeIso _ 𝓕 _ _ ≪≫
    (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)).mapIso
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv
        (mQ := (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b}
          ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).mul_eq_zero_of_forall_eq_zero'
            (hX.barraudCorneaCochainCocycle_m_eq_zero_of_notMem_setOf_le hf hdense hθ hc S b)))
        (criticalPointsLeNegEquiv f b) (fun _ ↦ rfl) (fun x y ↦ ?_) 𝓕.isDGRightModule)
  rw [TwistingCocycle.restrict_m, TwistingCocycle.restrict_m, barraudCorneaCochainCocycle_def,
    TwistingCocycle.map_m, coe_criticalPointsLeNegEquiv_apply, coe_criticalPointsLeNegEquiv_apply,
    hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S]

/-- **The components of Poincaré–Lefschetz duality below `b`.** In degree `k`,
`dgMorseSuperlevelPoincareLefschetzIso` sends a family `g` on the critical points of `-f` at or
above `-b` to the family `(-1)^(n k) • g` on the same points, the critical points of `f` at or
below `b`, in degree `k + n` of the sublevel DG Morse cochain complex. -/
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.neg hf).dgMorseSuperlevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)
        (((hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom.f k).hom g) :
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g :
          {x : criticalPoints 𝓘(ℝ, E) (-f) | -b ≤ (-f) x} → 𝓕) ∘
            (criticalPointsLeNegEquiv f b).symm) := by
  classical
  rw [dgMorseSuperlevelPoincareLefschetzIso, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    _ _ _ _ _ _).trans ?_
  rw [← Pi.smul_comp]
  refine congrArg (· ∘ (criticalPointsLeNegEquiv f b).symm) ?_
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply
    _ 𝓕 _ _ k _).trans ?_
  exact congrArg (((Module.finrank ℝ E : ℤ) * k).negOnePow • ·)
    (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
      (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _)
      𝓕.isDGRightModule k g)

/-- **The inverse components of Poincaré–Lefschetz duality below `b`.** In degree `k`, the inverse
of `dgMorseSuperlevelPoincareLefschetzIso` sends a family `g` on the critical points of `f` at or
below `b`, in degree `k + n` of the sublevel DG Morse cochain complex, to the family
`(-1)^(n k) • g` on the critical points of `-f` at or above `-b`. -/
theorem twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_inv_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕)⟦(Module.finrank ℝ E :
      ℤ)⟧).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).inv.f k).hom g) :
          {x : criticalPoints 𝓘(ℝ, E) (-f) | -b ≤ (-f) x} → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E) g :
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} → 𝓕) ∘ criticalPointsLeNegEquiv f b) := by
  classical
  rw [dgMorseSuperlevelPoincareLefschetzIso, Iso.trans_inv, Iso.trans_inv,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _).symm
    𝓕.isDGRightModule k _).trans ?_
  rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply]
  dsimp only [Functor.mapIso]
  rw [CochainComplex.shiftFunctor_map_f']
  exact congrArg _
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply
      _ _ _ _ _ _)

/-- **Poincaré–Lefschetz duality above `b` on homology.** The homology in degree `k` of the
strict sublevel DG Morse complex of `-f` at `-b` is the cohomology in degree `n + k` of the strict
superlevel DG Morse cochain complex of `f` at `b`, for `n` the dimension of `M`. For a regular
value `b` this is `H_{-k}({f ≥ b}) ≅ H^{n+k}({f ≥ b}, f⁻¹(b))`, read in the cohomological indexing
of `CochainComplex`. -/
noncomputable def dgMorseStrictSublevelPoincareLefschetzHomologyIso (𝓕 : DGLocalSystem Y y₀ R)
    (k : ℤ) :
    ((hX.neg hf).dgMorseStrictSublevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕).homology k ≅
      (hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕).homology
        (Module.finrank ℝ E + k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftIso
      (Module.finrank ℝ E : ℤ) k _ rfl).app _

/-- `dgMorseStrictSublevelPoincareLefschetzHomologyIso` sends the class of a cycle in degree `k`
to the class of its image under `dgMorseStrictSublevelPoincareLefschetzIso`, read as a cycle in
degree `n + k` (`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
theorem homologyπ_dgMorseStrictSublevelPoincareLefschetzHomologyIso_hom
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyπ _ k ≫
        (hX.dgMorseStrictSublevelPoincareLefschetzHomologyIso hf hdense hθ hc S b 𝓕 k).hom =
      HomologicalComplex.cyclesMap
          (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom k ≫
        ((hX.dgMorseStrictSuperlevelCochainComplex hf hdense hθ hc S b 𝓕).shiftCyclesIso
          (Module.finrank ℝ E) k _ rfl).hom ≫
        HomologicalComplex.homologyπ _ (Module.finrank ℝ E + k) := by
  rw [dgMorseStrictSublevelPoincareLefschetzHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]

/-- **Poincaré–Lefschetz duality below `b` on homology.** The homology in degree `k` of the
superlevel DG Morse complex of `-f` at `-b` is the cohomology in degree `n + k` of the sublevel DG
Morse cochain complex of `f` at `b`, for `n` the dimension of `M`. For a regular value `b` this is
`H_{-k}({f ≤ b}, f⁻¹(b)) ≅ H^{n+k}({f ≤ b})`, read in the cohomological indexing of
`CochainComplex`. -/
noncomputable def dgMorseSuperlevelPoincareLefschetzHomologyIso (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    ((hX.neg hf).dgMorseSuperlevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕).homology k ≅
      (hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕).homology
        (Module.finrank ℝ E + k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftIso
      (Module.finrank ℝ E : ℤ) k _ rfl).app _

/-- `dgMorseSuperlevelPoincareLefschetzHomologyIso` sends the class of a cycle in degree `k` to the
class of its image under `dgMorseSuperlevelPoincareLefschetzIso`, read as a cycle in degree
`n + k` (`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
theorem homologyπ_dgMorseSuperlevelPoincareLefschetzHomologyIso_hom
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyπ _ k ≫
        (hX.dgMorseSuperlevelPoincareLefschetzHomologyIso hf hdense hθ hc S b 𝓕 k).hom =
      HomologicalComplex.cyclesMap
          (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom k ≫
        ((hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕).shiftCyclesIso
          (Module.finrank ℝ E) k _ rfl).hom ≫
        HomologicalComplex.homologyπ _ (Module.finrank ℝ E + k) := by
  rw [dgMorseSuperlevelPoincareLefschetzHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]

/-- **Poincaré–Lefschetz duality of the pair sequences.** Chain-level Poincaré duality and its
restrictions to the two sides of `b` form an isomorphism from the short exact sequence of the
strict sublevel of `-f` at `-b`,
`0 → C_*(-f; 𝓕)|_{f > b} → C_*(-f; 𝓕) → C_*(-f; 𝓕)|_{f ≤ b} → 0`, to the short exact sequence of
the strict superlevel cochains of `f` at `b`,
`0 → C^*(f; 𝓕)|_{f > b} → C^*(f; 𝓕) → C^*(f; 𝓕)|_{f ≤ b} → 0`, shifted by the dimension `n` of
`M`. -/
noncomputable def dgMorseStrictSublevelShortComplexPoincareLefschetzIso
    [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f))]
    (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseStrictSublevelShortComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕 ≅
      (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).map
        (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)) := by
  refine ShortComplex.isoMk (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕)
    (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕)
    (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕) ?_ ?_
  · refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)).injective
      (Subtype.ext ?_)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      ShortComplex.map_f, dgMorseStrictSuperlevelCochainShortComplex_f]
    refine (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule _ _).trans ?_
    refine Eq.trans ?_ (twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hX hf
      hdense hθ hc S 𝓕 k _).symm
    refine Eq.trans ?_ (congrArg (fun F ↦ ((Module.finrank ℝ E : ℤ) * k).negOnePow •
      (F ∘ (Set.equivOfEq criticalPoints_neg).symm))
      (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule k g)).symm
    refine (congrArg (continuationMap R 𝓕 _)
      (twistedCochainComplexXEquiv_dgMorseStrictSublevelPoincareLefschetzIso_hom_f_apply hX hf
        hdense hθ hc S b 𝓕 k g)).trans ?_
    funext y
    simp only [ContinuationCocycle.continuationMap_ofRestrict_apply, Function.comp_apply,
      Pi.smul_apply]
    by_cases hy : y ∈ {x : criticalPoints 𝓘(ℝ, E) f | b < f x}
    · have hy' : (Set.equivOfEq criticalPoints_neg).symm y ∈
          {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} := neg_lt_neg_iff.2 hy
      simp only [hy, hy', ↓reduceDIte]
      rw [Subtype.ext (a2 := ⟨_, hy'⟩) (coe_criticalPointsLtNegEquiv_symm_apply b ⟨y, hy⟩)]
    · have hy' : (Set.equivOfEq criticalPoints_neg).symm y ∉
          {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} := fun h ↦ hy (neg_lt_neg_iff.1 h)
      simp only [hy, hy', ↓reduceDIte, smul_zero]
  · refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
    refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)).injective
      (Subtype.ext ?_)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      ShortComplex.map_g, dgMorseStrictSuperlevelCochainShortComplex_g]
    refine (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule _ _).trans ?_
    refine Eq.trans ?_
      (twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply hX hf hdense hθ
        hc S b 𝓕 k _).symm
    refine Eq.trans ?_ (congrArg (fun F ↦ ((Module.finrank ℝ E : ℤ) * k).negOnePow •
      (F ∘ (criticalPointsLeNegEquiv f b).symm))
      (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule k g)).symm
    refine (congrArg (continuationMap R 𝓕 _)
      (twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hX hf hdense hθ hc S 𝓕 k
        g)).trans ?_
    funext y
    simp only [ContinuationCocycle.continuationMap_toRestrict_apply, Function.comp_apply,
      Pi.smul_apply, coe_criticalPointsLeNegEquiv_symm_apply]

end Duality

end IsAdaptedPseudoGradient

end TauCeti
