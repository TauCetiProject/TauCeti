/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Opposite.Poincare.Duality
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

**The cochain side.** The critical points of `f` above `b` span the strict superlevel DG Morse
cochain complex (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSuperlevelCochainComplex`), the
cochains of `M` relative to `W`, and those at or below `b` the sublevel DG Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.dgMorseSublevelCochainComplex`), the cochains of `W`; they form a
short exact sequence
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
coefficients times `(-1)^(n k)` in degree `k`. It matches the generators, so it restricts to every
set of critical points to which both the Barraud–Cornea cocycle of `-f` and the cochain cocycle of
`f` can be restricted (`TauCeti.IsAdaptedPseudoGradient.dgMorseRestrictPoincareLefschetzIso`), again
as the identity of the coefficients times `(-1)^(n k)` in degree `k`
(`twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`), with its form on homology
(`TauCeti.IsAdaptedPseudoGradient.dgMorseRestrictPoincareLefschetzHomologyIso`) identifying `H_{-k}`
of the complex of `-f` with `H^{n+k}` of the cochain complex of `f`. On the two sides of `b` this
gives

* `C_*(-f; 𝓕)|_{f > b} ≅ C^{n - *}(f; 𝓕)|_{f > b}`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelPoincareLefschetzIso`), the chain-level
  form of `H_k(W') ≅ H^{n-k}(W', ∂W')`;
* `C_*(-f; 𝓕)|_{f ≤ b} ≅ C^{n - *}(f; 𝓕)|_{f ≤ b}`
  (`TauCeti.IsAdaptedPseudoGradient.dgMorseSuperlevelPoincareLefschetzIso`), the chain-level form of
  `H_k(W, ∂W) ≅ H^{n-k}(W)`.

Together with Poincaré duality they form an isomorphism between the short exact sequence of the
strict sublevel of `-f` at `-b` and the shifted short exact sequence of the strict superlevel
cochains of `f` at `b`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseStrictSublevelShortComplexPoincareLefschetzIso`). Through
`HomologicalComplex.HomologySequence.δ_naturality`, such an isomorphism makes the duality
isomorphisms commute with the connecting maps of the two homology long exact sequences.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseRestrictPoincareLefschetzIso`: the restriction of chain-level Poincaré duality to a set
  of critical points, with its form on homology `dgMorseRestrictPoincareLefschetzHomologyIso`.
* `dgMorseStrictSublevelPoincareLefschetzIso`, `dgMorseSuperlevelPoincareLefschetzIso`: the
  restrictions to the two sides of `b`.
* `dgMorseStrictSublevelShortComplexPoincareLefschetzIso`: duality as an isomorphism of short
  exact sequences.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `dgMorseStrictSublevelPoincareLefschetzIso_hom_comp_f`,
  `dgMorsePoincareDualityIso_hom_comp_g`: the duality isomorphisms commute with the inclusions and
  the projections of the two pair sequences.
* `dgMorseRestrictPoincareLefschetzIso_hom_naturality`,
  `dgMorseRestrictPoincareLefschetzHomologyIso_hom_naturality`,
  `dgMorseStrictSublevelPoincareLefschetzIso_hom_naturality`,
  `dgMorseSuperlevelPoincareLefschetzIso_hom_naturality`: the duality isomorphisms are natural in
  the DG local system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapter 9.
-/

public section

noncomputable section

open Set CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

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
  [Fintype (criticalPoints 𝓘(ℝ, E) (-f))]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-! ### Poincaré–Lefschetz duality on a set of critical points -/

section Restrict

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
    rw [TwistingCocycle.restrict_m, hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ
      hc S, TwistingCocycle.regrade_m, TwistingCocycle.regrade_m, TwistingCocycle.restrict_m]

variable (t : Set (criticalPoints 𝓘(ℝ, E) (-f))) [DecidablePred (· ∈ t)]
  (s : Set (criticalPoints 𝓘(ℝ, E) f)) [DecidablePred (· ∈ s)]
  (hts : ∀ x, x ∈ t ↔ Set.equivOfEq criticalPoints_neg x ∈ s)
  (ht : ∀ x y z, x ∈ t → z ∈ t → y ∉ t →
    ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).m x y *
      ((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).m y z = 0)
  (hs : ∀ x y z, x ∈ s → z ∈ s → y ∉ s →
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m x y *
      (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y z = 0)

/-- **Poincaré–Lefschetz duality on a set of critical points.** Let `t` be a set of critical points
of `-f` and `s` the same points read as critical points of `f`, such that the Barraud–Cornea
cocycle of the backward reading `negMorseTwistingChainSystem S` can be restricted to `t` and the
Barraud–Cornea cochain cocycle of `S` to `s`. Chain-level Poincaré duality
(`TauCeti.IsAdaptedPseudoGradient.dgMorsePoincareDualityIso`) restricts to an isomorphism from the
twisted complex of the first restriction to that of the second, shifted by the dimension `n` of
`M`. In degree `k` it is the identity of the coefficients times `(-1)^(n k)`
(`twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply`). -/
noncomputable def dgMorseRestrictPoincareLefschetzIso (𝓕 : DGLocalSystem Y y₀ R) :
    TwistingCocycle.twistedCochainComplex
        (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).restrict t ht)
        𝓕.differential 𝓕.isDGRightModule ≅
      (TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs)
        𝓕.differential 𝓕.isDGRightModule)⟦(Module.finrank ℝ E : ℤ)⟧ := by
  classical
  -- The restriction of the cocycle of `-f` graded by its Morse index is the restriction of the
  -- cocycle of the backward reading graded by `-ind`, regraded by the dimension; the regrading
  -- shifts the twisted complex, and the points of `t` are relabelled as those of `s`, carrying the
  -- entries to those of the cochain cocycle.
  refine eqToIso (congrArg (TwistingCocycle.twistedCochainComplex · 𝓕.differential
      𝓕.isDGRightModule) (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ
        hc S t (h₂ := fun x y z hx hz hy ↦ ?_))) ≪≫
    TwistingCocycle.twistedCochainComplexRegradeIso _ 𝓕 _ _ ≪≫
    (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)).mapIso
      (TwistingCocycle.twistedCochainComplexIsoOfEquiv
        (mQ := (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs)
        ((Set.equivOfEq criticalPoints_neg).subtypeEquiv hts) (fun _ ↦ rfl) (fun x y ↦ ?_)
        𝓕.isDGRightModule)
  · have h := ht x y z hx hz hy
    rwa [hX.barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S,
      TwistingCocycle.regrade_m] at h
  · simp only [TwistingCocycle.restrict_m, barraudCorneaCochainCocycle_def, TwistingCocycle.map_m,
      Equiv.subtypeEquiv_apply, hX.barraudCorneaCocycle_negTwistingChainSystem_m hf hdense hθ hc S]

/-- **The components of Poincaré–Lefschetz duality on a set of critical points.** In degree `k`,
`dgMorseRestrictPoincareLefschetzIso` sends a family `g` on the points of `t` to the family
`(-1)^(n k) • g` on the same points, those of `s`, in degree `k + n`. -/
theorem twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : (TwistingCocycle.twistedCochainComplex
        (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).restrict t ht)
        𝓕.differential 𝓕.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E)
        (((hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓕).hom.f
          k).hom g) : s → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g : t → 𝓕) ∘
          ((Set.equivOfEq criticalPoints_neg).subtypeEquiv hts).symm) := by
  classical
  simp only [dgMorseRestrictPoincareLefschetzIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_hom_f_apply
    _ _ _ _ _ _).trans ?_
  rw [← Pi.smul_comp]
  refine congrArg (· ∘ ((Set.equivOfEq criticalPoints_neg).subtypeEquiv hts).symm) ?_
  refine (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply
    _ 𝓕 _ _ k _).trans ?_
  exact congrArg (((Module.finrank ℝ E : ℤ) * k).negOnePow • ·)
    (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
      (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _)
      𝓕.isDGRightModule k g)

/-- **The inverse components of Poincaré–Lefschetz duality on a set of critical points.** In
degree `k`, the inverse of `dgMorseRestrictPoincareLefschetzIso` sends a family `g` on the points
of `s`, in degree `k + n`, to the family `(-1)^(n k) • g` on the same points, those of `t`. -/
theorem twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_inv_f_apply
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ)
    (g : ((TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs)
        𝓕.differential 𝓕.isDGRightModule)⟦(Module.finrank ℝ E : ℤ)⟧).X k) :
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k
        (((hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓕).inv.f
          k).hom g) : t → 𝓕) =
      ((Module.finrank ℝ E : ℤ) * k).negOnePow •
        ((twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule (k + Module.finrank ℝ E) g :
          s → 𝓕) ∘ (Set.equivOfEq criticalPoints_neg).subtypeEquiv hts) := by
  classical
  simp only [dgMorseRestrictPoincareLefschetzIso, Iso.trans_inv, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (TwistingCocycle.twistedCochainComplexXEquiv_eqToHom_f 𝓕.differential
    (hX.restrict_barraudCorneaCocycle_negMorseTwistingChainSystem hf hdense hθ hc S _).symm
    𝓕.isDGRightModule k _).trans ?_
  rw [TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply]
  exact congrArg _
    (TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfEquiv_inv_f_apply
      _ _ _ _ _ _)

/-- **Poincaré–Lefschetz duality on a set of critical points is natural in the coefficients.** For a
morphism `φ : 𝓕 ⟶ 𝓖` of DG local systems, `dgMorseRestrictPoincareLefschetzIso` commutes with the
action of `φ` on the coefficients of the twisted complex of the points of `t` and with the shifted
action of `φ` on those of the twisted complex of the points of `s`. -/
@[reassoc]
theorem dgMorseRestrictPoincareLefschetzIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).restrict t
        ht).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ ≫
        (hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓖).hom =
      (hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓕).hom ≫
        (((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs).twistedCochainComplexMap
          𝓕.isDGRightModule 𝓖.isDGRightModule φ)⟦(Module.finrank ℝ E : ℤ)⟧' := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  refine (twistedCochainComplexXEquiv _ _ 𝓖.isDGRightModule (k + Module.finrank ℝ E)).injective
    (Subtype.ext ?_)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    CochainComplex.shiftFunctor_map_f']
  rw [twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
    twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply]
  funext x
  simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, map_zsmul]

/-- **Poincaré–Lefschetz duality on a set of critical points, on homology.** The homology in
degree `k` of the twisted complex of the restriction to `t` of the Barraud–Cornea cocycle of
`negMorseTwistingChainSystem S` is the cohomology in degree `n + k` of the twisted complex of the
restriction to `s` of the Barraud–Cornea cochain cocycle of `S`, for `n` the dimension of `M`. -/
noncomputable def dgMorseRestrictPoincareLefschetzHomologyIso (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    (TwistingCocycle.twistedCochainComplex
        (((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).restrict t ht)
        𝓕.differential 𝓕.isDGRightModule).homology k ≅
      (TwistingCocycle.twistedCochainComplex
        ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs)
        𝓕.differential 𝓕.isDGRightModule).homology (Module.finrank ℝ E + k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓕) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) 0).shiftIso
      (Module.finrank ℝ E : ℤ) k _ rfl).app _

/-- `dgMorseRestrictPoincareLefschetzHomologyIso` sends the class of a cycle in degree `k` to the
class of its image under `dgMorseRestrictPoincareLefschetzIso`, read as a cycle in degree `n + k`
(`CochainComplex.shiftCyclesIso`). -/
@[reassoc (attr := simp)]
theorem homologyπ_dgMorseRestrictPoincareLefschetzHomologyIso_hom
    (𝓕 : DGLocalSystem Y y₀ R) (k : ℤ) :
    HomologicalComplex.homologyπ _ k ≫
        (hX.dgMorseRestrictPoincareLefschetzHomologyIso hf hdense hθ hc S t s hts ht hs 𝓕 k).hom =
      HomologicalComplex.cyclesMap
          (hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S t s hts ht hs 𝓕).hom k ≫
        ((TwistingCocycle.twistedCochainComplex
          ((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict s hs)
          𝓕.differential 𝓕.isDGRightModule).shiftCyclesIso
          (Module.finrank ℝ E) k _ rfl).hom ≫
        HomologicalComplex.homologyπ _ (Module.finrank ℝ E + k) := by
  rw [dgMorseRestrictPoincareLefschetzHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyπ_naturality_assoc,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app]

/-- **Poincaré–Lefschetz duality on a set of critical points, on homology, is natural in the
coefficients.** For a morphism `φ : 𝓕 ⟶ 𝓖` of DG local systems,
`dgMorseRestrictPoincareLefschetzHomologyIso` commutes with the maps that `φ` induces on the
homology of the twisted complex of the points of `t` and on the cohomology of that of the points of
`s`. -/
@[reassoc]
theorem dgMorseRestrictPoincareLefschetzHomologyIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) (k : ℤ) :
    HomologicalComplex.homologyMap ((((hX.neg hf).barraudCorneaCocycle hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)).restrict t
        ht).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ) k ≫
        (hX.dgMorseRestrictPoincareLefschetzHomologyIso hf hdense hθ hc S t s hts ht hs 𝓖 k).hom =
      (hX.dgMorseRestrictPoincareLefschetzHomologyIso hf hdense hθ hc S t s hts ht hs 𝓕 k).hom ≫
        HomologicalComplex.homologyMap (((hX.barraudCorneaCochainCocycle hf hdense hθ hc S).restrict
          s hs).twistedCochainComplexMap 𝓕.isDGRightModule 𝓖.isDGRightModule φ)
          (Module.finrank ℝ E + k) := by
  simp only [dgMorseRestrictPoincareLefschetzHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, HomologicalComplex.homologyFunctor_map]
  rw [← HomologicalComplex.homologyMap_comp_assoc,
    dgMorseRestrictPoincareLefschetzIso_hom_naturality, HomologicalComplex.homologyMap_comp_assoc,
    CochainComplex.homologyMap_shift_comp_homologyFunctor_shiftIso_hom_app, Category.assoc]

end Restrict

/-! ### Poincaré–Lefschetz duality for sublevels -/

section Sublevel

variable (b : ℝ)

/-- **Poincaré–Lefschetz duality above `b`.** The strict sublevel DG Morse complex of `-f` at
`-b`, of the backward reading `negMorseTwistingChainSystem S`, on the critical points with
`f > b`, is isomorphic to the strict superlevel DG Morse cochain complex of `f` at `b`, shifted by
the dimension `n` of `M`. For a regular value `b` this is the chain-level form of
`H_k({f ≥ b}) ≅ H^{n-k}({f ≥ b}, f⁻¹(b))`. It is `dgMorseRestrictPoincareLefschetzIso` on these
points; in degree `k` it is the identity of the coefficients times `(-1)^(n k)`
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
        ℤ)⟧ :=
  hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S {x | (-f) x < -b} {x | b < f x}
    (fun _ ↦ neg_lt_neg_iff) _ _ 𝓕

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
            ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff).symm) :=
  hX.twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply hf hdense hθ hc
    S _ _ _ _ _ 𝓕 k g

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
          {x : criticalPoints 𝓘(ℝ, E) f | b < f x} → 𝓕) ∘
            (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff) :=
  hX.twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_inv_f_apply hf hdense hθ hc
    S _ _ _ _ _ 𝓕 k g

/-- **Poincaré–Lefschetz duality above `b` is natural in the coefficients.** For a morphism
`φ : 𝓕 ⟶ 𝓖` of DG local systems, `dgMorseStrictSublevelPoincareLefschetzIso` commutes with the
morphisms that `φ` induces on the strict sublevel DG Morse complexes of `-f` at `-b` and on the
strict superlevel DG Morse cochain complexes of `f` at `b`, the latter shifted by the dimension. -/
@[reassoc]
theorem dgMorseStrictSublevelPoincareLefschetzIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    (((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).restrict
      {x | (-f) x < -b}
      (TwistingCocycle.mul_eq_zero_of_forall_eq_zero _
        ((hX.neg hf).barraudCorneaCocycle_m_eq_zero_of_mem_setOf_lt hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)
          (-b)))).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule φ ≫
        (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓖).hom =
      (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom ≫
        ((hX.dgMorseStrictSuperlevelCochainComplexFunctor hf hdense hθ hc S b).map
          φ)⟦(Module.finrank ℝ E : ℤ)⟧' := by
  rw [dgMorseStrictSuperlevelCochainComplexFunctor_map, dgMorseStrictSublevelPoincareLefschetzIso,
    dgMorseStrictSublevelPoincareLefschetzIso]
  -- The sources and targets still differ by the definitional unfolding of the DG Morse complexes
  -- to the twisted complexes of the restricted cocycles, so the restricted lemma closes the goal.
  exact hX.dgMorseRestrictPoincareLefschetzIso_hom_naturality hf hdense hθ hc S _ _ _ _ _ φ

/-- **Poincaré–Lefschetz duality below `b`.** The superlevel DG Morse complex of `-f` at `-b`, of
the backward reading `negMorseTwistingChainSystem S`, on the critical points with `f ≤ b`, is
isomorphic to the sublevel DG Morse cochain complex of `f` at `b`, shifted by the dimension `n` of
`M`. For a regular value `b` this is the chain-level form of
`H_k({f ≤ b}, f⁻¹(b)) ≅ H^{n-k}({f ≤ b})`. It is `dgMorseRestrictPoincareLefschetzIso` on these
points; in degree `k` it is the identity of the coefficients times `(-1)^(n k)`
(`twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply`). -/
noncomputable def dgMorseSuperlevelPoincareLefschetzIso (𝓕 : DGLocalSystem Y y₀ R) :
    (hX.neg hf).dgMorseSuperlevelComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕 ≅
      (hX.dgMorseSublevelCochainComplex hf hdense hθ hc S b 𝓕)⟦(Module.finrank ℝ E : ℤ)⟧ :=
  hX.dgMorseRestrictPoincareLefschetzIso hf hdense hθ hc S {x | -b ≤ (-f) x} {x | f x ≤ b}
    (fun _ ↦ neg_le_neg_iff) _ _ 𝓕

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
            ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm) :=
  hX.twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_hom_f_apply hf hdense hθ hc
    S _ _ _ _ _ 𝓕 k g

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
          {x : criticalPoints 𝓘(ℝ, E) f | f x ≤ b} → 𝓕) ∘
            (Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff) :=
  hX.twistedCochainComplexXEquiv_dgMorseRestrictPoincareLefschetzIso_inv_f_apply hf hdense hθ hc
    S _ _ _ _ _ 𝓕 k g

/-- **Poincaré–Lefschetz duality below `b` is natural in the coefficients.** For a morphism
`φ : 𝓕 ⟶ 𝓖` of DG local systems, `dgMorseSuperlevelPoincareLefschetzIso` commutes with the
morphisms that `φ` induces on the superlevel DG Morse complexes of `-f` at `-b` and on the sublevel
DG Morse cochain complexes of `f` at `b`, the latter shifted by the dimension. -/
@[reassoc]
theorem dgMorseSuperlevelPoincareLefschetzIso_hom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R}
    (φ : 𝓕 ⟶ 𝓖) :
    (((hX.neg hf).barraudCorneaCocycle hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (hX.negMorseTwistingChainSystem hf hc S)).restrict
      {x | -b ≤ (-f) x}
      (TwistingCocycle.mul_eq_zero_of_forall_eq_zero' _
        ((hX.neg hf).barraudCorneaCocycle_m_eq_zero_of_notMem_setOf_le hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc)
          (hX.negMorseTwistingChainSystem hf hc S)
          (-b)))).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule φ ≫
        (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓖).hom =
      (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom ≫
        ((hX.dgMorseSublevelCochainComplexFunctor hf hdense hθ hc S b).map
          φ)⟦(Module.finrank ℝ E : ℤ)⟧' := by
  rw [dgMorseSublevelCochainComplexFunctor_map, dgMorseSuperlevelPoincareLefschetzIso,
    dgMorseSuperlevelPoincareLefschetzIso]
  -- The sources and targets still differ by the definitional unfolding of the DG Morse complexes
  -- to the twisted complexes of the restricted cocycles, so the restricted lemma closes the goal.
  exact hX.dgMorseRestrictPoincareLefschetzIso_hom_naturality hf hdense hθ hc S _ _ _ _ _ φ

section ShortComplex

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) f)] [DecidableEq (criticalPoints 𝓘(ℝ, E) (-f))]
  (𝓕 : DGLocalSystem Y y₀ R)

/-- **Poincaré–Lefschetz duality commutes with the inclusions.** Poincaré–Lefschetz duality above
`b` and Poincaré duality commute with the inclusion of the strict sublevel DG Morse complex of `-f`
at `-b` into the DG Morse complex of `-f`, and with the shifted inclusion of the strict superlevel
DG Morse cochain complex of `f` at `b` into the DG Morse cochain complex of `f`. -/
@[reassoc]
theorem dgMorseStrictSublevelPoincareLefschetzIso_hom_comp_f :
    (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom ≫
        ((hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).map
          (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ))).f =
      ((hX.neg hf).dgMorseStrictSublevelShortComplex hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
          (-b) 𝓕).f ≫
        (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom := by
  -- Both composites are compared on the underlying families on the critical points of `f`,
  -- by the component lemmas of the two duality isomorphisms and of the inclusion, the
  -- extension by zero (`TauCeti.ContinuationCocycle.continuationMap_ofRestrict_apply`). They
  -- then agree pointwise, on the critical points above `b` and on the others.
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule
    (k + Module.finrank ℝ E)).injective (Subtype.ext ?_)
  simp only [ShortComplex.map_f, dgMorseStrictSuperlevelCochainShortComplex_f]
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
    -- The inverse relabelling sends `y` to `y` read as a critical point of `-f`.
    have h : ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_lt_neg_iff).symm
        (⟨y, hy⟩ : {x : criticalPoints 𝓘(ℝ, E) f | b < f x}) =
          (⟨(Set.equivOfEq criticalPoints_neg).symm y, hy'⟩ :
            {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b}) :=
      Subtype.ext (by rw [Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply, Subtype.coe_mk])
    exact congrArg (((Module.finrank ℝ E : ℤ) * k).negOnePow •
      (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g :
        {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} → 𝓕) ·) h
  · have hy' : (Set.equivOfEq criticalPoints_neg).symm y ∉
        {x : criticalPoints 𝓘(ℝ, E) (-f) | (-f) x < -b} := fun h ↦ hy (neg_lt_neg_iff.1 h)
    simp only [hy, hy', ↓reduceDIte, smul_zero]

/-- **Poincaré–Lefschetz duality commutes with the projections.** Poincaré duality and
Poincaré–Lefschetz duality below `b` commute with the projection of the DG Morse complex of `-f`
onto its superlevel complex at `-b`, and with the shifted projection of the DG Morse cochain complex
of `f` onto its sublevel cochain complex at `b`. -/
@[reassoc]
theorem dgMorsePoincareDualityIso_hom_comp_g :
    (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom ≫
        ((hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).map
          (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ))).g =
      ((hX.neg hf).dgMorseStrictSublevelShortComplex hf.neg
          (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
            (Set.equivOfEq criticalPoints_neg x) y :
            Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
          (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
          (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
          (-b) 𝓕).g ≫
        (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom := by
  -- Both composites are compared on the underlying families on the critical points of `f` at
  -- or below `b`, by the component lemmas of the two duality isomorphisms and of the
  -- projection, the restriction of families
  -- (`TauCeti.ContinuationCocycle.continuationMap_toRestrict_apply`).
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  refine (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule
    (k + Module.finrank ℝ E)).injective (Subtype.ext ?_)
  simp only [ShortComplex.map_g, dgMorseStrictSuperlevelCochainShortComplex_g]
  refine (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule _ _).trans ?_
  refine Eq.trans ?_
    (twistedCochainComplexXEquiv_dgMorseSuperlevelPoincareLefschetzIso_hom_f_apply hX hf hdense
      hθ hc S b 𝓕 k _).symm
  refine Eq.trans ?_ (congrArg (fun F ↦ ((Module.finrank ℝ E : ℤ) * k).negOnePow •
    (F ∘ ((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm))
    (ContinuationCocycle.continuationHom_f_apply _ 𝓕.isDGRightModule k g)).symm
  refine (congrArg (continuationMap R 𝓕 _)
    (twistedCochainComplexXEquiv_dgMorsePoincareDualityIso_hom_f_apply hX hf hdense hθ hc S 𝓕 k
      g)).trans ?_
  funext y
  simp only [ContinuationCocycle.continuationMap_toRestrict_apply, Function.comp_apply,
    Pi.smul_apply]
  -- The inverse relabelling sends `y` to `y` read as a critical point of `-f`.
  have h : (((Set.equivOfEq criticalPoints_neg).subtypeEquiv fun _ ↦ neg_le_neg_iff).symm y :
      criticalPoints 𝓘(ℝ, E) (-f)) = (Set.equivOfEq criticalPoints_neg).symm y := by
    rw [Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply]
  exact congrArg (((Module.finrank ℝ E : ℤ) * k).negOnePow •
    (twistedCochainComplexXEquiv _ _ 𝓕.isDGRightModule k g : criticalPoints 𝓘(ℝ, E) (-f) → 𝓕) ·)
    h.symm

/-- **Poincaré–Lefschetz duality of the pair sequences.** Chain-level Poincaré duality and its
restrictions to the two sides of `b` form an isomorphism from the short exact sequence of the
strict sublevel of `-f` at `-b`,
`0 → C_*(-f; 𝓕)|_{f > b} → C_*(-f; 𝓕) → C_*(-f; 𝓕)|_{f ≤ b} → 0`, to the short exact sequence of
the strict superlevel cochains of `f` at `b`,
`0 → C^*(f; 𝓕)|_{f > b} → C^*(f; 𝓕) → C^*(f; 𝓕)|_{f ≤ b} → 0`, shifted by the dimension `n` of
`M`. -/
noncomputable def dgMorseStrictSublevelShortComplexPoincareLefschetzIso :
    (hX.neg hf).dgMorseStrictSublevelShortComplex hf.neg
        (fun x y ↦ (Ioo_neg_apply_subset_closure_range_neg hdense
          (Set.equivOfEq criticalPoints_neg x) y :
          Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c))))
        (fun x ↦ (hθ (Set.equivOfEq criticalPoints_neg x) : θ x = y₀))
        (neg_apply_ne_of_forall_criticalPoints_ne hc) (hX.negMorseTwistingChainSystem hf hc S)
        (-b) 𝓕 ≅
      (hX.dgMorseStrictSuperlevelCochainShortComplex hf hdense hθ hc S b 𝓕).map
        (shiftFunctor (CochainComplex (ModuleCat R) ℤ) (Module.finrank ℝ E : ℤ)) :=
  ShortComplex.isoMk (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕)
    (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕)
    (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕)
    (hX.dgMorseStrictSublevelPoincareLefschetzIso_hom_comp_f hf hdense hθ hc S b 𝓕)
    (hX.dgMorsePoincareDualityIso_hom_comp_g hf hdense hθ hc S b 𝓕)

@[simp]
theorem dgMorseStrictSublevelShortComplexPoincareLefschetzIso_hom_τ₁ :
    (hX.dgMorseStrictSublevelShortComplexPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom.τ₁ =
      (hX.dgMorseStrictSublevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexPoincareLefschetzIso_hom_τ₂ :
    (hX.dgMorseStrictSublevelShortComplexPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom.τ₂ =
      (hX.dgMorsePoincareDualityIso hf hdense hθ hc S 𝓕).hom :=
  (rfl)

@[simp]
theorem dgMorseStrictSublevelShortComplexPoincareLefschetzIso_hom_τ₃ :
    (hX.dgMorseStrictSublevelShortComplexPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom.τ₃ =
      (hX.dgMorseSuperlevelPoincareLefschetzIso hf hdense hθ hc S b 𝓕).hom :=
  (rfl)

end ShortComplex

end Sublevel

end IsAdaptedPseudoGradient

end TauCeti
