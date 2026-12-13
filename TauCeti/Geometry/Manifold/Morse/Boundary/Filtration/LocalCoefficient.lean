/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Complex
public import TauCeti.Algebra.Homology.ValueFilteredChainData

/-!
# Sublevel and band Morse complexes with coefficients in a local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, `𝔬` orientations of the unstable manifolds and `L` a local coefficient system of
`R`-modules on `M`. When `X` is Morse–Smale, the Morse boundary with coefficients in `L`
(`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundary`) squares to zero and is the differential of
the Morse complex with coefficients in `L`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex`). This file filters that
complex by critical values, as `TauCeti.Geometry.Manifold.Morse.Boundary.Filtration.Basic` does
for scalar boundary coefficients.

* **The boundary lowers the critical value.** A trajectory from `p` to `q` has `f q < f p`, so the
  component `L(p) → L(q)` of the twisted boundary vanishes as soon as `f p ≤ f q`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap_eq_zero_of_value_le`). This needs no
  Morse–Smale hypothesis.
* **Value-filtered chain data.** So the twisted boundary, with the critical points valued by their
  critical values and graded by minus their Morse indices, is value-filtered chain data
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseFilteredChainData`). Its complex with
  values in an order-connected set `s` of reals (`TauCeti.ValueFilteredChainData.complexOn`) is the
  **Morse complex with coefficients in `L` and values in `s`**, in the cohomological grading
  `C^{-n} = C_n` of `twistedMorseComplex`. For `s = univ` it is the whole Morse complex with
  coefficients in `L` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplexOnUnivIso`).
* **Sublevels and bands.** For `a ≤ b`, the sequence `0 → C(Iic a) → C(Iic b) → C(Ioc a b) → 0` of
  the sublevel of `a`, the sublevel of `b` and the band between them is short exact
  (`TauCeti.ValueFilteredChainData.bandSequence_shortExact`).

When `a` and `b` are regular values, the band complex has the generators and trajectories of the
relative Morse complex of the pair `({f ≤ b}, {f ≤ a})` with coefficients in `L`, whose
trajectories leave through the lower boundary `{f = a}`. Comparing it with relative singular
homology with local coefficients is not part of this file.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedMorseBoundaryMap_eq_zero_of_value_le`: the twisted boundary lowers the critical value.
* `IsMorseSmale.twistedMorseFilteredChainData`: the twisted boundary as value-filtered chain data.
* `IsMorseSmale.twistedMorseComplexOnUnivIso`: with all values, its complex is
  `IsMorseSmale.twistedMorseComplex`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtration of the Morse complex by critical values).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

/-! ### The twisted boundary lowers the critical value -/

section Value

variable {𝔬 : MorseOrientation f X} {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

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

/-- The `q`-component of the twisted boundary of a chain vanishing at every critical point above
`q` is zero. -/
theorem twistedMorseBoundary_apply_eq_zero_of_forall
    {c : (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))}
    {q : criticalPoints 𝓘(ℝ, E) f} (h : ∀ p, c p ≠ 0 → f p ≤ f q) :
    hX.twistedMorseBoundary 𝔬 L hf c q = 0 := by
  rw [twistedMorseBoundary_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  by_cases hc : c p = 0
  · rw [hc, map_zero]
  · rw [twistedMorseBoundaryMap_eq_zero_of_value_le (h p hc), LinearMap.zero_apply]

end Value

/-! ### Value-filtered chain data -/

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {𝔬 : MorseOrientation f X}
  {L : LocalCoefficientSystem.{u, v, w} R (TopCat.of M)}

variable (𝔬 L) in
/-- **The twisted boundary as value-filtered chain data**: the critical points are valued by their
critical values and graded by minus their Morse indices, and the twisted boundary, which squares to
zero, lowers the critical value. Its complex with values in an order-connected set `s`
(`TauCeti.ValueFilteredChainData.complexOn`) is the Morse complex with coefficients in `L` and
values in `s`; for `s = univ` it is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.twistedMorseComplex` (`twistedMorseComplexOnUnivIso`).
-/
def twistedMorseFilteredChainData :
    ValueFilteredChainData R
      (fun p : criticalPoints 𝓘(ℝ, E) f ↦ L.obj (FundamentalGroupoid.mk (p : M))) ℝ where
  value p := f p
  degree p := -(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ)
  d := hX.twistedMorseBoundary 𝔬 L hf
  isHomogeneous_d :=
    twistedMorseGrading_eq_piDegreePiece (E := E) f L ▸ isHomogeneous_twistedMorseBoundary hf
  d_comp_d := h.twistedMorseBoundary_comp_twistedMorseBoundary hf 𝔬 L
  d_apply_eq_zero_of_forall _ _ h := twistedMorseBoundary_apply_eq_zero_of_forall hf h

@[simp]
theorem twistedMorseFilteredChainData_value (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseFilteredChainData hf 𝔬 L).value p = f p :=
  (rfl)

@[simp]
theorem twistedMorseFilteredChainData_degree (p : criticalPoints 𝓘(ℝ, E) f) :
    (h.twistedMorseFilteredChainData hf 𝔬 L).degree p =
      -(manifoldMorseIndex 𝓘(ℝ, E) f p : ℤ) :=
  (rfl)

@[simp]
theorem twistedMorseFilteredChainData_d :
    (h.twistedMorseFilteredChainData hf 𝔬 L).d = hX.twistedMorseBoundary 𝔬 L hf :=
  (rfl)

/-- **The Morse complex with all critical values is the Morse complex with coefficients in `L`.**
In each degree it is the identity on chains. -/
def twistedMorseComplexOnUnivIso :
    (h.twistedMorseFilteredChainData hf 𝔬 L).complexOn univ ≅ h.twistedMorseComplex hf 𝔬 L :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    (((h.twistedMorseFilteredChainData hf 𝔬 L).complexOnXEquiv univ n).trans
      ((LinearEquiv.ofEq _ _ (by
        rw [ValueFilteredChainData.gradingOn_univ, twistedMorseGrading_eq_piDegreePiece]
        rfl)).trans (h.twistedMorseComplexXEquiv hf 𝔬 L n).symm)).toModuleIso) <| by
    rintro i j (rfl : i + 1 = j)
    ext c
    refine (h.twistedMorseComplexXEquiv hf 𝔬 L (i + 1)).injective (Subtype.ext ?_)
    simp [twistedMorseComplexXEquiv_d_of_add_one_eq,
      ValueFilteredChainData.complexOnXEquiv_d_of_add_one_eq]

/-- The identification of the Morse complex with all critical values with the Morse complex with
coefficients in `L` sends a chain to the same chain. -/
@[simp]
theorem twistedMorseComplexXEquiv_twistedMorseComplexOnUnivIso_hom_f_apply (n : ℤ)
    (c : ((h.twistedMorseFilteredChainData hf 𝔬 L).complexOn univ).X n) :
    (h.twistedMorseComplexXEquiv hf 𝔬 L n ((h.twistedMorseComplexOnUnivIso hf).hom.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      (h.twistedMorseFilteredChainData hf 𝔬 L).complexOnXEquiv univ n c := by
  simp [twistedMorseComplexOnUnivIso]

/-- The inverse identification of the Morse complex with coefficients in `L` with the Morse complex
with all critical values sends a chain to the same chain. -/
@[simp]
theorem complexOnXEquiv_twistedMorseComplexOnUnivIso_inv_f_apply (n : ℤ)
    (c : (h.twistedMorseComplex hf 𝔬 L).X n) :
    ((h.twistedMorseFilteredChainData hf 𝔬 L).complexOnXEquiv univ n
        ((h.twistedMorseComplexOnUnivIso hf).inv.f n c) :
        (p : criticalPoints 𝓘(ℝ, E) f) → L.obj (FundamentalGroupoid.mk (p : M))) =
      h.twistedMorseComplexXEquiv hf 𝔬 L n c := by
  simp [twistedMorseComplexOnUnivIso]

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
