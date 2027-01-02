/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder

/-!
# Families of homotopies of Floer data

Let `ω` be a nondegenerate two-form on a manifold `M`. A chain homotopy between the continuation
maps of two homotopies `(G₀, J₀)` and `(G₁, J₁)` of Floer data is defined by counting the solutions
of the Floer equations of a family `(G_p, J_p)` of homotopies that joins them. This file defines
such families, over a finite-dimensional space of parameters `p`
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily`). All homotopies of the family are
constant in `s` for `s ≤ -r` and for `s ≥ r`, with the same `r`. A homotopy is the constant family.

## Main definitions

* `SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily`: a smooth family of homotopies of Floer
  data.

## Main results

* `IsFloerHomotopyFamily.isFloerHomotopy`: every member of a family is a homotopy of Floer data.
* `IsFloerHomotopy.isFloerHomotopyFamily`: a homotopy is a constant family.

Both are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on parametrized moduli spaces.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on homotopies of homotopies.
-/

public section

open Function Set
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup P] [NormedSpace ℝ P] {ω : SmoothTwoForm I M}
  {r : ℝ≥0}

/-- **Smooth families of homotopies of Floer data**: homotopies `G_p(s, t)` of time-dependent
Hamiltonians and homotopies `J_p(s, t)` of almost complex structures tamed by `ω`, smooth jointly in
the parameter `p`, in `(s, t)` and in the point of `M`, and constant in `s` for `s ≤ -r` and for
`s ≥ r`. The case of one homotopy is
`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy`. -/
structure IsFloerHomotopyFamily (hω : ω.IsNondegenerate) (r : ℝ≥0) (G : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) : Prop where
  /-- The Hamiltonians are jointly smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (uncurry G))
  /-- The Hamiltonians are constant in `s` for `s ≤ -r` and for `s ≥ r`. -/
  hamiltonian_clamp : ∀ (p : P) (s t : ℝ), G p (EReal.clamp r s, t) = G p (s, t)
  /-- The almost complex structures are jointly smooth in the charts of `M`. -/
  contDiffOn : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I β (uncurry J))
    (univ ×ˢ (extChartAt I β).target)
  /-- The almost complex structures are constant in `s` for `s ≤ -r` and for `s ≥ r`. -/
  almostComplex_clamp : ∀ (p : P) (s t : ℝ), J p (EReal.clamp r s, t) = J p (s, t)
  /-- The almost complex structures are tamed by `ω`. -/
  tames : ∀ p z x, (hω.symplecticFormAt x).Tames (J p z x)

variable {hω : ω.IsNondegenerate}

/-- **A homotopy of Floer data is a constant family.** -/
theorem IsFloerHomotopy.isFloerHomotopyFamily {G : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (h : hω.IsFloerHomotopy r G J) :
    hω.IsFloerHomotopyFamily r (fun _ : P ↦ G) fun _ ↦ J where
  contMDiff := h.contMDiff.comp
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  hamiltonian_clamp _ := h.hamiltonian_clamp
  contDiffOn β := contDiffOn_almostComplexInChartAt_uncurry_const (h.contDiffOn β)
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  almostComplex_clamp _ := h.almostComplex_clamp
  tames _ := h.tames

namespace IsFloerHomotopyFamily

variable {G : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Every member of a family is a homotopy of Floer data.** -/
theorem isFloerHomotopy (h : hω.IsFloerHomotopyFamily r G J) (p : P) :
    hω.IsFloerHomotopy r (G p) (J p) where
  contMDiff := h.contMDiff.comp
    (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  hamiltonian_clamp := h.hamiltonian_clamp p
  contDiffOn β := contDiffOn_almostComplexInChartAt_of_uncurry (h.contDiffOn β)
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  almostComplex_clamp := h.almostComplex_clamp p
  tames := h.tames p

/-- The Hamiltonians of a family, shifted by `σ`, are jointly smooth. -/
theorem contMDiff_shiftPoint (h : hω.IsFloerHomotopyFamily r G J) (σ : EReal) :
    ContMDiff (𝓘(ℝ, P × (ℝ × ℝ)).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
      (uncurry (uncurry fun p z ↦ G p (shiftPoint r σ z))) :=
  h.contMDiff.comp (((contDiff_fst.prodMk (contDiff_shiftPoint.comp contDiff_snd)).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd)

/-- The almost complex structures of a family, shifted by `σ`, are jointly smooth in the charts of
`M`. -/
theorem contDiffOn_shiftPoint (h : hω.IsFloerHomotopyFamily r G J) (σ : EReal) (β : M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I β (uncurry fun p z ↦ J p (shiftPoint r σ z)))
      (univ ×ˢ (extChartAt I β).target) :=
  contDiffOn_almostComplexInChartAt_comp (f := fun q : P × (ℝ × ℝ) ↦ (q.1, shiftPoint r σ q.2))
    (h.contDiffOn β) (contDiff_fst.prodMk (contDiff_shiftPoint.comp contDiff_snd))
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩

end IsFloerHomotopyFamily

end TauCeti.SmoothTwoForm.IsNondegenerate
