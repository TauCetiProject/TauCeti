/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.StrongConvergence
public import TauCeti.Algebra.Homology.SpectralObject.Tower.Continuity

/-!
# Classical convergence of a spectral object bounded below

Let `X` be a spectral object indexed by `EInt` in an abelian category with sequential colimits,
and `n` an integer. This file proves the spectral-object form of Weibel's Classical Convergence
Theorem 5.5.1(2): bounds on the bottom side of `X` and continuity at its top identify the limit
page of `X.spectralSequence coreE₂Cohomological` in total degree `n` with the associated graded
of the filtered abutment, although the pages need not stabilise. Unlike
`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds`, nothing is asked of
`H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` for large `j`: for the spectral object of an exhaustive filtration bounded
below, these maps need not be isomorphisms at any finite `j`.

`X` has a *classical convergence bound* `a` in degree `n`
(`CategoryTheory.Abelian.SpectralObject.HasClassicalConvergenceBound`) when

* `H^{n+1}(⊥ ≤ i)` vanishes for every integer `i ≤ a`, and
* `X` is continuous at `⊤` in degree `n - 1` at every position `(p, q)` of total degree `n`: the
  canonical map to `H^{n-1}(q + 1 ≤ ⊤)` from the colimit of the objects `H^{n-1}(q + 1 ≤ j)`,
  `j ≥ q + 1`, is an epimorphism.

At a position `(p, q)` with `p + q = n`, the first condition makes the cycles `Z_r(p, q)` equal
the terminal cycles on all late pages, so that the terminal cycles are the infinite cycles
(`CategoryTheory.Abelian.SpectralObject.isGLB_terminalCycles_of_isZero`), and the second makes
the terminal boundaries the least upper bound of the boundaries `B_r(p, q)`, which need not be
reached on any page
(`CategoryTheory.Abelian.SpectralObject.infiniteBoundaries_eq_terminalBoundaries_of_epi`).
So the limit page exists and is the terminal term `E^n(⊥ ≤ q ≤ q + 1 ≤ ⊤)`, which is the graded
piece `F^p H^n / F^{p+1} H^n` of the abutment
(`CategoryTheory.Abelian.SpectralObject.HasClassicalConvergenceBound.limitPageIsoGr`), naturally
in morphisms of spectral objects
(`HasClassicalConvergenceBound.limitPageMap_comp_limitPageIsoGr_hom`, in the same namespace).
This gives weak convergence in the degrees where the bounds hold
(`CategoryTheory.Abelian.SpectralObject.weakConvergenceOfHasClassicalConvergenceBound`), whose
comparisons are natural
(`limitPageMap_comp_weakConvergenceOfHasClassicalConvergenceBound_comparison_hom`, in the same
namespace). If moreover `H^n(⊥ ≤ i)` vanishes for small `i`, the filtration of the abutment
vanishes from some step on, so it is separated and complete, and if it is exhaustive the
convergence is strong
(`CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasClassicalConvergenceBound`).

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.HasClassicalConvergenceBound`: the bottom vanishing and
  continuity at `⊤` behind classical convergence in degree `n`.
* `CategoryTheory.Abelian.SpectralObject.HasClassicalConvergenceBound.limitPageIsoGr`: the
  identification of the limit page with the graded piece of the abutment.
* `CategoryTheory.Abelian.SpectralObject.weakConvergenceOfHasClassicalConvergenceBound` and
  `CategoryTheory.Abelian.SpectralObject.strongConvergenceOfHasClassicalConvergenceBound`: weak and
  strong convergence.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Theorem 5.5.1.
* [Stacks, Tag 0BK5](https://stacks.math.columbia.edu/tag/0BK5), whose proof computes the cycles
  and boundaries at the two ends of a filtration.
-/

public section

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

local notation "E₂" => coreE₂Cohomological

variable [HasColimitsOfShape ℕ C]

/-- A spectral object `X` indexed by `EInt` has a **classical convergence bound** `a` in degree
`n` when `H^{n+1}(⊥ ≤ i)` vanishes for every integer `i ≤ a`, and `X` is continuous at `⊤` in
degree `n - 1` at every position `(p, q)` of total degree `n`: the canonical map from the colimit
of the objects `H^{n-1}(q + 1 ≤ q + 1 + k)`, `k : ℕ`, to `H^{n-1}(q + 1 ≤ ⊤)` is an epimorphism. -/
structure HasClassicalConvergenceBound (n a : ℤ) : Prop where
  /-- `H^{n+1}(⊥ ≤ i)` vanishes for `i ≤ a`. -/
  isZero_H_add_one (i : ℤ) (hi : i ≤ a) :
    IsZero ((X.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i))))
  /-- Continuity at `⊤` in degree `n - 1` at every position of total degree `n`. -/
  epi_colimitDesc (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 = n) :
    Epi (colimit.desc (X.terminalTopDiagram pq) (X.terminalTopCocone pq))

namespace HasClassicalConvergenceBound

variable {X} {n a : ℤ}

/-- Under a classical convergence bound, the bottom vanishing holds at an index below `q`. -/
private theorem isZero_H_min (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    IsZero ((X.H (pq.1 + pq.2 + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((min a pq.2 : ℤ) : EInt))))) := by
  subst hn
  exact h.isZero_H_add_one _ (min_le_left _ _)

/-- Under a classical convergence bound in degree `n`, the terminal cycles at a position of total
degree `n` are the greatest lower bound of the cycle tower. -/
theorem isGLB_terminalCycles (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    IsGLB (Set.range fun r : {r : ℤ // 2 ≤ r} ↦
      (X.spectralSequence E₂).cyclesSubobject pq r.val r.property) (X.terminalCycles pq) :=
  X.isGLB_terminalCycles_of_isZero pq (min_le_right a pq.2) (h.isZero_H_min pq hn)

/-- Under a classical convergence bound in degree `n`, the terminal boundaries at a position of
total degree `n` are the least upper bound of the boundary tower. -/
theorem isLUB_terminalBoundaries (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    IsLUB (Set.range fun r : {r : ℤ // 2 ≤ r} ↦
      (X.spectralSequence E₂).boundariesSubobject pq r.val r.property)
      (X.terminalBoundaries pq) :=
  have := h.epi_colimitDesc pq hn.symm
  X.isLUB_terminalBoundaries_of_epi pq

/-- A classical convergence bound in degree `n` gives a limit page at every position of total
degree `n`. -/
theorem hasLimitPageAt (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) : (X.spectralSequence E₂).HasLimitPageAt pq where
  exists_isGLB := ⟨_, h.isGLB_terminalCycles pq hn⟩
  exists_isLUB := ⟨_, h.isLUB_terminalBoundaries pq hn⟩

/-- Under a classical convergence bound, the infinite cycles are the terminal cycles. -/
theorem terminalCycles_eq_infiniteCycles (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    letI := h.hasLimitPageAt pq hn
    X.terminalCycles pq = (X.spectralSequence E₂).infiniteCycles pq :=
  letI := h.hasLimitPageAt pq hn
  ((X.spectralSequence E₂).infiniteCycles_eq_of_isGLB pq (h.isGLB_terminalCycles pq hn)).symm

/-- Under a classical convergence bound, the infinite boundaries are the terminal boundaries. -/
theorem terminalBoundaries_eq_infiniteBoundaries (h : X.HasClassicalConvergenceBound n a)
    (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) :
    letI := h.hasLimitPageAt pq hn
    X.terminalBoundaries pq = (X.spectralSequence E₂).infiniteBoundaries pq :=
  letI := h.hasLimitPageAt pq hn
  ((X.spectralSequence E₂).infiniteBoundaries_eq_of_isLUB pq
    (h.isLUB_terminalBoundaries pq hn)).symm

/-- **Classical convergence at a position.** Under a classical convergence bound in degree `n`,
the limit page at a position `(p, q)` of total degree `n` is the graded piece
`F^p H^n / F^{p+1} H^n` of the abutment. -/
noncomputable def limitPageIsoGr (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    letI := h.hasLimitPageAt pq hn
    (X.spectralSequence E₂).limitPage pq ≅
      (FilteredObject.gr pq.1).obj (X.filteredAbutment n) :=
  letI := h.hasLimitPageAt pq hn
  X.limitPageIsoEInfty pq (h.terminalCycles_eq_infiniteCycles pq hn)
      (h.terminalBoundaries_eq_infiniteBoundaries pq hn) ≪≫
    eqToIso (congrArg₂ X.EInfty (by lia : pq.2 = n - pq.1) hn.symm) ≪≫
    X.EInftyIsoGr n pq.1

/-- The comparison with the graded piece is the comparison with the terminal term followed by the
identification of the terminal term with the graded piece. -/
theorem limitPageIsoGr_hom (h : X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hn : n = pq.1 + pq.2) :
    letI := h.hasLimitPageAt pq hn
    (h.limitPageIsoGr pq hn).hom =
      (X.limitPageIsoEInfty pq (h.terminalCycles_eq_infiniteCycles pq hn)
          (h.terminalBoundaries_eq_infiniteBoundaries pq hn)).hom ≫
        eqToHom (congrArg₂ X.EInfty (by lia : pq.2 = n - pq.1) hn.symm) ≫
        (X.EInftyIsoGr n pq.1).hom :=
  (rfl)

/-- **Naturality of classical convergence.** The comparisons `E_∞ ≅ gr` of spectral objects with
classical convergence bounds in degree `n` intertwine the map of limit pages induced by a morphism
`φ` with the map it induces on the graded pieces of the abutments. -/
@[reassoc]
theorem limitPageMap_comp_limitPageIsoGr_hom {Y : SpectralObject C EInt} (φ : X ⟶ Y) {b : ℤ}
    (hX : X.HasClassicalConvergenceBound n a) (hY : Y.HasClassicalConvergenceBound n b)
    (pq : ℤ × ℤ) (hn : n = pq.1 + pq.2) :
    letI := hX.hasLimitPageAt pq hn
    letI := hY.hasLimitPageAt pq hn
    (spectralSequenceMap E₂ φ).limitPageMap pq ≫ (hY.limitPageIsoGr pq hn).hom =
      (hX.limitPageIsoGr pq hn).hom ≫
        (FilteredObject.gr pq.1).map ((filteredAbutmentFunctor n).map φ) := by
  have := hX.hasLimitPageAt pq hn
  have := hY.hasLimitPageAt pq hn
  subst hn
  rw [hX.limitPageIsoGr_hom, hY.limitPageIsoGr_hom,
    limitPageMap_comp_limitPageIsoEInfty_hom_assoc
      (hZX := hX.terminalCycles_eq_infiniteCycles pq rfl)
      (hBX := hX.terminalBoundaries_eq_infiniteBoundaries pq rfl), Category.assoc, Category.assoc]
  congr 1
  rw [← EInftyIsoGr_hom_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  exact eqToHom_naturality (fun q ↦ EInftyMap φ q (pq.1 + pq.2))
    (by lia : pq.2 = pq.1 + pq.2 - pq.1)

end HasClassicalConvergenceBound

/-- **Classical convergence, weak form.** Classical convergence bounds in the degrees of `I` give
weak convergence of the native cohomological spectral sequence to the filtered abutment in these
degrees. -/
noncomputable def weakConvergenceOfHasClassicalConvergenceBound (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a, X.HasClassicalConvergenceBound n a) :
    (X.spectralSequence E₂).WeakConvergence (TauCeti.BidegreeAssignment.cohomological 2) I
      X.filteredAbutment where
  hasLimitPageAt pq hpq := (h _ hpq).choose_spec.hasLimitPageAt pq rfl
  comparison pq hpq := (h _ hpq).choose_spec.limitPageIsoGr pq rfl
  isZero_gr n _ p hn := (hn ⟨(p, n - p), rfl, by simp⟩).elim

/-- The comparison of the weak convergence structure is `limitPageIsoGr`, for any classical
convergence bound. -/
theorem weakConvergenceOfHasClassicalConvergenceBound_comparison (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a, X.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hpq : pq.1 + pq.2 ∈ I) {a : ℤ} (hab : X.HasClassicalConvergenceBound (pq.1 + pq.2) a) :
    (X.weakConvergenceOfHasClassicalConvergenceBound I h).comparison pq hpq =
      hab.limitPageIsoGr pq rfl :=
  (rfl)

/-- **Naturality of classical weak convergence.** The comparisons of the weak convergence
structures given by classical convergence bounds intertwine the map of limit pages induced by a
morphism `φ` with the map it induces on the graded pieces of the abutments. -/
@[reassoc]
theorem limitPageMap_comp_weakConvergenceOfHasClassicalConvergenceBound_comparison_hom
    {Y : SpectralObject C EInt} (φ : X ⟶ Y) (I : Set ℤ)
    (hX : ∀ n ∈ I, ∃ a, X.HasClassicalConvergenceBound n a)
    (hY : ∀ n ∈ I, ∃ a, Y.HasClassicalConvergenceBound n a) (pq : ℤ × ℤ)
    (hpq : pq.1 + pq.2 ∈ I) :
    letI := (X.weakConvergenceOfHasClassicalConvergenceBound I hX).hasLimitPageAt pq hpq
    letI := (Y.weakConvergenceOfHasClassicalConvergenceBound I hY).hasLimitPageAt pq hpq
    (spectralSequenceMap E₂ φ).limitPageMap pq ≫
        ((Y.weakConvergenceOfHasClassicalConvergenceBound I hY).comparison pq hpq).hom =
      ((X.weakConvergenceOfHasClassicalConvergenceBound I hX).comparison pq hpq).hom ≫
        (FilteredObject.gr pq.1).map ((filteredAbutmentFunctor (pq.1 + pq.2)).map φ) :=
  (hX _ hpq).choose_spec.limitPageMap_comp_limitPageIsoGr_hom φ (hY _ hpq).choose_spec pq rfl

/-- **Classical convergence, strong form** (Weibel, Theorem 5.5.1(2)). Suppose that in each degree
`n` of `I`, the spectral object `X` has a classical convergence bound, `H^n(⊥ ≤ i)` vanishes for
all small `i`, and the filtration of the abutment is exhaustive. Then the native cohomological
spectral sequence converges strongly to the filtered abutment in the degrees of `I`. -/
noncomputable def strongConvergenceOfHasClassicalConvergenceBound (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a, X.HasClassicalConvergenceBound n a)
    (h₀ : ∀ n ∈ I, ∃ a : ℤ, ∀ i ≤ a,
      IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))))
    (hex : ∀ n ∈ I, (X.filteredAbutment n).IsExhaustive) :
    (X.spectralSequence E₂).StrongConvergence (TauCeti.BidegreeAssignment.cohomological 2) I
      X.filteredAbutment where
  toWeakConvergence := X.weakConvergenceOfHasClassicalConvergenceBound I h
  isExhaustive := hex
  isSeparated n hn :=
    have ⟨a, ha⟩ := h₀ n hn
    FilteredObject.isSeparated_of_step_eq_bot _ (X.filteredAbutment_step_eq_bot (p := n + 1 - a)
      (ha _ (by lia)))
  isComplete n hn :=
    have ⟨a, ha⟩ := h₀ n hn
    FilteredObject.isComplete_of_step_eq_bot _ (X.filteredAbutment_step_eq_bot (p := n + 1 - a)
      (ha _ (by lia)))

/-- The comparison of the strong convergence structure is `limitPageIsoGr`, for any classical
convergence bound. -/
theorem strongConvergenceOfHasClassicalConvergenceBound_comparison (I : Set ℤ)
    (h : ∀ n ∈ I, ∃ a, X.HasClassicalConvergenceBound n a)
    (h₀ : ∀ n ∈ I, ∃ a : ℤ, ∀ i ≤ a,
      IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))))
    (hex : ∀ n ∈ I, (X.filteredAbutment n).IsExhaustive) (pq : ℤ × ℤ) (hpq : pq.1 + pq.2 ∈ I)
    {a : ℤ} (hab : X.HasClassicalConvergenceBound (pq.1 + pq.2) a) :
    (X.strongConvergenceOfHasClassicalConvergenceBound I h h₀ hex).comparison pq hpq =
      hab.limitPageIsoGr pq rfl :=
  (rfl)

end CategoryTheory.Abelian.SpectralObject
