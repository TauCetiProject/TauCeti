/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Topology.Sets.Opens

/-!
# Local Sobolev classes of arbitrary order

`TauCeti.MemWkpLoc p U k f μ` requires weak Fréchet derivatives through order `k` on
`interior U`, each locally `Lᵖ` on `U`. On open sets this is the usual local Bochner Sobolev
class. On sets with boundary, the local bounds include compact sets reaching the boundary,
while the weak derivative identities use tests in the interior.

The domain is any real normed space with a measure, and derivatives take values in iterated
continuous linear maps. At order zero the condition is local `Lᵖ` membership. At positive
order it retains the completeness requirement of the weak derivative predicate. No global
integrability or boundary trace is imposed. The first-order class on open sets agrees with
`TauCeti.MemW1pLoc`.

The characterization by global Sobolev membership on relatively compact subdomains is in
`TauCeti.Analysis.Sobolev.Local.Wkp.Bochner`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.5 (weak derivatives of Bochner functions).
-/

public section

open MeasureTheory TopologicalSpace

universe u v

namespace TauCeti

variable {E : Type u} {F : Type (max u v)}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
  {p : ENNReal} {U : Set E} {f : E → F}

/-- The iterated weak derivatives through order `k` exist on `interior U` and are `Lᵖ` on
every compact subset of `U`, including compact sets reaching its boundary.
The first derivative takes values in `E →L[ℝ] F`; higher derivatives iterate this construction.
No integrability at infinity or boundary trace is required. -/
def MemWkpLoc (p : ENNReal) (U : Set E) (k : ℕ) {F : Type (max u v)}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (μ : Measure E := by volume_tac) : Prop :=
  match k with
  | 0 => MemLpLoc p U f μ
  | k + 1 => MemLpLoc p U f μ ∧
      ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ (Opens.interior U) f D ∧ MemWkpLoc p U k D μ

variable {Ω : Opens E} {k l : ℕ}

/-- At order zero the local Sobolev class is exactly the local `Lᵖ` class. -/
@[simp]
theorem memWkpLoc_zero_iff : MemWkpLoc p U 0 f μ ↔ MemLpLoc p U f μ := Iff.rfl

/-- The successor-order characterization supplies a weak derivative in the preceding class. -/
theorem memWkpLoc_succ_iff : MemWkpLoc p U (k + 1) f μ ↔ MemLpLoc p U f μ ∧
    ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ (Opens.interior U) f D ∧
      MemWkpLoc p U k D μ := Iff.rfl

/-- On an open domain, the successor-order weak derivative is tested on the domain itself. -/
theorem memWkpLoc_succ_iff_of_isOpen : MemWkpLoc p Ω (k + 1) f μ ↔ MemLpLoc p Ω f μ ∧
    ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω f D ∧ MemWkpLoc p Ω k D μ := by
  simp only [memWkpLoc_succ_iff, Opens.interior_coe]

/-- Every local Sobolev function is locally `Lᵖ`. -/
theorem MemWkpLoc.memLpLoc (hf : MemWkpLoc p U k f μ) : MemLpLoc p U f μ := by
  cases k with
  | zero => exact hf
  | succ k => exact hf.1

/-- A positive-order local Sobolev function has a weak derivative of the preceding order. -/
theorem MemWkpLoc.exists_weakFDeriv (hf : MemWkpLoc p U (k + 1) f μ) :
    ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ (Opens.interior U) f D ∧
      MemWkpLoc p U k D μ := hf.2

/-- On an open domain, positive-order membership gives a weak derivative on that domain. -/
theorem MemWkpLoc.exists_weakFDeriv_of_isOpen (hf : MemWkpLoc p Ω (k + 1) f μ) :
    ∃ D : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω f D ∧ MemWkpLoc p Ω k D μ :=
  (memWkpLoc_succ_iff_of_isOpen.mp hf).2

/-- Positive-order membership retains the completeness required by weak derivatives. -/
theorem MemWkpLoc.completeSpace (hf : MemWkpLoc p U (k + 1) f μ) : CompleteSpace F := by
  obtain ⟨D, hD, _⟩ := hf.exists_weakFDeriv
  exact hD.completeSpace

/-- Membership of positive order retains the completeness required by weak derivatives. -/
theorem MemWkpLoc.completeSpace_of_ne_zero (hf : MemWkpLoc p U k f μ) (hk : k ≠ 0) :
    CompleteSpace F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  exact hf.completeSpace

/-- On an open domain, the order-one local Sobolev class is `MemW1pLoc`. -/
@[simp]
theorem memWkpLoc_one_iff_memW1pLoc :
    MemWkpLoc p Ω 1 f μ ↔ MemW1pLoc p Ω f μ := by
  simp only [memWkpLoc_succ_iff_of_isOpen, memWkpLoc_zero_iff, memW1pLoc_iff]

/-- Restriction preserves the interior weak derivatives and the bounds on compact subsets. -/
theorem MemWkpLoc.mono (hf : MemWkpLoc p U k f μ) {V : Set E} (hVU : V ⊆ U) :
    MemWkpLoc p V k f μ := by
  induction k generalizing F with
  | zero => exact hf.memLpLoc.mono_set hVU
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := hf.exists_weakFDeriv
    exact ⟨hf.memLpLoc.mono_set hVU, D, hD.mono (interior_mono hVU), ih hDk⟩

/-- Almost-everywhere changes of the function preserve its local Sobolev class. -/
theorem MemWkpLoc.congr_ae (hf : MemWkpLoc p U k f μ) {g : E → F}
    (hfg : f =ᵐ[μ.restrict U] g) : MemWkpLoc p U k g μ := by
  cases k with
  | zero => exact hf.memLpLoc.congr_ae hfg
  | succ k =>
    obtain ⟨D, hD, hDk⟩ := hf.exists_weakFDeriv
    exact ⟨hf.memLpLoc.congr_ae hfg, D,
      hD.congr_ae (ae_mono (Measure.restrict_mono_set μ interior_subset) hfg), hDk⟩

/-- Dropping the highest derivative preserves local Sobolev membership. -/
theorem MemWkpLoc.of_succ (hf : MemWkpLoc p U (k + 1) f μ) : MemWkpLoc p U k f μ := by
  induction k generalizing F with
  | zero => exact hf.memLpLoc
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := hf.exists_weakFDeriv
    exact ⟨hf.memLpLoc, D, hD, ih hDk⟩

/-- Membership at any smaller derivative order follows from membership at a larger one. -/
theorem MemWkpLoc.of_le (hf : MemWkpLoc p U k f μ) (hlk : l ≤ k) : MemWkpLoc p U l f μ := by
  induction hlk with
  | refl => exact hf
  | step _ ih => exact ih hf.of_succ

end TauCeti
