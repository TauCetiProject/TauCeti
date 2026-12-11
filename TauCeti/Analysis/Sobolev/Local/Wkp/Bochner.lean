/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.Local.Iterated
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.GraphStep.Locality

/-!
# Local Sobolev classes and Banach-valued `W^{k,p}`

On an open set in a finite-dimensional real normed space, the recursive local class
`TauCeti.MemWkpLoc p Ω k f μ` is characterized by global `TauCeti.MemWkp k p V f μ`
membership on every open `V` with compact closure contained in `Ω`. The measure is any Borel
measure and the fibre is any real normed space.

At positive order this holds for every exponent, including infinity: either side supplies
completeness and local integrability. At order zero these two conditions must be added to the
local side. For `1 ≤ p`, a Banach fibre and a measure finite on compact sets, they are automatic,
so the comparison holds at every order.

Equivalently, at positive order the function and each iterated weak directional derivative
through that order are locally `Lᵖ` on `Ω`. The derivative witnesses are single functions on
the entire domain, obtained by gluing the local derivatives, rather than a family of unrelated
subdomain witnesses. The recursive derivative is locally Sobolev of the preceding order.

The comparison uses `TauCeti.memW1pLoc_iff_forall_memWkp_one` at order one and
`TauCeti.HasWeakFDerivOn.memWkp_succ_iff` at each successor order. The iterated-derivative
characterization follows from `TauCeti.forall_isCompact_closure_memWkp_iff`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (local Sobolev spaces).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.5 (weak derivatives of Bochner functions).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

universe u v

namespace TauCeti

variable {E : Type u} {F : Type (max u v)}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}

/-- **Local Sobolev classes of positive order.** On an open set `Ω`, a function lies
in `MemWkpLoc p Ω (k + 1)` exactly when it lies in the global Banach-valued Sobolev class
`MemWkp (k + 1) p V` on every open `V` whose closure is compact and contained in `Ω`. This holds
for every exponent, including infinity, and every real normed fibre: either side forces the
fibre to be complete. -/
theorem memWkpLoc_succ_iff_forall_memWkp {k : ℕ} :
    MemWkpLoc p Ω (k + 1) f μ ↔ ∀ V : Opens E, IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → MemWkp (k + 1) p V f μ := by
  induction k generalizing F with
  | zero => rw [memWkpLoc_one_iff_memW1pLoc, memW1pLoc_iff_forall_memWkp_one]
  | succ k ih =>
    rw [memWkpLoc_succ_iff_of_isOpen]
    constructor
    · rintro ⟨hf, D, hD, hDk⟩ V hVc hVΩ
      exact ((hD.mono (SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ))).memWkp_succ_iff).2
        ⟨hf.memLp_restrict_of_isCompact_closure hVc hVΩ, ih.1 hDk V hVc hVΩ⟩
    · intro h
      obtain ⟨hf, D, hD, -⟩ := memW1pLoc_iff.1 <| memW1pLoc_iff_forall_memWkp_one.2
        fun V hVc hVΩ => (h V hVc hVΩ).of_le (Nat.le_add_left 1 (k + 1))
      exact ⟨hf, D, hD, ih.2 fun V hVc hVΩ =>
        ((hD.mono (SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ))).memWkp_succ_iff.1
          (h V hVc hVΩ)).2⟩

/-- **Local Sobolev classes at every order and exponent.** A function lies in the global
Banach-valued Sobolev class `MemWkp k p V` on every open `V` whose closure is compact and contained
in the open set `Ω` exactly when it lies in `MemWkpLoc p Ω k`, the fibre is complete and the
function is locally integrable on `Ω`. For positive order the last two conditions follow from the
first (`TauCeti.memWkpLoc_succ_iff_forall_memWkp`). At order zero they are needed: `MemWkpLoc p Ω 0`
is local `Lᵖ` membership, which allows an incomplete fibre and, for `p < 1`, functions that are
not locally integrable. -/
theorem forall_isCompact_closure_memWkp_iff_memWkpLoc_and_completeSpace_and_locallyIntegrableOn
    {k : ℕ} :
    (∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      MemWkp k p V f μ) ↔ MemWkpLoc p Ω k f μ ∧ CompleteSpace F ∧ LocallyIntegrableOn f Ω μ := by
  have hreg (h : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      MemWkp k p V f μ) : CompleteSpace F ∧ LocallyIntegrableOn f Ω μ := by
    obtain ⟨g, -, hg⟩ := (forall_isCompact_closure_memWkp_iff.1 h).2 0 k.zero_le Fin.elim0
    exact ⟨hg.completeSpace, hg.locallyIntegrableOn⟩
  cases k with
  | succ k =>
    rw [memWkpLoc_succ_iff_forall_memWkp]
    exact ⟨fun h => ⟨h, hreg h⟩, And.left⟩
  | zero =>
    refine ⟨fun h => ⟨memWkpLoc_zero_iff.2 (forall_isCompact_closure_memWkp_iff.1 h).1, hreg h⟩,
      fun ⟨hf, _, hfi⟩ => forall_isCompact_closure_memWkp_iff.2
        ⟨memWkpLoc_zero_iff.1 hf, fun n hn v => ?_⟩⟩
    obtain rfl : n = 0 := Nat.le_zero.1 hn
    exact ⟨f, memWkpLoc_zero_iff.1 hf, hasWeakIteratedLineDerivOn_self hfi v⟩

/-- **Local Sobolev classes.** For `1 ≤ p`, a real Banach fibre and a measure finite on compact
sets, a function lies in
`MemWkpLoc p Ω k` on an open set `Ω` exactly when it lies in the global Banach-valued
Sobolev class `MemWkp k p V` on every open `V` whose closure is compact and contained in `Ω`.
For positive order these assumptions are unnecessary
(`TauCeti.memWkpLoc_succ_iff_forall_memWkp`); at
every order and exponent, see
`TauCeti.forall_isCompact_closure_memWkp_iff_memWkpLoc_and_completeSpace_and_locallyIntegrableOn`.
-/
theorem memWkpLoc_iff_forall_memWkp [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]
    (hp : 1 ≤ p) {k : ℕ} :
    MemWkpLoc p Ω k f μ ↔ ∀ V : Opens E, IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → MemWkp k p V f μ := by
  rw [forall_isCompact_closure_memWkp_iff_memWkpLoc_and_completeSpace_and_locallyIntegrableOn]
  exact ⟨fun hf => ⟨hf, ‹_›, hf.memLpLoc.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed⟩,
    And.left⟩

/-- **Local Sobolev classes through iterated weak derivatives.** On an open set
`Ω`, a function lies in `MemWkpLoc p Ω (k + 1)` exactly when it is locally `Lᵖ` on `Ω` and, for
every order `n ≤ k + 1` and every tuple of directions `v : Fin n → E`, it has an iterated weak
directional derivative along `v` on `Ω` given by a single function on `E` that is locally `Lᵖ` on
`Ω`. -/
theorem memWkpLoc_succ_iff_forall_exists_hasWeakIteratedLineDerivOn {k : ℕ} :
    MemWkpLoc p Ω (k + 1) f μ ↔ MemLpLoc p Ω f μ ∧ ∀ n ≤ k + 1, ∀ v : Fin n → E,
      ∃ g : E → F, MemLpLoc p Ω g μ ∧ HasWeakIteratedLineDerivOn μ Ω f g v := by
  rw [memWkpLoc_succ_iff_forall_memWkp, forall_isCompact_closure_memWkp_iff]

end TauCeti
