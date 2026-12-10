/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.GraphStep.Locality
import TauCeti.Analysis.Sobolev.Local.W1p

/-!
# Planar local Sobolev classes and Banach-valued `W^{k,p}`

On an open set `Ω ⊆ ℂ`, the planar local Sobolev class `TauCeti.MemWkpLoc p Ω k` is defined
recursively: a function lies in it when it is locally `Lᵖ` on `Ω` and, for positive order, has a
weak Fréchet derivative on `Ω` lying in the class of the preceding order. The global
Banach-valued class `TauCeti.MemWkp k p V` on an open set `V` instead asks for an `Lᵖ(V)` iterated
weak directional derivative along every tuple of at most `k` directions.

This file compares the two. A function lies in `MemWkpLoc p Ω k` exactly when it lies in
`MemWkp k p V` on every open `V` whose closure is compact and contained in `Ω`. Equivalently, it
and all its iterated weak directional derivatives through order `k` are locally `Lᵖ` on `Ω`,
each derivative being a single function on `ℂ`. The fibre is an arbitrary real Banach space and
the exponent may be infinite.

## Main declarations

* `TauCeti.memWkpLoc_succ_iff_forall_memWkp`: for positive order the comparison holds for every
  exponent and every real normed fibre. Both sides force completeness of the fibre.
* `TauCeti.memWkpLoc_iff_forall_memWkp`: the comparison at every order, including order zero,
  for `1 ≤ p` and a Banach fibre. At order zero, `MemWkpLoc p Ω 0` is local `Lᵖ` membership,
  while `MemWkp 0 p V` also demands local integrability and a complete fibre; the two
  assumptions supply these.
* `TauCeti.memWkpLoc_succ_iff_exists_hasWeakIteratedLineDerivOn`: positive-order membership through
  locally `Lᵖ` iterated weak directional derivatives on `Ω`.

## The argument

At order one, `MemWkpLoc p Ω 1` is `TauCeti.MemW1pLoc p Ω`
(`TauCeti.memWkpLoc_one_iff_memW1pLoc`), which is compared with `MemWkp 1 p V` on relatively
compact subdomains by `TauCeti.memW1pLoc_iff_forall_memWkp_one`. For the inductive step, fix a
weak Fréchet derivative `D` of `f` on `Ω`. On each subdomain `V`,
`TauCeti.HasWeakFDerivOn.memWkp_succ_iff` reduces `f ∈ W^{k+2,p}(V)` to `f ∈ Lᵖ(V)` and
`D ∈ W^{k+1,p}(V)`, and the induction hypothesis applies to `D`. Conversely, the order-one
comparison supplies a single weak derivative `D` on all of `Ω` from the subdomain conditions.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (local Sobolev spaces).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.5 (weak derivatives of Bochner functions).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {f : ℂ → F}

/-- **Planar local Sobolev classes of positive order.** On an open planar set `Ω`, a function lies
in `MemWkpLoc p Ω (k + 1)` exactly when it lies in the global Banach-valued Sobolev class
`MemWkp (k + 1) p V` on every open `V` whose closure is compact and contained in `Ω`. This holds
for every exponent, including infinity, and every real normed fibre: either side forces the
fibre to be complete. -/
theorem memWkpLoc_succ_iff_forall_memWkp {k : ℕ} :
    MemWkpLoc p Ω (k + 1) f ↔ ∀ V : Opens ℂ, IsCompact (closure (V : Set ℂ)) →
      closure (V : Set ℂ) ⊆ Ω → MemWkp (k + 1) p V f := by
  induction k generalizing F with
  | zero => rw [memWkpLoc_one_iff_memW1pLoc, memW1pLoc_iff_forall_memWkp_one]
  | succ k ih =>
    rw [memWkpLoc_succ_iff_of_isOpen]
    constructor
    · rintro ⟨hf, D, hD, hDk⟩ V hVc hVΩ
      exact ((hD.mono (subset_closure.trans hVΩ)).memWkp_succ_iff).2
        ⟨hf.memLp_restrict_of_isCompact_closure hVc hVΩ, ih.1 hDk V hVc hVΩ⟩
    · intro h
      obtain ⟨hf, D, hD, -⟩ := memW1pLoc_iff.1 <| memW1pLoc_iff_forall_memWkp_one.2
        fun V hVc hVΩ => (h V hVc hVΩ).of_le (Nat.le_add_left 1 (k + 1))
      exact ⟨hf, D, hD, ih.2 fun V hVc hVΩ =>
        ((hD.mono (subset_closure.trans hVΩ)).memWkp_succ_iff.1 (h V hVc hVΩ)).2⟩

/-- **Planar local Sobolev classes.** For `1 ≤ p` and a real Banach fibre, a function lies in
`MemWkpLoc p Ω k` on an open planar set `Ω` exactly when it lies in the global Banach-valued
Sobolev class `MemWkp k p V` on every open `V` whose closure is compact and contained in `Ω`.
For positive order neither assumption is needed (`TauCeti.memWkpLoc_succ_iff_forall_memWkp`). -/
theorem memWkpLoc_iff_forall_memWkp [CompleteSpace F] (hp : 1 ≤ p) {k : ℕ} :
    MemWkpLoc p Ω k f ↔ ∀ V : Opens ℂ, IsCompact (closure (V : Set ℂ)) →
      closure (V : Set ℂ) ⊆ Ω → MemWkp k p V f := by
  cases k with
  | succ k => exact memWkpLoc_succ_iff_forall_memWkp
  | zero =>
    rw [memWkpLoc_zero_iff, forall_isCompact_closure_memWkp_iff]
    refine ⟨fun hf => ⟨hf, fun n hn v => ?_⟩, And.left⟩
    obtain rfl : n = 0 := Nat.le_zero.1 hn
    exact ⟨f, hf, hasWeakIteratedLineDerivOn_self
      (hf.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed) v⟩

/-- **Planar local Sobolev classes through iterated weak derivatives.** On an open planar set
`Ω`, a function lies in `MemWkpLoc p Ω (k + 1)` exactly when it is locally `Lᵖ` on `Ω` and, for
every order `n ≤ k + 1` and every tuple of directions `v : Fin n → ℂ`, it has an iterated weak
directional derivative along `v` on `Ω` that is a single locally `Lᵖ` function on `ℂ`. -/
theorem memWkpLoc_succ_iff_exists_hasWeakIteratedLineDerivOn {k : ℕ} :
    MemWkpLoc p Ω (k + 1) f ↔ MemLpLoc p Ω f ∧ ∀ n ≤ k + 1, ∀ v : Fin n → ℂ,
      ∃ g : ℂ → F, MemLpLoc p Ω g ∧ HasWeakIteratedLineDerivOn volume Ω f g v := by
  rw [memWkpLoc_succ_iff_forall_memWkp, forall_isCompact_closure_memWkp_iff]

end TauCeti
