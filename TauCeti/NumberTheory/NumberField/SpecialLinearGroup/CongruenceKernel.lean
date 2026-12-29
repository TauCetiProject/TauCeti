/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Mennicke
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.Kubota

/-!
# The congruence subgroup property fails over totally complex number fields

Let `K` be a totally complex number field. For every `n ≥ 2` there is a subgroup of finite index in
`SLₙ(𝓞 K)` that contains no principal congruence subgroup of nonzero level. Equivalently, the
congruence kernel of `SLₙ(𝓞 K)` is not trivial.

Let `m` be the number of roots of unity of `K`. At the level `I = (m ^ 2)` the `m`-th power residue
symbol `(a, b) ↦ (b / a)_m` is a Mennicke symbol with values in the group of `m`-th roots of unity,
and it takes all these values. As `m ≥ 2` it is not trivial, and the subgroup is the kernel of the
homomorphism that it defines on `SLₙ(𝓞 K, I)`.

## Main results

* `TauCeti.NumberField.exists_finiteIndex_forall_not_ker_map_le`: a noncongruence subgroup of finite
  index.
* `TauCeti.NumberField.congruenceKernel_ringOfIntegers_ne_bot`: the congruence kernel is not
  trivial.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), Theorem 3.6 and Corollary 4.3.
* J.-P. Serre, *Le problème des groupes de congruence pour `SL₂`*, Ann. of Math. 92 (1970),
  489–527, for `n = 2`.
-/

public section

open Ideal Matrix NumberField NumberField.Units

namespace TauCeti.NumberField

variable (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]

variable {n : ℕ} (hn : 2 ≤ n)

include hn in
/-- **Failure of the congruence subgroup property over a totally complex number field `K`.** For
`n ≥ 2`, some subgroup of finite index in `SLₙ(𝓞 K)` contains no principal congruence subgroup of
nonzero level. -/
theorem exists_finiteIndex_forall_not_ker_map_le :
    ∃ H : Subgroup (SpecialLinearGroup (Fin n) (𝓞 K)), H.FiniteIndex ∧
      ∀ J : Ideal (𝓞 K), J ≠ ⊥ → ¬(SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker ≤ H := by
  set I := span {(torsionOrder K : 𝓞 K) ^ 2}
  have hI : I ≠ ⊥ := by simp [I, torsionOrder_ne_zero]
  -- the power residue symbol of degree the number of roots of unity, at a level of full depth
  have hs := isMennickeSymbol_powerResidueSymbol (I := I) (n := torsionOrder K)
    (localDepthOrder_span_torsionOrder_sq (F := K)).symm.dvd
  refine ⟨(hs.stableKubotaSL n).ker.map (Subgroup.subtype _), ⟨?_⟩, fun J hJ h ↦
    MennickePair.powerResidueSymbol_ne_one hI (fun h1 ↦ ?_)
      (hs.eq_one_of_ker_map_le_map_ker_stableKubotaSL hn hJ h)⟩
  · have := Ring.HasFiniteQuotients.finiteQuotient hI
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  · simpa [h1] using even_torsionOrder K

include hn in
/-- For `n ≥ 2`, the congruence kernel of `SLₙ(𝓞 K)` is not trivial when `K` is a totally complex
number field. -/
theorem congruenceKernel_ringOfIntegers_ne_bot :
    SpecialLinearGroup.congruenceKernel (Fin n) (𝓞 K) ≠ ⊥ := by
  rw [ne_eq, SpecialLinearGroup.congruenceKernel_eq_bot_iff]
  intro h
  obtain ⟨H, hH, hHJ⟩ := exists_finiteIndex_forall_not_ker_map_le K hn
  obtain ⟨J, hJ, hJH⟩ := h H hH
  exact hHJ J hJ hJH

end TauCeti.NumberField
