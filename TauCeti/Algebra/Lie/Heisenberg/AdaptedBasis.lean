/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtration.AdaptedBasis
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# The standard basis of the Heisenberg Lie algebra is adapted and nesting

The standard basis `(x, y, z)` of the Heisenberg Lie algebra (`TauCeti.heisenbergBasis`), with
weights `(1, 1, 2)`, is adapted to the lower central filtration `F 1 = L`, `F 2 = R ∙ z`,
`F 3 = 0` (`TauCeti.isAdapted_lowerCentral_heisenbergBasis`). Since these weights are monotone,
the basis has the nesting property (`TauCeti.isNesting_heisenbergBasis`). The order matters: over a
nontrivial ring the reordered basis `(x, z, y)` is not nesting
(`TauCeti.not_isNesting_heisenbergBasis_reindex_swap`), because `⁅x, y⁆ = z` does not lie in the
span of the basis vectors after `y`.
-/

public section

open LieModule Module Set Submodule

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The standard basis `(x, y, z)` of the Heisenberg Lie algebra with weights `(1, 1, 2)` is
adapted to its lower central filtration. -/
theorem isAdapted_lowerCentral_heisenbergBasis :
    (LieFiltration.lowerCentral R (heisenberg R)).IsAdapted (heisenbergBasis R) ![1, 1, 2] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun j hj ↦ ?_⟩
  rw [LieFiltration.lowerCentral_layer_eq_toSubmodule]
  rcases Nat.lt_or_ge j 3 with hj3 | hj3
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · have huniv : {i : Fin 3 | 1 ≤ ![1, 1, 2] i} = univ := by
        ext i; fin_cases i <;> simp
      simp [huniv]
    · have htwo : {i : Fin 3 | 2 ≤ ![1, 1, 2] i} = {2} := by
        ext i; fin_cases i <;> simp
      rw [htwo, image_singleton, heisenbergBasis_two,
        lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]
  · have hempty : {i : Fin 3 | j ≤ ![1, 1, 2] i} = ∅ := by
        ext i; fin_cases i <;> simp <;> omega
    rw [hempty, image_empty, span_empty, lowerCentralSeries_eq_bot_of_le (by omega : 2 ≤ j - 1)
      (lowerCentralSeries_heisenberg_two R), LieSubmodule.bot_toSubmodule]

/-- The standard basis `(x, y, z)` of the Heisenberg Lie algebra has the nesting property. -/
theorem isNesting_heisenbergBasis : (heisenbergBasis R).IsNesting :=
  (isAdapted_lowerCentral_heisenbergBasis R).isNesting (Fin.monotone_iff_le_succ.mpr (by decide))

/-- Over a nontrivial ring, the reordered basis `(x, z, y)` of the Heisenberg Lie algebra does not
have the nesting property: `⁅x, y⁆ = z` has a nonzero coordinate at `z`, which comes before `y`. -/
theorem not_isNesting_heisenbergBasis_reindex_swap [Nontrivial R] :
    ¬ ((heisenbergBasis R).reindex (Equiv.swap 1 2)).IsNesting := fun h ↦ by
  have h01 := h.repr_lie_eq_zero 0 (show (1 : Fin 3) ≤ 2 by decide)
  simp [Equiv.swap_apply_of_ne_of_ne, ← heisenbergBasis_two] at h01

end TauCeti
