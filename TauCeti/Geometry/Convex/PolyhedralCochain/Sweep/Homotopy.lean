/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Cochain
public import TauCeti.Geometry.Convex.PolyhedralCochain.Transverse.Coboundary
import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Boundary

/-!
# The sweep homotopy on polyhedral cochains

On cochains transverse to an integral direction, negative-ray sweep satisfies
`d S + S d = -id`. The two sides are equal as cochains, so this applies even
when signed facets cancel only after subdivision. A closed transverse cochain is
cancelled by the coboundary of its sweep. Choosing a common integral direction
for a finite presentation gives exactness in every positive codimension.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Sweep/Homotopy.lean` and
`Mei/Geometry/Convex/PolyhedralCochain/Exact.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
See Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
[arXiv:1503.06183](https://arxiv.org/abs/1503.06183), proof of Theorem 2.6.
-/

public section

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Sweeping and taking the coboundary anticommute up to the negative source cochain.
The second term uses the coboundary restricted to the same transverse direction. -/
theorem coboundary_sweep_add_sweep_coboundary (n : N)
    (x : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n)) :
    coboundary (sweep n x) + sweep n (transverseCoboundary (i n) x) =
      -(x : PolyhedralCochain R h E (k + 1)) := by
  have he : coboundary ∘ₗ sweep n + sweep n ∘ₗ transverseCoboundary (i n) =
      -(transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n)).subtype := by
    apply transverse_hom_ext (i n)
    intro σ hn c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      Submodule.subtype_apply]
    rw [sweep_mk n σ hn c, coboundary_mk, transverseCoboundary_mk σ hn c,
      σ.cellCoboundary_sweep n hn c, sub_add_cancel]
  exact LinearMap.congr_fun he x

/-- The coboundary of the sweep cancels its source exactly when the source is closed. -/
@[simp]
theorem coboundary_sweep_eq_neg_iff (n : N)
    (x : transverseSubmodule (R := R) (h := h) (E := E) (k := k + 1) (i n)) :
    coboundary (sweep n x) = -(x : PolyhedralCochain R h E (k + 1)) ↔
      coboundary (x : PolyhedralCochain R h E (k + 1)) = 0 := by
  constructor
  · intro hx
    simpa only [coboundary_coboundary, map_neg, zero_eq_neg] using congrArg coboundary hx
  · intro hx
    have hzero : transverseCoboundary (i n) x = 0 :=
      Subtype.ext (by simpa only [coe_transverseCoboundary, ZeroMemClass.coe_zero] using hx)
    simpa only [hzero, map_zero, add_zero] using coboundary_sweep_add_sweep_coboundary n x

/-- The polyhedral cochain complex is exact in positive codimension. The negative
sweep along any common transverse integral direction gives a primitive. -/
theorem coboundary_eq_zero_iff_exists_coboundary (x : PolyhedralCochain R h E (k + 1)) :
    coboundary x = 0 ↔ ∃ y : PolyhedralCochain R h E k, coboundary y = x := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_mem_transverseSubmodule x
    refine ⟨-sweep n ⟨x, hn⟩, ?_⟩
    rw [map_neg, (coboundary_sweep_eq_neg_iff n ⟨x, hn⟩).mpr hx, neg_neg]
  · rintro ⟨y, rfl⟩
    exact coboundary_coboundary y

end TauCeti.PolyhedralCochain
