/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Root.Point
public import TauCeti.Geometry.RealAlgebraic.Stack.Sectors

/-!
# Analytic cells described by root data

Let `D` be a delineation, over a `d`-dimensional real analytic submanifold `S ⊆ ℝⁿ`, of a family
of polynomials. The indexed root expressions of a member with coefficients analytic on `S` are
analytic on `S`. The cell of a point `w` is described by root data (`TauCeti.rootDataSet`) and
placed in `ℝⁿ⁺¹` by `TauCeti.cylinder`. It is an analytic submanifold of dimension `d` when `w.2` is
a root over `w.1` of some member with coefficients analytic on `S`, and of dimension `d + 1` when
it is a root over `w.1` of no member.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*,
  Springer (1998), 242–268 (analytic delineability and lifting).
-/

public section

open Finset Polynomial

namespace TauCeti.Delineation

variable {n d : ℕ} {S : Set (Fin n → ℝ)} {ι : Type*} {P : ι → (Fin n → ℝ) → ℝ[X]}
  (D : Delineation fun k (x : S) ↦ P k x)

/-- The `b`-th distinct real root of a member of a delineated family is analytic on the base when
the coefficients of that member are. Only the values of the ambient function `r` on the base
matter. -/
theorem analyticOnSubmanifold_orderEmbOfFin_roots_toFinset (hS : IsAnalyticSubmanifold d S)
    {k : ι} (hcoeff : ∀ j, AnalyticOnSubmanifold d (fun x ↦ (P k x).coeff j) S)
    {b : Fin #(D.rootIndices k)} {r : (Fin n → ℝ) → ℝ}
    (hr : ∀ x : S, r x =
      (P k x).roots.toFinset.orderEmbOfFin (D.card_roots_toFinset k x) b) :
    AnalyticOnSubmanifold d r S :=
  D.analyticOnSubmanifold_root_of_multiplicity_pos hS hcoeff (D.multiplicity_rootOrderEmb_pos k b)
    fun x ↦ (hr x).trans (D.orderEmbOfFin_roots_toFinset k x b)

include D in
/-- If the height of `w` is a root, over the base point of `w`, of some member with analytic
coefficients, then the cell described by the root data at `w` is an analytic submanifold of the
dimension of the base. -/
theorem isAnalyticSubmanifold_image_cylinder_rootDataSet_of_mem (hS : IsAnalyticSubmanifold d S)
    {k : ι} (hcoeff : ∀ j, AnalyticOnSubmanifold d (fun x ↦ (P k x).coeff j) S)
    {w : S × ℝ} (hw : w.2 ∈ (P k w.1).roots.toFinset) :
    IsAnalyticSubmanifold d (cylinder S '' rootDataSet (fun k (x : S) ↦ P k x) w) := by
  obtain ⟨_, hroot⟩ := D.mem_roots_toFinset_and_card_filter_lt_iff.1 ⟨hw, rfl⟩
  rw [D.rootDataSet_eq_sectionSet (mem_sectionSet.2 hroot)]
  exact D.isAnalyticSubmanifold_sectionSet_of_multiplicity_pos hS hcoeff
    (D.multiplicity_rootOrderEmb_pos k _)

include D in
/-- If the height of `w` is a root of no member over the base point of `w`, then the cell
described by the root data at `w` is an analytic submanifold of dimension one more than the base.
No analyticity of the coefficients is needed. -/
theorem isAnalyticSubmanifold_image_cylinder_rootDataSet_of_forall_notMem
    (hS : IsAnalyticSubmanifold d S) {w : S × ℝ} (hw : ∀ k, w.2 ∉ (P k w.1).roots.toFinset) :
    IsAnalyticSubmanifold (d + 1) (cylinder S '' rootDataSet (fun k (x : S) ↦ P k x) w) := by
  rcases D.exists_rootDataSet_eq w with ⟨i, hi⟩ | ⟨j, hj⟩
  · -- a point of a section is a root of some member
    have hwi : w ∈ sectionSet D.root i := hi ▸ mem_rootDataSet_self w
    obtain ⟨k, hk⟩ := D.exists_root_mem_roots_toFinset i w.1
    exact absurd (mem_sectionSet.1 hwi ▸ hk) (hw k)
  · rw [hj]
    exact isAnalyticSubmanifold_image_cylinder_sectorSet hS D.continuous_root D.strictMono_root j

end TauCeti.Delineation
