/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.UnitInterval

/-!
# The unit cube parametrization of a torus `E ⧸ Λ`

Let `b` be a real basis of a finite-dimensional real normed space `E`, indexed by `ι`, and let
`Λ` be the lattice it spans over `ℤ`. Reading the unit cube `Iᶥ` in the coordinates of `b` and
projecting to `E ⧸ Λ` gives a continuous map `Module.Basis.cubeToQuotient b Λ : C(Iᶥ, E ⧸ Λ)`,
`y ↦ [∑ i, y i • b i]`. Every point of the torus is hit, by the fractional parts of its
coordinates, and two points of the cube have the same image exactly when their coordinates
differ by integers, so the only identifications are those between opposite faces of the cube.
Since the cube is compact and the torus is Hausdorff, the map is a quotient map: the torus is
the cube with its opposite faces glued.

For `ι = Fin 2` this is the description of a two-torus as a square with opposite edges
identified, by which maps of the torus are read as maps of the square that agree on opposite
edges (for instance in `TauCeti.torusClutchingNumber`).

## Main results

* `Module.Basis.cubeToQuotient`: the map from the unit cube onto `E ⧸ Λ`.
* `Module.Basis.cubeToQuotient_eq_cubeToQuotient_iff`: two points of the cube have the same
  image exactly when their coordinates differ by integers.
* `Module.Basis.cubeToQuotient_surjective`: the map is onto.
* `Module.Basis.isQuotientMap_cubeToQuotient`: the map is a quotient map.
-/

public section

noncomputable section

open Set Submodule Topology
open scoped unitInterval

namespace Module.Basis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : Basis ι ℝ E) (Λ : AddSubgroup E)

/-- The unit cube `Iᶥ`, read in the coordinates of the basis `b`, mapped to the quotient
`E ⧸ Λ`: `y ↦ [∑ i, y i • b i]`. When `Λ` is the `ℤ`-span of `b`, this is the quotient map
exhibiting the torus `E ⧸ Λ` as the cube with opposite faces glued. -/
def cubeToQuotient : C(ι → I, E ⧸ Λ) where
  toFun y := (∑ i, (y i : ℝ) • b i : E)
  continuous_toFun := continuous_quot_mk.comp (by fun_prop)

@[simp]
theorem cubeToQuotient_apply (y : ι → I) :
    b.cubeToQuotient Λ y = ((∑ i, (y i : ℝ) • b i : E) : E ⧸ Λ) :=
  (rfl)

variable {b Λ}

/-- Two points of the unit cube have the same image in the torus `E ⧸ Λ` spanned by `b` exactly
when their coordinates differ by integers. -/
theorem cubeToQuotient_eq_cubeToQuotient_iff (hb : (span ℤ (range b)).toAddSubgroup = Λ)
    {y y' : ι → I} :
    b.cubeToQuotient Λ y = b.cubeToQuotient Λ y' ↔ ∀ i, ∃ n : ℤ, (y' i : ℝ) - y i = n := by
  subst hb
  have h : -(∑ i, (y i : ℝ) • b i) + ∑ i, (y' i : ℝ) • b i = ∑ i, ((y' i : ℝ) - y i) • b i := by
    simp [sub_smul, Finset.sum_sub_distrib, neg_add_eq_sub]
  rw [cubeToQuotient_apply, cubeToQuotient_apply, QuotientAddGroup.eq, h,
    Submodule.mem_toAddSubgroup, b.mem_span_iff_repr_mem ℤ, b.repr_sum_self]
  simp [eq_comm]

/-- The unit cube maps onto the torus `E ⧸ Λ` spanned by `b`: a point is the image of the
fractional parts of its coordinates. -/
theorem cubeToQuotient_surjective (hb : (span ℤ (range b)).toAddSubgroup = Λ) :
    Function.Surjective (b.cubeToQuotient Λ) := by
  subst hb
  refine QuotientAddGroup.mk_surjective.forall.2 fun x ↦ ?_
  refine ⟨fun i ↦ ⟨Int.fract (b.repr x i), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  rw [cubeToQuotient_apply, QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]
  have h : ∑ i, Int.fract (b.repr x i) • b i = ZSpan.fract b x := by
    conv_rhs => rw [← b.sum_repr (ZSpan.fract b x)]
    simp [ZSpan.repr_fract_apply]
  simp only [h, ZSpan.fract_apply, sub_sub_cancel_left]
  exact neg_mem (ZSpan.floor b x).property

/-- The map from the unit cube onto the torus `E ⧸ Λ` spanned by `b` is a quotient map: the torus
carries the topology of the cube with opposite faces glued. -/
theorem isQuotientMap_cubeToQuotient (hb : (span ℤ (range b)).toAddSubgroup = Λ) :
    IsQuotientMap (b.cubeToQuotient Λ) := by
  subst hb
  exact (b.cubeToQuotient _).continuous.isClosedMap.isQuotientMap
    (b.cubeToQuotient _).continuous (cubeToQuotient_surjective rfl)

end Module.Basis
