/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.AlgebraicTopology.DividedPowerSimplex.Pullback
import TauCeti.Data.Fin.PredAbove

/-!
# The simplicial DG algebra of relative divided-power forms

The relative divided-power forms `Ω([n], R)` on the simplices with vertex sets `Fin (n + 1)`,
with the pullbacks along the maps of the simplex category, form a simplicial differential graded
`R`-algebra `TauCeti.DividedPowerSimplex.simplicialDGAlgebra R`. Its compatible families over the
simplices of a simplicial set are the divided-power forms on that simplicial set.

The faces set a coordinate `xᵢ`, its positive divided powers and its differential to zero, and
reindex the other coordinates. The degeneracies add two adjacent coordinates, so they send `γᵣ(xᵢ)`
to `∑_{a + b = r} γₐ(xᵢ) γ_b(xᵢ₊₁)`.

## Main definitions

* `TauCeti.DividedPowerSimplex.simplicialDGAlgebra R`: the simplicial DG algebra
  `[n] ↦ Ω([n], R)`.

## Main results

* `TauCeti.DividedPowerSimplex.simplicialDGAlgebra_map_hom`,
  `TauCeti.DividedPowerSimplex.simplicialDGAlgebra_map_δ_hom`,
  `TauCeti.DividedPowerSimplex.simplicialDGAlgebra_map_σ_hom`: the simplicial operators are the
  pullbacks along the vertex maps.
* `TauCeti.DividedPowerSimplex.map_succAbove_dpCoord_succ_self`,
  `TauCeti.DividedPowerSimplex.map_succAbove_dcoord_self`: the `i`-th face kills the positive
  divided powers and the differential of `xᵢ`.
* `TauCeti.DividedPowerSimplex.map_predAbove_dpCoord_self`,
  `TauCeti.DividedPowerSimplex.map_predAbove_dcoord_self`: the `i`-th degeneracy on `γᵣ(xᵢ)` and
  `dxᵢ`.

## Implementation notes

The simplicial DG algebra, its structure maps and the formulas for faces and degeneracies follow
the polynomial forms `TauCeti.PolynomialSimplex.simplicialDGAlgebra` of
`TauCeti/AlgebraicTopology/RationalHomotopy/PolynomialSimplex/Forms.lean`, including the
computation of the fibre of a degeneracy over the collapsed vertex.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.4)]
-/

public section

open CategoryTheory Opposite

namespace TauCeti.DividedPowerSimplex

universe u

section Simplicial

variable (R : Type u) [CommRing R]

/-- The simplicial differential graded `R`-algebra of relative divided-power forms: in simplicial
degree `n` it is `Ω([n], R) = TauCeti.DividedPowerSimplex.Forms R (Fin (n + 1))`, and a map of the
simplex category acts by pullback along the map of vertices. -/
@[expose]
noncomputable def simplicialDGAlgebra : SimplexCategoryᵒᵖ ⥤ DGAlgCat.{u} R where
  obj n := DGAlgCat.of R (isDGAlgebra R (Fin (n.unop.len + 1)))
  map f := DGAlgCat.ofHom (pullback R f.unop.toOrderHom)
  map_id _ := DGAlgCat.hom_ext (pullback_id R)
  map_comp f g :=
    DGAlgCat.hom_ext (pullback_comp_pullback R f.unop.toOrderHom g.unop.toOrderHom).symm

/-- In simplicial degree `n`, the simplicial DG algebra is the DG algebra of relative
divided-power forms on the simplex with vertex set `Fin (n + 1)`. -/
theorem simplicialDGAlgebra_obj (n : SimplexCategoryᵒᵖ) :
    (simplicialDGAlgebra R).obj n = DGAlgCat.of R (isDGAlgebra R (Fin (n.unop.len + 1))) :=
  (rfl)

/-- The simplicial operator of a map of the simplex category is the pullback along its map of
vertices. -/
@[simp]
theorem simplicialDGAlgebra_map_hom {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((simplicialDGAlgebra R).map f).hom = pullback R f.unop.toOrderHom :=
  (rfl)

/-- The face operator `∂ᵢ`, the image of `SimplexCategory.δ i`, is the pullback along
`Fin.succAbove i`. -/
@[simp high]
theorem simplicialDGAlgebra_map_δ_hom {n : ℕ} (i : Fin (n + 2)) :
    ((simplicialDGAlgebra R).map (SimplexCategory.δ i).op).hom = pullback R i.succAbove := by
  rw [simplicialDGAlgebra_map_hom]
  exact congrArg (pullback R) (SimplexCategory.coe_δ i)

/-- The degeneracy operator `sᵢ`, the image of `SimplexCategory.σ i`, is the pullback along
`Fin.predAbove i`. -/
@[simp high]
theorem simplicialDGAlgebra_map_σ_hom {n : ℕ} (i : Fin (n + 1)) :
    ((simplicialDGAlgebra R).map (SimplexCategory.σ i).op).hom = pullback R i.predAbove := by
  rw [simplicialDGAlgebra_map_hom]
  exact congrArg (pullback R) (SimplexCategory.coe_σ i)

end Simplicial

/-! ### Faces and degeneracies on the coordinates -/

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] {n : ℕ}

/-- The `i`-th face sets the positive divided powers of `xᵢ` to zero. -/
@[simp]
theorem map_succAbove_dpCoord_succ_self (i : Fin (n + 2)) (r : ℕ) :
    DividedPowerSimplex.map S i.succAbove (dpCoord R (Fin (n + 2)) (r + 1) i) = 0 :=
  map_dpCoord_succ_of_notMem_range S _ (by simp) r

/-- The `i`-th face sets `dxᵢ` to zero. -/
theorem map_succAbove_dcoord_self (i : Fin (n + 2)) :
    DividedPowerSimplex.map S i.succAbove (dcoord R (Fin (n + 2)) i) = 0 :=
  map_dcoord_of_notMem_range S _ (by simp)

/-- The `i`-th face reindexes the divided powers of the coordinates other than `xᵢ`. -/
@[simp]
theorem map_succAbove_dpCoord_succAbove (i : Fin (n + 2)) (r : ℕ) (j : Fin (n + 1)) :
    DividedPowerSimplex.map S i.succAbove (dpCoord R (Fin (n + 2)) r (i.succAbove j)) =
      dpCoord S (Fin (n + 1)) r j :=
  map_dpCoord_of_fiber_eq_singleton S _ (fun _ ↦ Fin.succAbove_right_inj) r

/-- The `i`-th face reindexes the differentials of the coordinates other than `xᵢ`. -/
theorem map_succAbove_dcoord_succAbove (i : Fin (n + 2)) (j : Fin (n + 1)) :
    DividedPowerSimplex.map S i.succAbove (dcoord R (Fin (n + 2)) (i.succAbove j)) =
      dcoord S (Fin (n + 1)) j :=
  map_dcoord_of_fiber_eq_singleton S _ fun _ ↦ Fin.succAbove_right_inj

/-- The `i`-th degeneracy sends `γᵣ(xᵢ)` to `∑_{a + b = r} γₐ(xᵢ) γ_b(xᵢ₊₁)`. -/
theorem map_predAbove_dpCoord_self (i : Fin (n + 1)) (r : ℕ) :
    DividedPowerSimplex.map S i.predAbove (dpCoord R (Fin (n + 1)) r i) =
      ∑ a ∈ Finset.antidiagonal r,
        dpCoord S (Fin (n + 2)) a.1 i.castSucc * dpCoord S (Fin (n + 2)) a.2 i.succ :=
  map_dpCoord_of_fiber_eq_pair S _ Fin.castSucc_lt_succ.ne (fun _ ↦ Fin.predAbove_eq_self_iff) r

/-- The `i`-th degeneracy sends `dxᵢ` to `dxᵢ + dxᵢ₊₁`. -/
theorem map_predAbove_dcoord_self (i : Fin (n + 1)) :
    DividedPowerSimplex.map S i.predAbove (dcoord R (Fin (n + 1)) i) =
      dcoord S (Fin (n + 2)) i.castSucc + dcoord S (Fin (n + 2)) i.succ := by
  rw [← differential_coord, ← differential_map, ← dpCoord_one, map_predAbove_dpCoord_self]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

end TauCeti.DividedPowerSimplex
