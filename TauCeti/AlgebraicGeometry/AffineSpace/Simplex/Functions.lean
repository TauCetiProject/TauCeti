/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Simplex
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SectionValue

/-!
# Functions on algebraic simplices and their values at the vertices

Let `R` be a commutative ring. A function on the algebraic `n`-simplex over `R` has a value in `R`
at each of the `n + 1` vertices. This file defines these values and the monoid of functions whose
values at the vertices are units, which is preserved by the pullbacks along maps of simplices. Over
a field these are the functions without zeros at the vertices.

The constant functions are the values of
`AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections`.

## Main declarations

* `AlgebraicGeometry.AffineSpace.simplexVertexEval`: the value of a function at a vertex;
* `AlgebraicGeometry.AffineSpace.simplexVertexUnits`: the monoid of functions with unit values at
  the vertices;
* `AlgebraicGeometry.AffineSpace.simplexVertexValue`: the value of such a function at a vertex, as a
  unit;
* `AlgebraicGeometry.AffineSpace.simplexVertexRatio`: the quotient of its values at two vertices;
* `AlgebraicGeometry.AffineSpace.simplexUnitFunction`: the function `t_0 + c t_1` on the
  `1`-simplex, with values `1` and `c`;
* `AlgebraicGeometry.AffineSpace.topologicalKrullDim_simplex`: the `n`-simplex over a field has
  dimension `n`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
-/

public section

noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (baseRingToGlobalSections)

namespace AlgebraicGeometry.AffineSpace

universe u

variable (R : Type u) [CommRing R] {m n : ℕ}

/-! ### Values at the vertices -/

/-- The value of a function on the algebraic `n`-simplex over `R` at the vertex `i`. -/
def simplexVertexEval (i : Fin (n + 1)) : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤) →+* R :=
  ((simplexVertex (Spec (.of R)) i).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

/-- The value at a vertex is the pullback along the vertex, as an element of `R`. -/
lemma simplexVertexEval_apply (i : Fin (n + 1)) (f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤)) :
    simplexVertexEval R i f =
      (Scheme.ΓSpecIso (.of R)).hom ((simplexVertex (Spec (.of R)) i).appTop f) :=
  (rfl)

/-- The pullback of `f` along the map of simplices induced by `φ` has the value of `f` at `φ i` at
the vertex `i`. -/
@[simp]
lemma simplexVertexEval_simplexMap_appTop (φ : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1))
    (f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤)) :
    simplexVertexEval R i ((simplexMap _ φ).appTop f) = simplexVertexEval R (φ i) f := by
  rw [simplexVertexEval_apply, simplexVertexEval_apply, ← simplexVertex_comp_simplexMap i φ,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The barycentric coordinate `t_j` is `1` at the vertex `j` and `0` at the others. -/
@[simp]
lemma simplexVertexEval_simplexCoord (i j : Fin (n + 1)) :
    simplexVertexEval R i (simplexCoord _ n j) = (Pi.single i 1 : Fin (n + 1) → R) j := by
  rw [simplexVertexEval_apply, simplexVertex_appTop_simplexCoord]
  obtain rfl | h := eq_or_ne j i <;> simp [*]

/-- The value of a constant function is the constant. This is not a `simp` lemma, since `simp`
unfolds the constant function by `baseRingToGlobalSections_apply`. -/
lemma simplexVertexEval_baseRingToGlobalSections (i : Fin (n + 1)) (c : R) :
    simplexVertexEval R i (baseRingToGlobalSections R _ c) = c := by
  rw [simplexVertexEval_apply, ← Scheme.Hom.sectionValue_top,
    Scheme.Hom.sectionValue_baseRingToGlobalSections (simplexVertex_over i)]

/-! ### Functions with unit values at the vertices -/

variable (n) in
/-- The monoid of functions on the algebraic `n`-simplex over `R` whose values at the vertices are
units. -/
def simplexVertexUnits : Submonoid Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤) :=
  ⨅ i, (IsUnit.submonoid R).comap (simplexVertexEval R i)

variable {R}

/-- A function is in `simplexVertexUnits R n` if its values at the vertices are units. -/
@[simp]
lemma mem_simplexVertexUnits_iff {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤)} :
    f ∈ simplexVertexUnits R n ↔ ∀ i, IsUnit (simplexVertexEval R i f) := by
  simp [simplexVertexUnits, Submonoid.mem_iInf, IsUnit.mem_submonoid_iff]

/-- Over a field, a function is in `simplexVertexUnits k n` if its values at the vertices are not
zero. -/
lemma mem_simplexVertexUnits_iff_ne_zero {k : Type u} [Field k]
    {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)} :
    f ∈ simplexVertexUnits k n ↔ ∀ i, simplexVertexEval k i f ≠ 0 := by
  simp only [mem_simplexVertexUnits_iff, isUnit_iff_ne_zero]

/-- A function with unit values at the vertices is not zero. -/
lemma ne_zero_of_mem_simplexVertexUnits [Nontrivial R]
    {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤)} (hf : f ∈ simplexVertexUnits R n) : f ≠ 0 :=
  fun h ↦ (mem_simplexVertexUnits_iff.mp hf 0).ne_zero (by rw [h, map_zero])

/-- Pullbacks along maps of simplices preserve the functions with unit values at the vertices. -/
lemma simplexMap_appTop_mem_simplexVertexUnits (φ : Fin (m + 1) → Fin (n + 1))
    {f : Γ(𝔸(ULift.{u} (Fin n); Spec (.of R)), ⊤)} (hf : f ∈ simplexVertexUnits R n) :
    (simplexMap _ φ).appTop f ∈ simplexVertexUnits R m :=
  mem_simplexVertexUnits_iff.mpr fun i ↦ by
    simpa only [simplexVertexEval_simplexMap_appTop] using mem_simplexVertexUnits_iff.mp hf (φ i)

variable (R) in
/-- The value at the vertex `i` of a function with unit values at the vertices, as a unit. -/
def simplexVertexValue (i : Fin (n + 1)) : simplexVertexUnits R n →* Rˣ :=
  IsUnit.liftRight ((simplexVertexEval R i : _ →* R).comp (simplexVertexUnits R n).subtype)
    fun f ↦ mem_simplexVertexUnits_iff.mp f.property i

/-- The unit `simplexVertexValue R i f` is the value of `f` at the vertex `i`. -/
@[simp]
lemma coe_simplexVertexValue (i : Fin (n + 1)) (f : simplexVertexUnits R n) :
    (simplexVertexValue R i f : R) = simplexVertexEval R i f.val :=
  (rfl)

variable (R) in
/-- The quotient of the values of a function at the vertices `j` and `i`. -/
def simplexVertexRatio (i j : Fin (n + 1)) : simplexVertexUnits R n →* Rˣ :=
  simplexVertexValue R j / simplexVertexValue R i

/-- The vertex ratio of `f` is `f(j) / f(i)`. -/
@[simp]
lemma simplexVertexRatio_apply (i j : Fin (n + 1)) (f : simplexVertexUnits R n) :
    simplexVertexRatio R i j f = simplexVertexValue R j f / simplexVertexValue R i f :=
  (rfl)

variable (R) in
/-- The function `t_0 + c t_1` on the algebraic `1`-simplex over `R`, with values `1` and `c` at the
vertices. -/
def simplexUnitFunction (c : Rˣ) : simplexVertexUnits R 1 :=
  ⟨simplexCoord _ 1 0 + baseRingToGlobalSections R _ c * simplexCoord _ 1 1,
    mem_simplexVertexUnits_iff.mpr fun i ↦ by
      rw [map_add, map_mul, simplexVertexEval_baseRingToGlobalSections]
      fin_cases i <;> simp⟩

/-- The function underlying `simplexUnitFunction R c` is `t_0 + c t_1`. -/
@[simp]
lemma coe_simplexUnitFunction (c : Rˣ) : (simplexUnitFunction R c).val =
    simplexCoord _ 1 0 + baseRingToGlobalSections R _ c.val * simplexCoord _ 1 1 :=
  (rfl)

/-- The value of `t_0 + c t_1` at the first vertex is `1`. -/
@[simp]
lemma simplexVertexValue_zero_simplexUnitFunction (c : Rˣ) :
    simplexVertexValue R 0 (simplexUnitFunction R c) = 1 := by
  ext
  rw [coe_simplexVertexValue, coe_simplexUnitFunction, map_add, map_mul]
  simp

/-- The value of `t_0 + c t_1` at the second vertex is `c`. -/
@[simp]
lemma simplexVertexValue_one_simplexUnitFunction (c : Rˣ) :
    simplexVertexValue R 1 (simplexUnitFunction R c) = c := by
  ext
  rw [coe_simplexVertexValue, coe_simplexUnitFunction, map_add, map_mul,
    simplexVertexEval_baseRingToGlobalSections]
  simp

/-! ### Dimension -/

variable (k : Type u) [Field k]

/-- The algebraic `n`-simplex over a field has dimension `n`. -/
lemma topologicalKrullDim_simplex :
    topologicalKrullDim 𝔸(ULift.{u} (Fin n); Spec (.of k)) = n := by
  rw [(SpecIso (ULift.{u} (Fin n)) (.of k)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_Spec_mvPolynomial, ringKrullDim_eq_zero_of_field]
  simp

/-- The generic point of the algebraic `n`-simplex over a field has dimension `n`. -/
lemma height_genericPoint_simplex :
    Order.height (genericPoint 𝔸(ULift.{u} (Fin n); Spec (.of k))) = n := by
  have h := (genericPoint_spec 𝔸(ULift.{u} (Fin n); Spec (.of k))).height_eq_topologicalKrullDim
  rw [topologicalKrullDim_simplex] at h
  exact_mod_cast h

end AlgebraicGeometry.AffineSpace
