/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Triple.SpincAdmissibility
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The grading shift of a triangle domain

The holomorphic triangle map of a pointed Heegaard triple diagram `(Σ, α, β, γ, z)` sends
`x ⊗ y`, for generators `x ∈ T_α ∩ T_β` and `y ∈ T_β ∩ T_γ`, to the sum over the generators
`w ∈ T_α ∩ T_γ` and the triangle classes `ψ` from `x`, `y` to `w` of Maslov index zero of the count
of holomorphic representatives of `ψ` times `U ^ {n_z(ψ)} w`. When the three Heegaard diagrams
`(α, β)`, `(β, γ)`, `(α, γ)` carry Maslov gradings `gr`, the term `U ^ {n_z(ψ)} w` has degree
`gr(w) - 2 n_z(ψ)`, so the degree of the map on the class `ψ` is

`Δ(ψ) = gr(w) - gr(x) - gr(y) + μ(ψ) - 2 n_z(ψ)`,

written here for a class of any Maslov index, so that it is defined whether or not the class is
counted. This is `TauCeti.HeegaardTripleRegionSystem.gradingShift`, for the abstract incidence
data `TauCeti.HeegaardTripleRegionSystem` of a triple, with Sarkar's Maslov index
`TauCeti.HeegaardTripleRegionSystem.maslovIndex` of the domain of `ψ` and its multiplicities at the
basepoints. In Ozsváth and Szabó's construction of absolute gradings, the gradings are fixed by
requiring that the triangle map of a two-handle cobordism `W` in a spin^c structure `s` shifts
degree by `(c₁(s)² - 2χ(W) - 3σ(W)) / 4`; this topological value of the shift is not formalized
here.

The Maslov gradings of the three diagrams are read in the regions of the triple, as the disk
domains `TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween` and its counterparts are:
a Maslov grading of `(α, β)` is a function `gr` on its generators with
`gr(x) - gr(x') = e(D) + n_x(D) + n_{x'}(D) - 2 n_z(D)` for every disk domain `D` from `x` to `x'`
(`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaMaslovGrading`), where `e(D) + n_x(D) + n_{x'}(D)`
is Lipshitz's Maslov index of `D`. The triple data records the regions of the triple, which
refine those of each of its three diagrams, so these gradings are stated directly in the triple.
Such a grading is one function on *all* generators of its diagram, so it forces every periodic
domain `P` of the diagram to have Maslov index `e(P) + 2 n_x(P) = 0` at every generator `x`
(`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaMaslovGrading.eulerMeasure_add_two_mul_eq_zero`
and its counterparts). On a geometric diagram `e(P) + 2 n_x(P)` is the pairing of `c₁(s_z(x))`
with the class of `P`, so a Maslov grading exists only when every generator of the diagram lies in
a torsion spin^c structure, and the results below say nothing about a diagram with some
non-torsion generator. The genus-one push-off triple of
`TauCeti.LowDimTopology.Heegaard.Triple.PushOff.Torus`, whose `(β, γ)` diagram is a diagram of
`S¹ × S²` with both generators in its torsion spin^c structure, carries such gradings.

The additivity of the Maslov index at the three corners of a triangle domain
(`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaDomainBetween.maslovIndex_add` and its two
counterparts) shows that `Δ` is unchanged by juxtaposing a disk domain at any corner, and the
Maslov gradings of the three diagrams kill the Maslov indices of their periodic domains, so `Δ`
is unchanged by adding sums of doubly periodic domains. Hence `Δ` is the same for any two triangle
domains related by juxtapositions at the corners and a sum of doubly periodic domains
(`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.gradingShift_eq_of_sub_mem`). On a
geometric triple these are the triangle classes in one spin^c structure of the four-manifold
`X_{αβγ}` (Ozsváth–Szabó, §8.1), so the triangle map is homogeneous on each spin^c
structure. Adding a triply periodic domain changes `Δ` by the change of the Maslov index
(`TauCeti.HeegaardTripleRegionSystem.gradingShift_add_of_mem_triplyPeriodicDomains`), the
combinatorial counterpart of the change of the Chern class pairing.

Conversely, the invariance of `Δ` under juxtaposition at one corner characterizes the Maslov
gradings of the diagram at that corner, once every generator there is a corner of some triangle
domain (`TauCeti.HeegaardTripleRegionSystem.isAlphaGammaMaslovGrading_iff` and its two
counterparts). This is the form in which a grading of the third diagram is defined from the
gradings of the other two and reference triangle classes: the value at `w` is read off from the
shift of a triangle domain with corner `w`.

## Main definitions

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `IsAlphaBetaMaslovGrading`, `IsBetaGammaMaslovGrading`, `IsAlphaGammaMaslovGrading`: Maslov
  gradings of the three Heegaard diagrams of the triple.
* `gradingShift`: the grading shift `Δ(E) = gr(w) - gr(x) - gr(y) + μ(E) - 2 n_z(E)` of a triangle
  domain `E` with corners `x`, `y`, `w`.

## Main results

In the namespace `TauCeti.HeegaardTripleRegionSystem`:

* `IsAlphaBetaDomainBetween.gradingShift_add`, `IsBetaGammaDomainBetween.gradingShift_add` and
  `IsTriangleDomain.gradingShift_add`: invariance under juxtaposition at the three corners.
* `gradingShift_add_of_mem_triplyPeriodicDomains` and
  `IsTriangleDomain.gradingShift_add_of_mem_doublyPeriodicDomains`: the effect of periodic
  domains.
* `gradingShift_zsmul_one_add`: adding copies of the whole surface does not change the shift when
  the Euler characteristic matches the number of basepoints, for instance on a singly pointed
  triple of genus `n`.
* `IsTriangleDomain.gradingShift_eq_of_sub_mem`: the shift is the same for triangle domains in one
  class, and `IsTriangleDomain.sub_sub_eq_of_sub_mem_of_maslovIndex_eq_zero`: the triangle map is
  homogeneous on each class.
* `isAlphaBetaMaslovGrading_iff`, `isBetaGammaMaslovGrading_iff` and
  `isAlphaGammaMaslovGrading_iff`: the Maslov gradings of each diagram are the functions for
  which juxtaposition at the corresponding corner preserves the shift.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §8.1 (triangle classes, their spin^c
  structures, and the triangle maps).
* P. Ozsváth and Z. Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
  Adv. Math. **202** (2006), [arXiv:math/0110169](https://arxiv.org/abs/math/0110169), §7
  (absolute gradings defined through triangle classes, and the degree of the cobordism maps in
  Theorem 7.1).
* S. Sarkar, *Maslov index formulas for Whitney n-gons*, J. Symplectic Geom. **9** (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), Theorem 3.3 (additivity of the
  Maslov index of triangle domains).
-/

public section

open Finset

namespace TauCeti

namespace HeegaardTripleRegionSystem

variable {n : ℕ} {PointAB PointBC PointAC Region Basepoint : Type*}
  {T : HeegaardTripleRegionSystem n PointAB PointBC PointAC Region Basepoint}
  [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] [Fintype Basepoint]

section MaslovGrading

variable (T) in
/-- A **Maslov grading** of the Heegaard diagram `(Σ, α, β)` of the triple, read in the regions of
the triple: a rational grading `gr` of its generators with
`gr(x) - gr(x') = e(D) + n_x(D) + n_{x'}(D) - 2 n_z(D)` for every domain `D` from `x` to `x'`, where
`e(D) + n_x(D) + n_{x'}(D)` is Lipshitz's Maslov index of `D` for the region Euler
characteristics `χ` and `n_z(D)` is the sum of the multiplicities of `D` at the basepoints.

It constrains every generator, so it can hold only when every periodic domain `P` of `(Σ, α, β)`
has `e(P) + 2 n_x(P) = 0` at every generator `x`
(`TauCeti.HeegaardTripleRegionSystem.IsAlphaBetaMaslovGrading.eulerMeasure_add_two_mul_eq_zero`):
on a geometric diagram, only when every generator lies in a torsion spin^c structure. -/
structure IsAlphaBetaMaslovGrading (χ : Region → ℤ) (gr : T.alphaBeta.Generator → ℚ) : Prop where
  /-- The grading drops by `e(D) + n_x(D) + n_{x'}(D) - 2 n_z(D)` along every domain `D`. -/
  sub_eq {x x' : T.alphaBeta.Generator} {D : Region → ℤ} (hD : T.IsAlphaBetaDomainBetween x x' D) :
    gr x - gr x' = T.eulerMeasure χ D + T.alphaBetaGeneratorPointMeasure x D +
      T.alphaBetaGeneratorPointMeasure x' D - 2 * ∑ z, (D (T.basepoint z) : ℚ)

variable (T) in
/-- A **Maslov grading** of the Heegaard diagram `(Σ, β, γ)` of the triple, read in the regions of
the triple: a rational grading `gr` of its generators with
`gr(y) - gr(y') = e(D) + n_y(D) + n_{y'}(D) - 2 n_z(D)` for every domain `D` from `y` to `y'`.

It constrains every generator, so it can hold only when every periodic domain `P` of `(Σ, β, γ)`
has `e(P) + 2 n_y(P) = 0` at every generator `y`
(`TauCeti.HeegaardTripleRegionSystem.IsBetaGammaMaslovGrading.eulerMeasure_add_two_mul_eq_zero`):
on a geometric diagram, only when every generator lies in a torsion spin^c structure. -/
structure IsBetaGammaMaslovGrading (χ : Region → ℤ) (gr : T.betaGamma.Generator → ℚ) : Prop where
  /-- The grading drops by `e(D) + n_y(D) + n_{y'}(D) - 2 n_z(D)` along every domain `D`. -/
  sub_eq {y y' : T.betaGamma.Generator} {D : Region → ℤ} (hD : T.IsBetaGammaDomainBetween y y' D) :
    gr y - gr y' = T.eulerMeasure χ D + T.betaGammaGeneratorPointMeasure y D +
      T.betaGammaGeneratorPointMeasure y' D - 2 * ∑ z, (D (T.basepoint z) : ℚ)

variable (T) in
/-- A **Maslov grading** of the Heegaard diagram `(Σ, α, γ)` of the triple, read in the regions of
the triple: a rational grading `gr` of its generators with
`gr(w) - gr(w') = e(D) + n_w(D) + n_{w'}(D) - 2 n_z(D)` for every domain `D` from `w` to `w'`.

It constrains every generator, so it can hold only when every periodic domain `P` of `(Σ, α, γ)`
has `e(P) + 2 n_w(P) = 0` at every generator `w`
(`TauCeti.HeegaardTripleRegionSystem.IsAlphaGammaMaslovGrading.eulerMeasure_add_two_mul_eq_zero`):
on a geometric diagram, only when every generator lies in a torsion spin^c structure. -/
structure IsAlphaGammaMaslovGrading (χ : Region → ℤ) (gr : T.alphaGamma.Generator → ℚ) :
    Prop where
  /-- The grading drops by `e(D) + n_w(D) + n_{w'}(D) - 2 n_z(D)` along every domain `D`. -/
  sub_eq {w w' : T.alphaGamma.Generator} {D : Region → ℤ}
    (hD : T.IsAlphaGammaDomainBetween w w' D) :
    gr w - gr w' = T.eulerMeasure χ D + T.alphaGammaGeneratorPointMeasure w D +
      T.alphaGammaGeneratorPointMeasure w' D - 2 * ∑ z, (D (T.basepoint z) : ℚ)

variable {χ : Region → ℤ} {P : Region → ℤ}

/-- A Maslov grading of `(Σ, α, β)` forces every periodic domain of `(Σ, α, β)` to have Maslov
index `e(P) + 2 n_x(P)` zero at every generator `x`. -/
theorem IsAlphaBetaMaslovGrading.eulerMeasure_add_two_mul_eq_zero
    {gr : T.alphaBeta.Generator → ℚ} (h : T.IsAlphaBetaMaslovGrading χ gr)
    (hP : P ∈ T.alphaBetaPeriodicDomains) (x : T.alphaBeta.Generator) :
    T.eulerMeasure χ P + 2 * T.alphaBetaGeneratorPointMeasure x P = 0 := by
  obtain ⟨hD, hz⟩ := (isAlphaBetaDomainBetween_self_iff (x := x)).mpr hP
  have := h.sub_eq hD
  simp only [hz, Int.cast_zero, sum_const_zero, mul_zero, sub_zero, sub_self] at this
  linarith

/-- A Maslov grading of `(Σ, β, γ)` forces every periodic domain of `(Σ, β, γ)` to have Maslov
index `e(P) + 2 n_y(P)` zero at every generator `y`. -/
theorem IsBetaGammaMaslovGrading.eulerMeasure_add_two_mul_eq_zero
    {gr : T.betaGamma.Generator → ℚ} (h : T.IsBetaGammaMaslovGrading χ gr)
    (hP : P ∈ T.betaGammaPeriodicDomains) (y : T.betaGamma.Generator) :
    T.eulerMeasure χ P + 2 * T.betaGammaGeneratorPointMeasure y P = 0 := by
  obtain ⟨hD, hz⟩ := (isBetaGammaDomainBetween_self_iff (y := y)).mpr hP
  have := h.sub_eq hD
  simp only [hz, Int.cast_zero, sum_const_zero, mul_zero, sub_zero, sub_self] at this
  linarith

/-- A Maslov grading of `(Σ, α, γ)` forces every periodic domain of `(Σ, α, γ)` to have Maslov
index `e(P) + 2 n_w(P)` zero at every generator `w`. -/
theorem IsAlphaGammaMaslovGrading.eulerMeasure_add_two_mul_eq_zero
    {gr : T.alphaGamma.Generator → ℚ} (h : T.IsAlphaGammaMaslovGrading χ gr)
    (hP : P ∈ T.alphaGammaPeriodicDomains) (w : T.alphaGamma.Generator) :
    T.eulerMeasure χ P + 2 * T.alphaGammaGeneratorPointMeasure w P = 0 := by
  obtain ⟨hD, hz⟩ := (isAlphaGammaDomainBetween_self_iff (w := w)).mpr hP
  have := h.sub_eq hD
  simp only [hz, Int.cast_zero, sum_const_zero, mul_zero, sub_zero, sub_self] at this
  linarith

end MaslovGrading

section GradingShift

variable (T) in
/-- The **grading shift** `Δ(E) = gr(w) - gr(x) - gr(y) + μ(E) - 2 n_z(E)` of a domain `E` of a
triangle with corners `x ∈ T_α ∩ T_β`, `y ∈ T_β ∩ T_γ` and `w ∈ T_α ∩ T_γ`, for gradings `grAB`,
`grBC`, `grAC` of the generators of the three diagrams of the triple, where `μ` is Sarkar's Maslov
index for the region Euler characteristics `χ` and `n_z(E)` is the sum of the multiplicities of
`E` at the basepoints. For a class of Maslov index zero, which contributes `U ^ {n_z(E)} w` to the
image of `x ⊗ y` under the triangle map, it is the degree `gr(w) - 2 n_z(E) - gr(x) - gr(y)` of that
contribution (`TauCeti.HeegaardTripleRegionSystem.gradingShift_of_maslovIndex_eq_zero`). -/
def gradingShift (χ : Region → ℤ) (grAB : T.alphaBeta.Generator → ℚ)
    (grBC : T.betaGamma.Generator → ℚ) (grAC : T.alphaGamma.Generator → ℚ)
    (x : T.alphaBeta.Generator) (y : T.betaGamma.Generator) (w : T.alphaGamma.Generator)
    (E : Region → ℤ) : ℚ :=
  grAC w - grAB x - grBC y + T.maslovIndex χ x w E - 2 * ∑ z, (E (T.basepoint z) : ℚ)

variable {χ : Region → ℤ} {grAB : T.alphaBeta.Generator → ℚ} {grBC : T.betaGamma.Generator → ℚ}
  {grAC : T.alphaGamma.Generator → ℚ} {x x' : T.alphaBeta.Generator}
  {y y' : T.betaGamma.Generator} {w w' : T.alphaGamma.Generator} {D D₁ D₂ D₃ E E' P : Region → ℤ}

theorem gradingShift_def :
    T.gradingShift χ grAB grBC grAC x y w E =
      grAC w - grAB x - grBC y + T.maslovIndex χ x w E - 2 * ∑ z, (E (T.basepoint z) : ℚ) :=
  (rfl)

/-- For a domain of Maslov index zero, the grading shift is the degree
`gr(w) - 2 n_z(E) - gr(x) - gr(y)` of its contribution `U ^ {n_z(E)} w` to the triangle map. -/
theorem gradingShift_of_maslovIndex_eq_zero (hE : T.maslovIndex χ x w E = 0) :
    T.gradingShift χ grAB grBC grAC x y w E =
      grAC w - 2 * ∑ z, (E (T.basepoint z) : ℚ) - grAB x - grBC y := by
  rw [gradingShift_def, hE]
  ring

omit [Fintype PointAB] [Fintype PointBC] [Fintype PointAC] [Fintype Region] in
/-- The multiplicities at the basepoints of a sum of domains add up. -/
private theorem sum_add_apply_basepoint (D E : Region → ℤ) :
    ∑ z, ((D + E) (T.basepoint z) : ℚ) =
      ∑ z, (D (T.basepoint z) : ℚ) + ∑ z, (E (T.basepoint z) : ℚ) := by
  simp only [Pi.add_apply, Int.cast_add, sum_add_distrib]

/-- The shift of `D + E` for a disk domain `D` from `x` to `x'` in `(Σ, α, β)` and a triangle domain
`E` at `x'`, before any grading condition is imposed. -/
private theorem IsAlphaBetaDomainBetween.gradingShift_add_eq
    (hD : T.IsAlphaBetaDomainBetween x x' D) (hE : T.IsTriangleDomain x' y w E) :
    T.gradingShift χ grAB grBC grAC x y w (D + E) =
      T.gradingShift χ grAB grBC grAC x' y w E + (grAB x' - grAB x +
        (T.eulerMeasure χ D + T.alphaBetaGeneratorPointMeasure x D +
          T.alphaBetaGeneratorPointMeasure x' D - 2 * ∑ z, (D (T.basepoint z) : ℚ))) := by
  rw [gradingShift_def, gradingShift_def, hD.maslovIndex_add χ hE, sum_add_apply_basepoint]
  ring

/-- The shift of `D + E` for a disk domain `D` from `y` to `y'` in `(Σ, β, γ)` and a triangle domain
`E` at `y'`, before any grading condition is imposed. -/
private theorem IsBetaGammaDomainBetween.gradingShift_add_eq
    (hD : T.IsBetaGammaDomainBetween y y' D) (hE : T.IsTriangleDomain x y' w E) :
    T.gradingShift χ grAB grBC grAC x y w (D + E) =
      T.gradingShift χ grAB grBC grAC x y' w E + (grBC y' - grBC y +
        (T.eulerMeasure χ D + T.betaGammaGeneratorPointMeasure y D +
          T.betaGammaGeneratorPointMeasure y' D - 2 * ∑ z, (D (T.basepoint z) : ℚ))) := by
  rw [gradingShift_def, gradingShift_def, hD.maslovIndex_add χ hE, sum_add_apply_basepoint]
  ring

/-- The shift of `E + D` for a triangle domain `E` at `w` and a disk domain `D` from `w` to `w'` in
`(Σ, α, γ)`, before any grading condition is imposed. -/
private theorem IsTriangleDomain.gradingShift_add_eq (hE : T.IsTriangleDomain x y w E)
    (hD : T.IsAlphaGammaDomainBetween w w' D) :
    T.gradingShift χ grAB grBC grAC x y w' (E + D) =
      T.gradingShift χ grAB grBC grAC x y w E + (grAC w' - grAC w +
        (T.eulerMeasure χ D + T.alphaGammaGeneratorPointMeasure w D +
          T.alphaGammaGeneratorPointMeasure w' D - 2 * ∑ z, (D (T.basepoint z) : ℚ))) := by
  rw [gradingShift_def, gradingShift_def, hE.maslovIndex_add χ hD, sum_add_apply_basepoint]
  ring

/-- **Invariance at the corner `x`.** For a Maslov grading of `(Σ, α, β)`, juxtaposing a disk domain
`D` from `x` to `x'` with a triangle domain `E` at the corner `x'` does not change the grading
shift. -/
theorem IsAlphaBetaDomainBetween.gradingShift_add (h : T.IsAlphaBetaMaslovGrading χ grAB)
    (hD : T.IsAlphaBetaDomainBetween x x' D) (hE : T.IsTriangleDomain x' y w E) :
    T.gradingShift χ grAB grBC grAC x y w (D + E) =
      T.gradingShift χ grAB grBC grAC x' y w E := by
  rw [hD.gradingShift_add_eq hE, ← h.sub_eq hD]
  ring

/-- **Invariance at the corner `y`.** For a Maslov grading of `(Σ, β, γ)`, juxtaposing a disk domain
`D` from `y` to `y'` with a triangle domain `E` at the corner `y'` does not change the grading
shift. -/
theorem IsBetaGammaDomainBetween.gradingShift_add (h : T.IsBetaGammaMaslovGrading χ grBC)
    (hD : T.IsBetaGammaDomainBetween y y' D) (hE : T.IsTriangleDomain x y' w E) :
    T.gradingShift χ grAB grBC grAC x y w (D + E) =
      T.gradingShift χ grAB grBC grAC x y' w E := by
  rw [hD.gradingShift_add_eq hE, ← h.sub_eq hD]
  ring

/-- **Invariance at the corner `w`.** For a Maslov grading of `(Σ, α, γ)`, juxtaposing a triangle
domain `E` at the corner `w` with a disk domain `D` from `w` to `w'` does not change the grading
shift. -/
theorem IsTriangleDomain.gradingShift_add (h : T.IsAlphaGammaMaslovGrading χ grAC)
    (hE : T.IsTriangleDomain x y w E) (hD : T.IsAlphaGammaDomainBetween w w' D) :
    T.gradingShift χ grAB grBC grAC x y w' (E + D) =
      T.gradingShift χ grAB grBC grAC x y w E := by
  rw [hE.gradingShift_add_eq hD, ← h.sub_eq hD]
  ring

/-- Adding a triply periodic domain `P` changes the grading shift by the change
`μ(E + P) - μ(E)` of the Maslov index, the combinatorial counterpart of the pairing of the first
Chern class of the spin^c structure of the class with `P`. -/
theorem gradingShift_add_of_mem_triplyPeriodicDomains (hP : P ∈ T.triplyPeriodicDomains) :
    T.gradingShift χ grAB grBC grAC x y w (E + P) =
      T.gradingShift χ grAB grBC grAC x y w E + T.periodicMaslovIndex χ x w E P := by
  have hz : ∑ z, (P (T.basepoint z) : ℚ) = 0 := by
    simp [(mem_triplyPeriodicDomains_iff.mp hP).1]
  rw [gradingShift_def, gradingShift_def, periodicMaslovIndex_def, sum_add_apply_basepoint, hz]
  ring

/-- For Maslov gradings of the three diagrams, adding a sum of doubly periodic domains to a
triangle domain does not change its grading shift. -/
theorem IsTriangleDomain.gradingShift_add_of_mem_doublyPeriodicDomains
    (hAB : T.IsAlphaBetaMaslovGrading χ grAB) (hBC : T.IsBetaGammaMaslovGrading χ grBC)
    (hAC : T.IsAlphaGammaMaslovGrading χ grAC) (hE : T.IsTriangleDomain x y w E)
    (hP : P ∈ T.doublyPeriodicDomains) :
    T.gradingShift χ grAB grBC grAC x y w (E + P) = T.gradingShift χ grAB grBC grAC x y w E := by
  rw [gradingShift_add_of_mem_triplyPeriodicDomains
    (doublyPeriodicDomains_le_triplyPeriodicDomains hP)]
  obtain ⟨P₁, h₁, P₂, h₂, P₃, h₃, rfl⟩ := mem_doublyPeriodicDomains_iff.mp hP
  rw [hE.periodicMaslovIndex_add_add_eq χ h₁ h₂ h₃, hAB.eulerMeasure_add_two_mul_eq_zero h₁,
    hBC.eulerMeasure_add_two_mul_eq_zero h₂, hAC.eulerMeasure_add_two_mul_eq_zero h₃]
  ring

/-- On a triple with `b` basepoints and `∑ χ(R) - #(α ∩ β) - #(β ∩ γ) - #(α ∩ γ) + 2 n = 2 b`,
adding `k` copies of the whole surface to a domain does not change its grading shift: the Maslov
index rises by `2 b k` and the total basepoint multiplicity by `b k`. For one basepoint the
hypothesis says that the regions have the Euler characteristics of a closed surface of
genus `n`. -/
theorem gradingShift_zsmul_one_add
    (hχ : ∑ r, χ r - Fintype.card PointAB - Fintype.card PointBC - Fintype.card PointAC +
      2 * (n : ℤ) = 2 * Fintype.card Basepoint) (k : ℤ) :
    T.gradingShift χ grAB grBC grAC x y w (k • 1 + E) =
      T.gradingShift χ grAB grBC grAC x y w E := by
  have hk : ∑ z, (((k • 1 : Region → ℤ)) (T.basepoint z) : ℚ) = Fintype.card Basepoint * k := by
    simp
  have hχ' : ∑ r, (χ r : ℚ) - Fintype.card PointAB - Fintype.card PointBC -
      Fintype.card PointAC + 2 * n = 2 * Fintype.card Basepoint := by exact_mod_cast hχ
  rw [gradingShift_def, gradingShift_def, maslovIndex_zsmul_one_add_eq_add_mul, eulerMeasure_one,
    sum_add_apply_basepoint, hk]
  linear_combination (k : ℚ) * hχ'

/-- **The grading shift of a class.** For Maslov gradings of the three diagrams, two triangle
domains `E` with corners `x`, `y`, `w` and `E'` with corners `x'`, `y'`, `w'` have the same grading
shift when `E` differs by a sum of doubly periodic domains from the juxtaposition of `E'` with disk
domains `D₁` from `x` to `x'`, `D₂` from `y` to `y'` and `D₃` from `w'` to `w`. On a geometric
triple, these are the triangle classes in one spin^c structure of the four-manifold of the triple
(Ozsváth–Szabó, §8.1); multiples of the whole surface are disk domains from a generator
to itself, so they are covered by the `Dᵢ`. -/
theorem IsTriangleDomain.gradingShift_eq_of_sub_mem (hAB : T.IsAlphaBetaMaslovGrading χ grAB)
    (hBC : T.IsBetaGammaMaslovGrading χ grBC) (hAC : T.IsAlphaGammaMaslovGrading χ grAC)
    (hE' : T.IsTriangleDomain x' y' w' E') (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁)
    (hD₂ : T.IsBetaGammaDomainBetween y y' D₂) (hD₃ : T.IsAlphaGammaDomainBetween w' w D₃)
    (hP : E - (D₁ + D₂ + E' + D₃) ∈ T.doublyPeriodicDomains) :
    T.gradingShift χ grAB grBC grAC x y w E = T.gradingShift χ grAB grBC grAC x' y' w' E' := by
  have h₃ := hE'.add_isAlphaGammaDomainBetween hD₃
  have h₂ := hD₂.add_isTriangleDomain h₃
  have h₁ := hD₁.add_isTriangleDomain h₂
  have hF : D₁ + D₂ + E' + D₃ = D₁ + (D₂ + (E' + D₃)) := by abel
  rw [hF] at hP
  -- `E` is the juxtaposition `D₁ + (D₂ + (E' + D₃))` plus the doubly periodic remainder `hP`.
  have hE : E = D₁ + (D₂ + (E' + D₃)) + (E - (D₁ + (D₂ + (E' + D₃)))) := by abel
  rw [hE, h₁.gradingShift_add_of_mem_doublyPeriodicDomains hAB hBC hAC hP,
    hD₁.gradingShift_add hAB h₂, hD₂.gradingShift_add hBC h₃, hE'.gradingShift_add hAC hD₃]

/-- **Homogeneity of the triangle map on a class.** For Maslov gradings of the three diagrams, two
triangle domains of Maslov index zero in one class, in the sense of
`TauCeti.HeegaardTripleRegionSystem.IsTriangleDomain.gradingShift_eq_of_sub_mem`, contribute terms
of the same degree `gr(w) - 2 n_z(E) - gr(x) - gr(y)` to the triangle map. -/
theorem IsTriangleDomain.sub_sub_eq_of_sub_mem_of_maslovIndex_eq_zero
    (hAB : T.IsAlphaBetaMaslovGrading χ grAB) (hBC : T.IsBetaGammaMaslovGrading χ grBC)
    (hAC : T.IsAlphaGammaMaslovGrading χ grAC) (hE' : T.IsTriangleDomain x' y' w' E')
    (hD₁ : T.IsAlphaBetaDomainBetween x x' D₁) (hD₂ : T.IsBetaGammaDomainBetween y y' D₂)
    (hD₃ : T.IsAlphaGammaDomainBetween w' w D₃)
    (hP : E - (D₁ + D₂ + E' + D₃) ∈ T.doublyPeriodicDomains) (hμ : T.maslovIndex χ x w E = 0)
    (hμ' : T.maslovIndex χ x' w' E' = 0) :
    grAC w - 2 * ∑ z, (E (T.basepoint z) : ℚ) - grAB x - grBC y =
      grAC w' - 2 * ∑ z, (E' (T.basepoint z) : ℚ) - grAB x' - grBC y' := by
  rw [← gradingShift_of_maslovIndex_eq_zero (grBC := grBC) hμ,
    ← gradingShift_of_maslovIndex_eq_zero (grBC := grBC) hμ',
    hE'.gradingShift_eq_of_sub_mem hAB hBC hAC hD₁ hD₂ hD₃ hP]

end GradingShift

section Characterization

variable {χ : Region → ℤ} {grAB : T.alphaBeta.Generator → ℚ} {grBC : T.betaGamma.Generator → ℚ}
  {grAC : T.alphaGamma.Generator → ℚ}

/-- When every generator of `(Σ, α, β)` is the corner `x` of some triangle domain, the Maslov
gradings of `(Σ, α, β)` are exactly the functions for which juxtaposition at the corner `x`
preserves the grading shift, whatever the gradings of the other two diagrams. -/
theorem isAlphaBetaMaslovGrading_iff (hex : ∀ x, ∃ y w E, T.IsTriangleDomain x y w E) :
    T.IsAlphaBetaMaslovGrading χ grAB ↔
      ∀ x x' y w D E, T.IsAlphaBetaDomainBetween x x' D → T.IsTriangleDomain x' y w E →
        T.gradingShift χ grAB grBC grAC x y w (D + E) =
          T.gradingShift χ grAB grBC grAC x' y w E := by
  refine ⟨fun h x x' y w D E hD hE => hD.gradingShift_add h hE,
    fun h => ⟨fun {x x' D} hD => ?_⟩⟩
  obtain ⟨y, w, E, hE⟩ := hex x'
  have := h x x' y w D E hD hE
  rw [hD.gradingShift_add_eq hE] at this
  linarith

/-- When every generator of `(Σ, β, γ)` is the corner `y` of some triangle domain, the Maslov
gradings of `(Σ, β, γ)` are exactly the functions for which juxtaposition at the corner `y`
preserves the grading shift, whatever the gradings of the other two diagrams. -/
theorem isBetaGammaMaslovGrading_iff (hex : ∀ y, ∃ x w E, T.IsTriangleDomain x y w E) :
    T.IsBetaGammaMaslovGrading χ grBC ↔
      ∀ x y y' w D E, T.IsBetaGammaDomainBetween y y' D → T.IsTriangleDomain x y' w E →
        T.gradingShift χ grAB grBC grAC x y w (D + E) =
          T.gradingShift χ grAB grBC grAC x y' w E := by
  refine ⟨fun h x y y' w D E hD hE => hD.gradingShift_add h hE,
    fun h => ⟨fun {y y' D} hD => ?_⟩⟩
  obtain ⟨x, w, E, hE⟩ := hex y'
  have := h x y y' w D E hD hE
  rw [hD.gradingShift_add_eq hE] at this
  linarith

/-- When every generator of `(Σ, α, γ)` is the corner `w` of some triangle domain, the Maslov
gradings of `(Σ, α, γ)` are exactly the functions for which juxtaposition at the corner `w`
preserves the grading shift, whatever the gradings of the other two diagrams. -/
theorem isAlphaGammaMaslovGrading_iff (hex : ∀ w, ∃ x y E, T.IsTriangleDomain x y w E) :
    T.IsAlphaGammaMaslovGrading χ grAC ↔
      ∀ x y w w' D E, T.IsAlphaGammaDomainBetween w w' D → T.IsTriangleDomain x y w E →
        T.gradingShift χ grAB grBC grAC x y w' (E + D) =
          T.gradingShift χ grAB grBC grAC x y w E := by
  refine ⟨fun h x y w w' D E hD hE => hE.gradingShift_add h hD,
    fun h => ⟨fun {w w' D} hD => ?_⟩⟩
  obtain ⟨x, y, E, hE⟩ := hex w
  have := h x y w w' D E hD hE
  rw [hE.gradingShift_add_eq hD] at this
  linarith

end Characterization

end HeegaardTripleRegionSystem

end TauCeti
