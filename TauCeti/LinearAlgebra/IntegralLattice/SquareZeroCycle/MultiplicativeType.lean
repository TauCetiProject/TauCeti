/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle
public import TauCeti.LinearAlgebra.BilinearForm.OrderedForm
public import TauCeti.LinearAlgebra.IntegralLattice.OrderedForm
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.NormShell
public import TauCeti.LinearAlgebra.IntegralLattice.RadicalQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Lattices of the ten multiplicative affine boundary types

A rational surface with a nef square-zero anticanonical cycle `D = D₁ + ⋯ + Dₙ` (`1 ≤ n ≤ 9`)
has a toric model after corner blow-ups whose rays in clockwise order and boundary centre
multiplicities fall into ten combinatorial types: `A₀⁽¹⁾*`, `A₁⁽¹⁾`, `A₂⁽¹⁾`, `A₃⁽¹⁾`,
`A₄⁽¹⁾`, `A₅⁽¹⁾`, `A₆⁽¹⁾`, `A₇⁽¹⁾`, `A₇⁽¹⁾′`, and `A₈⁽¹⁾`.

For each type `t`, let `v₁, …, vₘ` (`m = 12 - n`) be the clockwise primitive ray generators
repeated according to the centre multiplicities, and let `d` be the vector of corner-pullback
weights on those rays. Equip `ker V` (where `V(x) = ∑ xᵢ vᵢ`) with the ordered bilinear form
attached to the standard determinant form on `ℤ²`. Its rational radical is the line spanned
by `1 ⊗ₜ d`. The quotient
`t.quotientLattice` is an even positive definite integral lattice of rank `9 - n`.

This file defines `TauCeti.IntegralLattice.MultiplicativeBoundaryType` with its combinatorial
fan, multiplicity, and weight data and computes an explicit `ℤ`-basis of `t.quotientLattice`
with Gram matrix `t.targetGram`. The first five Gram matrices are Cartan matrices of
irreducible root systems. This file identifies the ten lattices with

* `Q(E₈)`, `Q(E₇)`, `Q(E₆)`, `Q(D₅)`, `Q(A₄)`, `Q(A₂) ⊕ Q(A₁)`,
* the rank-two lattice with Gram matrix `!![2, -1; -1, 4]`,
* the rank-one lattices `⟨8⟩` and `⟨2⟩`, and the zero lattice,

computes their exact norm-`2` representation numbers (`240, 126, 72, 40, 20, 8, 2, 0, 2, 0`),
and proves that all ten quotient lattices are pairwise non-isometric.

For the boundary lattice `M̄ = ⟨D_i⟩ / ℤδ` inside `δ^⊥ / ℤδ`, the saturation index `s` is
the index of `M̄` in its saturation. The determinant relation from LogCalabiYauPairs §8.3 is
`det(R) * s² = n` for the reduced orthogonal lattice `R`. This file verifies the relation
using the values of `s` tabulated by Mizuno.

## Main definitions

* `TauCeti.IntegralLattice.MultiplicativeBoundaryType`: the ten multiplicative affine boundary
  types.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.orderedLattice` and
  `TauCeti.IntegralLattice.MultiplicativeBoundaryType.quotientLattice`: the ordered-form lattice
  on `ker V` and its radical quotient `ker V / ℤd`.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.quotientBasis`: an explicit `ℤ`-basis of
  `t.quotientLattice` with Gram matrix `t.targetGram`.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.a0StarQuotientIsometry`, …,
  `TauCeti.IntegralLattice.MultiplicativeBoundaryType.a7PrimeQuotientIsometry`: explicit isometries
  onto the root and rank-one models.

## Main results

* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.rayCycle`: consecutive counterclockwise rays
  have determinant `1`.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.isEven_quotientLattice` and
  `TauCeti.IntegralLattice.MultiplicativeBoundaryType.isPosDef_quotientLattice`: each quotient
  lattice is even and positive definite.
* `determinant_quotientLattice_mul_expectedSaturationIndex_sq`:
  the §8.3 relation `det(t.quotientLattice) * s² = n`, checked against Mizuno’s saturation
  index in Theorem 3.32.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.representationNumber_quotientLattice_two`:
  exact norm-`2` counts for all ten types.
* `TauCeti.IntegralLattice.MultiplicativeBoundaryType.nonempty_isometry_quotientLattice_iff`: the
  ten quotient lattices are pairwise non-isometric.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Theorems 3.31 and 3.32, Appendix A.
* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §4.
* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981),
  Chapter I, Proposition (5.2).
-/

public section

open Matrix Module
open scoped TensorProduct

namespace TauCeti.IntegralLattice

/-! ## The ten multiplicative affine boundary types -/

/-- The ten multiplicative affine boundary types for nef square-zero anticanonical cycles on
rational surfaces, indexed by the boundary type after corner contractions. -/
inductive MultiplicativeBoundaryType where
  /-- `A₀⁽¹⁾*` (`n = 1`, saturation index `s = 1`, orthogonal lattice `Q(E₈)`). -/
  | a0Star
  /-- `A₁⁽¹⁾` (`n = 2`, saturation index `s = 1`, orthogonal lattice `Q(E₇)`). -/
  | a1
  /-- `A₂⁽¹⁾` (`n = 3`, saturation index `s = 1`, orthogonal lattice `Q(E₆)`). -/
  | a2
  /-- `A₃⁽¹⁾` (`n = 4`, saturation index `s = 1`, orthogonal lattice `Q(D₅)`). -/
  | a3
  /-- `A₄⁽¹⁾` (`n = 5`, saturation index `s = 1`, orthogonal lattice `Q(A₄)`). -/
  | a4
  /-- `A₅⁽¹⁾` (`n = 6`, saturation index `s = 1`, orthogonal lattice `Q(A₂) ⊕ Q(A₁)`). -/
  | a5
  /-- `A₆⁽¹⁾` (`n = 7`, saturation index `s = 1`, orthogonal lattice `[[2, -1], [-1, 4]]`). -/
  | a6
  /-- `A₇⁽¹⁾` (`n = 8`, saturation index `s = 1`, orthogonal lattice `⟨8⟩`). -/
  | a7
  /-- `A₇⁽¹⁾′` (`n = 8`, saturation index `s = 2`, orthogonal lattice `⟨2⟩`). -/
  | a7Prime
  /-- `A₈⁽¹⁾` (`n = 9`, saturation index `s = 3`, zero orthogonal lattice). -/
  | a8
  deriving DecidableEq

namespace MultiplicativeBoundaryType

/-- Explicit `Fintype` enumeration of the ten multiplicative affine boundary types. -/
instance instFintype : Fintype MultiplicativeBoundaryType where
  elems := {.a0Star, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .a7Prime, .a8}
  complete t := by cases t <;> simp

/-- Number of boundary components `n` after corner contractions. -/
abbrev componentCount : MultiplicativeBoundaryType → ℕ
  | .a0Star => 1
  | .a1 => 2
  | .a2 => 3
  | .a3 => 4
  | .a4 => 5
  | .a5 => 6
  | .a6 => 7
  | .a7 => 8
  | .a7Prime => 8
  | .a8 => 9

/-- Every multiplicative boundary type has at least one component. -/
instance instNeZeroComponentCount (t : MultiplicativeBoundaryType) : NeZero t.componentCount :=
  ⟨by cases t <;> decide⟩

/-- Number of interior blow-up centres `m = 12 - n` in the toric model. -/
abbrev centerCount : MultiplicativeBoundaryType → ℕ
  | .a0Star => 11 | .a1 => 10 | .a2 => 9 | .a3 => 8 | .a4 => 7
  | .a5 => 6 | .a6 => 5 | .a7 | .a7Prime => 4 | .a8 => 3

/-- Every multiplicative boundary type has a nonzero number of interior blow-up centres. -/
instance instNeZeroCenterCount (t : MultiplicativeBoundaryType) : NeZero t.centerCount :=
  ⟨by cases t <;> decide⟩

/-- Rank `r = 9 - n` of the reduced orthogonal complement `R = D^⊥ / ℤδ`. -/
abbrev rank : MultiplicativeBoundaryType → ℕ
  | .a0Star => 8 | .a1 => 7 | .a2 => 6 | .a3 => 5 | .a4 => 4
  | .a5 => 3 | .a6 => 2 | .a7 | .a7Prime => 1 | .a8 => 0

theorem centerCount_add_componentCount (t : MultiplicativeBoundaryType) :
    t.centerCount + t.componentCount = 12 := by cases t <;> decide

theorem rank_add_componentCount (t : MultiplicativeBoundaryType) :
    t.rank + t.componentCount = 9 := by cases t <;> decide

/-- Number of rays in the fan of the smooth complete toric surface model. -/
abbrev fanRayCount : MultiplicativeBoundaryType → ℕ
  | .a0Star | .a1 | .a2 | .a3 => 4
  | .a4 => 5
  | .a5 => 6
  | .a6 => 7
  | .a7 | .a7Prime => 8
  | .a8 => 9

/-- Every multiplicative boundary type has a nonzero number of fan rays. -/
instance instNeZeroFanRayCount (t : MultiplicativeBoundaryType) : NeZero t.fanRayCount :=
  ⟨by cases t <;> decide⟩

/-- The index of `M̄ = ⟨D_i⟩ / ℤδ` in its saturation in `δ^⊥ / ℤδ`, as tabulated in
Mizuno, Theorem 3.32. The determinant identity verifies the §8.3 relation using this
tabulated value. -/
@[expose]
def expectedSaturationIndex : MultiplicativeBoundaryType → ℕ
  | .a7Prime => 2
  | .a8 => 3
  | _ => 1

/-- Number of vectors of norm `2` in `t.quotientLattice`. -/
@[expose]
def normTwoCount : MultiplicativeBoundaryType → ℕ
  | .a0Star => 240
  | .a1 => 126
  | .a2 => 72
  | .a3 => 40
  | .a4 => 20
  | .a5 => 8
  | .a6 => 2
  | .a7 => 0
  | .a7Prime => 2
  | .a8 => 0

/-- The pair `(componentCount, expectedSaturationIndex)` distinguishes the ten types. -/
theorem componentCount_expectedSaturationIndex_injective :
    Function.Injective fun t : MultiplicativeBoundaryType ↦
      (t.componentCount, t.expectedSaturationIndex) :=
  by intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp_all [componentCount, expectedSaturationIndex]

/-- The toric-model rays in counterclockwise cyclic order with determinant one. -/
@[expose]
def rayCycle (t : MultiplicativeBoundaryType) :
    Toric.RayCycle (Matrix.detRowAlternating : (Fin 2 → ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ)
      t.fanRayCount (ZMod t.fanRayCount) where
  ray := fun j ↦
    (match t with
      | .a0Star | .a1 | .a2 | .a3 => ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
      | .a4 => ![![1, 0], ![0, 1], ![-1, 0], ![0, -1], ![1, -1]]
      | .a5 => ![![1, 0], ![0, 1], ![-1, 1], ![-1, 0], ![0, -1], ![1, -1]]
      | .a6 => ![![2, -1], ![1, 0], ![0, 1], ![-1, 1], ![-1, 0], ![0, -1], ![1, -1]]
      | .a7 => ![![2, -1], ![1, 0], ![0, 1], ![-1, 1], ![-1, 0], ![-1, -1], ![0, -1], ![1, -1]]
      | .a7Prime => ![![2, -1], ![1, 0], ![0, 1], ![-1, 1], ![-2, 1], ![-1, 0], ![0, -1], ![1, -1]]
      | .a8 => ![![2, -1], ![1, 0], ![0, 1], ![-1, 2], ![-1, 1], ![-1, 0],
          ![-1, -1], ![0, -1], ![1, -1]] : Fin t.fanRayCount → (Fin 2 → ℤ))
      ((ZMod.finEquiv t.fanRayCount).symm j)
  det_succ j := by
    rw [Matrix.detRowAlternating_fin_two]
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv t.fanRayCount).surjective j
    cases t <;> fin_cases j <;> decide

/-- Primitive rays in clockwise order, read from the counterclockwise ray cycle. -/
@[expose]
def fanRay (t : MultiplicativeBoundaryType) (j : Fin t.fanRayCount) : Fin 2 → ℤ :=
  t.rayCycle.ray (-(ZMod.finEquiv t.fanRayCount j))

/-- Map assigning each of the `m` interior blow-up centres to its toric boundary ray. -/
@[expose]
def fanRayOfCenter : (t : MultiplicativeBoundaryType) → Fin t.centerCount → Fin t.fanRayCount
  | .a0Star => ![0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3]
  | .a1 => ![0, 0, 0, 0, 1, 2, 2, 3, 3, 3]
  | .a2 => ![0, 0, 0, 1, 2, 2, 2, 3, 3]
  | .a3 => ![0, 0, 1, 1, 2, 2, 3, 3]
  | .a4 => ![0, 1, 2, 3, 3, 4, 4]
  | .a5 => ![0, 1, 2, 3, 4, 5]
  | .a6 => ![0, 2, 3, 4, 5]
  | .a7 => ![0, 3, 5, 6]
  | .a7Prime => ![0, 2, 4, 6]
  | .a8 => ![0, 3, 6]

/-- The interior blow-up centres are listed in monotone clockwise boundary order. -/
theorem monotone_fanRayOfCenter (t : MultiplicativeBoundaryType) :
    Monotone t.fanRayOfCenter := by
  cases t <;> decide

/-- Pullback multiplicities `wⱼ` of the square-zero boundary class `δ` along the corner
contractions, indexed by the toric-model rays. -/
@[expose]
def boundaryWeight : (t : MultiplicativeBoundaryType) → Fin t.fanRayCount → ℤ
  | .a0Star => ![1, 3, 2, 3]
  | .a1 => ![1, 3, 2, 1]
  | .a2 => ![1, 2, 1, 1]
  | _ => fun _ ↦ 1

/-- Repeated ray sequence `v₁, …, vₘ` in clockwise order. -/
def raySeq (t : MultiplicativeBoundaryType) : Fin t.centerCount → (Fin 2 → ℤ) :=
  fun i ↦ t.fanRay (t.fanRayOfCenter i)

/-- Unfolding formula for `raySeq`. -/
theorem raySeq_apply (t : MultiplicativeBoundaryType) (i : Fin t.centerCount) :
    t.raySeq i = t.fanRay (t.fanRayOfCenter i) := (rfl)

/-- Null-class weight vector `d ∈ ℤᵐ` with `dᵢ = w_{j(i)}`. -/
def nullWeight (t : MultiplicativeBoundaryType) : Fin t.centerCount → ℤ :=
  fun i ↦ t.boundaryWeight (t.fanRayOfCenter i)

/-- Unfolding formula for `nullWeight`. -/
theorem nullWeight_apply (t : MultiplicativeBoundaryType) (i : Fin t.centerCount) :
    t.nullWeight i = t.boundaryWeight (t.fanRayOfCenter i) := (rfl)

/-! ## Explicit basis data and finite checks -/

/-- Vectors in `ker V` with first coordinate `0` that form a `ℤ`-basis of `ker V` together with
`nullWeight`. Their images form `quotientBasis`, with Gram matrix `targetGram`. For the first five
types this is an irreducible Cartan matrix, and for `A₅⁽¹⁾` it is the Gram matrix of
`Q(A₂) ⊕ Q(A₁)` in its simple root bases. -/
@[expose]
def kernelBasisVec : (t : MultiplicativeBoundaryType) → Fin t.rank → (Fin t.centerCount → ℤ)
  | .a0Star =>
    ![![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
      ![0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0]]
  | .a1 =>
    ![![0, 0, 1, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
      ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
      ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0]]
  | .a2 =>
    ![![0, 0, 0, 0, 1, -1, 0, 0, 0], ![0, -1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1, -1, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, -1]]
  | .a3 =>
    ![![0, 0, 0, 0, 0, 0, 1, -1], ![0, 0, -1, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, -1, 0, 0]]
  | .a4 =>
    ![![0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, -1],
      ![0, 1, 0, 0, 1, 0, 1], ![0, 0, 0, 1, -1, 0, 0]]
  | .a5 => ![![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 1]]
  | .a6 => ![![0, 1, 0, 0, 1], ![0, 0, -1, 1, -1]]
  | .a7 => ![![0, 1, -1, 2]]
  | .a7Prime => ![![0, 1, 0, 1]]
  | .a8 => Fin.elim0

/-- Dual coordinate matrix supported on the free indices (complementary to `0` and the two
eliminated indices), satisfying `dualCoord * kernelBasisVecᵀ = 1`. -/
private def dualCoord : (t : MultiplicativeBoundaryType) → Matrix (Fin t.rank) (Fin t.centerCount) ℤ
  | .a0Star =>
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
      ![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
  | .a1 =>
    ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]
  | .a2 =>
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 0]]
  | .a3 =>
    ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]]
  | .a4 =>
    ![![0, 0, 0, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0]]
  | .a5 => ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0]]
  | .a6 => ![![0, 0, 0, 1, 1], ![0, 0, 0, 1, 0]]
  | .a7 => ![![0, 0, -1, 0]]
  | .a7Prime => ![![0, 0, 0, 1]]
  | .a8 => fun i _ ↦ i.elim0

/-- The pair of eliminated ray indices (0-based) whose rays are linearly independent over `ℚ`. -/
private def elimIndices : (t : MultiplicativeBoundaryType) → Fin t.centerCount × Fin t.centerCount
  | .a0Star => (1, 6)
  | .a1 => (1, 4)
  | .a2 => (1, 3)
  | .a7 => (1, 3)
  | _ => (1, 2)

/-- Target Gram matrix of `t.quotientLattice` in the basis induced by `kernelBasisVec`. -/
@[expose]
def targetGram : (t : MultiplicativeBoundaryType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | .a0Star => CartanMatrix.E 8
  | .a1 => CartanMatrix.E 7
  | .a2 => CartanMatrix.E 6
  | .a3 => CartanMatrix.D 5
  | .a4 => CartanMatrix.A 4
  | .a5 => !![2, -1, 0; -1, 2, 0; 0, 0, 2]
  | .a6 => !![2, -1; -1, 4]
  | .a7 => !![8]
  | .a7Prime => !![2]
  | .a8 => fun i _ ↦ i.elim0

/-- The Gram matrix for `A₅⁽¹⁾` is the block diagonal sum of the Cartan matrices of
`A₂` and `A₁`, with the two blocks indexed consecutively. -/
theorem targetGram_a5 :
    a5.targetGram = (fromBlocks (CartanMatrix.A 2) 0 0 (CartanMatrix.A 1)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem orderedForm_raySeq_eq_list_sum (t : MultiplicativeBoundaryType)
    (x y : Fin t.centerCount → ℤ) :
    planeDetForm.orderedForm t.raySeq x y =
      (List.ofFn fun i ↦ x i * y i).sum +
        (List.ofFn fun i ↦
          (List.ofFn fun l ↦
            if i < l then x i * y l * (t.raySeq i 0 * t.raySeq l 1 - t.raySeq i 1 * t.raySeq l 0)
            else 0).sum).sum := by
  rw [LinearMap.BilinForm.orderedForm_apply, List.sum_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter, List.sum_ofFn]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [planeDetForm_apply]

private theorem nullWeight_zero (t : MultiplicativeBoundaryType) : t.nullWeight 0 = 1 := by
  cases t <;> decide

theorem nullWeight_mem_ker (t : MultiplicativeBoundaryType) :
    t.nullWeight ∈ LinearMap.ker (Fintype.linearCombination ℤ t.raySeq) := by
  rw [LinearMap.mem_ker]
  ext c
  rw [Fintype.linearCombination_apply, Finset.sum_apply, ← List.sum_ofFn]
  cases t <;> fin_cases c <;> decide

private theorem kernelBasisVec_zero (t : MultiplicativeBoundaryType) (k : Fin t.rank) :
    t.kernelBasisVec k 0 = 0 := by
  cases t <;> fin_cases k <;> decide

theorem kernelBasisVec_mem_ker (t : MultiplicativeBoundaryType) (k : Fin t.rank) :
    t.kernelBasisVec k ∈ LinearMap.ker (Fintype.linearCombination ℤ t.raySeq) := by
  rw [LinearMap.mem_ker]
  ext c
  rw [Fintype.linearCombination_apply, Finset.sum_apply, ← List.sum_ofFn]
  cases t <;> fin_cases k <;> fin_cases c <;> decide

private theorem kernelBasisVec_dot_dualCoord_free (t : MultiplicativeBoundaryType)
    (j j' : Fin t.centerCount) (h0 : j ≠ 0) (he1 : j ≠ (t.elimIndices).1)
    (he2 : j ≠ (t.elimIndices).2) :
    (∑ k, t.dualCoord k j' * t.kernelBasisVec k j) = if j = j' then 1 else 0 := by
  rw [← List.sum_ofFn]
  cases t <;> fin_cases j <;> dsimp only [elimIndices] at h0 he1 he2 ⊢ <;>
    first
    | exact absurd (by decide) h0
    | exact absurd (by decide) he1
    | exact absurd (by decide) he2
    | (fin_cases j' <;> decide)

private theorem det_elimIndices_ne_zero (t : MultiplicativeBoundaryType) :
    planeDetForm (t.raySeq (t.elimIndices).1) (t.raySeq (t.elimIndices).2) ≠ 0 := by
  rw [planeDetForm_apply]
  cases t <;> decide

private theorem raySeq_not_two_dvd (t : MultiplicativeBoundaryType) (i : Fin t.centerCount) :
    ¬ ∃ w : Fin 2 → ℤ, 2 • w = t.raySeq i := by
  have hodd : t.raySeq i 0 % 2 ≠ 0 ∨ t.raySeq i 1 % 2 ≠ 0 := by
    cases t <;> fin_cases i <;> decide
  rintro ⟨w, hw⟩
  rcases hodd with h | h
  · have h0 := congrFun hw 0; dsimp at h0; omega
  · have h1 := congrFun hw 1; dsimp at h1; omega

private theorem orderedForm_nullWeight_self (t : MultiplicativeBoundaryType) :
    planeDetForm.orderedForm t.raySeq t.nullWeight t.nullWeight = 0 := by
  rw [orderedForm_raySeq_eq_list_sum]
  cases t <;> decide

private theorem orderedForm_nullWeight_kernelBasisVec (t : MultiplicativeBoundaryType)
    (k : Fin t.rank) :
    planeDetForm.orderedForm t.raySeq t.nullWeight (t.kernelBasisVec k) = 0 := by
  rw [orderedForm_raySeq_eq_list_sum]
  cases t <;> fin_cases k <;> decide

private theorem orderedForm_kernelBasisVec (t : MultiplicativeBoundaryType) (k l : Fin t.rank) :
    planeDetForm.orderedForm t.raySeq (t.kernelBasisVec k) (t.kernelBasisVec l) =
      t.targetGram k l := by
  rw [orderedForm_raySeq_eq_list_sum]
  cases t <;> fin_cases k <;> fin_cases l <;> decide

private theorem targetGram_isSymm (t : MultiplicativeBoundaryType) : t.targetGram.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ← orderedForm_kernelBasisVec, ← orderedForm_kernelBasisVec]
  exact LinearMap.BilinForm.orderedForm_comm_of_mem_ker_left isAlt_planeDetForm _
    (t.kernelBasisVec_mem_ker j) _

private theorem posDef_targetGram_a6 :
    (a6.targetGram.map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> norm_num [targetGram], fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ (a6.targetGram.map (Int.cast : ℤ → ℚ) *ᵥ x) =
      (x 0 - x 1) ^ 2 + x 0 ^ 2 + 3 * x 1 ^ 2 := by
    simp [targetGram, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hval]
  by_contra hle; push Not at hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private theorem targetGram_posDef (t : MultiplicativeBoundaryType) :
    (t.targetGram.map (Int.cast : ℤ → ℚ)).PosDef := by
  cases t with
  | a0Star =>
    simpa [targetGram, DynkinType.cartanMatrix_E8] using
      DynkinType.isSimplyLaced_E8.posDef_map_intCast_cartanMatrix
  | a1 =>
    simpa [targetGram, DynkinType.cartanMatrix_E7] using
      DynkinType.isSimplyLaced_E7.posDef_map_intCast_cartanMatrix
  | a2 =>
    simpa [targetGram, DynkinType.cartanMatrix_E6] using
      DynkinType.isSimplyLaced_E6.posDef_map_intCast_cartanMatrix
  | a3 =>
    simpa [targetGram, DynkinType.cartanMatrix_D] using
      (DynkinType.isSimplyLaced_D 5).posDef_map_intCast_cartanMatrix
  | a4 =>
    simpa [targetGram, DynkinType.cartanMatrix_A] using
      (DynkinType.isSimplyLaced_A 4).posDef_map_intCast_cartanMatrix
  | a5 =>
    rw [TauCeti.Matrix.posDef_map_intCast_iff, targetGram_a5, Matrix.posDef_submatrix_equiv,
      Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff]
    constructor <;> apply TauCeti.Matrix.posDef_map_intCast_iff.mp
    · simpa only [DynkinType.cartanMatrix_A, DynkinType.rank_A] using
        (DynkinType.isSimplyLaced_A 2).posDef_map_intCast_cartanMatrix
    · simpa only [DynkinType.cartanMatrix_A, DynkinType.rank_A] using
        (DynkinType.isSimplyLaced_A 1).posDef_map_intCast_cartanMatrix
  | a6 => exact posDef_targetGram_a6
  | a7 | a7Prime => rw [targetGram, Matrix.posDef_fin_one_iff]; decide
  | a8 => exact Matrix.PosDef.of_isEmpty _

/-! ## The ordered-form lattice and its radical quotient -/

/-- The integral lattice on `ker (Fintype.linearCombination ℤ t.raySeq)` equipped with the
ordered form attached to `planeDetForm`. -/
noncomputable def orderedLattice (t : MultiplicativeBoundaryType) :
    IntegralLattice (ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :=
  planeDetForm.orderedFormLattice isAlt_planeDetForm t.raySeq

/-- The ordered-form lattice is the rationalization of the restricted determinant form. -/
theorem orderedLattice_def (t : MultiplicativeBoundaryType) :
    t.orderedLattice = planeDetForm.orderedFormLattice isAlt_planeDetForm t.raySeq := (rfl)

/-- The rational form of `t.orderedLattice` is the base change of the ordered form on the kernel. -/
@[simp] theorem orderedLattice_form (t : MultiplicativeBoundaryType) :
    t.orderedLattice.form = ((planeDetForm.orderedForm t.raySeq).restrict
      (LinearMap.ker (Fintype.linearCombination ℤ t.raySeq))).baseChange ℚ :=
  LinearMap.BilinForm.orderedFormLattice_form _ _ _

/-- The image of the ordered lattice in the quotient by its rational radical. -/
noncomputable def quotientLattice (t : MultiplicativeBoundaryType) :
    IntegralLattice
      ((ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) ⧸ t.orderedLattice.radical) :=
  t.orderedLattice.radicalQuotient

/-- The quotient lattice is the radical quotient of the ordered-form lattice. -/
theorem quotientLattice_def (t : MultiplicativeBoundaryType) :
    t.quotientLattice = t.orderedLattice.radicalQuotient := (rfl)

/-- The integral quotient map from the kernel of the ray combination to the quotient lattice. -/
noncomputable def quotientLatticeMk (t : MultiplicativeBoundaryType) :
    LinearMap.ker (Fintype.linearCombination ℤ t.raySeq) →ₗ[ℤ] t.quotientLattice :=
  t.orderedLattice.radicalQuotientMap.comp
    (planeDetForm.orderedFormLatticeCarrierEquiv isAlt_planeDetForm t.raySeq).toLinearMap

/-- Every vector in the quotient lattice is represented by an integral kernel vector. -/
theorem quotientLatticeMk_surjective (t : MultiplicativeBoundaryType) :
    Function.Surjective t.quotientLatticeMk :=
  t.orderedLattice.radicalQuotientMap_surjective.comp
    (planeDetForm.orderedFormLatticeCarrierEquiv isAlt_planeDetForm t.raySeq).surjective

/-- The quotient map carries the ordered pairing to the integral form on the quotient. -/
@[simp] theorem integralForm_quotientLatticeMk (t : MultiplicativeBoundaryType)
    (x y : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
    t.quotientLattice.integralForm (t.quotientLatticeMk x) (t.quotientLatticeMk y) =
      planeDetForm.orderedForm t.raySeq x.val y.val :=
  (t.orderedLattice.integralForm_radicalQuotientMap _ _).trans
    (planeDetForm.integralForm_orderedFormLatticeCarrierEquiv isAlt_planeDetForm t.raySeq x y)

private def nullKernelVec (t : MultiplicativeBoundaryType) :
    LinearMap.ker (Fintype.linearCombination ℤ t.raySeq) :=
  ⟨t.nullWeight, t.nullWeight_mem_ker⟩

private def basisKernelVec (t : MultiplicativeBoundaryType) (k : Fin t.rank) :
    LinearMap.ker (Fintype.linearCombination ℤ t.raySeq) :=
  ⟨t.kernelBasisVec k, t.kernelBasisVec_mem_ker k⟩

private theorem ker_eq_sum_kernelBasisVec_of_zero_eq_zero (t : MultiplicativeBoundaryType)
    (x' : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) (hx0 : x'.val 0 = 0) :
    x' = ∑ k : Fin t.rank, (∑ j, t.dualCoord k j * x'.val j) • t.basisKernelVec k := by
  let coeff (k : Fin t.rank) : ℤ := ∑ j, t.dualCoord k j * x'.val j
  let y := x' - ∑ k : Fin t.rank, coeff k • t.basisKernelVec k
  have hy_free (j : Fin t.centerCount) (h0 : j ≠ 0) (he1 : j ≠ (t.elimIndices).1)
      (he2 : j ≠ (t.elimIndices).2) : y.val j = 0 := by
    have hsum : (∑ k : Fin t.rank, coeff k * t.kernelBasisVec k j) = x'.val j := by
      simp_rw [coeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hswap : ∀ j' : Fin t.centerCount,
          (∑ k : Fin t.rank, t.dualCoord k j' * x'.val j' * t.kernelBasisVec k j) =
            x'.val j' * (if j = j' then 1 else 0) := fun j' ↦ by
        rw [← t.kernelBasisVec_dot_dualCoord_free j j' h0 he1 he2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hswap, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simpa [y, basisKernelVec, Submodule.coe_sum, Finset.sum_apply, sub_eq_zero] using hsum.symm
  have hy0 : y.val 0 = 0 := by
    simp [y, hx0, basisKernelVec, t.kernelBasisVec_zero, Finset.sum_apply]
  have hy_lin : y.val (t.elimIndices).1 • t.raySeq (t.elimIndices).1 +
      y.val (t.elimIndices).2 • t.raySeq (t.elimIndices).2 = 0 := by
    have hne : (t.elimIndices).1 ≠ (t.elimIndices).2 := fun heq ↦
      t.det_elimIndices_ne_zero (by rw [heq, isAlt_planeDetForm.self_eq_zero])
    rw [← LinearMap.mem_ker.mp y.property, Fintype.linearCombination_apply]
    symm
    exact Finset.sum_eq_add (t.elimIndices).1 (t.elimIndices).2 hne
      (fun j _ hj ↦ by
        by_cases h0 : j = 0 <;> [simp [h0, hy0]; simp [hy_free j h0 hj.1 hj.2]])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)
  have hind :
      LinearIndependent ℤ ![t.raySeq (t.elimIndices).1, t.raySeq (t.elimIndices).2] :=
    isAlt_planeDetForm.linearIndependent_pair_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr t.det_elimIndices_ne_zero)
  have hy_elim := Fintype.linearIndependent_iff.mp hind
    ![y.val (t.elimIndices).1, y.val (t.elimIndices).2]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hy_lin)
  exact sub_eq_zero.mp (Subtype.ext (funext fun j ↦ by
    by_cases h0 : j = 0; · exact h0 ▸ hy0
    by_cases h1 : j = (t.elimIndices).1; · exact h1 ▸ hy_elim 0
    by_cases h2 : j = (t.elimIndices).2; · exact h2 ▸ hy_elim 1
    exact hy_free j h0 h1 h2))

private theorem ker_decompose (t : MultiplicativeBoundaryType)
    (x : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
    x = x.val 0 • t.nullKernelVec +
      ∑ k : Fin t.rank,
        (∑ j, t.dualCoord k j * (x.val j - x.val 0 * t.nullWeight j)) • t.basisKernelVec k := by
  have hx0 : (x - x.val 0 • t.nullKernelVec).val 0 = 0 := by
    simp [nullKernelVec, t.nullWeight_zero]
  have h := t.ker_eq_sum_kernelBasisVec_of_zero_eq_zero (x - x.val 0 • t.nullKernelVec) hx0
  calc x = x.val 0 • t.nullKernelVec + (x - x.val 0 • t.nullKernelVec) := by simp
    _ = _ := by
      rw [h]
      simp only [nullKernelVec, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]

/-- The ordered-form lattice `t.orderedLattice` is even. -/
theorem isEven_orderedLattice (t : MultiplicativeBoundaryType) : t.orderedLattice.IsEven :=
  LinearMap.BilinForm.isEven_orderedFormLattice planeDetForm isAlt_planeDetForm
    (Pi.basisFun ℤ (Fin 2)) (by simp [planeDetForm_apply]) t.raySeq_not_two_dvd

/-- The radical quotient `t.quotientLattice` is even. -/
theorem isEven_quotientLattice (t : MultiplicativeBoundaryType) : t.quotientLattice.IsEven :=
  t.isEven_orderedLattice.radicalQuotient

private theorem nullKernelVec_mem_radical (t : MultiplicativeBoundaryType) :
    (1 : ℚ) ⊗ₜ[ℤ] t.nullKernelVec ∈ t.orderedLattice.radical := by
  have hpair (y : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
      planeDetForm.orderedForm t.raySeq t.nullWeight y.val = 0 := by
    conv_lhs => rw [t.ker_decompose y]
    simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, map_add, map_sum,
      map_zsmul, nullKernelVec, basisKernelVec, t.orderedForm_nullWeight_self,
      t.orderedForm_nullWeight_kernelBasisVec, smul_zero, Finset.sum_const_zero, add_zero]
  rw [t.orderedLattice.mem_radical_iff]
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul q y =>
    rw [orderedLattice_form, LinearMap.BilinForm.baseChange_tmul]
    simp [nullKernelVec, hpair y]
  | add u v hu hv => rw [map_add, hu, hv, add_zero]

private theorem exists_decomp_tensor_ker (t : MultiplicativeBoundaryType)
    (z : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
    ∃ (q : ℚ) (c : Fin t.rank → ℚ),
      z = q • ((1 : ℚ) ⊗ₜ[ℤ] t.nullKernelVec) + ∑ k, c k • ((1 : ℚ) ⊗ₜ[ℤ] t.basisKernelVec k) := by
  induction z using TensorProduct.inductionOn with
  | tmul r y =>
    refine ⟨r * y.val 0,
      fun k ↦ r * ∑ j, t.dualCoord k j * (y.val j - y.val 0 * t.nullWeight j), ?_⟩
    have htmul (a : ℤ) (v : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
        r ⊗ₜ[ℤ] (a • v) = (r * (a : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] v) := by
      calc r ⊗ₜ[ℤ] (a • v) = (a • r) ⊗ₜ[ℤ] v := (TensorProduct.smul_tmul a r v).symm
        _ = (r * (a : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] v) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, zsmul_eq_mul, mul_comm]
    conv_lhs => rw [t.ker_decompose y]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sum, htmul, Int.cast_sum, Int.cast_mul,
      Int.cast_sub]
  | add u v hu hv =>
    obtain ⟨q₁, c₁, rfl⟩ := hu
    obtain ⟨q₂, c₂, rfl⟩ := hv
    exact ⟨q₁ + q₂, c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]; abel⟩

private theorem targetGram_mulVec_apply (t : MultiplicativeBoundaryType)
    (c : Fin t.rank → ℚ) (l : Fin t.rank) :
    (t.targetGram.map (Int.cast : ℤ → ℚ) *ᵥ c) l = ∑ k, c k * (t.targetGram k l : ℚ) := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.map_apply, t.targetGram_isSymm.apply k l, mul_comm]

/-- The radical of `t.orderedLattice` is the rational line spanned by `1 ⊗ₜ d`. -/
theorem radical_orderedLattice (t : MultiplicativeBoundaryType) :
    t.orderedLattice.radical =
      Submodule.span ℚ {(1 : ℚ) ⊗ₜ[ℤ]
        (⟨t.nullWeight, t.nullWeight_mem_ker⟩ :
          LinearMap.ker (Fintype.linearCombination ℤ t.raySeq))} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    t.nullKernelVec_mem_radical))
  intro w hw
  obtain ⟨q, c, rfl⟩ := t.exists_decomp_tensor_ker w
  have horth (l : Fin t.rank) : (t.targetGram.map (Int.cast : ℤ → ℚ) *ᵥ c) l = 0 := by
    have h := (t.orderedLattice.mem_radical_iff _).mp hw ((1 : ℚ) ⊗ₜ[ℤ] t.basisKernelVec l)
    rw [orderedLattice_form, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply] at h
    have hd0 : ((planeDetForm.orderedForm t.raySeq).restrict _).baseChange ℚ
        ((1 : ℚ) ⊗ₜ[ℤ] t.nullKernelVec) ((1 : ℚ) ⊗ₜ[ℤ] t.basisKernelVec l) = 0 := by
      simp [LinearMap.BilinForm.baseChange_tmul, nullKernelVec, basisKernelVec,
        t.orderedForm_nullWeight_kernelBasisVec]
    have hterm (k : Fin t.rank) :
        ((planeDetForm.orderedForm t.raySeq).restrict _).baseChange ℚ
          ((1 : ℚ) ⊗ₜ[ℤ] t.basisKernelVec k) ((1 : ℚ) ⊗ₜ[ℤ] t.basisKernelVec l) =
          (t.targetGram k l : ℚ) := by
      simp [LinearMap.BilinForm.baseChange_tmul, basisKernelVec, t.orderedForm_kernelBasisVec]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hd0, mul_zero, zero_add, hterm] at h
    simpa only [t.targetGram_mulVec_apply] using h
  have hc0 : c = 0 :=
    t.targetGram_posDef.mulVec_injective ((funext horth).trans (Matrix.mulVec_zero _).symm)
  rw [hc0]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton _))

private theorem quotientLatticeMk_nullKernelVec (t : MultiplicativeBoundaryType) :
    t.quotientLatticeMk t.nullKernelVec = 0 := by
  refine (t.orderedLattice.radicalQuotientMap_eq_zero_iff _).mpr ?_
  exact (LinearMap.BilinForm.coe_orderedFormLatticeCarrierEquiv_apply
    planeDetForm isAlt_planeDetForm t.raySeq t.nullKernelVec).symm ▸ t.nullKernelVec_mem_radical

private noncomputable def quotientBasisVec (t : MultiplicativeBoundaryType) (k : Fin t.rank) :
    t.quotientLattice :=
  t.quotientLatticeMk (t.basisKernelVec k)

private theorem integralForm_quotientBasisVec (t : MultiplicativeBoundaryType) (k l : Fin t.rank) :
    t.quotientLattice.integralForm (t.quotientBasisVec k) (t.quotientBasisVec l) =
      t.targetGram k l := by
  rw [quotientBasisVec, quotientBasisVec, integralForm_quotientLatticeMk]
  exact t.orderedForm_kernelBasisVec k l

private theorem linearIndependent_quotientBasisVec (t : MultiplicativeBoundaryType) :
    LinearIndependent ℤ t.quotientBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum (l : Fin t.rank) :
      (t.targetGram.map (Int.cast : ℤ → ℚ) *ᵥ fun k ↦ (c k : ℚ)) l = 0 := by
    have h := congrArg (fun x ↦ t.quotientLattice.integralForm x (t.quotientBasisVec l)) hc
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply, t.integralForm_quotientBasisVec] at h
    have hq : (∑ k : Fin t.rank, (c k : ℚ) * (t.targetGram k l : ℚ)) = 0 := by exact_mod_cast h
    simpa only [t.targetGram_mulVec_apply] using hq
  have hc0 : (fun k ↦ (c k : ℚ)) = 0 :=
    t.targetGram_posDef.mulVec_injective ((funext hsum).trans (Matrix.mulVec_zero _).symm)
  exact fun k ↦ Int.cast_eq_zero.mp (congrFun hc0 k)

/-- The integral kernel of the quotient map is the line spanned by the null weight vector. -/
theorem quotientLatticeMk_eq_zero_iff (t : MultiplicativeBoundaryType)
    (x : LinearMap.ker (Fintype.linearCombination ℤ t.raySeq)) :
    t.quotientLatticeMk x = 0 ↔ x ∈ Submodule.span ℤ
      {(⟨t.nullWeight, t.nullWeight_mem_ker⟩ :
        LinearMap.ker (Fintype.linearCombination ℤ t.raySeq))} := by
  change t.quotientLatticeMk x = 0 ↔ x ∈ Submodule.span ℤ {t.nullKernelVec}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    let c (k : Fin t.rank) : ℤ := ∑ j, t.dualCoord k j * (x.val j - x.val 0 * t.nullWeight j)
    have hdecomp : x = x.val 0 • t.nullKernelVec + ∑ k, c k • t.basisKernelVec k :=
      t.ker_decompose x
    have hsum : ∑ k, c k • t.quotientBasisVec k = 0 := by
      rw [hdecomp, map_add, map_zsmul, t.quotientLatticeMk_nullKernelVec, smul_zero,
        zero_add, map_sum] at hx
      simpa only [map_zsmul, quotientBasisVec] using hx
    have hc := Fintype.linearIndependent_iff.mp t.linearIndependent_quotientBasisVec c hsum
    exact ⟨x.val 0, by simpa only [hc, zero_smul, Finset.sum_const_zero, add_zero]
      using hdecomp.symm⟩
  · rintro ⟨z, rfl⟩
    rw [map_zsmul, t.quotientLatticeMk_nullKernelVec, smul_zero]

private theorem span_quotientBasisVec (t : MultiplicativeBoundaryType) :
    Submodule.span ℤ (Set.range t.quotientBasisVec) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨x, rfl⟩ := t.quotientLatticeMk_surjective z
  rw [t.ker_decompose x, map_add, map_zsmul, map_sum, t.quotientLatticeMk_nullKernelVec,
    smul_zero, zero_add]
  exact Submodule.sum_mem _ fun k _ ↦ by
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- An explicit `ℤ`-basis of `t.quotientLattice` with Gram matrix `t.targetGram`,
which is an irreducible Cartan matrix for the first five types. -/
noncomputable def quotientBasis (t : MultiplicativeBoundaryType) :
    Module.Basis (Fin t.rank) ℤ t.quotientLattice :=
  Module.Basis.mk t.linearIndependent_quotientBasisVec t.span_quotientBasisVec.ge

/-- The basis vectors are the images of the tabulated kernel vectors. -/
@[simp] theorem quotientBasis_apply (t : MultiplicativeBoundaryType) (k : Fin t.rank) :
    t.quotientBasis k = t.quotientLatticeMk ⟨t.kernelBasisVec k, t.kernelBasisVec_mem_ker k⟩ := by
  rw [quotientBasis, Module.Basis.mk_apply]
  rfl

/-- The Gram matrix of `t.quotientLattice` in `t.quotientBasis` is `t.targetGram`. -/
@[simp]
theorem gramMatrix_quotientBasis (t : MultiplicativeBoundaryType) :
    t.quotientLattice.gramMatrix t.quotientBasis = t.targetGram := by
  ext k l
  rw [IntegralLattice.gramMatrix_apply, quotientBasis, Module.Basis.mk_apply,
    Module.Basis.mk_apply]
  exact t.integralForm_quotientBasisVec k l

/-- The rank of `t.quotientLattice` is `t.rank = 9 - t.componentCount`. -/
@[simp]
theorem finrank_quotientLattice (t : MultiplicativeBoundaryType) :
    Module.finrank ℤ t.quotientLattice = t.rank := by
  rw [Module.finrank_eq_card_basis t.quotientBasis, Fintype.card_fin]

/-- The radical quotient `t.quotientLattice` is positive definite. -/
theorem isPosDef_quotientLattice (t : MultiplicativeBoundaryType) :
    t.quotientLattice.IsPosDef := by
  rw [t.quotientLattice.isPosDef_iff_posDef_map_gramMatrix (K := ℚ) t.quotientBasis,
    t.gramMatrix_quotientBasis]
  exact t.targetGram_posDef

/-- The signed determinant of `t.quotientLattice` is `t.targetGram.det`. -/
@[simp]
theorem determinant_quotientLattice (t : MultiplicativeBoundaryType) :
    t.quotientLattice.determinant = t.targetGram.det := by
  rw [IntegralLattice.determinant_eq_gramDet t.quotientLattice t.quotientBasis,
    IntegralLattice.gramDet_def, t.gramMatrix_quotientBasis]

/-- The determinant formula relating the lattice determinant, tabulated index, and component
count: `det(t.quotientLattice) * s² = n`. -/
theorem determinant_quotientLattice_mul_expectedSaturationIndex_sq
    (t : MultiplicativeBoundaryType) :
    t.quotientLattice.determinant * (t.expectedSaturationIndex : ℤ) ^ 2 = t.componentCount := by
  rw [t.determinant_quotientLattice]
  cases t with
  | a0Star => rw [targetGram, CartanMatrix.E₈_det]; decide
  | a1 => rw [targetGram, CartanMatrix.E₇_det]; decide
  | a2 => rw [targetGram, CartanMatrix.E₆_det]; decide
  | a3 => rw [targetGram, CartanMatrix.D_det (by norm_num)]; decide
  | a4 => rw [targetGram, CartanMatrix.A_det 4]; decide
  | a5 | a6 | a7 | a7Prime | a8 => decide

/-! ## Explicit isometries and norm-`2` counts -/

/-- For `A₀⁽¹⁾*`, `quotientLattice` is isometric to `Q(E₈)`. -/
noncomputable def a0StarQuotientIsometry :
    Isometry a0Star.quotientLattice (DynkinType.E8.rootLattice DynkinType.isSimplyLaced_E8) :=
  Isometry.ofGramMatrixEq a0Star.quotientBasis
    (DynkinType.E8.simpleRootBasis DynkinType.isSimplyLaced_E8) <| by
    rw [gramMatrix_quotientBasis]
    exact ((DynkinType.E8.gramMatrix_simpleRootBasis _).trans DynkinType.cartanMatrix_E8).symm

/-- For `A₁⁽¹⁾`, `quotientLattice` is isometric to `Q(E₇)`. -/
noncomputable def a1QuotientIsometry :
    Isometry a1.quotientLattice (DynkinType.E7.rootLattice DynkinType.isSimplyLaced_E7) :=
  Isometry.ofGramMatrixEq a1.quotientBasis
    (DynkinType.E7.simpleRootBasis DynkinType.isSimplyLaced_E7) <| by
    rw [gramMatrix_quotientBasis]
    exact ((DynkinType.E7.gramMatrix_simpleRootBasis _).trans DynkinType.cartanMatrix_E7).symm

/-- For `A₂⁽¹⁾`, `quotientLattice` is isometric to `Q(E₆)`. -/
noncomputable def a2QuotientIsometry :
    Isometry a2.quotientLattice (DynkinType.E6.rootLattice DynkinType.isSimplyLaced_E6) :=
  Isometry.ofGramMatrixEq a2.quotientBasis
    (DynkinType.E6.simpleRootBasis DynkinType.isSimplyLaced_E6) <| by
    rw [gramMatrix_quotientBasis]
    exact ((DynkinType.E6.gramMatrix_simpleRootBasis _).trans DynkinType.cartanMatrix_E6).symm

/-- For `A₃⁽¹⁾`, `quotientLattice` is isometric to `Q(D₅)`. -/
noncomputable def a3QuotientIsometry :
    Isometry a3.quotientLattice ((DynkinType.D 5).rootLattice (DynkinType.isSimplyLaced_D 5)) :=
  Isometry.ofGramMatrixEq a3.quotientBasis
    ((DynkinType.D 5).simpleRootBasis (DynkinType.isSimplyLaced_D 5)) <| by
    rw [gramMatrix_quotientBasis]
    exact (((DynkinType.D 5).gramMatrix_simpleRootBasis _).trans (DynkinType.cartanMatrix_D 5)).symm

/-- For `A₄⁽¹⁾`, `quotientLattice` is isometric to `Q(A₄)`. -/
noncomputable def a4QuotientIsometry :
    Isometry a4.quotientLattice ((DynkinType.A 4).rootLattice (DynkinType.isSimplyLaced_A 4)) :=
  Isometry.ofGramMatrixEq a4.quotientBasis
    ((DynkinType.A 4).simpleRootBasis (DynkinType.isSimplyLaced_A 4)) <| by
    rw [gramMatrix_quotientBasis]
    exact (((DynkinType.A 4).gramMatrix_simpleRootBasis _).trans (DynkinType.cartanMatrix_A 4)).symm

/-- For `A₅⁽¹⁾`, `quotientLattice` is isometric to `Q(A₂) ⊕ Q(A₁)`. -/
noncomputable def a5QuotientIsometry :
    Isometry a5.quotientLattice
      (((DynkinType.A 2).rootLattice (DynkinType.isSimplyLaced_A 2)).orthogonalSum
        ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1))) := by
  let b₂ : Module.Basis (Fin 2) ℤ
      ((DynkinType.A 2).rootLattice (DynkinType.isSimplyLaced_A 2)) :=
    (DynkinType.A 2).simpleRootBasis (DynkinType.isSimplyLaced_A 2)
  let b₁ : Module.Basis (Fin 1) ℤ
      ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1)) :=
    (DynkinType.A 1).simpleRootBasis (DynkinType.isSimplyLaced_A 1)
  refine Isometry.ofGramMatrixEq
    (a5.quotientBasis.reindex (finSumFinEquiv (m := 2) (n := 1)).symm)
    (orthogonalSumBasis _ _ b₂ b₁) ?_
  rw [gramMatrix_reindex, gramMatrix_quotientBasis, gramMatrix_orthogonalSum]
  have h2 : ((DynkinType.A 2).rootLattice (DynkinType.isSimplyLaced_A 2)).gramMatrix b₂ =
      CartanMatrix.A 2 :=
    ((DynkinType.A 2).gramMatrix_simpleRootBasis _).trans (DynkinType.cartanMatrix_A 2)
  have h1 : ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1)).gramMatrix b₁ =
      CartanMatrix.A 1 :=
    ((DynkinType.A 1).gramMatrix_simpleRootBasis _).trans (DynkinType.cartanMatrix_A 1)
  rw [h2, h1, targetGram_a5, Matrix.submatrix_submatrix, Equiv.symm_symm, Equiv.symm_comp_self,
    Matrix.submatrix_id_id]

/-- For `A₇⁽¹⁾`, `quotientLattice` is isometric to the rank-one lattice `⟨8⟩`. -/
noncomputable def a7QuotientIsometry : Isometry a7.quotientLattice (rankOne 8) := by
  refine Isometry.ofGramMatrixEq a7.quotientBasis
    ((Module.Basis.singleton (Fin 1) ℤ).map (rankOneCarrierEquiv 8)) ?_
  rw [gramMatrix_quotientBasis]
  ext i j; fin_cases i; fin_cases j
  simp only [gramMatrix_apply, Module.Basis.map_apply, Module.Basis.singleton_apply,
    integralForm_rankOneCarrierEquiv]
  decide

/-- The quotient for `A₇⁽¹⁾′` is isometric to the rank-one root lattice `Q(A₁)`. -/
noncomputable def a7PrimeQuotientIsometry : Isometry a7Prime.quotientLattice
    ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1)) := by
  let b₁ : Module.Basis (Fin 1) ℤ
      ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1)) :=
    (DynkinType.A 1).simpleRootBasis (DynkinType.isSimplyLaced_A 1)
  exact Isometry.ofGramMatrixEq a7Prime.quotientBasis b₁ <| by
      rw [gramMatrix_quotientBasis]
      have h1 : ((DynkinType.A 1).rootLattice (DynkinType.isSimplyLaced_A 1)).gramMatrix b₁ =
          CartanMatrix.A 1 :=
        ((DynkinType.A 1).gramMatrix_simpleRootBasis _).trans (DynkinType.cartanMatrix_A 1)
      rw [h1]
      ext i j; fin_cases i; fin_cases j; simp [targetGram, CartanMatrix.A]

/-- The norm-`2` vectors of `A₆⁽¹⁾` are precisely `± b₀`. -/
theorem vectorsOfNorm_quotientLattice_two_a6 :
    a6.quotientLattice.vectorsOfNorm 2 = {a6.quotientBasis 0, -a6.quotientBasis 0} := by
  ext v
  rw [mem_vectorsOfNorm, Set.mem_insert_iff, Set.mem_singleton_iff]
  let c := a6.quotientBasis.repr v
  have hv : v = c 0 • a6.quotientBasis 0 + c 1 • a6.quotientBasis 1 := by
    simpa only [Fin.sum_univ_two] using (a6.quotientBasis.sum_repr v).symm
  have hgram (i j : Fin 2) :
      a6.quotientLattice.integralForm (a6.quotientBasis i) (a6.quotientBasis j) =
        a6.targetGram i j := by
    rw [← gramMatrix_apply, gramMatrix_quotientBasis]
  have hnorm : a6.quotientLattice.integralNorm v =
      2 * c 0 ^ 2 - 2 * c 0 * c 1 + 4 * c 1 ^ 2 := by
    rw [hv, integralNorm_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hgram]
    simp [targetGram]; ring
  have hiff : a6.quotientLattice.norm v = 2 ↔ a6.quotientLattice.integralNorm v = 2 := by
    rw [← integralNorm_cast]; exact_mod_cast Iff.rfl
  rw [hiff, hnorm]
  constructor
  · intro h
    have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0 - c 1), sq_nonneg (c 0)]
    rcases sq_eq_one_iff.mp (by rw [h1] at h; linarith : c 0 ^ 2 = 1) with h0 | h0
    · left; simp [hv, h0, h1]
    · right; simp [hv, h0, h1]
  · rintro (rfl | rfl) <;> simp [c, map_neg]

private theorem representationNumber_a7_two : a7.quotientLattice.representationNumber 2 = 0 := by
  have hempty : (rankOne 8).vectorsOfNorm 2 = ∅ := by
    simpa only [Int.cast_ofNat] using
      vectorsOfNorm_rankOne_intCast_eq_empty (a := 8) (n := 2) (by intro k; omega)
  rw [a7QuotientIsometry.representationNumber_eq, representationNumber_def, hempty,
    Set.ncard_empty]

private theorem representationNumber_a7Prime_two :
    a7Prime.quotientLattice.representationNumber 2 = 2 := by
  rw [a7PrimeQuotientIsometry.representationNumber_eq 2,
    (DynkinType.A 1).representationNumber_rootLattice_two (DynkinType.isSimplyLaced_A 1) (by simp)]
  norm_num [DynkinType.numRoots_A]

/-- For `A₈⁽¹⁾`, the reduced orthogonal lattice is trivial. -/
instance instSubsingletonA8QuotientLattice : Subsingleton a8.quotientLattice :=
  (a8.quotientBasis.equivFun).toEquiv.subsingleton

/-- The number of norm-`2` vectors in `t.quotientLattice` matches `t.normTwoCount`. -/
@[simp]
theorem representationNumber_quotientLattice_two (t : MultiplicativeBoundaryType) :
    t.quotientLattice.representationNumber 2 = t.normTwoCount := by
  cases t with
  | a0Star =>
    rw [a0StarQuotientIsometry.representationNumber_eq 2,
      DynkinType.E8.representationNumber_rootLattice_two DynkinType.isSimplyLaced_E8 (by simp),
      DynkinType.numRoots_E8, normTwoCount]
  | a1 =>
    rw [a1QuotientIsometry.representationNumber_eq 2,
      DynkinType.E7.representationNumber_rootLattice_two DynkinType.isSimplyLaced_E7 (by simp),
      DynkinType.numRoots_E7, normTwoCount]
  | a2 =>
    rw [a2QuotientIsometry.representationNumber_eq 2,
      DynkinType.E6.representationNumber_rootLattice_two DynkinType.isSimplyLaced_E6 (by simp),
      DynkinType.numRoots_E6, normTwoCount]
  | a3 =>
    rw [a3QuotientIsometry.representationNumber_eq 2,
      (DynkinType.D 5).representationNumber_rootLattice_two (DynkinType.isSimplyLaced_D 5)
        (by simp),
      normTwoCount]
    norm_num [DynkinType.numRoots_D]
  | a4 =>
    rw [a4QuotientIsometry.representationNumber_eq 2,
      (DynkinType.A 4).representationNumber_rootLattice_two (DynkinType.isSimplyLaced_A 4)
        (by simp),
      normTwoCount]
    norm_num [DynkinType.numRoots_A]
  | a5 =>
    rw [a5QuotientIsometry.representationNumber_eq 2,
      representationNumber_orthogonalSum_two
        (DynkinType.isPosDef_rootLattice _ _) (DynkinType.isPosDef_rootLattice _ _)
        (DynkinType.isEven_rootLattice _ _) (DynkinType.isEven_rootLattice _ _),
      (DynkinType.A 2).representationNumber_rootLattice_two (DynkinType.isSimplyLaced_A 2)
        (by simp),
      (DynkinType.A 1).representationNumber_rootLattice_two (DynkinType.isSimplyLaced_A 1)
        (by simp),
      normTwoCount]
    norm_num [DynkinType.numRoots_A]
  | a6 =>
    rw [representationNumber_def, vectorsOfNorm_quotientLattice_two_a6, Set.ncard_pair,
      normTwoCount]
    intro h
    have h0 := congrArg (fun v ↦ a6.quotientBasis.repr v 0) h
    simp at h0
  | a7 => exact representationNumber_a7_two
  | a7Prime => exact representationNumber_a7Prime_two
  | a8 => exact (representationNumber_eq_zero_of_subsingleton (by norm_num)).trans rfl

/-- The ten quotient lattices are pairwise non-isometric, separated by rank and norm-`2` count. -/
theorem nonempty_isometry_quotientLattice_iff (t₁ t₂ : MultiplicativeBoundaryType) :
    Nonempty (Isometry t₁.quotientLattice t₂.quotientLattice) ↔ t₁ = t₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Isometry.refl _⟩⟩
  have hrank : t₁.rank = t₂.rank := by
    simpa [finrank_quotientLattice] using e.finrank_carrier_eq
  have hnorm : t₁.normTwoCount = t₂.normTwoCount := by
    simpa [representationNumber_quotientLattice_two] using e.representationNumber_eq 2
  cases t₁ <;> cases t₂ <;> simp_all [rank, normTwoCount]

end MultiplicativeBoundaryType

end TauCeti.IntegralLattice
