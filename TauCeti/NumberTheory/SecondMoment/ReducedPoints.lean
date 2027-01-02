/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Split
public import TauCeti.NumberTheory.SecondMoment.Scales
import Mathlib.Topology.Instances.Matrix

/-!
# Reduced points of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, level primes `p₀, p₁`, and a CM type `Φ`. Building on
the rescaled basis `S.basisScale Φ` at the infinite places
(`TauCeti.NumberTheory.SecondMoment.Scales`) and the moved Bessel frame
`TauCeti.besselFrameVector` of the split form:

* `TauCeti.SecondMoment.Filling.ratTriangle` reads the Gram–Schmidt coefficient matrix of the
  Bessel frame of `y v` (`InnerProductSpace.gramSchmidtCoeffs`) in the rational frame, rescaling the
  `(a, b)` entry by `S.basisScale Φ v (besselFrame a) / S.basisScale Φ v (besselFrame b)`. The rows
  and columns are indexed by the frame `f₀, …, f_ϱ`, and the matrix is upper unitriangular.
* `TauCeti.SecondMoment.Filling.reducedPoints Φ D` is the set of tuples `y = (y_v)` whose
  `ratTriangle` entries strictly above the diagonal all lie in an arbitrary set `D` of tuples over
  the infinite places; when `D` is a residue domain, these are the points reduced modulo the level.

These are the geometric objects behind the class cutoff of the unfolded second moment: the reduced
indicator `1_{reducedPoints}` is one factor of `classCutoff`, and the frame-fixing invariance proved
here (`mul_mem_reducedPoints_iff`) makes this reduced-indicator factor constant on each coset of the
frame-fixing unipotent subgroup. Consequently, a normalized cutoff retains its sum of one on a coset
whose translates are reduced (while vanishing on cosets that are not reduced); the existence and
uniqueness of the reduced coset come from the separate residue-domain result.

## Main definitions

* `TauCeti.SecondMoment.Filling.ratTriangle`: the triangular frame matrix of `y`, read in the
  rational frame.
* `TauCeti.SecondMoment.Filling.reducedPoints`: the points reduced for a set `D`.

## Main results

* `TauCeti.SecondMoment.Filling.ratTriangle_eq_one_apply_of_le`: on and below the diagonal,
  `ratTriangle` agrees with the identity matrix (with `@[simp]` specializations `ratTriangle_self`
  and `ratTriangle_eq_zero_of_lt`), packaged at the matrix level by
  `TauCeti.SecondMoment.Filling.isUpperUnitriangular_ratTriangle`.
* `TauCeti.SecondMoment.Filling.continuous_ratTriangle`: each entry of `ratTriangle` is continuous
  in `y`.
* `TauCeti.SecondMoment.Filling.reducedPoints_def`, `mem_reducedPoints_iff`: the defining set
  equality and membership condition of `reducedPoints`.
* `TauCeti.SecondMoment.Filling.measurableSet_reducedPoints`: `reducedPoints` is measurable
  whenever `D` is measurable and open sets of the unitary group are measurable.
* `TauCeti.SecondMoment.Filling.mul_mem_reducedPoints_iff`: `reducedPoints` is left invariant by
  the isometries fixing the frame at every place.

## References

Adapted from `New.Filling.ratTriangle`, `New.Filling.reducedPoints`,
`New.Filling.ratTriangle_eq_one_apply_of_le` and `New.Filling.mul_mem_reducedPoints_iff` in
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead102f663d5c7a407964a13dc0cf9d977207`, files
`grh/src/New/Spanning/Unfolding/Setup.lean` and `grh/src/New/Spanning/RemainingTerms/Box.lean`.
There the frame matrix is `New.gramSchmidtMatrix` of `New.frameVector`; here it is
`InnerProductSpace.gramSchmidtCoeffs` of `TauCeti.besselFrameVector`.
-/

public section
noncomputable section

open Matrix NumberField InnerProductSpace MeasureTheory

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq) (Φ : CMType E)

/-- The entry `(a, b)` of the upper-unitriangular Gram–Schmidt coefficient matrix of the Bessel
frame at the real point `y v`, read in the rational frame in place of the normalised one: it is the
Gram–Schmidt coefficient `InnerProductSpace.gramSchmidtCoeffs (besselFrameVector (y v)) a b` scaled
by `S.basisScale Φ v (besselFrame a) / S.basisScale Φ v (besselFrame b)`, as a tuple over the
infinite places `v`. -/
def ratTriangle (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (a b : Fin (ϱ + 1)) (v : InfinitePlace E) : ℂ :=
  gramSchmidtCoeffs (𝕜 := ℂ) (besselFrameVector (y v)) a b *
    (S.basisScale Φ v (besselFrame a) / S.basisScale Φ v (besselFrame b))

/-- The defining formula of `TauCeti.SecondMoment.Filling.ratTriangle`. -/
theorem ratTriangle_def
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (a b : Fin (ϱ + 1)) (v : InfinitePlace E) :
    S.ratTriangle Φ y a b v =
      gramSchmidtCoeffs (𝕜 := ℂ) (besselFrameVector (y v)) a b *
        (S.basisScale Φ v (besselFrame a) / S.basisScale Φ v (besselFrame b)) :=
  (rfl)

/-- On and below the diagonal, at every infinite place, the matrix `S.ratTriangle Φ y` (the
triangular matrix of the frame at `y`, read in the rational frame) agrees with the identity matrix:
its strictly-lower entries vanish and its diagonal entries are one. -/
theorem ratTriangle_eq_one_apply_of_le
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    {row col : Fin (ϱ + 1)} (h : col ≤ row) (v : InfinitePlace E) :
    S.ratTriangle Φ y row col v =
      (1 : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) row col := by
  rw [ratTriangle_def]
  rcases h.lt_or_eq with hlt | heq
  · rw [isUpperTriangular_gramSchmidtCoeffs _ hlt, zero_mul,
      Matrix.one_apply_ne (ne_of_lt hlt).symm]
  · subst heq
    rw [(isUpperUnitriangular_gramSchmidtCoeffs
      (linearIndependent_besselFrameVector (y v))).apply_diag,
      div_self (S.basisScale_ne_zero Φ v _), mul_one, Matrix.one_apply_eq]

/-- On the diagonal, every entry of `S.ratTriangle Φ y` is `1`. -/
@[simp]
theorem ratTriangle_self
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (a : Fin (ϱ + 1)) (v : InfinitePlace E) :
    S.ratTriangle Φ y a a v = 1 := by
  simpa using S.ratTriangle_eq_one_apply_of_le Φ y le_rfl v

/-- Strictly below the diagonal, every entry of `S.ratTriangle Φ y` is `0`. -/
@[simp]
theorem ratTriangle_eq_zero_of_lt
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    {row col : Fin (ϱ + 1)} (h : col < row) (v : InfinitePlace E) :
    S.ratTriangle Φ y row col v = 0 := by
  simpa [Matrix.one_apply_ne (ne_of_lt h).symm] using
    S.ratTriangle_eq_one_apply_of_le Φ y h.le v

/-- Viewed as a matrix over `InfinitePlace E → ℂ`, `S.ratTriangle Φ y` is upper unitriangular: its
entries strictly below the diagonal vanish and its diagonal entries are `1`. -/
theorem isUpperUnitriangular_ratTriangle
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    Matrix.IsUpperUnitriangular (S.ratTriangle Φ y) :=
  (isUpperUnitriangular_iff _).2
    ⟨fun _ _ h => funext fun v => S.ratTriangle_eq_zero_of_lt Φ y h v,
     fun a => funext fun v => S.ratTriangle_self Φ y a v⟩

/-- Each entry of `S.ratTriangle Φ y`, as a tuple over the infinite places, is continuous in `y`. -/
theorem continuous_ratTriangle (a b : Fin (ϱ + 1)) :
    Continuous fun y : InfinitePlace E →
        unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) =>
      S.ratTriangle Φ y a b := by
  refine continuous_pi fun v => ?_
  simp only [ratTriangle_def]
  exact (((continuous_gramSchmidtCoeffs_besselFrameVector (𝕜 := ℂ)).comp
    (continuous_apply v)).matrix_elem a b).mul continuous_const

/-- For any set `D` of tuples over the infinite places, `S.reducedPoints Φ D` is the set of real
points `y = (y_v)` for which every entry of `S.ratTriangle Φ y` strictly above the diagonal lies in
`D`. For a residue domain `D` these are the points reduced modulo the level. -/
def reducedPoints (D : Set (InfinitePlace E → ℂ)) :
    Set (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  {y | ∀ a b : Fin (ϱ + 1), a < b → S.ratTriangle Φ y a b ∈ D}

/-- The defining formula of `TauCeti.SecondMoment.Filling.reducedPoints`. -/
theorem reducedPoints_def (D : Set (InfinitePlace E → ℂ)) :
    S.reducedPoints Φ D =
      {y | ∀ a b : Fin (ϱ + 1), a < b → S.ratTriangle Φ y a b ∈ D} :=
  (rfl)

/-- Membership in `S.reducedPoints Φ D`: every strictly-above-diagonal entry of the triangular
frame matrix lies in `D`. -/
theorem mem_reducedPoints_iff {D : Set (InfinitePlace E → ℂ)}
    {y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))} :
    y ∈ S.reducedPoints Φ D ↔
      ∀ a b : Fin (ϱ + 1), a < b → S.ratTriangle Φ y a b ∈ D :=
  Iff.rfl

/-- If `D` is measurable, then `S.reducedPoints Φ D` is measurable when open sets of the unitary
group are measurable. -/
theorem measurableSet_reducedPoints
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    {D : Set (InfinitePlace E → ℂ)} (hD : MeasurableSet D) :
    MeasurableSet (S.reducedPoints Φ D) := by
  have heq : S.reducedPoints Φ D =
      ⋂ a : Fin (ϱ + 1), ⋂ b : Fin (ϱ + 1), ⋂ (_ : a < b),
        (fun y => S.ratTriangle Φ y a b) ⁻¹' D := by
    ext y
    simp [mem_reducedPoints_iff]
  rw [heq]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ =>
      hD.preimage (S.continuous_ratTriangle Φ a b).measurable

/-- The triangular frame matrix `S.ratTriangle Φ y` is unchanged by left translating `y` by an
isometry that fixes the frame at every infinite place: such a translation leaves every moved Bessel
frame vector, hence every Gram–Schmidt coefficient, unchanged. -/
@[simp]
theorem ratTriangle_mul_of_mem_frameFixingSubgroup
    {s y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hs : ∀ v : InfinitePlace E, s v ∈ frameFixingSubgroup ϱ (middleGram (κ := κ) (1 : ℂ)))
    (a b : Fin (ϱ + 1)) :
    S.ratTriangle Φ (s * y) a b = S.ratTriangle Φ y a b := by
  funext v
  rw [ratTriangle_def, ratTriangle_def, Pi.mul_apply,
    besselFrameVector_mul_of_mem_frameFixingSubgroup (hs v)]

/-- `S.reducedPoints Φ D` is left invariant by the isometries that fix the frame at every infinite
place (`frameFixingSubgroup`): if every component `s v` fixes the frame, then `s * y` is reduced for
`D` if and only if `y` is. This makes the reduced-indicator factor of the class cutoff constant on
each coset of the frame-fixing unipotent subgroup, so a normalized cutoff retains its sum of one on
a coset whose translates are reduced (while the existence and uniqueness of that coset come from the
separate residue-domain result). -/
@[simp]
theorem mul_mem_reducedPoints_iff {D : Set (InfinitePlace E → ℂ)}
    {s y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))}
    (hs : ∀ v : InfinitePlace E, s v ∈ frameFixingSubgroup ϱ (middleGram (κ := κ) (1 : ℂ))) :
    s * y ∈ S.reducedPoints Φ D ↔ y ∈ S.reducedPoints Φ D := by
  simp only [mem_reducedPoints_iff, S.ratTriangle_mul_of_mem_frameFixingSubgroup Φ hs]

end TauCeti.SecondMoment.Filling
