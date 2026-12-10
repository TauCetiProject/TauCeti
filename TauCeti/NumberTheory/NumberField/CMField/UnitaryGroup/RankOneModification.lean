/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Algebra.Star.Pi

/-!
# The unitary matrix for a neighbour modification

For a conjugate-disjoint set of places and distinct marked coordinates, a rank-one
modification rescales an axis by an idele and by its conjugate inverse on the respective
parts of the paired support. Away from this support it acts as the identity. In the
neighbour construction for finite evaluation of theta lifts, this is the unitary factor
applied to the row-scaled integral lattice.

The construction, unitarity and off-support identity follow
`New.Seesaw.neighbourMatrix`, `New.Seesaw.neighbourUnitary`,
`conjTranspose_mul_one_add_smul_vecMulVec` and `New.Seesaw.neighbourMatrix_apply_of_notMem` in
`grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {ι : Type*} [DecidableEq ι]

/-- The axis of the rank-one modification, with the second coordinate supported on the
conjugate of `S`. -/
def neighborAxis (S : Set (HeightOneSpectrum (𝓞 E))) (η : 𝔸ᶠ[E]) (e e' : ι) : ι → 𝔸ᶠ[E] :=
  Pi.single e 1 + Pi.single e' (star (η * FiniteAdeleRing.indicatorOne S))

theorem neighborAxis_def (S : Set (HeightOneSpectrum (𝓞 E))) (η : 𝔸ᶠ[E]) (e e' : ι) :
    neighborAxis S η e e' = Pi.single e 1 +
      Pi.single e' (star (η * FiniteAdeleRing.indicatorOne S)) := (rfl)

/-- The rank-one update coefficient, giving scale `π` and its conjugate inverse on the
respective parts of a conjugate-disjoint support after adding one. -/
def neighborScale (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E] :=
  let j := FiniteAdeleRing.indicatorOne (K := E) S
  j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)

theorem neighborScale_def (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ) :
    neighborScale S π =
      let j := FiniteAdeleRing.indicatorOne (K := E) S
      j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) := (rfl)

/-- The rank-one neighbour modification at `S` and its conjugate. -/
def neighborMatrix (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' : ι) : Matrix ι ι 𝔸ᶠ[E] :=
  1 + neighborScale S π • vecMulVec (neighborAxis S η e e') (star (neighborAxis S η e e'))

/-- The rank-one formula in terms of the scale coefficient and axis. -/
theorem neighborMatrix_def (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' : ι) :
    neighborMatrix S π η e e' =
      1 + neighborScale S π • vecMulVec (neighborAxis S η e e') (star (neighborAxis S η e e')) :=
  (rfl)

/-- For a finite index type, the neighbour matrix is the unitary transvection for the
identity Gram matrix with the given axis and scale coefficient. -/
theorem neighborMatrix_eq_unitaryTransvection [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 E)))
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' : ι) :
    neighborMatrix S π η e e' = (1 : Matrix ι ι 𝔸ᶠ[E]).unitaryTransvection
      (starRingEnd _) (neighborAxis S η e e') (neighborScale S π) := by
  rw [neighborMatrix_def, unitaryTransvection_def, vecMul_one, starRingEnd_comp_eq_star]

/-- Entries of the rank-one update before evaluating at a place. -/
theorem neighborMatrix_apply (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' i k : ι) :
    neighborMatrix S π η e e' i k = (1 : Matrix ι ι 𝔸ᶠ[E]) i k +
      neighborScale S π * (neighborAxis S η e e' i * star (neighborAxis S η e e' k)) := by
  simp [neighborMatrix_def, vecMulVec_apply]

/-- The action on a column is the identity plus a multiple of the modification axis. -/
theorem neighborMatrix_mulVec [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' : ι) (x : ι → 𝔸ᶠ[E]) :
    neighborMatrix S π η e e' *ᵥ x = x + neighborScale S π •
      ((star (neighborAxis S η e e') ⬝ᵥ x) • neighborAxis S η e e') := by
  rw [neighborMatrix_eq_unitaryTransvection, unitaryTransvection_mulVec, one_mulVec,
    starRingEnd_comp_eq_star, smul_smul]

private theorem indicatorOne_mul_star_eq_zero {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (conjPlace ⁻¹' S)) :
    FiniteAdeleRing.indicatorOne (K := E) S * star (FiniteAdeleRing.indicatorOne S) = 0 := by
  simp only [FiniteAdeleRing.star_indicatorOne, FiniteAdeleRing.indicatorOne_mul_indicatorOne,
    Set.disjoint_iff_inter_eq_empty.mp hS, FiniteAdeleRing.indicatorOne_empty]

/-- The supported scale, after adding one, is unitary for conjugate-disjoint support. -/
theorem one_add_neighborScale_mem_unitary {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (conjPlace ⁻¹' S)) (π : (𝔸ᶠ[E])ˣ) :
    1 + neighborScale S π ∈ unitary (𝔸ᶠ[E]) := by
  let j := FiniteAdeleRing.indicatorOne (K := E) S
  let x := Units.map (FiniteAdeleRing.mulIndicator S) π
  have hd : j * star j = 0 := indicatorOne_mul_star_eq_zero hS
  have hcut (z : 𝔸ᶠ[E]) : FiniteAdeleRing.mulIndicator S z = 1 + j * (z - 1) := by
    ext w
    by_cases hw : w ∈ S <;> simp [j, hw, FiniteAdeleRing.add_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply]
  have hx : (x : 𝔸ᶠ[E]) = 1 + j * ((π : 𝔸ᶠ[E]) - 1) := hcut _
  have hxi : (↑x⁻¹ : 𝔸ᶠ[E]) = 1 + j * ((↑π⁻¹ : 𝔸ᶠ[E]) - 1) := hcut _
  have hform : 1 + neighborScale S π = (x * (star x)⁻¹ : 𝔸ᶠ[E]) := by
    rw [neighborScale_def, ← star_inv, Units.coe_star, hx, hxi]
    simp only [star_add, star_mul, star_sub, star_one]
    linear_combination -((π : 𝔸ᶠ[E]) - 1) * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * hd
  rw [hform, Units.mul_inv_mem_unitary, star_star, mul_comm]

/-- On a conjugate-disjoint support and with distinct marked coordinates, the neighbour matrix
is unitary. No norm or integrality condition on `η` is needed for this identity. -/
theorem neighborMatrix_mem_unitary [Fintype ι] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (conjPlace ⁻¹' S)) (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) {e e' : ι} (he : e ≠ e') :
    neighborMatrix S π η e e' ∈ unitary (Matrix ι ι 𝔸ᶠ[E]) := by
  let j := FiniteAdeleRing.indicatorOne (K := E) S
  let v := star (η * j)
  let u := neighborAxis S η e e'
  let a := neighborScale S π
  have hd : j * star j = 0 := indicatorOne_mul_star_eq_zero hS
  have hv : star v * v = 0 := by
    dsimp [v]
    rw [star_star]
    calc
      (η * j) * star (η * j) = (η * star η) * (j * star j) := by rw [star_mul]; ring
      _ = 0 := by simp [hd]
  have hu : star u ⬝ᵥ u = 1 := by
    have hu' : u = Pi.single e 1 + Pi.single e' v := by simp only [u, neighborAxis_def, v, j]
    rw [hu']
    simp [dotProduct_add, dotProduct_single, he, he.symm, hv]
  have hs : star (1 + a) * (1 + a) = 1 :=
    Unitary.star_mul_self_of_mem (one_add_neighborScale_mem_unitary hS π)
  have ha : a + star a + a * star a * (star u ⬝ᵥ (1 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ u) = 0 := by
    rw [one_mulVec, hu, mul_one]
    rw [star_add, star_one] at hs
    linear_combination hs
  rw [neighborMatrix_eq_unitaryTransvection]
  apply Matrix.mem_unitaryGroup_iff'.2
  simpa only [Matrix.mul_one] using
    Matrix.star_unitaryTransvection_mul_mul_self_of_eq_zero (v := u)
      (A := (1 : Matrix ι ι 𝔸ᶠ[E])) isHermitian_one ha

/-- The rank-one entry at an arbitrary place, including overlapping conjugate supports. -/
theorem neighborMatrix_apply_place (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' i k : ι) (w : HeightOneSpectrum (𝓞 E)) :
    let j := FiniteAdeleRing.indicatorOne (K := E) S
    let u : ι → w.adicCompletion E := Pi.single e 1
    let v : ι → w.adicCompletion E := Pi.single e' (star j w * star η w)
    let v' : ι → w.adicCompletion E := Pi.single e' (η w * j w)
    neighborMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w +
      (j w * ((π : 𝔸ᶠ[E]) w - 1) + star j w * (star (↑π⁻¹ : 𝔸ᶠ[E]) w - 1)) *
        ((u i + v i) * (u k + v' k)) := by
  dsimp only
  have hsingle (l m : ι) (z : 𝔸ᶠ[E]) :
      (Pi.single l z : ι → 𝔸ᶠ[E]) m w = (Pi.single l (z w) : ι → w.adicCompletion E) m := by
    simpa only [FiniteAdeleRing.proj_apply] using
      Pi.apply_single (fun _ ↦ FiniteAdeleRing.proj E w) (fun _ ↦ map_zero _) l z m
  rw [neighborMatrix_apply, ← Pi.star_apply, neighborAxis_def, neighborScale_def]
  simp only [star_add, Pi.star_single, star_one, star_star, star_mul, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, Pi.add_apply,
    hsingle]

/-- At a selected place whose conjugate is not selected, only row `e` is modified.
For distinct marked coordinates the diagonal there becomes `π` and the entry in column `e'`
is `(π - 1) * η`. -/
@[simp]
theorem neighborMatrix_apply_of_mem_of_conjPlace_notMem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S) (hw' : w.conjPlace ∉ S) :
    let u : ι → w.adicCompletion E := Pi.single e 1
    let v : ι → w.adicCompletion E := Pi.single e' (η w)
    neighborMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w +
      (((π : 𝔸ᶠ[E]) w - 1) * u i) * (u k + v k) := by
  have hw'' : w ∉ conjPlace ⁻¹' S := fun h ↦ hw' (Set.mem_preimage.mp h)
  simp [neighborMatrix_apply_place, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.indicatorOne_apply_of_mem hw,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw'', mul_assoc]

/-- At the conjugate of a selected place outside the selected set, only column `e` is
modified. For distinct marked coordinates the diagonal there becomes the conjugate inverse
of `π`. -/
@[simp]
theorem neighborMatrix_apply_of_notMem_of_conjPlace_mem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ S) (hw' : w.conjPlace ∈ S) :
    let u : ι → w.adicCompletion E := Pi.single e 1
    let v : ι → w.adicCompletion E := Pi.single e' (star η w)
    neighborMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w +
      ((star (↑π⁻¹ : 𝔸ᶠ[E]) w - 1) * (u i + v i)) * u k := by
  have hw'' : w ∈ conjPlace ⁻¹' S := Set.mem_preimage.mpr hw'
  simp [neighborMatrix_apply_place, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw,
    FiniteAdeleRing.indicatorOne_apply_of_mem hw'', mul_assoc]

/-- Off the chosen places and their conjugates, the matrix has the identity entries. -/
@[simp]
theorem neighborMatrix_apply_of_notMem_of_conjPlace_notMem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ S) (hw' : w.conjPlace ∉ S) :
    neighborMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w := by
  have hw'' : w ∉ conjPlace ⁻¹' S := fun h ↦ hw' (Set.mem_preimage.mp h)
  simp [neighborMatrix_apply_place, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw'']

end TauCeti
