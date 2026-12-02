/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The unitary matrix for a neighbour modification

At a set of split places and its conjugate, a rank-one modification of the identity
rescales an axis by an idele and by its conjugate inverse, respectively. Away from the
paired support it acts as the identity. The matrix gives the change of frame for the
neighbour of the standard lattice in the finite evaluation of a pair of theta lifts.

The matrix formula is that of `New.Seesaw.neighbourMatrix` in
`grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {ι : Type*} [DecidableEq ι]

/-- The rank-one neighbour modification at `S` and its conjugate, with scale `π` and
axis `e + star (η * j) • e'`, where `e`, `e'` denote coordinate vectors and `j` is the indicator
of `S`. -/
def neighbourMatrix (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' : ι) : Matrix ι ι 𝔸ᶠ[E] :=
  let j := FiniteAdeleRing.indicatorOne (K := E) S
  let u := Pi.single e 1 + Pi.single e' (star (η * j))
  1 + (j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)) • vecMulVec u (star u)

/-- The rank-one formula in terms of the place indicator and the two marked coordinates. -/
theorem neighbourMatrix_def (S : Set (HeightOneSpectrum (𝓞 E))) (π : (𝔸ᶠ[E])ˣ)
    (η : 𝔸ᶠ[E]) (e e' : ι) :
    neighbourMatrix S π η e e' =
      let j := FiniteAdeleRing.indicatorOne (K := E) S
      let u := Pi.single e 1 + Pi.single e' (star (η * j))
      1 + (j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)) •
        vecMulVec u (star u) := (rfl)

/-- On a conjugate-disjoint support and with distinct marked coordinates, the neighbour matrix
is unitary. No norm or integrality condition on `η` is needed for this identity. -/
theorem neighbourMatrix_mem_unitary [Fintype ι] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : Disjoint S (conjPlace ⁻¹' S)) (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) {e e' : ι} (he : e ≠ e') :
    neighbourMatrix S π η e e' ∈ unitary (Matrix ι ι 𝔸ᶠ[E]) := by
  let j := FiniteAdeleRing.indicatorOne (K := E) S
  let v := star (η * j)
  let u : ι → 𝔸ᶠ[E] := Pi.single e 1 + Pi.single e' v
  let Q := vecMulVec u (star u)
  let a := j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)
  have hj : IsIdempotentElem j := FiniteAdeleRing.isIdempotentElem_indicatorOne S
  have hd : j * star j = 0 := by
    simp only [j, FiniteAdeleRing.star_indicatorOne, FiniteAdeleRing.indicatorOne_mul_indicatorOne,
      Set.disjoint_iff_inter_eq_empty.mp hS, FiniteAdeleRing.indicatorOne_empty]
  have hv : star v * v = 0 := by
    dsimp [v]
    rw [star_star]
    calc
      (η * j) * star (η * j) = (η * star η) * (j * star j) := by rw [star_mul]; ring
      _ = 0 := by simp [hd]
  have hu : star u ⬝ᵥ u = 1 := by
    simp [u, dotProduct_add, dotProduct_single, he, he.symm, hv]
  have hQ : Qᴴ = Q := by simp [Q, conjTranspose_vecMulVec]
  have hQQ : Q * Q = Q := by simp [Q, vecMulVec_mul_vecMulVec, hu]
  have hπ : (π : 𝔸ᶠ[E]) * ↑π⁻¹ = 1 := π.mul_inv
  have hπs : star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul', hπ, star_one]
  have hs : star a + a + star a * a = 0 := by
    dsimp [a]
    simp only [star_add, star_mul, star_sub, star_one, star_star]
    linear_combination
      ((π : 𝔸ᶠ[E]) - 1) * ((↑π⁻¹ : 𝔸ᶠ[E]) - 1) * hj.eq +
      (star (π : 𝔸ᶠ[E]) - 1) * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * hj.star.eq +
      (((π : 𝔸ᶠ[E]) - 1) * (star (π : 𝔸ᶠ[E]) - 1) +
        ((↑π⁻¹ : 𝔸ᶠ[E]) - 1) * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)) * hd + j * hπ + star j * hπs
  have hmul (b c : 𝔸ᶠ[E]) (hbc : b + c + b * c = 0) :
      (1 + b • Q) * (1 + c • Q) = 1 := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      smul_smul, mul_comm c b, hQQ]
    calc
      _ = 1 + (b + c + b * c) • Q := by simp only [add_smul]; abel
      _ = 1 := by simp [hbc]
  have hform : neighbourMatrix S π η e e' = 1 + a • Q := neighbourMatrix_def ..
  rw [hform, Unitary.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, hQ]
  exact ⟨hmul _ _ hs, hmul _ _ (by rw [add_comm a, mul_comm a]; exact hs)⟩

/-- At a selected place whose conjugate is not selected, only row `e` is modified.
For distinct marked coordinates the diagonal there becomes `π` and the entry in column `e'`
is `(π - 1) * η`. -/
theorem neighbourMatrix_apply_of_mem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S) (hw' : w.conjPlace ∉ S) :
    let u : ι → w.adicCompletion E := Pi.single e 1
    let v : ι → w.adicCompletion E := Pi.single e' (η w)
    neighbourMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w +
      (((π : 𝔸ᶠ[E]) w - 1) * u i) * (u k + v k) := by
  dsimp only
  have hw'' : w ∉ conjPlace ⁻¹' S := hw'
  simp only [neighbourMatrix_def, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, Pi.add_apply, star_add, star_mul, smul_eq_mul, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.add_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply,
    FiniteAdeleRing.one_apply, Pi.single_apply]
  split_ifs <;> simp [Function.Involutive.preimage conjPlace_conjPlace S,
    FiniteAdeleRing.indicatorOne_apply_of_mem hw,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw'']

/-- At the conjugate of a selected place outside the selected set, only column `e` is
modified. For distinct marked coordinates the diagonal there becomes the conjugate inverse
of `π`. -/
theorem neighbourMatrix_apply_of_conjMem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ S) (hw' : w.conjPlace ∈ S) :
    let u : ι → w.adicCompletion E := Pi.single e 1
    let v : ι → w.adicCompletion E := Pi.single e' (star η w)
    neighbourMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w +
      ((star (↑π⁻¹ : 𝔸ᶠ[E]) w - 1) * (u i + v i)) * u k := by
  dsimp only
  have hw'' : w ∈ conjPlace ⁻¹' S := hw'
  simp only [neighbourMatrix_def, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, Pi.add_apply, star_add, star_mul, smul_eq_mul, FiniteAdeleRing.star_indicatorOne,
    FiniteAdeleRing.add_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.mul_apply,
    FiniteAdeleRing.one_apply, Pi.single_apply]
  split_ifs <;> simp [Function.Involutive.preimage conjPlace_conjPlace S,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw,
    FiniteAdeleRing.indicatorOne_apply_of_mem hw'']

/-- Off the chosen places and their conjugates, the matrix has the identity entries. -/
theorem neighbourMatrix_apply_of_notMem {S : Set (HeightOneSpectrum (𝓞 E))}
    (π : (𝔸ᶠ[E])ˣ) (η : 𝔸ᶠ[E]) (e e' i k : ι) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ S) (hw' : w.conjPlace ∉ S) :
    neighbourMatrix S π η e e' i k w = (1 : Matrix ι ι 𝔸ᶠ[E]) i k w := by
  have hw'' : w ∉ conjPlace ⁻¹' S := hw'
  simp [neighbourMatrix_def, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, smul_eq_mul,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw,
    FiniteAdeleRing.indicatorOne_apply_of_notMem hw'']

end TauCeti.ThetaLift
