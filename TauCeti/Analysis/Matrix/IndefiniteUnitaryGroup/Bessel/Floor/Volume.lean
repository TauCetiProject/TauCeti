/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Data.Matrix.ExtendByZero
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix

/-!
# Volume of the floors and of their hyperbolic bases

On `A^{SplitIndex ϱ μ}`, the span `V_l` of the basis vectors of floor at least `l` carries the
measure `TauCeti.floorVolume A ϱ μ l`, the image of the volume of its coordinates under
extension by zero. When `volume` is a Haar measure of `A`, it is a Haar measure of `V_l`. Here
the whole middle block has floor `ϱ` (`TauCeti.splitFloor`), so `V_l` is zero for `ϱ < l`.

Over a place (`TauCeti.HermitianPlace`), when `det T` is a unit of modulus
`1`, the matrix of a hyperbolic basis `F` for `T` (`TauCeti.HyperbolicBasis`) preserves volume,
and so `F.floorBasis ϱ b` carries the volume of its coordinates to `floorVolume A ϱ μ b`.

## Main definitions

* `TauCeti.floorVolume`: the volume of the span `V_l` of the basis vectors of floor at
  least `l`, as a measure on `A^{SplitIndex ϱ μ}`.

## Main results

* `TauCeti.map_extend_zero_eq_floorVolume`: extension by zero along an enumeration of
  the basis indices of `V_l` carries the volume to `floorVolume`.
* `TauCeti.floorVolume_zero`, `TauCeti.floorVolume_top`, `TauCeti.floorVolume_of_lt`,
  `TauCeti.ae_floorVolume`: the cases `l = 0`, `l = ϱ` and `ϱ < l`, and that `floorVolume` is
  carried by `V_l`.
* `TauCeti.HyperbolicBasis.measurePreserving_mulVec`: `F` preserves the volume.
* `TauCeti.HermitianPlace.map_mulVec_floorVolume`: a matrix that maps `V_l` to itself preserves its
  volume, if its block on `V_l` has determinant of modulus `1`.
* `TauCeti.HyperbolicBasis.map_floorBasis_volume`: `F.floorBasis ϱ b` carries the volume to the
  volume of `V_b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declarations
`New.Floors.FloorGroups.floorVolume`, `New.Floors.measurePreserving_inclMatrix`,
`New.Floors.map_inclMatrix_eq_floorVolume`,
`New.Floors.HyperbolicBasis.measurePreserving_mulVec` and
`New.Floors.HyperbolicBasis.map_floorBasis_volume`. grh-lean's `inclMatrix A f` is
`(1 : Matrix _ _ A).submatrix id f`, here `Function.extend f · 0`, and the
field `modulus_det` of grh-lean's hyperbolic bases is replaced by hypotheses on
`det T` phrased with `MeasureTheory.distribHaarChar`.

`TauCeti.HermitianPlace.map_mulVec_floorVolume` follows the steps about the Haar measure of `V_l`
in `grh/src/New/Spanning/Frames/Levels.lean`, declaration
`New.Floors.PlaceData.measurePreserving_mulVec_orbitPoint`, stated here for matrices.

`TauCeti.floorVolume_top` is adapted from `New.Floors.map_inclMatrix_middle_eq_floorVolume` in
`src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` of leanprover-community/riemann-hypothesis at
commit bc0e48a9c6 (Apache 2.0, descended from grh-lean).
-/

public section

open MeasureTheory Matrix Function

namespace TauCeti

/-! ### The volume of `V_l` -/

section FloorVolume

variable {A : Type*} [Zero A] [MeasureSpace A] {ϱ : ℕ} {μ : Type*} [Fintype μ]

variable (A ϱ μ) in
/-- The volume of the span `V_l` of the basis vectors of floor at least `l`, as a measure on all
vectors: the image of the product volume on these coordinates under extension by zero. When
`volume` is a Haar measure of `A`, this is a Haar measure of `V_l`. The floors are those of
`TauCeti.splitFloor`, so `V_l` is zero for `ϱ < l`. -/
noncomputable def floorVolume (l : ℕ) : Measure (SplitIndex ϱ μ → A) :=
  volume.map fun v : {i : SplitIndex ϱ μ // l ≤ splitFloor i} → A ↦ extend Subtype.val v 0

/-- The measure `floorVolume A ϱ μ l` as an image measure. -/
theorem floorVolume_def (l : ℕ) : floorVolume A ϱ μ l =
    volume.map fun v : {i : SplitIndex ϱ μ // l ≤ splitFloor i} → A ↦ extend Subtype.val v 0 :=
  (rfl)

/-- If `f` enumerates the basis indices of `V_l` without repetition, then extension by zero along
`f` carries the volume to the volume of `V_l`. -/
theorem map_extend_zero_eq_floorVolume {n : Type*} [Fintype n] {l : ℕ}
    (f : n → SplitIndex ϱ μ) (hf : Injective f)
    (hf_range : ∀ i, i ∈ Set.range f ↔ l ≤ splitFloor i) :
    volume.map (fun v : n → A ↦ extend f v 0) = floorVolume A ϱ μ l := by
  -- `f` factors through a bijection `e` onto the indices of `V_l`
  let e : n ≃ {i : SplitIndex ϱ μ // l ≤ splitFloor i} :=
    (Equiv.ofInjective f hf).trans (.subtypeEquivRight hf_range)
  have h_comp : MeasurePreserving (fun x : n → A ↦ x ∘ e.symm) :=
    measurePreserving_pi_comp_equiv (fun _ ↦ volume) e.symm
  have h_eq : (fun v : n → A ↦ extend f v 0) =
      (fun v : {i : SplitIndex ϱ μ // l ≤ splitFloor i} → A ↦ extend Subtype.val v 0) ∘
        fun x ↦ x ∘ e.symm := by
    ext v i
    by_cases hi : l ≤ splitFloor i
    · obtain ⟨j, rfl⟩ := (hf_range i).2 hi
      have hj : e.symm ⟨f j, hi⟩ = j := e.symm_apply_eq.2 (Subtype.ext (by simp [e]))
      simp [hf.extend_apply, extend_val_apply (p := (l ≤ splitFloor ·)) hi, hj]
    · rw [extend_apply' _ _ _ (mt (hf_range i).1 hi), Function.comp_apply,
        extend_val_apply' (p := (l ≤ splitFloor ·)) hi]
  rw [h_eq, floorVolume, ← Measure.map_map (TauCeti.MeasureTheory.measurable_extend _ _)
    h_comp.measurable, h_comp.map_eq]

/-- The volume of `V_0` is the volume of the whole space, since every basis vector has floor at
least `0`. -/
@[simp]
theorem floorVolume_zero : floorVolume A ϱ μ 0 = volume := by
  rw [← map_extend_zero_eq_floorVolume id injective_id (by simp)]
  simp [← Function.id_def]

/-- The volume of `V_ϱ`, the span of the middle block, is the image of the volume of `A ^ μ` under
extension by zero on the hyperbolic pairs. -/
theorem floorVolume_top : floorVolume A ϱ μ ϱ =
    volume.map fun v : μ → A ↦ (Sum.elim 0 (Sum.elim v 0) : SplitIndex ϱ μ → A) := by
  have h_inj : Injective fun i : μ ↦ (.inr (.inl i) : SplitIndex ϱ μ) :=
    Sum.inr_injective.comp Sum.inl_injective
  rw [← map_extend_zero_eq_floorVolume _ h_inj (by rintro (a | i | a) <;> simp)]
  congr 1 with v i
  rcases i with a | i | a
  · simp [extend_apply']
  · simp [h_inj.extend_apply]
  · simp [extend_apply']

/-- For `ϱ < l` the volume of `V_l` is the unit mass at `0`, since no basis vector has floor
above `ϱ`. -/
theorem floorVolume_of_lt {l : ℕ} (h : ϱ < l) : floorVolume A ϱ μ l = .dirac 0 := by
  have hl (i : SplitIndex ϱ μ) : ¬ l ≤ splitFloor i := by
    rcases i with a | i | a <;> simp <;> omega
  rw [← map_extend_zero_eq_floorVolume (n := Empty) Empty.elim (fun x ↦ x.elim) (by simpa using hl),
    volume_pi, Measure.pi_of_empty _ Empty.elim,
    Measure.map_dirac' (TauCeti.MeasureTheory.measurable_extend _ _)]
  congr 1
  ext i
  exact extend_apply' _ _ _ (by simp)

/-- `floorVolume A ϱ μ l` is carried by `V_l`: the coordinates of floor below `l` vanish. -/
theorem ae_floorVolume [MeasurableSingletonClass A] (l : ℕ) :
    ∀ᵐ y ∂floorVolume A ϱ μ l, ∀ i, splitFloor i < l → y i = 0 := by
  rw [floorVolume, ae_map_iff (TauCeti.MeasureTheory.measurable_extend _ _).aemeasurable]
  · exact .of_forall fun v i hi ↦ extend_val_apply' (p := (l ≤ splitFloor ·)) hi.not_ge
  · simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurable_pi_apply i (measurableSet_singleton 0)

end FloorVolume

namespace HyperbolicBasis

variable {A : Type*} [CommRing A] [StarRing A] {μ ι : Type*} [Fintype μ]
  [DecidableEq μ] [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m ϱ : ℕ}
  (F : HyperbolicBasis T ι m) (b : ℕ)

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A]
  [SecondCountableTopology A] [BorelSpace A] [ContinuousStar A]
  {u : Aˣ}

/-- Multiplication by the matrix of a hyperbolic basis `F` for `T` preserves the volume of
coordinate vectors, when `det T` is a unit `u` of modulus `distribHaarChar A u = 1`. -/
theorem measurePreserving_mulVec (P : HermitianPlace A) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) :
    MeasurePreserving (F.basisMatrix *ᵥ ·) := by
  -- Reindex the columns by `e` to get a square matrix `M`. Its Gram matrix has square one.
  have := P.sigmaFinite_volume
  let e : μ ≃ SplitIndex 1 (SplitIndex m ι) := Fintype.equivOfCardEq F.card_eq
  let M : Matrix μ μ A := F.basisMatrix.submatrix id e
  have h_gram : Mᴴ * T * M = (splitGram 1 (splitGram m (1 : Matrix ι ι A))).submatrix e e := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, F.gram_eq]
  have h_sq : (Mᴴ * T * M) * (Mᴴ * T * M) = 1 := by
    rw [h_gram, submatrix_mul_equiv, splitGram_mul_splitGram, splitGram_mul_splitGram]
    simp [fromBlocks_one, submatrix_one_equiv]
  have h_det : star M.det * u * M.det * (star M.det * u * M.det) = 1 := by
    simpa [det_mul, det_conjTranspose, hu] using congrArg det h_sq
  have h_unit : IsUnit M.det :=
    IsUnit.of_mul_eq_one (star M.det * u * (star M.det * u * M.det)) (by linear_combination h_det)
  -- Taking moduli, `distribHaarChar A M.det ^ 4 = 1`.
  have h_md : distribHaarChar A h_unit.unit = 1 := by
    have h_one : (star h_unit.unit * u * h_unit.unit) ^ 2 = 1 := by
      ext
      simpa [sq] using h_det
    have h4 : (distribHaarChar A h_unit.unit * distribHaarChar A h_unit.unit) ^ 2 = 1 := by
      simpa [distribHaarChar_star, h_mod] using congrArg (distribHaarChar A) h_one
    exact (pow_eq_one_iff_of_nonneg zero_le four_ne_zero).1 (by rw [← h4]; ring)
  have h_vol : (volume : Measure (μ → A)).map M.mulVec = volume := by
    rw [P.map_mulVec_volume M h_unit.unit rfl, h_md, inv_one, one_smul]
  have h_eq : (F.basisMatrix *ᵥ ·) = M.mulVec ∘ fun x ↦ x ∘ e := by
    ext x i
    simp [M, submatrix_mulVec_equiv, comp_def]
  rw [h_eq]
  exact MeasurePreserving.comp ⟨by fun_prop, h_vol⟩
    (measurePreserving_pi_comp_equiv (fun _ ↦ volume) e)

/-- If `b ≤ ϱ` and `det T` is a unit of modulus `1`, the matrix `F.floorBasis ϱ b`
carries the volume of its coordinates to the volume of `V_b`. -/
theorem map_floorBasis_volume (P : HermitianPlace A) (hb : b ≤ ϱ) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) :
    volume.map (F.floorBasis ϱ b *ᵥ ·) = floorVolume A ϱ μ b := by
  have := P.sigmaFinite_volume
  let I := (1 : Matrix (SplitIndex ϱ μ) _ A).submatrix id (floorIncl μ ϱ b)
  have h_incl : volume.map (I *ᵥ ·) = floorVolume A ϱ μ b := by
    simp only [I, ← mulVec_extend_zero (floorIncl_injective b), one_mulVec]
    refine map_extend_zero_eq_floorVolume _ (floorIncl_injective b) ?_
    rintro (a | i | a) <;> simp [Subtype.exists, hb]
  -- the block matrix `B` applies `F` to the coordinates of the middle block and fixes the others
  let B := fromBlocks F.basisMatrix 0 0
    (1 : Matrix (FloorIndex ϱ b ⊕ FloorIndex ϱ b) (FloorIndex ϱ b ⊕ FloorIndex ϱ b) A)
  have h_block : MeasurePreserving (B *ᵥ ·) :=
    measurePreserving_fromBlocks_mulVec volume (F.measurePreserving_mulVec P hu h_mod)
      (by simpa only [one_mulVec] using .id _)
  have h_eq : (F.floorBasis ϱ b *ᵥ ·) =
      (I *ᵥ ·) ∘ (B *ᵥ ·) ∘ fun x ↦ x ∘ (floorOrder ι m ϱ b).symm := by
    ext x i
    simp [I, B, floorBasis_def, submatrix_mulVec_equiv, ← mulVec_mulVec]
  rw [h_eq, ← h_incl]
  exact (MeasurePreserving.comp ⟨(continuous_const.matrix_mulVec continuous_id).measurable, rfl⟩
    (h_block.comp (measurePreserving_pi_comp_equiv (fun _ ↦ volume) _))).map_eq

end HyperbolicBasis

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] [ContinuousStar A] [SecondCountableTopology A]
  [BorelSpace A] (P : HermitianPlace A) {μ : Type*} [Fintype μ] [DecidableEq μ] {ϱ : ℕ}

include P in
/-- Let the matrix `M` map the span `V_l` of the basis vectors of floor at least `l` to itself. If
the block of `M` on `V_l` has determinant a unit of modulus `1`, then `M` preserves the Haar measure
of `V_l`. -/
theorem map_mulVec_floorVolume {M : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A}
    {l : ℕ} (hM : ∀ i j, ¬ l ≤ splitFloor i → l ≤ splitFloor j → M i j = 0) {u : Aˣ}
    (hu : (M.toBlock (l ≤ splitFloor ·) (l ≤ splitFloor ·)).det = u)
    (h_mod : distribHaarChar A u = 1) :
    (floorVolume A ϱ μ l).map (M *ᵥ ·) = floorVolume A ϱ μ l := by
  have := P.sigmaFinite_volume
  set B := M.toBlock (l ≤ splitFloor ·) (l ≤ splitFloor ·)
  set E : ({i : SplitIndex ϱ μ // l ≤ splitFloor i} → A) → SplitIndex ϱ μ → A :=
    fun v ↦ extend Subtype.val v 0 with hE_def
  have hB : Measurable (B *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
  have hE : Measurable E := TauCeti.MeasureTheory.measurable_extend _ _
  have hM_meas : Measurable (M *ᵥ ·) := (continuous_const.matrix_mulVec continuous_id).measurable
  -- extension by zero intertwines `M` and its block
  have h_comm : (M *ᵥ ·) ∘ E = E ∘ (B *ᵥ ·) :=
    funext fun v ↦ mulVec_extend_val_zero_of_apply_eq_zero hM v
  have h_vol : (volume : Measure ({i : SplitIndex ϱ μ // l ≤ splitFloor i} → A)).map (B *ᵥ ·) =
      volume := by rw [P.map_mulVec_volume B u hu, h_mod, inv_one, one_smul]
  rw [floorVolume_def, ← hE_def, Measure.map_map hM_meas hE, h_comm, ← Measure.map_map hE hB,
    h_vol]

end HermitianPlace

end TauCeti
