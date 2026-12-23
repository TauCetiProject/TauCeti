/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge
public import TauCeti.MeasureTheory.Constructions.Pi.SolvedMeasure
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Plancherel
import TauCeti.MeasureTheory.Measure.HermitianPlace.Fourier.Kernel
import TauCeti.MeasureTheory.Measure.HermitianPlace.SolvedQuadric

/-!
# Volumes on the floors of a gauge

Let `F` be a place datum with a gauge `Γ` of loss `Λ`. The middle space of the split form has, for
every floor `b`, a basis of size `1` (`TauCeti.HyperbolicBasis.floorBasis`) that contains the
orthonormal vectors of the hyperbolic basis of `F`. A measure `ρ` on the vectors is **solved on
floor `b`** if in these coordinates it can be solved for any block of `p` orthonormal coordinates,
`p = hyperbolicBlockRank m`, by kernels whose measures give mass at most `Λ^{p (j + 1)}` to the
vectors of size `j`. The volume of the vectors orthogonal to the first `b` pairs and the measures of
the quadrics on floor `b` are solved. For a solved measure the integral of a function of the
products with the free vectors is at most a power of `Λ` times its integral over the coordinates of
the free vectors, and the Fourier transform is bounded in `L²`.

## Main definitions

* `TauCeti.PlaceData.Gauge.IsSolvedOnFloor`: a measure that is solved on floor `b`.

## Main results

* `TauCeti.PlaceData.Gauge.floorBasis_mem_matsOfSize`,
  `TauCeti.PlaceData.Gauge.mem_vecsOfSize_of_floorBasis_mulVec`: the basis of floor `b` has size
  `1`, and the coordinates of a vector of size `j` have size `j + 4`.
* `TauCeti.PlaceData.Gauge.isSolvedOnFloor_floorVolume`,
  `TauCeti.PlaceData.Gauge.isSolvedOnFloor_floorQuadricMeasure`: the volume and the measures of the
  quadrics of a floor are solved.
* `TauCeti.PlaceData.Gauge.IsSolvedOnFloor.setLIntegral_le`: integrals of functions of the
  products with the free vectors.
* `TauCeti.PlaceData.Gauge.IsSolvedOnFloor.fourierSqNormLe`: the bound of the Fourier transform
  between two solved measures.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), files
`src/New/Spanning/Frames/QuadricVolumes.lean` (`New.Floors.mem_vecsOfSize_of_floorBasis_mulVec`,
`New.Floors.exists_blocks`, `New.Floors.exists_isSolvedIn`, `New.Floors.volume_pow_mul_le`,
`New.Floors.setLIntegral_map_floorBasis_le`, `New.Floors.setLIntegral_orthonormalPart_le`) and
`src/New/Spanning/Frames/QuadricPlancherel.lean`
(`New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`).
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {b i j : ℕ}

/-- The index of the orthonormal basis vector `i` in the basis of floor `b`. -/
local notation "core" b => (fun i ↦ Sum.inr (Sum.inl (Sum.inr (Sum.inl i))) :
  ι → SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m))

omit [Fintype ι] [DecidableEq ι] in
private theorem core_injective : Function.Injective (core b) := fun i i' h ↦ by simpa using h

namespace Gauge

/-- The vectors of size `j` are the product of the sets of numbers of size `j`. -/
theorem vecsOfSize_eq_pi {n : Type*} (j : ℕ) :
    (Γ.vecsOfSize j : Set (n → A)) = Set.univ.pi fun _ ↦ Γ.ofSize j := by
  ext v
  simp [Γ.mem_vecsOfSize]

/-- The vectors of size `j` form a measurable set. -/
theorem measurableSet_vecsOfSize [T2Space A] [SecondCountableTopology A] [BorelSpace A]
    {n : Type*} [Finite n] (j : ℕ) : MeasurableSet (Γ.vecsOfSize j : Set (n → A)) :=
  (Γ.isCompact_vecsOfSize j).isClosed.measurableSet

/-- The basis of floor `b` has size `1`. -/
theorem floorBasis_mem_matsOfSize (b : ℕ) : F.floorBasis ϱ b ∈ Γ.matsOfSize 1 := by
  have h_mid (k) : F.middleVector (ϱ := ϱ) k ∈ Γ.vecsOfSize 1 := by
    refine Γ.mem_vecsOfSize.2 ?_
    rintro (a | i | a)
    · simp
    · simpa using Γ.mem_matsOfSize.1 Γ.basisMatrix_mem_matsOfSize i k
    · simp
  refine Γ.mem_matsOfSize_of_col fun k ↦ ?_
  rw [HyperbolicBasis.col_floorBasis]
  rcases HyperbolicBasis.floorOrder ι m ϱ b k with k | a
  · exact h_mid k
  · exact Γ.single_one_mem_vecsOfSize 1 _

/-- If the vector with coordinates `x` in the basis of floor `b` has size `j`, then `x` has size
`j + 4`. -/
theorem mem_vecsOfSize_of_floorBasis_mulVec
    {x : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A}
    (h : F.floorBasis ϱ b *ᵥ x ∈ Γ.vecsOfSize j) : x ∈ Γ.vecsOfSize (j + 4) := by
  have h_pair := Γ.mulVec_mem_vecsOfSize (Γ.mul_mem_matsOfSize
    (Γ.conjTranspose_mem_matsOfSize_iff.2 (Γ.floorBasis_mem_matsOfSize b))
    Γ.gram_mem_matsOfSize) h
  rw [mulVec_mulVec, F.gram_floorBasis, show 1 + 1 + 1 + j + 1 = j + 4 by ring] at h_pair
  replace h_pair := Γ.mem_vecsOfSize.1 h_pair
  refine Γ.mem_vecsOfSize.2 ?_
  rintro (i | (i | i | i) | i)
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, Subsingleton.elim i 0]
      using h_pair (.inr (.inr i))
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using h_pair (.inr (.inl (.inr (.inr i))))
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using h_pair (.inr (.inl (.inr (.inl i))))
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      using h_pair (.inr (.inl (.inl i)))
  · simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, Subsingleton.elim i 0]
      using h_pair (.inl i)

include Γ in
/-- There are two disjoint blocks of `p = hyperbolicBlockRank m` orthonormal vectors that contain no
free vector. -/
theorem exists_injective_blocks :
    ∃ blk₁ blk₂ : Fin (hyperbolicBlockRank m) → ι,
      Function.Injective (Sum.elim (freeIndexEmbedding ι m) (Sum.elim blk₁ blk₂)) := by
  classical
  have h_room := Γ.two_mul_hyperbolicBlockRank_le
  have h_inj := (freeIndexEmbedding ι m).injective
  have h_card : Fintype.card (Fin (hyperbolicBlockRank m) ⊕ Fin (hyperbolicBlockRank m)) ≤
      Fintype.card {i // i ∉ Set.range (freeIndexEmbedding ι m)} := by
    have := Set.card_range_of_injective h_inj
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    simp only [Set.coe_eq_subtype] at this
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h_card
  refine ⟨fun i ↦ (e (.inl i)).val, fun i ↦ (e (.inr i)).val, ?_⟩
  convert h_inj.sumElim (Subtype.val_injective.comp e.injective)
    (fun k s h ↦ (e s).property ⟨k, h⟩) using 2
  ext (i | i) <;> simp

/-- A measure `ρ` on the vectors is **solved on floor `b`** if it is the image, under the basis of
floor `b`, of a measure on the coordinates that for each block of `p = hyperbolicBlockRank m`
distinct orthonormal coordinates disintegrates over the other coordinates into measures giving mass
at most `Λ^{p (j + 1)}` to the vectors of size `j`. -/
def IsSolvedOnFloor (b : ℕ) (ρ : Measure (BesselIndex ϱ κ → A)) : Prop :=
  ∃ ρ₀ : Measure (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A),
    ρ = ρ₀.map (F.floorBasis ϱ b *ᵥ ·) ∧
      ∀ blk : Fin (hyperbolicBlockRank m) → ι, Function.Injective blk → ∀ j : ℕ,
        IsSolvedIn ((core b) ∘ blk) ρ₀ (Γ.ofSize j)
          ((Γ.loss : ℝ≥0∞) ^ (hyperbolicBlockRank m * (j + 1)))

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The volume of the vectors orthogonal to the first `b ≤ ϱ` hyperbolic pairs is solved. -/
theorem isSolvedOnFloor_floorVolume (hb : b ≤ ϱ) :
    Γ.IsSolvedOnFloor b (floorVolume A ϱ (κ ⊕ Unit) b) := by
  have := P.sigmaFinite_volume
  obtain ⟨u, hu, h_mod⟩ := F.exists_det_eq
  refine ⟨volume, (F.map_floorBasis_volume b P hb hu h_mod).symm, fun blk h_inj j ↦ ?_⟩
  refine isSolvedIn_volume (core_injective.comp h_inj) ?_
  grw [Γ.volume_ofSize_le, ← pow_mul, Fintype.card_fin, mul_comm]

/-- The measure of the quadric `h(v, v) = β` on floor `b` is solved: one block of orthonormal
coordinates absorbs the equation, by the kernel of the gauge. -/
theorem isSolvedOnFloor_floorQuadricMeasure (b : ℕ) (β : skewAdjoint A) :
    Γ.IsSolvedOnFloor b (F.floorQuadricMeasure P ϱ b β) := by
  obtain ⟨l, hl_finite, hl, h_mass⟩ := Γ.exists_blockKernel
  refine ⟨_, F.floorQuadricMeasure_def P ϱ b β, fun blk h_inj j ↦ ?_⟩
  refine P.isSolvedIn_quadricMeasure (l := l)
    (blk := fun i ↦ (.inr (.inl (blk i)) : FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m))
    (fun f hf ↦ by simpa using hl.lintegral_eq f hf)
    (fun β ↦ by simpa [vecsOfSize_eq_pi] using h_mass β j)
    (isHermitian_hyperbolicGram isHermitian_one) (fun i i' h ↦ h_inj (by simpa using h)) ?_ β
  rintro i (k | k | k) <;> simp [Matrix.one_apply]

omit [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- The volume of the numbers of size `j`, to the number of coordinates that are neither free nor in
a given block, times the mass `Λ^{p (j + 1)}` of the block, is at most
`Λ^{99 (ϱ + 1) (j + 2)}`. -/
theorem volume_ofSize_pow_mul_le (b j : ℕ) :
    volume (Γ.ofSize j) ^
        (Fintype.card (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) -
          Fintype.card (FreeIndex ι m) - Fintype.card (Fin (hyperbolicBlockRank m))) *
      (Γ.loss : ℝ≥0∞) ^ (hyperbolicBlockRank m * (j + 1)) ≤
        (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 2)) := by
  have h_floor : Fintype.card (FloorIndex ϱ b) ≤ ϱ := by
    simpa using Fintype.card_subtype_le fun a : Fin ϱ ↦ b ≤ (a : ℕ)
  have h_card : Fintype.card (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) -
      Fintype.card (FreeIndex ι m) - Fintype.card (Fin (hyperbolicBlockRank m)) +
        hyperbolicBlockRank m ≤ 99 * (ϱ + 1) := by
    have h_le := Γ.pairs_le
    have h_two := Γ.two_mul_hyperbolicBlockRank_le
    simp only [Fintype.card_sum, Fintype.card_fin, hyperbolicBlockRank_eq] at h_two ⊢
    omega
  set d := Fintype.card (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m)) -
    Fintype.card (FreeIndex ι m) - Fintype.card (Fin (hyperbolicBlockRank m))
  have h_one : (1 : ℝ≥0∞) ≤ Γ.loss := by exact_mod_cast Γ.one_le_loss
  calc _ ≤ ((Γ.loss : ℝ≥0∞) ^ (j + 1)) ^ d *
        (Γ.loss : ℝ≥0∞) ^ (hyperbolicBlockRank m * (j + 1)) := by
        grw [Γ.volume_ofSize_le]
    _ = (Γ.loss : ℝ≥0∞) ^ ((d + hyperbolicBlockRank m) * (j + 1)) := by ring
    _ ≤ _ := pow_le_pow_right₀ h_one (Nat.mul_le_mul h_card (by omega))

omit [ContinuousStar A] in
/-- The integral over the vectors of size `j` against the image of `ρ` under the basis of floor `b`
is at most the integral over the coordinates of size `j + 4` against `ρ`. -/
theorem setLIntegral_map_floorBasis_le
    {ρ : Measure (SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A)}
    (Φ : (BesselIndex ϱ κ → A) → ℝ≥0∞) :
    ∫⁻ v in Γ.vecsOfSize j, Φ v ∂ρ.map (F.floorBasis ϱ b *ᵥ ·) ≤
      ∫⁻ x in Γ.vecsOfSize (j + 4), Φ (F.floorBasis ϱ b *ᵥ x) ∂ρ := by
  have hB : Measurable (F.floorBasis ϱ b *ᵥ ·) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  rw [Measure.restrict_map hB (Γ.measurableSet_vecsOfSize j)]
  exact (lintegral_map_le _ hB.aemeasurable).trans
    (lintegral_mono_set fun x hx ↦ Γ.mem_vecsOfSize_of_floorBasis_mulVec hx)

omit Γ [ContinuousStar A] [PolishSpace A] [BorelSpace A] in
/-- The products of the free vectors with a vector are its coordinates at the free vectors in the
basis of floor `b`. -/
theorem conjTranspose_freeVectors_mulVec_floorBasis_mulVec
    (x : SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) → A) :
    (F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ F.floorBasis ϱ b *ᵥ x =
      x ∘ (core b) ∘ freeIndexEmbedding ι m := by
  have h_cols : F.freeVectors ϱ =
      (F.floorBasis ϱ b).submatrix id ((core b) ∘ freeIndexEmbedding ι m) := by
    ext i k
    exact (congrFun ((F.col_freeVectors ϱ k).trans
      (F.col_floorBasis_core b (freeIndexEmbedding ι m k)).symm) i)
  have h := congrArg (· *ᵥ x) (F.gram_floorBasis (ϱ := ϱ) (b := b))
  simp only [← mulVec_mulVec] at h
  funext k
  have hk := congrFun h (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m k)))))
  rw [h_cols]
  refine Eq.trans ?_ (hk.trans ?_)
  · rfl
  · simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

variable {Γ} in
/-- **Integrals of functions of the free products.** Let `ρ` be solved on floor `b`. The integral
over the vectors `y` of size `j` of a function `φ` of the products of the free vectors with `y` is
at most `Λ^{99 (ϱ + 1) (j + 6)}` times the integral of `φ` over the vectors of size `j + 4`. -/
theorem IsSolvedOnFloor.setLIntegral_le {ρ : Measure (BesselIndex ϱ κ → A)}
    (hρ : Γ.IsSolvedOnFloor b ρ) {φ : (FreeIndex ι m → A) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y in Γ.vecsOfSize j, φ ((F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ y) ∂ρ ≤
      (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 6)) * ∫⁻ w in Γ.vecsOfSize (j + 4), φ w := by
  have := P.sigmaFinite_volume
  obtain ⟨ρ₀, rfl, h_solved⟩ := hρ
  obtain ⟨blk₁, blk₂, h_inj⟩ := Γ.exists_injective_blocks
  have h_blk : Function.Injective blk₂ := h_inj.comp (Sum.inr_injective.comp Sum.inr_injective)
  have h_disj : Function.Injective
      (Sum.elim ((core b) ∘ freeIndexEmbedding ι m) ((core b) ∘ blk₂)) := by
    rw [← Sum.comp_elim]
    refine core_injective.comp ?_
    have := h_inj.comp (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
    simpa only [Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inr] using this
  refine (Γ.setLIntegral_map_floorBasis_le _).trans ?_
  simp only [conjTranspose_freeVectors_mulVec_floorBasis_mulVec, vecsOfSize_eq_pi]
  refine ((h_solved blk₂ h_blk (j + 4)).setLIntegral_le
    (Γ.isCompact_ofSize _).isClosed.measurableSet h_disj hφ).trans ?_
  gcongr
  exact Γ.volume_ofSize_pow_mul_le b (j + 4)

variable {Γ} in
/-- **The Fourier transform between solved measures.** Let `ρ` and `ρ'` be solved on floor `b` and
let `ξ` be a unit. For square integrable `φ` supported on the vectors of size `j`, the transform
`v ↦ ∫ y, ψ(ξ h(v, y)) φ(y) ∂ρ` has squared norm on the vectors of size `i`, for `ρ'`, at most the
stated constant times that of `φ` for `ρ`: each free vector contributes the Plancherel constant
divided by the modulus of `ξ`, and the other coordinates contribute powers of the loss. -/
theorem IsSolvedOnFloor.fourierSqNormLe {ρ ρ' : Measure (BesselIndex ϱ κ → A)}
    (hρ : Γ.IsSolvedOnFloor b ρ) (hρ' : Γ.IsSolvedOnFloor b ρ') (ξ : Aˣ) :
    P.FourierSqNormLe (splitGram ϱ T) ξ ρ ρ' (Γ.vecsOfSize j) (Γ.vecsOfSize i)
      ((Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (i + 6)) * (Γ.loss : ℝ≥0∞) ^ (99 * (ϱ + 1) * (j + 6)) *
        (P.plancherelConst / distribHaarChar A ξ) ^ Fintype.card (FreeIndex ι m)) := by
  have := P.isAddHaarMeasure_volume
  obtain ⟨ρ₀, rfl, h⟩ := hρ
  obtain ⟨ρ₀', rfl, h'⟩ := hρ'
  obtain ⟨blk₁, blk₂, h_inj⟩ := Γ.exists_injective_blocks
  have h_inj₁ : Function.Injective blk₁ := h_inj.comp (Sum.inr_injective.comp Sum.inl_injective)
  have h_inj₂ : Function.Injective blk₂ := h_inj.comp (Sum.inr_injective.comp Sum.inr_injective)
  refine HermitianPlace.FourierSqNormLe.map (P := P) (Γ.measurableSet_vecsOfSize i) ?_
  rw [F.gram_floorBasis]
  -- instance search exceeds its size limit without this shortcut
  let _ : DecidableEq (FloorPairs ϱ b m) := inferInstance
  have key := (h blk₂ h_inj₂ (j + 4)).fourierSqNormLe (P := P)
    (κ := SplitIndex 1 (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m))
    (inner := (core b) ∘ freeIndexEmbedding ι m)
    (h' blk₁ h_inj₁ (i + 4)) (Γ.isCompact_ofSize _).isClosed.measurableSet
    (by simpa only [Sum.comp_elim] using core_injective.comp h_inj)
    (J := splitGram 1 (hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A))) ?_ ξ
  · refine HermitianPlace.FourierSqNormLe.mono P key (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · exact Γ.vecsOfSize_eq_pi (j + 4) ▸ Γ.mem_vecsOfSize_of_floorBasis_mulVec hx
    · exact Γ.vecsOfSize_eq_pi (i + 4) ▸ Γ.mem_vecsOfSize_of_floorBasis_mulVec hx
    · gcongr
      · exact Γ.volume_ofSize_pow_mul_le b (i + 4)
      · exact Γ.volume_ofSize_pow_mul_le b (j + 4)
  · rintro (k | k) <;> ext (l | (l | l | l) | l) <;> simp [Matrix.one_apply]

end Gauge

end PlaceData

end TauCeti
