/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.FiberMeasure
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Floor quadric measures below fiber measures

Let `h = splitGram ϱ T` be the split form on `A^{SplitIndex ϱ μ}`, with the basis vectors `e_a`,
the middle block and `e*_a`, and let `V_b` be the span of the basis vectors of floor at least `b`.
For `b ≤ ϱ` the pairings `h(e_i, y)` with the basis vectors of floor below `b` are the coordinates
of `y` at the opposite indices, so they cut out `V_b`: the Haar measure `floorVolume A ϱ μ b` of
`V_b` is below the fiber measure of these pairings over `0`
(`TauCeti.isLeFiberMeasure_floorVolume`). At `ℂ` the quadric measures of floor `b`
(`TauCeti.HyperbolicBasis.floorQuadricMeasure`) disintegrate this Haar measure along `h` when
`det T` has modulus `1`, so half of the quadric measure of floor `b` at the skew element of a real
level `s` is below the fiber measure of `y ↦ ((h(e_i, y))_{floor(i) < b}, Re h(y, y))` over
`(0, s)` (`TauCeti.HyperbolicBasis.isLeFiberMeasure_floorQuadricMeasure`). For the frame vector
`f_b` (`e_b` for `b < ϱ`, `z` for `b = ϱ`), this is the bound over the value at `f_b`, at the level
`h(f_b, f_b)` (`TauCeti.HyperbolicBasis.isLeFiberMeasure_frameVector`). These are lower bounds
for the fiber measures of the maps recording the products of a vector with the lower basis
vectors and its norm.

## Main results

* `TauCeti.isLeFiberMeasure_floorVolume`: the Haar measure of `V_b` is below the fiber measure of
  the pairings with the basis vectors of floor below `b`, over `0`.
* `TauCeti.HyperbolicBasis.isLeFiberMeasure_floorQuadricMeasure`: at `ℂ`, half of the quadric
  measure of floor `b` at a real level `s` is below the fiber measure over `(0, s)`.
* `TauCeti.HyperbolicBasis.isLeFiberMeasure_frameVector`: at `ℂ`, half of the quadric measure of
  floor `b` at the level `h(f_b, f_b)` is below the fiber measure over the value at `f_b`.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6 (fiber measures).
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean`, declaration
  `New.Floors.leFibreMeasure_frameVector`, whose statement is followed here.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

section Coordinates

variable {A : Type*} [NonAssocSemiring A] {ϱ : ℕ} {μ : Type*} [Fintype μ]

/-- For `b ≤ ϱ`, the pairing `h(e_i, y)` of `y` with a basis vector of floor below `b` is the
coordinate of `y` at the opposite index. -/
private lemma splitGram_mulVec_apply_of_splitFloor_lt (T : Matrix μ μ A) {b : ℕ} (hb : b ≤ ϱ)
    {i : SplitIndex ϱ μ} (hi : splitFloor i < b) (y : SplitIndex ϱ μ → A) :
    (splitGram ϱ T *ᵥ y) i = y (oppositeSplitIndex i) := by
  rcases i with a | j | a
  · simp
  · simp only [splitFloor_middle] at hi; omega
  · simp

variable [TopologicalSpace A] [IsTopologicalSemiring A] [SecondCountableTopology A]
  [MeasureSpace A] [BorelSpace A] [SigmaFinite (volume : Measure A)]
  [IsLocallyFiniteMeasure (volume : Measure A)] [(volume : Measure A).IsOpenPosMeasure]

/-- For `b ≤ ϱ`, the Haar measure `floorVolume A ϱ μ b` of `V_b` is below the fiber measure of the
map recording the pairings `h(e_i, y)` with the basis vectors of floor below `b`, over `0`. -/
theorem isLeFiberMeasure_floorVolume (T : Matrix μ μ A) {b : ℕ} (hb : b ≤ ϱ) :
    IsLeFiberMeasure (volume : Measure (SplitIndex ϱ μ → A)) volume
      (fun (y : SplitIndex ϱ μ → A) (i : {i : SplitIndex ϱ μ // splitFloor i < b}) ↦
        (splitGram ϱ T *ᵥ y) i.val)
      0 (floorVolume A ϱ μ b) := by
  classical
  let p : SplitIndex ϱ μ → Prop := fun i ↦ splitFloor i < b
  -- the opposite index preserves the floors below `b`
  let σ : {i // p i} ≃ {i // p i} :=
    (oppositeSplitIndex_involutive.toPerm _).subtypeEquiv fun i ↦ by
      simp [p, splitFloor_oppositeSplitIndex]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SplitIndex ϱ μ ↦ A) p
  let φ : ({i // p i} → A) × ({i // ¬p i} → A) → SplitIndex ϱ μ → A :=
    fun q ↦ e.symm (fun i ↦ q.1 (σ i), q.2)
  have hφ : MeasurePreserving φ (volume.prod volume) volume := by
    have h_perm : MeasurePreserving (fun (x : {i // p i} → A) i ↦ x (σ i)) volume volume := by
      simpa only [← volume_pi] using
        measurePreserving_pi_comp_equiv (fun _ : {i // p i} ↦ (volume : Measure A)) σ
    exact (volume_preserving_piEquivPiSubtypeProd (fun _ ↦ A) p).symm.comp
      (h_perm.prod (MeasurePreserving.id volume))
  have h_apply (q : ({i // p i} → A) × ({i // ¬p i} → A)) {i : SplitIndex ϱ μ} (hi : p i) :
      φ q i = q.1 (σ ⟨i, hi⟩) := by
    simp [φ, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi]
  have h_fiber (t : {i // p i} → A) (v : {i // ¬p i} → A) :
      (fun i : {i // p i} ↦ (splitGram ϱ T *ᵥ φ (t, v)) i.val) = t := by
    funext i
    rw [splitGram_mulVec_apply_of_splitFloor_lt T hb i.prop,
      h_apply _ (by simpa [p, splitFloor_oppositeSplitIndex] using i.prop)]
    exact congrArg t (Subtype.ext (oppositeSplitIndex_oppositeSplitIndex i.val))
  have h_zero : (fun v : {i // ¬p i} → A ↦ φ (0, v)) =
      fun v ↦ Function.extend Subtype.val v (0 : SplitIndex ϱ μ → A) := by
    funext v i
    by_cases hi : p i
    · rw [h_apply _ hi, Function.extend_val_apply' (p := fun i ↦ ¬p i) (not_not.2 hi)]
      rfl
    · simp [φ, e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hi,
        Function.extend_val_apply (p := fun i ↦ ¬p i) hi]
  have h_cont (v : {i // ¬p i} → A) : Continuous fun t ↦ φ (t, v) :=
    (Homeomorph.piEquivPiSubtypeProd p (fun _ : SplitIndex ϱ μ ↦ A)).symm.continuous.comp
      ((Pi.continuous_precomp σ).prodMk continuous_const)
  have h := hφ.isLeFiberMeasure (π := fun (y : SplitIndex ϱ μ → A) (i : {i // p i}) ↦
      (splitGram ϱ T *ᵥ y) i.val) (b := 0) (by fun_prop : Continuous _).measurable
    (Measure.finiteAt_nhds volume _)
    (fun t ↦ .of_forall fun v ↦ h_fiber t v) (.of_forall fun v ↦ (h_cont v).continuousAt)
  rwa [h_zero, map_extend_zero_eq_floorVolume (l := b) Subtype.val Subtype.val_injective
    (fun i ↦ by simp [p])] at h

end Coordinates

namespace HyperbolicBasis

open HermitianPlace

variable {ϱ : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **Floor quadric measures below fiber measures at `ℂ`.** Let `F` be a hyperbolic basis of the
middle block `T`, with `det T` a unit `u` of modulus `1`. For `b ≤ ϱ` and a real `s`, half of the
quadric measure of floor `b` at the skew element of level `s` is below the fiber measure of
`y ↦ ((h(e_i, y))_{floor(i) < b}, Re h(y, y))` over `(0, s)`. -/
theorem isLeFiberMeasure_floorQuadricMeasure {μ : Type*} [Fintype μ] [DecidableEq μ]
    {T : Matrix μ μ ℂ} (F : HyperbolicBasis T ι m) {b : ℕ} (hb : b ≤ ϱ) {u : ℂˣ}
    (hu : T.det = u) (h_mod : distribHaarChar ℂ u = 1) (s : ℝ) :
    IsLeFiberMeasure (volume : Measure (SplitIndex ϱ μ → ℂ)) volume
      (fun y : SplitIndex ϱ μ → ℂ ↦
        (fun i : {i : SplitIndex ϱ μ // splitFloor i < b} ↦ (splitGram ϱ T *ᵥ y) i.val,
          (star y ⬝ᵥ splitGram ϱ T *ᵥ y).re))
      (0, s) ((2 : ℝ≥0∞)⁻¹ • F.floorQuadricMeasure complex ϱ b (complex.quadricIndex s)) := by
  rw [Measure.volume_eq_prod]
  exact (isLeFiberMeasure_floorVolume T hb).trans
    ((F.isDisintegration_floorQuadricMeasure complex hb hu h_mod).isLeFiberMeasure_re s)
    (by fun_prop)

/-- **Floor quadric measures below fiber measures at the frame vectors.** Let `F` be a hyperbolic
basis of the middle block `T` on `κ ⊕ Unit`, with `det T` a unit `u` of modulus `1`, and let
`f_b` be the frame vector of floor `b ≤ ϱ` (`e_b` for `b < ϱ`, `z` for `b = ϱ`). Then half of the
quadric measure of floor `b` at the level `h(f_b, f_b)` is below the fiber measure of
`y ↦ ((h(e_i, y))_{floor(i) < b}, Re h(y, y))` over its value at `f_b`. -/
theorem isLeFiberMeasure_frameVector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ} (F : HyperbolicBasis T ι m) {u : ℂˣ} (hu : T.det = u)
    (h_mod : distribHaarChar ℂ u = 1) (b : Fin (ϱ + 1)) :
    IsLeFiberMeasure (volume : Measure (BesselIndex ϱ κ → ℂ)) volume
      (fun y : BesselIndex ϱ κ → ℂ ↦
        (fun i : {i : BesselIndex ϱ κ // splitFloor i < b} ↦ (splitGram ϱ T *ᵥ y) i.val,
          (star y ⬝ᵥ splitGram ϱ T *ᵥ y).re))
      ((fun i : {i : BesselIndex ϱ κ // splitFloor i < b} ↦
          (splitGram ϱ T *ᵥ Pi.single (besselFrame b) 1) i.val,
        (star (Pi.single (besselFrame b) 1 : BesselIndex ϱ κ → ℂ) ⬝ᵥ
          splitGram ϱ T *ᵥ Pi.single (besselFrame b) 1).re))
      ((2 : ℝ≥0∞)⁻¹ • F.floorQuadricMeasure complex ϱ b
        (complex.quadricIndex (star (Pi.single (besselFrame b) 1 : BesselIndex ϱ κ → ℂ) ⬝ᵥ
          splitGram ϱ T *ᵥ Pi.single (besselFrame b) 1))) := by
  have hb : (b : ℕ) ≤ ϱ := Nat.lt_succ_iff.1 b.isLt
  set f : BesselIndex ϱ κ → ℂ := Pi.single (besselFrame b) 1
  -- the frame vector `f_b` has floor `b`
  have h_floor : splitFloor (besselFrame (κ := κ) b) = b := by
    induction b using Fin.lastCases <;> simp
  -- so its pairings with the basis vectors of floor below `b` vanish
  have h_pair : (fun i : {i : BesselIndex ϱ κ // splitFloor i < b} ↦
      (splitGram ϱ T *ᵥ f) i.val) = 0 := by
    funext i
    rw [splitGram_mulVec_apply_of_splitFloor_lt T hb i.prop]
    refine Pi.single_eq_of_ne (fun h ↦ ?_) _
    have := i.prop
    rw [← splitFloor_oppositeSplitIndex, h, h_floor] at this
    exact lt_irrefl _ this
  -- and its norm is real, since `T` is hermitian
  have h_real : ((star f ⬝ᵥ splitGram ϱ T *ᵥ f).re : ℂ) = star f ⬝ᵥ splitGram ϱ T *ᵥ f :=
    Complex.ext rfl (by simpa using (isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.1
      (isHermitian_hyperbolicGram (κ := Fin ϱ) F.isHermitian) f).symm)
  rw [h_pair, ← h_real]
  exact F.isLeFiberMeasure_floorQuadricMeasure hb hu h_mod _

end HyperbolicBasis

end TauCeti
