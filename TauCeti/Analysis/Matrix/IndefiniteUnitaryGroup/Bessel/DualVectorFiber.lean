/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FloorHeisenberg
public import TauCeti.MeasureTheory.Measure.FiberMeasure
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.MeasurePreserving
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# Dual-vector fiber measure bound at `ℂ`

Let `T` be a Hermitian matrix on a finite index set `μ` over `ℂ`, and let
`G_T = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` be the unitary group of the split Hermitian
form `h(v, w) = star v ⬝ᵥ splitGram ϱ T *ᵥ w` on `TauCeti.SplitIndex ϱ μ`. For a floor `a : Fin ϱ`,
this file proves the dual-vector fiber bound at `ℂ` (`TauCeti.isLeFiberMeasure_dualVector`): half
the pushforward of `TauCeti.floorHeisenbergMeasure hT a` under `u ↦ u e*_a` is at most the fiber
measure of `y ↦ ((h(e_i, y))_{floor(i) < a ∨ i = e_a}, Re h(y, y))` over its value at `e*_a`.

The proof factors into two steps via `TauCeti.dualPoint a (c, v) = e*_a + v + c e_a`:
`TauCeti.isLeFiberMeasure_dualPoint` (linear pairings) composed with
`TauCeti.isLeFiberMeasure_floorHeisenbergMeasure` (real part of `h(y, y)` on
`volume.map (dualPoint a)`).

## Main definitions and results

* `TauCeti.dualPoint`, `TauCeti.dualPoint_def`, `TauCeti.dualPoint_inl_self`,
  `TauCeti.dualPoint_eStar_self`, `TauCeti.dualPoint_of_le`, `TauCeti.dualPoint_of_lt`,
  `TauCeti.continuous_dualPoint`: affine parametrization `(c, v) ↦ e*_a + v + c e_a`, its
  coordinate evaluations, and its continuity.
* `TauCeti.star_dualPoint_dotProduct_splitGram_mulVec`,
  `TauCeti.re_star_dualPoint_dotProduct_splitGram_mulVec`: split-form pairing
  `h(e*_a + v + c e_a, e*_a + v + c e_a) = c + star c + h(v, v)` and its real part
  `2 Re c + Re h(v, v)`.
* `TauCeti.isLeFiberMeasure_dualPoint`, `TauCeti.isLeFiberMeasure_floorHeisenbergMeasure`,
  `TauCeti.isLeFiberMeasure_dualVector`: the linear, quadratic, and combined fiber bounds at `ℂ`.

## Provenance

Adapted from `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean` (`New.Floors.leFibreMeasure_dualVector`),
generalized from `T = diag(1_κ, -1)` to an arbitrary Hermitian middle block `T` on
`SplitIndex ϱ μ`.
-/

public section

open Matrix MeasureTheory Measure
open scoped ENNReal

namespace TauCeti

variable {ϱ : ℕ} {μ : Type*} [DecidableEq μ]

/-- Affine parametrization `(c, v) ↦ e*_a + v + c e_a` of vectors in `SplitIndex ϱ μ → ℂ` with
`e*_a`-coordinate `1`, where `v` is supported on floors strictly above `a`. -/
noncomputable def dualPoint (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) : SplitIndex ϱ μ → ℂ :=
  Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 + p.1 • Pi.single (.inl a) 1

/-- Unfolding lemma for `TauCeti.dualPoint`. -/
theorem dualPoint_def (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
    dualPoint a p =
      Pi.single (.inr (.inr a)) 1 + Function.extend Subtype.val p.2 0 +
        p.1 • Pi.single (.inl a) 1 := (rfl)

/-- The `e_a`-coordinate of `dualPoint a (c, v)` is `c`. -/
@[simp]
theorem dualPoint_inl_self (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
    dualPoint a p (.inl a) = p.1 := by
  simp [dualPoint]

/-- The `e*_a`-coordinate of `dualPoint a (c, v)` is `1`. -/
@[simp]
theorem dualPoint_eStar_self (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
    dualPoint a p (.inr (.inr a)) = 1 := by
  simp [dualPoint]

/-- On floors strictly above `a`, `dualPoint a (c, v)` agrees with `v`. -/
@[simp]
theorem dualPoint_of_le (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ))
    {i : SplitIndex ϱ μ} (hi : a + 1 ≤ splitFloor i) :
    dualPoint a p i = p.2 ⟨i, hi⟩ := by
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hi,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- On floors strictly below `a`, `dualPoint a (c, v)` vanishes. -/
@[simp]
theorem dualPoint_of_lt (a : Fin ϱ)
    (p : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ))
    {i : SplitIndex ϱ μ} (hi : splitFloor i < a) :
    dualPoint a p i = 0 := by
  have hnot : ¬(a + 1 ≤ splitFloor i) := by omega
  have hne1 : i ≠ .inl a := by rintro rfl; simp at hi
  have hne2 : i ≠ .inr (.inr a) := by rintro rfl; simp at hi
  simp [dualPoint,
    Function.extend_val_apply' (p := fun j : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor j) hnot,
    Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

/-- `dualPoint a` is continuous. -/
@[fun_prop]
theorem continuous_dualPoint (a : Fin ϱ) : Continuous (dualPoint (ϱ := ϱ) (μ := μ) a) := by
  have h_ext : Continuous (fun v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ ↦
      Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap ℂ
      (Subtype.val : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → _)
  unfold dualPoint
  exact (continuous_const.add (h_ext.comp continuous_snd)).add
    (continuous_fst.smul continuous_const)

variable [Fintype μ] {T : Matrix μ μ ℂ}

/-- The split-form pairing of `e*_a + v + c e_a` with itself is `c + star c + h(v, v)`. -/
theorem star_dualPoint_dotProduct_splitGram_mulVec (a : Fin ϱ)
    (c : ℂ) (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) :
    star (dualPoint a (c, v)) ⬝ᵥ splitGram ϱ T *ᵥ dualPoint a (c, v) =
      c + star c +
        star (Function.extend Subtype.val v 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 := by
  have hnot_e : ¬(a + 1 ≤ splitFloor (.inl a : SplitIndex ϱ μ)) := by simp
  have hnot_eStar : ¬(a + 1 ≤ splitFloor (.inr (.inr a) : SplitIndex ϱ μ)) := by simp
  have h1 : star (Pi.single (.inl a) (1 : ℂ) : SplitIndex ϱ μ → ℂ) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 = 0 := by
    rw [star_single_inl_dotProduct_splitGram_mulVec,
      Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hnot_eStar,
      Pi.zero_apply]
  have h2 : star (Pi.single (.inr (.inr a)) (1 : ℂ) : SplitIndex ϱ μ → ℂ) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0 = 0 := by
    rw [star_single_eStar_dotProduct_splitGram_mulVec,
      Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hnot_e,
      Pi.zero_apply]
  have h3 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inl a) (1 : ℂ) = 0 := by
    rw [dotProduct_mulVec, dotProduct_single_one, vecMul_splitGram_apply_inl, Pi.star_apply,
      Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hnot_eStar,
      Pi.zero_apply, star_zero]
  have h4 : star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Pi.single (.inr (.inr a)) (1 : ℂ) = 0 := by
    rw [dotProduct_mulVec, dotProduct_single_one, vecMul_splitGram_apply_eStar, Pi.star_apply,
      Function.extend_val_apply' (p := fun i : SplitIndex ϱ μ ↦ a + 1 ≤ splitFloor i) hnot_e,
      Pi.zero_apply, star_zero]
  simp only [dualPoint, star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add,
    mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4,
    star_single_inl_dotProduct_splitGram_mulVec, star_single_eStar_dotProduct_splitGram_mulVec,
    Pi.single_eq_same, Pi.single_eq_of_ne Sum.inl_ne_inr, Pi.single_eq_of_ne Sum.inr_ne_inl,
    mul_zero, mul_one, add_zero, zero_add]
  ring

/-- The real part of the split-form pairing of `e*_a + v + c e_a` with itself is
`2 Re c + Re h(v, v)`. -/
theorem re_star_dualPoint_dotProduct_splitGram_mulVec (a : Fin ϱ)
    (c : ℂ) (v : {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) :
    (star (dualPoint a (c, v)) ⬝ᵥ splitGram ϱ T *ᵥ dualPoint a (c, v)).re =
      2 * c.re +
        (star (Function.extend Subtype.val v 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val v 0).re := by
  simpa [Complex.add_re, two_mul] using
    congrArg Complex.re (star_dualPoint_dotProduct_splitGram_mulVec (T := T) a c v)

omit [Fintype μ] [DecidableEq μ] in
private def oppositeSplitIndex : SplitIndex ϱ μ → SplitIndex ϱ μ
  | .inl b => .inr (.inr b)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr b) => .inl b

omit [Fintype μ] [DecidableEq μ] in
private lemma oppositeSplitIndex_involutive (i : SplitIndex ϱ μ) :
    oppositeSplitIndex (oppositeSplitIndex i) = i := by
  rcases i with _ | _ | _ <;> rfl

omit [Fintype μ] [DecidableEq μ] in
private lemma splitFloor_oppositeSplitIndex (i : SplitIndex ϱ μ) :
    splitFloor (oppositeSplitIndex i) = splitFloor i := by
  rcases i with _ | _ | _ <;> simp [oppositeSplitIndex]

omit [DecidableEq μ] in
private lemma splitGram_mulVec_apply_of_floor_lt_or_inl (a : Fin ϱ)
    (i : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a}) (y : SplitIndex ϱ μ → ℂ) :
    (splitGram ϱ T *ᵥ y) i.val = y (oppositeSplitIndex i.val) := by
  rcases i with ⟨b | j | b, hi⟩
  · exact splitGram_mulVec_apply_inl T b y
  · rcases hi with h | h
    · simp only [splitFloor_middle] at h; exact absurd h (not_lt.mpr a.isLt.le)
    · exact absurd h (by simp)
  · exact splitGram_mulVec_apply_eStar T b y

omit [Fintype μ] [DecidableEq μ] in
private def dualLowerEquiv (a : Fin ϱ) :
    {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inr (.inr a)} ≃
      {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} where
  toFun i := ⟨oppositeSplitIndex i.val, by
    rcases i.prop with h | h
    · exact .inl (by rwa [splitFloor_oppositeSplitIndex])
    · exact .inr (by simp [h, oppositeSplitIndex])⟩
  invFun i := ⟨oppositeSplitIndex i.val, by
    rcases i.prop with h | h
    · exact .inl (by rwa [splitFloor_oppositeSplitIndex])
    · exact .inr (by simp [h, oppositeSplitIndex])⟩
  left_inv i := Subtype.ext (oppositeSplitIndex_involutive i.val)
  right_inv i := Subtype.ext (oppositeSplitIndex_involutive i.val)

omit [Fintype μ] [DecidableEq μ] in
private def dualUpperEquiv (a : Fin ϱ) :
    {j : {i : SplitIndex ϱ μ // ¬(splitFloor i < a ∨ i = .inr (.inr a))} //
      j ≠ ⟨.inl a, by simp⟩} ≃ {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} where
  toFun := fun ⟨⟨i, hi1⟩, hi2⟩ ↦ ⟨i, by
    rcases i with b | j | b
    · simp only [splitFloor_inl, not_or, not_lt] at hi1 ⊢
      have hne : (b : ℕ) ≠ a := fun hba ↦ hi2 (Subtype.ext (congrArg Sum.inl (Fin.ext hba)))
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hi1.1 hne.symm)
    · simp only [splitFloor_middle]; exact a.isLt
    · simp only [splitFloor_eStar, not_or, not_lt] at hi1 ⊢
      have hne : (b : ℕ) ≠ a := fun hba ↦ hi1.2 (by rw [Fin.ext hba])
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hi1.1 hne.symm)⟩
  invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, by rintro (h | rfl) <;> [omega; simp at hi]⟩,
    fun h ↦ by have h' : i = .inl a := congrArg Subtype.val h; subst h'; simp at hi⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

omit [Fintype μ] in
private noncomputable def dualCoordEquiv (a : Fin ϱ) :
    (SplitIndex ϱ μ → ℂ) ≃ᵐ
      ({i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} → ℂ) ×
        (ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : SplitIndex ϱ μ ↦ ℂ)
      (fun i ↦ splitFloor i < a ∨ i = .inr (.inr a))).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (dualLowerEquiv (ϱ := ϱ) (μ := μ) a)).prodCongr
      ((MeasurableEquiv.piSplitAt
          (⟨.inl a, by simp⟩ : {i : SplitIndex ϱ μ // ¬(splitFloor i < a ∨ i = .inr (.inr a))})
          (fun _ ↦ ℂ)).trans
        ((MeasurableEquiv.refl ℂ).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (dualUpperEquiv (ϱ := ϱ) (μ := μ) a)))))

private lemma measurePreserving_dualCoordEquiv_symm (a : Fin ϱ) :
    MeasurePreserving (dualCoordEquiv (ϱ := ϱ) (μ := μ) a).symm (volume.prod volume) volume := by
  have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : SplitIndex ϱ μ ↦ ℂ) (fun i ↦ splitFloor i < a ∨ i = .inr (.inr a))
  have h2 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ)
    (dualLowerEquiv (ϱ := ϱ) (μ := μ) a)
  have h3 := TauCeti.measurePreserving_piSplitAt
    (fun _ : {i : SplitIndex ϱ μ // ¬(splitFloor i < a ∨ i = .inr (.inr a))} ↦ (volume : Measure ℂ))
    ⟨.inl a, by simp⟩
  have h4 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ)
    (dualUpperEquiv (ϱ := ϱ) (μ := μ) a)
  have h_inner : MeasurePreserving
      ((MeasurableEquiv.piSplitAt
          (⟨.inl a, by simp⟩ : {i : SplitIndex ϱ μ // ¬(splitFloor i < a ∨ i = .inr (.inr a))})
          (fun _ ↦ ℂ)).trans
        ((MeasurableEquiv.refl ℂ).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (dualUpperEquiv (ϱ := ϱ) (μ := μ) a)))).symm
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact h3.symm.comp ((MeasurePreserving.id volume).prod h4.symm)
  exact h1.symm.comp (h2.symm.prod h_inner)

omit [Fintype μ] in
private lemma dualCoordEquiv_symm_apply_of_lower (a : Fin ϱ)
    (t : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} → ℂ)
    (x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ))
    {i : SplitIndex ϱ μ} (hp : splitFloor i < a ∨ i = .inr (.inr a)) :
    (dualCoordEquiv a).symm (t, x) i = t (dualLowerEquiv a ⟨i, hp⟩) := by
  simp [dualCoordEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft, hp,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Equiv.piCongrLeft_symm_apply]

omit [Fintype μ] in
private lemma dualCoordEquiv_symm_apply_inl (a : Fin ϱ)
    (t : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} → ℂ)
    (x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
    (dualCoordEquiv a).symm (t, x) (.inl a) = x.1 := by
  simp [dualCoordEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

omit [Fintype μ] in
private lemma dualCoordEquiv_symm_apply_of_upper (a : Fin ϱ)
    (t : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} → ℂ)
    (x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ))
    {i : SplitIndex ϱ μ} (hi : a + 1 ≤ splitFloor i) :
    (dualCoordEquiv a).symm (t, x) i = x.2 ⟨i, hi⟩ := by
  have hp : ¬(splitFloor i < a ∨ i = .inr (.inr a)) := by
    rintro (h | rfl) <;> [omega; simp at hi]
  have hne : i ≠ .inl a := by rintro rfl; simp at hi
  simp [dualCoordEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.piCongrLeft, hp, hne,
    MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Equiv.piCongrLeft_symm_apply, dualUpperEquiv]

omit [Fintype μ] in
private lemma dualCoordEquiv_symm_base (a : Fin ϱ) :
    (fun x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) ↦
      (dualCoordEquiv a).symm (fun i ↦ splitGram ϱ T i.val (.inr (.inr a)), x)) =
      dualPoint a := by
  funext ⟨c, v⟩
  ext i
  by_cases hp : splitFloor i < a ∨ i = .inr (.inr a)
  · rw [dualCoordEquiv_symm_apply_of_lower a _ _ hp]
    rcases hp with hlt | rfl
    · rw [dualPoint_of_lt a _ hlt]
      rcases i with b | j | b
      · simp [dualLowerEquiv, oppositeSplitIndex]
      · simp only [splitFloor_middle] at hlt; exact absurd hlt (not_lt.mpr a.isLt.le)
      · have hne : b ≠ a := fun h ↦ by subst h; simp at hlt
        simp [dualLowerEquiv, oppositeSplitIndex, hne]
    · simp [dualLowerEquiv, oppositeSplitIndex]
  · by_cases hq : i = .inl a
    · subst hq; rw [dualCoordEquiv_symm_apply_inl, dualPoint_inl_self]
    · have hhi : a + 1 ≤ splitFloor i :=
        (dualUpperEquiv a ⟨⟨i, hp⟩, fun h ↦ hq (congrArg Subtype.val h)⟩).prop
      rw [dualCoordEquiv_symm_apply_of_upper a _ _ hhi, dualPoint_of_le a _ hhi]

/-- For the linear map recording the pairings `(h(e_i, y))` on floors `< a` and at `e_a`,
the image of `dc dv` under `dualPoint a (c, v) = e*_a + v + c e_a` is at most the fiber measure
over the value at `e*_a`. -/
theorem isLeFiberMeasure_dualPoint (a : Fin ϱ) :
    IsLeFiberMeasure (volume : Measure (SplitIndex ϱ μ → ℂ)) volume
      (fun (y : SplitIndex ϱ μ → ℂ)
        (i : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a}) ↦
          (splitGram ϱ T *ᵥ y) i.val)
      (fun i : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} ↦
        splitGram ϱ T i.val (.inr (.inr a)))
      (volume.map (dualPoint a)) := by
  have hfiber (t : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} → ℂ)
      (x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
      (fun i ↦ (splitGram ϱ T *ᵥ (dualCoordEquiv a).symm (t, x)) i.val) = t := by
    funext i
    rw [splitGram_mulVec_apply_of_floor_lt_or_inl a i]
    have hmem : splitFloor (oppositeSplitIndex i.val) < a ∨
        oppositeSplitIndex i.val = .inr (.inr a) :=
      ((dualLowerEquiv (ϱ := ϱ) (μ := μ) a).symm i).prop
    rw [dualCoordEquiv_symm_apply_of_lower a t x hmem]
    exact congrArg t ((dualLowerEquiv a).apply_symm_apply i)
  have hcont (x : ℂ × ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ)) :
      Continuous fun t ↦ (dualCoordEquiv a).symm (t, x) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hp : splitFloor i < a ∨ i = .inr (.inr a)
    · simp_rw [dualCoordEquiv_symm_apply_of_lower a _ x hp]
      exact continuous_apply (dualLowerEquiv a ⟨i, hp⟩)
    · by_cases hq : i = .inl a
      · subst hq; simp_rw [dualCoordEquiv_symm_apply_inl]; exact continuous_const
      · have hhi : a + 1 ≤ splitFloor i :=
          (dualUpperEquiv a ⟨⟨i, hp⟩, fun h ↦ hq (congrArg Subtype.val h)⟩).prop
        simp_rw [dualCoordEquiv_symm_apply_of_upper a _ x hhi]; exact continuous_const
  rw [← dualCoordEquiv_symm_base (T := T) a]
  exact (measurePreserving_dualCoordEquiv_symm a).isLeFiberMeasure (by fun_prop)
    (Measure.finiteAt_nhds volume _) (fun t ↦ .of_forall fun x ↦ hfiber t x)
    (.of_forall fun x ↦ (hcont x).continuousAt)

private lemma lintegral_dualPoint_eq_lintegral_shift (a : Fin ϱ)
    (q : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) → ℂ) (hq : Measurable q)
    {K : (SplitIndex ϱ μ → ℂ) → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ t : ℝ in Set.univ,
        ∫⁻ p : ({i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i} → ℂ) × ℝ,
          (2 : ℝ≥0∞)⁻¹ *
            K (dualPoint a ((t / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q p.1, p.1)) ∂volume =
      ∫⁻ y, K y ∂volume.map (dualPoint a) := by
  let S := {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i}
  let ψ (t : ℝ) (p : (S → ℂ) × ℝ) : SplitIndex ϱ μ → ℂ :=
    dualPoint a ((t / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q p.1, p.1)
  have hψ : Measurable ψ.uncurry := by unfold ψ; fun_prop
  have h_half_I : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I)
      (((2 : ℝ≥0∞)⁻¹ • volume).prod volume) volume := by
    have h_half : MeasurePreserving (fun t : ℝ ↦ t / 2) ((2 : ℝ≥0∞)⁻¹ • volume) volume := by
      refine ⟨by fun_prop, ?_⟩
      simp (disch := fun_prop) only [Measure.map_smul, div_eq_mul_inv]
      simpa using Real.smul_map_volume_mul_right (by norm_num : (2⁻¹ : ℝ) ≠ 0)
    have h_eq : (fun p : ℝ × ℝ ↦ (p.1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I) =
        Complex.measurableEquivRealProd.symm ∘ Prod.map (fun t : ℝ ↦ t / 2) id := by
      funext ⟨t, r⟩; apply Complex.ext <;> simp
    rw [h_eq]
    exact Complex.volume_preserving_equiv_real_prod.symm.comp (h_half.prod (.id _))
  calc ∫⁻ t : ℝ in Set.univ, ∫⁻ p : (S → ℂ) × ℝ, (2 : ℝ≥0∞)⁻¹ * K (ψ t p) ∂volume
      = (2 : ℝ≥0∞)⁻¹ * ∫⁻ t : ℝ, ∫⁻ v : S → ℂ, ∫⁻ r : ℝ, K (ψ t (v, r)) := by
        rw [Measure.restrict_univ, Measure.volume_eq_prod]
        simp_rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)]
        congr 1
        exact lintegral_congr fun t ↦ lintegral_prod _ (hK.comp
          (hψ.comp (measurable_const.prodMk measurable_id))).aemeasurable
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ v : S → ℂ, ∫⁻ t : ℝ, ∫⁻ r : ℝ, K (ψ t (v, r)) := by
        congr 1; exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ v : S → ℂ, ∫⁻ p : ℝ × ℝ,
          K (dualPoint a ((p.1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q v, v))
          ∂((2 : ℝ≥0∞)⁻¹ • volume).prod volume := by
        rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)]
        refine lintegral_congr fun v ↦ ?_
        rw [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul]
        congr 1
        have h_cont_p : Continuous fun p : ℝ × ℝ ↦
            dualPoint a ((p.1 / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q v, v) := by fun_prop
        exact (lintegral_prod _ (hK.comp h_cont_p.measurable).aemeasurable).symm
    _ = ∫⁻ v : S → ℂ, ∫⁻ c : ℂ, K (dualPoint a (c - q v, v)) :=
        lintegral_congr fun v ↦ h_half_I.lintegral_comp
          (f := fun c : ℂ ↦ K (dualPoint a (c - q v, v))) (by fun_prop)
    _ = ∫⁻ v : S → ℂ, ∫⁻ c : ℂ, K (dualPoint a (c, v)) :=
        lintegral_congr fun v ↦ lintegral_sub_right_eq_self (fun c ↦ K (dualPoint a (c, v))) (q v)
    _ = ∫⁻ y, K y ∂volume.map (dualPoint a) := by
        rw [lintegral_map hK (continuous_dualPoint a).measurable, Measure.volume_eq_prod]
        exact (lintegral_prod_symm (fun p : ℂ × (S → ℂ) ↦ K (dualPoint a p))
          (hK.comp (continuous_dualPoint a).measurable).aemeasurable).symm

/-- On the image of `dc dv` under `dualPoint a`, half the pushforward of `floorHeisenbergMeasure`
under `u ↦ u e*_a` is at most the fiber measure of `y ↦ Re h(y, y)` over `0`. -/
theorem isLeFiberMeasure_floorHeisenbergMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    IsLeFiberMeasure (volume.map (dualPoint (ϱ := ϱ) (μ := μ) a)) volume
      (fun y : SplitIndex ϱ μ → ℂ ↦ (star y ⬝ᵥ splitGram ϱ T *ᵥ y).re) 0
      ((2 : ℝ≥0∞)⁻¹ • (floorHeisenbergMeasure hT a).map
        fun u : unitaryGroupOf (splitGram ϱ T) ↦
          ((u : GL (SplitIndex ϱ μ) ℂ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ
            Pi.single (.inr (.inr a)) 1) := by
  let S := {i : SplitIndex ϱ μ // a + 1 ≤ splitFloor i}
  let q (v : S → ℂ) : ℂ :=
    (2 : ℂ)⁻¹ * (star (Function.extend Subtype.val v 0) ⬝ᵥ
      splitGram ϱ T *ᵥ Function.extend Subtype.val v 0)
  have h_ext : Continuous (fun v : S → ℂ ↦ Function.extend Subtype.val v 0) :=
    Function.ExtendByZero.continuous_linearMap ℂ (Subtype.val : S → _)
  have hq : Continuous q := by unfold q; fun_prop
  let ψ (t : ℝ) (p : (S → ℂ) × ℝ) : SplitIndex ϱ μ → ℂ :=
    dualPoint a ((t / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q p.1, p.1)
  have hψ : Continuous ψ.uncurry := by unfold ψ; fun_prop
  have h_zero : ψ 0 = (fun u : unitaryGroupOf (splitGram ϱ T) ↦
      ((u : GL (SplitIndex ϱ μ) ℂ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ
        Pi.single (.inr (.inr a)) 1) ∘ floorHeisenbergParam hT a := by
    funext ⟨v, r⟩
    simp only [ψ, q, Function.comp_apply, floorHeisenbergParam_mulVec_single_eStar, dualPoint,
      Complex.ofReal_zero, zero_div, zero_add]
  have h_norm (t : ℝ) (p : (S → ℂ) × ℝ) : (star (ψ t p) ⬝ᵥ splitGram ϱ T *ᵥ ψ t p).re = t := by
    have h_re : ((t / 2 : ℂ) + (p.2 : ℂ) * Complex.I - q p.1).re =
        t / 2 - (star (Function.extend Subtype.val p.1 0) ⬝ᵥ
          splitGram ϱ T *ᵥ Function.extend Subtype.val p.1 0).re / 2 := by
      simp [q, div_eq_inv_mul]
    rw [re_star_dualPoint_dotProduct_splitGram_mulVec, h_re]; ring
  have h_meas_eval : Measurable fun u : unitaryGroupOf (splitGram ϱ T) ↦
      ((u : GL (SplitIndex ϱ μ) ℂ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ
        Pi.single (.inr (.inr a)) 1 :=
    Matrix.unitaryGroupOf.measurable_mulVec_uncurry.comp (measurable_id.prodMk measurable_const)
  rw [floorHeisenbergMeasure_def,
    Measure.map_map h_meas_eval (continuous_floorHeisenbergParam hT a).measurable, ← h_zero]
  simp (disch := fun_prop) only [← Measure.map_smul]
  rw [← withDensity_const]
  refine Measurable.isLeFiberMeasure_of_coordinates (ψ := ψ) (w := fun _ _ ↦ (2 : ℝ≥0∞)⁻¹)
    (by fun_prop) (Measure.finiteAt_nhds volume _)
    (fun t ↦ (hψ.comp (continuous_const.prodMk continuous_id)).measurable)
    (fun _ ↦ measurable_const) Filter.univ_mem (fun t _ ↦ .of_forall fun p _ ↦ h_norm t p)
    (.of_forall fun p ↦ ⟨(hψ.comp (continuous_id.prodMk continuous_const)).continuousAt,
      continuousAt_const.lowerSemicontinuousAt⟩) fun K hK ↦
    le_of_eq (lintegral_dualPoint_eq_lintegral_shift a q hq.measurable hK)

/-- **Dual-vector fiber bound at `ℂ`.** For a floor `a : Fin ϱ`, half the pushforward of
`TauCeti.floorHeisenbergMeasure` under `u ↦ u e*_a` is at most the fiber measure of the map
recording the pairings `h(e_i, y)` with basis vectors of floor `< a` and with `e_a`, together with
`Re h(y, y)`, over its value at `e*_a`. -/
theorem isLeFiberMeasure_dualVector (hT : T.IsHermitian) (a : Fin ϱ) :
    IsLeFiberMeasure (volume : Measure (SplitIndex ϱ μ → ℂ)) volume
      (fun y : SplitIndex ϱ μ → ℂ ↦
        (fun i : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} ↦
          (splitGram ϱ T *ᵥ y) i.val,
         (star y ⬝ᵥ splitGram ϱ T *ᵥ y).re))
      (fun i : {i : SplitIndex ϱ μ // splitFloor i < a ∨ i = .inl a} ↦
        splitGram ϱ T i.val (.inr (.inr a)), 0)
      ((2 : ℝ≥0∞)⁻¹ • (floorHeisenbergMeasure hT a).map
        fun u : unitaryGroupOf (splitGram ϱ T) ↦
          ((u : GL (SplitIndex ϱ μ) ℂ) : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) ℂ) *ᵥ
            Pi.single (.inr (.inr a)) 1) := by
  rw [Measure.volume_eq_prod]
  exact (isLeFiberMeasure_dualPoint a).trans
    (isLeFiberMeasure_floorHeisenbergMeasure hT a) (by fun_prop)

end TauCeti
