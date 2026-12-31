/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import TauCeti.CategoryTheory.GrothendieckGroup.HNFiltration

/-!
# Harder–Narasimhan filtrations for weak stability functions

For a weak stability function `W`, use `CategoryTheory.Abelian.HNFiltration` with semistability
for `W` and slopes in `WithTop ℝ`. Hom-vanishing gives uniqueness even when a nonzero first
factor has charge zero. For an ordinary stability function, the filtrations by phases and by slopes
are the same, by `CategoryTheory.Abelian.HNFiltration.congr`; in particular the two
Harder–Narasimhan properties agree
(`CategoryTheory.StabilityFunction.hasHNProperty_toWeakStabilityFunction_iff`). In the same way, the
slopes of a weak stability function can be replaced by its phases `W.phase` in `(0, 1]`
(`CategoryTheory.WeakStabilityFunction.hasHNProperty_phase_iff`).

As for the extreme phases of a slicing in `TauCeti.CategoryTheory.Triangulated.Slicing.Phases`,
we define the extreme slopes by nonzero morphisms to and from semistable objects. This makes
them independent of any choice of filtration. For a nonzero object admitting a filtration they
are attained by the first and last factors. Thus a bound on all the factor slopes, as used to
cut out a torsion pair at a slope, can be tested at one extreme.

The first step of a filtration has the slope of the first factor
(`CategoryTheory.WeakStabilityFunction.slope_chain_one`), and it contains the image of every
morphism from an object of slope `⊤`
(`CategoryTheory.WeakStabilityFunction.factors_chain_one_of_slope_eq_top`).

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, §14.1 after Definition 14.3 and Definition 12.5.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Definition 2.3.
-/

public section

namespace CategoryTheory

open Limits ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C] {X Y : C}

namespace WeakStabilityFunction

variable (W : WeakStabilityFunction C)

/-- A Harder–Narasimhan filtration for a weak stability function has nonzero semistable factors
of strictly decreasing slopes, possibly starting at `⊤`. -/
abbrev HNFiltration (E : C) :=
  Abelian.HNFiltration W.IsSemistable W.slope E

/-- The Harder–Narasimhan property for a weak stability function means that every object has a
Harder–Narasimhan filtration. A zero object has the empty filtration. -/
abbrev HasHNProperty : Prop :=
  Abelian.HasHNProperty W.IsSemistable W.slope

/-- All semistable factors are nonzero, including those of charge zero. -/
instance : ObjectProperty.NotIsZero W.IsSemistable :=
  ⟨fun _ h ↦ h.not_isZero⟩

/-- Hom-vanishing gives uniqueness via `Abelian.HNFiltration.instSubsingleton`. -/
instance : ObjectProperty.HomVanishing W.IsSemistable W.slope :=
  ⟨fun _ _ f hX hY h ↦ hX.hom_eq_zero_of_slope_lt hY h f⟩

/-- The first step of a Harder–Narasimhan filtration has the slope of the first factor. -/
@[simp]
theorem slope_chain_one (F : W.HNFiltration X) :
    W.slope (F.chain 1 : C) = W.slope (F.factor 0) := by
  rw [W.slope_def, W.slope_def, F.abelianK0_of_chain_eq_sum_factor 1, Finset.sum_range_one]

/-- A morphism to `X` from an object of slope `⊤` factors through the first step of any
Harder–Narasimhan filtration of `X`. -/
theorem factors_chain_one_of_slope_eq_top (F : W.HNFiltration X) {A : C} (hA : W.slope A = ⊤)
    (f : A ⟶ X) : (F.chain 1).Factors f := by
  by_cases hA₀ : IsZero A
  · rw [hA₀.eq_of_src f 0]
    exact Subobject.factors_zero
  -- The slope `⊤` of `A` is larger than that of every later factor of `F`.
  exact F.factors_chain_of_phase_lt (isSemistable_of_im_eq_zero hA₀ (W.slope_eq_top_iff.1 hA)) f
    fun j hj hjn ↦ (lt_top_of_lt (F.phase_factor_lt (i := 0) (by omega) hjn)).trans_eq hA.symm

/-- The upper extreme slope `μ⁺(X)` is the supremum of the slopes of semistable objects
admitting a nonzero morphism to `X`. -/
noncomputable def muPlus (X : C) : WithTop ℝ :=
  sSup {μ | ∃ (A : C) (f : A ⟶ X), W.IsSemistable A ∧ f ≠ 0 ∧ W.slope A = μ}

/-- The lower extreme slope `μ⁻(X)` is the infimum of the slopes of semistable objects
receiving a nonzero morphism from `X`. -/
noncomputable def muMinus (X : C) : WithTop ℝ :=
  sInf {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ}

/-- The defining supremum of the upper extreme slope. -/
lemma muPlus_def (X : C) : W.muPlus X =
    sSup {μ | ∃ (A : C) (f : A ⟶ X), W.IsSemistable A ∧ f ≠ 0 ∧ W.slope A = μ} :=
  (rfl)

/-- The defining infimum of the lower extreme slope. -/
lemma muMinus_def (X : C) : W.muMinus X =
    sInf {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ} :=
  (rfl)

/-- The upper extreme slope is the slope of the first factor of any nonempty filtration. -/
theorem muPlus_eq_slope_factor_zero (F : W.HNFiltration X) (hn : 0 < F.n) :
    W.muPlus X = W.slope (F.factor 0) :=
  (W.muPlus_def X).trans (F.isGreatest_phase_factor_zero hn).csSup_eq

/-- The empty set of incoming slopes gives the default value `0` at a zero object. -/
@[simp]
lemma muPlus_eq_zero_of_isZero (hX : IsZero X) :
    W.muPlus X = 0 := by
  have h : {μ | ∃ (A : C) (f : A ⟶ X), W.IsSemistable A ∧ f ≠ 0 ∧ W.slope A = μ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf, _⟩ ↦ hf (hX.eq_of_tgt _ _)
  rw [muPlus_def, h, WithTop.sSup_eq (by simp) (by simp)]
  simp

/-- The empty set of outgoing slopes gives the default value `⊤` at a zero object. -/
@[simp]
lemma muMinus_eq_top_of_isZero (hX : IsZero X) :
    W.muMinus X = ⊤ := by
  have h : {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, hf, _⟩ ↦ hf (hX.eq_of_src _ _)
  rw [muMinus_def, h, WithTop.sInf_empty]

/-- The default upper extreme slope at the zero object. -/
@[simp]
lemma muPlus_zero : W.muPlus (0 : C) = 0 :=
  W.muPlus_eq_zero_of_isZero (isZero_zero C)

/-- The default lower extreme slope at the zero object. -/
@[simp]
lemma muMinus_zero : W.muMinus (0 : C) = ⊤ :=
  W.muMinus_eq_top_of_isZero (isZero_zero C)

/-- The lower extreme slope is the slope of the last factor. For an empty filtration,
the factor at index zero is zero and both slopes are `⊤`. -/
theorem muMinus_eq_slope_factor_last (F : W.HNFiltration X) :
    W.muMinus X = W.slope (F.factor (F.n - 1)) := by
  rcases Nat.eq_zero_or_pos F.n with hn | hn
  · have hX := F.n_eq_zero_iff.mp hn
    obtain ⟨p, hp⟩ := F.exists_epi_factor_last
    rw [W.muMinus_eq_top_of_isZero hX, W.slope_eq_top_of_isZero (IsZero.of_epi p hX)]
  exact (W.muMinus_def X).trans (F.isLeast_phase_factor_last hn).csInf_eq

/-- A semistable object mapping nontrivially to `X` has slope at most `μ⁺(X)`. -/
theorem slope_le_muPlus_of_ne_zero {A : C} (hA : W.IsSemistable A) {f : A ⟶ X} (hf : f ≠ 0) :
    W.slope A ≤ W.muPlus X := by
  rw [muPlus_def]
  exact le_csSup (OrderTop.bddAbove _) ⟨A, f, hA, hf, rfl⟩

/-- A semistable object receiving a nonzero map from a filtered `X` has slope at least `μ⁻(X)`. -/
theorem muMinus_le_slope_of_ne_zero (F : W.HNFiltration X) {B : C} (hB : W.IsSemistable B)
    {f : X ⟶ B} (hf : f ≠ 0) : W.muMinus X ≤ W.slope B := by
  have hX : ¬ IsZero X := fun h ↦ hf (h.eq_of_src _ _)
  rw [W.muMinus_eq_slope_factor_last F]
  exact (F.isLeast_phase_factor_last (Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX))).2
    ⟨B, f, hB, hf, rfl⟩

/-- Every map to `X` from a semistable object of slope above `μ⁺(X)` vanishes. -/
theorem hom_eq_zero_of_muPlus_lt {A : C} (hA : W.IsSemistable A) (h : W.muPlus X < W.slope A)
    (f : A ⟶ X) : f = 0 :=
  by_contra fun hf ↦ (W.slope_le_muPlus_of_ne_zero hA hf).not_gt h

/-- Every map from a filtered `X` to a semistable object of slope below `μ⁻(X)` vanishes. -/
theorem hom_eq_zero_of_lt_muMinus (F : W.HNFiltration X) {B : C} (hB : W.IsSemistable B)
    (h : W.slope B < W.muMinus X) (f : X ⟶ B) : f = 0 :=
  by_contra fun hf ↦ (W.muMinus_le_slope_of_ne_zero F hB hf).not_gt h

/-- Isomorphic objects have the same upper extreme slope. -/
theorem muPlus_eq_of_iso (e : X ≅ Y) : W.muPlus X = W.muPlus Y := by
  rw [muPlus_def, muPlus_def]
  congr 1
  ext μ
  exact ⟨fun ⟨A, f, hA, hf, he⟩ ↦ ⟨A, f ≫ e.hom, hA, by simpa using hf, he⟩,
    fun ⟨A, f, hA, hf, he⟩ ↦ ⟨A, f ≫ e.inv, hA, by simpa using hf, he⟩⟩

/-- Isomorphic objects have the same lower extreme slope. -/
theorem muMinus_eq_of_iso (e : X ≅ Y) : W.muMinus X = W.muMinus Y := by
  rw [muMinus_def, muMinus_def]
  congr 1
  ext μ
  exact ⟨fun ⟨B, f, hB, hf, he⟩ ↦ ⟨B, e.inv ≫ f, hB, by simpa using hf, he⟩,
    fun ⟨B, f, hB, hf, he⟩ ↦ ⟨B, e.hom ≫ f, hB, by simpa using hf, he⟩⟩

variable {W} in
/-- A semistable object's upper extreme slope is its own slope. -/
@[simp]
theorem IsSemistable.muPlus_eq (hX : W.IsSemistable X) : W.muPlus X = W.slope X := by
  let F : W.HNFiltration X := Abelian.HNFiltration.single hX
  have hn : 0 < F.n := by simp [F]
  exact (W.muPlus_eq_slope_factor_zero F hn).trans (F.phase_factor_eq_of_isSemistable hX hn)

variable {W} in
/-- A semistable object's lower extreme slope is its own slope. -/
@[simp]
theorem IsSemistable.muMinus_eq (hX : W.IsSemistable X) : W.muMinus X = W.slope X := by
  let F : W.HNFiltration X := Abelian.HNFiltration.single hX
  exact (W.muMinus_eq_slope_factor_last F).trans
    (F.phase_factor_eq_of_isSemistable hX (by simp [F]))

/-- A monomorphism preserves nonzero incoming maps, so the upper extreme slope cannot decrease
when the source admits such a map from a semistable object. -/
theorem muPlus_le_of_mono_of_nonempty (i : X ⟶ Y) [Mono i]
    (h : {μ | ∃ (A : C) (f : A ⟶ X), W.IsSemistable A ∧ f ≠ 0 ∧ W.slope A = μ}.Nonempty) :
    W.muPlus X ≤ W.muPlus Y := by
  rw [muPlus_def, muPlus_def]
  refine csSup_le_csSup (OrderTop.bddAbove _) h ?_
  rintro _ ⟨A, f, hA, hf, he⟩
  exact ⟨A, f ≫ i, hA, (comp_eq_zero_iff_of_mono i).not.mpr hf, he⟩

/-- An epimorphism preserves nonzero outgoing maps by precomposition, so the lower extreme
slope cannot decrease when the outgoing slopes of the source are bounded below. -/
theorem muMinus_le_of_epi_of_bddBelow (p : X ⟶ Y) [Epi p]
    (h : BddBelow {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ}) :
    W.muMinus X ≤ W.muMinus Y := by
  have hsub : {μ | ∃ (B : C) (f : Y ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ} ⊆
      {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ} := by
    rintro _ ⟨B, f, hB, hf, he⟩
    exact ⟨B, p ≫ f, hB, (comp_eq_zero_iff_of_epi p).not.mpr hf, he⟩
  exact (WithTop.isGLB_sInf' (h.mono hsub)).mono (WithTop.isGLB_sInf' h) hsub

/-- The upper extreme slope cannot decrease along a monomorphism with nonzero source.
Only the source needs a filtration. -/
theorem muPlus_le_of_mono (F : W.HNFiltration X) (hX : ¬ IsZero X) (i : X ⟶ Y) [Mono i] :
    W.muPlus X ≤ W.muPlus Y := by
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  exact W.muPlus_le_of_mono_of_nonempty i (F.isGreatest_phase_factor_zero hn).nonempty

/-- The lower extreme slope cannot decrease along an epimorphism. Only the source needs a
filtration. This includes the zero quotient, whose lower extreme slope is `⊤`. -/
theorem muMinus_le_of_epi (F : W.HNFiltration X) (p : X ⟶ Y) [Epi p] :
    W.muMinus X ≤ W.muMinus Y := by
  by_cases hX : IsZero X
  · rw [W.muMinus_eq_top_of_isZero (IsZero.of_epi p hX)]
    exact le_top
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  exact W.muMinus_le_of_epi_of_bddBelow p (F.isLeast_phase_factor_last hn).bddBelow

/-- Every factor slope lies between the two extreme slopes. -/
theorem slope_factor_mem_Icc (F : W.HNFiltration X) {i : ℕ} (hi : i < F.n) :
    W.slope (F.factor i) ∈ Set.Icc (W.muMinus X) (W.muPlus X) := by
  have hn : 0 < F.n := by omega
  rw [W.muPlus_eq_slope_factor_zero F hn, W.muMinus_eq_slope_factor_last F]
  exact ⟨F.phase_factor_le (by omega) (by omega), F.phase_factor_le (Nat.zero_le i) hi⟩

/-- The slope of a filtered object is at least its lower extreme slope, also when the last
factor has infinite slope or the filtration is empty. -/
theorem muMinus_le_slope (F : W.HNFiltration X) : W.muMinus X ≤ W.slope X := by
  refine WithTop.forall_coe_le_iff_le.mp fun b hb ↦ W.coe_le_slope_iff.mpr ?_
  rw [F.abelianK0_of_eq_sum_factor, map_sum]
  simp only [Complex.im_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi ↦ W.coe_le_slope_iff.mp
    (hb.trans (W.slope_factor_mem_Icc F (Finset.mem_range.mp hi)).1)

open TauCeti in
/-- If a monomorphism `i : A ⟶ X` has a filtered cokernel and `A` has real charge, that charge
lies between `Re Z(X) + b Im Z(X)` and zero for any finite `b ≤ μ⁻(X)`. -/
theorem re_centralCharge_mem_Icc_of_im_eq_zero {A : C} (i : A ⟶ X) [Mono i]
    (G : W.HNFiltration (cokernel i)) {b : ℝ} (hb : (b : WithTop ℝ) ≤ W.muMinus X)
    (hA : (W.centralCharge (AbelianK0.of A)).im = 0) :
    (W.centralCharge (AbelianK0.of A)).re ∈
      Set.Icc ((W.centralCharge (AbelianK0.of X)).re +
        b * (W.centralCharge (AbelianK0.of X)).im) 0 := by
  have hμ : W.muMinus X ≤ W.muMinus (cokernel i) := by
    refine W.muMinus_le_of_epi_of_bddBelow (cokernel.π i)
      ⟨W.muMinus (cokernel i), ?_⟩
    rintro _ ⟨B, f, hB, hf, rfl⟩
    by_cases h : i ≫ f = 0
    · refine W.muMinus_le_slope_of_ne_zero G hB (f := cokernel.desc i f h) ?_
      exact fun he ↦ hf (by simpa using congrArg (cokernel.π i ≫ ·) he)
    · have hne : ¬ IsZero A := fun hz ↦ h (hz.eq_of_src _ _)
      exact (le_top.trans_eq (W.slope_eq_top_iff.mpr hA).symm).trans
        ((isSemistable_of_im_eq_zero hne hA).slope_le_of_ne_zero hB h)
  have hq := W.coe_le_slope_iff.mp (hb.trans (hμ.trans (W.muMinus_le_slope G)))
  constructor
  · rw [AbelianK0.of_eq_add_of_cokernel i, map_add, Complex.add_re, Complex.add_im,
      hA, zero_add]
    linarith
  · have h := (W.coe_le_slope_iff (X := A) (b := 0)).mp
      (by rw [W.slope_eq_top_iff.mpr hA]; exact le_top)
    simpa using h

/-- The slope of a nonzero filtered object is at most its upper extreme slope. -/
theorem slope_le_muPlus (F : W.HNFiltration X) (hX : ¬ IsZero X) :
    W.slope X ≤ W.muPlus X := by
  cases h : W.muPlus X using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    have hb (i : ℕ) (hi : i ∈ Finset.range F.n) := W.slope_le_coe_iff.mp
      ((W.slope_factor_mem_Icc F (Finset.mem_range.mp hi)).2.trans_eq h)
    rw [W.slope_le_coe_iff, F.abelianK0_of_eq_sum_factor, map_sum]
    simp only [Complex.im_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact ⟨Finset.sum_pos (fun i hi ↦ (hb i hi).1)
      (Finset.nonempty_range_iff.mpr (F.n_eq_zero_iff.not.mpr hX)),
      Finset.sum_le_sum fun i hi ↦ (hb i hi).2⟩

/-- The upper slope bound defining the torsion-free class can be tested on every factor. -/
theorem muPlus_le_iff (F : W.HNFiltration X) (hX : ¬ IsZero X) {b : WithTop ℝ} :
    W.muPlus X ≤ b ↔ ∀ i < F.n, W.slope (F.factor i) ≤ b := by
  refine ⟨fun h _ hi ↦ (W.slope_factor_mem_Icc F hi).2.trans h, fun h ↦ ?_⟩
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  rw [W.muPlus_eq_slope_factor_zero F hn]
  exact h 0 hn

/-- The strict lower slope bound defining the torsion class can be tested on every factor. -/
theorem lt_muMinus_iff (F : W.HNFiltration X) (hX : ¬ IsZero X) {b : WithTop ℝ} :
    b < W.muMinus X ↔ ∀ i < F.n, b < W.slope (F.factor i) := by
  refine ⟨fun h _ hi ↦ h.trans_le (W.slope_factor_mem_Icc F hi).1, fun h ↦ ?_⟩
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  rw [W.muMinus_eq_slope_factor_last F]
  exact h _ (by omega)

/-- A nonzero morphism forces the lower extreme slope of the source to be at most the upper
extreme slope of the target. -/
theorem muMinus_le_muPlus_of_ne_zero (F : W.HNFiltration X) (G : W.HNFiltration Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : W.muMinus X ≤ W.muPlus Y := by
  have hY : ¬ IsZero Y := fun h ↦ hf (h.eq_of_tgt _ _)
  rw [W.muMinus_eq_slope_factor_last F,
    W.muPlus_eq_slope_factor_zero G (Nat.pos_of_ne_zero (G.n_eq_zero_iff.not.mpr hY))]
  exact F.phase_factor_last_le_phase_factor_zero_of_ne_zero G hf

/-- A filtered object is semistable exactly when its extreme slopes agree. The default values
at a zero object are distinct, in accordance with the nonzero requirement for semistability. -/
theorem muMinus_eq_muPlus_iff (F : W.HNFiltration X) :
    W.muMinus X = W.muPlus X ↔ W.IsSemistable X := by
  refine ⟨fun h ↦ F.n_eq_one_iff.mp ?_, fun h ↦ h.muMinus_eq.trans h.muPlus_eq.symm⟩
  by_cases hX : IsZero X
  · simp [hX] at h
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  rw [W.muMinus_eq_slope_factor_last F, W.muPlus_eq_slope_factor_zero F hn] at h
  by_contra hne
  exact (F.phase_factor_lt (i := 0) (j := F.n - 1) (by omega) (by omega)).ne h

/-- Hom-vanishing for semistable objects ordered by phase instead of slope. -/
instance : ObjectProperty.HomVanishing W.IsSemistable W.phase :=
  ⟨fun _ _ f hX hY h ↦ hX.hom_eq_zero_of_slope_lt hY (phase_lt_phase_iff.1 h) f⟩

/-- The Harder–Narasimhan property can be tested with phases instead of slopes: the filtrations
are the same (`CategoryTheory.Abelian.HNFiltration.congr`). -/
theorem hasHNProperty_phase_iff :
    Abelian.HasHNProperty W.IsSemistable W.phase ↔ W.HasHNProperty :=
  Abelian.hasHNProperty_congr (fun _ ↦ Iff.rfl) fun _ _ _ _ ↦ phase_lt_phase_iff

end WeakStabilityFunction

namespace StabilityFunction

variable (Z : StabilityFunction C)

/-- The ordinary and weak Harder–Narasimhan properties agree for a stability function. -/
@[simp]
theorem hasHNProperty_toWeakStabilityFunction_iff :
    Z.toWeakStabilityFunction.HasHNProperty ↔ Z.HasHNProperty :=
  (Abelian.hasHNProperty_congr (fun _ ↦ Z.isSemistable_toWeakStabilityFunction_iff.symm)
    fun _ _ hX hY ↦ Z.phase_lt_phase_iff_slope_lt_slope hX.not_isZero hY.not_isZero).symm

end StabilityFunction

end CategoryTheory
