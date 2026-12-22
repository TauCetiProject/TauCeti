/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/-!
# Harder–Narasimhan filtrations for weak stability functions

For a weak stability function `W`, use `CategoryTheory.Abelian.HNFiltration` with semistability
for `W` and slopes in `WithTop ℝ`. Hom-vanishing gives uniqueness even when a nonzero first
factor has charge zero. For an ordinary stability function, passing from phases to slopes
preserves the entire chain of subobjects.

As for the extreme phases of a slicing in `TauCeti.CategoryTheory.Triangulated.Slicing.Phases`,
we define the extreme slopes by nonzero morphisms to and from semistable objects. This makes
them independent of any choice of filtration. For a nonzero object admitting a filtration they
are attained by the first and last factors. Thus a bound on all the factor slopes, as used to
cut out a torsion pair at a slope, can be tested at one extreme.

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

/-- Semistable objects are closed under isomorphisms, so they admit one-factor filtrations. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms W.IsSemistable :=
  ⟨fun e h ↦ (isSemistable_iff_of_iso e).1 h⟩

/-- All semistable factors are nonzero, including those of charge zero. -/
instance : ObjectProperty.NotIsZero W.IsSemistable :=
  ⟨fun _ h ↦ h.not_isZero⟩

/-- Hom-vanishing gives uniqueness via `Abelian.HNFiltration.instSubsingleton`. -/
instance : ObjectProperty.HomVanishing W.IsSemistable W.slope :=
  ⟨fun _ _ f hX hY h ↦ hX.hom_eq_zero_of_slope_lt hY h f⟩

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

/-- The first factor realizes the largest slope of a semistable object mapping nontrivially
to the filtered object. -/
theorem isGreatest_slope_factor_zero (F : W.HNFiltration X) (hn : 0 < F.n) :
    IsGreatest {μ | ∃ (A : C) (f : A ⟶ X), W.IsSemistable A ∧ f ≠ 0 ∧ W.slope A = μ}
      (W.slope (F.factor 0)) := by
  obtain ⟨m, hm⟩ := F.exists_mono_factor_zero
  have h₀ := F.isSemistable_factor 0 hn
  refine ⟨⟨_, m, h₀, fun h ↦ h₀.not_isZero (IsZero.of_mono_eq_zero m h), rfl⟩, ?_⟩
  rintro _ ⟨A, f, hA, hf, rfl⟩
  let G : W.HNFiltration A := Abelian.HNFiltration.single hA
  obtain ⟨p, hp⟩ := G.exists_epi_factor_last
  exact (hA.slope_le_of_epi p).trans (G.phase_factor_last_le_phase_factor_zero_of_ne_zero F hf)

/-- The last factor realizes the smallest slope of a semistable object receiving a nonzero
morphism from the filtered object. -/
theorem isLeast_slope_factor_last (F : W.HNFiltration X) (hn : 0 < F.n) :
    IsLeast {μ | ∃ (B : C) (f : X ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ}
      (W.slope (F.factor (F.n - 1))) := by
  obtain ⟨p, hp⟩ := F.exists_epi_factor_last
  have hlast := F.isSemistable_factor (F.n - 1) (by omega)
  refine ⟨⟨_, p, hlast, fun h ↦ hlast.not_isZero (IsZero.of_epi_eq_zero p h), rfl⟩, ?_⟩
  rintro _ ⟨B, f, hB, hf, rfl⟩
  let G : W.HNFiltration B := Abelian.HNFiltration.single hB
  obtain ⟨m, hm⟩ := G.exists_mono_factor_zero
  have h₀ := G.isSemistable_factor 0 (by simp [G])
  exact (F.phase_factor_last_le_phase_factor_zero_of_ne_zero G hf).trans
    (hB.slope_le_of_mono m h₀.not_isZero)

/-- The upper extreme slope is the slope of the first factor of any nonempty filtration. -/
theorem muPlus_eq_slope_factor_zero (F : W.HNFiltration X) (hn : 0 < F.n) :
    W.muPlus X = W.slope (F.factor 0) :=
  (W.muPlus_def X).trans (W.isGreatest_slope_factor_zero F hn).csSup_eq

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
  exact (W.muMinus_def X).trans (W.isLeast_slope_factor_last F hn).csInf_eq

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
  rw [muPlus_def]
  apply IsGreatest.csSup_eq
  refine ⟨⟨X, 𝟙 X, hX, (IsZero.iff_id_eq_zero X).not.mp hX.not_isZero, rfl⟩, ?_⟩
  rintro _ ⟨_, _, hA, hf, rfl⟩
  exact hA.slope_le_of_ne_zero hX hf

variable {W} in
/-- A semistable object's lower extreme slope is its own slope. -/
@[simp]
theorem IsSemistable.muMinus_eq (hX : W.IsSemistable X) : W.muMinus X = W.slope X := by
  rw [muMinus_def]
  apply IsLeast.csInf_eq
  refine ⟨⟨X, 𝟙 X, hX, (IsZero.iff_id_eq_zero X).not.mp hX.not_isZero, rfl⟩, ?_⟩
  rintro _ ⟨_, _, hB, hf, rfl⟩
  exact hX.slope_le_of_ne_zero hB hf

/-- The upper extreme slope cannot decrease along a monomorphism with nonzero source.
Only the source needs a filtration. -/
theorem muPlus_le_of_mono (F : W.HNFiltration X) (hX : ¬ IsZero X) (i : X ⟶ Y) [Mono i] :
    W.muPlus X ≤ W.muPlus Y := by
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  obtain ⟨A, f, hA, hf, he⟩ := (W.isGreatest_slope_factor_zero F hn).1
  rw [W.muPlus_eq_slope_factor_zero F hn, muPlus_def]
  exact le_csSup (OrderTop.bddAbove _)
    ⟨A, f ≫ i, hA, (comp_eq_zero_iff_of_mono i).not.mpr hf, he⟩

/-- The lower extreme slope cannot decrease along an epimorphism. Only the source needs a
filtration. This includes the zero quotient, whose lower extreme slope is `⊤`. -/
theorem muMinus_le_of_epi (F : W.HNFiltration X) (p : X ⟶ Y) [Epi p] :
    W.muMinus X ≤ W.muMinus Y := by
  by_cases hX : IsZero X
  · rw [W.muMinus_eq_top_of_isZero (IsZero.of_epi p hX)]
    exact le_top
  have hn := Nat.pos_of_ne_zero (F.n_eq_zero_iff.not.mpr hX)
  rw [W.muMinus_eq_slope_factor_last F, muMinus_def]
  have hb : W.slope (F.factor (F.n - 1)) ∈ lowerBounds
      {μ | ∃ (B : C) (f : Y ⟶ B), W.IsSemistable B ∧ f ≠ 0 ∧ W.slope B = μ} := by
    rintro _ ⟨B, f, hB, hf, he⟩
    exact (W.isLeast_slope_factor_last F hn).2
      ⟨B, p ≫ f, hB, (comp_eq_zero_iff_of_epi p).not.mpr hf, he⟩
  exact (WithTop.isGLB_sInf' ⟨_, hb⟩).2 hb

/-- Every factor slope lies between the two extreme slopes. -/
theorem slope_factor_mem_Icc (F : W.HNFiltration X) {i : ℕ} (hi : i < F.n) :
    W.slope (F.factor i) ∈ Set.Icc (W.muMinus X) (W.muPlus X) := by
  have hn : 0 < F.n := by omega
  rw [W.muPlus_eq_slope_factor_zero F hn, W.muMinus_eq_slope_factor_last F]
  exact ⟨F.phase_factor_le (by omega) (by omega), F.phase_factor_le (Nat.zero_le i) hi⟩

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

end WeakStabilityFunction

namespace StabilityFunction

variable (Z : StabilityFunction C)

/-- Passing from an ordinary stability function to its weak stability function preserves
Harder–Narasimhan filtrations. Only nonzero factors enter the phase and slope comparisons. -/
def hnFiltrationEquivToWeakStabilityFunction (E : C) :
    Z.HNFiltration E ≃ Z.toWeakStabilityFunction.HNFiltration E where
  toFun F := { F with
    isSemistable_factor := fun i hi ↦ Z.isSemistable_toWeakStabilityFunction_iff.mpr
      (F.isSemistable_factor i hi)
    phase_factor_lt := fun i j hij hj ↦
      (lt_iff_lt_of_le_iff_le (Z.phase_le_phase_iff_slope_le_slope
        (F.isSemistable_factor i (hij.trans hj)).not_isZero
        (F.isSemistable_factor j hj).not_isZero)).mp (F.phase_factor_lt hij hj) }
  invFun F := { F with
    isSemistable_factor := fun i hi ↦ Z.isSemistable_toWeakStabilityFunction_iff.mp
      (F.isSemistable_factor i hi)
    phase_factor_lt := fun i j hij hj ↦
      (lt_iff_lt_of_le_iff_le (Z.phase_le_phase_iff_slope_le_slope
        (F.isSemistable_factor i (hij.trans hj)).not_isZero
        (F.isSemistable_factor j hj).not_isZero)).mpr (F.phase_factor_lt hij hj) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Passing to slopes preserves the number of factors. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_n (F : Z.HNFiltration X) :
    (Z.hnFiltrationEquivToWeakStabilityFunction X F).n = F.n :=
  (rfl)

/-- Passing to slopes preserves the subobject chain. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_chain (F : Z.HNFiltration X) :
    (Z.hnFiltrationEquivToWeakStabilityFunction X F).chain = F.chain :=
  (rfl)

/-- Passing to slopes preserves each factor. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_factor (F : Z.HNFiltration X) (i : ℕ) :
    (Z.hnFiltrationEquivToWeakStabilityFunction X F).factor i = F.factor i :=
  (rfl)

/-- Returning to phases preserves the number of factors. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_symm_n
    (F : Z.toWeakStabilityFunction.HNFiltration X) :
    ((Z.hnFiltrationEquivToWeakStabilityFunction X).symm F).n = F.n :=
  (rfl)

/-- Returning to phases preserves the subobject chain. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_symm_chain
    (F : Z.toWeakStabilityFunction.HNFiltration X) :
    ((Z.hnFiltrationEquivToWeakStabilityFunction X).symm F).chain = F.chain :=
  (rfl)

/-- Returning to phases preserves each factor. -/
@[simp]
lemma hnFiltrationEquivToWeakStabilityFunction_symm_factor
    (F : Z.toWeakStabilityFunction.HNFiltration X) (i : ℕ) :
    ((Z.hnFiltrationEquivToWeakStabilityFunction X).symm F).factor i = F.factor i :=
  (rfl)

/-- The ordinary and weak Harder–Narasimhan properties agree for a stability function. -/
@[simp]
theorem hasHNProperty_toWeakStabilityFunction_iff :
    Z.toWeakStabilityFunction.HasHNProperty ↔ Z.HasHNProperty :=
  ⟨fun h ↦ ⟨fun E ↦ (Z.hnFiltrationEquivToWeakStabilityFunction E).nonempty_congr.mpr
      (h.nonempty_hnFiltration E)⟩,
    fun h ↦ ⟨fun E ↦ (Z.hnFiltrationEquivToWeakStabilityFunction E).nonempty_congr.mp
      (h.nonempty_hnFiltration E)⟩⟩

end StabilityFunction

end CategoryTheory
