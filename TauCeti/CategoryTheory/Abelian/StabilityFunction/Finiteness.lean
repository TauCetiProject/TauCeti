/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNProperty
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Analysis.Complex.Arg
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.StabilityFunction

/-!
# Harder–Narasimhan filtrations from finiteness of central charges

Let `Z` be a stability function on an abelian category. An object `E` has a Harder–Narasimhan
filtration if its subobjects `X` with `Re Z(X) < max {0, Re Z(E)}` have only finitely many central
charges. This is Bayer's Corollary 3.6, for central charges in place of classes in a lattice `Λ`.
Bayer applies it to a deformation of the central charge of a stability condition with the heart
`P((0, 1])` kept fixed, where the support property bounds the classes of the subobjects in question
(Bayer, Lemma 5.6).

## Main results

* `CategoryTheory.StabilityFunction.re_centralCharge_lt_of_phase_lt`: `Re Z(X) < max {0, Re Z(Y)}`
  for a subobject `X` of `Y` of larger phase.
* `CategoryTheory.StabilityFunction.nonempty_hnFiltration_of_finite`: the Harder–Narasimhan
  filtration of one object from finiteness of the central charges of its subobjects.
* `CategoryTheory.StabilityFunction.hasHNProperty_of_finite`: the Harder–Narasimhan property, if
  this holds for every object.

## Implementation notes

Bayer deduces the criterion from the Harder–Narasimhan polygon of `E`, the convex hull of the
central charges of the subobjects of `E`. Here the filtration is built from its first step. A
subobject of larger phase than `E` has its central charge in the finite set, so one of them, `M`,
has the largest phase and, among those, the largest `|Z(M)|`. It is semistable, and the nonzero
subobjects of `E / M` have smaller phase than `M`. Adding `Z(M)` maps `0` and the central charges
that count for `E / M` to nonzero central charges that count for `E`, so the recursion on `E / M`
ends.

Bridgeland's Proposition 2.4 (`CategoryTheory.StabilityFunction.hasHNProperty_of_wellFounded`) has
conditions on every object, so it gives only the statement for all objects at once.

## References

* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Corollary 3.6 and Lemma 5.6.
-/

public section

open TauCeti

namespace CategoryTheory.StabilityFunction

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]
  (Z : StabilityFunction C) {X Y : C}

/-- A subobject `X` of `Y` of larger phase than `Y` has `Re Z(X) < max {0, Re Z(Y)}`. -/
theorem re_centralCharge_lt_of_phase_lt (i : X ⟶ Y) [Mono i] (h : Z.phase Y < Z.phase X) :
    (Z.centralCharge (AbelianK0.of X)).re < max 0 (Z.centralCharge (AbelianK0.of Y)).re := by
  have him (E : C) : 0 ≤ (Z.centralCharge (AbelianK0.of E)).im := by
    simpa using Z.toWeakStabilityFunction.im_centralCharge_nonneg E
  have hX := Z.not_isZero_of_phase_lt h
  have hdet := mt (Z.phase_le_iff_determinant hX fun hY ↦ hX (hY.of_mono i)).2 h.not_ge
  have hXY : (Z.centralCharge (AbelianK0.of X)).im ≤ (Z.centralCharge (AbelianK0.of Y)).im := by
    rw [AbelianK0.of_eq_add_of_cokernel i, map_add, Complex.add_im]
    exact le_add_of_nonneg_right (him _)
  rw [not_le, sub_neg] at hdet
  rcases le_or_gt (Z.centralCharge (AbelianK0.of Y)).re 0 with hY | hY
  · exact lt_max_of_lt_left (neg_of_mul_neg_left
      (hdet.trans_le (mul_nonpos_of_nonneg_of_nonpos (him X) hY)) (him Y))
  · refine lt_max_of_lt_right (lt_of_mul_lt_mul_right (hdet.trans_le ?_) (him Y))
    rw [mul_comm (Z.centralCharge (AbelianK0.of Y)).re]
    exact mul_le_mul_of_nonneg_right hXY hY.le

/-- The central charges `Z(X)` of the subobjects `X` of `E` with `Re Z(X) < max {0, Re Z(E)}`. -/
private def leftCharges (E : C) : Set ℂ :=
  {z | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
    ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}

variable {Z}

/-- A subobject `X` of `Y` with `Re Z(X) < max {0, Re Z(Y)}` has its central charge in
`leftCharges Z Y`. -/
private lemma mem_leftCharges (i : X ⟶ Y) [Mono i]
    (h : (Z.centralCharge (AbelianK0.of X)).re < max 0 (Z.centralCharge (AbelianK0.of Y)).re) :
    Z.centralCharge (AbelianK0.of X) ∈ leftCharges Z Y :=
  ⟨h, Subobject.mk i, congrArg Z.centralCharge (AbelianK0.of_congr (Subobject.underlyingIso i))⟩

/-- The preimage in `E` of a subobject `Y` of `E / M` has central charge `Z(M) + Z(Y)`. -/
private lemma centralCharge_pullback {E : C} (M : Subobject E) (j : Y ⟶ cokernel M.arrow) :
    Z.centralCharge (AbelianK0.of (pullback j (cokernel.π M.arrow))) =
      Z.centralCharge (AbelianK0.of (M : C)) + Z.centralCharge (AbelianK0.of Y) :=
  -- The three terms of `ShortComplex.pull` are the objects in the statement, by definition.
  AbelianK0.map_of_shortExact Z.centralCharge ((cokernelSequence_shortExact M.arrow).pull j)

/-- An object `E` with finitely many central charges in `leftCharges Z E` which is not semistable
has a *maximal destabilising subobject* `M`: it is semistable of larger phase than `E`, and the
nonzero subobjects of `E / M` have smaller phase than `M`. -/
private lemma exists_isSemistable_of_finite {E : C} (hE : ¬ IsZero E) (hE' : ¬ Z.IsSemistable E)
    (h : (leftCharges Z E).Finite) :
    ∃ M : Subobject E, Z.IsSemistable (M : C) ∧ Z.phase E < Z.phase (M : C) ∧
      ∀ ⦃Y : C⦄ (j : Y ⟶ cokernel M.arrow) [Mono j], ¬ IsZero Y → Z.phase Y < Z.phase (M : C) := by
  obtain ⟨Y, i, _, hY⟩ : ∃ (Y : C) (i : Y ⟶ E), ∃ _ : Mono i, Z.phase E < Z.phase Y := by
    by_contra! hc
    exact hE' ⟨hE, fun Y i hi _ ↦ hc Y i hi⟩
  -- Among the subobjects of larger phase than `E`, `M` has the largest phase and then the largest
  -- `|Z(M)|`.
  obtain ⟨_, ⟨⟨-, M, rfl⟩, hM⟩, hmax⟩ := Set.exists_max_image
    {z ∈ leftCharges Z E | Z.phase E < z.arg / Real.pi} (fun z ↦ toLex (z.arg / Real.pi, ‖z‖))
    (h.sep _)
    ⟨_, mem_leftCharges i (Z.re_centralCharge_lt_of_phase_lt i hY), by simpa using hY⟩
  rw [← phase_apply] at hM
  replace hmax ⦃Y : C⦄ (i : Y ⟶ E) [Mono i] (hY : Z.phase E < Z.phase Y) :
      Z.phase Y < Z.phase (M : C) ∨ Z.phase Y = Z.phase (M : C) ∧
        ‖Z.centralCharge (AbelianK0.of Y)‖ ≤ ‖Z.centralCharge (AbelianK0.of (M : C))‖ := by
    simpa [Prod.Lex.toLex_le_toLex] using hmax _
      ⟨mem_leftCharges i (Z.re_centralCharge_lt_of_phase_lt i hY), by simpa using hY⟩
  have hM₀ := Z.not_isZero_of_phase_lt hM
  refine ⟨M, ⟨hM₀, fun Y i _ _ ↦ ?_⟩, hM, fun Y j _ hY ↦ not_le.1 fun hle ↦ ?_⟩
  · rcases le_or_gt (Z.phase Y) (Z.phase E) with hYE | hYE
    · exact hYE.trans hM.le
    · exact (hmax (i ≫ M.arrow) hYE).elim (·.le) (·.1.le)
  -- If `Y` has at least the phase of `M`, so has its preimage `L` in `E`. By the choice of `M` the
  -- phases agree, and then `|Z(L)| = |Z(M)| + |Z(Y)|`.
  · have hS := (cokernelSequence_shortExact M.arrow).pull j
    have hL₀ : ¬ IsZero (pullback j (cokernel.π M.arrow)) :=
      fun h₀ ↦ hY (h₀.of_epi (pullback.fst _ _))
    have hML := Z.le_phase_of_shortExact hS hL₀ (φ := Z.phase (M : C)) (fun _ ↦ le_rfl) fun _ ↦ hle
    obtain hlt | ⟨heq, hnorm⟩ := hmax (pullback.snd j (cokernel.π M.arrow)) (hM.trans_le hML)
    · exact hlt.not_ge hML
    have hYM : Z.phase (M : C) = Z.phase Y :=
      heq.symm.trans ((Z.phase_eq_phase_iff_of_shortExact hS hM₀ hY).1 heq.symm)
    rw [phase_apply, phase_apply, div_left_inj₀ Real.pi_ne_zero] at hYM
    rw [centralCharge_pullback, Complex.norm_add_eq hYM] at hnorm
    exact hnorm.not_gt
      (lt_add_of_pos_right _ (norm_pos_iff.2 (mt Z.centralCharge_eq_zero_iff.1 hY)))

/-- Let `M` be a subobject of `E` of larger phase than `E`. Adding `Z(M)` maps `0` and
`leftCharges Z (E / M)` to nonzero elements of `leftCharges Z E`. So if `leftCharges Z E` is finite,
then `leftCharges Z (E / M)` is finite and has fewer nonzero elements. -/
private lemma finite_leftCharges_cokernel {E : C} (M : Subobject E)
    (hEM : Z.phase E < Z.phase (M : C)) (h : (leftCharges Z E).Finite) :
    (leftCharges Z (cokernel M.arrow)).Finite ∧
      (insert 0 (leftCharges Z (cokernel M.arrow))).ncard < (insert 0 (leftCharges Z E)).ncard := by
  have hM := Z.not_isZero_of_phase_lt hEM
  have hMre := Z.re_centralCharge_lt_of_phase_lt M.arrow hEM
  have hEre := congrArg Complex.re
    (congrArg Z.centralCharge (AbelianK0.of_eq_add_of_cokernel M.arrow))
  rw [map_add, Complex.add_re] at hEre
  have hsub : (Z.centralCharge (AbelianK0.of (M : C)) + ·) ''
      insert 0 (leftCharges Z (cokernel M.arrow)) ⊆ leftCharges Z E := by
    rintro _ ⟨w, rfl | ⟨hw, S, rfl⟩, rfl⟩
    · simpa using mem_leftCharges M.arrow hMre
    · simp only [← centralCharge_pullback M S.arrow]
      refine mem_leftCharges (pullback.snd S.arrow (cokernel.π M.arrow)) ?_
      rw [centralCharge_pullback, Complex.add_re]
      rcases lt_max_iff.1 hw with hw | hw
      · linarith
      · exact lt_max_of_lt_right (by linarith)
  have h0 : (0 : ℂ) ∉ (Z.centralCharge (AbelianK0.of (M : C)) + ·) ''
      insert 0 (leftCharges Z (cokernel M.arrow)) := by
    rintro ⟨w, rfl | ⟨-, S, rfl⟩, hw⟩
    · exact hM (Z.centralCharge_eq_zero_iff.1 (by simpa using hw))
    · simp only [← centralCharge_pullback M S.arrow, centralCharge_eq_zero_iff] at hw
      let i : (M : C) ⟶ pullback S.arrow (cokernel.π M.arrow) := pullback.lift 0 M.arrow (by simp)
      have : Mono i := mono_of_mono_fac (pullback.lift_snd _ _ _)
      exact hM (hw.of_mono i)
  have hinj := add_right_injective (Z.centralCharge (AbelianK0.of (M : C)))
  refine ⟨((h.subset hsub).of_finite_image hinj.injOn).subset (Set.subset_insert _ _), ?_⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_lt_ncard ((Set.ssubset_insert h0).trans_subset (Set.insert_subset_insert hsub))
    (h.insert 0)

/-- **Bayer, Corollary 3.6.** An object `E` has a Harder–Narasimhan filtration if its subobjects `X`
with `Re Z(X) < max {0, Re Z(E)}` have only finitely many central charges. -/
theorem nonempty_hnFiltration_of_finite (E : C)
    (h : {z : ℂ | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
      ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Nonempty (Z.HNFiltration E) := by
  -- The set in the statement is `leftCharges Z E`, by definition.
  change (leftCharges Z E).Finite at h
  induction hn : (insert 0 (leftCharges Z E)).ncard using Nat.strong_induction_on
    generalizing E with | _ n ih
  by_cases hE : IsZero E
  · exact ⟨.ofIsZero hE⟩
  by_cases hE' : Z.IsSemistable E
  · exact ⟨.single hE'⟩
  obtain ⟨M, hM, hEM, hmax⟩ := exists_isSemistable_of_finite hE hE' h
  obtain ⟨hfin, hlt⟩ := finite_leftCharges_cokernel M hEM h
  obtain ⟨G⟩ := ih _ (hlt.trans_eq hn) (cokernel M.arrow) hfin rfl
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition M.arrow)).ShortExact :=
    cokernelSequence_shortExact _
  refine ⟨.ofShortExact hS (.single hM) G (fun _ _ e _ _ ↦ Z.phase_eq_of_iso e) fun i hi j hj ↦ ?_⟩
  rw [Abelian.HNFiltration.phase_factor_eq_of_isSemistable _ hM hi]
  obtain ⟨m, _⟩ := G.exists_mono_factor_zero
  exact (G.phase_factor_le (Nat.zero_le j) hj).trans_lt
    (hmax m (G.isSemistable_factor 0 (by omega)).not_isZero)

/-- **Bayer, Corollary 3.6**, for all objects. A stability function `Z` has the Harder–Narasimhan
property if, for every object `E`, the subobjects `X` of `E` with `Re Z(X) < max {0, Re Z(E)}` have
only finitely many central charges. -/
theorem hasHNProperty_of_finite
    (h : ∀ E : C, {z : ℂ | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
      ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Z.HasHNProperty :=
  ⟨fun E ↦ nonempty_hnFiltration_of_finite E (h E)⟩

end CategoryTheory.StabilityFunction
