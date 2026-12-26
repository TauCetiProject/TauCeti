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
filtration if its subobjects of larger phase than `E` have only finitely many central charges. This
is the case of Bayer's Proposition 3.3 in which only finitely many of the points `Z(X)` lie to the
left of the line through `0` and `Z(E)`. A subobject `X` of larger phase than `E` has
`Re Z(X) < max {0, Re Z(E)}`, so Bayer's Corollary 3.6 follows, for central charges in place of
classes in a lattice `Λ`. Bayer applies the corollary to a deformation of the central charge of a
stability condition with the heart `P((0, 1])` kept fixed, where the support property bounds the
classes of the subobjects in question (Bayer, Lemma 5.6).

## Main results

* `CategoryTheory.StabilityFunction.nonempty_hnFiltration_of_finite_phase_lt`: an object has a
  Harder–Narasimhan filtration if its subobjects of larger phase have finitely many central charges.
* `CategoryTheory.StabilityFunction.re_centralCharge_lt_of_phase_lt`: `Re Z(X) < max {0, Re Z(Y)}`
  for a subobject `X` of `Y` of larger phase.
* `CategoryTheory.StabilityFunction.nonempty_hnFiltration_of_finite`: Bayer's Corollary 3.6, the
  criterion for the subobjects `X` of `E` with `Re Z(X) < max {0, Re Z(E)}`.
* `CategoryTheory.StabilityFunction.hasHNProperty_of_finite`: the Harder–Narasimhan property, if
  every object satisfies the condition of Bayer's Corollary 3.6.

## Implementation notes

Bayer's Proposition 3.3 is about the Harder–Narasimhan polygon of `E`, the convex hull of the
central charges of the subobjects of `E`. Here the filtration is built from its first step. If `E`
is nonzero and not semistable, let `M` be a subobject with the largest phase and, among those, the
largest `|Z(M)|`. It is semistable, and the nonzero subobjects of `E / M` have smaller phase than
`M`. The preimage in `E` of a subobject of `E / M` of larger phase than `E / M` has larger phase
than `E`, so adding `Z(M)` maps the central charges that count for `E / M` to those that count for
`E`. It does not reach `Z(M)` itself, so the recursion on `E / M` ends.

Bridgeland's Proposition 2.4 (`CategoryTheory.StabilityFunction.hasHNProperty_of_wellFounded`) has
conditions on every object, so it gives only the statement for all objects at once.

## References

* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Proposition 3.3, Corollary 3.6 and Lemma 5.6.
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
  by_contra! hc
  obtain ⟨h₀, hre⟩ := max_le_iff.1 hc
  rw [sub_nonneg, mul_comm (Complex.re _)] at hdet
  exact hdet ((mul_le_mul_of_nonneg_left hre (him X)).trans (mul_le_mul_of_nonneg_right hXY h₀))

/-- The central charges `Z(X)` of the subobjects `X` of `E` of larger phase than `E`. -/
private def destabilizingCharges (E : C) : Set ℂ :=
  {z | ∃ X : Subobject E, Z.phase E < Z.phase (X : C) ∧ Z.centralCharge (AbelianK0.of (X : C)) = z}

variable {Z}

/-- A subobject `X` of `Y` of larger phase than `Y` has its central charge in
`destabilizingCharges Z Y`. -/
private lemma mem_destabilizingCharges (i : X ⟶ Y) [Mono i] (h : Z.phase Y < Z.phase X) :
    Z.centralCharge (AbelianK0.of X) ∈ destabilizingCharges Z Y :=
  ⟨Subobject.mk i, by rwa [Z.phase_eq_of_iso (Subobject.underlyingIso i)],
    congrArg Z.centralCharge (AbelianK0.of_congr (Subobject.underlyingIso i))⟩

/-- The preimage in `E` of a subobject `Y` of `E / M` has central charge `Z(M) + Z(Y)`. -/
private lemma centralCharge_pullback {E : C} (M : Subobject E) (j : Y ⟶ cokernel M.arrow) :
    Z.centralCharge (AbelianK0.of (pullback j (cokernel.π M.arrow))) =
      Z.centralCharge (AbelianK0.of (M : C)) + Z.centralCharge (AbelianK0.of Y) :=
  -- The three terms of `ShortComplex.pull` are the objects in the statement, by definition.
  AbelianK0.map_of_shortExact Z.centralCharge ((cokernelSequence_shortExact M.arrow).pull j)

/-- An object `E` with finitely many central charges in `destabilizingCharges Z E` which is not
semistable has a *maximal destabilising subobject* `M`: it is semistable of larger phase than `E`,
and the nonzero subobjects of `E / M` have smaller phase than `M`. -/
private lemma exists_isSemistable_of_finite {E : C} (hE : ¬ IsZero E) (hE' : ¬ Z.IsSemistable E)
    (h : (destabilizingCharges Z E).Finite) :
    ∃ M : Subobject E, Z.IsSemistable (M : C) ∧ Z.phase E < Z.phase (M : C) ∧
      ∀ ⦃Y : C⦄ (j : Y ⟶ cokernel M.arrow) [Mono j], ¬ IsZero Y → Z.phase Y < Z.phase (M : C) := by
  obtain ⟨Y, i, _, hY⟩ : ∃ (Y : C) (i : Y ⟶ E), ∃ _ : Mono i, Z.phase E < Z.phase Y := by
    by_contra! hc
    exact hE' ⟨hE, fun Y i hi _ ↦ hc Y i hi⟩
  -- Among the subobjects of larger phase than `E`, `M` has the largest phase and then the largest
  -- `|Z(M)|`.
  obtain ⟨_, ⟨M, hM, rfl⟩, hmax⟩ := Set.exists_max_image (destabilizingCharges Z E)
    (fun z ↦ toLex (z.arg / Real.pi, ‖z‖)) h ⟨_, mem_destabilizingCharges i hY⟩
  replace hmax ⦃Y : C⦄ (i : Y ⟶ E) [Mono i] (hY : Z.phase E < Z.phase Y) :
      Z.phase Y < Z.phase (M : C) ∨ Z.phase Y = Z.phase (M : C) ∧
        ‖Z.centralCharge (AbelianK0.of Y)‖ ≤ ‖Z.centralCharge (AbelianK0.of (M : C))‖ := by
    simpa [Prod.Lex.toLex_le_toLex] using hmax _ (mem_destabilizingCharges i hY)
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

/-- The quotient of `Y` by a subobject `X` of larger phase is nonzero, of smaller phase than
`Y`. -/
private lemma phase_cokernel_lt (i : X ⟶ Y) [Mono i] (h : Z.phase Y < Z.phase X) :
    ¬ IsZero (cokernel i) ∧ Z.phase (cokernel i) < Z.phase Y := by
  have hi := cokernelSequence_shortExact i
  have hQ : ¬ IsZero (cokernel i) := fun h₀ ↦ by
    have : IsIso i := hi.isIso_f_iff.2 h₀
    exact h.ne' (Z.phase_eq_of_iso (asIso i))
  -- The terms of `ShortComplex.cokernelSequence i` are `X`, `Y` and `cokernel i`, by definition.
  exact ⟨hQ, (lt_iff_lt_of_le_iff_le (Z.phase_le_phase_iff_of_shortExact hi hQ)).1 h⟩

/-- Let `M` be a subobject of `E` of larger phase than `E`. Adding `Z(M)` maps
`destabilizingCharges Z (E / M)` into `destabilizingCharges Z E` and does not reach `Z(M)`. So if
`destabilizingCharges Z E` is finite, then `destabilizingCharges Z (E / M)` is finite and
smaller. -/
private lemma finite_destabilizingCharges_cokernel {E : C} (M : Subobject E)
    (hEM : Z.phase E < Z.phase (M : C)) (h : (destabilizingCharges Z E).Finite) :
    (destabilizingCharges Z (cokernel M.arrow)).Finite ∧
      (destabilizingCharges Z (cokernel M.arrow)).ncard < (destabilizingCharges Z E).ncard := by
  have hinj := add_right_injective (Z.centralCharge (AbelianK0.of (M : C)))
  have hsub : (Z.centralCharge (AbelianK0.of (M : C)) + ·) ''
      destabilizingCharges Z (cokernel M.arrow) ⊂ destabilizingCharges Z E := by
    refine (Set.ssubset_iff_of_subset ?_).2 ⟨_, ⟨M, hEM, rfl⟩, ?_⟩
    · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      -- The preimage of `S` in `E` is the kernel of `E ⟶ (E / M) / S`, whose target has smaller
      -- phase than `E`.
      let p := cokernel.π M.arrow ≫ cokernel.π S.arrow
      obtain ⟨hQ, hlt⟩ := phase_cokernel_lt S.arrow hS
      have hp := (lt_iff_lt_of_le_iff_le
        (Z.phase_le_phase_iff_of_shortExact (kernelSequence_shortExact p) hQ)).2
          (hlt.trans (phase_cokernel_lt M.arrow hEM).2)
      convert mem_destabilizingCharges (kernel.ι p) hp using 1
      have h₁ := congrArg Z.centralCharge (AbelianK0.of_eq_add_of_cokernel M.arrow)
      have h₂ := congrArg Z.centralCharge (AbelianK0.of_eq_add_of_cokernel S.arrow)
      have h₃ := congrArg Z.centralCharge (AbelianK0.of_eq_of_kernel_add p)
      rw [map_add] at h₁ h₂ h₃
      linear_combination h₃ - h₁ - h₂
    · rintro ⟨_, ⟨S, hS, rfl⟩, h₀⟩
      exact Z.not_isZero_of_phase_lt hS (Z.centralCharge_eq_zero_iff.1 (add_eq_left.1 h₀))
  exact ⟨(h.subset hsub.subset).of_finite_image hinj.injOn,
    (Set.ncard_image_of_injective _ hinj).symm.trans_lt (Set.ncard_lt_ncard hsub h)⟩

/-- An object `E` has a Harder–Narasimhan filtration if its subobjects of larger phase than `E` have
only finitely many central charges. -/
theorem nonempty_hnFiltration_of_finite_phase_lt (E : C)
    (h : {z : ℂ | ∃ X : Subobject E, Z.phase E < Z.phase (X : C) ∧
      Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Nonempty (Z.HNFiltration E) := by
  -- The set in the statement is `destabilizingCharges Z E`, by definition.
  change (destabilizingCharges Z E).Finite at h
  induction hn : (destabilizingCharges Z E).ncard using Nat.strong_induction_on
    generalizing E with | _ n ih
  by_cases hE : IsZero E
  · exact ⟨.ofIsZero hE⟩
  by_cases hE' : Z.IsSemistable E
  · exact ⟨.single hE'⟩
  obtain ⟨M, hM, hEM, hmax⟩ := exists_isSemistable_of_finite hE hE' h
  obtain ⟨hfin, hlt⟩ := finite_destabilizingCharges_cokernel M hEM h
  obtain ⟨G⟩ := ih _ (hlt.trans_eq hn) (cokernel M.arrow) hfin rfl
  -- This is `ShortComplex.cokernelSequence`, unfolded to show its objects.
  have hS : (ShortComplex.mk _ _ (cokernel.condition M.arrow)).ShortExact :=
    cokernelSequence_shortExact _
  refine ⟨.ofShortExact hS (.single hM) G (fun _ _ e _ _ ↦ Z.phase_eq_of_iso e) fun i hi j hj ↦ ?_⟩
  rw [Abelian.HNFiltration.phase_factor_eq_of_isSemistable _ hM hi]
  obtain ⟨m, _⟩ := G.exists_mono_factor_zero
  exact (G.phase_factor_le (Nat.zero_le j) hj).trans_lt
    (hmax m (G.isSemistable_factor 0 (by omega)).not_isZero)

/-- **Bayer, Corollary 3.6.** An object `E` has a Harder–Narasimhan filtration if its subobjects `X`
with `Re Z(X) < max {0, Re Z(E)}` have only finitely many central charges. -/
theorem nonempty_hnFiltration_of_finite (E : C)
    (h : {z : ℂ | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
      ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Nonempty (Z.HNFiltration E) := by
  refine nonempty_hnFiltration_of_finite_phase_lt E (h.subset ?_)
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨Z.re_centralCharge_lt_of_phase_lt X.arrow hX, X, rfl⟩

/-- **Bayer, Corollary 3.6**, for all objects. A stability function `Z` has the Harder–Narasimhan
property if, for every object `E`, the subobjects `X` of `E` with `Re Z(X) < max {0, Re Z(E)}` have
only finitely many central charges. -/
theorem hasHNProperty_of_finite
    (h : ∀ E : C, {z : ℂ | z.re < max 0 (Z.centralCharge (AbelianK0.of E)).re ∧
      ∃ X : Subobject E, Z.centralCharge (AbelianK0.of (X : C)) = z}.Finite) :
    Z.HasHNProperty :=
  ⟨fun E ↦ nonempty_hnFiltration_of_finite E (h E)⟩

end CategoryTheory.StabilityFunction
