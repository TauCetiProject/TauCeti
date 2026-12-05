/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Star.Free
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# The multidegree grading on the free algebra and the half quantum algebra

Assigning each simple generator `θᵢ` (`i ∈ I`) the degree `Finsupp.single i 1` in `I →₀ ℕ`
equips the free algebra `T = R⟨θᵢ : i ∈ I⟩` with its canonical `I →₀ ℕ`-grading `freeGrading R I`.
Each homogeneous piece is finitely generated over `R` by words of that multidegree, the
degree-zero piece consists of the scalars, and distinct multidegrees are orthogonal under
Lusztig's bilinear form `freePairing χ`.

For any symmetric parameter matrix `χ : I → I → R`, orthogonality implies that the radical
`halfIdeal χ hχ` is a homogeneous two-sided ideal of `T`. The `I →₀ ℕ`-grading therefore descends
to `halfGrading χ hχ` on the half quantum algebra `f = Half χ hχ`, with each homogeneous piece
finitely generated, `halfGrading χ hχ 0` identified with `R` via the augmentation
`halfAugmentation`, distinct multidegrees orthogonal under `halfPairing χ hχ`, and
`halfPairing χ hχ` nondegenerate (hence symmetric and separating) on every homogeneous component.

## Main definitions

* `TauCeti.freeGrading R I`: the `I →₀ ℕ`-grading on `FreeAlgebra R I` giving `ι R i` degree
  `Finsupp.single i 1`.
* `TauCeti.halfGrading χ hχ`: the descended `I →₀ ℕ`-grading on `Half χ hχ`.
* `TauCeti.halfMkGraded χ hχ`: the canonical quotient map `freeGrading R I →ₐᵍ[R] halfGrading χ hχ`.
* `TauCeti.halfGradingZeroEquiv χ hχ`: the linear equivalence `halfGrading χ hχ 0 ≃ₗ[R] R`.

## Main results

* `TauCeti.isInternal_freeGrading`, `TauCeti.isInternal_halfGrading`: internal direct-sum
  decompositions and `GradedAlgebra` instances for `freeGrading R I` and `halfGrading χ hχ`.
* `TauCeti.instModuleFiniteFreeGrading`, `TauCeti.instModuleFiniteHalfGrading`: every homogeneous
  component of `T` and of `f` is a finitely generated `R`-module.
* `TauCeti.freePairing_eq_zero_of_ne`, `TauCeti.halfPairing_eq_zero_of_ne`: distinct multidegrees
  are orthogonal under `freePairing` and `halfPairing`.
* `TauCeti.isHomogeneous_halfIdeal`: the radical ideal `halfIdeal χ hχ` is homogeneous.
* `TauCeti.halfPairing_restrict_nondegenerate`: `halfPairing χ hχ` restricts to a symmetric
  nondegenerate bilinear form on each homogeneous component `halfGrading χ hχ β`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

open DirectSum FreeAlgebra
open scoped DirectSum

namespace TauCeti

/-! ### The multidegree grading on `FreeAlgebra` -/

section FreeGrading

variable (R I : Type*) [CommSemiring R]

/-- The `I →₀ ℕ`-grading on `FreeAlgebra R I` giving each generator `ι R i` degree
`Finsupp.single i 1`. -/
def freeGrading (β : I →₀ ℕ) : Submodule R (FreeAlgebra R I) :=
  TauCeti.GradedAlgebra.wordSpan R (FreeAlgebra.ι R) (fun i => Finsupp.single i 1) β

theorem freeGrading_def (β : I →₀ ℕ) :
    freeGrading R I β =
      TauCeti.GradedAlgebra.wordSpan R (FreeAlgebra.ι R) (fun i => Finsupp.single i 1) β :=
  (rfl)

variable {R I}

/-- A word in the generators lies in the `freeGrading` piece of its multidegree. -/
theorem prod_mem_freeGrading (l : List I) :
    (l.map (FreeAlgebra.ι R)).prod ∈ freeGrading R I (l.map fun i => Finsupp.single i 1).sum :=
  TauCeti.GradedAlgebra.prod_mem_wordSpan _ _ l

/-- A word in the generators whose multidegree is `β` lies in `freeGrading R I β`. -/
theorem prod_mem_freeGrading_of_eq {β : I →₀ ℕ} {l : List I}
    (hl : (l.map fun i => Finsupp.single i 1).sum = β) :
    (l.map (FreeAlgebra.ι R)).prod ∈ freeGrading R I β :=
  TauCeti.GradedAlgebra.prod_mem_wordSpan_of_eq hl

/-- Each generator `ι R i` lies in `freeGrading R I (Finsupp.single i 1)`. -/
theorem ι_mem_freeGrading (i : I) :
    FreeAlgebra.ι R i ∈ freeGrading R I (Finsupp.single i 1) :=
  TauCeti.GradedAlgebra.mem_wordSpan_self _ _ i

/-- Structural induction on `freeGrading R I β` from words of multidegree `β`. -/
@[elab_as_elim]
theorem freeGrading_induction {β : I →₀ ℕ} {x : FreeAlgebra R I}
    {P : (x : FreeAlgebra R I) → x ∈ freeGrading R I β → Prop}
    (hx : x ∈ freeGrading R I β)
    (word : ∀ l : List I, (hl : (l.map fun i => Finsupp.single i 1).sum = β) →
      P (l.map (FreeAlgebra.ι R)).prod (prod_mem_freeGrading_of_eq hl))
    (zero : P 0 (Submodule.zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (Submodule.add_mem _ hx hy))
    (smul : ∀ (r : R) x hx, P x hx → P (r • x) (Submodule.smul_mem _ r hx)) : P x hx :=
  TauCeti.GradedAlgebra.wordSpan_induction hx word zero add smul

variable (R I) in
/-- Multiplication adds multidegrees on `FreeAlgebra R I`. -/
instance instGradedMonoidFreeGrading : SetLike.GradedMonoid (freeGrading R I) :=
  inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.GradedAlgebra.wordSpan R (FreeAlgebra.ι R) (fun i => Finsupp.single i 1)))

private theorem list_eq_nil_of_sum_single_eq_zero {l : List I}
    (hl : (l.map fun i => Finsupp.single i 1).sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons i l' =>
    have h0 := DFunLike.congr_fun hl i
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply,
      Pi.zero_apply, Finsupp.single_eq_same] at h0
    omega

/-- The degree-zero piece of `freeGrading R I` consists exactly of the scalars. -/
theorem freeGrading_zero :
    freeGrading R I 0 = LinearMap.range (Algebra.linearMap R (FreeAlgebra R I)) := by
  refine le_antisymm ?_ ?_
  · rw [freeGrading_def, TauCeti.GradedAlgebra.wordSpan_le_iff]
    intro l hl
    rw [list_eq_nil_of_sum_single_eq_zero hl, List.map_nil, List.prod_nil]
    exact ⟨(1 : R), by simp⟩
  · rintro _ ⟨r, rfl⟩
    simpa only [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] using
      Submodule.smul_mem _ r (SetLike.one_mem_graded (freeGrading R I))

/-- Every homogeneous element of nonzero multidegree has zero constant term. -/
theorem algebraMapInv_eq_zero_of_mem_freeGrading {β : I →₀ ℕ} (hβ : β ≠ 0)
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    (algebraMapInv x : R) = 0 := by
  induction hx using freeGrading_induction with
  | word l hl =>
    cases l with
    | nil => exact absurd hl.symm hβ
    | cons i l' => simp [algebraMapInv_ι]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul r _ _ ha => simp [ha]

private theorem star_list_prod_ι (l : List I) :
    star (l.map (FreeAlgebra.ι R)).prod = (l.reverse.map (FreeAlgebra.ι R)).prod := by
  induction l with
  | nil => simp
  | cons i t ih => simp [ih]

/-- Word reversal preserves every multidegree piece of `FreeAlgebra R I`. -/
theorem star_mem_freeGrading {β : I →₀ ℕ} {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    star x ∈ freeGrading R I β := by
  induction hx using freeGrading_induction with
  | word l hl =>
    rw [star_list_prod_ι]
    exact prod_mem_freeGrading_of_eq (R := R) (l := l.reverse)
      (by simpa [List.map_reverse] using hl)
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => simpa only [star_add] using add_mem ha hb
  | smul r _ _ ha => simpa only [FreeAlgebra.star_smul] using Submodule.smul_mem _ r ha

/-- Diagonal scaling acts on the degree-`β` piece by `β.prod fun i n => c i ^ n`. -/
theorem freeHalfScale_of_mem_freeGrading (c : I → R) {β : I →₀ ℕ} {x : FreeAlgebra R I}
    (hx : x ∈ freeGrading R I β) :
    freeHalfScale c x = (β.prod fun i n => c i ^ n) • x := by
  induction hx using freeGrading_induction with
  | word l hl =>
    have hprod (t : List I) :
        freeHalfScale c (t.map (FreeAlgebra.ι R)).prod =
          ((t.map fun i => Finsupp.single i 1).sum.prod fun i n => c i ^ n) •
            (t.map (FreeAlgebra.ι R)).prod := by
      induction t with
      | nil => simp
      | cons i t ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, freeHalfScale_ι, ih,
          smul_mul_smul_comm]
        congr 1
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp [pow_one]
    simpa only [hl] using hprod l
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb, smul_add]
  | smul r _ _ ha => rw [map_smul, ha, smul_comm]

/-- Diagonal scaling preserves every multidegree piece of `FreeAlgebra R I`. -/
theorem freeHalfScale_mem_freeGrading (c : I → R) {β : I →₀ ℕ} {x : FreeAlgebra R I}
    (hx : x ∈ freeGrading R I β) :
    freeHalfScale c x ∈ freeGrading R I β := by
  rw [freeHalfScale_of_mem_freeGrading c hx]
  exact Submodule.smul_mem _ _ hx

/-- Every multidegree piece `freeGrading R I β` is a finitely generated `R`-module. -/
instance instModuleFiniteFreeGrading (β : I →₀ ℕ) :
    Module.Finite R (freeGrading R I β) := by
  classical
  have hlists : ∀ n : ℕ, Set.Finite {l : List I | l.length = n ∧ ∀ i ∈ l, i ∈ β.support} := by
    intro n
    induction n with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) ?_
      intro l ⟨hlen, _⟩
      exact List.length_eq_zero_iff.mp hlen
    | succ n ih =>
      refine Set.Finite.subset
        (((β.support.finite_toSet).prod ih).image fun p : I × List I => p.1 :: p.2) ?_
      rintro l ⟨hlen, hl⟩
      cases l with
      | nil => simp at hlen
      | cons i t =>
        exact ⟨⟨i, t⟩, ⟨hl i (by simp), by simp_all⟩, rfl⟩
  have hlen_sum : ∀ t : List I,
      t.length = (t.map fun i => Finsupp.single i 1).sum.sum fun _ k => k := by
    intro t
    induction t with
    | nil => simp
    | cons i t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ← ih]
      omega
  have hmem_sum : ∀ t : List I, ∀ i ∈ t,
      (t.map fun j => Finsupp.single j 1).sum i ≠ 0 := by
    intro t i hi
    induction t with
    | nil => simp at hi
    | cons j t ih =>
      simp only [List.mem_cons] at hi
      rcases hi with rfl | ht
      · simp
      · simp [ih ht]
  have hfin : Set.Finite {a : FreeAlgebra R I |
      ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = β ∧
        (l.map (FreeAlgebra.ι R)).prod = a} := by
    refine Set.Finite.subset ((hlists (β.sum fun _ k => k)).image
      fun l : List I => (l.map (FreeAlgebra.ι R)).prod) ?_
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨l, ⟨?_, ?_⟩, rfl⟩
    · rw [← hl, hlen_sum]
    · intro i hi
      rw [Finsupp.mem_support_iff, ← hl]
      exact hmem_sum l i hi
  rw [freeGrading_def, TauCeti.GradedAlgebra.wordSpan_def]
  exact Module.Finite.span_of_finite R hfin

section InternalAndSkew

variable [DecidableEq I]

private def freeDecomposeAlgHom (R I : Type*) [CommSemiring R] [DecidableEq I] :
    FreeAlgebra R I →ₐ[R] ⨁ β : (I →₀ ℕ), freeGrading R I β :=
  FreeAlgebra.lift R fun i =>
    DirectSum.of (fun β => freeGrading R I β) (Finsupp.single i 1) ⟨ι R i, ι_mem_freeGrading i⟩

@[simp]
private theorem freeDecomposeAlgHom_ι (i : I) :
    freeDecomposeAlgHom R I (ι R i) =
      DirectSum.of (fun β => freeGrading R I β) (Finsupp.single i 1) ⟨ι R i, ι_mem_freeGrading i⟩ :=
  FreeAlgebra.lift_ι_apply _ _

variable (R I) in
/-- `freeGrading R I` forms an internal direct-sum decomposition of `FreeAlgebra R I`. -/
theorem isInternal_freeGrading : DirectSum.IsInternal (freeGrading R I) := by
  have hcoe : (DirectSum.coeAlgHom (freeGrading R I)).comp (freeDecomposeAlgHom R I) =
      AlgHom.id R _ := by
    ext i
    simp
  have hf (i : I) :
      freeDecomposeAlgHom R I (ι R i) ∈
        DirectSum.summand R (fun β => ↥(freeGrading R I β)) (Finsupp.single i 1) := by
    rw [freeDecomposeAlgHom_ι]
    exact DirectSum.of_mem_summand (R := R) _ _
  let := GradedAlgebra.ofAlgHom (freeGrading R I) (freeDecomposeAlgHom R I) hcoe fun _ x =>
    TauCeti.GradedAlgebra.algHom_apply_of_mem_wordSpan (freeDecomposeAlgHom R I)
      (AlgHom.congr_fun hcoe) hf x.property
  exact DirectSum.Decomposition.isInternal (freeGrading R I)

variable (R I) in
/-- `FreeAlgebra R I` is internally `(I →₀ ℕ)`-graded by `freeGrading R I`. -/
instance instGradedAlgebraFreeGrading : GradedAlgebra (freeGrading R I) :=
  (isInternal_freeGrading R I).gradedAlgebra

/-- If `x ∈ freeGrading R I β` with `β i = 0`, then `freeRemove χ i x = 0`. -/
theorem freeRemove_eq_zero_of_apply_eq_zero (χ : I → I → R) {i : I} {β : I →₀ ℕ}
    (hβ : β i = 0) {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    freeRemove χ i x = 0 := by
  induction hx using freeGrading_induction with
  | word l hl =>
    induction l generalizing β with
    | nil => simp
    | cons j l' ih =>
      simp only [List.map_cons, List.sum_cons] at hl
      have hne : i ≠ j := by
        rintro rfl
        have := DFunLike.congr_fun hl i
        simp [hβ] at this
      have hl' : (l'.map fun k => Finsupp.single k 1).sum i = 0 := by
        have h := DFunLike.congr_fun hl i
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne, zero_add, hβ] at h
        exact h
      simp only [List.map_cons, List.prod_cons, freeRemove_ι_mul, hne, ↓reduceIte, zero_add,
        ih hl' rfl, mul_zero, smul_zero]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul r _ _ ha => simp [ha]

/-- The left skew derivative `freeRemove χ i` maps `freeGrading R I β` into
`freeGrading R I (β - Finsupp.single i 1)` when `β i ≠ 0`. -/
theorem freeRemove_mem_freeGrading_sub (χ : I → I → R) {i : I} {β : I →₀ ℕ} (hβ : β i ≠ 0)
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    freeRemove χ i x ∈ freeGrading R I (β - Finsupp.single i 1) := by
  induction hx using freeGrading_induction with
  | word l hl =>
    induction l generalizing β with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at hl
      exact absurd (hl ▸ rfl) hβ
    | cons j l' ih =>
      simp only [List.map_cons, List.sum_cons] at hl
      simp only [List.map_cons, List.prod_cons, freeRemove_ι_mul]
      set γ := (l'.map fun k => Finsupp.single k 1).sum
      refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
      · split_ifs with hij
        · subst hij
          have hsub : β - Finsupp.single i 1 = γ := by
            ext k
            have := DFunLike.congr_fun hl k
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at this ⊢
            omega
          exact hsub ▸ prod_mem_freeGrading l'
        · exact zero_mem _
      · by_cases hγ : γ i = 0
        · rw [freeRemove_eq_zero_of_apply_eq_zero χ hγ (prod_mem_freeGrading l'), mul_zero]
          exact zero_mem _
        · have hadd : Finsupp.single j 1 + (γ - Finsupp.single i 1) = β - Finsupp.single i 1 := by
            ext k
            have hlk := DFunLike.congr_fun hl k
            simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hlk ⊢
            by_cases hki : k = i
            · subst hki
              have hpos : 0 < γ k := Nat.pos_of_ne_zero hγ
              by_cases hkj : j = k
              · subst hkj
                simp only [Finsupp.single_eq_same] at hlk ⊢
                omega
              · simp only [Finsupp.single_eq_of_ne (Ne.symm hkj), zero_add,
                  Finsupp.single_eq_same] at hlk ⊢
                omega
            · simp only [Finsupp.single_eq_of_ne hki, tsub_zero] at hlk ⊢
              omega
          exact hadd ▸ SetLike.mul_mem_graded (ι_mem_freeGrading j) (ih hγ rfl)
  | zero => simp [zero_mem]
  | add _ _ _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul r _ _ ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- The left skew derivative `freeRemove χ i` maps degree `Finsupp.single i 1 + β` into
degree `β`. -/
theorem freeRemove_mem_freeGrading (χ : I → I → R) (i : I) {β : I →₀ ℕ}
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I (Finsupp.single i 1 + β)) :
    freeRemove χ i x ∈ freeGrading R I β := by
  have hne : (Finsupp.single i 1 + β : I →₀ ℕ) i ≠ 0 := by simp
  have h := freeRemove_mem_freeGrading_sub χ hne hx
  rwa [add_tsub_cancel_left] at h

/-- If `x ∈ freeGrading R I β` with `β i = 0`, then `freeRemoveRight χ i x = 0`. -/
theorem freeRemoveRight_eq_zero_of_apply_eq_zero (χ : I → I → R) {i : I} {β : I →₀ ℕ}
    (hβ : β i = 0) {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    freeRemoveRight χ i x = 0 := by
  rw [freeRemoveRight_eq_star, freeRemove_eq_zero_of_apply_eq_zero χ hβ (star_mem_freeGrading hx),
    star_zero]

/-- The right skew derivative `freeRemoveRight χ i` maps `freeGrading R I β` into
`freeGrading R I (β - Finsupp.single i 1)` when `β i ≠ 0`. -/
theorem freeRemoveRight_mem_freeGrading_sub (χ : I → I → R) {i : I} {β : I →₀ ℕ} (hβ : β i ≠ 0)
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) :
    freeRemoveRight χ i x ∈ freeGrading R I (β - Finsupp.single i 1) := by
  rw [freeRemoveRight_eq_star]
  exact star_mem_freeGrading (freeRemove_mem_freeGrading_sub χ hβ (star_mem_freeGrading hx))

/-- The right skew derivative `freeRemoveRight χ i` maps degree `Finsupp.single i 1 + β` into
degree `β`. -/
theorem freeRemoveRight_mem_freeGrading (χ : I → I → R) (i : I) {β : I →₀ ℕ}
    {x : FreeAlgebra R I} (hx : x ∈ freeGrading R I (Finsupp.single i 1 + β)) :
    freeRemoveRight χ i x ∈ freeGrading R I β := by
  have hne : (Finsupp.single i 1 + β : I →₀ ℕ) i ≠ 0 := by simp
  have h := freeRemoveRight_mem_freeGrading_sub χ hne hx
  rwa [add_tsub_cancel_left] at h

/-- **Orthogonality of distinct multidegrees**: `freePairing χ` vanishes on homogeneous elements of
different multidegrees. -/
theorem freePairing_eq_zero_of_ne (χ : I → I → R) {β γ : I →₀ ℕ} (hβγ : β ≠ γ)
    {x y : FreeAlgebra R I} (hx : x ∈ freeGrading R I β) (hy : y ∈ freeGrading R I γ) :
    freePairing χ x y = 0 := by
  induction hx using freeGrading_induction generalizing γ y with
  | word l hl =>
    induction l generalizing β γ y with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil] at hl ⊢
      subst hl
      rw [freePairing_one_left, algebraMapInv_eq_zero_of_mem_freeGrading hβγ.symm hy]
    | cons i l' ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, freePairing_ι_mul_left] at hl ⊢
      by_cases hγ : γ i = 0
      · rw [freeRemove_eq_zero_of_apply_eq_zero χ hγ hy, map_zero]
      · refine ih rfl ?_ (freeRemove_mem_freeGrading_sub χ hγ hy)
        intro heq
        apply hβγ
        rw [← hl, heq]
        ext k
        simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hki : k = i
        · subst hki
          have hpos : 0 < γ k := Nat.pos_of_ne_zero hγ
          simp only [Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hki]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha hβγ hy, hb hβγ hy]
  | smul r _ _ ha => simp [ha hβγ hy]

end InternalAndSkew

end FreeGrading

/-! ### Homogeneity of the radical and descended grading on `Half` -/

section HalfGrading

variable {R I : Type*} [CommRing R] [DecidableEq I]
  (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The radical ideal `halfIdeal χ hχ` is homogeneous with respect to `freeGrading R I`. -/
theorem isHomogeneous_halfIdeal :
    (halfIdeal χ hχ).IsHomogeneous (freeGrading R I) := by
  classical
  intro β x hx
  rw [mem_halfIdeal, mem_halfRadical] at hx ⊢
  intro z
  induction z using DirectSum.Decomposition.inductionOn (freeGrading R I) with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | @homogeneous γ z =>
    by_cases hγβ : γ = β
    · subst hγβ
      have hdecomp : freePairing χ x (z : FreeAlgebra R I) =
          ∑ α ∈ (DirectSum.decompose (freeGrading R I) x).support,
            freePairing χ (DirectSum.decompose (freeGrading R I) x α : FreeAlgebra R I) z := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (freeGrading R I) x]
        simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
      have hzero : ∀ α ∈ (DirectSum.decompose (freeGrading R I) x).support, α ≠ γ →
          freePairing χ (DirectSum.decompose (freeGrading R I) x α : FreeAlgebra R I) z = 0 :=
        fun α _ hαγ =>
          freePairing_eq_zero_of_ne χ hαγ (Submodule.coe_mem _) z.property
      rw [← Finset.sum_eq_single γ (fun α hα hne => hzero α hα hne)
        (fun h => by simp [DFinsupp.notMem_support_iff.mp h]), ← hdecomp]
      exact hx z
    · exact freePairing_eq_zero_of_ne χ (Ne.symm hγβ) (Submodule.coe_mem _) z.property

/-- The multidegree `I →₀ ℕ`-grading on the half quantum algebra `Half χ hχ`, descended from
`freeGrading R I`. -/
def halfGrading (β : I →₀ ℕ) : Submodule R (Half χ hχ) :=
  (freeGrading R I β).map (halfMk χ hχ).toLinearMap

theorem halfGrading_def (β : I →₀ ℕ) :
    halfGrading χ hχ β = (freeGrading R I β).map (halfMk χ hχ).toLinearMap :=
  (rfl)

theorem mem_halfGrading_iff {β : I →₀ ℕ} {x : Half χ hχ} :
    x ∈ halfGrading χ hχ β ↔
      ∃ a ∈ freeGrading R I β, halfMk χ hχ a = x := by
  rw [halfGrading_def]
  exact Submodule.mem_map

theorem halfMk_mem_halfGrading {β : I →₀ ℕ} {a : FreeAlgebra R I} (ha : a ∈ freeGrading R I β) :
    halfMk χ hχ a ∈ halfGrading χ hχ β :=
  (mem_halfGrading_iff χ hχ).mpr ⟨a, ha, rfl⟩

/-- Multiplication adds multidegrees on `Half χ hχ`. -/
instance instGradedMonoidHalfGrading : SetLike.GradedMonoid (halfGrading χ hχ) where
  one_mem := by
    simpa only [map_one] using
      halfMk_mem_halfGrading χ hχ (SetLike.one_mem_graded (freeGrading R I))
  mul_mem {α β x y} hx hy := by
    obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
    obtain ⟨b, hb, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hy
    rw [← map_mul]
    exact halfMk_mem_halfGrading χ hχ (SetLike.mul_mem_graded ha hb)

/-- Each simple generator `halfGenerator χ hχ i` lies in degree `Finsupp.single i 1`. -/
theorem halfGenerator_mem_halfGrading (i : I) :
    halfGenerator χ hχ i ∈ halfGrading χ hχ (Finsupp.single i 1) := by
  rw [← halfMk_ι]
  exact halfMk_mem_halfGrading χ hχ (ι_mem_freeGrading i)

/-- The multidegree pieces `halfGrading χ hχ` form an internal direct-sum decomposition of
`Half χ hχ`. -/
theorem isInternal_halfGrading : DirectSum.IsInternal (halfGrading χ hχ) := by
  have hker : (RingHom.ker (halfMk χ hχ)).IsHomogeneous (freeGrading R I) := by
    have heq : RingHom.ker (halfMk χ hχ) = halfIdeal χ hχ := by
      ext x
      simp [RingHom.mem_ker]
    rw [heq]
    exact isHomogeneous_halfIdeal χ hχ
  have hmap : (fun β => (freeGrading R I β).map (halfMk χ hχ).toLinearMap) =
      halfGrading χ hχ :=
    funext fun β => (halfGrading_def χ hχ β).symm
  rw [← hmap]
  exact TauCeti.GradedAlgebra.isInternal_map (freeGrading R I) (halfMk χ hχ)
    (halfMk_surjective χ hχ) hker

/-- `Half χ hχ` is internally `(I →₀ ℕ)`-graded by `halfGrading χ hχ`. -/
instance instGradedAlgebraHalfGrading : GradedAlgebra (halfGrading χ hχ) :=
  (isInternal_halfGrading χ hχ).gradedAlgebra

/-- The canonical quotient map `halfMk χ hχ` as a graded algebra homomorphism. -/
def halfMkGraded : freeGrading R I →ₐᵍ[R] halfGrading χ hχ where
  toAlgHom := halfMk χ hχ
  map_mem {_ _} ha := halfMk_mem_halfGrading χ hχ ha

@[simp]
theorem halfMkGraded_toAlgHom : (halfMkGraded χ hχ).toAlgHom = halfMk χ hχ :=
  (rfl)

@[simp]
theorem halfMkGraded_apply (x : FreeAlgebra R I) :
    halfMkGraded χ hχ x = halfMk χ hχ x :=
  (rfl)

/-- The canonical quotient map `halfMkGraded χ hχ` is surjective. -/
theorem halfMkGraded_surjective : Function.Surjective (halfMkGraded χ hχ) :=
  halfMk_surjective χ hχ

/-- Every multidegree piece `halfGrading χ hχ β` is a finitely generated `R`-module. -/
instance instModuleFiniteHalfGrading (β : I →₀ ℕ) :
    Module.Finite R (halfGrading χ hχ β) := by
  rw [halfGrading_def]
  infer_instance

/-- The degree-zero piece of `Half χ hχ` consists exactly of the scalars. -/
theorem halfGrading_zero :
    halfGrading χ hχ 0 = LinearMap.range (Algebra.linearMap R (Half χ hχ)) := by
  rw [halfGrading_def, freeGrading_zero]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range, Algebra.linearMap_apply,
    AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, ((halfMk χ hχ).commutes r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap R (FreeAlgebra R I) r, ⟨r, rfl⟩, (halfMk χ hχ).commutes r⟩

/-- Every homogeneous element of nonzero multidegree has zero augmentation. -/
theorem halfAugmentation_eq_zero_of_mem_halfGrading {β : I →₀ ℕ} (hβ : β ≠ 0)
    {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfAugmentation χ hχ x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfAugmentation_halfMk]
  exact algebraMapInv_eq_zero_of_mem_freeGrading hβ ha

/-- The augmentation identifies the degree-zero piece `halfGrading χ hχ 0` linearly with `R`. -/
def halfGradingZeroEquiv : halfGrading χ hχ 0 ≃ₗ[R] R where
  toLinearMap := (halfAugmentation χ hχ).toLinearMap.comp (halfGrading χ hχ 0).subtype
  invFun r := ⟨algebraMap R (Half χ hχ) r, by
    rw [halfGrading_zero]
    exact ⟨r, rfl⟩⟩
  left_inv x := by
    obtain ⟨r, hr⟩ := (halfGrading_zero χ hχ).le x.property
    ext
    change algebraMap R (Half χ hχ) (halfAugmentation χ hχ x) = x
    rw [← hr, Algebra.linearMap_apply]
    simp
  right_inv r := by
    change halfAugmentation χ hχ (algebraMap R (Half χ hχ) r) = r
    exact (halfAugmentation χ hχ).commutes r

@[simp]
theorem halfGradingZeroEquiv_apply (x : halfGrading χ hχ 0) :
    halfGradingZeroEquiv χ hχ x = halfAugmentation χ hχ x :=
  (rfl)

@[simp]
theorem halfGradingZeroEquiv_symm_apply (r : R) :
    ((halfGradingZeroEquiv χ hχ).symm r : Half χ hχ) = algebraMap R (Half χ hχ) r :=
  (rfl)

/-- Diagonal scaling acts on the degree-`β` piece of `Half χ hχ` by `β.prod fun i n => c i ^ n`. -/
theorem halfScale_of_mem_halfGrading (c : I → R) {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ β) :
    halfScale χ hχ c x = (β.prod fun i n => c i ^ n) • x := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfScale_halfMk, freeHalfScale_of_mem_freeGrading c ha, map_smul]

/-- Diagonal scaling preserves every multidegree piece of `Half χ hχ`. -/
theorem halfScale_mem_halfGrading (c : I → R) {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ β) :
    halfScale χ hχ c x ∈ halfGrading χ hχ β := by
  rw [halfScale_of_mem_halfGrading χ hχ c hx]
  exact Submodule.smul_mem _ _ hx

/-- If `x ∈ halfGrading χ hχ β` with `β i = 0`, then `halfRemove χ hχ i x = 0`. -/
theorem halfRemove_eq_zero_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0)
    {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfRemove χ hχ i x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemove_halfMk, freeRemove_eq_zero_of_apply_eq_zero χ hβ ha, map_zero]

/-- The left skew derivative `halfRemove χ hχ i` maps `halfGrading χ hχ β` into
`halfGrading χ hχ (β - Finsupp.single i 1)` when `β i ≠ 0`. -/
theorem halfRemove_mem_halfGrading_sub {i : I} {β : I →₀ ℕ} (hβ : β i ≠ 0)
    {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfRemove χ hχ i x ∈ halfGrading χ hχ (β - Finsupp.single i 1) := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemove_halfMk]
  exact halfMk_mem_halfGrading χ hχ (freeRemove_mem_freeGrading_sub χ hβ ha)

/-- The left skew derivative `halfRemove χ hχ i` maps degree `Finsupp.single i 1 + β` into
degree `β`. -/
theorem halfRemove_mem_halfGrading (i : I) {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ (Finsupp.single i 1 + β)) :
    halfRemove χ hχ i x ∈ halfGrading χ hχ β := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemove_halfMk]
  exact halfMk_mem_halfGrading χ hχ (freeRemove_mem_freeGrading χ i ha)

/-- If `x ∈ halfGrading χ hχ β` with `β i = 0`, then `halfRemoveRight χ hχ i x = 0`. -/
theorem halfRemoveRight_eq_zero_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0)
    {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfRemoveRight χ hχ i x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemoveRight_halfMk, freeRemoveRight_eq_zero_of_apply_eq_zero χ hβ ha, map_zero]

/-- The right skew derivative `halfRemoveRight χ hχ i` maps `halfGrading χ hχ β` into
`halfGrading χ hχ (β - Finsupp.single i 1)` when `β i ≠ 0`. -/
theorem halfRemoveRight_mem_halfGrading_sub {i : I} {β : I →₀ ℕ} (hβ : β i ≠ 0)
    {x : Half χ hχ} (hx : x ∈ halfGrading χ hχ β) :
    halfRemoveRight χ hχ i x ∈ halfGrading χ hχ (β - Finsupp.single i 1) := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemoveRight_halfMk]
  exact halfMk_mem_halfGrading χ hχ (freeRemoveRight_mem_freeGrading_sub χ hβ ha)

/-- The right skew derivative `halfRemoveRight χ hχ i` maps degree `Finsupp.single i 1 + β` into
degree `β`. -/
theorem halfRemoveRight_mem_halfGrading (i : I) {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ (Finsupp.single i 1 + β)) :
    halfRemoveRight χ hχ i x ∈ halfGrading χ hχ β := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  rw [halfRemoveRight_halfMk]
  exact halfMk_mem_halfGrading χ hχ (freeRemoveRight_mem_freeGrading χ i ha)

/-- **Orthogonality of distinct multidegrees in `Half`**: `halfPairing χ hχ` vanishes on homogeneous
elements of different multidegrees. -/
theorem halfPairing_eq_zero_of_ne {β γ : I →₀ ℕ} (hβγ : β ≠ γ) {x y : Half χ hχ}
    (hx : x ∈ halfGrading χ hχ β) (hy : y ∈ halfGrading χ hχ γ) :
    halfPairing χ hχ x y = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_halfGrading_iff χ hχ).mp hy
  rw [halfPairing_halfMk]
  exact freePairing_eq_zero_of_ne χ hβγ ha hb

/-- On each homogeneous component `halfGrading χ hχ β`, the restricted pairing `halfPairing χ hχ`
is nondegenerate (and symmetric). -/
theorem halfPairing_restrict_nondegenerate (β : I →₀ ℕ) :
    ((halfPairing χ hχ).restrict (halfGrading χ hχ β)).Nondegenerate := by
  refine ((isSymm_halfPairing χ hχ).restrict _).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  intro ⟨x, hx⟩ h0
  ext
  refine (halfPairing_nondegenerate χ hχ).1 x fun z => ?_
  induction z using DirectSum.Decomposition.inductionOn (halfGrading χ hχ) with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | @homogeneous γ z =>
    by_cases hγβ : γ = β
    · subst hγβ
      simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using
        h0 ⟨z, z.property⟩
    · exact halfPairing_eq_zero_of_ne χ hχ (Ne.symm hγβ) hx z.property

end HalfGrading

end TauCeti
