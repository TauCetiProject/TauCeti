/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin
public import Mathlib.Data.Matrix.Mul
import TauCeti.Data.Finset.Update
import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# Positive homogeneous Markov specifications on `ℤ`

A specification `γ` on the full shift `ℤ → E` over a finite state space `E` is **positive
homogeneous Markov** with determining function `g : E → E → E → ℝ` if `g > 0` and every
single-site kernel is `γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})` (Georgii, Definition (3.1)).
Georgii's Theorem (3.5) identifies the Gibbs measure of such a specification with a stationary
Markov chain whose transition matrix is built from `g`, a reference state `a` and a positive
eigenpair `(q, r)` of `Q(x, y) = g(a, x, y) / g(a, a, y)`:
`P(x, y) = Q(x, y) r(y) / (q r(x))` (Georgii, (3.7)), `TauCeti.transitionOfDetermining g a q r`.

This file contains the definitions, Georgii's Comment (3.2) and the algebra of (3.7):

* a positive homogeneous Markov specification is determined by its determining function. More
  generally, over a finite spin space and a countable set of sites, a specification on the full
  shift is determined by its single-site kernels once these give positive mass to every spin:
  `γ_Λ (· | ω)` is carried by the finitely many configurations `x` that agree with `ω` off `Λ`,
  and consistency gives `γ_Λ ({x} | ω) = γ_{{i}} (σ_i = x_i | x) γ_Λ (σ = x off i | ω)` for
  `i ∈ Λ`; the ratio of two solutions of these equations does not change when one spin of `x`
  is changed, so it is constant, and equal to `1`;
* for positive `g`, `q` and `r` the matrix `P` has positive entries, and when `Q r = q r` it is
  stochastic;
* conversely, a matrix `P` is recovered from the function `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)`
  of Georgii (3.11) by (3.7) with `q = 1 / P(a, a)` and `r = P(a, ·)`, whenever the row of `a` in
  `P` and in `P²` has no zero entry; in particular for every matrix with positive entries. So
  distinct positive matrices have distinct determining functions. The identity is algebraic and
  needs no stochasticity.

## Main definitions

* `TauCeti.IsPositiveHomogeneousMarkov γ g`: `γ` is positive homogeneous Markov with determining
  function `g`.
* `TauCeti.transitionOfDetermining g a q r`: the matrix `Q(x, y) r(y) / (q r(x))` of (3.7).

## Main results

* `TauCeti.Specification.kernel_eq_sum_updateFinset`: over a finite spin space, `γ_Λ (· | ω)` is
  a finite combination of point masses at the configurations that agree with `ω` off `Λ`.
* `TauCeti.Specification.eq_of_kernel_singleton_eq`: a specification with positive single-site
  kernels is determined by them.
* `TauCeti.eq_of_isPositiveHomogeneousMarkov`: a positive homogeneous Markov specification is
  determined by its determining function (Georgii, Comment (3.2)).
* `TauCeti.transitionOfDetermining_pos`, `TauCeti.sum_transitionOfDetermining`: positivity and
  stochasticity of the matrix of (3.7).
* `TauCeti.transitionOfDetermining_eq_of_ne_zero`, `TauCeti.transitionOfDetermining_eq`: recovery
  of a matrix from its determining function.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd edition, de Gruyter, 2011,
  Chapter 3, Definition (3.1), Comment (3.2), Theorem (3.5), (3.7) and (3.11), pp. 44–47, and
  the proof of Theorem (3.5), stage 2), pp. 47–48.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

/-- A function of the configurations `ι → S` that does not change when one coordinate is changed
is constant. -/
theorem Function.eq_of_forall_update_eq {ι S β : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → S) → β} (hF : ∀ ζ i s, F (Function.update ζ i s) = F ζ) (ζ η : ι → S) :
    F ζ = F η := by
  have := Fintype.ofFinite ι
  have key (t : Finset ι) : F (t.piecewise η ζ) = F ζ := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i t _ ih => rw [Finset.piecewise_insert, hF, ih]
  rw [← key Finset.univ, Finset.piecewise_univ]

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]

/-- The kernel `γ_Λ (· | ω)` of a specification depends only on the boundary condition `ω` off
`Λ`. -/
theorem kernel_eq_of_forall_notMem_eq {X : Subshift Γ I S} (γ : Specification X) (Λ : Finset I)
    {ω ω' : X} (h : ∀ k ∉ Λ, ω.val k = ω'.val k) : γ.kernel Λ ω = γ.kernel Λ ω' := by
  ext C hC
  -- Name the event mass before rewriting the source σ-algebra of its measurability proof.
  let F : X → ℝ≥0∞ := fun x ↦ γ.kernel Λ x C
  have hm : Measurable[X.exterior (Λ : Set I)] F := (γ.kernel Λ).measurable_coe hC
  rw [Subshift.exterior_def, TauCeti.MeasureTheory.cylinderEvents_eq_comap_domRestrict,
    MeasurableSpace.comap_comp] at hm
  exact hm.factorsThrough (a := ω) (b := ω') (funext fun k ↦ h k.val k.property)

variable [Countable I] [DiscreteMeasurableSpace S]

/-- The configurations that agree with `ω` off `Λ` form an exterior event of `Λ`. -/
theorem measurableSet_exterior_setOf_forall_notMem_eq (Λ : Finset I) (ω : I → S) :
    MeasurableSet[(⊤ : Subshift Γ I S).exterior (Λ : Set I)]
      {η : (⊤ : Subshift Γ I S) | ∀ k ∉ Λ, η.val k = ω k} := by
  have hBeq : {η : (⊤ : Subshift Γ I S) | ∀ k ∉ Λ, η.val k = ω k} =
      ⋂ k, {η : (⊤ : Subshift Γ I S) | k ∉ Λ → η.val k = ω k} := by
    ext η; simp
  rw [hBeq]
  refine MeasurableSet.iInter fun k ↦ ?_
  by_cases hk : k ∈ Λ
  · simp [hk]
  · have hset : {η : (⊤ : Subshift Γ I S) | k ∉ Λ → η.val k = ω k} =
        (fun η : (⊤ : Subshift Γ I S) ↦ η.val k) ⁻¹' {ω k} := by
      ext η; simp [hk]
    rw [hset]
    exact Subshift.measurable_apply_exterior (X := ⊤) (by simpa using hk)
      (measurableSet_singleton (ω k))

/-- **A kernel of a specification over a finite spin space.** The kernel `γ_Λ (· | ω)` is
carried by the finitely many configurations that agree with `ω` off `Λ`. -/
theorem kernel_eq_sum_updateFinset [DecidableEq I] [Fintype S]
    (γ : Specification (⊤ : Subshift Γ I S)) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S)) :
    γ.kernel Λ ω = ∑ ζ : Λ → S,
      γ.kernel Λ ω {⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩} •
        Measure.dirac (⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ :
          (⊤ : Subshift Γ I S)) := by
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  set B : Set (⊤ : Subshift Γ I S) := {η | ∀ k ∉ Λ, η.val k = ω.val k}
  have hB := measurableSet_exterior_setOf_forall_notMem_eq (Γ := Γ) Λ ω.val
  have hBx : B = ⋃ ζ, {x ζ} := by
    ext η
    simp only [B, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
    refine ⟨fun h ↦ ⟨fun k ↦ η.val k, Subtype.ext (funext fun k ↦ ?_)⟩, ?_⟩
    · by_cases hk : k ∈ Λ <;> simp [hx, hk, h k]
    · rintro ⟨ζ, rfl⟩ k hk
      simp [hx, hk]
  have hinj : Function.Injective x := fun ζ ζ' h ↦ funext fun k ↦ by
    simpa [hx] using congrFun (congrArg Subtype.val h) k
  ext C hC
  rw [sum_apply]
  have hκB : γ.kernel Λ ω C = γ.kernel Λ ω (C ∩ B) := by
    rw [γ.kernel_apply_inter _ hC hB]
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun ζ ↦ C ∩ {x ζ}) := fun ζ ζ' h ↦
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_singleton.2 fun h' ↦ h (hinj h'))
  rw [hκB, hBx, inter_iUnion, measure_iUnion hdisj fun ζ ↦ hC.inter (measurableSet_singleton _),
    tsum_fintype]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hC, smul_eq_mul]
  change γ.kernel Λ ω (C ∩ {x ζ}) = γ.kernel Λ ω {x ζ} * C.indicator 1 (x ζ)
  by_cases hζ : x ζ ∈ C
  · simp [hζ]
  · simp [hζ, inter_singleton_eq_empty.2 hζ]

/-- **The single-site equations of a specification.** For `i ∈ Λ` and a configuration `x` that
agrees with `ω` off `Λ`, consistency gives
`γ_Λ ({x} | ω) = γ_{{i}} (σ_i = x_i | x) γ_Λ (σ = x off i | ω)`. -/
theorem kernel_singleton_eq_mul (γ : Specification (⊤ : Subshift Γ I S)) {Λ : Finset I} {i : I}
    (hi : i ∈ Λ) (ω x : (⊤ : Subshift Γ I S)) :
    γ.kernel Λ ω {x} = γ.kernel {i} x {σ | σ.val i = x.val i} *
      γ.kernel Λ ω {σ | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k} := by
  set B : Set (⊤ : Subshift Γ I S) := {σ | ∀ k ∉ ({i} : Finset I), σ.val k = x.val k}
  have hB := measurableSet_exterior_setOf_forall_notMem_eq (Γ := Γ) {i} x.val
  have hC : MeasurableSet {σ : (⊤ : Subshift Γ I S) | σ.val i = x.val i} :=
    (measurableSet_singleton _).preimage ((measurable_pi_apply i).comp measurable_subtypeVal)
  have hx : {x} = {σ : (⊤ : Subshift Γ I S) | σ.val i = x.val i} ∩ B := by
    ext σ
    simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, B, Finset.mem_singleton]
    refine ⟨fun h ↦ ⟨h ▸ rfl, fun k _ ↦ h ▸ rfl⟩, fun ⟨h₁, h₂⟩ ↦ Subtype.ext (funext fun k ↦ ?_)⟩
    by_cases hk : k = i
    · exact hk ▸ h₁
    · exact h₂ k hk
  have hint (y : (⊤ : Subshift Γ I S)) : γ.kernel {i} y {x} =
      B.indicator (fun _ ↦ γ.kernel {i} x {σ | σ.val i = x.val i}) y := by
    rw [hx, γ.kernel_apply_inter _ hC hB]
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul,
        γ.kernel_eq_of_forall_notMem_eq {i} hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  have hcomp := DFunLike.congr_fun (γ.comp_eq (Finset.singleton_subset_iff.2 hi)) ω
  conv_lhs => rw [← hcomp, Kernel.comp_apply' _ _ _ (hx ▸ hC.inter ((Subshift.exterior_le _ _) hB))]
  simp only [Kernel.comap_apply, id_eq, hint]
  rw [lintegral_indicator_const ((Subshift.exterior_le _ _) hB)]

end TauCeti.Specification

/-- **Uniqueness of the solution of the single-site equations.** Let `w` and `w'` be weights on
the configurations `ι → S`, each of total mass `1`, such that for every site `i`,
`w ζ = q i ζ * T i ζ` and `w' ζ = q i ζ * T' i ζ` with the same factor `q i ζ ≠ 0` and with
`T i ζ`, `T' i ζ` independent of the coordinate `ζ i`. Then `w = w'`. -/
theorem TauCeti.eq_of_forall_eq_mul_of_update_eq {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S]
    {w w' : (ι → S) → ℝ≥0∞} {q T T' : ι → (ι → S) → ℝ≥0∞} (hq₀ : ∀ i ζ, q i ζ ≠ 0)
    (hT : ∀ i ζ s, T i (Function.update ζ i s) = T i ζ)
    (hT' : ∀ i ζ s, T' i (Function.update ζ i s) = T' i ζ) (hw : ∀ i ζ, w ζ = q i ζ * T i ζ)
    (hw' : ∀ i ζ, w' ζ = q i ζ * T' i ζ) (hs : ∑ ζ, w ζ = 1) (hs' : ∑ ζ, w' ζ = 1) :
    w = w' := by
  -- The zero set of a solution is invariant under changes of one coordinate, so it is empty.
  have hne {v : (ι → S) → ℝ≥0∞} {U : ι → (ι → S) → ℝ≥0∞}
      (hU : ∀ i ζ s, U i (Function.update ζ i s) = U i ζ) (hv : ∀ i ζ, v ζ = q i ζ * U i ζ)
      (hsv : ∑ ζ, v ζ = 1) (ζ : ι → S) : v ζ ≠ 0 := by
    obtain ⟨ζ₀, -, h₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsv ▸ one_ne_zero)
    have hc := Function.eq_of_forall_update_eq (F := fun ζ ↦ v ζ = 0)
      (fun ζ i s ↦ by simp only [hv i, mul_eq_zero, hq₀, false_or, hU]) ζ ζ₀
    exact fun h ↦ h₀ (cast hc h)
  have hwt {v : (ι → S) → ℝ≥0∞} (hsv : ∑ ζ, v ζ = 1) (ζ : ι → S) : v ζ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (hsv ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ ζ))
  have hq (i : ι) (ζ : ι → S) : q i ζ ≠ ∞ := fun h ↦ hwt hs ζ <| by
    rw [hw i ζ, h, ENNReal.top_mul (right_ne_zero_of_mul (hw i ζ ▸ hne hT hw hs ζ))]
  have hc := Function.eq_of_forall_update_eq (F := fun ζ ↦ w ζ / w' ζ) (fun ζ i s ↦ by
    simp only [hw i, hw' i, ENNReal.mul_div_mul_left _ _ (hq₀ i _) (hq i _), hT, hT'])
  obtain ⟨ζ₀⟩ : Nonempty (ι → S) := by
    by_contra h
    simp [not_nonempty_iff.1 h] at hs
  have hmul (ζ : ι → S) : w ζ = w ζ₀ / w' ζ₀ * w' ζ := by
    rw [← hc ζ ζ₀, ENNReal.div_mul_cancel (hne hT' hw' hs' ζ) (hwt hs' ζ)]
  have h1 : w ζ₀ / w' ζ₀ = 1 := calc
    w ζ₀ / w' ζ₀ = w ζ₀ / w' ζ₀ * ∑ ζ, w' ζ := by rw [hs', mul_one]
    _ = ∑ ζ, w ζ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ζ _ ↦ (hmul ζ).symm
    _ = 1 := hs
  funext ζ
  rw [hmul ζ, h1, one_mul]

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  [Countable I] [DiscreteMeasurableSpace S] [Finite S]

/-- **A positive specification is determined by its single-site kernels.** Over a finite spin
space, two specifications on the full shift with the same single-site kernels, which give
positive mass to every event `σ_i = s`, are equal. -/
theorem eq_of_kernel_singleton_eq {γ γ' : Specification (⊤ : Subshift Γ I S)}
    (h : ∀ i, γ.kernel {i} = γ'.kernel {i})
    (hpos : ∀ i ω s, γ.kernel {i} ω {σ | σ.val i = s} ≠ 0) : γ = γ' := by
  classical
  have := Fintype.ofFinite S
  ext1 Λ
  ext1 ω
  set x : (Λ → S) → (⊤ : Subshift Γ I S) :=
    fun ζ ↦ ⟨Function.updateFinset ω.val Λ ζ, Subshift.mem_top _⟩ with hx
  set B : Λ → (Λ → S) → Set (⊤ : Subshift Γ I S) :=
    fun i ζ ↦ {σ | ∀ k ∉ ({i.val} : Finset I), σ.val k = (x ζ).val k}
  have hB (i : Λ) (ζ : Λ → S) (s : S) : B i (Function.update ζ i s) = B i ζ := by
    ext σ
    refine forall₂_congr fun k hk ↦ ?_
    have hki : k ≠ i.val := by simpa using hk
    by_cases hkΛ : k ∈ Λ
    · have : (⟨k, hkΛ⟩ : Λ) ≠ i := fun h ↦ hki (congrArg Subtype.val h)
      simp [hx, hkΛ, Function.update_of_ne this]
    · simp [hx, hkΛ]
  have hsum (ν : Specification (⊤ : Subshift Γ I S)) : ∑ ζ, ν.kernel Λ ω {x ζ} = 1 := by
    have := congrArg (· univ) (ν.kernel_eq_sum_updateFinset Λ ω)
    simpa [sum_apply, smul_apply] using this.symm
  have hw : (fun ζ ↦ γ.kernel Λ ω {x ζ}) = fun ζ ↦ γ'.kernel Λ ω {x ζ} := by
    refine eq_of_forall_eq_mul_of_update_eq
      (q := fun i ζ ↦ γ.kernel {i.val} (x ζ) {σ | σ.val i = (x ζ).val i})
      (T := fun i ζ ↦ γ.kernel Λ ω (B i ζ)) (T' := fun i ζ ↦ γ'.kernel Λ ω (B i ζ))
      (fun i ζ ↦ hpos _ _ _) (fun i ζ s ↦ by simp only [hB])
      (fun i ζ s ↦ by simp only [hB]) (fun i ζ ↦ γ.kernel_singleton_eq_mul i.property ω (x ζ))
      (fun i ζ ↦ h i.val ▸ γ'.kernel_singleton_eq_mul i.property ω (x ζ)) (hsum γ) (hsum γ')
  rw [γ.kernel_eq_sum_updateFinset, γ'.kernel_eq_sum_updateFinset]
  exact Finset.sum_congr rfl fun ζ _ ↦ by rw [congrFun hw ζ]

end TauCeti.Specification

namespace TauCeti

variable {E : Type*}

section Specification

variable [TopologicalSpace E] [MeasurableSpace E]

/-- A specification `γ` on the full shift `ℤ → E` is **positive homogeneous Markov** with
determining function `g` if `g` is positive and every single-site kernel is
`γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})` (Georgii, Definition (3.1)). -/
def IsPositiveHomogeneousMarkov (γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E))
    (g : E → E → E → ℝ) : Prop :=
  (∀ x y z, 0 < g x y z) ∧ ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1)))

/-- The definition of a positive homogeneous Markov specification, unfolded. -/
theorem isPositiveHomogeneousMarkov_iff {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)}
    {g : E → E → E → ℝ} :
    IsPositiveHomogeneousMarkov γ g ↔ (∀ x y z, 0 < g x y z) ∧
      ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
        γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  Iff.rfl

/-- The determining function of a positive homogeneous Markov specification is positive. -/
theorem IsPositiveHomogeneousMarkov.pos
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (x y z : E) : 0 < g x y z :=
  h.1 x y z

/-- The single-site kernels of a positive homogeneous Markov specification:
`γ_{{i}}(σ_i = y ∣ ω) = g(ω_{i-1}, y, ω_{i+1})`. -/
theorem IsPositiveHomogeneousMarkov.kernel_singleton_apply
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (i : ℤ) (y : E)
    (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)) :
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  h.2 i y ω

/-- **A positive homogeneous Markov specification is determined by its determining function**
(Georgii, Comment (3.2)): two positive homogeneous Markov specifications with the same
determining function `g` are equal. -/
theorem eq_of_isPositiveHomogeneousMarkov [Finite E] [DiscreteMeasurableSpace E]
    {γ γ' : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hγ : IsPositiveHomogeneousMarkov γ g) (hγ' : IsPositiveHomogeneousMarkov γ' g) :
    γ = γ' := by
  have := Fintype.ofFinite E
  refine Specification.eq_of_kernel_singleton_eq (fun i ↦ ?_) fun i ω s ↦ ?_
  · ext1 ω
    rw [γ.kernel_singleton_eq_sum i ω, γ'.kernel_singleton_eq_sum i ω]
    simp only [hγ.kernel_singleton_apply, hγ'.kernel_singleton_apply]
  · rw [hγ.kernel_singleton_apply]
    exact (ENNReal.ofReal_pos.2 (hγ.pos _ _ _)).ne'

end Specification

section Transition

variable {K : Type*} [Field K]

/-- The transition matrix `P(x, y) = Q(x, y) r(y) / (q r(x))` of Georgii (3.7), with
`Q(x, y) = g(a, x, y) / g(a, a, y)`, built from a determining function `g`, a reference state
`a`, a number `q` and a vector `r`. For a positive eigenpair `(q, r)` of `Q` it is stochastic. -/
def transitionOfDetermining (g : E → E → E → K) (a : E) (q : K) (r : E → K) : Matrix E E K :=
  Matrix.of fun x y ↦ g a x y / g a a y * r y / (q * r x)

/-- The entries of the transition matrix of (3.7). -/
@[simp]
theorem transitionOfDetermining_apply (g : E → E → E → K) (a : E) (q : K) (r : E → K) (x y : E) :
    transitionOfDetermining g a q r x y = g a x y / g a a y * r y / (q * r x) := by
  rw [transitionOfDetermining, Matrix.of_apply]

/-- The transition matrix of (3.7) has positive entries when `g`, `q` and `r` are positive. -/
theorem transitionOfDetermining_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : E → E → E → K} (hg : ∀ x y z, 0 < g x y z) (a : E) {q : K} (hq : 0 < q) {r : E → K}
    (hr : ∀ x, 0 < r x) (x y : E) : 0 < transitionOfDetermining g a q r x y := by
  rw [transitionOfDetermining_apply]
  have := hg a x y; have := hg a a y; have := hr x; have := hr y
  positivity

/-- For an eigenpair `Q r = q r` of `Q(x, y) = g(a, x, y) / g(a, a, y)` with `q ≠ 0` and `r`
without zero entries, the transition matrix of (3.7) is stochastic: each row sums to `1`. -/
theorem sum_transitionOfDetermining [Fintype E] {g : E → E → E → K} {a : E} {q : K}
    (hq : q ≠ 0) {r : E → K} (hr : ∀ x, r x ≠ 0)
    (hQ : (Matrix.of fun x y ↦ g a x y / g a a y) *ᵥ r = q • r) (x : E) :
    ∑ y, transitionOfDetermining g a q r x y = 1 := by
  have hx := congrFun hQ x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hx
  simp only [transitionOfDetermining_apply, div_eq_mul_inv _ (q * r x), ← Finset.sum_mul]
  rw [hx]
  exact mul_inv_cancel₀ (mul_ne_zero hq (hr x))

/-- **Recovery of a matrix from its determining function.** Let `P` be a matrix over a field
whose row of the reference state `a` has no zero entry, in `P` and in `P²`. Then (3.7) applied to
the function `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` of Georgii (3.11), with `q = 1 / P(a, a)`
and `r = P(a, ·)`, returns `P`. -/
theorem transitionOfDetermining_eq_of_ne_zero [Fintype E] (P : Matrix E E K) {a : E}
    (hP : ∀ y, P a y ≠ 0) (hP₂ : ∀ y, (P * P) a y ≠ 0) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P := by
  ext x y
  rw [transitionOfDetermining_apply]
  field_simp [hP a, hP x, hP y, hP₂ y]

/-- **Recovery of a positive matrix from its determining function** (Georgii, proof of
Theorem (3.5), stage 2)): for a real matrix `P` with positive entries and any reference state
`a`, (3.7) applied to the function `g(x, y, z) = P(x, y) P(y, z) / P²(x, z)` of (3.11), with
`q = 1 / P(a, a)` and `r = P(a, ·)`, returns `P`. -/
theorem transitionOfDetermining_eq [Fintype E] (P : Matrix E E ℝ) (hP : ∀ x y, 0 < P x y)
    (a : E) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P :=
  transitionOfDetermining_eq_of_ne_zero P (fun y ↦ (hP a y).ne') fun y ↦
    (Finset.sum_pos (fun z _ ↦ mul_pos (hP a z) (hP z y)) ⟨a, Finset.mem_univ a⟩).ne'

end Transition

end TauCeti
