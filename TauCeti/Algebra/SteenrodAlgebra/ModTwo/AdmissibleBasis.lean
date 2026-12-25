/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Milnor.ReducedPower
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The admissible basis and the Milnor dual of the mod 2 Steenrod algebra

Let `A` be the mod 2 Steenrod algebra, defined by generators `Sq^i` and the Adem relations. This
file proves the theorems of Serre–Cartan and Milnor on its structure:

* the products `Sq^i₁ ⋯ Sq^iₖ` over the admissible sequences, those with `iⱼ ≥ 2 iⱼ₊₁` and
  `iₖ > 0`, form a basis of `A`;
* sending `Sq^i` to the functional dual to `ξ₁ ^ i` identifies `A` with the graded dual of the
  Milnor Hopf algebra `𝔽₂[ξ₁, ξ₂, …]`.

The graded dual is the union of finite subalgebras, the duals of finite quotient Hopf algebras of
`𝔽₂[ξ₁, ξ₂, …]` (`TauCeti.MilnorHopfAlgebra.chainHopfIdeal`), so the second statement also exhibits
`A` as the union of an increasing sequence of finite subalgebras.

## The proof

The Adem relations rewrite every product of squares as a sum of admissible ones: if `i < 2 j`, they
replace `Sq^i Sq^j` by terms `Sq^(i + j - c) Sq^c` with `c < j`, so that the sum of the exponents
after the first one decreases. The squares of the dual satisfy the Adem relations because
`(Sq^k Sq^l)(x)` is the coefficient of `X ^ k Y ^ l` in the image of `x` under the homomorphism
`ξ₁ ↦ X + Y`, `ξ₂ ↦ X ^ 2 Y`, `ξₙ ↦ 0` for `n > 2`, and polynomials in `X + Y` and `X ^ 2 Y` have
this property by the theorem of Bullett and Macdonald
(`TauCeti.isAdemFamily_coeff_coeff_of_mem_adjoin`). Hence there is a homomorphism from `A` to the
dual. It takes the admissible products to a basis of the graded dual by
`TauCeti.MilnorHopfAlgebra.linearIndependent_prod_reducedPower` and
`TauCeti.MilnorHopfAlgebra.span_prod_reducedPower`.

## Main definitions

* `TauCeti.ModTwoSteenrodAlgebra.admissibleBasis`: the Serre–Cartan basis.
* `TauCeti.ModTwoSteenrodAlgebra.toMilnorDual`: the homomorphism to the dual of the Milnor Hopf
  algebra.
* `TauCeti.ModTwoSteenrodAlgebra.equivMilnorGradedDual`: Milnor's isomorphism with the graded dual.

## Main results

* `TauCeti.ModTwoSteenrodAlgebra.span_prod_steenrodSq`: admissible products span.
* `TauCeti.ModTwoSteenrodAlgebra.linearIndependent_prod_steenrodSq`: they are linearly independent.
* `TauCeti.ModTwoSteenrodAlgebra.toMilnorDual_injective`,
  `TauCeti.ModTwoSteenrodAlgebra.range_toMilnorDual`: Milnor's theorem.

## References

* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv. 27
  (1953), 198–232.
* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171.
* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology 21 (1982), 329–332.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace ModTwoSteenrodAlgebra

/-! ### Admissible products span -/

/-- The span of the products over sequences of length `k` and sum `d` with `iⱼ ≥ 2 iⱼ₊₁`, which may
end with zeros. -/
private noncomputable def chainSpan (k d : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  Submodule.span (ZMod 2) ((fun l : List ℕ ↦ (l.map steenrodSq).prod) ''
    {l | l.length = k ∧ l.sum = d ∧ l.IsChain fun i j ↦ 2 * j ≤ i})

/-- If multiplication by a square maps products of length `k` to combinations of products of length
`k + 1`, it maps their combinations there. -/
private theorem steenrodSq_mul_mem_chainSpan {k d i e : ℕ}
    (h : ∀ l : List ℕ, l.length = k → l.sum = d → (l.IsChain fun i j ↦ 2 * j ≤ i) →
      steenrodSq i * (l.map steenrodSq).prod ∈ chainSpan (k + 1) e)
    {x : ModTwoSteenrodAlgebra} (hx : x ∈ chainSpan k d) :
    steenrodSq i * x ∈ chainSpan (k + 1) e := by
  have hle : chainSpan k d ≤
      (chainSpan (k + 1) e).comap (LinearMap.mulLeft (ZMod 2) (steenrodSq i)) :=
    Submodule.span_le.2 <| by
      rintro _ ⟨l, ⟨h₁, h₂, h₃⟩, rfl⟩
      exact h l h₁ h₂ h₃
  exact hle hx

/-- The Adem relations bring every product of squares into admissible form, possibly followed by
factors `Sq^0`. -/
private theorem prod_steenrodSq_mem_chainSpan (l : List ℕ) :
    (l.map steenrodSq).prod ∈ chainSpan l.length l.sum := by
  obtain ⟨k, hk⟩ : ∃ k, l.length = k := ⟨_, rfl⟩
  induction k generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hk
    exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | succ k ih =>
    -- The case that the sequence is `i, i₁, …` with `i₁, …` as required, by induction on the sum
    -- of `i₁, …`.
    have key (n : ℕ) : ∀ (i : ℕ) (m : List ℕ), m.length = k → m.sum = n →
        (m.IsChain fun i j ↦ 2 * j ≤ i) →
          steenrodSq i * (m.map steenrodSq).prod ∈ chainSpan (k + 1) (i + n) := by
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro i m hmk hmn hm
        by_cases him : ((i :: m).IsChain fun i j ↦ 2 * j ≤ i)
        · exact Submodule.subset_span ⟨i :: m, ⟨by simp [hmk], by simp [hmn], him⟩, by simp⟩
        cases m with
        | nil => simp at him
        | cons j m =>
          have hij : i < 2 * j := by simpa [hm] using him
          rw [List.length_cons] at hmk
          rw [List.sum_cons] at hmn
          rw [List.map_cons, List.prod_cons, ← mul_assoc, steenrodSq_mul_steenrodSq hij, sum_mul]
          refine Submodule.sum_mem _ fun c hc ↦ ?_
          rw [mem_range] at hc
          rw [smul_mul_assoc, mul_assoc]
          refine Submodule.smul_of_tower_mem _ _ ?_
          have hx := ih (c :: m) hmk
          rw [List.length_cons, hmk, List.sum_cons, List.map_cons, List.prod_cons] at hx
          refine steenrodSq_mul_mem_chainSpan (fun l h₁ h₂ h₃ ↦ ?_) hx
          have := ihn (c + m.sum) (by lia) (i + j - c) l h₁ h₂ h₃
          rwa [show i + j - c + (c + m.sum) = i + n by lia] at this
    cases l with
    | nil => simp at hk
    | cons i m =>
      rw [List.length_cons, Nat.add_right_cancel_iff] at hk
      have := steenrodSq_mul_mem_chainSpan (key m.sum i) (hk ▸ ih m hk)
      simpa [hk] using this

/-- **The admissible products span the mod 2 Steenrod algebra.** -/
theorem span_prod_steenrodSq :
    Submodule.span (ZMod 2) (Set.range fun l : {l // IsAdmissibleSequence 2 l} ↦
      ((l : List ℕ).map steenrodSq).prod) = ⊤ := by
  have hfilter (l : List ℕ) :
      ((l.filter (· ≠ 0)).map steenrodSq).prod = (l.map steenrodSq).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases hi : i = 0 <;> simp_all
  have : IsTrans ℕ fun i j ↦ 2 * j ≤ i := ⟨fun _ _ _ _ _ ↦ by lia⟩
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← adjoin_range_steenrodSq, Algebra.adjoin_eq_span,
    Submodule.span_le]
  intro x hx
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map steenrodSq) := by rwa [Set.range_list_map]
  refine Submodule.span_le.2 ?_ (prod_steenrodSq_mem_chainSpan l)
  rintro _ ⟨m, ⟨-, -, hm⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨m.filter (· ≠ 0), isAdmissibleSequence_iff.2
    ⟨hm.sublist List.filter_sublist, by simp⟩⟩, hfilter m⟩

/-! ### The homomorphism to the dual of the Milnor Hopf algebra -/

/-- The squares of the dual of the Milnor Hopf algebra satisfy the Adem relations. -/
theorem isAdemFamily_reducedPower_mul_reducedPower :
    IsAdemFamily fun i j ↦
      MilnorHopfAlgebra.reducedPower (ZMod 2) 2 i *
        MilnorHopfAlgebra.reducedPower (ZMod 2) 2 j := by
  refine isAdemFamily_iff.2 fun i j hij ↦ WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
  -- The products are given by a homomorphism to `𝔽₂[X, Y]` with values in `𝔽₂[X + Y, X ^ 2 Y]`.
  let f : MilnorHopfAlgebra (ZMod 2) 2 →ₐ[ZMod 2] (ZMod 2)[X][X] :=
    MilnorHopfAlgebra.lift fun n ↦ if n = 0 then X + C X else if n = 1 then X ^ 2 * C X else 0
  have hf : f x ∈ Algebra.adjoin (ZMod 2) {X + C X, X ^ 2 * C X} := by
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [MilnorHopfAlgebra.range_lift] at hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
    · exact Subalgebra.zero_mem _
  have h (i j : ℕ) : (MilnorHopfAlgebra.reducedPower (ZMod 2) 2 i *
      MilnorHopfAlgebra.reducedPower (ZMod 2) 2 j).ofConv x = ((f x).coeff i).coeff j :=
    MilnorHopfAlgebra.ofConv_reducedPower_mul_reducedPower i j x
  simp only [WithConv.ofConv_sum, LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul (ZMod 2),
    WithConv.ofConv_smul, LinearMap.smul_apply, h]
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod 2)] using
    isAdemFamily_iff.1 (isAdemFamily_coeff_coeff_of_mem_adjoin hf) i j hij

/-- The homomorphism from the mod 2 Steenrod algebra to the convolution dual of the Milnor Hopf
algebra `𝔽₂[ξ₁, ξ₂, …]` which sends `Sq^i` to the functional dual to `ξ₁ ^ i`. -/
noncomputable def toMilnorDual :
    ModTwoSteenrodAlgebra →ₐ[ZMod 2] ConvolutionDual (ZMod 2) (MilnorHopfAlgebra (ZMod 2) 2) :=
  lift (MilnorHopfAlgebra.reducedPower (ZMod 2) 2) MilnorHopfAlgebra.reducedPower_zero
    isAdemFamily_reducedPower_mul_reducedPower

@[simp]
theorem toMilnorDual_steenrodSq (i : ℕ) :
    toMilnorDual (steenrodSq i) = MilnorHopfAlgebra.reducedPower (ZMod 2) 2 i :=
  lift_steenrodSq _ _ _ i

private theorem toMilnorDual_prod (l : List ℕ) :
    toMilnorDual (l.map steenrodSq).prod =
      (l.map (MilnorHopfAlgebra.reducedPower (ZMod 2) 2)).prod := by
  simp [map_list_prod, Function.comp_def]

/-- **The admissible products are linearly independent.** -/
theorem linearIndependent_prod_steenrodSq :
    LinearIndependent (ZMod 2) fun l : {l // IsAdmissibleSequence 2 l} ↦
      ((l : List ℕ).map steenrodSq).prod := by
  refine .of_comp toMilnorDual.toLinearMap ?_
  simpa [Function.comp_def, toMilnorDual_prod] using
    MilnorHopfAlgebra.linearIndependent_prod_reducedPower (ZMod 2) 2

/-- **The Serre–Cartan basis** of the mod 2 Steenrod algebra: the products `Sq^i₁ ⋯ Sq^iₖ` with
`iⱼ ≥ 2 iⱼ₊₁` and `iₖ > 0`. -/
noncomputable def admissibleBasis :
    Module.Basis {l // IsAdmissibleSequence 2 l} (ZMod 2) ModTwoSteenrodAlgebra :=
  .mk linearIndependent_prod_steenrodSq span_prod_steenrodSq.ge

@[simp]
theorem admissibleBasis_apply (l : {l // IsAdmissibleSequence 2 l}) :
    admissibleBasis l = ((l : List ℕ).map steenrodSq).prod := by
  simp [admissibleBasis]

/-- **Milnor's theorem**, injectivity: an element of the mod 2 Steenrod algebra is determined by its
functional on the Milnor Hopf algebra. -/
theorem toMilnorDual_injective : Function.Injective toMilnorDual := by
  refine LinearMap.injective_of_linearIndependent (f := toMilnorDual.toLinearMap)
    span_prod_steenrodSq ?_
  simpa [Function.comp_def, toMilnorDual_prod] using
    MilnorHopfAlgebra.linearIndependent_prod_reducedPower (ZMod 2) 2

/-- **Milnor's theorem**, image: the functionals given by elements of the mod 2 Steenrod algebra are
those in the graded dual of the Milnor Hopf algebra, which is the union of the duals of its finite
quotients `𝔽₂[ξ₁, ξ₂, …] ⧸ (ξₛ ^ 2 ^ r | r + s ≥ N)`. -/
theorem range_toMilnorDual :
    toMilnorDual.range =
      ⨆ N, ((MilnorHopfAlgebra.chainHopfIdeal (ZMod 2) 2 N).toIdeal.restrictScalars
        (ZMod 2)).dualAnnihilatorSubalgebra := by
  have h : Subalgebra.toSubmodule toMilnorDual.range =
      Submodule.map toMilnorDual.toLinearMap ⊤ := by
    ext
    simp
  rw [← Subalgebra.toSubmodule_inj, ← MilnorHopfAlgebra.span_prod_reducedPower _ _ (by simp), h,
    ← span_prod_steenrodSq, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, AlgHom.toLinearMap_apply, toMilnorDual_prod]

/-- **Milnor's isomorphism** from the mod 2 Steenrod algebra to the graded dual of the Milnor Hopf
algebra `𝔽₂[ξ₁, ξ₂, …]`, sending `Sq^i` to the functional dual to `ξ₁ ^ i`. -/
noncomputable def equivMilnorGradedDual :
    ModTwoSteenrodAlgebra ≃ₐ[ZMod 2]
      ↥(⨆ N, ((MilnorHopfAlgebra.chainHopfIdeal (ZMod 2) 2 N).toIdeal.restrictScalars
        (ZMod 2)).dualAnnihilatorSubalgebra) :=
  (AlgEquiv.ofInjective toMilnorDual toMilnorDual_injective).trans
    (Subalgebra.equivOfEq _ _ range_toMilnorDual)

@[simp]
theorem coe_equivMilnorGradedDual (x : ModTwoSteenrodAlgebra) :
    (equivMilnorGradedDual x : ConvolutionDual (ZMod 2) (MilnorHopfAlgebra (ZMod 2) 2)) =
      toMilnorDual x := (rfl)

end ModTwoSteenrodAlgebra

end TauCeti
