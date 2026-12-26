/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

/-!
# The graded actions of the two halves on modules

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type, and let `f`
be Lusztig's algebra, graded by `Q⁺ = ⊕ ℕ αᵢ`, with the map `x ↦ x⁻` onto `U⁻`. For a vector `m` of
a `U`-module `M` we name the linear map `f → M`, `x ↦ x⁻ m`, and show that `f_γ` maps `M_μ` into
`M_(μ - γ)`. Both hold for every parameter `q`. For the positive half we define local finiteness of
the action: each vector is killed by all but finitely many of the components `f_γ`, acting through
the map `x ↦ x⁺` onto `U⁺`.

If `q` is nonzero and not a root of unity, the weight spaces are independent. So if `m` has weight
`λ` and `x⁻ m` has weight `λ - γ`, then `x⁻ m = (x_γ)⁻ m`, where `x_γ` is the component of `x` of
degree `γ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalfSmul`: the map `f → M`, `x ↦ x⁻ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite`: the positive half acts locally
  finitely.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_mem_weightSpace`: `(f_γ)⁻ M_μ ⊆ M_(μ - γ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero`: for
  `q` nonzero and not a root of unity and `m` of weight `λ`, a weight vector `x⁻ m` of weight `μ`
  is `0` if `x` has no component in a degree `γ` with `μ + γ = λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_decompose_smul_eq`: for `q` nonzero and not a
  root of unity and `m` of weight `λ`, `(x_γ)⁻ m = x⁻ m` when `x⁻ m` has weight `λ - γ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.4.
-/

public section

open DirectSum Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)
local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### Local finiteness for the positive half -/

section LocallyFinite

variable (D q) (M : Type*) [AddCommGroup M] [Module (QuantizedEnvelopingAlgebra D q) M]

/-- The positive half acts **locally finitely** on `M`: each vector is killed by all but finitely
many of its multidegree components. -/
def IsPositiveLocallyFinite : Prop :=
  ∀ m : M, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
    positiveHalf D q x • m ≠ 0}.Finite

variable {D q M} in
/-- The defining property of a locally finite action of the positive half. -/
theorem isPositiveLocallyFinite_iff : IsPositiveLocallyFinite D q M ↔
    ∀ m : M, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
      positiveHalf D q x • m ≠ 0}.Finite :=
  Iff.rfl

end LocallyFinite

/-! ### The action of the negative half -/

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The linear map `f → M`, `x ↦ x⁻ m`. -/
noncomputable def negativeHalfSmul (m : M) : H →ₗ[K] M :=
  ((LinearMap.toSpanSingleton (QuantizedEnvelopingAlgebra D q) M m).restrictScalars K) ∘ₗ
    (negativeHalf D q).toLinearMap

@[simp]
theorem negativeHalfSmul_apply (m : M) (x : H) :
    negativeHalfSmul m x = negativeHalf D q x • m := (rfl)

/-- The component of degree `γ` of the negative half maps `M_μ` into `M_(μ - γ)`. -/
theorem negativeHalf_smul_mem_weightSpace {mu nu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} {x : H} (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ)
    (h : nu + D.degreeWeight γ = mu) :
    negativeHalf D q x • m ∈ weightSpace D q M nu := by
  rw [halfGradedPiece_eq_wordSpan, GradedAlgebra.wordSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w, rfl, rfl⟩ := hw
    have hsum : D.degreeWeight (w.map fun i => Finsupp.single i 1).sum =
        (w.map D.root).sum := by
      simp [map_list_sum, Function.comp_def]
    have hprod : negativeHalf D q (w.map (halfGenerator (cartanBraiding D q)
        (cartanBraiding_symm D q))).prod = (w.map (f D q)).prod := by
      simp [map_list_prod, Function.comp_def]
    rw [hprod, ← add_sub_cancel_right nu (w.map D.root).sum, ← hsum, h, hsum]
    exact list_prod_f_smul_mem_weightSpace hm w
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_smul]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, smul_assoc]; exact Submodule.smul_mem _ c ha

/-! ### Components of a weight vector -/

variable {lam mu : X} {m : M}

/-- Assume that `q` is nonzero and not a root of unity, and let `m` have weight `λ`. If `x⁻ m` has
weight `μ` and `x` has no component in a degree `γ` with `μ + γ = λ`, then `x⁻ m = 0`. -/
theorem negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    (h : ∀ γ, mu + Finsupp.linearCombination ℕ D.root γ = lam → (decompose 𝒢 x γ : H) = 0) :
    negativeHalf D q x • m = 0 := by
  classical
  have hd := (iSupIndep_weightSpace (D := D) (M := M) hq).disjoint_biSup
    (x := mu) (y := {nu | nu ≠ mu}) (by simp)
  refine Submodule.disjoint_def.1 hd _ hx ?_
  rw [← sum_support_decompose 𝒢 x, map_sum, sum_smul]
  refine sum_mem fun γ _ => ?_
  by_cases hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam
  · rw [h γ hγ, map_zero, zero_smul]
    exact zero_mem _
  · have hne : lam - Finsupp.linearCombination ℕ D.root γ ≠ mu :=
      fun h' => hγ (by rw [← h', sub_add_cancel])
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
      (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) (sub_add_cancel lam _)))

/-- Assume that `q` is nonzero and not a root of unity, and let `m` have weight `λ`. If `x⁻ m` has
weight `λ - γ`, then `x⁻ m = (x_γ)⁻ m` for the component `x_γ` of degree `γ`. -/
theorem negativeHalf_decompose_smul_eq (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} (hγ : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    negativeHalf D q (decompose 𝒢 x γ : H) • m = negativeHalf D q x • m := by
  have hsub : negativeHalf D q (x - decompose 𝒢 x γ) • m =
      negativeHalf D q x • m - negativeHalf D q (decompose 𝒢 x γ : H) • m := by
    rw [map_sub, sub_smul]
  refine (sub_eq_zero.1 (hsub.symm.trans ?_)).symm
  refine negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero hq hm (mu := mu) ?_ fun δ hδ => ?_
  · rw [hsub]
    exact sub_mem hx (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) hγ)
  · obtain rfl : δ = γ :=
      (D.linearIndependent_root.restrict_scalars' ℕ) (add_left_cancel (hδ.trans hγ.symm))
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      decompose_of_mem_same _ (SetLike.coe_mem _), sub_self]

end TauCeti.QuantizedEnvelopingAlgebra
