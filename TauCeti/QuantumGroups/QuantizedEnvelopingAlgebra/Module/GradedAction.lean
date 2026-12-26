/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist

/-!
# The graded actions of the two halves on modules

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type, and let `f`
be Lusztig's algebra, graded by `Q⁺ = ⊕ ℕ αᵢ`, with the map `x ↦ x⁻` onto `U⁻`. For a vector `m` of
a `U`-module `M` we name the linear map `f → M`, `x ↦ x⁻ m`, and show that `f_γ` maps `M_μ` into
`M_(μ - γ)`. Through the map `x ↦ x⁺` onto `U⁺`, it maps `M_μ` into `M_(μ + γ)`. These hold for
every parameter `q`. For the positive half we define local finiteness of the action: each vector is
killed by all but finitely many of the components `f_γ`, acting through the map `x ↦ x⁺`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalfSmul`: the map `f → M`, `x ↦ x⁻ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite`: the positive half acts locally
  finitely.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_mem_weightSpace`: `(f_γ)⁻ M_μ ⊆ M_(μ - γ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_smul_mem_weightSpace`: `(f_γ)⁺ M_μ ⊆ M_(μ + γ)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.4.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)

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
    (h : nu + Finsupp.linearCombination ℕ D.root γ = mu) :
    negativeHalf D q x • m ∈ weightSpace D q M nu := by
  rw [halfGradedPiece_eq_wordSpan, GradedAlgebra.wordSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w, rfl, rfl⟩ := hw
    have hsum : Finsupp.linearCombination ℕ D.root (w.map fun i => Finsupp.single i 1).sum =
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

/-! ### The action of the positive half -/

/-- The component of degree `γ` of the positive half maps `M_μ` into `M_(μ + γ)`. -/
theorem positiveHalf_smul_mem_weightSpace {mu nu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} {x : H} (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = nu) :
    positiveHalf D q x • m ∈ weightSpace D q M nu := by
  -- On the Chevalley twist `x⁻` acts as `x⁺`, and weights change sign.
  have h' := negativeHalf_smul_mem_weightSpace (nu := -nu)
    ((chevalleyTwist_mem_weightSpace_iff (mu := -mu)).mpr (by rwa [neg_neg])) hx (by rw [← h]; abel)
  rwa [smul_chevalleyTwist, chevalleyInvolution_negativeHalf,
    chevalleyTwist_mem_weightSpace_iff, neg_neg] at h'

end TauCeti.QuantizedEnvelopingAlgebra
