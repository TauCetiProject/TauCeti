/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

import Mathlib.Data.Finsupp.Interval
import TauCeti.Algebra.Group.Action.List

/-!
# The graded actions of the two halves on modules

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type, and let `f`
be Lusztig's algebra, graded by `Q⁺ = ⊕ ℕ αᵢ`, with the map `x ↦ x⁻` onto `U⁻`. For a vector `m` of
a `U`-module `M` we name the linear map `f → M`, `x ↦ x⁻ m`, and show that `f_γ` maps `M_μ` into
`M_(μ - γ)`. Through the map `x ↦ x⁺` onto `U⁺`, `f_γ` maps `M_μ` into `M_(μ + γ)`.

For the positive half we define local finiteness of the action: each vector is killed by all but
finitely many of the components `f_γ`. It holds for a type-1 weight module if for each weight `μ`
only finitely many `μ + γ` with `γ ∈ Q⁺` are weights, and in particular if all weights lie in
`λ - Q⁺`. For finitely many simple roots it holds if each vector is killed by all words of some
length in the `Eᵢ`, as in the modules in `O_int`. All results are for an arbitrary parameter `q`.

If `q` is nonzero and not a root of unity, the weight spaces are independent. So if `m` has weight
`λ` and `x⁻ m` has weight `λ - γ`, then `x⁻ m = (x_γ)⁻ m`, where `x_γ` is the component of `x` of
degree `γ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalfSmul`: the map `f → M`, `x ↦ x⁻ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite`: the positive half acts locally
  finitely.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_smul_eq_zero_of_e_smul_e_smul_eq_zero`: the
  components of degree other than `0` and `αᵢ` kill a vector `m` with `Eⱼ m = 0` for `j ≠ i` and
  `Eⱼ Eᵢ m = 0` for all `j`.
* `TauCeti.QuantizedEnvelopingAlgebra.negativeHalf_smul_mem_weightSpace`: `(f_γ)⁻ M_μ ⊆ M_(μ - γ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_smul_mem_weightSpace`: `(f_γ)⁺ M_μ ⊆ M_(μ + γ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.isPositiveLocallyFinite`,
  `IsTypeOneWeightModule.isPositiveLocallyFinite_of_forall_exists_add_eq`: local finiteness of the
  positive half from the two conditions on weights.
* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite.of_surjective`: local finiteness
  passes to quotients.
* `TauCeti.QuantizedEnvelopingAlgebra.IsPositiveLocallyFinite.exists_list_prod_e_smul_eq_zero`: if
  the positive half acts locally finitely, each vector is killed by all `E`-words of some length.
* `TauCeti.QuantizedEnvelopingAlgebra.isPositiveLocallyFinite_of_span_eq_top`: local finiteness can
  be checked on a spanning set.
* `isPositiveLocallyFinite_of_forall_exists_list_prod_e_smul_eq_zero`: for finitely many simple
  roots, local finiteness from the vanishing of all `E`-words of some length on each vector, with
  the case `InOint.isPositiveLocallyFinite` of the modules in `O_int`.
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

variable {D q} in
/-- Local finiteness of the action of the positive half passes to quotients. -/
theorem IsPositiveLocallyFinite.of_surjective {M N : Type*} [AddCommGroup M]
    [Module (QuantizedEnvelopingAlgebra D q) M] [AddCommGroup N]
    [Module (QuantizedEnvelopingAlgebra D q) N]
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (hg : Function.Surjective g)
    (h : IsPositiveLocallyFinite D q M) : IsPositiveLocallyFinite D q N := fun n => by
  obtain ⟨m, rfl⟩ := hg n
  exact (h m).subset fun γ ⟨x, hx, hxm⟩ =>
    ⟨x, hx, fun h0 => hxm (by rw [← map_smul, h0, map_zero])⟩

variable {D q M} in
/-- If the positive half acts locally finitely, then each vector is killed by all `E`-words of some
length. There may be infinitely many simple roots. For finitely many simple roots the converse is
`isPositiveLocallyFinite_of_forall_exists_list_prod_e_smul_eq_zero`. -/
theorem IsPositiveLocallyFinite.exists_list_prod_e_smul_eq_zero (h : IsPositiveLocallyFinite D q M)
    (m : M) : ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 := by
  obtain ⟨L, hL⟩ := ((isPositiveLocallyFinite_iff.mp h m).image Finsupp.degree).bddAbove
  refine ⟨L + 1, fun w hw => by_contra fun hwm => ?_⟩
  -- The word is the image of an element of `f` of degree `L + 1`.
  have hmem := SetLike.list_prod_map_mem_graded (A := 𝒢) w (fun i => Finsupp.single i 1)
    (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q))
    fun i _ => halfGenerator_mem_halfGradedPiece _ _ i
  have hle := hL (Set.mem_image_of_mem Finsupp.degree ⟨_, hmem, by
    simpa [map_list_prod, Function.comp_def] using hwm⟩)
  have hdeg : (w.map fun i => Finsupp.single i 1).sum.degree = w.length := by
    simp [map_list_sum, Function.comp_def]
  lia

end LocallyFinite

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- Let `f` act on `M` through a homomorphism `ρ` to `U`. If the words of degree `γ` in the
generators of `f` map `m` into a subspace, then so does the whole component `f_γ`. -/
private theorem smul_mem_of_forall_words {ρ : H →ₐ[K] QuantizedEnvelopingAlgebra D q} {m : M}
    {S : Submodule K M} {γ : ι →₀ ℕ}
    (hw : ∀ w : List ι, (w.map fun i => Finsupp.single i 1).sum = γ →
      ρ (w.map (halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q))).prod • m ∈ S)
    {x : H} (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ) :
    ρ x • m ∈ S := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  exact (GradedAlgebra.wordSpan_le_iff γ (S.comap (((LinearMap.toSpanSingleton
    (QuantizedEnvelopingAlgebra D q) M m).restrictScalars K) ∘ₗ ρ.toLinearMap))).mpr hw hx

/-! ### The action of the negative half -/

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
  refine smul_mem_of_forall_words (fun w hw => ?_) hx
  have hsum : D.degreeWeight γ = (w.map D.root).sum := by
    simp [← hw, map_list_sum, Function.comp_def]
  have hprod : negativeHalf D q (w.map (halfGenerator (cartanBraiding D q)
      (cartanBraiding_symm D q))).prod = (w.map (f D q)).prod := by
    simp [map_list_prod, Function.comp_def]
  rw [hprod, ← add_sub_cancel_right nu (w.map D.root).sum, ← hsum, h, hsum]
  exact list_prod_f_smul_mem_weightSpace hm w

/-! ### The action of the positive half -/

/-- If the `E`-words of degree `γ` map `m` into a subspace, then so does the whole component of
degree `γ` of the positive half. -/
theorem positiveHalf_smul_mem_of_forall_words {m : M} {S : Submodule K M} {γ : ι →₀ ℕ}
    (hw : ∀ w : List ι, (w.map fun i => Finsupp.single i 1).sum = γ →
      (w.map (e D q)).prod • m ∈ S)
    {x : H} (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ) :
    positiveHalf D q x • m ∈ S :=
  smul_mem_of_forall_words (fun w h => by
    simpa [map_list_prod, Function.comp_def] using hw w h) hx

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- If every `Eⱼ` with `j ≠ i` kills `m`, and every `Eⱼ` kills `Eᵢ m`, then the components of the
positive half of degree other than `0` and `αᵢ` kill `m`. -/
theorem positiveHalf_smul_eq_zero_of_e_smul_e_smul_eq_zero {m : M} {i : ι}
    (h1 : ∀ j ≠ i, e D q j • m = 0) (h2 : ∀ j, e D q j • e D q i • m = 0) {γ : ι →₀ ℕ}
    (hγ : γ ≠ 0) (hγ' : γ ≠ Finsupp.single i 1) {x : H}
    (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ) :
    positiveHalf D q x • m = 0 := by
  -- `K` acts on `M` through `U`.
  let := Module.compHom M (algebraMap K (QuantizedEnvelopingAlgebra D q))
  have : IsScalarTower K (QuantizedEnvelopingAlgebra D q) M := .of_algebraMap_smul fun _ _ => rfl
  refine (Submodule.mem_bot K).mp (positiveHalf_smul_mem_of_forall_words (fun w hw => ?_) hx)
  rw [Submodule.mem_bot]
  induction w using List.reverseRecOn with
  | nil => exact absurd hw.symm (by simpa using hγ)
  | append_singleton w j _ =>
    rw [List.map_append, List.prod_append, mul_smul, List.map_singleton, List.prod_singleton]
    by_cases hj : j = i
    · subst hj
      induction w using List.reverseRecOn with
      | nil => exact absurd hw.symm (by simpa using hγ')
      | append_singleton w l _ => simp [mul_smul, h2]
    · rw [h1 j hj, smul_zero]

/-- The component of degree `γ` of the positive half maps `M_μ` into `M_(μ + γ)`. -/
theorem positiveHalf_smul_mem_weightSpace {mu nu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} {x : H} (hx : x ∈ halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q) γ)
    (h : mu + D.degreeWeight γ = nu) :
    positiveHalf D q x • m ∈ weightSpace D q M nu := by
  refine positiveHalf_smul_mem_of_forall_words (fun w hw => ?_) hx
  have hsum : D.degreeWeight γ = (w.map D.root).sum := by
    simp [← hw, map_list_sum, Function.comp_def]
  rw [← h, hsum]
  exact list_prod_e_smul_mem_weightSpace hm w

/-! ### Criteria for local finiteness -/

variable (D q M) in
/-- The vectors killed by all but finitely many components of the positive half. -/
private def finiteVectors : Submodule K M where
  carrier := {m | {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
    positiveHalf D q x • m ≠ 0}.Finite}
  add_mem' {a b} ha hb := (ha.union hb).subset fun γ ⟨x, hx, h⟩ => by
    by_cases hxa : positiveHalf D q x • a = 0
    · exact Or.inr ⟨x, hx, fun hxb => h (by rw [smul_add, hxa, hxb, add_zero])⟩
    · exact Or.inl ⟨x, hx, hxa⟩
  zero_mem' := by simp
  smul_mem' c m hm := hm.subset fun γ ⟨x, hx, h⟩ =>
    ⟨x, hx, fun h0 => h (by rw [smul_comm, h0, smul_zero])⟩

/-- The positive half acts locally finitely if each vector of a spanning set is killed by all but
finitely many of its components. -/
theorem isPositiveLocallyFinite_of_span_eq_top {S : Set M} (hS : Submodule.span K S = ⊤)
    (h : ∀ m ∈ S, {γ : ι →₀ ℕ | ∃ x ∈ halfGradedPiece _ (cartanBraiding_symm D q) γ,
      positiveHalf D q x • m ≠ 0}.Finite) : IsPositiveLocallyFinite D q M :=
  isPositiveLocallyFinite_iff.mpr fun _ =>
    (hS ▸ Submodule.span_le.mpr h : (⊤ : Submodule K M) ≤ finiteVectors D q M) Submodule.mem_top

/-- If for each `μ` only finitely many `μ + γ`, `γ ∈ Q⁺`, are weights of a type-1 weight module,
then the positive half acts locally finitely. -/
theorem IsTypeOneWeightModule.isPositiveLocallyFinite (hM : IsTypeOneWeightModule D q M)
    (h : ∀ mu : X, {γ : ι →₀ ℕ |
      weightSpace D q M (mu + D.degreeWeight γ) ≠ ⊥}.Finite) :
    IsPositiveLocallyFinite D q M := by
  refine isPositiveLocallyFinite_of_span_eq_top (S := ⋃ mu, weightSpace D q M mu)
    ((Submodule.iSup_eq_span _).symm.trans (isTypeOneWeightModule_iff.mp hM)) fun m hm => ?_
  obtain ⟨mu, hm⟩ := Set.mem_iUnion.mp hm
  exact (h mu).subset fun γ ⟨x, hx, hxm⟩ hbot => hxm <| by
    simpa [hbot] using positiveHalf_smul_mem_weightSpace hm hx rfl

/-- If all weights of a type-1 weight module lie in `λ - Q⁺`, then the positive half acts locally
finitely. -/
theorem IsTypeOneWeightModule.isPositiveLocallyFinite_of_forall_exists_add_eq {lam : X}
    (hM : IsTypeOneWeightModule D q M) (h : ∀ mu, weightSpace D q M mu ≠ ⊥ →
      ∃ δ : ι →₀ ℕ, mu + D.degreeWeight δ = lam) :
    IsPositiveLocallyFinite D q M := by
  refine hM.isPositiveLocallyFinite fun mu => ?_
  by_cases hmu : ∃ β : ι →₀ ℕ, mu + D.degreeWeight β = lam
  · obtain ⟨β, hβ⟩ := hmu
    refine (Set.finite_Iic β).subset fun γ hγ => ?_
    obtain ⟨δ, hδ⟩ := h _ hγ
    have : γ + δ = β := D.degreeWeight_injective <| by
      rw [map_add]
      exact add_left_cancel (a := mu) (by rw [← add_assoc, hδ, hβ])
    exact Set.mem_Iic.mpr (this ▸ le_self_add)
  · refine Set.finite_empty.subset fun γ hγ => (hmu ?_).elim
    obtain ⟨δ, hδ⟩ := h _ hγ
    exact ⟨γ + δ, by rw [map_add, ← add_assoc, hδ]⟩

/-- For finitely many simple roots, the positive half acts locally finitely if each vector is killed
by all `E`-words of some length. -/
theorem isPositiveLocallyFinite_of_forall_exists_list_prod_e_smul_eq_zero [Finite ι]
    (h : ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    IsPositiveLocallyFinite D q M := by
  refine isPositiveLocallyFinite_iff.mpr fun m => ?_
  obtain ⟨l, hl⟩ := h m
  refine (Finsupp.finite_of_degree_le l).subset fun γ ⟨x, hx, hxm⟩ => ?_
  by_contra hγ
  refine hxm ((Submodule.mem_bot K).mp (positiveHalf_smul_mem_of_forall_words (fun w hw => ?_) hx))
  have hlen : γ.degree = w.length := by
    simp [← hw, map_list_sum, Function.comp_def]
  exact (Submodule.mem_bot K).mpr
    (list_prod_map_smul_eq_zero_of_le_length hl (hlen ▸ (not_le.mp hγ).le))

/-- For finitely many simple roots, the positive half acts locally finitely on a module in
`O_int`. -/
theorem InOint.isPositiveLocallyFinite [Finite ι] (hM : InOint D q M) :
    IsPositiveLocallyFinite D q M :=
  isPositiveLocallyFinite_of_forall_exists_list_prod_e_smul_eq_zero
    hM.exists_list_prod_e_smul_eq_zero

/-! ### Components of a weight vector -/

variable {lam mu : X} {m : M}

/-- Assume that `q` is nonzero and not a root of unity, and let `m` have weight `λ`. If `x⁻ m` has
weight `μ` and `x` has no component in a degree `γ` with `μ + γ = λ`, then `x⁻ m = 0`. -/
theorem negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    (h : ∀ γ, mu + D.degreeWeight γ = lam → (decompose 𝒢 x γ : H) = 0) :
    negativeHalf D q x • m = 0 := by
  classical
  have hd := (iSupIndep_weightSpace (D := D) (M := M) hq).disjoint_biSup
    (x := mu) (y := {nu | nu ≠ mu}) (by simp)
  refine Submodule.disjoint_def.1 hd _ hx ?_
  rw [← sum_support_decompose 𝒢 x, map_sum, sum_smul]
  refine sum_mem fun γ _ => ?_
  by_cases hγ : mu + D.degreeWeight γ = lam
  · rw [h γ hγ, map_zero, zero_smul]
    exact zero_mem _
  · have hne : lam - D.degreeWeight γ ≠ mu :=
      fun h' => hγ (by rw [← h', sub_add_cancel])
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hne
      (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) (sub_add_cancel lam _)))

/-- Assume that `q` is nonzero and not a root of unity, and let `m` have weight `λ`. If `x⁻ m` has
weight `λ - γ`, then `x⁻ m = (x_γ)⁻ m` for the component `x_γ` of degree `γ`. -/
theorem negativeHalf_decompose_smul_eq (hq : IsGenericQuantumParameter q)
    (hm : m ∈ weightSpace D q M lam) {x : H} (hx : negativeHalf D q x • m ∈ weightSpace D q M mu)
    {γ : ι →₀ ℕ} (hγ : mu + D.degreeWeight γ = lam) :
    negativeHalf D q (decompose 𝒢 x γ : H) • m = negativeHalf D q x • m := by
  have hsub : negativeHalf D q (x - decompose 𝒢 x γ) • m =
      negativeHalf D q x • m - negativeHalf D q (decompose 𝒢 x γ : H) • m := by
    rw [map_sub, sub_smul]
  refine (sub_eq_zero.1 (hsub.symm.trans ?_)).symm
  refine negativeHalf_smul_eq_zero_of_forall_decompose_eq_zero hq hm (mu := mu) ?_ fun δ hδ => ?_
  · rw [hsub]
    exact sub_mem hx (negativeHalf_smul_mem_weightSpace hm (SetLike.coe_mem _) hγ)
  · obtain rfl : δ = γ := D.degreeWeight_injective (add_left_cancel (hδ.trans hγ.symm))
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
      decompose_of_mem_same _ (SetLike.coe_mem _), sub_self]

end TauCeti.QuantizedEnvelopingAlgebra
