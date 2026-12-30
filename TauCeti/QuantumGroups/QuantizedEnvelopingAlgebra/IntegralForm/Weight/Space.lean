/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Submodule.EqOn
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SpecializedGrading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Character
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization

/-!
# Vectors of weight `μ` in modules over the specialized integral form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. A vector of a `U_R`-module has weight `μ ∈ X` if every `K_y` acts on it by `v^⟨μ, y⟩` and
every `[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]`. Over every `R` the weight spaces of different
weights are independent, because the toral binomials separate the weights by the values `0` and `1`.
This fails for the conditions on the `K_y` alone, which do not depend on `μ` if `v = 1` in `R`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.toralWeightSpace D R M μ`: the vectors of weight `μ` in `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_toralWeightSpace`: the weight spaces are
  independent, over every `R`.
* `LinearMap.eq_zero_of_toralWeightSpace_eq_bot`: a `U_R`-linear map from a sum of weight spaces to
  a module with no weight in common with the source is zero.
* `LinearMap.toralWeightSpace_eq_bot_of_injective`: the weights of a submodule are weights of the
  module.
* `LinearMap.map_toralWeightSpace_of_surjective`: a surjective `U_R`-linear map from a sum of weight
  spaces maps the vectors of weight `μ` onto the vectors of weight `μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_toralWeightSpace`: an element of `U_R` of degree `ν`
  maps weight `μ` to weight `μ + ν`.
* `specializedDividedE_smul_mem_toralWeightSpace`, `specializedDividedF_smul_mem_toralWeightSpace`
  (same namespace): `Eᵢ^(n)` and `Fᵢ^(n)` shift the weight by `nαᵢ` and `-nαᵢ`.
* `one_tmul_smul_of_mem_toralWeightSpace` (same namespace): toral elements act on vectors of weight
  `μ` by their values at the character `e_y ↦ v^⟨μ, y⟩`.
* `specializedToralBinomialPow_smul_of_mem_toralWeightSpace` (same namespace): the value of
  `[K_(d y); c choose n]`, in the parameter `v^d` with `d > 0`, on a vector of weight `μ`.
* `specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace` (same namespace): the value of
  `[Kᵢ; 0 choose n]` on a vector of weight `μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 23.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter (FractionRing ℤ[T;T⁻¹])
local notation "U" =>
  QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))

variable (D R M) in
/-- The vectors of weight `μ` of a `U_R`-module: every `K_y` acts by `v^⟨μ, y⟩` and every
`[K_y; c choose n]` by `[⟨μ, y⟩ + c choose n]`. -/
def toralWeightSpace (μ : X) : Submodule R M where
  carrier := {m | (∀ y, specializedK D R y • m =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) • m) ∧
    ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D R y c n • m =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m}
  zero_mem' := ⟨fun _ => by rw [smul_zero, smul_zero], fun _ _ _ => by rw [smul_zero, smul_zero]⟩
  add_mem' hm hm' := ⟨fun y => by rw [smul_add, hm.1, hm'.1, smul_add],
    fun y c n => by rw [smul_add, hm.2, hm'.2, smul_add]⟩
  smul_mem' a m hm := ⟨fun y => by rw [smul_algebra_smul_comm, hm.1, smul_comm],
    fun y c n => by rw [smul_algebra_smul_comm, hm.2, smul_comm]⟩

theorem mem_toralWeightSpace {μ : X} {m : M} : m ∈ toralWeightSpace D R M μ ↔
    (∀ y, specializedK D R y • m = algebraMap ℤ[T;T⁻¹] R (T (D.pairing μ y)) • m) ∧
      ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D R y c n • m =
        algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m :=
  Iff.rfl

/-- A `U_R`-linear map preserves weights. -/
theorem _root_.LinearMap.map_mem_toralWeightSpace {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module (IntegralFormBaseChange D R) M'] [IsScalarTower R (IntegralFormBaseChange D R) M']
    (g : M →ₗ[IntegralFormBaseChange D R] M') {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ) :
    g m ∈ toralWeightSpace D R M' μ :=
  ⟨fun y => by rw [← map_smul, hm.1, LinearMap.map_smul_of_tower],
    fun y c n => by rw [← map_smul, hm.2, LinearMap.map_smul_of_tower]⟩

/-- An injective `U_R`-linear map preserves and reflects weights. -/
theorem _root_.LinearMap.map_mem_toralWeightSpace_iff {M' : Type*} [AddCommGroup M'] [Module R M']
    [Module (IntegralFormBaseChange D R) M'] [IsScalarTower R (IntegralFormBaseChange D R) M']
    (g : M →ₗ[IntegralFormBaseChange D R] M') (hg : Function.Injective g) {μ : X} {m : M} :
    g m ∈ toralWeightSpace D R M' μ ↔ m ∈ toralWeightSpace D R M μ :=
  ⟨fun hm => ⟨fun y => hg (by rw [map_smul, hm.1, LinearMap.map_smul_of_tower]),
    fun y c n => hg (by rw [map_smul, hm.2, LinearMap.map_smul_of_tower])⟩,
    g.map_mem_toralWeightSpace⟩

/-- An element of a `U_R`-submodule has weight `μ` exactly when it has weight `μ` in the module. -/
@[simp]
theorem mem_toralWeightSpace_submodule_iff {N : Submodule (IntegralFormBaseChange D R) M} {μ : X}
    {m : N} : m ∈ toralWeightSpace D R N μ ↔ (m : M) ∈ toralWeightSpace D R M μ :=
  ⟨fun hm => N.subtype.map_mem_toralWeightSpace hm, fun hm =>
    (N.subtype.map_mem_toralWeightSpace_iff (M := N) (M' := M) N.injective_subtype).mp hm⟩

/-- If `M` embeds into a `U_R`-module without nonzero vectors of weight `μ`, then `M` has none. -/
theorem _root_.LinearMap.toralWeightSpace_eq_bot_of_injective {M' : Type*} [AddCommGroup M']
    [Module R M'] [Module (IntegralFormBaseChange D R) M']
    [IsScalarTower R (IntegralFormBaseChange D R) M'] (g : M →ₗ[IntegralFormBaseChange D R] M')
    (hg : Function.Injective g) {μ : X} (h : toralWeightSpace D R M' μ = ⊥) :
    toralWeightSpace D R M μ = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hm => (map_eq_zero_iff g hg).mp
    ((Submodule.mem_bot R).mp (h ▸ g.map_mem_toralWeightSpace hm))

/-- **There are no nonzero `U_R`-linear maps between modules without a common weight**, if the
source is the sum of its weight spaces. -/
theorem _root_.LinearMap.eq_zero_of_toralWeightSpace_eq_bot {M' : Type*} [AddCommGroup M']
    [Module R M'] [Module (IntegralFormBaseChange D R) M']
    [IsScalarTower R (IntegralFormBaseChange D R) M']
    (h : ⨆ μ, toralWeightSpace D R M μ = ⊤)
    (h' : ∀ μ, toralWeightSpace D R M μ ≠ ⊥ → toralWeightSpace D R M' μ = ⊥)
    (g : M →ₗ[IntegralFormBaseChange D R] M') : g = 0 := by
  refine Submodule.hom_ext_of_iSup_eq_top h fun μ m hm => ?_
  by_cases hμ : toralWeightSpace D R M μ = ⊥
  · rw [hμ, Submodule.mem_bot] at hm
    rw [hm, map_zero, map_zero]
  · have hg := g.map_mem_toralWeightSpace hm
    rwa [h' μ hμ, Submodule.mem_bot] at hg

/-- Some toral element fixes the vectors of weight `μ`, annihilates those of weight `ν ≠ μ`, and
preserves every weight space. -/
private theorem exists_smul_eq_self_and_smul_eq_zero {μ ν : X} (h : μ ≠ ν) :
    ∃ u : IntegralFormBaseChange D R, (∀ m ∈ toralWeightSpace D R M μ, u • m = m) ∧
      (∀ m ∈ toralWeightSpace D R M ν, u • m = 0) ∧
      ∀ ρ, ∀ m ∈ toralWeightSpace D R M ρ, u • m ∈ toralWeightSpace D R M ρ := by
  obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y ≠ D.pairing ν y := by
    by_contra! hc
    exact h ((LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext hc))
  -- If `⟨ρ, y⟩ < ⟨σ, y⟩`, then `[K_y; -⟨ρ, y⟩ choose ⟨σ, y⟩ - ⟨ρ, y⟩]` is `0` on weight `ρ` and `1`
  -- on weight `σ`.
  have key {ρ σ : X} (hlt : D.pairing ρ y < D.pairing σ y) : ∃ u : IntegralFormBaseChange D R,
      (∀ m ∈ toralWeightSpace D R M ρ, u • m = 0) ∧ (∀ m ∈ toralWeightSpace D R M σ, u • m = m) ∧
      ∀ τ, ∀ m ∈ toralWeightSpace D R M τ, u • m ∈ toralWeightSpace D R M τ := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
    have h0 : 0 < n := by omega
    refine ⟨specializedToralBinomial D R y (-D.pairing ρ y) n, fun m hm => ?_, fun m hm => ?_,
      fun τ m hm => ?_⟩
    · rw [hm.2, add_neg_cancel, ← Nat.cast_zero, signedLaurentQuantumBinomial_natCast,
        laurentQuantumBinomial_eq_zero_of_lt h0, map_zero, zero_smul]
    · rw [hm.2, ← sub_eq_add_neg, hn, signedLaurentQuantumBinomial_natCast,
        laurentQuantumBinomial_self, map_one, one_smul]
    · rw [hm.2]
      exact Submodule.smul_mem _ _ hm
  rcases hy.lt_or_gt with hlt | hlt
  · obtain ⟨u, h0, h1, hu⟩ := key hlt
    refine ⟨1 - u, fun m hm => ?_, fun m hm => ?_, fun ρ m hm => ?_⟩
    · rw [sub_smul, one_smul, h0 m hm, sub_zero]
    · rw [sub_smul, one_smul, h1 m hm, sub_self]
    · rw [sub_smul, one_smul]
      exact sub_mem hm (hu ρ m hm)
  · obtain ⟨u, h0, h1, hu⟩ := key hlt
    exact ⟨u, h1, h0, hu⟩

variable (D R M) in
/-- **The weight spaces of different weights are independent**, over every commutative
`ℤ[v, v⁻¹]`-algebra `R` and for every `U_R`-module `M`. -/
theorem iSupIndep_toralWeightSpace : iSupIndep (toralWeightSpace D R M) := by
  classical
  -- For finitely many weights `ν ≠ μ`, a product of the elements above fixes weight `μ` and
  -- annihilates every `ν`.
  have key (μ : X) (s : Finset X) (hs : μ ∉ s) : ∃ u : IntegralFormBaseChange D R,
      (∀ m ∈ toralWeightSpace D R M μ, u • m = m) ∧
        ∀ ν ∈ s, ∀ m ∈ toralWeightSpace D R M ν, u • m = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun m _ => one_smul _ m, by simp⟩
    | insert ν s _ ih =>
      rw [Finset.mem_insert, not_or] at hs
      obtain ⟨u, h1, h0⟩ := ih hs.2
      obtain ⟨u', h1', h0', hu'⟩ := exists_smul_eq_self_and_smul_eq_zero (D := D) (R := R)
        (M := M) hs.1
      refine ⟨u * u', fun m hm => by rw [mul_smul, h1' m hm, h1 m hm], fun ρ hρ m hm => ?_⟩
      rw [mul_smul]
      rcases Finset.mem_insert.1 hρ with rfl | hρ
      · rw [h0' m hm, smul_zero]
      · exact h0 ρ hρ _ (hu' ρ m hm)
  refine iSupIndep_def.2 fun μ => Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx'
  obtain ⟨u, h1, h0⟩ := key μ (g.support.erase μ) (Finset.notMem_erase _ _)
  rw [← h1 _ hx, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have hne : ν ≠ μ := by
    rintro rfl
    simpa [Finsupp.mem_support_iff.1 hν] using hg ν
  exact h0 ν (Finset.mem_erase.2 ⟨hne, hν⟩) _ (by simpa [hne] using hg ν)

/-- If `M` is the sum of its weight spaces, then a surjective `U_R`-linear map `g : M → M'` maps the
vectors of weight `μ` onto the vectors of weight `μ`: `g(M_μ) = M'_μ`. -/
theorem _root_.LinearMap.map_toralWeightSpace_of_surjective {M' : Type*} [AddCommGroup M']
    [Module R M'] [Module (IntegralFormBaseChange D R) M']
    [IsScalarTower R (IntegralFormBaseChange D R) M'] (h : ⨆ μ, toralWeightSpace D R M μ = ⊤)
    (g : M →ₗ[IntegralFormBaseChange D R] M') (hg : Function.Surjective g) (μ : X) :
    (toralWeightSpace D R M μ).map (g.restrictScalars R) = toralWeightSpace D R M' μ := by
  have hle : (fun ν => (toralWeightSpace D R M ν).map (g.restrictScalars R)) ≤
      toralWeightSpace D R M' :=
    fun _ => Submodule.map_le_iff_le_comap.mpr fun _ hm => g.map_mem_toralWeightSpace hm
  have htop : ⨆ ν, (toralWeightSpace D R M ν).map (g.restrictScalars R) = ⊤ := by
    rw [← Submodule.map_iSup, h, Submodule.map_top, LinearMap.range_eq_top]
    exact hg
  exact congrFun (((iSupIndep_toralWeightSpace D R M').le_iff_eq_of_iSup_eq_top htop).mp hle) μ

private theorem one_tmul_smul_smul (a : ℤ[T;T⁻¹]) (x : integralForm D K₀) (m : M) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (a • x) : IntegralFormBaseChange D R) • m =
      algebraMap ℤ[T;T⁻¹] R a • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) • m := by
  rw [tmul_smul, ← algebraMap_smul R a, smul_assoc]

omit [Module R M] [IsScalarTower R (IntegralFormBaseChange D R) M] in
private theorem one_tmul_mul_smul (x y : integralForm D K₀) (m : M) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (x * y) : IntegralFormBaseChange D R) • m =
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) •
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] y : IntegralFormBaseChange D R) • m := by
  rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- An element `1 ⊗ x` with `x` of degree `c` maps vectors of weight `μ` to vectors of weight
`μ + ∑ cᵢαᵢ`. -/
theorem one_tmul_smul_mem_toralWeightSpace {x : integralForm D K₀} {c : ι →₀ ℤ}
    (hx : (x : U) ∈ gradedPiece D v c) {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D R) • m ∈
      toralWeightSpace D R M (μ + Finsupp.linearCombination ℤ D.root c) := by
  refine ⟨fun y => ?_, fun y b n => ?_⟩
  · have h : (⟨_, k_mem_integralForm y⟩ : integralForm D K₀) * x =
        (T (D.pairing (Finsupp.linearCombination ℤ D.root c) y) : ℤ[T;T⁻¹]) •
          (x * ⟨_, k_mem_integralForm y⟩) := Subtype.ext <| by
      rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← algebraMap_smul K₀,
        algebraMap_T_eq_laurentParameter_zpow]
      exact k_mul_of_mem_gradedPiece y hx
    rw [specializedK_def, ← one_tmul_mul_smul, h, one_tmul_smul_smul, one_tmul_mul_smul,
      ← specializedK_def, hm.1, smul_algebra_smul_comm]
    simp only [smul_smul, ← map_mul, ← T_add, map_add, LinearMap.add_apply, add_comm]
  · have h : (⟨_, toralBinomial_mem_integralForm y b n⟩ : integralForm D K₀) * x =
        x * ⟨_, toralBinomial_mem_integralForm y
          (b + D.pairing (Finsupp.linearCombination ℤ D.root c) y) n⟩ :=
      Subtype.ext (toralBinomial_mul_of_k_mul (k_mul_of_mem_gradedPiece y hx) b n)
    rw [specializedToralBinomial_def, ← one_tmul_mul_smul, h, one_tmul_mul_smul,
      ← specializedToralBinomial_def, hm.2, smul_algebra_smul_comm, map_add,
      LinearMap.add_apply, add_assoc, add_comm b]

variable [DecidableEq X] in
/-- An element of `U_R` of degree `ν` maps vectors of weight `μ` to vectors of weight `μ + ν`. -/
theorem smul_mem_toralWeightSpace {u : IntegralFormBaseChange D R} {ν : X}
    (hu : u ∈ (specializedGrading D R).piece ν) {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) : u • m ∈ toralWeightSpace D R M (μ + ν) :=
  (specializedGrading_piece_le_iff (N := (toralWeightSpace D R M (μ + ν)).comap
    ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) M m).restrictScalars R))).2
      (fun _ _ hc hx => by subst hc; exact one_tmul_smul_mem_toralWeightSpace hx hm) hu

/-- `Eᵢ^(n)` maps vectors of weight `μ` to vectors of weight `μ + nαᵢ`. -/
theorem specializedDividedE_smul_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedDividedE D R i n • m ∈ toralWeightSpace D R M (μ + n • D.root i) := by
  classical
  exact smul_mem_toralWeightSpace (specializedDividedE_mem_specializedGrading i n) hm

/-- `Fᵢ^(n)` maps vectors of weight `μ` to vectors of weight `μ - nαᵢ`. -/
theorem specializedDividedF_smul_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedDividedF D R i n • m ∈ toralWeightSpace D R M (μ - n • D.root i) := by
  classical
  rw [sub_eq_add_neg]
  exact smul_mem_toralWeightSpace (specializedDividedF_mem_specializedGrading i n) hm

/-- A toral element of `U_A` acts on vectors of weight `μ` by its value at the character
`e_y ↦ v^⟨μ, y⟩`: if `t ∈ U_A` is the image of `x` in the integral toral subalgebra under
`e_y ↦ K_y`, then `1 ⊗ t` acts by the value of `AddMonoidHom.integralToralCharacter` at `x`. -/
theorem one_tmul_smul_of_mem_toralWeightSpace {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ)
    (x : integralToralSubalgebra K₀ Y) {t : integralForm D K₀} (ht : (t : U) = torusAlgHom D v x) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] t : IntegralFormBaseChange D R) • m = algebraMap ℤ[T;T⁻¹] R
      ((D.pairing μ).toAddMonoidHom.integralToralCharacter x) • m := by
  have key : ∀ f ∈ Algebra.adjoin ℤ[T;T⁻¹] (Set.range (fun y : Y => AddMonoidAlgebra.single y
      (1 : K₀)) ∪ Set.range fun p : Y × ℤ × ℕ =>
        groupAlgebraEval K₀ p.1 (toralBinomialPolynomial v p.2.1 p.2.2)),
      ∃ (x : integralToralSubalgebra K₀ Y) (t : integralForm D K₀), x = f ∧
        (t : U) = torusAlgHom D v f ∧
        ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] t : IntegralFormBaseChange D R) • m = algebraMap ℤ[T;T⁻¹] R
          ((D.pairing μ).toAddMonoidHom.integralToralCharacter x) • m := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩
      · refine ⟨⟨_, single_mem_integralToralSubalgebra y⟩, ⟨_, k_mem_integralForm y⟩, rfl,
          by simp, ?_⟩
        rw [← specializedK_def, hm.1, AddMonoidHom.integralToralCharacter_single,
          LinearMap.toAddMonoidHom_coe]
      · refine ⟨⟨_, groupAlgebraEval_toralBinomialPolynomial_mem_integralToralSubalgebra y c n⟩,
          ⟨_, toralBinomial_mem_integralForm y c n⟩, rfl,
          (toralBinomial_def ..).trans (torusAlgHom_groupAlgebraEval ..).symm, ?_⟩
        rw [← specializedToralBinomial_def, hm.2, AddMonoidHom.integralToralCharacter_toralBinomial,
          LinearMap.toAddMonoidHom_coe]
    | algebraMap a =>
      refine ⟨algebraMap _ _ a, algebraMap _ _ a, rfl, ?_, ?_⟩
      · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K₀ (AddMonoidAlgebra K₀ Y), AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply, Subalgebra.coe_algebraMap]
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, one_tmul_smul_smul,
          ← Algebra.TensorProduct.one_def, one_smul, Algebra.algebraMap_self, RingHom.id_apply]
    | add f f' _ _ hf hf' =>
      obtain ⟨x, t, rfl, ht, h⟩ := hf
      obtain ⟨x', t', rfl, ht', h'⟩ := hf'
      refine ⟨x + x', t + t', rfl, by simp [ht, ht'], ?_⟩
      rw [map_add, map_add, add_smul, ← h, ← h', ← add_smul, ← tmul_add]
    | mul f f' _ _ hf hf' =>
      obtain ⟨x, t, rfl, ht, h⟩ := hf
      obtain ⟨x', t', rfl, ht', h'⟩ := hf'
      refine ⟨x * x', t * t', rfl, by simp [ht, ht'], ?_⟩
      rw [one_tmul_mul_smul, h', smul_algebra_smul_comm, h, smul_smul, map_mul, map_mul, mul_comm]
  obtain ⟨x', t', hx, ht', h⟩ := key x (integralToralSubalgebra_def K₀ Y ▸ x.property)
  obtain rfl : x' = x := Subtype.ext hx
  obtain rfl : t' = t := Subtype.ext (ht'.trans ht.symm)
  exact h

/-- For `d > 0`, the toral binomial `[K_(d y); c choose n]` in the parameter `v^d` acts on vectors
of weight `μ` by `[⟨μ, y⟩ + c choose n]` in `v^d`. For `d = 0` and `n > 0` the toral binomial is
`0`, since `v^0 = 1` makes its denominator vanish. -/
theorem specializedToralBinomialPow_smul_of_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (n : ℕ) :
    specializedToralBinomialPow D R d y c n • m =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) n)) • m := by
  rw [← specializedTorusHom_toralBinomial_pow, specializedTorusHom_apply,
    one_tmul_smul_of_mem_toralWeightSpace hm _ rfl,
    AddMonoidHom.integralToralCharacter_toralBinomial_pow _ hd, LinearMap.toAddMonoidHom_coe]

/-- `[Kᵢ; 0 choose n]` acts on vectors of weight `μ` by `[⟨μ, hᵢ⟩ choose n]` in `vᵢ`. -/
theorem specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace {μ : X} {m : M}
    (hm : m ∈ toralWeightSpace D R M μ) (i : ι) (n : ℕ) :
    specializedSimpleToralBinomial D R i n • m =
      algebraMap ℤ[T;T⁻¹] R (laurentEval ((isUnit_T (R := ℤ) (D.symmetrizer i)).unit)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i)) n)) • m := by
  have h : genericUnit ℤ ^ D.symmetrizer i = (isUnit_T (R := ℤ) (D.symmetrizer i)).unit :=
    Units.ext (by simp [genericUnit_val, T_pow])
  rw [← specializedToralBinomialPow_symmetrizer_coroot,
    specializedToralBinomialPow_smul_of_mem_toralWeightSpace hm (D.symmetrizer_pos i), add_zero, h]

end TauCeti.QuantizedEnvelopingAlgebra
