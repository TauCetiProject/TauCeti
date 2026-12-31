/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Calculus.IteratedDeriv.Germ
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Weakly analytic families and their jets

Many families of vectors depend analytically on a parameter although the space `W` in which they
lie carries no useful topology. The guiding example is an Eisenstein series multiplied by a scalar
function that clears its poles, a family of functions on an adelic group whose values at each point
are holomorphic in the parameter. Here analyticity is tested on a space `L` of linear functionals on
`W`, such as the evaluations and their derivatives.

A family `φ : P → W` *has weak jets* at `a` if every `ℓ ∘ φ`, `ℓ ∈ L`, is analytic at `a`, and if
for each direction `y` and each `n` the `n`-th derivatives at `0` of the functions
`t ↦ ℓ (φ (a + t • y))` are the values `ℓ w` of a single vector `w` of `W`. If `L` separates the
points of `W`, then `w` is unique. It is the `n`-th jet of `φ` in the direction `y`, and it depends
linearly on `φ`.

The families with weak jets form a space stable under multiplication by scalar functions analytic
at `a`, and a linear map `T : W → W'` compatible with the spaces of functionals maps it to the
corresponding space for `W'`, commuting with the jets. So an operator acting on `W` acts on
families, and jets intertwine the two actions.

## Main definitions

* `Submodule.weakJetFamilies L a`: the space of families `P → W` with weak jets at `a`.
* `TauCeti.weakJet hL a y n`: the `n`-th jet at `a` in the direction `y`, as a linear map from this
  space to `W`.

## Main results

* `Submodule.smul_mem_weakJetFamilies` and `TauCeti.weakJet_smul`: stability under multiplication
  by analytic functions, and the Leibniz rule for the jets.
* `Submodule.comp_mem_weakJetFamilies` and `TauCeti.weakJet_comp`: compatibility with linear maps.
* `TauCeti.forall_weakJet_eq_zero_iff`: over a field of characteristic zero, the first `n` jets of
  `φ` in the direction `y` vanish if and only if for every `ℓ ∈ L` the function
  `t ↦ ℓ (φ (a + t • y))` vanishes to order at least `n` at `0`.
-/

public section

open Filter Topology Module

namespace TauCeti

variable {𝕜 P W W' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [AddCommGroup W] [Module 𝕜 W] [AddCommGroup W'] [Module 𝕜 W']

variable [CompleteSpace 𝕜]

/-- The derivatives along a line of a product, tested on a functional: the computation behind
`Submodule.smul_mem_weakJetFamilies` and `TauCeti.weakJet_smul`. -/
private theorem apply_sum_smul_eq_iteratedDeriv {a : P} {f : P → 𝕜} (hf : AnalyticAt 𝕜 f a)
    {φ : P → W} {ℓ : Dual 𝕜 W} (hφ : AnalyticAt 𝕜 (fun x ↦ ℓ (φ x)) a) (y : P) {w : ℕ → W}
    (hw : ∀ i, ℓ (w i) = iteratedDeriv i (fun t : 𝕜 ↦ ℓ (φ (a + t • y))) 0) (n : ℕ) :
    ℓ (∑ i ∈ Finset.range (n + 1),
      (n.choose i * iteratedDeriv i (fun t : 𝕜 ↦ f (a + t • y)) 0) • w (n - i)) =
        iteratedDeriv n (fun t : 𝕜 ↦ ℓ (f (a + t • y) • φ (a + t • y))) 0 := by
  simp only [map_sum, map_smul, hw, smul_eq_mul]
  exact (iteratedDeriv_fun_mul (hf.comp_add_smul y).contDiffAt
    (hφ.comp_add_smul y).contDiffAt).symm

/-- The space of families `φ : P → W` that have **weak jets** at `a`, relative to a space `L` of
functionals on `W`: every `ℓ ∘ φ` with `ℓ ∈ L` is analytic at `a`, and for each direction `y` and
each `n` some vector `w` of `W` has `ℓ w` equal to the `n`-th derivative of `t ↦ ℓ (φ (a + t • y))`
at `0`, for all `ℓ ∈ L`. -/
def _root_.Submodule.weakJetFamilies (L : Submodule 𝕜 (Dual 𝕜 W)) (a : P) :
    Submodule 𝕜 (P → W) where
  carrier := {φ | (∀ ℓ ∈ L, AnalyticAt 𝕜 (fun x ↦ ℓ (φ x)) a) ∧ ∀ (y : P) (n : ℕ), ∃ w : W,
    ∀ ℓ ∈ L, ℓ w = iteratedDeriv n (fun t : 𝕜 ↦ ℓ (φ (a + t • y))) 0}
  zero_mem' := ⟨fun ℓ _ ↦ by simpa using analyticAt_const, fun y n ↦ ⟨0, fun ℓ _ ↦ by simp⟩⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, hφ'⟩ ⟨hψ, hψ'⟩
    refine ⟨fun ℓ hℓ ↦ by simpa using (hφ ℓ hℓ).fun_add (hψ ℓ hℓ), fun y n ↦ ?_⟩
    obtain ⟨v, hv⟩ := hφ' y n
    obtain ⟨w, hw⟩ := hψ' y n
    refine ⟨v + w, fun ℓ hℓ ↦ ?_⟩
    simp only [map_add, hv ℓ hℓ, hw ℓ hℓ, Pi.add_apply]
    exact (iteratedDeriv_fun_add ((hφ ℓ hℓ).comp_add_smul y).contDiffAt
      ((hψ ℓ hℓ).comp_add_smul y).contDiffAt).symm
  smul_mem' := by
    rintro c φ ⟨hφ, hφ'⟩
    refine ⟨fun ℓ hℓ ↦ by simpa using analyticAt_const.fun_mul (hφ ℓ hℓ), fun y n ↦ ?_⟩
    obtain ⟨w, hw⟩ := hφ' y n
    refine ⟨c • w, fun ℓ hℓ ↦ ?_⟩
    simp only [map_smul, hw ℓ hℓ, Pi.smul_apply, smul_eq_mul]
    exact (iteratedDeriv_const_mul_field c _).symm

variable {L : Submodule 𝕜 (Dual 𝕜 W)} {L' : Submodule 𝕜 (Dual 𝕜 W')} {a : P} {φ ψ : P → W}

theorem _root_.Submodule.mem_weakJetFamilies_iff : φ ∈ L.weakJetFamilies a ↔
    (∀ ℓ ∈ L, AnalyticAt 𝕜 (fun x ↦ ℓ (φ x)) a) ∧ ∀ (y : P) (n : ℕ), ∃ w : W,
      ∀ ℓ ∈ L, ℓ w = iteratedDeriv n (fun t : 𝕜 ↦ ℓ (φ (a + t • y))) 0 :=
  Iff.rfl

/-- A functional in `L` takes a family with weak jets to an analytic function. -/
theorem _root_.Submodule.analyticAt_of_mem_weakJetFamilies (hφ : φ ∈ L.weakJetFamilies a)
    {ℓ : Dual 𝕜 W} (hℓ : ℓ ∈ L) : AnalyticAt 𝕜 (fun x ↦ ℓ (φ x)) a :=
  hφ.1 ℓ hℓ

/-- Having weak jets at `a` depends only on the germ of the family at `a`. -/
theorem _root_.Submodule.mem_weakJetFamilies_congr (h : φ =ᶠ[𝓝 a] ψ) :
    φ ∈ L.weakJetFamilies a ↔ ψ ∈ L.weakJetFamilies a := by
  have hd (ℓ : Dual 𝕜 W) (y : P) (n : ℕ) : iteratedDeriv n (fun t : 𝕜 ↦ ℓ (φ (a + t • y))) 0 =
      iteratedDeriv n (fun t : 𝕜 ↦ ℓ (ψ (a + t • y))) 0 :=
    (h.fun_comp ℓ).iteratedDeriv_comp_add_smul_eq y n
  simp only [Submodule.mem_weakJetFamilies_iff, hd]
  exact and_congr_left' (forall₂_congr fun ℓ _ ↦ analyticAt_congr (h.fun_comp ℓ))

/-- A constant family has weak jets. -/
theorem _root_.Submodule.const_mem_weakJetFamilies (w : W) : (fun _ ↦ w) ∈ L.weakJetFamilies a :=
  ⟨fun _ _ ↦ analyticAt_const, fun _ n ↦ ⟨if n = 0 then w else 0, fun ℓ _ ↦ by
    split_ifs with hn <;> simp [iteratedDeriv_const, hn]⟩⟩

/-- The product of a family with weak jets at `a` and a scalar function analytic at `a` has weak
jets at `a`. The jets are given by the Leibniz rule `TauCeti.weakJet_smul`. -/
theorem _root_.Submodule.smul_mem_weakJetFamilies {f : P → 𝕜} (hf : AnalyticAt 𝕜 f a)
    (hφ : φ ∈ L.weakJetFamilies a) : (fun x ↦ f x • φ x) ∈ L.weakJetFamilies a := by
  refine ⟨fun ℓ hℓ ↦ by simpa using hf.fun_mul (hφ.1 ℓ hℓ), fun y n ↦ ?_⟩
  choose w hw using hφ.2 y
  exact ⟨_, fun ℓ hℓ ↦ apply_sum_smul_eq_iteratedDeriv hf (hφ.1 ℓ hℓ) y (fun i ↦ hw i ℓ hℓ) n⟩

/-- A linear map along which the functionals in `L'` pull back to functionals in `L` takes families
with weak jets to families with weak jets. -/
theorem _root_.Submodule.comp_mem_weakJetFamilies {T : W →ₗ[𝕜] W'} (hT : ∀ ℓ ∈ L', ℓ ∘ₗ T ∈ L)
    (hφ : φ ∈ L.weakJetFamilies a) : (fun x ↦ T (φ x)) ∈ L'.weakJetFamilies a :=
  ⟨fun ℓ hℓ ↦ hφ.1 _ (hT ℓ hℓ), fun y n ↦
    let ⟨w, hw⟩ := hφ.2 y n
    ⟨T w, fun ℓ hℓ ↦ hw _ (hT ℓ hℓ)⟩⟩

open Submodule (const_mem_weakJetFamilies smul_mem_weakJetFamilies comp_mem_weakJetFamilies)

/-- The **`n`-th jet** at `a` in the direction `y` of a family with weak jets, for a separating
space `L` of functionals: the vector on which each `ℓ ∈ L` takes the value of the `n`-th derivative
of `t ↦ ℓ (φ (a + t • y))` at `0`. -/
noncomputable def weakJet (hL : L.dualCoannihilator = ⊥) (a y : P) (n : ℕ) :
    L.weakJetFamilies a →ₗ[𝕜] W where
  toFun φ := (φ.property.2 y n).choose
  map_add' φ ψ := Submodule.eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot hL fun ℓ hℓ ↦ by
    rw [map_add, (φ.property.2 y n).choose_spec ℓ hℓ, (ψ.property.2 y n).choose_spec ℓ hℓ,
      ((φ + ψ).property.2 y n).choose_spec ℓ hℓ]
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
    exact iteratedDeriv_fun_add ((φ.property.1 ℓ hℓ).comp_add_smul y).contDiffAt
      ((ψ.property.1 ℓ hℓ).comp_add_smul y).contDiffAt
  map_smul' c φ := Submodule.eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot hL fun ℓ hℓ ↦ by
    rw [map_smul, (φ.property.2 y n).choose_spec ℓ hℓ, ((c • φ).property.2 y n).choose_spec ℓ hℓ]
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    exact iteratedDeriv_const_mul_field c _

/-- The functionals in `L` take the jet to the derivatives along the line. -/
theorem apply_weakJet (hL : L.dualCoannihilator = ⊥) (y : P) (n : ℕ) (φ : L.weakJetFamilies a)
    {ℓ : Dual 𝕜 W} (hℓ : ℓ ∈ L) : ℓ (weakJet hL a y n φ) =
      iteratedDeriv n (fun t : 𝕜 ↦ ℓ ((φ : P → W) (a + t • y))) 0 :=
  (φ.property.2 y n).choose_spec ℓ hℓ

/-- The values of the functionals in `L` characterize the jet. -/
theorem weakJet_eq_iff (hL : L.dualCoannihilator = ⊥) (y : P) (n : ℕ) (φ : L.weakJetFamilies a)
    {w : W} : weakJet hL a y n φ = w ↔ ∀ ℓ ∈ L, ℓ w =
      iteratedDeriv n (fun t : 𝕜 ↦ ℓ ((φ : P → W) (a + t • y))) 0 := by
  refine ⟨?_, fun h ↦ Submodule.eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot hL fun ℓ hℓ ↦ ?_⟩
  · rintro rfl ℓ hℓ
    exact apply_weakJet hL y n φ hℓ
  · rw [apply_weakJet hL y n φ hℓ, h ℓ hℓ]

/-- The jet of order zero is the value at `a`. -/
@[simp]
theorem weakJet_zero (hL : L.dualCoannihilator = ⊥) (y : P) (φ : L.weakJetFamilies a) :
    weakJet hL a y 0 φ = (φ : P → W) a :=
  (weakJet_eq_iff hL y 0 φ).2 fun ℓ _ ↦ by simp

/-- The jets depend only on the germ of the family at `a`. -/
theorem weakJet_congr (hL : L.dualCoannihilator = ⊥) (y : P) (n : ℕ) {φ ψ : L.weakJetFamilies a}
    (h : (φ : P → W) =ᶠ[𝓝 a] ψ) : weakJet hL a y n φ = weakJet hL a y n ψ :=
  (weakJet_eq_iff hL y n φ).2 fun ℓ hℓ ↦
    (apply_weakJet hL y n ψ hℓ).trans ((h.symm.fun_comp ℓ).iteratedDeriv_comp_add_smul_eq y n)

/-- The jets of positive order of a constant family are zero. -/
@[simp]
theorem weakJet_const (hL : L.dualCoannihilator = ⊥) (y : P) (n : ℕ) (w : W) :
    weakJet hL a y n ⟨fun _ ↦ w, const_mem_weakJetFamilies w⟩ = if n = 0 then w else 0 :=
  (weakJet_eq_iff hL y n _).2 fun ℓ _ ↦ by split_ifs with hn <;> simp [iteratedDeriv_const, hn]

/-- **Leibniz rule** for the jets of the product of a family with weak jets and a scalar analytic
function. -/
theorem weakJet_smul (hL : L.dualCoannihilator = ⊥) (y : P) (n : ℕ) {f : P → 𝕜}
    (hf : AnalyticAt 𝕜 f a) (φ : L.weakJetFamilies a) :
    weakJet hL a y n ⟨_, smul_mem_weakJetFamilies hf φ.property⟩ =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i * iteratedDeriv i (fun t : 𝕜 ↦ f (a + t • y)) 0) • weakJet hL a y (n - i) φ :=
  (weakJet_eq_iff hL y n _).2 fun _ hℓ ↦ apply_sum_smul_eq_iteratedDeriv hf
    (Submodule.analyticAt_of_mem_weakJetFamilies φ.property hℓ) y
    (fun i ↦ apply_weakJet hL y i φ hℓ) n

/-- Jets commute with the linear maps of `Submodule.comp_mem_weakJetFamilies`. -/
theorem weakJet_comp (hL : L.dualCoannihilator = ⊥) (hL' : L'.dualCoannihilator = ⊥) (y : P)
    (n : ℕ) {T : W →ₗ[𝕜] W'} (hT : ∀ ℓ ∈ L', ℓ ∘ₗ T ∈ L) (φ : L.weakJetFamilies a) :
    weakJet hL' a y n ⟨_, comp_mem_weakJetFamilies hT φ.property⟩ = T (weakJet hL a y n φ) :=
  (weakJet_eq_iff hL' y n _).2 fun ℓ hℓ ↦ apply_weakJet hL y n φ (hT ℓ hℓ)

/-- Over a field of characteristic zero, the jets of `φ` at `a` of order less than `n` in the
direction `y` vanish if and only if for every `ℓ ∈ L` the function `t ↦ ℓ (φ (a + t • y))` vanishes
to order at least `n` at `0`. -/
theorem forall_weakJet_eq_zero_iff [CharZero 𝕜] (hL : L.dualCoannihilator = ⊥)
    (y : P) (n : ℕ) (φ : L.weakJetFamilies a) :
    (∀ i < n, weakJet hL a y i φ = 0) ↔
      ∀ ℓ ∈ L, (n : ℕ∞) ≤ analyticOrderAt (fun t : 𝕜 ↦ ℓ ((φ : P → W) (a + t • y))) 0 := by
  simp_rw [weakJet_eq_iff, map_zero]
  constructor
  · intro h ℓ hℓ
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((φ.property.1 ℓ hℓ).comp_add_smul y)]
    exact fun i hi ↦ (h i hi ℓ hℓ).symm
  · intro h i hi ℓ hℓ
    exact ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      ((φ.property.1 ℓ hℓ).comp_add_smul y)).1 (h ℓ hℓ) i hi).symm

end TauCeti
