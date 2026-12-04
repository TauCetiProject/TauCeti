/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator

/-!
# Checks for the normalised idempotents of a Hecke algebra

Checks for `TauCeti.HeckeAlgebra.normalizedIndicator`, the function `e_U = μ(U)⁻¹ 1_U` of a
compact open subgroup `U` of invertible volume.

* For any such `U`, `e_U` takes the value `μ(U)⁻¹` on `U`, vanishes off `U`, and is idempotent.
* On `C₂ = {1, s}` with counting volume and coefficients in which `2` is a unit (such as `ℤ[1/2]`),
  `C₂` has volume `2` and `e_{C₂} = (1/2)(δ₁ + δ_s)` has constant value `1/2`.
* On `C₂` with counting volume the compact open singleton `{s}` has volume `1`, but
  `δ_s * δ_s = δ₁ ≠ δ_s`: normalised idempotents are attached to subgroups, not to arbitrary
  compact open sets of volume `1`.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.Examples.HeckeIdempotent

open HeckeAlgebra

/-! ### 1. The normalised function of a compact open subgroup -/

section General

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (μ : HaarMeasureWithValues A G) (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
  (h : IsUnit (μ (U.toCompactOpens hU)))

/-- `e_U` takes the inverse volume `μ(U)⁻¹` on `U`. -/
example {x : G} (hx : x ∈ U) :
    (normalizedIndicator μ U hU h).toCompactlySupported.val x = ↑h.unit⁻¹ := by
  simp [hx]

/-- `e_U` vanishes off `U`. -/
example {x : G} (hx : x ∉ U) : (normalizedIndicator μ U hU h).toCompactlySupported.val x = 0 := by
  simp [hx]

/-- `e_U * e_U = e_U`. -/
example : normalizedIndicator μ U hU h * normalizedIndicator μ U hU h =
    normalizedIndicator μ U hU h :=
  isIdempotentElem_normalizedIndicator h

end General

/-! ### 2. The group of order two with counting volume -/

section C2

variable {A : Type*} [CommSemiring A] (μ : HaarMeasureWithValues A (Multiplicative (ZMod 2)))

/-- The compact open singleton `{x}` of `C₂`. -/
abbrev pt (x : Multiplicative (ZMod 2)) : CompactOpens (Multiplicative (ZMod 2)) :=
  ⟨⟨{x}, isCompact_singleton⟩, isOpen_discrete _⟩

/-- The nonidentity element `s` of `C₂`. -/
abbrev s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- Every point of `C₂` has the volume of the identity. -/
theorem apply_pt (x : Multiplicative (ZMod 2)) : μ (pt x) = μ (pt 1) := by
  rw [← μ.apply_smul x (pt 1)]
  congr 1
  ext y
  simp [CompactOpens.coe_smul, Set.smul_set_singleton]

/-- With counting volume, `C₂` has volume `2`. -/
theorem apply_top (h1 : μ (pt 1) = 1) :
    μ ((⊤ : OpenSubgroup (Multiplicative (ZMod 2))).toCompactOpens isCompact_univ) = 2 := by
  have htop : (⊤ : OpenSubgroup (Multiplicative (ZMod 2))).toCompactOpens isCompact_univ =
      pt 1 ⊔ pt s := by
    ext y
    fin_cases y <;> simp +decide [s]
  rw [htop, μ.apply_sup (Set.disjoint_singleton.2 (by decide)), apply_pt μ s, h1,
    one_add_one_eq_two]

/-- With counting volume and `2` a unit, `e_{C₂}` has constant value `1/2`. -/
example (h1 : μ (pt 1) = 1)
    (h : IsUnit (μ ((⊤ : OpenSubgroup (Multiplicative (ZMod 2))).toCompactOpens isCompact_univ)))
    (x : Multiplicative (ZMod 2)) :
    2 * (normalizedIndicator μ ⊤ isCompact_univ h).toCompactlySupported.val x = 1 := by
  rw [normalizedIndicator_apply,
    Set.indicator_of_mem (by simp : x ∈ ((⊤ : OpenSubgroup (Multiplicative (ZMod 2))) : Set _)),
    ← apply_top μ h1]
  exact h.mul_val_inv

/-- The point mass `δ_x` at `x ∈ C₂`. -/
noncomputable def δ (x : Multiplicative (ZMod 2)) : HeckeAlgebra μ :=
  ofCompactlySupported
    ⟨compactOpenIndicator (pt x) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩

/-- The point mass `δ_x` takes the value `1` at `x` and vanishes elsewhere. -/
theorem δ_apply (x y : Multiplicative (ZMod 2)) :
    (δ μ x).toCompactlySupported.val y = if y = x then 1 else 0 := by
  simp [δ, Set.indicator_apply]

/-- With counting volume the singleton `{s}` has volume `1`, yet `δ_s * δ_s = δ₁`, which differs
from `δ_s` over a nontrivial ring. -/
example [Nontrivial A] (h1 : μ (pt 1) = 1) :
    μ (pt s) = 1 ∧ δ μ s * δ μ s = δ μ 1 ∧ δ μ s * δ μ s ≠ δ μ s := by
  have hsq : δ μ s * δ μ s = δ μ 1 := by
    refine toCompactlySupported_injective μ (Subtype.ext (LocallyConstant.ext fun x ↦ ?_))
    rw [toCompactlySupported_mul]
    simp only [HaarMeasureWithValues.convolution_apply_of_discrete, δ_apply, h1, one_smul]
    rw [Fintype.sum_eq_add 1 s (by decide) fun y hy ↦ by
      fin_cases y
      exacts [(hy.1 rfl).elim, (hy.2 rfl).elim]]
    fin_cases x <;> simp +decide
  refine ⟨(apply_pt μ s).trans h1, hsq, fun h ↦ ?_⟩
  have := congrArg (fun f : HeckeAlgebra μ ↦
    (f.toCompactlySupported.val : LocallyConstant (Multiplicative (ZMod 2)) A) 1) h
  simp +decide [hsq, δ_apply] at this

end C2

end TauCeti.Examples.HeckeIdempotent
