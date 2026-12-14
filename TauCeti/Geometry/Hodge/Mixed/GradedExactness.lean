/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Geometry.Hodge.Mixed.Strictness

/-!
# Exactness of the weight-graded pieces

For morphisms of mixed Hodge structures, an exact pair of rational maps stays exact on every
weight step and every rational weight-graded piece. Strictness of the first map gives exactness
on the upper step. Strictness of the second map on the lower step lets us change a representative
by a vector of lower weight so that it lies in the kernel.

## References

Deligne, *Théorie de Hodge II*, §2.3.5; Peters–Steenbrink, *Mixed Hodge Structures*, §3.1.
-/

public section

namespace TauCeti.Hodge.MixedHodgeStructure.Hom

universe u v w u' v' w' u'' v'' w''

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {source : MixedHodgeStructure hℚ hℂ} {target : MixedHodgeStructure h'ℚ h'ℂ}

/-- An injective morphism induces an injection on each rational weight-graded piece. -/
theorem gradedMap_injective (f : Hom source target) (hf : Function.Injective f.toRatLinearMap)
    (k : ℤ) : Function.Injective (f.gradedMap k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    rw [gradedMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    intro hx
    have hmem : f.toRatLinearMap x ∈ (source.WQ (k - 1)).map f.toRatLinearMap := by
      rw [← f.range_inf_WQ_eq_map_WQ]
      exact ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy, he⟩ := hmem
    change (x : Vℚ) ∈ source.WQ (k - 1)
    rwa [← hf he]

/-- A surjective morphism induces a surjection on each rational weight-graded piece. -/
theorem gradedMap_surjective (f : Hom source target) (hf : Function.Surjective f.toRatLinearMap)
    (k : ℤ) : Function.Surjective (f.gradedMap k) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
    have hmem : (y : V'ℚ) ∈ (source.WQ k).map f.toRatLinearMap := by
      rw [← f.range_inf_WQ_eq_map_WQ]
      exact ⟨hf y, y.property⟩
    obtain ⟨x, hx, he⟩ := hmem
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
    rw [gradedMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext he)

variable {V''ℤ : Type u''} {V''ℚ : Type v''} {V''ℂ : Type w''}
variable [AddCommGroup V''ℤ] [AddCommGroup V''ℚ] [Module ℚ V''ℚ]
variable [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
variable {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}
variable {h''ℚ : IsBaseChange ℚ ι''ℚ} {h''ℂ : IsBaseChange ℂ ι''ℂ}
variable {third : MixedHodgeStructure h''ℚ h''ℂ}

/-- An exact pair of rational maps restricts to an exact pair on each weight step. -/
theorem exact_restrict_WQ (f : Hom source target) (g : Hom target third)
    (h : Function.Exact f.toRatLinearMap g.toRatLinearMap) (k : ℤ) :
    Function.Exact (f.toRatLinearMap.restrict (f.map_mem_WQ k))
      (g.toRatLinearMap.restrict (g.map_mem_WQ k)) := by
  intro y
  constructor
  · intro hy
    have hmem : (y : V'ℚ) ∈ (source.WQ k).map f.toRatLinearMap := by
      rw [← f.range_inf_WQ_eq_map_WQ]
      exact ⟨(h y).mp (congrArg Subtype.val hy), y.property⟩
    obtain ⟨x, hx, he⟩ := hmem
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero x)

/-- An exact pair of rational maps induces an exact pair on each weight-graded piece. -/
theorem exact_gradedMap (f : Hom source target) (g : Hom target third)
    (h : Function.Exact f.toRatLinearMap g.toRatLinearMap) (k : ℤ) :
    Function.Exact (f.gradedMap k) (g.gradedMap k) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y =>
    constructor
    · rw [gradedMap_mk, Submodule.Quotient.mk_eq_zero]
      intro hy
      have hmem : g.toRatLinearMap y ∈ (target.WQ (k - 1)).map g.toRatLinearMap := by
        rw [← g.range_inf_WQ_eq_map_WQ]
        exact ⟨⟨y, rfl⟩, hy⟩
      obtain ⟨z, hz, he⟩ := hmem
      let z' : target.WQ k := ⟨z, target.WQ_monotone (by omega : k - 1 ≤ k) hz⟩
      obtain ⟨x, hx⟩ := (f.exact_restrict_WQ g h k (y - z')).mp (by
        apply Subtype.ext
        change g.toRatLinearMap ((y : V'ℚ) - z) = 0
        rw [map_sub, he, sub_self])
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [gradedMap_mk]
      change Submodule.Quotient.mk (f.toRatLinearMap.restrict (f.map_mem_WQ k) x) =
        (Submodule.Quotient.mk y : weightGradedRat target.WQ k)
      rw [hx, Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero _).mpr
        (show z' ∈ (target.WQ (k - 1)).submoduleOf (target.WQ k) from hz), sub_zero]
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        rw [gradedMap_mk, gradedMap_mk, Submodule.Quotient.mk_eq_zero]
        change g.toRatLinearMap (f.toRatLinearMap x) ∈ third.WQ (k - 1)
        rw [h.apply_apply_eq_zero]
        exact Submodule.zero_mem _

end TauCeti.Hodge.MixedHodgeStructure.Hom
