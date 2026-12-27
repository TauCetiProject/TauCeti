/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Module.ZMod.Injective

/-!
# An acyclic complex of injectives over ℤ/4

The complex `CochainComplex.periodicZModFour` has the regular module in every integer
degree and differential multiplication by two. Its terms are injective, but the
complex is acyclic and fails to be K-injective, as recorded in
`periodicZModFour_acyclic` and `periodicZModFour_not_isKInjective`.

## References

* J. Lurie, *Higher Algebra*, §1.3.5, for the injective model on unbounded complexes.
* Mathlib, `CochainComplex.IsKInjective.homotopyZero`, for the null-homotopy criterion.
* Tau Ceti, `Module.Injective.zmod_self` and `Homotopy.comm_apply_of_rel`.
-/

public section

open CategoryTheory

namespace CochainComplex

-- The terms must reduce to ZMod 4 to use multiplication and numerals in the API.
/-- The cochain complex over ℤ/4 with the regular module in every degree and
multiplication by two as each successive differential. -/
abbrev periodicZModFour : CochainComplex (ModuleCat (ZMod 4)) ℤ :=
  of (fun _ => ModuleCat.of (ZMod 4) (ZMod 4))
    (fun _ => ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))) fun _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hh : (2 : ZMod 4) * 2 = 0 := by decide
      simp [← mul_assoc, hh]

/-- Every term is the regular module over ℤ/4. -/
theorem periodicZModFour_X (n : ℤ) :
    periodicZModFour.X n = ModuleCat.of (ZMod 4) (ZMod 4) := (rfl)

/-- The differential to the next degree is multiplication by two. -/
theorem periodicZModFour_d (n : ℤ) :
    periodicZModFour.d n (n + 1) =
      ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) := by
  simp only [of_d]

/-- The differential vanishes away from successive degrees. -/
theorem periodicZModFour_d_ne {i j : ℤ} (h : i + 1 ≠ j) : periodicZModFour.d i j = 0 :=
  periodicZModFour.shape i j (fun e ↦ h e)

/-- Each term is injective over ℤ/4. -/
instance (n : ℤ) : Injective (periodicZModFour.X n) := by
  rw [periodicZModFour_X]
  exact Module.injective_object_of_injective_module _ _

/-- The image and kernel of multiplication by two both consist of zero and two. -/
theorem periodicZModFour_acyclic : periodicZModFour.Acyclic := by
  rw [HomologicalComplex.acyclic_iff]
  intro n
  have hp := ComplexShape.up_mk (n - 1) n (sub_add_cancel n 1)
  have hn := ComplexShape.up_mk n (n + 1) rfl
  rw [periodicZModFour.exactAt_iff' (n - 1) n (n + 1)
    (ComplexShape.prev_eq' _ hp) (ComplexShape.next_eq' _ hn),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change ZMod 4 at x
  have h : (2 : ZMod 4) * x = 0 := by
    change periodicZModFour.d n (n + 1) x = 0 at hx
    rw [periodicZModFour_d] at hx
    exact hx
  have exact₂ : ∀ a : ZMod 4, 2 * a = 0 → ∃ b, 2 * b = a := by decide
  obtain ⟨y, hy⟩ := exact₂ x h
  refine ⟨y, ?_⟩
  have hd : periodicZModFour.d (n - 1) n =
      ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) := by
    convert periodicZModFour_d (n - 1) using 2
    omega
  change periodicZModFour.d (n - 1) n y = x
  rw [hd]
  exact hy

/-- The acyclic complex of injectives over ℤ/4 with differential two fails to be K-injective. -/
theorem periodicZModFour_not_isKInjective : ¬periodicZModFour.IsKInjective := by
  intro h
  let H := IsKInjective.homotopyZero (𝟙 periodicZModFour) periodicZModFour_acyclic
  have eq := H.comm_apply_of_rel (ComplexShape.up_mk (0 : ℤ) 1 rfl)
    (ComplexShape.up_mk (-1 : ℤ) 0 rfl) 1
  have he : (1 : ZMod 4) = 2 * H.hom 1 0 1 + 2 * H.hom 0 (-1) 1 := by
    rw [show periodicZModFour.d 0 1 = _ from periodicZModFour_d 0,
      show periodicZModFour.d (-1) 0 = _ from periodicZModFour_d (-1)] at eq
    change (1 : ZMod 4) = (H.hom 1 0).hom (2 * 1) + 2 * (H.hom 0 (-1)).hom 1 + 0 at eq
    rw [add_zero, two_mul, map_add, ← two_mul] at eq
    exact eq
  have odd : ∀ a b : ZMod 4, 1 ≠ 2 * a + 2 * b := by decide
  exact odd _ _ he

end CochainComplex
