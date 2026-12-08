/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Equivariant maps from orbit representatives

An equivariant map of group sets is determined by its values at one representative of each
orbit. These values may be prescribed independently, provided each value is fixed by the
stabilizer of its representative. `MulActionHom.equivPiFixedPoints` bundles this classification.
Its inverse sends `g • c i` to `g • v i`, so the construction also records its dependence on the
chosen representatives.

This description applies, for example, to equivariant functions on cusps with values in a
coefficient module: the possible values at a cusp are precisely its stabilizer invariants.
-/

public section

open MulAction

namespace MulActionHom

variable {G X Y ι : Type*} [Group G] [MulAction G X] [MulAction G Y]
  (c : ι → X)

/-- Evaluation of an equivariant map at orbit representatives takes values in the fixed points
of the respective stabilizers. -/
def evalFixedPoints (f : X →[G] Y) (i : ι) : fixedPoints (stabilizer G (c i)) Y :=
  ⟨f (c i), fun g ↦ by
    rw [Subgroup.smul_def, ← map_smul, mem_stabilizer_iff.mp g.property]⟩

@[simp]
theorem coe_evalFixedPoints (f : X →[G] Y) (i : ι) :
    (evalFixedPoints c f i : Y) = f (c i) :=
  (rfl)

/-- Evaluation on a family meeting every orbit determines an equivariant map. -/
theorem evalFixedPoints_injective (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x) :
    Function.Injective (evalFixedPoints (G := G) (Y := Y) c) := by
  intro f f' h
  ext x
  obtain ⟨g, i, rfl⟩ := hcover x
  rw [map_smul, map_smul]
  exact congrArg (g • ·) (congrArg Subtype.val (congrFun h i))

/-- Stabilizer-fixed values give the same transported value whenever two translates of the
representatives coincide. -/
private theorem smul_eq_of_smul_representative_eq
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (v : ∀ i, fixedPoints (stabilizer G (c i)) Y)
    {g h : G} {i j : ι} (heq : g • c i = h • c j) :
    g • (v i : Y) = h • (v j : Y) := by
  have hci : (h⁻¹ * g) • c i = c j := by simp [mul_smul, heq]
  obtain rfl := hsep _ _ _ hci
  have hfix := (v i).property ⟨h⁻¹ * g, mem_stabilizer_iff.mpr hci⟩
  exact inv_smul_eq_iff.mp (by simpa [Subgroup.smul_def, mul_smul] using hfix)

/-- Prescribing stabilizer-fixed values at pairwise distinct orbit representatives extends to
an equivariant map when those representatives meet every orbit. -/
theorem evalFixedPoints_surjective
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j) :
    Function.Surjective (evalFixedPoints (G := G) (Y := Y) c) := by
  intro v
  choose a j ha using hcover
  have hval {g : G} {i : ι} {x : X} (hx : g • c i = x) :
      a x • (v (j x) : Y) = g • (v i : Y) :=
    smul_eq_of_smul_representative_eq c hsep v ((ha x).trans hx.symm)
  refine ⟨⟨fun x ↦ a x • (v (j x) : Y), fun g x ↦ ?_⟩, ?_⟩
  · exact (hval (by rw [mul_smul, ha])).trans (mul_smul g (a x) _)
  · funext i
    apply Subtype.ext
    exact (hval (one_smul G (c i))).trans (one_smul G (v i : Y))

/-- Equivariant maps are classified by stabilizer-fixed values at one representative of each
orbit. No finiteness hypothesis on the groups or their orbit spaces is needed. -/
noncomputable def equivPiFixedPoints
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j) :
    (X →[G] Y) ≃ ∀ i, fixedPoints (stabilizer G (c i)) Y :=
  Equiv.ofBijective (evalFixedPoints c)
    ⟨evalFixedPoints_injective c hcover, evalFixedPoints_surjective c hcover hsep⟩

@[simp]
theorem equivPiFixedPoints_apply
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (f : X →[G] Y) (i : ι) :
    ((equivPiFixedPoints c hcover hsep f) i : Y) = f (c i) :=
  (rfl)

/-- The extension of a family of fixed vectors takes the prescribed value at each representative. -/
@[simp]
theorem equivPiFixedPoints_symm_apply
    (hcover : ∀ x : X, ∃ (g : G) (i : ι), g • c i = x)
    (hsep : ∀ (g : G) (i j : ι), g • c i = c j → i = j)
    (v : ∀ i, fixedPoints (stabilizer G (c i)) Y) (i : ι) :
    (equivPiFixedPoints c hcover hsep).symm v (c i) = v i :=
  congrArg Subtype.val (congrFun ((equivPiFixedPoints c hcover hsep).apply_symm_apply v) i)

end MulActionHom
