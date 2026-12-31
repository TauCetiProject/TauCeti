/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.AlgebraicGeometry.Chow.Degree
public import TauCeti.AlgebraicGeometry.Chow.ProperPushforward

/-!
# The total Chow group

The *total Chow group* `CH_*(X) = ⨁_k CH_k(X)` of a locally Noetherian scheme collects the Chow
groups of all dimensions, so that operations which lower the dimension, such as the first Chern
classes of line bundles, become endomorphisms of one group. This file extends proper pushforward and
the degree of zero-cycles to it, the degree by zero on the summands of nonzero dimension. For a
commutative ring `R`, for instance `R = ℝ`, the degree extends `R`-linearly to `R ⊗ CH_*(X)`.

## Main declarations

* `Chow.TotalChowGroup`: the group `CH_*(X)`.
* `Chow.TotalChowGroup.properPushforward`, `Chow.TotalChowGroup.degree`: proper pushforward and the
  degree, with `Chow.TotalChowGroup.degree_properPushforward`.
* `Chow.TotalChowGroup.degreeBaseChange`: the degree with coefficients in `R`, invariant under
  proper pushforward by `Chow.TotalChowGroup.degreeBaseChange_baseChange_properPushforward`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Theorem 1.4.
-/

public section

open AlgebraicGeometry DirectSum CategoryTheory TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.Chow

/-- The **total Chow group** `CH_*(X) = ⨁_k CH_k(X)`. -/
abbrev TotalChowGroup (X : Scheme.{u}) [IsLocallyNoetherian X] : Type u :=
  ⨁ k : ℤ, ChowGroup X k

/-- `Chow.ChowGroup.congr` does not change the class in the total Chow group. -/
@[simp]
theorem ChowGroup.of_congr {X : Scheme.{u}} [IsLocallyNoetherian X] {k k' : ℤ} (h : k = k')
    (α : ChowGroup X k) : of (ChowGroup X) k' (ChowGroup.congr h α) = of (ChowGroup X) k α := by
  subst h
  rw [ChowGroup.congr_refl, AddEquiv.refl_apply]

namespace TotalChowGroup

/-- Two linear maps out of the total Chow group agree if they agree on each `CH_{k+1}(X)`. This is
the form suited to operations `CH_{k+1}(X) → CH_k(X)`. -/
theorem linearMap_ext_add_one {X : Scheme.{u}} [IsLocallyNoetherian X] {M : Type*} [AddCommGroup M]
    {φ ψ : TotalChowGroup X →ₗ[ℤ] M}
    (h : ∀ k (α : ChowGroup X (k + 1)), φ (of _ (k + 1) α) = ψ (of _ (k + 1) α)) : φ = ψ := by
  refine linearMap_ext ℤ fun k ↦ LinearMap.ext fun α ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
  exact h k α

section Pushforward

variable (κ : Type u) [Field κ] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))] [Z.Over (Spec (.of κ))]
  [LocallyOfFiniteType (X ↘ Spec (.of κ))] [LocallyOfFiniteType (Y ↘ Spec (.of κ))]
  [LocallyOfFiniteType (Z ↘ Spec (.of κ))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]

/-- **Proper pushforward** `f_* : CH_*(X) → CH_*(Y)` on total Chow groups. -/
noncomputable def properPushforward (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f] :
    TotalChowGroup X →ₗ[ℤ] TotalChowGroup Y :=
  lmap fun _ ↦ (ChowGroup.properPushforward κ f).toIntLinearMap

/-- On `CH_k(X)`, proper pushforward is `Chow.ChowGroup.properPushforward`. -/
@[simp]
theorem properPushforward_of (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f] (k : ℤ)
    (α : ChowGroup X k) :
    properPushforward κ f (of (ChowGroup X) k α) =
      of (ChowGroup Y) k (ChowGroup.properPushforward κ f α) :=
  lmap_of _ _ _

/-- Proper pushforward along the identity is the identity. -/
@[simp]
theorem properPushforward_id : properPushforward κ (𝟙 X) = LinearMap.id := by
  refine linearMap_ext ℤ fun k ↦ LinearMap.ext fun α ↦ ?_
  simp [lof_eq_of]

/-- Proper pushforward is functorial: `(g ∘ f)_* = g_* f_*`. -/
theorem properPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of κ))]
    [g.IsOver (Spec (.of κ))] [IsProper f] [IsProper g] :
    properPushforward κ (f ≫ g) = properPushforward κ g ∘ₗ properPushforward κ f := by
  refine linearMap_ext ℤ fun k ↦ LinearMap.ext fun α ↦ ?_
  simp [lof_eq_of, ChowGroup.properPushforward_comp]

end Pushforward

section Degree

variable (κ : Type u) [Field κ] {X Y : Scheme.{u}} [X.Over (Spec (.of κ))]
  [Y.Over (Spec (.of κ))] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

variable (X) in
/-- The **degree** `CH_*(X) → ℤ` on the total Chow group of a proper scheme over a field: the degree
of the component of dimension zero. -/
noncomputable def degree [IsProper (X ↘ Spec (.of κ))] : TotalChowGroup X →ₗ[ℤ] ℤ :=
  (ChowGroup.degree κ X).toIntLinearMap ∘ₗ component ℤ ℤ (ChowGroup X) 0

/-- The degree is the degree of the component of dimension zero. -/
theorem degree_apply [IsProper (X ↘ Spec (.of κ))] (α : TotalChowGroup X) :
    degree κ X α = ChowGroup.degree κ X (α 0) :=
  (rfl) -- the component of dimension zero is evaluation at `0`

/-- On zero-cycles, the degree is `Chow.ChowGroup.degree`. -/
@[simp]
theorem degree_of_zero [IsProper (X ↘ Spec (.of κ))] (α : ChowGroup X 0) :
    degree κ X (of (ChowGroup X) 0 α) = ChowGroup.degree κ X α := by
  rw [degree_apply, of_eq_same]

/-- The degree vanishes on `CH_k(X)` for `k ≠ 0`. -/
theorem degree_of_of_ne [IsProper (X ↘ Spec (.of κ))] {k : ℤ} (hk : k ≠ 0) (α : ChowGroup X k) :
    degree κ X (of (ChowGroup X) k α) = 0 := by
  rw [degree_apply, of_eq_of_ne _ _ _ hk.symm, map_zero]

/-- Proper pushforward preserves the degree. -/
@[simp]
theorem degree_properPushforward [IsProper (X ↘ Spec (.of κ))] [IsProper (Y ↘ Spec (.of κ))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f] (α : TotalChowGroup X) :
    degree κ Y (properPushforward κ f α) = degree κ X α := by
  suffices h : degree κ Y ∘ₗ properPushforward κ f = degree κ X from LinearMap.congr_fun h α
  refine linearMap_ext ℤ fun k ↦ LinearMap.ext fun α ↦ ?_
  simp only [LinearMap.comp_apply, lof_eq_of, properPushforward_of]
  obtain rfl | hk := eq_or_ne k 0
  · rw [degree_of_zero, degree_of_zero, ChowGroup.degree_properPushforward]
  · rw [degree_of_of_ne κ hk, degree_of_of_ne κ hk]

end Degree

section DegreeBaseChange

variable (κ : Type u) [Field κ] (X : Scheme.{u}) [IsLocallyNoetherian X] [X.Over (Spec (.of κ))]
  [IsProper (X ↘ Spec (.of κ))] (R : Type*) [CommRing R]

/-- The `R`-linear extension `R ⊗ CH_*(X) → R` of the degree of zero-cycles. -/
noncomputable def degreeBaseChange : R ⊗[ℤ] TotalChowGroup X →ₗ[R] R :=
  ((Algebra.linearMap ℤ R) ∘ₗ degree κ X).liftBaseChange R

/-- The degree with coefficients in `R` at a pure tensor. -/
@[simp]
theorem degreeBaseChange_tmul (t : R) (α : TotalChowGroup X) :
    degreeBaseChange κ X R (t ⊗ₜ α) = t * (degree κ X α : R) := by
  simp [degreeBaseChange]

variable {X} in
/-- Proper pushforward preserves the degree with coefficients in `R`. -/
@[simp]
theorem degreeBaseChange_baseChange_properPushforward {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [Y.Over (Spec (.of κ))] [IsProper (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [f.IsOver (Spec (.of κ))]
    [IsProper f] (α : R ⊗[ℤ] TotalChowGroup X) :
    degreeBaseChange κ Y R ((properPushforward κ f).baseChange R α) =
      degreeBaseChange κ X R α := by
  induction α with
  | add α β hα hβ => simp only [map_add, hα, hβ]
  | tmul t α => simp

end DegreeBaseChange

end TotalChowGroup

end TauCeti.AlgebraicGeometry.Chow
