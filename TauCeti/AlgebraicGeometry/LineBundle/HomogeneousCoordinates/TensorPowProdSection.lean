/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Products of sections in tensor powers

The product `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections of a sheaf of modules `L` is a
section of the tensor power `Lᵐ` (`Scheme.Modules.tensorPowProdSection`); for a constant family it
is the tensor power of the section (`Scheme.Modules.tensorPowSection`). If `v` is a vector of
homogeneous coordinates of a point for sections `s i`, the products `∏ a, v (e a)` are homogeneous
coordinates of the point for the products of the sections `s (e a)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorPowProdSection`: the product
  `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections, a section of the tensor power.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.tensorPowProdSection`: the products
  `∏ a, v (e a)` of homogeneous coordinates are homogeneous coordinates for the products of the
  sections.

## References

* Adapted from the monomials of `src/Lib/General/Geometry/SerreTheorem.lean` and the lifts of
  translations to tensor powers in `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- The product `e 0 ⊗ (e 1 ⊗ (⋯ ⊗ 1))` of a family of `m` sections of `L` over `U`, a section of
the tensor power `Lᵐ` (nested to the right, as in `Scheme.Modules.tensorPowSection`). -/
noncomputable def tensorPowProdSection {U : X.Opens} : {m : ℕ} → (Fin m → Γ(L, U)) →
    Γ(TauCeti.tensorPow L m, U)
  | 0, _ => (1 : Γ(X, U))
  | _ + 1, e => tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0)

/-- The product of the empty family of sections is the unit section `1` of `𝒪_X`. -/
@[simp]
theorem tensorPowProdSection_zero {U : X.Opens} (e : Fin 0 → Γ(L, U)) :
    tensorPowProdSection e = (1 : Γ(X, U)) :=
  (rfl)

/-- The product of `m + 1` sections is `e 0 ⊗ (e 1 ⊗ ⋯)`. -/
theorem tensorPowProdSection_succ {U : X.Opens} {m : ℕ} (e : Fin (m + 1) → Γ(L, U)) :
    tensorPowProdSection e = tmulRight L (tensorPowProdSection (Fin.tail e)) (e 0) :=
  (rfl)

/-- The product of a constant family of `m` sections is the `m`-th tensor power of the section. -/
@[simp]
theorem tensorPowProdSection_const {U : X.Opens} (e : Γ(L, U)) (m : ℕ) :
    tensorPowProdSection (fun _ : Fin m ↦ e) = tensorPowSection e m := by
  induction m with
  | zero => rw [tensorPowSection_zero, tensorPowProdSection_zero]
  | succ m ih => rw [tensorPowSection_succ, ← ih, tensorPowProdSection_succ]; rfl

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates

variable {T X : Scheme.{u}} {ι : Type*} {x : T ⟶ X} {M : X.Modules} {s : ι → Γ(M, ⊤)}
  {v : ι → Γ(T, ⊤)}

/-- **Homogeneous coordinates of products of sections.** If `v` is a vector of homogeneous
coordinates of a point for the sections `s i`, the products `∏ a, v (e a)` are homogeneous
coordinates of the point for the products of the sections `s (e a)`, which are sections of the
tensor power `Mᵐ`. -/
theorem tensorPowProdSection (h : x.IsHomogeneousCoordinates M s v) (m : ℕ) :
    x.IsHomogeneousCoordinates (TauCeti.tensorPow M m)
      (fun e : Fin m → ι ↦ Scheme.Modules.tensorPowProdSection (s ∘ e))
      fun e ↦ ∏ a, v (e a) := by
  induction m with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, map_one,
      Scheme.Modules.tensorPowProdSection_zero] using
      isHomogeneousCoordinates_appTop x fun _ : Fin 0 → ι ↦ (1 : Γ(X, ⊤))
  | succ m ih =>
    -- `tensorPow M (m + 1)` is reducibly `M ⊗ tensorPow M m`.
    have := (h.tensorObj ih).comp_sections fun e : Fin (m + 1) → ι ↦ (e 0, Fin.tail e)
    simpa only [Fin.prod_univ_succ, Function.comp_def, Scheme.Modules.tensorPowProdSection_succ,
      Fin.tail_def] using this

end AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates
