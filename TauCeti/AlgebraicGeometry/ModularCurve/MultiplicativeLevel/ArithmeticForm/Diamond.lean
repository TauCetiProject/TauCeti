/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ArithmeticForm.ScalarExtension
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.ConstantTerm
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Diamond operators on arithmetic modular forms and cusp forms

Let `K` be a field in which `N ≥ 1` is invertible. The diamond operator `⟨d⟩` of a unit `d` modulo
`N` evaluates a weak arithmetic modular form at the marking `α ∘ [d]`
(`TauCeti.weakArithmeticDiamond`). The diamonds permute the marked Tate curves at the cusps, so
they preserve the conditions there. They act on the space of arithmetic modular forms of weight `k`
on `Γ₁(N)` over `K` (`TauCeti.arithmeticDiamond`) and on the space of arithmetic cusp forms
(`TauCeti.arithmeticCuspDiamond`).

## Main results

* `TauCeti.IsArithmeticForm.units_smul`, `TauCeti.IsArithmeticCuspForm.units_smul`: the diamond
  translates of an arithmetic modular form or cusp form.
* `TauCeti.arithmeticConstantTermAt_arithmeticDiamond`: the constant term of `⟨d⟩ f` at the cusp of
  `γ` is that of `f` at the cusp of `g γ`, for `g ∈ Γ₀(N)` with lower right entry `d`.
* `TauCeti.arithmeticForms.baseChangeEquiv_arithmeticDiamond`,
  `TauCeti.arithmeticCuspForms.baseChangeEquiv_arithmeticCuspDiamond`: the isomorphisms
  `K' ⊗ M(N, K) ≃ M(N, K')` and `K' ⊗ S(N, K) ≃ S(N, K')` commute with the diamonds.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
-/

public section

open CategoryTheory CongruenceSubgroup
open scoped LaurentSeries MatrixGroups TensorProduct

universe u

namespace TauCeti

variable {K : Type u} [Field K] {N : ℕ} [NeZero N] [NeZero (N : K)] {k : ℤ}

/-! ### The conditions at the cusps -/

section Rule

variable {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}

/-- The diamond translates of an arithmetic modular form are arithmetic modular forms. -/
theorem IsArithmeticForm.units_smul (hf : IsArithmeticForm k f) (d : (ZMod N)ˣ) :
    IsArithmeticForm k (fun A X ↦ f A (d • X)) := by
  have hζ := IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  refine ((hf.toIsWeakArithmeticForm.units_smul _).isArithmeticForm_iff hζ).mpr fun γ ↦ ?_
  rw [← cuspTateMarkedCurve_mul_left]
  exact (hf.isArithmeticForm_iff hζ).mp hf _

/-- The diamond translates of an arithmetic cusp form are arithmetic cusp forms. -/
theorem IsArithmeticCuspForm.units_smul (hf : IsArithmeticCuspForm k f) (d : (ZMod N)ˣ) :
    IsArithmeticCuspForm k (fun A X ↦ f A (d • X)) := by
  have hζ := IsCyclotomicExtension.zeta_spec N K (CyclotomicField N K)
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  refine ((hf.toIsWeakArithmeticForm.units_smul _).isArithmeticCuspForm_iff hζ).mpr fun γ ↦ ?_
  rw [← cuspTateMarkedCurve_mul_left]
  exact (hf.isArithmeticCuspForm_iff hζ).mp hf _

end Rule

/-! ### The diamond operators -/

variable (K N k) in
/-- **The diamond operators on arithmetic modular forms** of weight `k` on `Γ₁(N)` over `K`, by
precomposition on the marking. -/
noncomputable def arithmeticDiamond : (ZMod N)ˣ →* Module.End K (arithmeticForms K N k) where
  toFun d :=
    { toFun f := ⟨fun A X ↦ f.val A (d • X),
        mem_arithmeticForms.mpr ((mem_arithmeticForms.mp f.property).units_smul d)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext f A X
    simp
  map_mul' d e := by
    ext f A X
    simp [mul_comm d e, mul_smul]

/-- The value of a diamond translate of an arithmetic modular form at a marked equation. -/
@[simp]
theorem arithmeticDiamond_apply (d : (ZMod N)ˣ) (f : arithmeticForms K N k)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    (arithmeticDiamond K N k d f).val A X = f.val A (d • X) := (rfl)

/-- The diamond operators on arithmetic modular forms are those on weak forms. -/
theorem inclusion_arithmeticDiamond (d : (ZMod N)ˣ) (f : arithmeticForms K N k) :
    Submodule.inclusion arithmeticForms_le_weakArithmeticForms (arithmeticDiamond K N k d f) =
      weakArithmeticDiamond K N k d
        (Submodule.inclusion arithmeticForms_le_weakArithmeticForms f) := by
  ext A X
  simp

/-- The diamond operator of `-1` on arithmetic modular forms of weight `k` is the scalar
`(-1) ^ k`. -/
@[simp]
theorem arithmeticDiamond_neg_one :
    arithmeticDiamond K N k (-1) = (((-1 : Kˣ) ^ k : Kˣ) : K) • 1 :=
  LinearMap.ext fun f ↦ Submodule.inclusion_injective arithmeticForms_le_weakArithmeticForms <| by
    rw [inclusion_arithmeticDiamond, weakArithmeticDiamond_neg_one]
    simp

variable (K N k) in
/-- **The diamond operators on arithmetic cusp forms** of weight `k` on `Γ₁(N)` over `K`, by
precomposition on the marking. -/
noncomputable def arithmeticCuspDiamond :
    (ZMod N)ˣ →* Module.End K (arithmeticCuspForms K N k) where
  toFun d :=
    { toFun f := ⟨fun A X ↦ f.val A (d • X),
        mem_arithmeticCuspForms.mpr ((mem_arithmeticCuspForms.mp f.property).units_smul d)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext f A X
    simp
  map_mul' d e := by
    ext f A X
    simp [mul_comm d e, mul_smul]

/-- The value of a diamond translate of an arithmetic cusp form at a marked equation. -/
@[simp]
theorem arithmeticCuspDiamond_apply (d : (ZMod N)ˣ) (f : arithmeticCuspForms K N k)
    (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) :
    (arithmeticCuspDiamond K N k d f).val A X = f.val A (d • X) := (rfl)

/-- The diamond operators on arithmetic cusp forms are those on arithmetic modular forms. -/
theorem inclusion_arithmeticCuspDiamond (d : (ZMod N)ˣ) (f : arithmeticCuspForms K N k) :
    Submodule.inclusion arithmeticCuspForms_le_arithmeticForms (arithmeticCuspDiamond K N k d f) =
      arithmeticDiamond K N k d
        (Submodule.inclusion arithmeticCuspForms_le_arithmeticForms f) := by
  ext A X
  simp

/-- The diamond operators on arithmetic cusp forms are those on weak forms. -/
theorem inclusion_arithmeticCuspDiamond_eq_weakArithmeticDiamond (d : (ZMod N)ˣ)
    (f : arithmeticCuspForms K N k) :
    Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms
        (arithmeticCuspDiamond K N k d f) =
      weakArithmeticDiamond K N k d
        (Submodule.inclusion arithmeticCuspForms_le_weakArithmeticForms f) := by
  ext A X
  simp

/-- The diamond operator of `-1` on arithmetic cusp forms of weight `k` is the scalar
`(-1) ^ k`. -/
@[simp]
theorem arithmeticCuspDiamond_neg_one :
    arithmeticCuspDiamond K N k (-1) = (((-1 : Kˣ) ^ k : Kˣ) : K) • 1 :=
  LinearMap.ext fun f ↦ Submodule.inclusion_injective arithmeticCuspForms_le_arithmeticForms <| by
    rw [inclusion_arithmeticCuspDiamond, arithmeticDiamond_neg_one]
    simp

/-! ### Constant terms -/

/-- **The diamonds permute the constant terms.** For `g ∈ Γ₀(N)` with lower right entry `d`, the
constant term of `⟨d⟩ f` at the cusp of `γ` is that of `f` at the cusp of `g γ`. -/
theorem arithmeticConstantTermAt_arithmeticDiamond {L : Type u} [Field L] [Algebra K L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (g : Gamma0 N) (γ : SL(2, ℤ)) (f : arithmeticForms K N k) :
    arithmeticConstantTermAt hζ γ (arithmeticDiamond K N k ((Gamma0Map N).toHomUnits g) f) =
      arithmeticConstantTermAt hζ (g * γ) f := by
  rw [arithmeticConstantTermAt_apply, arithmeticConstantTermAt_apply, arithmeticDiamond_apply,
    cuspTateMarkedCurve_mul_left]

/-! ### Extension of the base field -/

section ScalarExtension

variable (K' : Type u) [Field K'] [Algebra K K'] [NeZero (N : K')]

/-- Extension of scalars of arithmetic modular forms commutes with the diamond operators. -/
@[simp]
theorem arithmeticForms.extendScalars_arithmeticDiamond (d : (ZMod N)ˣ)
    (f : arithmeticForms K N k) :
    extendScalars K' k (arithmeticDiamond K N k d f) =
      arithmeticDiamond K' N k d (extendScalars K' k f) := by
  ext A X
  simp

/-- **The isomorphism `K' ⊗ M(N, K) ≃ M(N, K')` commutes with the diamond operators.** -/
theorem arithmeticForms.baseChangeEquiv_arithmeticDiamond (d : (ZMod N)ˣ)
    (t : K' ⊗[K] arithmeticForms K N k) :
    baseChangeEquiv K' k ((arithmeticDiamond K N k d).baseChange K' t) =
      arithmeticDiamond K' N k d (baseChangeEquiv K' k t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f => simp

/-- Extension of scalars of arithmetic cusp forms commutes with the diamond operators. -/
@[simp]
theorem arithmeticCuspForms.extendScalars_arithmeticCuspDiamond (d : (ZMod N)ˣ)
    (f : arithmeticCuspForms K N k) :
    extendScalars K' k (arithmeticCuspDiamond K N k d f) =
      arithmeticCuspDiamond K' N k d (extendScalars K' k f) := by
  ext A X
  simp

/-- **The isomorphism `K' ⊗ S(N, K) ≃ S(N, K')` commutes with the diamond operators.** -/
theorem arithmeticCuspForms.baseChangeEquiv_arithmeticCuspDiamond (d : (ZMod N)ˣ)
    (t : K' ⊗[K] arithmeticCuspForms K N k) :
    baseChangeEquiv K' k ((arithmeticCuspDiamond K N k d).baseChange K' t) =
      arithmeticCuspDiamond K' N k d (baseChangeEquiv K' k t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f => simp

end ScalarExtension

end TauCeti
