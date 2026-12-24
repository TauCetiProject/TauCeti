/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.LevelFour

/-!
# The central element `-I` in half-integral weight

In integral weight `k` the element `-I ∈ SL(2, ℤ)` acts on forms by the scalar `(-1)^k`, which
is what makes odd weights special. In half-integral weight it acts **trivially**: it fixes every
point of `ℍ`, and the theta automorphy factor `j(γ, z) = θ(γ z) / θ(z)` takes the value
`j(-I, z) = 1` (`TauCeti.thetaAutomorphy_neg`). So the transformation law of weight `k + 1/2`
for `γ` and for `-γ` is the same law, and a form of weight `k + 1/2` on `Γ` is automatically a
form on `±Γ = Γ.adjoinNegOne`, for every subgroup `Γ` of `SL(2, ℤ)` and every `k`, with no
parity condition.

This file records the consequences.

* Restriction from `±Γ` to `Γ` is a linear equivalence
  (`TauCeti.HalfIntegralForm.adjoinNegOneEquiv`), and more generally restriction from `Γ` to any
  `Γ' ≤ Γ` with `Γ ≤ ±Γ'` is one (`TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne`). Both
  preserve the underlying function, so they identify the cusp-form subspaces as well.
* For `4 ∣ N` the diamond operator `⟨-1⟩` on forms on `Γ₁(N)` is the identity
  (`TauCeti.HalfIntegralForm.diamondOp_neg_one`). This is the operator form of the vanishing
  `M_{k+1/2}(N, χ) = 0` for odd `χ` (`TauCeti.HalfIntegralForm.charSpace_eq_bot_of_odd`).
* At level `4` the units modulo `4` are `±1`, so every diamond operator is the identity and
  every form of weight `k + 1/2` on `Γ₁(4)` has trivial character. Since each `γ ∈ Γ₀(4)` acts
  on such forms as a diamond operator, every form on `Γ₁(4)` is a form on `Γ₀(4)`, and Cohen's
  dimension formula transfers: `dim M_{k+1/2}(Γ₁(4)) = ⌊k/2⌋ + 1`
  (`TauCeti.HalfIntegralForm.finrank_Gamma1_four`).

The contrast with integral weight is real: in odd integral weight `⟨-1⟩` is `-1`, and there are
no nonzero forms with trivial character (`TauCeti.modFormCharSpace_one_eq_bot_of_odd`).

## Main definitions

* `TauCeti.HalfIntegralForm.adjoinNegOne`: a form on `Γ` as a form on `±Γ`.
* `TauCeti.HalfIntegralForm.adjoinNegOneEquiv`: the linear equivalence between forms on `Γ` and
  forms on `±Γ`.
* `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne`: restriction `Γ → Γ'` as a linear
  equivalence when `Γ' ≤ Γ ≤ ±Γ'`.
* `TauCeti.HalfIntegralForm.gamma0FourEquivGamma1Four`: restriction from `Γ₀(4)` to `Γ₁(4)` as a
  linear equivalence.

## Main results

* `TauCeti.HalfIntegralForm.restrict_bijective_of_le_adjoinNegOne`: restriction is bijective
  when `Γ' ≤ Γ ≤ ±Γ'`.
* `TauCeti.HalfIntegralForm.isCuspForm_adjoinNegOne_iff`: cusp forms correspond.
* `TauCeti.HalfIntegralForm.diamondOp_neg_one`: `⟨-1⟩ = id` on forms on `Γ₁(N)`.
* `TauCeti.HalfIntegralForm.diamondOp_four`, `TauCeti.HalfIntegralForm.charSpace_one_four`:
  at level `4` every diamond operator is the identity and the trivial character space is
  everything.
* `TauCeti.HalfIntegralForm.restrict_Gamma1_four_bijective`: every form on `Γ₁(4)` is a form on
  `Γ₀(4)`.
* `TauCeti.HalfIntegralForm.finrank_Gamma1_four`: `dim M_{k+1/2}(Γ₁(4)) = ⌊k/2⌋ + 1`.
-/

public section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)}

/-! ### Forms on `Γ` are forms on `±Γ` -/

/-- **A form on `Γ` is a form on `±Γ`**: in half-integral weight `-I` acts trivially, since
`-γ` acts on `ℍ` as `γ` does, so the transformation laws for `γ` and `-γ` are the same. -/
def adjoinNegOne (f : HalfIntegralForm k Γ) : HalfIntegralForm k Γ.adjoinNegOne where
  toFun := f
  holo' := f.holo
  law' γ hγ z := by
    rcases Subgroup.mem_adjoinNegOne_iff.mp hγ with h | h
    · exact f.law h z
    · simpa only [ModularGroup.SL_neg_smul] using f.law h z
  bdd' := f.bdd

/-- Passing to `±Γ` does not change the underlying function. -/
@[simp]
theorem coe_adjoinNegOne (f : HalfIntegralForm k Γ) : ⇑(adjoinNegOne f) = f :=
  (rfl)

/-- **Restriction is bijective between `Γ` and `Γ'` whenever `Γ' ≤ Γ ≤ ±Γ'`.** -/
theorem restrict_bijective_of_le_adjoinNegOne (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne) :
    Function.Bijective (restrict (k := k) h) :=
  ⟨restrict_injective h, fun f ↦ ⟨restrict h' (adjoinNegOne f), ext fun _ ↦ by simp⟩⟩

/-- **Restriction as a linear equivalence** from forms on `Γ` to forms on `Γ'`, when
`Γ' ≤ Γ ≤ ±Γ'`. -/
noncomputable def restrictEquivOfLeAdjoinNegOne (k : ℕ) (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne) :
    HalfIntegralForm k Γ ≃ₗ[ℂ] HalfIntegralForm k Γ' :=
  LinearEquiv.ofBijective (restrict h) (restrict_bijective_of_le_adjoinNegOne h h')

/-- The equivalence `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne` does not change the
underlying function. -/
@[simp]
theorem coe_restrictEquivOfLeAdjoinNegOne (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne)
    (f : HalfIntegralForm k Γ) : ⇑(restrictEquivOfLeAdjoinNegOne k h h' f) = f := by
  simp [restrictEquivOfLeAdjoinNegOne]

/-- The inverse of `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne` does not change the
underlying function either. -/
@[simp]
theorem coe_restrictEquivOfLeAdjoinNegOne_symm (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne)
    (f : HalfIntegralForm k Γ') : ⇑((restrictEquivOfLeAdjoinNegOne k h h').symm f) = f := by
  conv_rhs => rw [← (restrictEquivOfLeAdjoinNegOne k h h').apply_symm_apply f]
  rw [coe_restrictEquivOfLeAdjoinNegOne]

/-- **Forms on `Γ` and on `±Γ` are the same**: the inverse of restriction from `±Γ` to `Γ`, a
linear equivalence sending a form to `TauCeti.HalfIntegralForm.adjoinNegOne` of it. -/
noncomputable def adjoinNegOneEquiv (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    HalfIntegralForm k Γ ≃ₗ[ℂ] HalfIntegralForm k Γ.adjoinNegOne :=
  (restrictEquivOfLeAdjoinNegOne k Γ.le_adjoinNegOne le_rfl).symm

/-- `TauCeti.HalfIntegralForm.adjoinNegOneEquiv` is `TauCeti.HalfIntegralForm.adjoinNegOne`. -/
@[simp]
theorem adjoinNegOneEquiv_apply (f : HalfIntegralForm k Γ) :
    adjoinNegOneEquiv k Γ f = adjoinNegOne f :=
  ext fun _ ↦ by simp [adjoinNegOneEquiv]

/-- The inverse of `TauCeti.HalfIntegralForm.adjoinNegOneEquiv` is restriction. -/
@[simp]
theorem adjoinNegOneEquiv_symm_apply (f : HalfIntegralForm k Γ.adjoinNegOne) :
    (adjoinNegOneEquiv k Γ).symm f = restrict Γ.le_adjoinNegOne f :=
  ext fun _ ↦ by simp [adjoinNegOneEquiv]

/-- **Cusp forms correspond**: a form on `Γ` is a cusp form exactly when it is one on `±Γ`. -/
@[simp]
theorem isCuspForm_adjoinNegOne_iff {f : HalfIntegralForm k Γ} :
    IsCuspForm (adjoinNegOne f) ↔ IsCuspForm f := by
  rw [isCuspForm_iff, isCuspForm_iff, coe_adjoinNegOne]

/-- **The cusp-form subspaces correspond** under `TauCeti.HalfIntegralForm.adjoinNegOneEquiv`. -/
theorem map_cuspSpace_adjoinNegOneEquiv :
    (cuspSpace k Γ).map (adjoinNegOneEquiv k Γ : HalfIntegralForm k Γ →ₗ[ℂ] _) =
      cuspSpace k Γ.adjoinNegOne := by
  rw [Submodule.map_equiv_eq_comap_symm, adjoinNegOneEquiv]
  rw [LinearEquiv.symm_symm]
  exact comap_restrict_cuspSpace _

/-! ### The diamond operator `⟨-1⟩` -/

variable {N : ℕ}

/-- **`⟨-1⟩` is the identity in half-integral weight**: its lift `-I ∈ Γ₀(N)` fixes every point
of `ℍ` and has `j(-I, z) = 1`. This is the operator form of
`TauCeti.HalfIntegralForm.charSpace_eq_bot_of_odd`; in integral weight `k` the same operator is
the scalar `(-1)^k` (`TauCeti.diamondOp_neg_one`). -/
@[simp]
theorem diamondOp_neg_one (hN : 4 ∣ N) : diamondOp hN k (-1) = LinearMap.id := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  have hg : (Gamma0Map N).toHomUnits (⟨-1, by simp [Gamma0_mem]⟩ : Gamma0 N) = -1 :=
    Units.ext (by simp [Gamma0Map_apply])
  rw [coe_diamondOp hN _ hg]
  funext z
  simp [thetaSlash_apply, thetaAutomorphy_neg, thetaAutomorphy_one]

/-! ### Level four -/

/-- **Every diamond operator at level `4` is the identity**: the units modulo `4` are `±1`. -/
@[simp]
theorem diamondOp_four (d : (ZMod 4)ˣ) : diamondOp (dvd_refl 4) k d = LinearMap.id := by
  have key : ∀ d : (ZMod 4)ˣ, d = 1 ∨ d = -1 := by decide
  rcases key d with rfl | rfl
  · exact diamondOp_one _
  · exact diamondOp_neg_one _

/-- **Every form on `Γ₁(4)` has trivial character**: `M_{k+1/2}(4, 1)` is the whole space. -/
theorem charSpace_one_four : charSpace (dvd_refl 4) k 1 = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ (mem_charSpace_iff _).mpr fun d ↦ ?_
  have hd : ((1 : DirichletCharacter ℂ 4) d : ℂ) = 1 := MulChar.one_apply_coe d
  rw [diamondOp_four, hd, one_smul, LinearMap.id_apply]

/-- **Every form on `Γ₁(4)` is a form on `Γ₀(4)`**: an element `γ ∈ Γ₀(4)` acts on forms on
`Γ₁(4)` as a diamond operator, and every diamond operator at level `4` is the identity. -/
theorem restrict_Gamma1_four_bijective :
    Function.Bijective (restrict (k := k) (Gamma1_le_Gamma0 4)) := by
  refine ⟨restrict_injective _, fun f ↦ ⟨⟨f, f.holo, fun γ hγ ↦ ?_, f.bdd⟩, ext fun _ ↦ by simp⟩⟩
  refine thetaSlash_eq_self_iff.mp ?_
  rw [← coe_diamondOp (dvd_refl 4) ⟨γ, hγ⟩ rfl, diamondOp_four, LinearMap.id_apply]

/-- **Forms on `Γ₀(4)` and on `Γ₁(4)` are the same**: restriction is a linear equivalence. -/
noncomputable def gamma0FourEquivGamma1Four (k : ℕ) :
    HalfIntegralForm k (Gamma0 4) ≃ₗ[ℂ] HalfIntegralForm k (Gamma1 4) :=
  LinearEquiv.ofBijective (restrict (Gamma1_le_Gamma0 4)) restrict_Gamma1_four_bijective

/-- The equivalence `TauCeti.HalfIntegralForm.gamma0FourEquivGamma1Four` does not change the
underlying function. -/
@[simp]
theorem coe_gamma0FourEquivGamma1Four (f : HalfIntegralForm k (Gamma0 4)) :
    ⇑(gamma0FourEquivGamma1Four k f) = f := by
  simp [gamma0FourEquivGamma1Four]

/-- **Cohen's dimension formula on `Γ₁(4)`**: `dim M_{k+1/2}(Γ₁(4)) = ⌊k/2⌋ + 1`, the same as on
`Γ₀(4)` (`TauCeti.HalfIntegralForm.finrank_four`). -/
theorem finrank_Gamma1_four (k : ℕ) :
    Module.finrank ℂ (HalfIntegralForm k (Gamma1 4)) = k / 2 + 1 := by
  rw [← (gamma0FourEquivGamma1Four k).finrank_eq, finrank_four]

end HalfIntegralForm

end TauCeti
