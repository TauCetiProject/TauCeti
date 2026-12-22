/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.FunctionField
import TauCeti.Data.ZMod.Units

/-!
# The action of `GL(2, ℤ/Nℤ)` on Siegel modular units

Let `e = 12 N / gcd(6, N)`. A Siegel modular unit `∏ g_{aᵢ/N}^{mᵢ}` whose exponents are all
multiples of `e` lies in the field `F_N` of modular functions of level `N` with Fourier
coefficients in `ℚ(ζ_N)` (`TauCeti.ModularForm.siegelMeromorphicFunction_mem_modularFunctionField`),
for instance `g_{a/N}^e` itself (Shin, Remark 2.2). This file computes the right action of
`GL(2, ℤ/Nℤ)` on these units (`TauCeti.modularFunctionFieldGLAction`): `γ` sends the unit of
`(aᵢ, mᵢ)` to the unit of `(bᵢ, mᵢ)` for any integral vectors `bᵢ ≡ aᵢ γ` modulo `N`, the row
vectors being multiplied on the right by `γ`
(`TauCeti.ModularForm.coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction`). In
particular the values of the image at a point `τ` of the upper half-plane are
`∏ g_{bᵢ/N}(τ)^{mᵢ}`
(`TauCeti.ModularForm.unop_modularFunctionFieldGLAction_siegelMeromorphicFunction_apply_ofQuotient`).
For example `GL(2, ℤ/2ℤ)` permutes the twelfth powers `g_{(0, 1/2)}¹²`, `g_{(1/2, 0)}¹²` and
`g_{(1/2, 1/2)}¹²` of the level-two Siegel functions as it permutes the nonzero vectors of `𝔽₂²`.

This is the action through which the values of these units at a CM point are conjugated over
the Hilbert class field by the multiplication matrices of finite-level reciprocity, so that the
norm of such a value from a ray class field is a product of Siegel function values at that point.

The proof follows the factorization `γ = g diag(1, det γ)` defining the action, with
`g ∈ SL(2, ℤ/Nℤ)`. Lifting `g` to `SL(2, ℤ)`, the fractional linear part sends the unit of
`(aᵢ, mᵢ)` to that of `(aᵢ g, mᵢ)` with no root of unity, since `12` divides every exponent
(`TauCeti.ModularForm.unop_modularFunctionAction_siegelMeromorphicFunction_of_twelve_dvd`). The
coefficient action of `diag(1, d)` multiplies the second coordinates of the numerators by an odd
integer lifting `d`
(`TauCeti.ModularForm.coe_modularFunctionFieldDiagAction_siegelMeromorphicFunction`). Finally,
with exponents divisible by `e`, the unit depends only on its numerators modulo `N`
(`TauCeti.ModularForm.siegelMeromorphicFunction_eq_of_intCast_eq`), which removes the choice of
the lifts.

## Main results

* `TauCeti.ModularForm.coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction`: the
  action of `γ ∈ GL(2, ℤ/Nℤ)` on a Siegel modular unit with exponents divisible by
  `12 N / gcd(6, N)`.
* `TauCeti.ModularForm.unop_modularFunctionFieldGLAction_siegelMeromorphicFunction_apply_ofQuotient`:
  the values of its image on the open modular curve.

## References

* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2, §1.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped Matrix MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N] {ι : Type*} {s : Finset ι} {a b : ι → Fin 2 → ℤ} {m : ι → ℤ}

/-- **The action of `GL(2, ℤ/Nℤ)` on Siegel modular units.** Let every exponent `mᵢ` be a multiple
of `12 N / gcd(6, N)`, so that the unit `∏ g_{aᵢ/N}^{mᵢ}` lies in `F_N`. Then `γ ∈ GL(2, ℤ/Nℤ)`
sends it to the unit `∏ g_{bᵢ/N}^{mᵢ}` for any integral vectors `bᵢ` reducing modulo `N` to the
row vectors `aᵢ γ`. When the Kubert–Lang conditions fail, both units are `0`. -/
theorem coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction
    (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i) (γ : GL (Fin 2) (ZMod N))
    (hb : ∀ i ∈ s, (fun j ↦ (b i j : ZMod N)) =
      (fun j ↦ (a i j : ZMod N)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) :
    (unop (modularFunctionFieldGLAction N γ)
        ⟨siegelMeromorphicFunction N s a m, siegelMeromorphicFunction_mem_modularFunctionField hm⟩ :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      siegelMeromorphicFunction N s b m := by
  -- Write `γ = g diag(1, d)`, lift `g` to `γ₀ ∈ SL(2, ℤ)` and `d` to an odd integer `e`.
  obtain ⟨γ₀, hγ₀⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) γ.slFactor
  obtain ⟨e, hcop, heo, hed⟩ := ZMod.exists_odd_unitOfCoprime_eq (det γ)
  have he : ((e : ℤ) : ZMod N) = det γ := by
    rw [← hed, ZMod.coe_unitOfCoprime, Int.cast_natCast]
  have h12 : (12 : ℤ) ∣ ∑ i ∈ s, m i := Finset.dvd_sum fun i hi ↦
    (Int.natCast_dvd_natCast.mpr (Nat.mul_div_assoc 12 (Nat.gcd_dvd_right 6 N) ▸
      dvd_mul_right 12 (N / Nat.gcd 6 N))).trans (hm i hi)
  set c : ι → Fin 2 → ℤ := fun i ↦ a i ᵥ* (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)
  -- The fractional linear part sends the unit of `(aᵢ, mᵢ)` to that of `(aᵢ γ₀, mᵢ)`.
  have hSL : unop (modularFunctionFieldActionZMod N γ.slFactor)
      ⟨siegelMeromorphicFunction N s a m, siegelMeromorphicFunction_mem_modularFunctionField hm⟩ =
      ⟨siegelMeromorphicFunction N s c m, siegelMeromorphicFunction_mem_modularFunctionField hm⟩ :=
    Subtype.ext <| by
      rw [coe_unop_modularFunctionFieldActionZMod_apply, ← hγ₀, modularFunctionActionZMod_map,
        unop_modularFunctionAction_siegelMeromorphicFunction_of_twelve_dvd h12]
  conv_lhs => rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ]
  rw [map_mul, unop_mul, RingAut.mul_apply, modularFunctionFieldGLAction_toGL, hSL,
    unop_modularFunctionFieldGLAction_diagGL,
    coe_modularFunctionFieldDiagAction_siegelMeromorphicFunction he ((Int.odd_natCast e).mpr heo)]
  -- The numerators `(cᵢ₁, e cᵢ₂)` reduce modulo `N` to `aᵢ γ ≡ bᵢ`.
  refine siegelMeromorphicFunction_eq_of_intCast_eq hm fun i hi j ↦ ?_
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      (γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) *
        Matrix.diagonal ![1, (det γ : ZMod N)] := by
    conv_lhs => rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ]
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, ← hγ₀, Matrix.SpecialLinearGroup.map_apply_coe]
    congr 2
    funext k
    fin_cases k <;> rfl
  have hc : (fun k ↦ (a i k : ZMod N)) ᵥ*
      (γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) =
      fun k ↦ (c i k : ZMod N) :=
    funext fun k ↦ (RingHom.map_vecMul (Int.castRingHom (ZMod N)) _ (a i) k).symm
  rw [congrFun (hb i hi) j, hγ, ← Matrix.vecMul_vecMul, hc, Matrix.vecMul_diagonal, ← he]
  fin_cases j <;> simp [mul_comm]

/-- **The values of the image of a Siegel modular unit under `GL(2, ℤ/Nℤ)`.** Under the
Kubert–Lang conditions, with every exponent `mᵢ` a multiple of `12 N / gcd(6, N)`, the image of
the unit `∏ g_{aᵢ/N}^{mᵢ}` under `γ ∈ GL(2, ℤ/Nℤ)` takes the value `∏ g_{bᵢ/N}(τ)^{mᵢ}` at the
orbit of `τ`, for any integral vectors `bᵢ` reducing modulo `N` to `aᵢ γ`. -/
theorem unop_modularFunctionFieldGLAction_siegelMeromorphicFunction_apply_ofQuotient
    (h : IsSiegelUnitData N s a m) (hm : ∀ i ∈ s, ((12 * N / Nat.gcd 6 N : ℕ) : ℤ) ∣ m i)
    (γ : GL (Fin 2) (ZMod N))
    (hb : ∀ i ∈ s, (fun j ↦ (b i j : ZMod N)) =
      (fun j ↦ (a i j : ZMod N)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) (τ : UpperHalfPlane) :
    (unop (modularFunctionFieldGLAction N γ)
        ⟨siegelMeromorphicFunction N s a m, siegelMeromorphicFunction_mem_modularFunctionField hm⟩ :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      (∏ i ∈ s, siegelFunction (fun j ↦ (b i j : ℝ) / N) τ ^ m i : ℂ) := by
  rw [coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction hm γ hb]
  -- The image of the nonzero unit of `(aᵢ, mᵢ)` is nonzero, so `(bᵢ, mᵢ)` satisfies the
  -- Kubert–Lang conditions.
  refine siegelMeromorphicFunction_ofQuotient_mk (siegelMeromorphicFunction_ne_zero_iff.mp ?_) τ
  rw [← coe_unop_modularFunctionFieldGLAction_siegelMeromorphicFunction hm γ hb, Ne,
    ZeroMemClass.coe_eq_zero, map_eq_zero_iff _ (RingEquiv.injective _), Subtype.ext_iff]
  exact siegelMeromorphicFunction_ne_zero h

end TauCeti.ModularForm
