/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Analysis.Normed.Operator.Mul
import TauCeti.GroupTheory.Perm.Basic

/-!
# Alternatization of wedges with a linear family of forms

For a continuous linear family `f` of `k`-forms, a fixed `l`-form `ψ` and a fixed continuous
bilinear pairing `μ`, alternatizing the family `v ↦ f v ∧ ψ` gives `alternatizeUncurryFin f ∧ ψ`,
and alternatizing `v ↦ φ ∧ g v` for a fixed `k`-form `φ` gives
`(-1) ^ k • φ ∧ alternatizeUncurryFin g`. Applied to the derivatives of two families of forms,
these are the two terms of the Leibniz rule `d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ` for the
exterior derivative. The degrees `k + 1 + l` and `k + (l + 1)` are identified with `k + l + 1`
by `Fin.cast`.

Both sides are expanded as signed sums over permutations. The alternatization of `f` is itself
such a sum (`ContinuousAlternatingMap.factorial_smul_alternatizeUncurryFin_apply`), and the nested
alternatization is absorbed into the outer one
(`TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul`). The wedge normalization follows John M. Lee,
*Introduction to Smooth Manifolds*, second edition, Chapter 14.

## Main declarations

* `ContinuousAlternatingMap.alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply`: the identity
  for `v ↦ f v ∧ ψ`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_pairedWedgeCLM_comp_apply`: the identity for
  `v ↦ φ ∧ g v`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousAlternatingMapCLM_flip_comp_apply`:
  alternatizing `v ↦ μ (a v) ∘ ψ` for a covector `a` and a continuous bilinear pairing `μ` gives
  the paired wedge `a ∧ ψ`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply`: alternatizing `v ↦ a v • ψ`
  for a covector `a` valued in a seminormed real algebra gives the wedge `a ∧ ψ`, paired through
  the bounded coefficient action compatible with the real module structures.
* `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply_eq_wedge`: the same identity
  for a real-valued form `ψ`, stated with the real wedge.
* `ContinuousAlternatingMap.pairedWedge_alternatizeUncurryFin_smulRight_apply`: moving a covector
  `a` across a paired wedge, `(a ∧ φ) ∧ ψ = (-1) ^ k φ ∧ (a ∧ ψ)`.
* `ContinuousAlternatingMap.pairedWedge_apply_eq_sum`: the wedge `a ∧ ψ` of a one-form with a
  form, for any continuous bilinear pairing, evaluated on vectors as an alternating sum.
* `ContinuousAlternatingMap.pairedWedge_apply_two_one`: the resulting three-term formula for the
  wedge of a two-form with a one-form.
* `ContinuousAlternatingMap.pairedWedge_apply_one_two`: the three-term formula for the wedge of a
  one-form with a two-form.
-/

public section

namespace ContinuousAlternatingMap

open Equiv TauCeti

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ}

/-- The paired wedge of an alternatized linear family with a fixed form, as a single signed
permutation sum. -/
private theorem pairedWedge_alternatizeUncurryFin_left_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (f : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) (w : Fin (k + 1 + l) → E) :
    pairedWedge μ μ.continuous₂ (alternatizeUncurryFin f) ψ w =
      ((k.factorial : ℝ) * l.factorial)⁻¹ • ∑ σ : Perm (Fin (k + 1 + l)), Perm.sign σ •
        μ (f (w (σ (Fin.castAdd l 0))) (fun i => w (σ (Fin.castAdd l i.succ))))
          (ψ (fun j => w (σ (Fin.natAdd (k + 1) j)))) := by
  have key := sum_sign_smul_sum_sign_smul_eq_card_nsmul
    (fun ρ => finSumFinEquiv.permCongr (Perm.sumCongr ρ (1 : Perm (Fin l))))
    (fun ρ => by simp [Perm.sign_sumCongr])
    (fun σ : Perm (Fin (k + 1 + l)) =>
      μ (f (w (σ (Fin.castAdd l 0))) (fun i => w (σ (Fin.castAdd l i.succ))))
        (ψ (fun j => w (σ (Fin.natAdd (k + 1) j)))))
  simp only [Perm.mul_apply, permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Perm.coe_one, id,
    Fintype.card_perm, Fintype.card_fin] at key
  simp only [pairedWedge_apply, alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum,
    map_smul, _root_.map_sum, _root_.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, Units.smul_def, _root_.map_zsmul, FunLike.coe_smul,
    Pi.smul_apply]
  simp only [Units.smul_def] at key
  simp_rw [smul_comm _ (k.factorial : ℝ)⁻¹, ← Finset.smul_sum, key, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Alternatizing the linear family `v ↦ f v ∧ ψ` gives the wedge of the alternatization of `f`
with `ψ`. This is the algebraic identity behind the first term of the Leibniz rule
`d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ`. -/
theorem alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (f : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) (v : Fin (k + l + 1) → E) :
    alternatizeUncurryFin (((pairedWedgeCLM μ).flip ψ).comp f) v =
      pairedWedge μ μ.continuous₂ (alternatizeUncurryFin f) ψ
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) := by
  -- Both sides are `(k! l!)⁻¹` times a signed sum over all permutations: the left side is
  -- expanded along the entry fed to `f`, and the right side is reindexed along `Fin.cast`.
  have hcons := sum_sign_smul_comp_eq_sum_cons_removeNth
    (fun u : Fin (k + l + 1) → E => μ (f (u 0) (fun i => u (Fin.castAdd l i).succ))
      (ψ (fun j => u (Fin.natAdd k j).succ))) v
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ] at hcons
  rw [pairedWedge_alternatizeUncurryFin_left_apply, alternatizeUncurryFin_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    pairedWedgeCLM_apply, pairedWedge_apply, Function.comp_apply]
  simp_rw [smul_comm _ ((k.factorial : ℝ) * l.factorial)⁻¹, ← Finset.smul_sum, ← hcons]
  congr 1
  refine Fintype.sum_equiv (finCongr (show k + l + 1 = k + 1 + l by omega)).permCongr _ _
    fun σ => ?_
  have h₀ : Fin.cast (show k + 1 + l = k + l + 1 by omega) (Fin.castAdd l 0) = 0 := Fin.ext rfl
  have h₁ (i : Fin k) : Fin.cast (show k + 1 + l = k + l + 1 by omega) (Fin.castAdd l i.succ) =
      (Fin.castAdd l i).succ := Fin.ext rfl
  have h₂ (j : Fin l) : Fin.cast (show k + 1 + l = k + l + 1 by omega) (Fin.natAdd (k + 1) j) =
      (Fin.natAdd k j).succ := Fin.ext (by simp; omega)
  simp [h₀, h₁, h₂, Perm.sign_permCongr]

/-- The paired wedge of a fixed form with an alternatized linear family, as a single signed
permutation sum. -/
private theorem pairedWedge_alternatizeUncurryFin_right_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : E [⋀^Fin k]→L[ℝ] F₁) (g : E →L[ℝ] E [⋀^Fin l]→L[ℝ] F₂) (w : Fin (k + (l + 1)) → E) :
    pairedWedge μ μ.continuous₂ φ (alternatizeUncurryFin g) w =
      ((k.factorial : ℝ) * l.factorial)⁻¹ • ∑ σ : Perm (Fin (k + (l + 1))), Perm.sign σ •
        μ (φ (fun i => w (σ (Fin.castAdd (l + 1) i))))
          (g (w (σ (Fin.natAdd k 0))) (fun j => w (σ (Fin.natAdd k j.succ)))) := by
  have key := sum_sign_smul_sum_sign_smul_eq_card_nsmul
    (fun ρ => finSumFinEquiv.permCongr (Perm.sumCongr (1 : Perm (Fin k)) ρ))
    (fun ρ => by simp [Perm.sign_sumCongr])
    (fun σ : Perm (Fin (k + (l + 1))) =>
      μ (φ (fun i => w (σ (Fin.castAdd (l + 1) i))))
        (g (w (σ (Fin.natAdd k 0))) (fun j => w (σ (Fin.natAdd k j.succ)))))
  simp only [Perm.mul_apply, permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Perm.coe_one, id,
    Fintype.card_perm, Fintype.card_fin] at key
  simp only [pairedWedge_apply, alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum,
    map_smul, _root_.map_sum, Units.smul_def, _root_.map_zsmul]
  simp only [Units.smul_def] at key
  simp_rw [smul_comm _ (l.factorial : ℝ)⁻¹, ← Finset.smul_sum, key, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Alternatizing the linear family `v ↦ φ ∧ g v` gives `(-1) ^ k` times the wedge of `φ` with the
alternatization of `g`, for a `k`-form `φ`. This is the algebraic identity behind the second term
of the Leibniz rule `d (φ ∧ ψ) = dφ ∧ ψ + (-1) ^ k • φ ∧ dψ`. -/
theorem alternatizeUncurryFin_pairedWedgeCLM_comp_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (φ : E [⋀^Fin k]→L[ℝ] F₁) (g : E →L[ℝ] E [⋀^Fin l]→L[ℝ] F₂) (v : Fin (k + l + 1) → E) :
    alternatizeUncurryFin ((pairedWedgeCLM μ φ).comp g) v =
      (-1 : ℝ) ^ k • pairedWedge μ μ.continuous₂ φ (alternatizeUncurryFin g)
        (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  -- Both sides are `(k! l!)⁻¹` times a signed sum over all permutations. The entry fed to `g`
  -- sits at slot `k` on the right side, so expanding the left side along it costs `(-1) ^ k`.
  have hkl : k + (l + 1) = k + l + 1 := by omega
  set p : Fin (k + l + 1) := Fin.cast hkl (Fin.natAdd k 0) with hp
  have hcast₁ (i : Fin k) : Fin.cast hkl (Fin.castAdd (l + 1) i) = p.succAbove (Fin.castAdd l i) :=
    Fin.ext (by simp [hp])
  have hcast₂ (j : Fin l) : Fin.cast hkl (Fin.natAdd k j.succ) = p.succAbove (Fin.natAdd k j) :=
    Fin.ext (by simp [hp])
  have hins := sum_sign_smul_comp_eq_sum_insertNth_removeNth
    (fun u : Fin (k + l + 1) → E => μ (φ (fun i => u (Fin.cast hkl (Fin.castAdd (l + 1) i))))
      (g (u p) (fun j => u (Fin.cast hkl (Fin.natAdd k j.succ))))) v p
  simp only [Function.comp_apply, hcast₁, hcast₂, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove] at hins
  rw [pairedWedge_alternatizeUncurryFin_right_apply, alternatizeUncurryFin_apply]
  simp only [ContinuousLinearMap.comp_apply, pairedWedgeCLM_apply, pairedWedge_apply,
    Function.comp_apply]
  have hpk : (p : ℕ) = k := by simp [hp]
  have hsum : ∑ j : Fin (k + l + 1), (-1 : ℤ) ^ (j : ℕ) • ∑ τ : Perm (Fin (k + l)), Perm.sign τ •
        μ (φ fun i => j.removeNth v (τ (Fin.castAdd l i)))
          (g (v j) fun j' => j.removeNth v (τ (Fin.natAdd k j'))) =
      (-1 : ℤ) ^ k • ∑ σ : Perm (Fin (k + l + 1)), Perm.sign σ •
        μ (φ fun i => v (σ (p.succAbove (Fin.castAdd l i))))
          (g (v (σ p)) fun j => v (σ (p.succAbove (Fin.natAdd k j)))) := by
    rw [hins, hpk, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp_rw [smul_comm _ ((k.factorial : ℝ) * l.factorial)⁻¹, ← Finset.smul_sum]
  rw [hsum, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  congr 2
  refine Fintype.sum_equiv (finCongr hkl.symm).permCongr _ _ fun σ => ?_
  simp only [permCongr_apply, Perm.sign_permCongr, finCongr_apply, finCongr_symm,
    Fin.cast_eq_self]
  -- The two sides agree slot by slot: `p.succAbove` realizes the two block inclusions.
  congr 4 <;> funext i <;> congr 2
  exacts [(hcast₁ i).symm, (hcast₂ i).symm]

/-- Moving a covector `a` across a paired wedge: `(a ∧ φ) ∧ ψ = (-1) ^ k φ ∧ (a ∧ ψ)` for a `k`-form
`φ` and an `l`-form `ψ`, where `a ∧ φ` is the alternatization of `v ↦ a v • φ`. The degree
`k + 1 + l` is identified with `k + (l + 1)` by `Fin.cast`. -/
theorem pairedWedge_alternatizeUncurryFin_smulRight_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (a : E →L[ℝ] ℝ) (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂)
    (v : Fin (k + (l + 1)) → E) :
    pairedWedge μ μ.continuous₂ (alternatizeUncurryFin (a.smulRight φ)) ψ
        (v ∘ Fin.cast (show k + 1 + l = k + (l + 1) by omega)) =
      (-1 : ℝ) ^ k •
        pairedWedge μ μ.continuous₂ φ (alternatizeUncurryFin (a.smulRight ψ)) v := by
  have h : ((pairedWedgeCLM μ).flip ψ).comp (a.smulRight φ) =
      (pairedWedgeCLM μ φ).comp (a.smulRight ψ) := by
    ext w x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.flip_apply, map_smul]
  -- `k + (l + 1)` and `k + l + 1` are the same number by definition.
  exact (alternatizeUncurryFin_pairedWedgeCLM_flip_comp_apply μ (a.smulRight φ) ψ v).symm.trans
    ((congrArg (fun A ↦ alternatizeUncurryFin A v) h).trans
      (alternatizeUncurryFin_pairedWedgeCLM_comp_apply μ φ (a.smulRight ψ) v))

/-- Alternatizing the linear family `v ↦ μ (a v) ∘ ψ`, for a covector `a`, an `l`-form `ψ` and a
continuous bilinear pairing `μ`, gives the paired wedge `a ∧ ψ` of `a`, regarded as a one-form, with
`ψ`. The degree `1 + l` is identified with `l + 1` by `Fin.cast`. -/
theorem alternatizeUncurryFin_compContinuousAlternatingMapCLM_flip_comp_apply {G : Type*}
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (μ : G →L[ℝ] F₂ →L[ℝ] F₃) (a : E →L[ℝ] G)
    (ψ : E [⋀^Fin l]→L[ℝ] F₂) (v : Fin (l + 1) → E) :
    alternatizeUncurryFin
        (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F₂ F₃ (Fin l)).flip ψ).comp
          (μ.comp a)) v =
      pairedWedge μ μ.continuous₂ (ofSubsingleton ℝ E G (0 : Fin 1) a) ψ
        (v ∘ Fin.cast (show 1 + l = l + 1 by omega)) := by
  -- Both sides are `(l!)⁻¹` times a signed sum over permutations, reindexed along `Fin.cast`.
  rw [pairedWedge_apply, alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply,
    ofSubsingleton_apply_apply, Function.comp_apply]
  congr 1
  refine Fintype.sum_equiv (finCongr (show l + 1 = 1 + l by omega)).permCongr _ _ fun σ => ?_
  have h₀ : Fin.cast (show 1 + l = l + 1 by omega) (Fin.castAdd l 0) = 0 := Fin.ext rfl
  have h₁ (j : Fin l) : Fin.cast (show 1 + l = l + 1 by omega) (Fin.natAdd 1 j) = j.succ :=
    Fin.ext (by simp)
  simp [h₀, h₁, Perm.sign_permCongr]

/-- Alternatizing the linear family `v ↦ a v • ψ` for a covector `a` with values in a seminormed
algebra `𝕜` over `ℝ` with a bounded action on the coefficients of `ψ` gives the wedge `a ∧ ψ` of
`a`, regarded as a one-form, with `ψ`, paired by scalar multiplication. For `𝕜 = ℝ` this identifies
the term `dc ∧ ω` in the Leibniz rule `TauCeti.extDerivWithin_function_smul` with the paired wedge;
for `𝕜 = ℂ` it covers complex covectors such as the coordinate forms `dz_j` acting on
complex-valued forms. The degree `1 + l` is identified with `l + 1` by `Fin.cast`. -/
theorem alternatizeUncurryFin_smulRight_apply {𝕜 : Type*} [SeminormedRing 𝕜] [NormedAlgebra ℝ 𝕜]
    [Module 𝕜 F₂] [IsBoundedSMul 𝕜 F₂] [IsScalarTower ℝ 𝕜 F₂]
    (a : E →L[ℝ] 𝕜) (ψ : E [⋀^Fin l]→L[ℝ] F₂)
    (v : Fin (l + 1) → E) :
    alternatizeUncurryFin (a.smulRight ψ) v =
      pairedWedge (ContinuousLinearMap.lsmul ℝ 𝕜) (ContinuousLinearMap.lsmul ℝ 𝕜).continuous₂
        (ofSubsingleton ℝ E 𝕜 (0 : Fin 1) a) ψ (v ∘ Fin.cast (show 1 + l = l + 1 by omega)) := by
  have h : a.smulRight ψ = ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F₂ F₂
      (Fin l)).flip ψ).comp ((ContinuousLinearMap.lsmul ℝ 𝕜).comp a) := by
    ext w x
    simp
  rw [h, alternatizeUncurryFin_compContinuousAlternatingMapCLM_flip_comp_apply]

/-- Alternatizing the linear family `v ↦ a v • ψ` of real-valued forms, for a covector `a`, gives
the real wedge `a ∧ ψ` of `a`, regarded as a one-form, with `ψ`. The degree `1 + l` is identified
with `l + 1` by `Fin.cast`. -/
theorem alternatizeUncurryFin_smulRight_apply_eq_wedge (a : E →L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ)
    (v : Fin (l + 1) → E) :
    alternatizeUncurryFin (a.smulRight ψ) v =
      wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) a) ψ
        (v ∘ Fin.cast (show 1 + l = l + 1 by omega)) := by
  -- On `ℝ`, scalar multiplication is multiplication, the pairing of the real wedge.
  rw [alternatizeUncurryFin_smulRight_apply, wedge_def, ContinuousLinearMap.lsmul_eq_mul]

/-- **The wedge of a one-form with a form, on vectors.** For a one-form `a`, an `l`-form `ψ` and a
continuous bilinear pairing `μ` of their values,
`(a ∧ ψ)(v₀, …, vₗ) = ∑ⱼ (-1)ʲ μ (a(vⱼ), ψ(v₀, …, v̂ⱼ, …, vₗ))`. The degree `1 + l` of the wedge
is identified with `l + 1` by `Fin.cast`. -/
theorem pairedWedge_apply_eq_sum (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (a : E [⋀^Fin 1]→L[ℝ] F₁)
    (ψ : E [⋀^Fin l]→L[ℝ] F₂) (v : Fin (l + 1) → E) :
    pairedWedge μ μ.continuous₂ a ψ (v ∘ Fin.cast (Nat.add_comm 1 l)) =
      ∑ j : Fin (l + 1), (-1 : ℤ) ^ (j : ℕ) • μ (a ![v j]) (ψ (j.removeNth v)) := by
  obtain ⟨a, rfl⟩ := (ofSubsingleton ℝ E F₁ (0 : Fin 1)).surjective a
  rw [← alternatizeUncurryFin_compContinuousAlternatingMapCLM_flip_comp_apply,
    alternatizeUncurryFin_apply]
  simp

/-- **The wedge of a two-form and a one-form, evaluated**: for a bilinear map `μ`,
`(φ ∧ ψ)(u, v, w) = μ(φ(u, v), ψ(w)) - μ(φ(u, w), ψ(v)) + μ(φ(v, w), ψ(u))`. -/
theorem pairedWedge_apply_two_one (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : E [⋀^Fin 2]→L[ℝ] F₁)
    (ψ : E [⋀^Fin 1]→L[ℝ] F₂) (u v w : E) :
    pairedWedge μ μ.continuous₂ φ ψ ![u, v, w] =
      μ (φ ![u, v]) (ψ ![w]) - μ (φ ![u, w]) (ψ ![v]) + μ (φ ![v, w]) (ψ ![u]) := by
  have h₀ : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  -- Exchange the two factors and expand the wedge with the one-form on the left.
  rw [pairedWedge_flip_of_forall_apply_eq μ μ.continuous₂ μ.flip μ.flip.continuous₂
    fun _ _ ↦ rfl, pairedWedge_apply_eq_sum, Fin.sum_univ_three, h₀, h₁, h₂]
  simp
  module

/-- **The wedge of a one-form and a two-form, evaluated**: for a bilinear map `μ`,
`(φ ∧ ψ)(u, v, w) = μ(φ(u), ψ(v, w)) - μ(φ(v), ψ(u, w)) + μ(φ(w), ψ(u, v))`. -/
theorem pairedWedge_apply_one_two (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (φ : E [⋀^Fin 1]→L[ℝ] F₁)
    (ψ : E [⋀^Fin 2]→L[ℝ] F₂) (u v w : E) :
    pairedWedge μ μ.continuous₂ φ ψ ![u, v, w] =
      μ (φ ![u]) (ψ ![v, w]) - μ (φ ![v]) (ψ ![u, w]) + μ (φ ![w]) (ψ ![u, v]) := by
  have h₀ : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have h := pairedWedge_apply_eq_sum μ φ ψ ![u, v, w]
  rw [Fin.sum_univ_three, h₀, h₁, h₂] at h
  -- The cast of `Fin 3` in `pairedWedge_apply_eq_sum` does not change the vectors.
  refine Eq.trans (congrArg _ ?_) (h.trans ?_)
  · ext i; fin_cases i <;> rfl
  · simp
    module

end ContinuousAlternatingMap
