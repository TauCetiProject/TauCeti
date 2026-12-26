/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Algebra.Group.AutomorphyFactor.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# The alternating form of a factor of automorphy

Let `L` be a subgroup of a real normed space `V`, for instance the period lattice of a complex
torus, and let `J` be a factor of automorphy for the translations of `V` by `L` with nowhere zero
complex values: `J (l + m) z = J l (z + m) * J m z`. In Lean, `J` is a
`TauCeti.AutomorphicBundles.AutomorphyFactor (Multiplicative L) V ℂˣ`. If every `J l` is continuous,
it has a continuous logarithm `J l z = exp (2πi f l z)`, unique up to an integer, and the number

`E l m = (f m (z + l) - f m z) - (f l (z + m) - f l z)`

is an integer which depends neither on the logarithms nor on `z`. This file defines `E`, proves that
it is an alternating bilinear form on `L`, and proves that it is additive in `J` and unchanged when
`J` is replaced by `u (z + l) * J l z * (u z)⁻¹` for a continuous `u`. For the factor of automorphy
of a holomorphic line bundle on a complex torus `V / L`, the form `E` therefore depends only on the
line bundle. It is integral, and defined without choosing a normal form for `J`.

The sign is that of `TauCeti.AppellHumbertData.riemannForm`: see
`TauCeti.AppellHumbertData.riemannForm_coe_eq_alternatingForm`, in
`TauCeti.Analysis.Complex.AppellHumbert.AlternatingForm`.

## Main declarations

* `TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm`: the integral form of a continuous
  factor of automorphy of a subgroup `L ⊆ V`.

## Main results

* `TauCeti.AutomorphicBundles.AutomorphyFactor.coe_alternatingForm_eq`: the formula for the form in
  terms of arbitrary continuous logarithms.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.isAlt_alternatingForm`: it is alternating.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm_mul`,
  `TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm_inv`: it is additive in the factor.
* `TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm_changeFrame`: it is unchanged by a
  continuous change of frame.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §2.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open Complex Multiplicative
open scoped Real

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {V : Type*} [NormedAddCommGroup V] {L : Submodule ℤ V}

/-- The cocycle relation of a factor of automorphy for translations, written additively. -/
theorem apply_ofAdd_add (J : AutomorphyFactor (Multiplicative L) V ℂˣ) (l m : L) (z : V) :
    J (ofAdd (l + m)) z = J (ofAdd l) (z + m) * J (ofAdd m) z := by
  rw [ofAdd_add, J.map_mul, ofAdd_smul, Submodule.vadd_def, vadd_eq_add, add_comm (m : V) z]

variable [NormedSpace ℝ V]

/-- A continuous map from a real normed space to `ℂˣ` has a continuous logarithm, normalized as
`exp (2πi f)`. -/
theorem _root_.Continuous.exists_continuous_exp_two_pi_mul_I_eq {u : V → ℂˣ}
    (hu : Continuous fun z ↦ (u z : ℂ)) :
    ∃ f : V → ℂ, Continuous f ∧ ∀ z, exp (2 * π * I * f z) = u z := by
  obtain ⟨g, hg, hgu⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    ((convex_univ (𝕜 := ℝ) (E := V)).isSimplyConnected Set.univ_nonempty) isOpen_univ
    hu.continuousOn (by simp)
  refine ⟨fun z ↦ (2 * π * I)⁻¹ * g z, continuous_const.mul (continuousOn_univ.1 hg), fun z ↦ ?_⟩
  rw [mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact hgu (Set.mem_univ z)

/-- Two continuous functions on a real normed space with the same exponential `exp (2πi f)` differ
by an integer. -/
theorem _root_.Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq {f g : V → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, exp (2 * π * I * f z) = exp (2 * π * I * g z)) : ∃ n : ℤ, ∀ z, g z = f z + n := by
  obtain ⟨n, hn⟩ := exists_int_forall_eq_add_of_exp_eq (u := fun z ↦ 2 * π * I * f z)
    (v := fun z ↦ 2 * π * I * g z) (by fun_prop) (by fun_prop) h
  refine ⟨n, fun z ↦ mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
  rw [hn z]
  ring

variable (J J' : AutomorphyFactor (Multiplicative L) V ℂˣ)

/-- **Logarithms of a factor of automorphy** form a cocycle up to integers: if `f`, `g` and `h` are
continuous logarithms of `J l`, `J m` and `J (l + m)`, then `h z - f (z + m) - g z` is a constant
integer. -/
theorem exists_int_forall_log_add_eq {l m : L} {f g h : V → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (hfJ : ∀ z, exp (2 * π * I * f z) = J (ofAdd l) z)
    (hgJ : ∀ z, exp (2 * π * I * g z) = J (ofAdd m) z)
    (hhJ : ∀ z, exp (2 * π * I * h z) = J (ofAdd (l + m)) z) :
    ∃ n : ℤ, ∀ z, h z = f (z + m) + g z + n :=
  Continuous.exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq
    (f := fun z ↦ f (z + m) + g z) (by fun_prop) hh fun z ↦ by
      rw [mul_add, exp_add, hfJ, hgJ, hhJ, J.apply_ofAdd_add, Units.val_mul]

private theorem exists_alternatingForm (hJ : ∀ g, Continuous fun z ↦ (J g z : ℂ)) :
    ∃ E : LinearMap.BilinForm ℤ L, ∀ (l m : L) (f g : V → ℂ), Continuous f → Continuous g →
      (∀ z, exp (2 * π * I * f z) = J (ofAdd l) z) →
      (∀ z, exp (2 * π * I * g z) = J (ofAdd m) z) →
      ∀ z, (E l m : ℂ) = (g (z + l) - g z) - (f (z + m) - f z) := by
  choose f hf hfJ using fun l : L ↦ (hJ (ofAdd l)).exists_continuous_exp_two_pi_mul_I_eq
  choose n hn using fun l m : L ↦ J.exists_int_forall_log_add_eq (hf l) (hf m) (hf (l + m))
    (hfJ l) (hfJ m) (hfJ (l + m))
  -- The form of the chosen logarithms.
  have he (l m : L) (z : V) :
      ((n l m - n m l : ℤ) : ℂ) = (f m (z + l) - f m z) - (f l (z + m) - f l z) := by
    have h := hn m l z
    rw [add_comm m l, hn l m z] at h
    push_cast
    linear_combination h
  have hadd (l l' m : L) : n (l + l') m - n m (l + l') =
      (n l m - n m l) + (n l' m - n m l') := by
    have h : ((n (l + l') m - n m (l + l') : ℤ) : ℂ) =
        ((n l m - n m l : ℤ) : ℂ) + ((n l' m - n m l' : ℤ) : ℂ) := by
      rw [he _ _ 0, he l m (0 + l'), he l' m 0, hn l l' 0, hn l l' (0 + m)]
      simp only [Submodule.coe_add, zero_add, add_comm (m : V) (l' : V), add_comm (l : V) (l' : V)]
      ring
    exact_mod_cast h
  refine ⟨(AddMonoidHom.mk' (fun l ↦ (AddMonoidHom.mk' (fun m ↦ n l m - n m l) fun m m' ↦ by
      linear_combination -(hadd m m' l)).toIntLinearMap) fun l l' ↦ by
        ext m; exact hadd l l' m).toIntLinearMap, fun l m g g' hg hg' hgJ hgJ' z ↦ ?_⟩
  -- Other logarithms differ from the chosen ones by constants.
  obtain ⟨a, ha⟩ := (hf l).exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq hg
    fun z ↦ (hfJ l z).trans (hgJ z).symm
  obtain ⟨b, hb⟩ := (hf m).exists_int_forall_eq_add_of_exp_two_pi_mul_I_eq hg'
    fun z ↦ (hfJ m z).trans (hgJ' z).symm
  refine (he l m z).trans ?_
  rw [ha, ha, hb, hb]
  ring

/-- **The alternating form of a factor of automorphy** `J` with continuous values, for the
translations of a real normed space `V` by a subgroup `L`. If `J l z = exp (2πi f l z)` with `f l`
continuous, it is `E l m = (f m (z + l) - f m z) - (f l (z + m) - f l z)`, for every `z`: see
`TauCeti.AutomorphicBundles.AutomorphyFactor.coe_alternatingForm_eq`. -/
noncomputable def alternatingForm (hJ : ∀ g, Continuous fun z ↦ (J g z : ℂ)) :
    LinearMap.BilinForm ℤ L :=
  (J.exists_alternatingForm hJ).choose

variable {J J'} (hJ : ∀ g, Continuous fun z ↦ (J g z : ℂ))
  (hJ' : ∀ g, Continuous fun z ↦ (J' g z : ℂ))

/-- **The alternating form in terms of logarithms.** For all continuous logarithms `f` of `J l` and
`g` of `J m`, and every `z`, the form is `E l m = (g (z + l) - g z) - (f (z + m) - f z)`. -/
theorem coe_alternatingForm_eq {l m : L} {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfJ : ∀ z, exp (2 * π * I * f z) = J (ofAdd l) z)
    (hgJ : ∀ z, exp (2 * π * I * g z) = J (ofAdd m) z) (z : V) :
    (J.alternatingForm hJ l m : ℂ) = (g (z + l) - g z) - (f (z + m) - f z) :=
  (J.exists_alternatingForm hJ).choose_spec l m f g hf hg hfJ hgJ z

/-- The alternating form of a factor of automorphy is alternating. -/
theorem isAlt_alternatingForm : (J.alternatingForm hJ).IsAlt := fun l ↦ by
  obtain ⟨f, hf, hfJ⟩ := (hJ (ofAdd l)).exists_continuous_exp_two_pi_mul_I_eq
  have h := coe_alternatingForm_eq hJ hf hf hfJ hfJ 0
  rw [sub_self] at h
  exact_mod_cast h

/-- The alternating form of a product of factors of automorphy is the sum of their forms. -/
theorem alternatingForm_mul (hJJ' : ∀ g, Continuous fun z ↦ ((J * J') g z : ℂ)) :
    (J * J').alternatingForm hJJ' = J.alternatingForm hJ + J'.alternatingForm hJ' := by
  ext l m
  obtain ⟨f, hf, hfJ⟩ := (hJ (ofAdd l)).exists_continuous_exp_two_pi_mul_I_eq
  obtain ⟨g, hg, hgJ⟩ := (hJ (ofAdd m)).exists_continuous_exp_two_pi_mul_I_eq
  obtain ⟨f', hf', hfJ'⟩ := (hJ' (ofAdd l)).exists_continuous_exp_two_pi_mul_I_eq
  obtain ⟨g', hg', hgJ'⟩ := (hJ' (ofAdd m)).exists_continuous_exp_two_pi_mul_I_eq
  have h := coe_alternatingForm_eq (l := l) (m := m) hJJ' (hf.add hf') (hg.add hg')
    (fun z ↦ by simp [mul_add, exp_add, hfJ, hfJ']) (fun z ↦ by simp [mul_add, exp_add, hgJ, hgJ'])
    0
  have h₁ := coe_alternatingForm_eq hJ hf hg hfJ hgJ 0
  have h₂ := coe_alternatingForm_eq hJ' hf' hg' hfJ' hgJ' 0
  simp only [Pi.add_apply] at h
  have h₃ : ((J * J').alternatingForm hJJ' l m : ℂ) =
      J.alternatingForm hJ l m + J'.alternatingForm hJ' l m := by
    linear_combination h - h₁ - h₂
  exact_mod_cast h₃

/-- A continuous change of frame does not change the alternating form of a factor of automorphy. -/
theorem alternatingForm_changeFrame {u : V → ℂˣ} (hu : Continuous fun z ↦ (u z : ℂ))
    (hJu : ∀ g, Continuous fun z ↦ (J.changeFrame u g z : ℂ)) :
    (J.changeFrame u).alternatingForm hJu = J.alternatingForm hJ := by
  ext l m
  obtain ⟨v, hv, hvu⟩ := hu.exists_continuous_exp_two_pi_mul_I_eq
  obtain ⟨f, hf, hfJ⟩ := (hJ (ofAdd l)).exists_continuous_exp_two_pi_mul_I_eq
  obtain ⟨g, hg, hgJ⟩ := (hJ (ofAdd m)).exists_continuous_exp_two_pi_mul_I_eq
  -- Logarithms of the new factor.
  have hlog {k : L} {w : V → ℂ} (hw : ∀ z, exp (2 * π * I * w z) = J (ofAdd k) z) (z : V) :
      exp (2 * π * I * (v (z + k) + w z - v z)) = J.changeFrame u (ofAdd k) z := by
    rw [mul_sub, mul_add, exp_sub, exp_add, hvu, hvu, hw, changeFrame_apply, ofAdd_smul,
      Submodule.vadd_def, vadd_eq_add, add_comm (k : V) z]
    simp [div_eq_mul_inv]
  have h := coe_alternatingForm_eq hJu (f := fun z ↦ v (z + l) + f z - v z)
    (g := fun z ↦ v (z + m) + g z - v z) (by fun_prop) (by fun_prop) (hlog hfJ) (hlog hgJ) 0
  have h₁ := coe_alternatingForm_eq hJ hf hg hfJ hgJ 0
  have h₂ : ((J.changeFrame u).alternatingForm hJu l m : ℂ) = J.alternatingForm hJ l m := by
    rw [h, h₁, add_right_comm (0 : V) (m : V) (l : V)]
    ring
  exact_mod_cast h₂

/-- The alternating form of the trivial factor of automorphy is zero. -/
@[simp]
theorem alternatingForm_one
    (h : ∀ g, Continuous fun z ↦ ((1 : AutomorphyFactor (Multiplicative L) V ℂˣ) g z : ℂ)) :
    (1 : AutomorphyFactor (Multiplicative L) V ℂˣ).alternatingForm h = 0 := by
  ext l m
  have h₁ := coe_alternatingForm_eq (l := l) (m := m) h (f := 0) (g := 0) continuous_const
    continuous_const (by simp) (by simp) 0
  simp only [Pi.zero_apply, sub_self] at h₁
  exact_mod_cast h₁

/-- The alternating form of the inverse of a factor of automorphy is the negative of its form. -/
theorem alternatingForm_inv (hJi : ∀ g, Continuous fun z ↦ (J⁻¹ g z : ℂ)) :
    J⁻¹.alternatingForm hJi = -J.alternatingForm hJ := by
  have hm : J⁻¹ * J = 1 := inv_mul_cancel J
  have h := alternatingForm_mul hJi hJ fun g ↦ by
    simp only [hm, one_apply, continuous_const]
  have h₁ {K : AutomorphyFactor (Multiplicative L) V ℂˣ} (hK : K = 1)
      (hKc : ∀ g, Continuous fun z ↦ (K g z : ℂ)) : K.alternatingForm hKc = 0 := by
    subst hK
    exact alternatingForm_one _
  rw [h₁ hm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end TauCeti.AutomorphicBundles.AutomorphyFactor
