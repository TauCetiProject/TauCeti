/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.AlternatingForm
public import TauCeti.Analysis.Complex.AppellHumbert.Hermitian
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Complex.AppellHumbert.Proportional
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.ContinuousLog.SimplyConnected
import TauCeti.Analysis.Complex.LatticeCocycle
import TauCeti.Analysis.Complex.LatticeFactor.Invariant
import TauCeti.GroupTheory.GroupExtension.Of.Symmetric

/-!
# The Appell–Humbert theorem for factors of automorphy

Let `L` be a full lattice in a finite-dimensional complex vector space `V`. A holomorphic factor of
automorphy of `L` is a family of nowhere zero entire functions `J l`, for `l ∈ L`, with
`J (l + m) z = J l (z + m) * J m z`; it defines a holomorphic line bundle on the complex torus
`V / L`. Factors `J` and `u (z + l) * J l z * (u z)⁻¹`, for a nowhere zero entire function `u`,
define isomorphic line bundles. This file proves the **Appell–Humbert theorem**: every holomorphic
factor of automorphy is equivalent, in this sense, to that of a unique Hermitian Appell–Humbert
datum `(H, χ)`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.existsUnique_isHermitian_and_eq_changeFrame`). The
Hermitian data and the equivalence classes of factors form isomorphic groups
(`TauCeti.AppellHumbertData.hermitianMulEquiv`).

For arbitrary Appell–Humbert data, the factors of `D` and `D'` are equivalent if and only if `D` and
`D'` have the same Riemann form and the same semicharacter
(`TauCeti.AppellHumbertData.exists_automorphyFactor_eq_changeFrame_iff`).

The statements are about factors of automorphy. That every holomorphic line bundle on `V / L` comes
from one is a separate theorem, which uses the triviality of holomorphic line bundles on `V`, and it
is not proved here.

## Proof

The alternating form of a factor `J` is of Hodge type `(1,1)`
(`TauCeti.AutomorphicBundles.AutomorphyFactor.realForm_alternatingForm_I_smul`), so it is the
Riemann form of a Hermitian datum, and the quotient `K` of `J` by the factor of that datum has
alternating form zero. The logarithms of `K` are, after subtraction of constants, an additive
cocycle of entire functions, which is a homomorphism up to a coboundary
(`Submodule.exists_differentiable_forall_eq_add_sub_add_of_cocycle`). So `K` is equivalent to a
character of `L` with values in `ℂˣ`, and the exponential of a complex linear form makes the
character unitary. For uniqueness, a change of frame between the factors of `D` and `D'` is a theta
function of `D' - D` without zeros, so `D` and `D'` have the same Riemann form and the same
semicharacter (`TauCeti.AppellHumbertData.eq_exp_mul_of_mem_thetaSpace_sub`).

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1 and 2.2.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open Complex Module Multiplicative
open scoped Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

/-! ### Topologically trivial factors -/

namespace AutomorphicBundles.AutomorphyFactor

/-- The logarithms of a holomorphic factor of automorphy with alternating form zero are the
increments of an entire function, up to constants. The constants are additive in `l` up to
integers. -/
private theorem exists_log_eq_add_sub_add [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {K : AutomorphyFactor (Multiplicative L) V ℂˣ}
    (hK : ∀ g, Differentiable ℂ fun z ↦ (K g z : ℂ))
    (hK₀ : K.alternatingForm (fun g ↦ (hK g).continuous) = 0) :
    ∃ (v : V → ℂ) (t : L → ℂ), Differentiable ℂ v ∧
      (∀ (l : L) (z : V), (K (ofAdd l) z : ℂ) = exp (2 * π * I * (v (z + l) - v z + t l))) ∧
      ∀ l m, ∃ n : ℤ, t (l + m) = t l + t m + n := by
  choose f hf hfK using fun l : L ↦
    (hK (ofAdd l)).exists_differentiable_exp_two_pi_mul_I_eq fun _ ↦ Units.ne_zero _
  choose n hn using fun l m : L ↦ K.exists_int_forall_log_add_eq (hf l).continuous
    (hf m).continuous (hf (l + m)).continuous (hfK l) (hfK m) (hfK (l + m))
  -- The defects `n l m` form a cocycle, which is symmetric because the alternating form vanishes.
  let _ : SMul (Multiplicative L) ℂ := ⟨fun _ c ↦ c⟩
  have htriv (g : Multiplicative L) (c : ℂ) : g • c = c := rfl
  let F : Multiplicative L × Multiplicative L → ℂ := fun p ↦ n p.1.toAdd p.2.toAdd
  have hF : groupCohomology.IsCocycle₂ F := fun a b c ↦ by
    obtain ⟨l, rfl⟩ := ofAdd.surjective a
    obtain ⟨m, rfl⟩ := ofAdd.surjective b
    obtain ⟨k, rfl⟩ := ofAdd.surjective c
    have h₁ := hn (l + m) k 0
    have h₂ : f (l + m + k) 0 = f l (0 + k + m) + f (m + k) 0 + n l (m + k) := by
      rw [add_assoc l m k, hn l (m + k) 0, Submodule.coe_add, add_comm (m : V) k, ← add_assoc]
    have h₃ := hn l m (0 + k)
    have h₄ := hn m k 0
    simp only [F, htriv, toAdd_mul, toAdd_ofAdd]
    linear_combination h₂ - h₁ - h₃ + h₄
  have hsymm (a b) : F (a, b) = F (b, a) := by
    obtain ⟨l, rfl⟩ := ofAdd.surjective a
    obtain ⟨m, rfl⟩ := ofAdd.surjective b
    have h := coe_alternatingForm_eq (fun g ↦ (hK g).continuous) (hf l).continuous
      (hf m).continuous (hfK l) (hfK m) 0
    have h₁ := hn l m 0
    have h₂ := hn m l 0
    rw [hK₀, LinearMap.zero_apply, LinearMap.zero_apply, Int.cast_zero] at h
    rw [add_comm m l] at h₂
    simp only [F, toAdd_ofAdd]
    linear_combination h₂ - h₁ - h
  obtain ⟨x, hx⟩ := isCoboundary₂_of_isCocycle₂_of_symm htriv hF hsymm
  have hx' (l m : L) : x (ofAdd m) - x (ofAdd (l + m)) + x (ofAdd l) = n l m :=
    hx (ofAdd l) (ofAdd m)
  obtain ⟨v, χ, hv, hvχ⟩ := L.exists_differentiable_forall_eq_add_sub_add_of_cocycle
    (c := fun l z ↦ f l z + x (ofAdd l)) (fun l ↦ (hf l).add_const _) fun l m z ↦ by
      linear_combination hn l m z - hx' l m
  refine ⟨v, fun l ↦ χ l - x (ofAdd l), hv, fun l z ↦ ?_, fun l m ↦ ⟨n l m, ?_⟩⟩
  · rw [← hfK l z]
    congr 2
    linear_combination hvχ l z
  · beta_reduce
    rw [map_add]
    linear_combination hx' l m

/-- An additive real-valued function on a full lattice is the imaginary part of a complex linear
form. -/
private theorem exists_continuousLinearMap_im_eq [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (τ : L →+ ℝ) : ∃ φ : V →L[ℂ] ℂ, ∀ l : L, (φ l).im = τ l := by
  have : FiniteDimensional ℝ V := .complexToReal V
  obtain ⟨ψ, hψ⟩ := τ.exists_continuousLinearMap_eq_on_lattice
  refine ⟨I • StrongDual.extendRCLike (𝕜 := ℂ) ψ, fun l ↦ ?_⟩
  have hre := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ψ (l : V)
  rw [RCLike.re_eq_complex_re] at hre
  rw [_root_.smul_apply, smul_eq_mul, I_mul_im, hre, hψ]

/-- **Topologically trivial holomorphic factors of automorphy are unitary characters, up to a
holomorphic change of frame**: if the alternating form of a holomorphic factor of automorphy `K` of
a full lattice `L` is zero, then `K l z = u (z + l) ψ (l) (u z)⁻¹` for a unitary character `ψ` of
`L` and a nowhere zero entire function `u`. -/
theorem exists_addChar_eq_changeFrame [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {K : AutomorphyFactor (Multiplicative L) V ℂˣ}
    (hK : ∀ g, Differentiable ℂ fun z ↦ (K g z : ℂ))
    (hK₀ : K.alternatingForm (fun g ↦ (hK g).continuous) = 0) :
    ∃ (ψ : AddChar L Circle) (u : V → ℂˣ), Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
      K = (AppellHumbertData.ofAddChar ψ).automorphyFactor.changeFrame u := by
  obtain ⟨v, t, hv, hK', ht⟩ := exists_log_eq_add_sub_add hK hK₀
  -- A complex linear form with the imaginary part of the constants `t` on `L`.
  obtain ⟨φ, hφ⟩ := exists_continuousLinearMap_im_eq (L := L) (AddMonoidHom.mk' (fun l ↦ (t l).im)
    fun l m ↦ by obtain ⟨n, hn⟩ := ht l m; simp [hn])
  have hreal (l : L) : t l = φ l + ((t l - φ l).re : ℝ) := by
    apply Complex.ext
    · simp
    · simpa using (hφ l).symm
  let ψ : AddChar L Circle :=
    { toFun l := Circle.exp (2 * π * (t l - φ l).re)
      map_zero_eq_one' := by
        obtain ⟨n, hn⟩ := ht 0 0
        have h : (t 0 - φ (0 : L)).re = ((-n : ℤ) : ℝ) := by
          rw [add_zero] at hn
          have h₀ : t 0 = -n := by linear_combination -hn
          simp [h₀]
        rw [h, Circle.exp_two_pi_mul_int]
      map_add_eq_mul' l m := by
        obtain ⟨n, hn⟩ := ht l m
        have h : (t (l + m) - φ (l + m : L)).re = (t l - φ l).re + (t m - φ m).re + n := by
          simp [hn]
          ring
        rw [h, mul_add, mul_add, Circle.exp_add, Circle.exp_add, Circle.exp_two_pi_mul_int,
          mul_one] }
  refine ⟨ψ, fun z ↦ .mk0 (exp (2 * π * I * (v z + φ z))) (exp_ne_zero _), ?_, ?_⟩
  · simp only [Units.val_mk0]
    fun_prop
  · ext g z
    obtain ⟨l, rfl⟩ := ofAdd.surjective g
    have hψ : (ψ l : ℂ) = exp (2 * π * I * (t l - φ l)) := by
      rw [show (ψ l : ℂ) = exp ((2 * π * (t l - φ l).re : ℝ) * I) from Circle.coe_exp _]
      congr 1
      push_cast
      linear_combination (-2 * π * I) * hreal l
    rw [changeFrame_apply_ofAdd, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      AppellHumbertData.coe_automorphyFactor_apply, toAdd_ofAdd,
      AppellHumbertData.factor_ofAddChar, Units.val_mk0, Units.val_mk0, hK', hψ, ← exp_neg,
      ← exp_add, ← exp_add, map_add]
    congr 1
    ring

end AutomorphicBundles.AutomorphyFactor

/-! ### Data with equivalent factors -/

open AutomorphicBundles AutomorphyFactor

namespace AppellHumbertData

variable {D D' : AppellHumbertData L}

/-- The factors of automorphy of `D` and `D'` differ by a holomorphic change of frame `u` if and
only if `u` is a theta function of `D' - D`. -/
theorem differentiable_and_automorphyFactor_eq_changeFrame_iff {u : V → ℂˣ} :
    (Differentiable ℂ fun z ↦ (u z : ℂ)) ∧ D'.automorphyFactor = D.automorphyFactor.changeFrame u ↔
      (fun z ↦ (u z : ℂ)) ∈ (D' - D).thetaSpace := by
  rw [mem_thetaSpace_iff]
  refine and_congr_right fun _ ↦ ⟨fun h l z ↦ ?_, fun h ↦ ?_⟩
  · have h₁ := congrArg (fun J : AutomorphyFactor (Multiplicative L) V ℂˣ ↦
      (J (ofAdd l) z : ℂ)) h
    simp only [changeFrame_apply_ofAdd, Units.val_mul, Units.val_inv_eq_inv_val,
      coe_automorphyFactor_apply, toAdd_ofAdd] at h₁
    rw [factor_sub, h₁, div_mul_eq_mul_div, inv_mul_cancel_right₀ (u z).ne_zero,
      mul_div_cancel_right₀ _ (D.factor_ne_zero l z)]
  · ext g z
    obtain ⟨l, rfl⟩ := ofAdd.surjective g
    rw [changeFrame_apply_ofAdd, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      coe_automorphyFactor_apply, coe_automorphyFactor_apply, toAdd_ofAdd, h l z, factor_sub,
      mul_right_comm, mul_inv_cancel_right₀ (u z).ne_zero, div_mul_cancel₀ _ (D.factor_ne_zero l z)]

/-- **Data with the same Riemann form and the same semicharacter have equivalent factors of
automorphy**: they differ by the holomorphic change of frame `exp ((B' (z, z) - B (z, z)) / 2)`. -/
theorem differentiable_exp_and_automorphyFactor_eq_changeFrame
    (hE : D'.riemannForm = D.riemannForm) (hχ : D'.semichar = D.semichar) :
    Differentiable ℂ (fun z ↦ exp ((D'.form z z - D.form z z) / 2)) ∧
      D'.automorphyFactor = D.automorphyFactor.changeFrame
        fun z ↦ .mk0 (exp ((D'.form z z - D.form z z) / 2)) (exp_ne_zero _) := by
  refine (differentiable_and_automorphyFactor_eq_changeFrame_iff
    (u := fun z ↦ .mk0 (exp ((D'.form z z - D.form z z) / 2)) (exp_ne_zero _))).2 ?_
  -- The change of frame corresponds to the theta function `1` of the zero datum.
  have h := exp_mul_mem_thetaSpace (D := 0) (D' := D' - D) (by rw [map_sub, hE, sub_self, map_zero])
    (by rw [semichar_sub, hχ, div_self', semichar_zero]) (f := 1)
    ((mem_thetaSpace_iff _).2 ⟨by fun_prop, fun l z ↦ by simp⟩)
  simpa using h

/-- **When Appell–Humbert data define isomorphic line bundles.** The factors of automorphy of two
data for a full lattice differ by a holomorphic change of frame if and only if the data have the
same Riemann form and the same semicharacter. -/
theorem exists_automorphyFactor_eq_changeFrame_iff [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
      D'.automorphyFactor = D.automorphyFactor.changeFrame u) ↔
      D'.riemannForm = D.riemannForm ∧ D'.semichar = D.semichar := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hE, hχ⟩ ↦
    ⟨fun z ↦ .mk0 (exp ((D'.form z z - D.form z z) / 2)) (exp_ne_zero _),
      differentiable_exp_and_automorphyFactor_eq_changeFrame hE hχ⟩⟩
  obtain ⟨hE, hχ, -⟩ := eq_exp_mul_of_mem_thetaSpace_sub
    (differentiable_and_automorphyFactor_eq_changeFrame_iff.1 hu) fun z ↦ (u z).ne_zero
  exact ⟨hE.symm, hχ.symm⟩

end AppellHumbertData

/-! ### The Appell–Humbert theorem -/

section Theorem

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The Appell–Humbert theorem for factors of automorphy.** Let `L` be a full lattice in a
finite-dimensional complex vector space `V`. Every holomorphic factor of automorphy `J` of `L` with
values in `ℂˣ` is the factor `χ (l) exp (π H (z, l) + π H (l, l) / 2)` of a unique Hermitian
Appell–Humbert datum `(H, χ)`, up to a holomorphic change of frame. -/
theorem AutomorphicBundles.AutomorphyFactor.existsUnique_isHermitian_and_eq_changeFrame
    {J : AutomorphyFactor (Multiplicative L) V ℂˣ}
    (hJ : ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)) :
    ∃! D : AppellHumbertData L, D.IsHermitian ∧
      ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
        J = D.automorphyFactor.changeFrame u := by
  have hJc (g) := (hJ g).continuous
  obtain ⟨D, hD, hDE⟩ := AppellHumbertData.exists_isHermitian_riemannForm_eq
    (isAlt_alternatingForm hJc) (realForm_alternatingForm_I_smul hJ)
  -- The quotient of `J` by the factor of `D` has alternating form zero.
  have hDf := D.differentiable_automorphyFactor
  have hDi (g) : Differentiable ℂ fun z ↦ (D.automorphyFactor⁻¹ g z : ℂ) := by
    simp only [inv_apply, Units.val_inv_eq_inv_val]
    exact (hDf g).inv fun z ↦ Units.ne_zero _
  have hK (g) : Differentiable ℂ fun z ↦ ((J * D.automorphyFactor⁻¹) g z : ℂ) := by
    simp only [mul_apply, Units.val_mul]
    exact (hJ g).mul (hDi g)
  have hE : D.automorphyFactor.alternatingForm (fun g ↦ (hDf g).continuous) =
      J.alternatingForm hJc := by
    ext l m
    have h := D.riemannForm_coe_eq_alternatingForm l m
    rw [hDE, ComplexTorus.realForm_coe] at h
    exact_mod_cast h.symm
  obtain ⟨ψ, u, hu, hKu⟩ := exists_addChar_eq_changeFrame hK <| by
    rw [alternatingForm_mul hJc fun g ↦ (hDi g).continuous,
      alternatingForm_inv fun g ↦ (hDf g).continuous, hE, add_neg_cancel]
  have hD' : (D + .ofAddChar ψ).IsHermitian :=
    AppellHumbertData.isHermitian_iff.2 fun x y ↦ by
      rw [AppellHumbertData.form_add_ofAddChar, hD.conj_form_apply]
  have hJu : J = (D + .ofAddChar ψ).automorphyFactor.changeFrame u := by
    rw [← inv_mul_cancel_right J D.automorphyFactor, hKu]
    ext g z
    simp only [mul_apply, changeFrame_apply, AppellHumbertData.automorphyFactor_add, Units.val_mul]
    ring
  refine ⟨D + .ofAddChar ψ, ⟨hD', u, hu, hJu⟩, fun A ⟨hA, w, hw, hJw⟩ ↦ ?_⟩
  obtain ⟨hr, hs⟩ := AppellHumbertData.exists_automorphyFactor_eq_changeFrame_iff.1
    ⟨w⁻¹ * u, by
      simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      exact (hw.inv fun z ↦ (w z).ne_zero).mul hu, by
      rw [← changeFrame_changeFrame, ← hJu, hJw, changeFrame_changeFrame, inv_mul_cancel,
        changeFrame_one]⟩
  exact hA.ext hD' hr hs

end Theorem

/-! ### The group of factors of automorphy up to equivalence -/

variable (L) in
/-- The group of holomorphic factors of automorphy of `L` with values in `ℂˣ`. -/
def AutomorphicBundles.AutomorphyFactor.holomorphicSubgroup :
    Subgroup (AutomorphyFactor (Multiplicative L) V ℂˣ) where
  carrier := {J | ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ)}
  one_mem' _ := by simp
  mul_mem' hJ hJ' g := by
    simp only [mul_apply, Units.val_mul]
    exact (hJ g).mul (hJ' g)
  inv_mem' hJ g := by
    simp only [inv_apply, Units.val_inv_eq_inv_val]
    exact (hJ g).inv fun z ↦ Units.ne_zero _

/-- A factor of automorphy belongs to the holomorphic factors if and only if its values are entire
functions. -/
@[simp]
theorem AutomorphicBundles.AutomorphyFactor.mem_holomorphicSubgroup
    {J : AutomorphyFactor (Multiplicative L) V ℂˣ} :
    J ∈ holomorphicSubgroup L ↔ ∀ g, Differentiable ℂ fun z ↦ (J g z : ℂ) := Iff.rfl

variable (L) in
/-- The holomorphic coboundaries `u (z + l) (u z)⁻¹`, for nowhere zero entire functions `u`, among
the holomorphic factors of automorphy of `L`. -/
def AutomorphicBundles.AutomorphyFactor.holomorphicCoboundaries :
    Subgroup (holomorphicSubgroup L) where
  carrier := {J | ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
    (J : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame 1 u}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro J J' ⟨u, hu, hJ⟩ ⟨u', hu', hJ'⟩
    refine ⟨u * u', by simp only [Pi.mul_apply, Units.val_mul]; exact hu.mul hu', ?_⟩
    ext g z
    simp only [Subgroup.coe_mul, hJ, hJ', mul_apply, changeFrame_apply, one_apply, Pi.mul_apply,
      Units.val_mul, Units.val_one, mul_inv]
    ring
  inv_mem' := by
    rintro J ⟨u, hu, hJ⟩
    refine ⟨u⁻¹, by
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      exact hu.inv fun z ↦ (u z).ne_zero, ?_⟩
    ext g z
    simp [hJ, mul_comm]

/-- A holomorphic factor of automorphy is a coboundary if and only if it is a holomorphic change of
frame of the trivial factor. -/
@[simp]
theorem AutomorphicBundles.AutomorphyFactor.mem_holomorphicCoboundaries
    {J : holomorphicSubgroup L} :
    J ∈ holomorphicCoboundaries L ↔ ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
      (J : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame 1 u := Iff.rfl

/-- Two holomorphic factors of automorphy have the same class modulo coboundaries if and only if
they differ by a holomorphic change of frame. -/
theorem AutomorphicBundles.AutomorphyFactor.mk_eq_mk_iff_exists_changeFrame
    {J J' : holomorphicSubgroup L} :
    (J : holomorphicSubgroup L ⧸ holomorphicCoboundaries L) = J' ↔
      ∃ u : V → ℂˣ, Differentiable ℂ (fun z ↦ (u z : ℂ)) ∧
        (J' : AutomorphyFactor (Multiplicative L) V ℂˣ) = changeFrame J u := by
  rw [QuotientGroup.eq]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  have h : changeFrame (J : AutomorphyFactor (Multiplicative L) V ℂˣ) u =
      (J : AutomorphyFactor (Multiplicative L) V ℂˣ) * changeFrame 1 u := by
    ext g z
    simp only [changeFrame_apply, mul_apply, one_apply, Units.val_mul, Units.val_one]
    ring
  rw [h, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_iff_eq_mul]

variable (L) in
/-- The homomorphism from the Hermitian Appell–Humbert data for `L` to the holomorphic factors of
automorphy modulo coboundaries. -/
private noncomputable def AppellHumbertData.hermitianHom :
    Multiplicative (hermitianSubgroup L) →*
      holomorphicSubgroup L ⧸ holomorphicCoboundaries L :=
  (QuotientGroup.mk' _).comp <| MonoidHom.mk'
    (fun D ↦ ⟨(D.toAdd : AppellHumbertData L).automorphyFactor,
      AppellHumbertData.differentiable_automorphyFactor _⟩)
    fun D D' ↦ Subtype.ext <| by simp

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

variable (L) in
private theorem AppellHumbertData.bijective_hermitianHom :
    Function.Bijective (hermitianHom L) := by
  refine ⟨fun D D' h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hE, hχ⟩ :=
      exists_automorphyFactor_eq_changeFrame_iff.1 (mk_eq_mk_iff_exists_changeFrame.1 h)
    exact Multiplicative.toAdd.injective
      (Subtype.ext ((mem_hermitianSubgroup.1 D.toAdd.property).ext
        (mem_hermitianSubgroup.1 D'.toAdd.property) hE.symm hχ.symm))
  · obtain ⟨J, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨D, ⟨hD, hJ⟩, -⟩ := existsUnique_isHermitian_and_eq_changeFrame
      (mem_holomorphicSubgroup.1 J.property)
    exact ⟨.ofAdd ⟨D, mem_hermitianSubgroup.2 hD⟩, mk_eq_mk_iff_exists_changeFrame.2 hJ⟩

variable (L) in
/-- **The Appell–Humbert theorem, as an isomorphism of groups.** For a full lattice `L` in a
finite-dimensional complex vector space, the Hermitian Appell–Humbert data `(H, χ)` form a group
isomorphic to the holomorphic factors of automorphy of `L` modulo the coboundaries of nowhere zero
entire functions. A datum corresponds to the class of its factor of automorphy
(`TauCeti.AppellHumbertData.hermitianMulEquiv_ofAdd`). -/
noncomputable def AppellHumbertData.hermitianMulEquiv :
    Multiplicative (hermitianSubgroup L) ≃*
      holomorphicSubgroup L ⧸ holomorphicCoboundaries L :=
  .ofBijective (hermitianHom L) (bijective_hermitianHom L)

/-- The class of a Hermitian datum is that of its factor of automorphy. -/
@[simp]
theorem AppellHumbertData.hermitianMulEquiv_ofAdd (D : hermitianSubgroup L) :
    hermitianMulEquiv L (.ofAdd D) =
      QuotientGroup.mk (⟨(D : AppellHumbertData L).automorphyFactor,
        mem_holomorphicSubgroup.2 (differentiable_automorphyFactor _)⟩ :
          holomorphicSubgroup L) := (rfl)

end TauCeti
