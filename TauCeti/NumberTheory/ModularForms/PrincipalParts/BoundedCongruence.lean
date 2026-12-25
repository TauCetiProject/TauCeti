/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Bounded weak forms with a congruence kernel and their Sturm key

Let `ρ : SL₂(ℤ) → GL_ι(ℂ)` be a finite-dimensional representation whose kernel contains the
principal congruence subgroup `Γ(n)`, `n ≠ 0`, let `η` be an exponent for `ρ`, so that
`ρ(T) = diag (exp (2πi η_j))`, and let `N : ι → ℕ` be pole bounds. This file shows that the space
`W_N = boundedWeakForms k ρ η hη N` of weak forms `F` of weight `k` whose coefficients in the
gauge `η` vanish below `-N j` in every component `j` is finite-dimensional, with an explicit
bound on its dimension, and so is the kernel of the principal-part map `P_η`.

Since `T ^ n ∈ Γ(n)` acts trivially, `n η_j` is an integer
(`IsExponent.exists_natCast_mul_eq_intCast`) and every component `F_j` is a scalar weak form
of weight `k` on `Γ(n)` (`IsVectorWeakForm.isWeakForm_apply`). Fix `m : ℕ` with
`N j ≤ m + Re η_j` for every `j`. In `q_n = exp (2πi τ / n)` the component `F_j` has no
coefficient below `-m n`, while `Δᵐ` has order `m n`; so `Δᵐ F_j` is bounded at `i∞`. Since
`(Δᵐ F_j) ∣[k + 12 m] g` is a linear combination of the `Δᵐ F_l` for every `g ∈ SL₂(ℤ)`, it is
bounded at every cusp, hence a modular form of weight `K = k + 12 m` on `Γ(n)`
(`clearedForm`). A single `m` clears every member of `W_N`, so this is a linear map.

Recording the first `B + 1` coefficients of each `Δᵐ F_j`, where
`B = ⌊max 0 (K [SL₂(ℤ) : Γ(n)]) / 12⌋` is the Sturm bound, gives the linear map
`sturmKey : W_N → (ι → Fin (B + 1) → ℂ)`. By the Sturm bound and since `Δ` has no zeros on `ℍ`,
it is injective (`sturmKey_injective`), so `dim W_N ≤ |ι| (B + 1)`
(`finrank_boundedWeakForms_le`), and `LinearEquiv.ofInjective` identifies `W_N` with the range
of the key, which can be a proper subspace. Since `ker P_η ⊆ W_0`, the kernel of `P_η` is
finite-dimensional (`finiteDimensional_ker_gaugePrincipalMap`).

## Main declarations

* `TauCeti.PrincipalPartsOfVectorValuedModularForms.clearedForm`: `F ↦ Δᵐ F_j` as a linear map
  from `W_N` to modular forms of weight `k + 12 m` on `Γ(n)`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.sturmKey`: the Sturm coefficients of the
  `Δᵐ F_j`; `sturmKey_apply` computes it from the Laurent expansions in `q_n`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.sturmKey_injective`: the key determines the
  weak form.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.finrank_boundedWeakForms_le`:
  `dim W_N ≤ |ι| (B + 1)`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.finiteDimensional_ker_gaugePrincipalMap`:
  `ker P_η` is finite-dimensional.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §§2–3.
* J. Sturm, *On the congruence of modular forms*, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
-/

public noncomputable section

open UpperHalfPlane TauCeti.UpperHalfPlane Function Filter Complex Matrix Module Asymptotics
open CongruenceSubgroup
open scoped MatrixGroups Manifold Real

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {n : ℕ}

/-! ### Exponents and components on a congruence kernel -/

/-- If `Γ(n)` acts trivially, so does `T ^ n`. -/
private theorem map_T_pow_eq_one (hker : ∀ γ ∈ Γ(n), ρ γ = 1) : ρ (ModularGroup.T ^ n) = 1 :=
  hker _ (by simpa using ModularGroup_T_pow_mem_Gamma n n dvd_rfl)

/-- `Δᵐ` is a weak form of weight `12 m` on every subgroup. -/
private theorem isWeakForm_discriminant_pow (Γ : Subgroup SL(2, ℤ)) (m : ℕ) :
    IsWeakForm Γ (12 * m) (ModularForm.discriminant ^ m) := by
  rw [mul_comm]
  exact (isWeakForm_discriminant.pow m).mono le_top

/-- If `ρ(T) ^ n = 1`, then `n` times every exponent is an integer. -/
theorem IsExponent.exists_natCast_mul_eq_intCast {η : ι → ℂ} (hη : IsExponent ρ η)
    (hT : ρ (ModularGroup.T ^ n) = 1) (j : ι) : ∃ L : ℤ, (n : ℂ) * η j = L := by
  have h := congrArg (fun g : GL ι ℂ ↦ (g : Matrix ι ι ℂ) j j) hT
  simp only [map_pow, Units.val_pow_eq_pow_val, isExponent_iff.mp hη,
    diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Units.val_one, one_apply_eq,
    Complex.exp_two_pi_mul_I_mul_pow, mul_assoc (2 * π * I)] at h
  exact Complex.exp_two_pi_mul_I_mul_eq_one_iff.mp h

namespace IsVectorWeakForm

variable {F : ℍ → ι → ℂ}

/-- If `ρ(T) ^ n = 1`, every component of a weak form has period `n`. -/
theorem periodic_apply (hF : IsVectorWeakForm k ρ F) (hT : ρ (ModularGroup.T ^ n) = 1) (j : ι) :
    Periodic ((fun τ ↦ F τ j) ∘ ofComplex) ((n : ℝ) : ℂ) := by
  rw [periodic_comp_ofComplex_iff]
  intro τ
  have h := congrFun (hF.slash_eq (ModularGroup.T ^ (n : ℤ)) j) τ
  rw [ModularForm.slash_T_zpow_apply, zpow_natCast, hT] at h
  simpa using h

open scoped _root_.ModularForm in
/-- If `ρ(T) ^ n = 1` for some `n ≠ 0`, every translate `F_j ∣[k] g` of a component of a weak form
is `O(exp (C · Im τ))` at `i∞` for some real `C`. -/
theorem exists_isBigO_slash_apply [NeZero n] (hF : IsVectorWeakForm k ρ F)
    (hT : ρ (ModularGroup.T ^ n) = 1) (j : ι) (g : SL(2, ℤ)) :
    ∃ C : ℝ, ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hl (l : ι) : ∃ C : ℝ, (fun τ ↦ F τ l) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    obtain ⟨A, B, h⟩ := hF.exists_bound l 0 n 1 one_pos
    exact ⟨B, isBigO_exp_of_periodic_of_strip_bound (Nat.cast_pos.mpr (NeZero.pos n))
      (hF.periodic_apply hT l) fun τ h0 h1 hC ↦ h τ h0 h1 hC⟩
  choose C hC using hl
  refine ⟨∑ l, |C l|, ?_⟩
  rw [hF.slash_eq g j]
  simp only [mulVec, dotProduct]
  refine IsBigO.fun_sum fun l _ ↦ ((isBigO_exp_mul_im_of_le ?_ (hC l)).const_mul_left _)
  exact (le_abs_self _).trans (Finset.single_le_sum (fun l _ ↦ abs_nonneg (C l))
    (Finset.mem_univ l))

/-- If `Γ(n)` acts trivially, `n ≠ 0`, every component of a weak form of weight `k` is a scalar
weak form of weight `k` on `Γ(n)`. -/
theorem isWeakForm_apply [NeZero n] (hF : IsVectorWeakForm k ρ F)
    (hker : ∀ γ ∈ Γ(n), ρ γ = 1) (j : ι) : IsWeakForm Γ(n) k fun τ ↦ F τ j :=
  VectorValuedModularForm.isWeakForm_apply (Γ := ⊤) (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype)
    le_top (fun _ hγ ↦ hker _ hγ) hF.mdifferentiable (fun γ τ l ↦ congrFun (hF.slash_eq γ l) τ)
    (hF.exists_isBigO_slash_apply (map_T_pow_eq_one hker)) j

open scoped _root_.ModularForm in
/-- The translates of `Δᵐ F_j` are linear combinations of the `Δᵐ F_l`:
`(Δᵐ F_j) ∣[k + 12 m] g = ∑ₗ ρ(g)_{j l} Δᵐ F_l`. -/
theorem slash_apply_mul_discriminant_pow (hF : IsVectorWeakForm k ρ F) (m : ℕ) (j : ι)
    (g : SL(2, ℤ)) :
    ((fun τ ↦ F τ j) * ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g =
      ∑ l, (ρ g : Matrix ι ι ℂ) j l • ((fun τ ↦ F τ l) * ModularForm.discriminant ^ m) := by
  rw [ModularForm.mul_slash_SL2, hF.slash_eq g j,
    (isWeakForm_discriminant_pow ⊤ m).slash_eq g (Subgroup.mem_top g)]
  funext τ
  simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end IsVectorWeakForm

/-! ### Clearing the poles of a bounded weak form -/

variable {η : ι → ℂ} {hη : IsExponent ρ η} {N : ι → ℕ}

/-- If `Γ(n)` acts trivially, `n ≠ 0`, and `N j ≤ m + Re η_j`, the Laurent expansion in
`q_n = exp (2πi τ / n)` of the component `F_j` of a member `F` of `W_N` has no coefficient
below `-m n`. -/
theorem le_orderTop_laurentQExpansion_apply [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ}
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) {F : vectorWeakForms k ρ}
    (hF : F ∈ boundedWeakForms k ρ η hη N) (j : ι) :
    ((-(m * n : ℤ) : ℤ) : WithTop ℤ) ≤
      (laurentQExpansion n fun τ ↦ (F : ℍ → ι → ℂ) τ j).orderTop := by
  have hFw : IsVectorWeakForm k ρ F := mem_vectorWeakForms_iff.mp F.property
  obtain ⟨L, hL⟩ := hη.exists_natCast_mul_eq_intCast (map_T_pow_eq_one hker) j
  -- the integral form `n N_j ≤ m n + L` of the clearing condition, where `L = n η_j`
  have hNL : (n : ℤ) * N j ≤ m * n + L := by
    have hre : (n : ℝ) * (η j).re = L := by simpa using congrArg Complex.re hL
    have := mul_le_mul_of_nonneg_left (hm j) (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show ((n : ℤ) * N j : ℝ) ≤ m * n + L by push_cast; nlinarith)
  obtain ⟨t, rfl⟩ : ∃ t : ℕ+, (t : ℕ) = n := ⟨⟨n, NeZero.pos n⟩, rfl⟩
  have hp := hFw.periodic_gaugeComponent hη j
  have hmer := hFw.meromorphicAt_cuspFunction_gaugeComponent hη j
  rw [gaugeComponent_def] at hp hmer
  rw [← Complex.ofReal_one] at hp
  have hcoeff := laurentQExpansion_coeff_pnat_mul_exponentGauge (h := 1) (t := t) (s := 0)
    one_pos hp hmer (d := L)
    (by simpa using hL)
  simp only [mul_one, exponentGauge_zero_exponent] at hcoeff
  refine HahnSeries.le_orderTop_iff_forall.mpr fun l hl ↦ ?_
  rw [hcoeff]
  split_ifs with hdvd
  · obtain ⟨c, hc⟩ := hdvd
    have hl' : l < -(m * (t : ℕ) : ℤ) := by exact_mod_cast hl
    rw [hc, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero), ← gaugeComponent_def,
      ← gaugeCoeff_def]
    refine mem_boundedWeakForms_iff.mp hF j c ?_
    nlinarith [show (0 : ℤ) < (t : ℕ) by exact_mod_cast t.pos]
  · rfl

/-- If `Γ(n)` acts trivially, `n ≠ 0`, and `N j ≤ m + Re η_j`, then `Δᵐ F_j` is bounded at `i∞`
for every member `F` of `W_N`. -/
theorem isBoundedAtImInfty_apply_mul_discriminant_pow [NeZero n]
    (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ} (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re)
    {F : vectorWeakForms k ρ} (hF : F ∈ boundedWeakForms k ρ η hη N) (j : ι) :
    IsBoundedAtImInfty ((fun τ ↦ (F : ℍ → ι → ℂ) τ j) * ModularForm.discriminant ^ m) := by
  have hf := (mem_vectorWeakForms_iff.mp F.property).isWeakForm_apply hker j
  have hΔm := isWeakForm_discriminant_pow Γ(n) m
  have hfΔ := hf.mul hΔm
  refine (tendsto_laurentQExpansion_coeff_zero (Nat.cast_pos.mpr (NeZero.pos n))
    hfΔ.periodic_level hfΔ.meromorphicAt_cuspFunction_level ?_).isBigO_one ℝ
  rw [laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level
    hΔm.meromorphicAt_cuspFunction_level, HahnSeries.orderTop_mul,
    ModularForm.orderTop_laurentQExpansion_discriminant_pow]
  calc (0 : WithTop ℤ) = ((-(m * n : ℤ) : ℤ) : WithTop ℤ) + (m * n : WithTop ℤ) := by
        have h : ((m : WithTop ℤ) * n) = (((m : ℤ) * n : ℤ) : WithTop ℤ) := by norm_cast
        rw [h, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
    _ ≤ _ := add_le_add_left (le_orderTop_laurentQExpansion_apply hker hm hF j) _

/-- If `Γ(n)` acts trivially, `n ≠ 0`, and `N j ≤ m + Re η_j`, then for every member `F` of
`W_N`, `Δᵐ F_j` is the function of a modular form of weight `k + 12 m` on `Γ(n)`. -/
theorem exists_modularForm_coe_eq_apply_mul_discriminant_pow [NeZero n]
    (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ} (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re)
    {F : vectorWeakForms k ρ} (hF : F ∈ boundedWeakForms k ρ η hη N) (j : ι) :
    ∃ P : ModularForm Γ(n) (k + 12 * m),
      ⇑P = (fun τ ↦ (F : ℍ → ι → ℂ) τ j) * ModularForm.discriminant ^ m := by
  have hΔm := isWeakForm_discriminant_pow Γ(n) m
  have hFw : IsVectorWeakForm k ρ F := mem_vectorWeakForms_iff.mp F.property
  refine exists_modularForm_coe_eq_iff.mpr ⟨(hFw.isWeakForm_apply hker j).mul hΔm, fun g ↦ ?_⟩
  rw [hFw.slash_apply_mul_discriminant_pow m j g]
  exact Submodule.sum_mem (boundedFilterSubmodule ℂ atImInfty) fun l _ ↦
    Submodule.smul_mem _ _ (isBoundedAtImInfty_apply_mul_discriminant_pow hker hm hF l)

/-! ### The Sturm key -/

variable (k hη) in
/-- **Clearing the poles.** If `Γ(n)` acts trivially, `n ≠ 0`, and `N j ≤ m + Re η_j` for every
`j`, the map `F ↦ Δᵐ F_j` from `W_N` to modular forms of weight `k + 12 m` on `Γ(n)`. A single
`m` clears the poles of every member of `W_N` at every cusp, so this is a linear map. -/
def clearedForm [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) (m : ℕ)
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) (j : ι) :
    boundedWeakForms k ρ η hη N →ₗ[ℂ] ModularForm Γ(n) (k + 12 * m) where
  toFun F := (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm F.property j).choose
  map_add' F G := by
    refine DFunLike.coe_injective ?_
    rw [FunLike.coe_add,
      (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm (F + G).property j).choose_spec,
      (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm F.property j).choose_spec,
      (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm G.property j).choose_spec]
    funext τ
    simp [add_mul]
  map_smul' c F := by
    refine DFunLike.coe_injective ?_
    rw [FunLike.coe_smul,
      (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm (c • F).property j).choose_spec,
      (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm F.property j).choose_spec]
    funext τ
    simp [mul_assoc]

/-- The modular form `clearedForm` is `Δᵐ F_j`. -/
@[simp]
theorem coe_clearedForm [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ}
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) (j : ι) (F : boundedWeakForms k ρ η hη N) :
    ⇑(clearedForm k hη hker m hm j F) =
      (fun τ ↦ (F : ℍ → ι → ℂ) τ j) * ModularForm.discriminant ^ m :=
  (exists_modularForm_coe_eq_apply_mul_discriminant_pow hker hm F.property j).choose_spec

variable (k hη) in
/-- **The Sturm key** of `W_N`: for every component `j`, the coefficients of `Δᵐ F_j` in
`q_n = exp (2πi τ / n)` up to the Sturm bound `⌊max 0 ((k + 12 m) [SL₂(ℤ) : Γ(n)]) / 12⌋` of
`Γ(n)` in weight `k + 12 m`, the constant coefficient included (`sturmKey_apply`). Its range
can be a proper subspace: not every finite list of coefficients is the key of a weak form. -/
def sturmKey [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) (m : ℕ)
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) :
    boundedWeakForms k ρ η hη N →ₗ[ℂ]
      (ι → Fin (ModularForm.sturmLength (Γ(n) : Subgroup (GL (Fin 2) ℝ)) (k + 12 * m)) → ℂ) :=
  LinearMap.pi fun j ↦ ModularForm.sturmCoeffsₗ (k + 12 * m) ∘ₗ clearedForm k hη hker m hm j

/-- The Sturm key records the Laurent coefficients of `Δᵐ F_j` in `q_n = exp (2πi τ / n)`. -/
theorem sturmKey_apply [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ}
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) (F : boundedWeakForms k ρ η hη N) (j : ι)
    (i : Fin (ModularForm.sturmLength (Γ(n) : Subgroup (GL (Fin 2) ℝ)) (k + 12 * m))) :
    sturmKey k hη hker m hm F j i =
      (laurentQExpansion n ((fun τ ↦ (F : ℍ → ι → ℂ) τ j) *
        ModularForm.discriminant ^ m)).coeff i := by
  set P := clearedForm k hη hker m hm j F
  have hPan : AnalyticAt ℂ (cuspFunction n P) 0 := by
    simpa [strictLevel_Gamma] using ModularFormClass.analyticAt_cuspFunction_slash (Γ := Γ(n)) P 1
  rw [← coe_clearedForm hker hm j F, laurentQExpansion_of_analyticAt hPan,
    LaurentSeries.coeff_coe_powerSeries]
  simp [sturmKey, P, ModularForm.sturmCoeffsₗ_apply, strictWidthInfty_Gamma]

/-- **The Sturm key is injective**: a member of `W_N` is determined by the coefficients of the
`Δᵐ F_j` up to the Sturm bound. -/
theorem sturmKey_injective [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ}
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) : Injective (sturmKey k hη hker m hm) := by
  intro F G h
  ext τ j
  have hP := ModularForm.sturmCoeffsₗ_injective (congrFun h j)
  have := congrFun (congrArg DFunLike.coe hP) τ
  simp only [coe_clearedForm, Pi.mul_apply, Pi.pow_apply] at this
  exact mul_right_cancel₀ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ)) this

/-- **Dimension bound.** If `Γ(n)` acts trivially, `n ≠ 0`, and `N j ≤ m + Re η_j` for every
`j`, then `dim W_N ≤ |ι| (B + 1)`, where `B = ⌊max 0 ((k + 12 m) [SL₂(ℤ) : Γ(n)]) / 12⌋`. -/
theorem finrank_boundedWeakForms_le [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1) {m : ℕ}
    (hm : ∀ j, (N j : ℝ) ≤ m + (η j).re) :
    finrank ℂ (boundedWeakForms k ρ η hη N) ≤
      Fintype.card ι * (((k + 12 * m) * (Γ(n)).index).toNat / 12 + 1) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (sturmKey_injective (k := k) (hη := hη) hker hm)
  simpa [Module.finrank_pi_fintype, ModularForm.sturmLength_def,
    Subgroup.card_quotient_mapGL_eq_index] using h

/-- If `Γ(n)` acts trivially, `n ≠ 0`, the space `W_N` is finite-dimensional for all pole bounds
`N`. -/
theorem finiteDimensional_boundedWeakForms [NeZero n] (hker : ∀ γ ∈ Γ(n), ρ γ = 1)
    (N : ι → ℕ) : FiniteDimensional ℂ (boundedWeakForms k ρ η hη N) := by
  set m := ∑ j, ⌈(N j : ℝ) - (η j).re⌉₊
  have hm (j : ι) : (N j : ℝ) ≤ m + (η j).re := by
    have h1 := Nat.le_ceil ((N j : ℝ) - (η j).re)
    have h2 : ⌈(N j : ℝ) - (η j).re⌉₊ ≤ m :=
      Finset.single_le_sum (f := fun j ↦ ⌈(N j : ℝ) - (η j).re⌉₊) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have h3 : (⌈(N j : ℝ) - (η j).re⌉₊ : ℝ) ≤ m := by exact_mod_cast h2
    linarith
  exact Module.Finite.of_injective _ (sturmKey_injective (k := k) hker hm)

/-- **Finite kernel.** If `Γ(n)` acts trivially, `n ≠ 0`, the kernel `M^(η + 1)` of the
principal-part map `P_η` is finite-dimensional. -/
theorem finiteDimensional_ker_gaugePrincipalMap [NeZero n] (hη : IsExponent ρ η)
    (hker : ∀ γ ∈ Γ(n), ρ γ = 1) :
    FiniteDimensional ℂ (LinearMap.ker (gaugePrincipalMap k ρ η hη)) :=
  have := finiteDimensional_boundedWeakForms (hη := hη) (k := k) hker 0
  Submodule.finiteDimensional_of_le (ker_gaugePrincipalMap_le_boundedWeakForms hη 0)

end TauCeti.PrincipalPartsOfVectorValuedModularForms
