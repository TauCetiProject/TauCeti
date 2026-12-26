/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma0
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Gamma1
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Period.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence

/-!
# Hecke equivariance of the period symbol

Let `f` be a cusp form of weight `k = w + 2` and `ψ_f : Δ₀ → V_w(ℂ)` its period symbol
(`TauCeti.ModularSymbol.rawPeriodSymbol`), `ψ_f({b} - {a}) = 2πi ∫_a^b f(z) (zX + Y)ʷ dz`. The
monoid `Σ₀(N)` of integral matrices acts on the right on `V_w(ℂ)` by the action
`P ↦ P ∣ δ` of `TauCeti.ModularSymbol.vkSlashRep`, recorded here as
`TauCeti.ModularSymbol.vkSigma0Rep`, and hence on additive maps `Δ₀ →+ V_w(ℂ)` by the slash
`(φ ∣ δ)(D) = φ(δ D) ∣ δ` (`TauCeti.ModularSymbol.slash`). This file proves that the period symbol
intertwines the Hecke operators on cusp forms with these operators on modular symbols.

The basic identity is the **transport identity**: for `δ ∈ Σ₀(N)` of positive determinant,

`ψ_{f ∣ δ}(D) = ψ_f(δ D) ∣ δ`,

where `f ∣ δ` is the weight-`k` slash `(f ∣ δ)(z) = det(δ)ᵏ⁻¹ (cz + d)⁻ᵏ f(δ z)`. It is the
substitution `z ↦ δ z` in the period integrals
(`TauCeti.ModularSymbols.cuspIntegral_periodIntegrand_slash`): the polynomial `(zX + Y)ʷ`
transforms under the adjugate of `δ`, which is how `δ` acts on `V_w`, and the determinant factors
of the slash and of the adjugate cancel. Only positive determinants are allowed, since `δ` must
map the upper half-plane to itself; the involution `ι = diag(-1, 1)` is not covered.

Summing over right-coset representatives, a double-coset operator `T = Γ δ Γ = ⊔ᵢ Γ δᵢ` with
`δᵢ ∈ Σ₀(N)` gives `ψ_{T f} = ∑ᵢ ψ_f ∣ δᵢ`. Specialised to the Hecke operators of modular symbols
this is `ψ_{T f} = ψ_f ∣ T`: at level `Γ₀(N)` for `T_p` at every prime `p`, and at level `Γ₁(N)`
for `T_p` at every prime `p`, for `U_q` at every `q` whose prime factors divide `N`, and for the
diamond operators `⟨d⟩`.

## Main definitions

* `TauCeti.ModularSymbol.vkSigma0Rep R N w`: the right action of `Σ₀(N)` on `V_w(R)`, as a
  representation of `Σ₀(N)ᵐᵒᵖ`; it extends the representation `vkRep R Γ w` of every
  `Γ ≤ SL(2, ℤ)` (`TauCeti.ModularSymbol.isSlashExtension_vkSigma0Rep`).

## Main results

* `TauCeti.ModularSymbol.rawPeriodSymbol_eq_slashSum`: if `f' = ∑ᵢ f ∣ δᵢ` with `δᵢ ∈ Σ₀(N)` of
  positive determinant, then `ψ_{f'} = ∑ᵢ ψ_f ∣ δᵢ`;
  `TauCeti.ModularSymbol.rawPeriodSymbol_eq_slash` is the transport identity
  `ψ_{f ∣ δ} = ψ_f ∣ δ`.
* `TauCeti.ModularSymbol.rawPeriodSymbol_heckeSlashCuspFormEnd`: the operator of a double coset
  on cusp forms is carried to the sum of the slashes over any right-coset representatives in
  `Σ₀(N)`.
* `TauCeti.ModularSymbol.periodSymbol_heckeSlashGamma0CuspFormEnd`: at level `Γ₀(N)`,
  `ψ_{T_p f} = ψ_f ∣ T_p` for every prime `p`, with `T_p` of
  `TauCeti.ModularSymbol.heckeTSymb`.
* `TauCeti.ModularSymbol.rawPeriodSymbol_heckeTCuspNat`,
  `TauCeti.ModularSymbol.rawPeriodSymbol_heckeTCuspNat_eq_heckeU`,
  `TauCeti.ModularSymbol.rawPeriodSymbol_diamondOpCusp`: at level `Γ₁(N)`, `ψ_{T_p f} = ψ_f ∣ T_p`
  for every prime `p` (`TauCeti.ModularSymbol.heckeTGamma1`), `ψ_{U_q f} = ψ_f ∣ U_q` for every
  `q` whose prime factors divide `N`, and `ψ_{⟨d⟩ f} = ψ_f ∣ g` for every lift `g ∈ Γ₀(N)` of `d`,
  which is the diamond operator on modular symbols
  (`TauCeti.ModularSymbol.coe_diamondSymb_eq_slash`).

## References

* R. Pollack, *Overconvergent modular symbols*, in *Computations with modular forms*, Contrib.
  Math. Comput. Sci. **6**, Springer, 2014, §§2.7–2.9 (Arizona Winter School 2011 notes).
* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Proposition 7.24.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2.
-/

public noncomputable section

open Complex Matrix Matrix.SpecialLinearGroup MulOpposite MvPolynomial OnePoint
  CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn DoubleCoset
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Pointwise Real

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### The coefficient action of `Σ₀(N)` -/

section Coefficients

variable (R : Type*) [CommRing R] (N w : ℕ)

/-- **The right action of `Σ₀(N)` on `V_w(R)`**: the action `P ↦ P ∣ δ` of integral matrices
(`TauCeti.ModularSymbol.vkSlashRep`), `(P ∣ δ)(X, Y) = P((X, Y) · adj δ)`, restricted to the
monoid `Σ₀(N)` and recorded as a representation of `Σ₀(N)ᵐᵒᵖ`. It is the coefficient action of
the Hecke operators on `V_w(R)`-valued modular symbols. -/
def vkSigma0Rep : Representation R (Sigma0 N)ᵐᵒᵖ (homogeneousSubmodule (Fin 2) R w) :=
  (vkSlashRep R w).comp (MonoidHom.op (Sigma0 N).subtype)

variable {R N w}

/-- `δ ∈ Σ₀(N)` acts on `V_w(R)` as the integral matrix `δ`. -/
@[simp]
theorem vkSigma0Rep_op (δ : Sigma0 N) :
    vkSigma0Rep R N w (op δ) = vkSlashRep R w (op (δ : Matrix (Fin 2) (Fin 2) ℤ)) :=
  (rfl)

/-- **The action of `Σ₀(N)` on `V_w(R)` extends the representation of every `Γ ≤ SL(2, ℤ)`**:
on `γ ∈ Γ ∩ Γ₀(N)` it is `P ↦ ρ(γ⁻¹) P` for `ρ = vkRep R Γ w`. -/
theorem isSlashExtension_vkSigma0Rep (Γ : Subgroup SL(2, ℤ)) :
    IsSlashExtension (vkSigma0Rep R N w) (vkRep R Γ w) :=
  ⟨fun γ hγ ↦ by rw [vkSigma0Rep_op, vkRep_apply, inv_inv, coe_gamma0ToSigma0]⟩

end Coefficients

/-! ### The transport identity -/

section Transport

variable {N w : ℕ} {k : ℤ}

/-- The integrand of `eval v (ψ_f({b} - {a}))` is the period integrand against `(v₀X + v₁Y)ʷ`. -/
private theorem integrand_eq_periodIntegrand (h : ℍ → ℂ) (v : Fin 2 → ℂ) :
    (fun z : ℍ ↦ h z * ((z : ℂ) * v 0 + v 1) ^ w) =
      periodIntegrand h (linearFormPow ℂ w (v 1) (-v 0)) := by
  funext z
  rw [periodIntegrand_apply, coe_linearFormPow]
  congr 1
  simp
  ring

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {F : Type*} [FunLike F ℍ ℂ]
  [CuspFormClass F 𝒢 k] (f : F) (hk : k = w + 2)

/-- **The transport identity, pointwise**: the value at `v` of `(ψ_f ∣ δ)({b} - {a})` is
`2πi ∫_a^b (f ∣[k] δ)(z) (z v₀ + v₁)ʷ dz`. -/
private theorem eval_slash_rawPeriodSymbol_divisor {δ : Sigma0 N}
    (hδ : 0 < (δ : Matrix (Fin 2) (Fin 2) ℤ).det) (a b : OnePoint ℚ) (v : Fin 2 → ℂ) :
    eval v (slash (vkSigma0Rep ℂ N w) δ (rawPeriodSymbol f hk) (divisor ℤ a b) :
        MvPolynomial (Fin 2) ℂ) =
      2 * π * I * cuspIntegral
        (periodIntegrand (⇑f ∣[k] Sigma0.toGL N δ) (linearFormPow ℂ w (v 1) (-v 0))) a b := by
  have hpos : 0 < (Sigma0.toGL N δ : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [Sigma0.toGL_apply, det_ofIntMatrix (det_ne_zero_of_mem_Sigma0 δ.property)]
    exact_mod_cast hδ
  rw [cuspIntegral_periodIntegrand_slash hk (⇑f) _ (Sigma0.coe_toGL δ) hpos b a, slash_apply,
    degreeZeroGLRep_divisor, vkSigma0Rep_op, eval_vkSlashRep_apply, eval_rawPeriodSymbol_divisor,
    integrand_eq_periodIntegrand]
  have h := binaryFormRep_adjugate_linearFormPow (R := ℂ) (w := w)
    (δ : Matrix (Fin 2) (Fin 2) ℤ) ![v 1, -v 0]
  simp only [cons_val_zero, cons_val_one] at h
  rw [h]
  congr 3
  simp [vecMul, mulVec, dotProduct, Fin.sum_univ_two, adjugate_fin_two]
  congr 1 <;> ring

include 𝒢 hk in
/-- The period integrand of `f ∣[k] δ` is integrable along every geodesic `g` of positive
determinant: it is the slash in weight `2` by `δ` of a period integrand of `f`. -/
private theorem integrableOn_periodIntegrand_slash_toGL {δ : Sigma0 N}
    (hδ : 0 < (δ : Matrix (Fin 2) (Fin 2) ℤ).det) (P : homogeneousSubmodule (Fin 2) ℂ w)
    {g : GL (Fin 2) ℚ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det) :
    MeasureTheory.IntegrableOn
      (resToImagAxis (periodIntegrand (⇑f ∣[k] Sigma0.toGL N δ) P ∣[(2 : ℤ)] g))
      (Set.Ioi 0) := by
  have hpos : 0 < (Sigma0.toGL N δ : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [Sigma0.toGL_apply, det_ofIntMatrix (det_ne_zero_of_mem_Sigma0 δ.property)]
    exact_mod_cast hδ
  rw [← periodIntegrand_adjugate_slash hk (⇑f) P (Sigma0.coe_toGL δ) hpos,
    ← SlashAction.slash_mul]
  refine integrableOn_resToImagAxis_periodIntegrand_slash f hk _ ?_
  rw [Units.val_mul, Matrix.det_mul]
  exact mul_pos hpos hg

/-- **The period symbol of a sum of slashes.** If `f' = ∑ᵢ f ∣[k] δᵢ` for a finite family `δ` in
`Σ₀(N)` of positive determinants, where `f` and `f'` are cusp forms of weight `w + 2` (on
possibly different arithmetic groups), then `ψ_{f'} = ∑ᵢ ψ_f ∣ δᵢ`. -/
theorem rawPeriodSymbol_eq_slashSum {𝒢' : Subgroup (GL (Fin 2) ℝ)} [𝒢'.IsArithmetic]
    {F' : Type*} [FunLike F' ℍ ℂ] [CuspFormClass F' 𝒢' k] (f' : F') {ι : Type*} [Fintype ι]
    {δ : ι → Sigma0 N} (hδ : ∀ i, 0 < (δ i : Matrix (Fin 2) (Fin 2) ℤ).det)
    (hf' : ⇑f' = ∑ i, ⇑f ∣[k] Sigma0.toGL N (δ i)) :
    rawPeriodSymbol f' hk = slashSum (vkSigma0Rep ℂ N w) δ (rawPeriodSymbol f hk) := by
  refine addMonoidHom_ext_unimodular fun γ ↦ Subtype.ext <| MvPolynomial.funext fun v ↦ ?_
  -- the unimodular divisor of `γ` is the path from `(γ S) • 0` to `(γ S) • ∞`
  set g : GL (Fin 2) ℚ := mapGL ℚ (γ * ModularGroup.S) with hg
  have hg0 : g • ((0 : ℚ) : OnePoint ℚ) = mapGL ℚ γ • ∞ := by
    rw [hg, map_mul, mul_smul, mapGL_S_smul_zero]
  have hginf : g • (∞ : OnePoint ℚ) = mapGL ℚ γ • ((0 : ℚ) : OnePoint ℚ) := by
    rw [hg, map_mul, mul_smul, mapGL_S_smul_infty]
  have hgpos : 0 < (g : Matrix (Fin 2) (Fin 2) ℚ).det := by
    rw [hg, ← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
    exact one_pos
  rw [unimodularDivisor_def, slashSum_apply, sum_apply, Submodule.coe_sum,
    map_sum, eval_rawPeriodSymbol_divisor, integrand_eq_periodIntegrand, hf',
    periodIntegrand_sum_left, ← hg0, ← hginf,
    cuspIntegral_sum _ fun i _ ↦ integrableOn_periodIntegrand_slash_toGL f hk (hδ i) _ hgpos,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (eval_slash_rawPeriodSymbol_divisor f hk (hδ i) _ _ v).symm

/-- **The transport identity** `ψ_{f ∣ δ} = ψ_f ∣ δ`: for `δ ∈ Σ₀(N)` of positive determinant,
if `f' = f ∣[k] δ`, then `ψ_{f'}(D) = ψ_f(δ D) ∣ δ` for every `D ∈ Δ₀`. -/
theorem rawPeriodSymbol_eq_slash {𝒢' : Subgroup (GL (Fin 2) ℝ)} [𝒢'.IsArithmetic]
    {F' : Type*} [FunLike F' ℍ ℂ] [CuspFormClass F' 𝒢' k] (f' : F') {δ : Sigma0 N}
    (hδ : 0 < (δ : Matrix (Fin 2) (Fin 2) ℤ).det) (hf' : ⇑f' = ⇑f ∣[k] Sigma0.toGL N δ) :
    rawPeriodSymbol f' hk = slash (vkSigma0Rep ℂ N w) δ (rawPeriodSymbol f hk) := by
  simpa [slashSum_apply] using rawPeriodSymbol_eq_slashSum f hk f' (δ := fun _ : Unit ↦ δ)
    (fun _ ↦ hδ) (by simpa using hf')

end Transport

/-! ### Double-coset operators -/

section DoubleCoset

variable {N w : ℕ} {k : ℤ}

/-- **Hecke equivariance of the period symbol for a double coset.** Let `Γ ≤ SL(2, ℤ)` have finite
index and let `D = Γ' g Γ'` be a double coset of `Γ' = Γ.map (mapGL ℚ)` with a representative of
positive determinant. If a finite family `δ` in `Σ₀(N)` names each right coset of `D` exactly once,
for any `N` (`Γ` need not lie in `Γ₀(N)`), then the operator `T_D` of `D` on cusp forms of
weight `w + 2` on `Γ` satisfies `ψ_{T_D f} = ∑ᵢ ψ_f ∣ δᵢ`. -/
theorem rawPeriodSymbol_heckeSlashCuspFormEnd {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {Δ : Submonoid (GL (Fin 2) ℚ)} (D : HeckeCoset Δ (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)))
    [Finite (DecompQuotient (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) (D.out : GL (Fin 2) ℚ)⁻¹)]
    (hDpos : (D.out : GL (Fin 2) ℚ) ∈ Matrix.GLPos (Fin 2) ℚ) {ι : Type*} [Fintype ι]
    {δ : ι → Sigma0 N}
    (hcover : doubleCoset (D.out : GL (Fin 2) ℚ) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hk : k = w + 2) (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    rawPeriodSymbol (heckeSlashCuspFormEnd k D hDpos f) hk =
      slashSum (vkSigma0Rep ℂ N w) δ (rawPeriodSymbol f hk) := by
  -- each `δᵢ` lies in the double coset, whose elements have the determinant of `D.out`
  have hδ (i : ι) : 0 < (δ i : Matrix (Fin 2) (Fin 2) ℤ).det := by
    have hmem : Sigma0.toGL N (δ i) ∈
        doubleCoset (D.out : GL (Fin 2) ℚ) (Γ.map (mapGL ℚ)) (Γ.map (mapGL ℚ)) :=
      hcover ▸ Set.mem_iUnion_of_mem i (mem_own_rightCoset (Γ.map (mapGL ℚ)).toSubmonoid _)
    obtain ⟨x, ⟨σ, -, rfl⟩, y, ⟨τ, -, rfl⟩, hxy⟩ := mem_doubleCoset.mp hmem
    have hdet := congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ).det) hxy
    simp only [Units.val_mul, Matrix.det_mul, Sigma0.toGL_apply,
      det_ofIntMatrix (det_ne_zero_of_mem_Sigma0 (δ i).property)] at hdet
    simp only [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one, one_mul,
      mul_one] at hdet
    have hD : (0 : ℚ) < ((δ i : Matrix (Fin 2) (Fin 2) ℤ).det : ℚ) :=
      hdet ▸ (Matrix.mem_glpos _).mp hDpos
    exact_mod_cast hD
  refine rawPeriodSymbol_eq_slashSum f hk _ hδ ?_
  rw [coe_heckeSlashCuspFormEnd, heckeSlashSum_eq_sum_of_rightCosets k D _ hcover hinj _
    fun γ hγ ↦ ModularForm.slash_eq_of_mem_map_mapGL
      (fun γ hγ ↦ SlashInvariantFormClass.slash_action_eq f γ hγ) hγ]

end DoubleCoset

/-! ### The Hecke operators `T_p` at level `Γ₀(N)` -/

section Gamma0

variable {N w : ℕ} [NeZero N] {k : ℤ}

omit [NeZero N] in
/-- The chosen representative of `diagCosetGamma0 N ![1, p]` has the double coset of
`diag(1, p)`. -/
private theorem doubleCoset_out_diagCosetGamma0 (p : ℕ) :
    doubleCoset ((diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N).out :
        GL (Fin 2) ℚ) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) =
      doubleCoset (natDiagGL 2 ![1, p]) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
  have hout : HeckeCoset.mk ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
      (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N).out =
        diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N :=
    Quotient.out_eq _
  rw [HeckeCoset.eq_iff.mp (hout.trans (diagCosetGamma0_def N _ _))]

/-- **Hecke equivariance of the period symbol at level `Γ₀(N)`**: `ψ_{T_p f} = ψ_f ∣ T_p` for every
prime `p`, where `T_p` acts on the cusp forms of weight `w + 2` on `Γ₀(N)` as the operator of the
double coset `Γ₀(N) diag(1, p) Γ₀(N)`, and on `Symb_{Γ₀(N)}(V_w(ℂ))` as
`TauCeti.ModularSymbol.heckeTSymb`. For `p ∣ N` both sides are the operator `U_p`. -/
theorem periodSymbol_heckeSlashGamma0CuspFormEnd (p : ℕ) [hp : Fact p.Prime] (hk : k = w + 2)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    periodSymbol (Gamma0 N) hk (heckeSlashGamma0CuspFormEnd k
        (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) f) =
      heckeTSymb (isSlashExtension_vkSigma0Rep (Gamma0 N)) p (periodSymbol (Gamma0 N) hk f) := by
  set D := diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N
  have h : heckeSlashGamma0CuspFormEnd k D f =
      heckeSlashCuspFormEnd k D (out_mem_glpos_of_delta0 N D) f :=
    DFunLike.coe_injective (by rw [coe_heckeSlashGamma0CuspFormEnd, coe_heckeSlashCuspFormEnd])
  refine Subtype.ext ?_
  rw [coe_heckeTSymb_apply, coe_periodSymbol_apply, coe_periodSymbol_apply, h]
  by_cases hpN : p.Coprime N
  · rw [heckeT_eq_slashSum_of_coprime hpN]
    exact rawPeriodSymbol_heckeSlashCuspFormEnd D _
      ((doubleCoset_out_diagCosetGamma0 p).trans
        (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri hp.out hpN))
      (Sigma0.op_toGL_elim_scale_upperTri_smul_injective hp.out hpN) hk f
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeT_of_dvd hpN', heckeU_def]
    exact rawPeriodSymbol_heckeSlashCuspFormEnd D _
      ((doubleCoset_out_diagCosetGamma0 p).trans
        (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri hp.out hpN'))
      (Sigma0.op_toGL_upperTri_smul_injective p) hk f

end Gamma0

/-! ### The Hecke and diamond operators at level `Γ₁(N)` -/

section Gamma1

variable {N w : ℕ} [NeZero N] {k : ℤ}

/-- **Equivariance of the period symbol for `U_q` at level `Γ₁(N)`**: for `q > 0` whose prime
factors divide `N`, the Hecke operator `T_q = U_q` on cusp forms of weight `w + 2` on `Γ₁(N)`
satisfies `ψ_{U_q f} = ψ_f ∣ U_q = ∑_{b < q} ψ_f ∣ !![1, b; 0, q]`. -/
theorem rawPeriodSymbol_heckeTCuspNat_eq_heckeU {q : ℕ} [NeZero q]
    (hqN : q.primeFactors ⊆ N.primeFactors) (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    rawPeriodSymbol (heckeTCuspNat k q f) hk =
      heckeU (vkSigma0Rep ℂ N w) q (rawPeriodSymbol f hk) := by
  have h : heckeTCuspNat k q f =
      heckeSlashCuspFormEnd k (diagCosetGamma1 N q) (out_mem_glpos_of_delta0 N _) f :=
    DFunLike.coe_injective (by rw [coe_heckeTCuspNat, coe_heckeSlashCuspFormEnd])
  rw [h, heckeU_def]
  refine rawPeriodSymbol_heckeSlashCuspFormEnd _ _ ?_ ?_ hk f
  · rw [doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets (Nat.pos_of_neZero q) hqN]
    simp only [Sigma0.toGL_upperTri]
  · simpa only [Sigma0.toGL_upperTri] using op_upperTriRep_smul_injective (G := Gamma1 N)

/-- **Equivariance of the period symbol for `T_p` at level `Γ₁(N)`**: for every prime `p`,
`ψ_{T_p f} = ψ_f ∣ T_p`, where `T_p` acts on the cusp forms of weight `w + 2` on `Γ₁(N)` as the
operator of the double coset `Γ₁(N) diag(1, p) Γ₁(N)`, and on modular symbols as
`TauCeti.ModularSymbol.heckeTGamma1`,
`φ ∣ T_p = φ ∣ σ_p diag(p, 1) + ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∤ N`. -/
theorem rawPeriodSymbol_heckeTCuspNat (p : ℕ) [hp : Fact p.Prime] (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    rawPeriodSymbol (heckeTCuspNat k p f) hk =
      heckeTGamma1 (vkSigma0Rep ℂ N w) p (rawPeriodSymbol f hk) := by
  by_cases hpN : p.Coprime N
  · set σ : Gamma0 N := ⟨gamma0Twist N p hpN, gamma0Twist_mem_Gamma0 hpN⟩
    set δ : Option (Fin p) → Sigma0 N :=
      fun i ↦ i.elim (gamma0ToSigma0 N σ * Sigma0.scale N p hp.out.pos hpN) (Sigma0.upperTri N p)
    have hT : heckeTGamma1 (vkSigma0Rep ℂ N w) p = slashSum (vkSigma0Rep ℂ N w) δ := by
      rw [heckeTGamma1_of_coprime hpN, heckeU_def, slashSum_def, slashSum_def, Fintype.sum_option]
      rfl
    have hδ : (fun i ↦ op (Sigma0.toGL N (δ i)) •
          ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
        fun i ↦ op (primeRep (gamma0Twist N p hpN) p i) •
          ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
      funext i
      cases i with
      | none => simp [δ, σ, Sigma0.toGL_scale]
      | some b => simp [δ, Sigma0.toGL_upperTri]
    have h : heckeTCuspNat k p f =
        heckeSlashCuspFormEnd k (diagCosetGamma1 N p) (out_mem_glpos_of_delta0 N _) f :=
      DFunLike.coe_injective (by rw [coe_heckeTCuspNat, coe_heckeSlashCuspFormEnd])
    rw [h, hT]
    refine rawPeriodSymbol_heckeSlashCuspFormEnd _ _ ?_ ?_ hk f
    · rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
        doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime hp.out
          (gamma0Twist_apply_one_zero hpN) (gamma0Twist_apply_one_one hpN)]
      exact congrArg Set.iUnion hδ.symm
    · rw [hδ]
      exact op_primeRep_smul_injective hp.out.one_lt
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeTGamma1_of_dvd hpN']
    exact rawPeriodSymbol_heckeTCuspNat_eq_heckeU (Nat.primeFactors_mono hpN' (NeZero.ne N)) hk f

/-- **Equivariance of the period symbol for the diamond operators**: for `d ∈ (ℤ/N)ˣ` and any
`g ∈ Γ₀(N)` with lower-right entry `d` modulo `N`, `ψ_{⟨d⟩ f} = ψ_f ∣ g`. -/
theorem rawPeriodSymbol_diamondOpCusp {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d) (hk : k = w + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    rawPeriodSymbol (diamondOpCusp k d f) hk =
      slash (vkSigma0Rep ℂ N w) (gamma0ToSigma0 N g) (rawPeriodSymbol f hk) :=
  rawPeriodSymbol_eq_slash f hk _ (by simp) (by
    rw [coe_diamondOpCusp k d g hg, Sigma0.toGL_gamma0ToSigma0, ModularForm.rat_slash_mapGL])

end Gamma1

end TauCeti.ModularSymbol

end
