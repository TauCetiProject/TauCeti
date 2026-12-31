/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.RingTheory.LaurentSeries.Ramified

/-!
# Tate orders and analytic orders at the cusps of Γ₁(N)

The marked Tate curve at the cusp of `γ` uses the parameter X = q^(1/N). Write c for the
lower left entry of γ and g = gcd(c,N). The strict cusp width is w = N/g, so the local
parameter for a Fourier expansion is X^g. We identify the full Tate series as the
substitution of X^g into the Laurent expansion at width w, using
`IsWeakArithmeticForm.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve`.

Consequently the Tate order is g times the meromorphic order of the analytic cusp germ.
For holomorphic forms we also compare with the integral order on the translation orbit,
which uses zero for the zero form. At irregular cusps this is the strict exponent,
twice the geometric order.

See Deligne and Serre, *Formes modulaires de poids 1*, §2, and Diamond and Shurman,
*A First Course in Modular Forms*, §3.2.
-/

public section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti.UpperHalfPlane
open scoped MatrixGroups LaurentSeries ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}

namespace IsWeakArithmeticForm

variable {f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- The Tate expansion at `γ ∞` is the analytic Laurent expansion at the strict width
with the substitution X ↦ X^g, where g = gcd(c,N). -/
theorem apply_cuspTateMarkedCurve_eq_expand (hf : IsWeakArithmeticForm k f) (γ : SL(2, ℤ)) :
    f (.of ℂ ℂ⸨X⸩) (cuspTateMarkedCurve (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) γ) =
      _root_.LaurentSeries.expand ℂ
        ⟨Int.gcd (γ 1 0) N, Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast NeZero.ne N)⟩
        (laurentQExpansion (N / Int.gcd (γ 1 0) N : ℕ) (analyticAvatar k f ∣[k] γ)) := by
  have hw := hf.isWeakForm_analyticAvatar
  have ht := (conj_T_pow_mem_Gamma1_iff N γ _).mpr dvd_rfl
  have hd := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (γ 1 0) N)
  -- The rule takes values in the carrier of the bundled Laurent series algebra.
  erw [← hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve,
    ← laurentQExpansion_pnat_mul (periodic_slash_of_conj_T_pow_mem hw.slash_eq ht)
      (hw.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem ht)]
  simp only [PNat.mk_coe, ← Nat.cast_mul, Nat.mul_div_cancel' hd]

/-- The order in the Tate parameter is gcd(c,N) times the order of the analytic germ
in the strict cusp parameter. This includes poles and assigns infinity to the zero series. -/
theorem orderTop_apply_cuspTateMarkedCurve (hf : IsWeakArithmeticForm k f) (γ : SL(2, ℤ)) :
    HahnSeries.orderTop
        (f (.of ℂ ℂ⸨X⸩) (cuspTateMarkedCurve (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) γ)) =
      Int.gcd (γ 1 0) N • meromorphicOrderAt
        (cuspFunction (N / Int.gcd (γ 1 0) N : ℕ) (analyticAvatar k f ∣[k] γ)) 0 := by
  have ht := (conj_T_pow_mem_Gamma1_iff N γ _).mpr dvd_rfl
  erw [hf.apply_cuspTateMarkedCurve_eq_expand, _root_.LaurentSeries.orderTop_expand,
    orderTop_laurentQExpansion
      (hf.isWeakForm_analyticAvatar.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem ht)]
  rw [PNat.mk_coe]

end IsWeakArithmeticForm

open TauCeti.ModularForm in
/-- For a holomorphic form, the Tate order with zero convention equals gcd(c,N) times
the integral order of the corresponding cusp translation orbit of the analytic avatar. -/
theorem order_apply_cuspTateMarkedCurve (f : weakArithmeticForms ℂ N k)
    {A : Type*} [FunLike A ℍ ℂ] [ModularFormClass A ((Gamma1 N).map (mapGL ℝ)) k]
    {F : A} (hF : ⇑F = analyticAvatar k f.val) (γ : SL(2, ℤ)) :
    HahnSeries.order
        (f.val (.of ℂ ℂ⸨X⸩) (cuspTateMarkedCurve (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) γ)) =
      (Int.gcd (γ 1 0) N : ℤ) * orderAtCuspTranslationOrbit F
        (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
          𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit ((Gamma1 N).map (mapGL ℝ))) := by
  have hf := mem_weakArithmeticForms.mp f.property
  have hw := ModularFormClass.isWeakForm (Γ := Gamma1 N) F
  have ht := (conj_T_pow_mem_Gamma1_iff N γ _).mpr dvd_rfl
  have hd := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (γ 1 0) N)
  have ha := analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos
    (Nat.div_dvd_of_dvd hd) (NeZero.pos N))) (periodic_slash_of_conj_T_pow_mem hw.slash_eq ht)
    (hw.slash γ).mdifferentiable (ModularFormClass.bdd_at_infty_slash F γ)
  have he := cuspTranslationOrbitWidth_Gamma1 N γ
  rw [cuspTranslationOrbitWidth_mk] at he
  -- Read the Tate order in the strict parameter, then identify the orbit representative.
  erw [hf.apply_cuspTateMarkedCurve_eq_expand, ← hF, _root_.LaurentSeries.order_expand]
  rw [laurentQExpansion_of_analyticAt ha, PowerSeries.order_coe, PNat.mk_coe]
  rw [orderAtCuspTranslationOrbit_mk, he, qExpansionOrderAtCusp_def]
  rw [_root_.SlashInvariantForm.quotientFunc_mk, MonoidHom.coe_rangeRestrict, map_inv,
    inv_inv, _root_.ModularForm.SL_slash, coe_GL_eq_mapGL]

end TauCeti
