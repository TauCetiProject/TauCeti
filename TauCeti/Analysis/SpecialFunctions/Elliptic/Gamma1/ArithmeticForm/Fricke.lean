/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.Cusps
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YMu.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm.WeakForm
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.QExpansion.Affine
import TauCeti.NumberTheory.ModularForms.WeakForm.CuspTransport

/-!
# Arithmetic forms on the Fricke quotient family

Quotienting the pointed curve at `z` by the point of `1/N` gives a curve marked by
the kernel of the dual isogeny. We identify its group scheme marking with the one
constructed from the point of `-z/N`. This transports the Fricke comparison for
pointed curves in `UpperHalfPlane.apply_quotientMarkingExactOrder` to arithmetic forms.

The quotient isogeny pulls the invariant differential back to `du`
(`UpperHalfPlane.pullbackDifferential_quotientIsogeny_invariantDifferential`).
Consequently evaluation divided by `(2πi)^k` computes the pullback in the same frame
as the analytic avatar. Its expansion at infinity is the Tate expansion at zero
multiplied by `(-N)^k`, including any polar terms. This one expansion determines the
weak arithmetic form on all complex algebras.

## References

* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, Chapter II §3.4,
  for the quotient isogeny construction.
-/

public noncomputable section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti ModularForm
open CategoryTheory AlgebraicGeometry TauCeti.MuMarkedWeierstrassCurve TauCeti.UpperHalfPlane
open TauCeti.LaurentSeries TauCeti.AlgebraicGeometry.ModuliProblem
open scoped MatrixGroups LaurentSeries MonObj

namespace UpperHalfPlane

variable (N : ℕ) [NeZero N] (z : ℍ)

/-- The quotient of the pointed curve by the point of `1/N`, with the multiplicative
marking of the dual kernel defined by the Weil pairing. -/
def quotientMuMarkedWeierstrassCurve : MuMarkedWeierstrassCurve ℂ N :=
  let α := multiplicativeLevelEquiv _ (z.quotientMuMarking N)
  { curve := (z.quotientPeriodPair N).weierstrassCurve
    marking := α.val
    isMonHom := α.property.1
    isClosedImmersion := α.property.2 }

@[simp]
theorem quotientMuMarkedWeierstrassCurve_curve :
    (z.quotientMuMarkedWeierstrassCurve N).curve =
      (z.quotientPeriodPair N).weierstrassCurve := (rfl)

theorem quotientMuMarkedWeierstrassCurve_def :
    z.quotientMuMarkedWeierstrassCurve N =
      let α := multiplicativeLevelEquiv _ (z.quotientMuMarking N)
      { curve := (z.quotientPeriodPair N).weierstrassCurve
        marking := α.val
        isMonHom := α.property.1
        isClosedImmersion := α.property.2 } := (rfl)

/-- Transporting the quotient marking to the period curve recovers the dual kernel immersion. -/
theorem quotientMuMarkedWeierstrassCurve_marking :
    (z.quotientMuMarkedWeierstrassCurve N).marking ≫
      eqToHom (by simp only [quotientMuMarkedWeierstrassCurve_curve]) =
        (multiplicativeLevelEquiv _ (z.quotientMuMarking N)).val := by
  exact Category.comp_id (multiplicativeLevelEquiv _ (z.quotientMuMarking N)).val

/-- The marking on the quotient is the unique one sending the standard primitive root
to the point of `-z/N`. -/
theorem quotientMuMarkedWeierstrassCurve_eq_ofPoint :
    z.quotientMuMarkedWeierstrassCurve N =
      ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
        (z.quotientMarkingExactOrder N) := by
  have he : z.quotientMarkingExactOrder N =
      ⟨z.quotientPointedWeierstrassCurve N,
        z.quotientPointedWeierstrassCurve_mem_exactOrder N⟩ :=
    Subtype.ext (z.val_quotientMarkingExactOrder N)
  rw [quotientMuMarkedWeierstrassCurve_def, he]
  simp only [quotientPointedWeierstrassCurve_def, mk_eq_ofPoint_iff]
  rw [← toEllipticCurveGeomPointsMulEquiv_symm_ofAdd_coe_multiplicativeLevelEquivExactOrder,
    coe_multiplicativeLevelEquivExactOrder_quotientMuMarking]

/-- The Fricke rescaling carries the entire multiplicative marking to the standard one. -/
@[simp]
theorem frickeVariableChange_smul_quotientMuMarkedWeierstrassCurve :
    z.frickeVariableChange • z.quotientMuMarkedWeierstrassCurve N =
      (frickeGL ℝ N • z).muMarkedWeierstrassCurve N := by
  rw [quotientMuMarkedWeierstrassCurve_eq_ofPoint, ← map_smul,
    frickeVariableChange_smul_quotientMarkingExactOrder, muMarkedWeierstrassCurve_def]

end UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N] {k : ℤ}
  {f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}

/-- The quotient-isogeny pullback evaluated in the frame `2πi du` on the pointed family. -/
def quotientAvatar (k : ℤ)
    (f : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A) (z : ℍ) : ℂ :=
  (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ) (z.quotientMuMarkedWeierstrassCurve N)

theorem quotientAvatar_apply (z : ℍ) : quotientAvatar k f z =
    (2 * Real.pi * I) ^ (-k) * f (.of ℂ ℂ) (z.quotientMuMarkedWeierstrassCurve N) := (rfl)

/-- The pullback along the quotient family has weight factor `(-z)⁻ᵏ` at the Fricke transform. -/
theorem quotientAvatar_eq_mul_analyticAvatar
    (hf : WeierstrassCurve.HasWeight k (f (.of ℂ ℂ))) (z : ℍ) :
    quotientAvatar k f z = (-(z : ℂ)) ^ (-k) * analyticAvatar k f (frickeGL ℝ N • z) := by
  rw [quotientAvatar_apply, analyticAvatar_apply,
    hf.apply_of_smul_eq (z.frickeVariableChange_smul_quotientMuMarkedWeierstrassCurve N),
    Units.val_zpow_eq_zpow_val, val_frickeVariableChange_u, ← inv_neg, inv_zpow', mul_left_comm]

/-- In terms of the translate by inversion, the quotient pullback is a dilation by `N`
with scalar `(-N)^k`. -/
theorem quotientAvatar_eq_smul_slash_S
    (hf : WeierstrassCurve.HasWeight k (f (.of ℂ ℂ))) :
    quotientAvatar k f = (-(N : ℂ)) ^ k • fun z : ℍ ↦
      (analyticAvatar k f ∣[k] ModularGroup.S)
        ((⟨N, Nat.cast_pos.mpr (NeZero.pos N)⟩ : {r : ℝ // 0 < r}) • z) := by
  funext z
  have h : (-(z : ℂ))⁻¹ = -(N : ℂ) / (N * (z : ℂ)) := by
    field_simp [z.ne_zero, NeZero.ne (N : ℂ)]
  simp only [quotientAvatar_eq_mul_analyticAvatar hf, frickeGL_smul_eq_S_smul, Pi.smul_apply,
    smul_eq_mul, ModularForm.SL_slash_apply, ↓ModularGroup.denom_S, coe_pos_real_smul,
    Complex.real_smul, Complex.ofReal_natCast]
  rw [← inv_zpow', h, div_zpow, div_eq_mul_inv, zpow_neg]
  ac_rfl

/-- The Laurent expansion of the quotient pullback is the expansion on the Tate curve
of parameter `X^N` marked by `X`, times the differential factor `(-N)^k`. -/
theorem IsWeakArithmeticForm.laurentQExpansion_quotientAvatar
    (hf : IsWeakArithmeticForm k f) :
    laurentQExpansion 1 (quotientAvatar k f) =
      (-(N : ℂ)) ^ k • f (.of ℂ ℂ⸨X⸩)
        (cuspTateMarkedCurve (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) ModularGroup.S) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hm := ((hf.isWeakForm_analyticAvatar.mono (Gamma_le_Gamma1 N)).slash_of_normal
    ModularGroup.S).meromorphicAt_cuspFunction_level
  have hscale := meromorphicAt_cuspFunction_pos_real_smul hN ⟨N, hN⟩ hm
  have hexp := laurentQExpansion_pos_real_smul hN ⟨N, hN⟩ hm
  simp only [div_self hN.ne'] at hscale hexp
  rw [quotientAvatar_eq_smul_slash_S (hf.hasWeight _), laurentQExpansion_smul hscale,
    hexp, hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve]

/-- The expansion at infinity on the quotient family determines a weak arithmetic form
of given weight over every complex algebra. -/
theorem IsWeakArithmeticForm.eq_of_laurentQExpansion_quotientAvatar_eq
    {g : ∀ A : CommAlgCat.{0} ℂ, MuMarkedWeierstrassCurve A N → A}
    (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g)
    (h : laurentQExpansion 1 (quotientAvatar k f) = laurentQExpansion 1 (quotientAvatar k g)) :
    f = g := by
  have hS := Gamma_le_Gamma1 N ((Gamma_normal N).conj_mem _ (T_pow_mem_Gamma N) ModularGroup.S)
  apply hf.eq_of_analyticAvatar_eq hg
  apply hf.isWeakForm_analyticAvatar.eq_of_laurentQExpansion_slash_eq
    hg.isWeakForm_analyticAvatar (NeZero.pos N) hS hS
  rw [hf.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve,
    hg.laurentQExpansion_slash_analyticAvatar_eq_cuspTateMarkedCurve]
  rw [hf.laurentQExpansion_quotientAvatar, hg.laurentQExpansion_quotientAvatar] at h
  exact smul_right_injective _ (zpow_ne_zero k (neg_ne_zero.mpr (NeZero.ne (N : ℂ)))) h

end TauCeti
