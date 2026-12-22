/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Fibration
public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# The cyclic quotient of a logarithmic transform retracts onto its central fibre

Let `P : D_t → (Λ →ₗ[ℤ] E)` be a continuous family of full lattices over the disc `D_t` of radius
`r ^ m`, with `Λ` free of finite rank, and let `X = (D_z × E)/Λ` be its pullback along
`z ↦ z ^ m` from the disc `D_z` of radius `r` (`TauCeti.powPullbackPeriod`). Fix `l : Λ`, and let
`Q = X / C_m` be the quotient by the normalized pure translation action
`TauCeti.logTranslationMulAction`, `ζ • [z, e] = [ζ z, e + (log ζ / 2πi) • P (z ^ m) l]`. Its
*central fibre* `F = {t = 0}` is the image of the torus over the centre of `D_z`, the zero set of
the coordinate `t = z ^ m` (`TauCeti.torusFamilyCyclicQuotientProjection`).

This file proves that `F` is a strong deformation retract of `Q`
(`TauCeti.exists_strong_deformation_retraction_torusFamilyCyclicQuotient`). The deformation
shrinks the disc radially and carries the fibres along by period parallel transport
(`TauCeti.torusFamilyParallelTransport`), the real-linear map sending `P t λ` to `P t' λ`:
`[[z, e]] ↦ [[(1 - s) z, T_{z ^ m → ((1 - s) z) ^ m} e]]` at time `s`. It is well defined on the
period quotient because `T` matches periods, and on the cyclic quotient because the translation
`(log ζ / 2πi) • P (z ^ m) l` has the real coefficient `arg ζ / 2π`, so that the real-linear map
`T` carries it to the translation at the image point. At time `1` it lands in `F`, and it fixes
`F` throughout, since there `z = 0` and `T` is the identity. No freeness of the action is used.

Consequently the inclusion `F → Q` is a homotopy equivalence
(`TauCeti.torusFamilyCyclicQuotientCentralFiberHomotopyEquiv`), whose homotopy inverse sends
`[[z, e]]` to `[[0, T_{z ^ m → 0} e]]`, and it induces isomorphisms on fundamental groups at every
point of `F` (`TauCeti.bijective_fundamentalGroup_map_subtypeVal_torusFamilyCyclicQuotient`): the
fundamental group of `Q` is that of its central fibre, the multiple fibre of the logarithmic
transform.

## Main definitions

* `TauCeti.torusFamilyCyclicQuotientCentralFiberHomotopyEquiv`: the inclusion of the central
  fibre `F` into the cyclic quotient `Q`, as a homotopy equivalence `F ≃ₕ Q`.

## Main results

* `TauCeti.exists_strong_deformation_retraction_torusFamilyCyclicQuotient`: `F` is a strong
  deformation retract of `Q`.
* `TauCeti.bijective_fundamentalGroup_map_subtypeVal_torusFamilyCyclicQuotient`: the inclusion
  `F → Q` is bijective on fundamental groups.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
-/

public section

open MulAction Set Function Complex
open scoped Real ContinuousMap
open unitInterval (symm)

namespace TauCeti

variable {m : ℕ} [NeZero m] {r : ℝ}

/-! ### The radial contraction of the disc -/

/-- The radial contraction `z ↦ (1 - s) z` of the disc of radius `r`, at time `s`. -/
private noncomputable def discContraction (s : unitInterval) (z : rootsOfUnityBall m r) :
    rootsOfUnityBall m r :=
  ⟨((symm s : ℝ) : ℂ) * z, by
    rw [mem_rootsOfUnityBall, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (unitInterval.nonneg (symm s))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.le_one (symm s))).trans_lt
      (mem_rootsOfUnityBall.1 z.property)⟩

private theorem coe_discContraction (s : unitInterval) (z : rootsOfUnityBall m r) :
    (discContraction s z : ℂ) = ((symm s : ℝ) : ℂ) * z :=
  (rfl)

/-- The radial contraction commutes with the rotations. -/
private theorem discContraction_smul (s : unitInterval) (ζ : rootsOfUnity m ℂ)
    (z : rootsOfUnityBall m r) :
    discContraction s (ζ • z) = ζ • discContraction s z := by
  apply Subtype.ext
  simp only [coe_discContraction, SubMulAction.val_smul, rootsOfUnity.smul_eq_mul]
  ring

/-- At time `0` the radial contraction is the identity. -/
private theorem discContraction_zero (z : rootsOfUnityBall m r) : discContraction 0 z = z :=
  Subtype.ext <| by simp [coe_discContraction]

/-- At time `1` the radial contraction sends every point to the centre. -/
private theorem coe_discContraction_one (z : rootsOfUnityBall m r) :
    (discContraction 1 z : ℂ) = 0 := by
  simp [coe_discContraction]

/-- The radial contraction fixes the centre. -/
private theorem discContraction_of_coe_eq_zero (s : unitInterval) {z : rootsOfUnityBall m r}
    (hz : (z : ℂ) = 0) : discContraction s z = z :=
  Subtype.ext <| by simp [coe_discContraction, hz]

private theorem continuous_discContraction :
    Continuous fun p : unitInterval × rootsOfUnityBall m r ↦ discContraction p.1 p.2 :=
  ((continuous_ofReal.comp (continuous_subtypeVal.comp
    (unitInterval.continuous_symm.comp continuous_fst))).mul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-! ### The central fibre -/

section CentralFiber

variable {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E] [Module ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)

/-- The *central fibre* `F = {t = 0}` of the cyclic quotient `Q = X / C_m` of the normalized pure
translation action of `l`: the zero set of the coordinate `t = z ^ m`, that is, the image of the
torus over the centre of the disc. -/
def torusFamilyCyclicQuotientCentralFiber :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    Set (orbitRel.Quotient (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  {q | torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l) q = 0}

@[simp] theorem mem_torusFamilyCyclicQuotientCentralFiber_iff
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))} :
    q ∈ torusFamilyCyclicQuotientCentralFiber P l ↔
      torusFamilyCyclicQuotientProjection (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
        (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
        (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
        (logTranslationSection_mul P l) q = 0 :=
  Iff.rfl

/-- A point lies in the central fibre exactly when it is the class of a point over the centre of
the disc. -/
theorem mk_mk_mem_torusFamilyCyclicQuotientCentralFiber_iff (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (Quotient.mk _ (Quotient.mk _ (z, e)) : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) ∈
      torusFamilyCyclicQuotientCentralFiber P l ↔ (z : ℂ) = 0 := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [mem_torusFamilyCyclicQuotientCentralFiber_iff, torusFamilyCyclicQuotientProjection_mk,
    torusFamilyProjection_mk, pow_eq_zero_iff (NeZero.ne m)]

end CentralFiber

/-! ### The deformation of the cyclic quotient -/

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E)
  [∀ t, DiscreteTopology (LinearMap.range (P t))] [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Injective (P t)) (l : Λ)

/-- The deformation of the pulled-back family at time `s`:
`[z, e] ↦ [(1 - s) z, T_{z ^ m → ((1 - s) z) ^ m} e]`, with `T` the period parallel transport. -/
private noncomputable def familyDeformation (s : unitInterval) :
    letI := periodAddAction (powPullbackPeriod m r P)
    AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E) →
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  Quotient.map' (fun p ↦ (discContraction s p.1, torusFamilyParallelTransport P hinj
      (rootsOfUnityBall.powMap m r p.1) (rootsOfUnityBall.powMap m r (discContraction s p.1)) p.2))
    fun p q h ↦ by
      -- Two representatives differ by a period, which parallel transport carries to a period.
      obtain ⟨h₁, k, hk⟩ := (mem_orbit_periodAddAction_iff _).1 h
      refine (mem_orbit_periodAddAction_iff _).2 ⟨by rw [h₁], k, ?_⟩
      rw [powPullbackPeriod_apply] at hk
      rw [h₁, ← map_sub, ← hk, powPullbackPeriod_apply, torusFamilyParallelTransport_period]

private theorem familyDeformation_mk (s : unitInterval) (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    familyDeformation P hinj s (Quotient.mk _ (z, e)) =
      Quotient.mk _ (discContraction s z, torusFamilyParallelTransport P hinj
        (rootsOfUnityBall.powMap m r z) (rootsOfUnityBall.powMap m r (discContraction s z)) e) :=
  (rfl)

/-- The deformation of the pulled-back family commutes with the normalized translation action. -/
private theorem familyDeformation_smul (s : unitInterval) (ζ : rootsOfUnity m ℂ)
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    letI := logTranslationMulAction P l
    familyDeformation P hinj s (ζ • x) = ζ • familyDeformation P hinj s x := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    -- `arg ζ * i` is a logarithm of `ζ`, as `‖ζ‖ = 1`, so the coefficient of the translation is
    -- the real number `arg ζ / 2π`, and the real-linear parallel transport commutes with it.
    have hL : exp (arg ((ζ : ℂˣ) : ℂ) * I) = ((ζ : ℂˣ) : ℂ) := by
      have h := norm_mul_exp_arg_mul_I ((ζ : ℂˣ) : ℂ)
      rwa [Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property, ofReal_one, one_mul] at h
    have hc : (arg ((ζ : ℂˣ) : ℂ) * I) / (2 * π * I) =
        ((arg ((ζ : ℂˣ) : ℂ) / (2 * π) : ℝ) : ℂ) := by
      push_cast
      field_simp [I_ne_zero, Real.pi_ne_zero]
    rw [logTranslationMulAction_smul_mk_of_exp_eq P l hL, familyDeformation_mk,
      familyDeformation_mk, logTranslationMulAction_smul_mk_of_exp_eq P l hL,
      discContraction_smul, rootsOfUnityBall.powMap_smul, rootsOfUnityBall.powMap_smul, hc,
      Complex.coe_smul, Complex.coe_smul, map_add, map_smul, torusFamilyParallelTransport_period]

variable (hcont : ∀ l, Continuous fun t ↦ P t l)

include hcont in
private theorem continuous_familyDeformation :
    letI := periodAddAction (powPullbackPeriod m r P)
    Continuous fun p : unitInterval × AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E) ↦
      familyDeformation P hinj p.1 p.2 := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  have hc : Continuous fun p : unitInterval × (rootsOfUnityBall m r × E) ↦
      discContraction p.1 p.2.1 :=
    continuous_discContraction.comp (continuous_fst.prodMk continuous_snd.fst)
  exact continuous_quotient_mk'.comp (hc.prodMk
    ((continuous_torusFamilyParallelTransport P hinj hcont).comp
      (((rootsOfUnityBall.continuous_powMap.comp continuous_snd.fst).prodMk
        (rootsOfUnityBall.continuous_powMap.comp hc)).prodMk continuous_snd.snd)))

/-- The deformation of the cyclic quotient at time `s`, descended from the deformation of the
pulled-back family. -/
private noncomputable def quotientDeformation (s : unitInterval) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) →
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  Quotient.map' (familyDeformation P hinj s) fun x y h ↦ by
    obtain ⟨ζ, rfl⟩ := h
    exact ⟨ζ, (familyDeformation_smul P hinj l s ζ y).symm⟩

private theorem quotientDeformation_mk (s : unitInterval) (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    quotientDeformation P hinj l s (Quotient.mk _ (Quotient.mk _ (z, e))) =
      Quotient.mk _ (Quotient.mk _ (discContraction s z, torusFamilyParallelTransport P hinj
        (rootsOfUnityBall.powMap m r z) (rootsOfUnityBall.powMap m r (discContraction s z)) e)) :=
  (rfl)

include hcont in
private theorem continuous_quotientDeformation :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    Continuous fun p : unitInterval × orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) ↦
      quotientDeformation P hinj l p.1 p.2 := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  exact isQuotientMap_quotient_mk'.continuous_lift_prod_right
    (continuous_quotient_mk'.comp (continuous_familyDeformation P hinj hcont))

/-- At time `0` the deformation is the identity. -/
private theorem quotientDeformation_zero
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    quotientDeformation P hinj l 0 q = q := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  induction q using Quotient.inductionOn with
  | h x =>
    induction x using Quotient.inductionOn with
    | h p =>
      rw [quotientDeformation_mk, discContraction_zero, torusFamilyParallelTransport_self]
      rfl

/-- The deformation keeps the points over the centre fixed. -/
private theorem quotientDeformation_of_mem (s : unitInterval)
    {q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))}
    (hq : q ∈ torusFamilyCyclicQuotientCentralFiber P l) :
    quotientDeformation P hinj l s q = q := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  induction q using Quotient.inductionOn with
  | h x =>
    induction x using Quotient.inductionOn with
    | h p =>
      obtain ⟨z, e⟩ := p
      have hz : (z : ℂ) = 0 := (mk_mk_mem_torusFamilyCyclicQuotientCentralFiber_iff P l z e).1 hq
      rw [quotientDeformation_mk, discContraction_of_coe_eq_zero s hz,
        torusFamilyParallelTransport_self]
      rfl

/-- At time `1` the deformation lands over the centre. -/
private theorem quotientDeformation_one_mem
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :
    quotientDeformation P hinj l 1 q ∈ torusFamilyCyclicQuotientCentralFiber P l := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  induction q using Quotient.inductionOn with
  | h x =>
    induction x using Quotient.inductionOn with
    | h p =>
      rw [quotientDeformation_mk, mem_torusFamilyCyclicQuotientCentralFiber_iff,
        torusFamilyCyclicQuotientProjection_mk,
        torusFamilyProjection_mk, coe_discContraction_one, zero_pow (NeZero.ne m)]

/-! ### The central fibre as a deformation retract -/

include hinj hcont in
/-- **The cyclic quotient retracts onto its central fibre.** For a continuous family of full
lattices `P` over the disc of radius `r ^ m` and `l : Λ`, the central fibre `F = {t = 0}` of the
cyclic quotient `Q = X / C_m` of the normalized pure translation action of `l` is a strong
deformation retract of `Q`: there is a retraction `Q → F` whose composite with the inclusion is
homotopic to the identity of `Q` relative to `F`. -/
theorem exists_strong_deformation_retraction_torusFamilyCyclicQuotient :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ∃ ρ : C(orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)),
        torusFamilyCyclicQuotientCentralFiber P l),
      (∀ q : torusFamilyCyclicQuotientCentralFiber P l, ρ q = q) ∧
        Nonempty ((ContinuousMap.id _).HomotopyRel
          ((ContinuousMap.subtypeVal _).comp ρ) (torusFamilyCyclicQuotientCentralFiber P l)) :=
  exists_strong_deformation_retraction_of_homotopy (continuous_quotientDeformation P hinj l hcont)
    (quotientDeformation_zero P hinj l) (quotientDeformation_one_mem P hinj l)
    fun s _ hq ↦ quotientDeformation_of_mem P hinj l s hq

include hinj hcont in
/-- **The inclusion of the central fibre is a homotopy equivalence.** For a continuous family of
full lattices `P` over the disc of radius `r ^ m` and `l : Λ`, the inclusion of the central fibre
`F = {t = 0}` into the cyclic quotient `Q = X / C_m` of the normalized pure translation action of
`l` is a homotopy equivalence (`TauCeti.coe_torusFamilyCyclicQuotientCentralFiberHomotopyEquiv`).
Its homotopy inverse sends `[[z, e]]` to `[[0, T e]]`, with `T` the period parallel transport from
`z ^ m` to `0` (`TauCeti.coe_torusFamilyCyclicQuotientCentralFiberHomotopyEquiv_symm_mk`). -/
noncomputable def torusFamilyCyclicQuotientCentralFiberHomotopyEquiv :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    torusFamilyCyclicQuotientCentralFiber P l ≃ₕ
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  .ofDeformationRetraction (ContinuousMap.subtypeVal _)
    ⟨fun q ↦ ⟨quotientDeformation P hinj l 1 q, quotientDeformation_one_mem P hinj l q⟩,
      ((continuous_quotientDeformation P hinj l hcont).comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    (fun q ↦ Subtype.ext (quotientDeformation_of_mem P hinj l 1 q.property))
    ⟨ContinuousMap.Homotopy.symm
      { toFun := fun p ↦ quotientDeformation P hinj l p.1 p.2
        continuous_toFun := continuous_quotientDeformation P hinj l hcont
        map_zero_left := quotientDeformation_zero P hinj l
        map_one_left := fun _ ↦ rfl }⟩

/-- The homotopy equivalence `TauCeti.torusFamilyCyclicQuotientCentralFiberHomotopyEquiv` is the
inclusion of the central fibre. -/
@[simp] theorem coe_torusFamilyCyclicQuotientCentralFiberHomotopyEquiv
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      torusFamilyCyclicQuotientCentralFiber P l) :
    torusFamilyCyclicQuotientCentralFiberHomotopyEquiv P hinj l hcont q = q :=
  ContinuousMap.HomotopyEquiv.ofDeformationRetraction_apply _ _ _ _ q

/-- The homotopy inverse of the inclusion of the central fibre sends `[[z, e]]` to `[[0, T e]]`,
where `T` is the period parallel transport from `z ^ m` to `0`. -/
theorem coe_torusFamilyCyclicQuotientCentralFiberHomotopyEquiv_symm_mk
    (z₀ : rootsOfUnityBall m r) (hz₀ : (z₀ : ℂ) = 0) (z : rootsOfUnityBall m r) (e : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((torusFamilyCyclicQuotientCentralFiberHomotopyEquiv P hinj l hcont).symm
        (Quotient.mk _ (Quotient.mk _ (z, e))) : orbitRel.Quotient (rootsOfUnity m ℂ)
          (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      Quotient.mk _ (Quotient.mk _ (z₀, torusFamilyParallelTransport P hinj
        (rootsOfUnityBall.powMap m r z) (rootsOfUnityBall.powMap m r z₀) e)) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have h : discContraction 1 z = z₀ :=
    Subtype.ext ((coe_discContraction_one z).trans hz₀.symm)
  rw [← h]
  exact (congrArg Subtype.val
    (ContinuousMap.HomotopyEquiv.ofDeformationRetraction_symm_apply _ _ _ _ _)).trans
    (quotientDeformation_mk P hinj l 1 z e)

include hinj hcont in
/-- **The central fibre carries the fundamental group.** The inclusion of the central fibre
`F = {t = 0}` into the cyclic quotient `Q = X / C_m` of the normalized pure translation action
induces a bijection `π₁(F, q) → π₁(Q, q)` at every point `q` of `F`. -/
theorem bijective_fundamentalGroup_map_subtypeVal_torusFamilyCyclicQuotient
    (q : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      torusFamilyCyclicQuotientCentralFiber P l) :
    Bijective (FundamentalGroup.map
      (ContinuousMap.subtypeVal (torusFamilyCyclicQuotientCentralFiber P l)) q) := by
  -- The forward map of the homotopy equivalence is the inclusion.
  obtain ⟨f, hf, h⟩ : ∃ f : C(torusFamilyCyclicQuotientCentralFiber P l, _),
      f = ContinuousMap.subtypeVal _ ∧ Bijective (FundamentalGroup.map f q) :=
    ⟨_, ContinuousMap.HomotopyEquiv.ofDeformationRetraction_toFun _ _ _ _,
      (torusFamilyCyclicQuotientCentralFiberHomotopyEquiv P hinj l hcont
        ).fundamentalGroup_map_bijective q⟩
  subst hf
  exact h

end TauCeti
