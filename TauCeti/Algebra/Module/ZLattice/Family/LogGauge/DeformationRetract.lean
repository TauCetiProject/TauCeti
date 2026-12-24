/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Fibration
public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.CentralFiber
import TauCeti.Topology.Homotopy.Quotient

/-!
# The cyclic quotient of a logarithmic transform retracts onto its multiple fibre

Let `P : D_t → (Λ →ₗ[ℤ] E)` be a continuous family of periods of full lattices over the disc of
radius `r ^ m`, let `X = (D_z × E) / Λ` be the family over the disc of radius `r` with the
pulled-back periods `z ↦ P (z ^ m)`, and let the group `C_m` of `m`-th roots of unity act on `X` by
rotating `z` and translating by the multiples of `P (z ^ m) l / m`
(`TauCeti.logTranslationMulAction`). The orbit space `Q = X / C_m` is the local model of a
logarithmic transform: its fibre over `0` is the multiple fibre `E / L'`, for the lattice
`L' = P₀ Λ + ℤ · P₀ l / m`, where `P₀ = P 0`.

This file shows that the multiple fibre is a strong deformation retract of `Q`. The retraction
contracts the disc radially, and moves the vector `v` by the period parallel transport `T` of the
family `P`, the real linear map which carries the periods at one point to the periods at another:

`[z, v] ↦ [s z, T v]`, for `s` from `1` to `0`.

This is well defined on `Q` because the contraction of the disc commutes with rotations, and
because `T` carries the division point `P (z ^ m) l / m`, like every period, to the corresponding
point over `s z`. The action of `C_m` need not be free and nothing is assumed of the family beyond
continuity of the periods, so `l` is arbitrary.

As a consequence `Q` is homotopy equivalent to the torus `E / L'`, and the inclusion of the
multiple fibre `T₀ / C_m` in `Q` is a homotopy equivalence. In particular it is bijective on
fundamental groups (`ContinuousMap.HomotopyEquiv.fundamentalGroup_map_bijective`) and on homology.

## Main declarations

* `TauCeti.logTranslationQuotient_mk_eq_mk_iff`: when two points of `D_z × E` have the same image
  in `Q`.
* `TauCeti.logTranslationQuotientCentralInclusion`: the inclusion `E / L' → Q` of the multiple
  fibre, `[v] ↦ [0, v]`.
* `TauCeti.logTranslationQuotientRetraction`: the retraction `Q → E / L'`, `[z, v] ↦ [T v]`.
* `TauCeti.logTranslationQuotientRetraction_comp_centralInclusion`,
  `TauCeti.logTranslationQuotientCentralInclusion_comp_retraction_homotopicRel`: these maps
  exhibit the multiple fibre as a strong deformation retract of `Q`.
* `TauCeti.logTranslationQuotientHomotopyEquiv`: the homotopy equivalence `Q ≃ₕ E / L'`.
* `TauCeti.torusFamilyLogMultipleFiberHomotopyEquiv`: the homotopy equivalence `T₀ / C_m ≃ₕ Q`
  given by the inclusion of the orbit space of the central fibre.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* A. Hatcher, *Algebraic Topology*, Chapter 0, for deformation retractions.
-/

public section

open MulAction Complex ContinuousMap
open scoped Real

namespace TauCeti

/-- Rotating by the `k`-th power of `exp (2πi / m)` does not change the `m`-th power. -/
private theorem powMap_eq_powMap_of_eq_exp_mul {m : ℕ} [NeZero m] {r : ℝ} {k : ℤ}
    {z z' : rootsOfUnityBall m r} (h : (z' : ℂ) = exp (k * (2 * π * I / m)) * z) :
    rootsOfUnityBall.powMap m r z' = rootsOfUnityBall.powMap m r z := by
  refine Subtype.ext ?_
  rw [rootsOfUnityBall.coe_powMap, rootsOfUnityBall.coe_powMap, h, mul_pow,
    ← Complex.exp_natCast_mul, show (m : ℂ) * (k * (2 * π * I / m)) = k * (2 * π * I) by
      field_simp [NeZero.ne (m : ℂ)], exp_int_mul_two_pi_mul_I, one_mul]

section Algebra

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  [Module ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)

/-- **The orbit relation of the cyclic quotient.** Two points `(z, v)` and `(z', v')` of `D_z × E`
have the same image in `Q = X / C_m` exactly when `z'` is the rotation of `z` by the `k`-th power of
`exp (2πi / m)`, and `v'` differs from `v` by a period at `z ^ m` plus `k · P (z ^ m) l / m`, for
some integer `k`. -/
theorem logTranslationQuotient_mk_eq_mk_iff (z z' : rootsOfUnityBall m r) (v v' : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (Quotient.mk _ (Quotient.mk _ (z', v')) : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      Quotient.mk _ (Quotient.mk _ (z, v)) ↔
    ∃ (k : ℤ) (μ : Λ), (z' : ℂ) = exp (k * (2 * π * I / m)) * z ∧
      v' = v + powPullbackPeriod m r P z μ + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P z l) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hcoef (k : ℤ) : (k * (2 * π * I / m) / (2 * π * I)) • powPullbackPeriod m r P z l =
      k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P z l) := by
    rw [show k * (2 * π * I / m) / (2 * π * I) = k * (m : ℂ)⁻¹ by field_simp [two_pi_I_ne_zero],
      mul_smul, Int.cast_smul_eq_zsmul]
  rw [Quotient.eq, orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨ζ, hζ⟩
    obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity m _).1 ζ.property
    have hk : exp ((i : ℤ) * (2 * π * I / m)) = ((ζ : ℂˣ) : ℂ) := by
      rw [← hi]
      congr 1
      push_cast
      ring
    generalize (i : ℤ) = k at hk
    rw [logTranslationMulAction_smul_mk_of_exp_eq P l hk, ← powPullbackPeriod_apply P, hcoef,
      eq_comm, Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff] at hζ
    obtain ⟨hz, μ, hμ⟩ := hζ
    refine ⟨k, μ, ?_, ?_⟩
    · rw [hk, show z' = ζ • z from hz, SubMulAction.val_smul, rootsOfUnity.smul_eq_mul]
    · simp only [powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul] at hμ ⊢
      rw [hμ]
      abel
  · rintro ⟨k, μ, hz, rfl⟩
    have hk : exp (k * (2 * π * I / m)) =
        (((isPrimitiveRoot_exp m (NeZero.ne m)).toRootsOfUnity ^ k : rootsOfUnity m ℂ) : ℂˣ) := by
      rw [exp_intCast_mul, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val,
        IsPrimitiveRoot.val_toRootsOfUnity_coe]
    refine ⟨(isPrimitiveRoot_exp m (NeZero.ne m)).toRootsOfUnity ^ k, ?_⟩
    rw [logTranslationMulAction_smul_mk_of_exp_eq P l hk, ← powPullbackPeriod_apply P, hcoef,
      eq_comm, Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff]
    refine ⟨Subtype.ext ?_, μ, ?_⟩
    · rw [hz, hk, SubMulAction.val_smul, rootsOfUnity.smul_eq_mul]
    · simp only [powPullbackPeriod_apply, rootsOfUnityBall.powMap_smul]
      abel

end Algebra

section Inclusion

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  [Module ℂ E] [TopologicalSpace E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The inclusion of the multiple fibre.** The continuous map `[v] ↦ [0, v]` from the torus
`E / (P₀ Λ + ℤ · P₀ l / m)` to the cyclic quotient `Q`. The centre of the disc is given as a point
`u₀` with `u₀ = 0`. -/
noncomputable def logTranslationQuotientCentralInclusion :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    C(AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E,
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  ⟨Quotient.lift (fun v ↦ Quotient.mk _ (Quotient.mk _ (u₀, v))) fun v' v h ↦ by
      obtain ⟨_, ⟨μ, rfl⟩, _, hb, hab⟩ :=
        Submodule.mem_sup.1 ((Submodule.orbitRelQuotient_mk_eq_mk_iff _).1 (Quotient.sound h))
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hb
      exact (logTranslationQuotient_mk_eq_mk_iff P l u₀ u₀ v v').2
        ⟨k, μ, by rw [hu₀, mul_zero], by rw [add_assoc, hab, add_sub_cancel]⟩,
    continuous_quot_lift _ <| continuous_quotient_mk'.comp <| continuous_quotient_mk'.comp <|
      continuous_const.prodMk continuous_id⟩

/-- The inclusion of the multiple fibre sends `[v]` to `[0, v]`. -/
@[simp]
theorem logTranslationQuotientCentralInclusion_mk (v : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    logTranslationQuotientCentralInclusion P l hu₀ (Quotient.mk _ v) =
      Quotient.mk _ (Quotient.mk _ (u₀, v)) :=
  (rfl)

end Inclusion

section Retraction

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hcont : ∀ l, Continuous fun t ↦ P t l) (hinj : ∀ t, Function.Injective (P t))

/-- Period parallel transport from `z ^ m` to `z' ^ m` carries a translation by a period of the
pulled-back family and a multiple of the `m`-division point `m⁻¹ • P (z ^ m) l` to the
corresponding translation at `z'`: it is real linear and carries periods to periods. -/
theorem torusFamilyParallelTransport_add_powPullbackPeriod (z z' : rootsOfUnityBall m r) (v : E)
    (μ : Λ) (k : ℤ) :
    torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r z)
        (rootsOfUnityBall.powMap m r z') (v + powPullbackPeriod m r P z μ +
          k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P z l)) =
      torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r z)
        (rootsOfUnityBall.powMap m r z') v + powPullbackPeriod m r P z' μ +
          k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P z' l) := by
  simp only [powPullbackPeriod_apply, map_add, map_zsmul, map_inv_natCast_smul _ ℂ ℂ,
    torusFamilyParallelTransport_period]

/-- The map `(z, v) ↦ [T v]` from `D_z × E` to `E / (P₀ Λ + ℤ · P₀ l / m)`, for the period parallel
transport `T` from `z ^ m` to the centre. -/
private noncomputable def retractionLift (u₀ : rootsOfUnityBall m r) :
    C(rootsOfUnityBall m r × E,
      AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E) :=
  ⟨fun p ↦ Quotient.mk _ (torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r p.1)
      (rootsOfUnityBall.powMap m r u₀) p.2),
    continuous_quotient_mk'.comp <| (continuous_torusFamilyParallelTransport P hinj hcont).comp
      (((rootsOfUnityBall.continuous_powMap.comp continuous_fst).prodMk
        continuous_const).prodMk continuous_snd)⟩

/-- The map `(z, v) ↦ [T v]` is constant on the fibres of `D_z × E → Q`. -/
private theorem retractionLift_eq_of_mk_eq (u₀ : rootsOfUnityBall m r)
    ⦃p q : rootsOfUnityBall m r × E⦄
    (h : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      (Quotient.mk _ (Quotient.mk _ p) : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
        Quotient.mk _ (Quotient.mk _ q)) :
    retractionLift P l hcont hinj u₀ p = retractionLift P l hcont hinj u₀ q := by
  obtain ⟨z', v'⟩ := p
  obtain ⟨z, v⟩ := q
  obtain ⟨k, μ, hz, rfl⟩ := (logTranslationQuotient_mk_eq_mk_iff P l z z' v v').1 h
  simp only [retractionLift, ContinuousMap.coe_mk]
  rw [powMap_eq_powMap_of_eq_exp_mul hz, torusFamilyParallelTransport_add_powPullbackPeriod,
    Submodule.orbitRelQuotient_mk_eq_mk_iff, add_assoc, add_sub_cancel_left]
  exact Submodule.add_mem_sup ⟨μ, rfl⟩
    (Submodule.smul_mem _ k (Submodule.mem_span_singleton_self _))

/-- **The retraction onto the multiple fibre.** The continuous map `[z, v] ↦ [T v]` from the cyclic
quotient `Q` to the torus `E / (P₀ Λ + ℤ · P₀ l / m)`, where `T` is the period parallel transport
from `z ^ m` to `u₀ ^ m`. It is a retraction when `u₀` is the centre of the disc
(`TauCeti.logTranslationQuotientRetraction_comp_centralInclusion`). -/
noncomputable def logTranslationQuotientRetraction (u₀ : rootsOfUnityBall m r) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    C(orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)),
      AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  ⟨Quotient.lift (Quotient.lift (retractionLift P l hcont hinj u₀)
      fun _ _ h ↦ retractionLift_eq_of_mk_eq P l hcont hinj u₀
        (congrArg (Quotient.mk _) (Quotient.sound h))) <| by
      rintro ⟨p⟩ ⟨q⟩ h
      exact retractionLift_eq_of_mk_eq P l hcont hinj u₀ (Quotient.sound h),
    continuous_quot_lift _ <| continuous_quot_lift _ (retractionLift P l hcont hinj u₀).continuous⟩

/-- The retraction sends `[z, v]` to the class of the transported vector. -/
@[simp]
theorem logTranslationQuotientRetraction_mk (u₀ z : rootsOfUnityBall m r) (v : E) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    logTranslationQuotientRetraction P l hcont hinj u₀ (Quotient.mk _ (Quotient.mk _ (z, v))) =
      Quotient.mk _ (torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r z)
        (rootsOfUnityBall.powMap m r u₀) v) :=
  (rfl)

variable {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- The retraction is the identity on the multiple fibre. -/
theorem logTranslationQuotientRetraction_comp_centralInclusion :
    (logTranslationQuotientRetraction P l hcont hinj u₀).comp
      (logTranslationQuotientCentralInclusion P l hu₀) = ContinuousMap.id _ := by
  ext x
  induction x using Quotient.inductionOn with | h v =>
  simp

include hcont in
/-- The contraction `(s, z, v) ↦ (s z, T v)` of `D_z × E` is continuous. -/
private theorem continuous_scale_parallelTransport :
    Continuous fun p : unitInterval × (rootsOfUnityBall m r × E) ↦
      (rootsOfUnityBall.scale p.1 p.2.1,
        torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r p.2.1)
          (rootsOfUnityBall.powMap m r (rootsOfUnityBall.scale p.1 p.2.1)) p.2.2) := by
  have hs := rootsOfUnityBall.continuous_scale (m := m) (r := r) |>.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
      Continuous fun p : unitInterval × (rootsOfUnityBall m r × E) ↦ (p.1, p.2.1))
  have hpow := rootsOfUnityBall.continuous_powMap (m := m) (r := r)
  exact hs.prodMk ((continuous_torusFamilyParallelTransport P hinj hcont).comp
    (((hpow.comp (continuous_fst.comp continuous_snd)).prodMk (hpow.comp hs)).prodMk
      (continuous_snd.comp continuous_snd)))

/-- The contraction `(z, v) ↦ (s z, T v)` of `D_z × E` descends to `Q`. -/
private theorem mk_scale_parallelTransport_eq_of_mk_eq (s : unitInterval)
    {z z' : rootsOfUnityBall m r} {v v' : E}
    (h : letI := periodAddAction (powPullbackPeriod m r P)
      letI := logTranslationMulAction P l
      (Quotient.mk _ (Quotient.mk _ (z', v')) : orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
        Quotient.mk _ (Quotient.mk _ (z, v))) :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    (Quotient.mk _ (Quotient.mk _ (rootsOfUnityBall.scale s z',
        torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r z')
          (rootsOfUnityBall.powMap m r (rootsOfUnityBall.scale s z')) v')) :
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) =
      Quotient.mk _ (Quotient.mk _ (rootsOfUnityBall.scale s z,
        torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r z)
          (rootsOfUnityBall.powMap m r (rootsOfUnityBall.scale s z)) v)) := by
  obtain ⟨k, μ, hz, rfl⟩ := (logTranslationQuotient_mk_eq_mk_iff P l z z' v v').1 h
  have hs : (rootsOfUnityBall.scale s z' : ℂ) =
      exp (k * (2 * π * I / m)) * rootsOfUnityBall.scale s z := by
    simp [hz, mul_left_comm]
  refine (logTranslationQuotient_mk_eq_mk_iff P l _ _ _ _).2 ⟨k, μ, hs, ?_⟩
  rw [powMap_eq_powMap_of_eq_exp_mul hz, powMap_eq_powMap_of_eq_exp_mul hs]
  exact torusFamilyParallelTransport_add_powPullbackPeriod P l hinj _ _ v μ k

/-- **The multiple fibre is a strong deformation retract of the cyclic quotient.** The retraction of
`Q` onto the multiple fibre is homotopic to the identity of `Q`, by a homotopy which fixes every
point of the multiple fibre. -/
theorem logTranslationQuotientCentralInclusion_comp_retraction_homotopicRel :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    ((logTranslationQuotientCentralInclusion P l hu₀).comp
      (logTranslationQuotientRetraction P l hcont hinj u₀)).HomotopicRel (ContinuousMap.id _)
        (Set.range (logTranslationQuotientCentralInclusion P l hu₀)) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  have hq := (isOpenQuotientMap_logTranslationQuotient_mk P l hcont).isQuotientMap
  let q : C(rootsOfUnityBall m r × E, orbitRel.Quotient (rootsOfUnity m ℂ)
    (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) := ⟨_, hq.continuous⟩
  let i := logTranslationQuotientCentralInclusion P l hu₀
  let ρ := logTranslationQuotientRetraction P l hcont hinj u₀
  have h0 (z : rootsOfUnityBall m r) : rootsOfUnityBall.scale 0 z = u₀ :=
    Subtype.ext (by simp [hu₀])
  -- Upstairs, contract the disc and transport the vector along the contraction.
  let F : ((i.comp ρ).comp q).Homotopy q :=
    { toFun p := q (rootsOfUnityBall.scale p.1 p.2.1,
        torusFamilyParallelTransport P hinj (rootsOfUnityBall.powMap m r p.2.1)
          (rootsOfUnityBall.powMap m r (rootsOfUnityBall.scale p.1 p.2.1)) p.2.2)
      continuous_toFun := q.continuous.comp (continuous_scale_parallelTransport P hcont hinj)
      map_zero_left p := by
        obtain ⟨z, v⟩ := p
        simp [h0, i, ρ, q]
      map_one_left p := by simp }
  have hF (t : unitInterval) (x y) (hxy : q x = q y) : F (t, x) = F (t, y) :=
    mk_scale_parallelTransport_eq_of_mk_eq P l hinj t hxy
  let G : (i.comp ρ).Homotopy (ContinuousMap.id _) :=
    hq.liftHomotopy F hF (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨⟨G, ?_⟩⟩
  rintro t _ ⟨x, rfl⟩
  induction x using Quotient.inductionOn with | h v =>
  have hs : rootsOfUnityBall.scale t u₀ = u₀ := Subtype.ext (by simp [hu₀])
  have hi : i (ρ (i (Quotient.mk _ v))) = i (Quotient.mk _ v) := by simp [i, ρ]
  refine Eq.trans ?_ hi.symm
  refine (hq.liftHomotopy_apply F hF (fun _ ↦ rfl) (fun _ ↦ rfl) t (u₀, v)).trans ?_
  -- `F` is defined by its formula, evaluated here at the point `(u₀, v)` over the centre.
  have hFt : F (t, (u₀, v)) = q (rootsOfUnityBall.scale t u₀, torusFamilyParallelTransport P hinj
      (rootsOfUnityBall.powMap m r u₀)
      (rootsOfUnityBall.powMap m r (rootsOfUnityBall.scale t u₀)) v) := rfl
  rw [hFt, hs]
  simp [q, i]

/-- **The cyclic quotient is homotopy equivalent to a torus.** The homotopy equivalence
`Q ≃ₕ E / (P₀ Λ + ℤ · P₀ l / m)` given by the retraction onto the multiple fibre, with the inclusion
of the multiple fibre as homotopy inverse. -/
noncomputable def logTranslationQuotientHomotopyEquiv :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) ≃ₕ
      AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E where
  toFun := logTranslationQuotientRetraction P l hcont hinj u₀
  invFun := logTranslationQuotientCentralInclusion P l hu₀
  left_inv := (logTranslationQuotientCentralInclusion_comp_retraction_homotopicRel
    P l hcont hinj hu₀).homotopic
  right_inv := by rw [logTranslationQuotientRetraction_comp_centralInclusion]

/-- The homotopy equivalence `Q ≃ₕ E / (P₀ Λ + ℤ · P₀ l / m)` is the retraction. -/
@[simp]
theorem logTranslationQuotientHomotopyEquiv_toFun :
    (logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).toFun =
      logTranslationQuotientRetraction P l hcont hinj u₀ :=
  (rfl)

/-- The homotopy inverse of `TauCeti.logTranslationQuotientHomotopyEquiv` is the inclusion of the
multiple fibre. -/
@[simp]
theorem logTranslationQuotientHomotopyEquiv_invFun :
    (logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).invFun =
      logTranslationQuotientCentralInclusion P l hu₀ :=
  (rfl)

/-- **The inclusion of the multiple fibre is a homotopy equivalence.** The homotopy equivalence
`T₀ / C_m ≃ₕ Q` from the orbit space of the central fibre `T₀ = E / P₀ Λ`. Its underlying map is the
inclusion `[[v]] ↦ [[0, v]]`, by `TauCeti.coe_torusFamilyLogMultipleFiberHomotopyEquiv`. -/
noncomputable def torusFamilyLogMultipleFiberHomotopyEquiv :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    letI := logTranslationFiberMulAction P l hu₀
    orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E) ≃ₕ
      orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := logTranslationMulAction P l
  letI := logTranslationFiberMulAction P l hu₀
  (Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph _ _ (rootsOfUnity m ℂ)
    (mk_mem_orbit_logTranslationFiberMulAction_iff P l hu₀)).toHomotopyEquiv.trans
    (logTranslationQuotientHomotopyEquiv P l hcont hinj hu₀).symm

/-- The homotopy equivalence `T₀ / C_m ≃ₕ Q` is the map of orbit spaces induced by the equivariant
inclusion `TauCeti.torusFamilyFiberMulActionHom` of the central fibre in the family. -/
@[simp]
theorem coe_torusFamilyLogMultipleFiberHomotopyEquiv :
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    letI := logTranslationFiberMulAction P l hu₀
    ⇑(torusFamilyLogMultipleFiberHomotopyEquiv P l hcont hinj hu₀).toFun =
      MulActionHom.orbitRelQuotientMap
        (torusFamilyFiberMulActionHom (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
          (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
          (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
          (logTranslationSection_mul P l) (smul_rootsOfUnityBall_of_coe_eq_zero hu₀)) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  let _ := logTranslationFiberMulAction P l hu₀
  funext x
  induction x using Quotient.inductionOn with | h x =>
  induction x using Quotient.inductionOn with | h v =>
  have h : (torusFamilyLogMultipleFiberHomotopyEquiv P l hcont hinj hu₀).toFun
      (Quotient.mk _ (Quotient.mk _ v)) = logTranslationQuotientCentralInclusion P l hu₀
        (Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph _ _ (rootsOfUnity m ℂ)
          (mk_mem_orbit_logTranslationFiberMulAction_iff P l hu₀)
            (Quotient.mk _ (Quotient.mk _ v))) := (rfl)
  rw [h, Submodule.orbitRelQuotientOrbitRelQuotientHomeomorph_mk,
    logTranslationQuotientCentralInclusion_mk]
  exact ((MulActionHom.orbitRelQuotientMap_mk _ _).trans
    (congrArg _ ((congrFun (coe_torusFamilyFiberMulActionHom _ _ _ _ _ _ _ _ _ _) _).trans
      (torusFamilyFiberMap_mk _ _ _)))).symm

end Retraction

end TauCeti
