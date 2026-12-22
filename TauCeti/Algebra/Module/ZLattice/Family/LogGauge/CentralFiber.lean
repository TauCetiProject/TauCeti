/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.FiniteQuotient
public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.ContMDiff
public import TauCeti.Algebra.Module.ZLattice.Family.MultipleFiber
public import TauCeti.Geometry.Manifold.Algebra.Quotient.OrbitRel

/-!
# The central fibre of a logarithmic transform is a torus

Let `P : D_t → (Λ →ₗ[ℤ] E)` be a family of periods over the disc of radius `r ^ m`, let
`X = (D_z × E)/Λ` be its pullback along `z ↦ z ^ m`, and let `l : Λ`. The `m`-th roots of unity act
on `X` by the normalized pure translation action `TauCeti.logTranslationMulAction`, the rotation by
`ζ` translating by `(log ζ / 2πi) • P (z ^ m) l`. The centre `u₀` of the disc is fixed by every
rotation, so the roots of unity act on the central torus `T₀ = E / L₀`, `L₀ = P₀ Λ` with `P₀`
the periods at `u₀` (`TauCeti.logTranslationFiberMulAction`, a special case of
`TauCeti.torusFamilyFiberMulAction`). The rotation by `ζ = exp (2πik/m)`
acts on `T₀` as translation by `(k / m) • P₀ l`
(`TauCeti.logTranslationFiberMulAction_smul_mk`).

So the orbits of the roots of unity on `T₀` are the classes of the cosets of the lattice
`L' = L₀ ⊔ ℤ ∙ (1 / m) • P₀ l`, that is `P₀ Λ + ℤ · P₀ l / m`
(`TauCeti.mk_mem_orbit_logTranslationFiberMulAction_iff`). This lattice is discrete
because `m` times its new generator lies in `L₀`
(`LinearMap.instDiscreteTopologyRangeSupSpanInvNatCastSMul`), and it is full when `L₀` is
(`LinearMap.instIsZLatticeRangeSupSpanInvNatCastSMul`).
Consequently the quotient `T₀ / C_m`, which is the multiple fibre `F` of the cyclic quotient
`Q = X / C_m` (`TauCeti.torusFamilyMultipleFiberEmbedding`), is the torus of `L'`: for a free
action and `C^n` periods, `T₀ / C_m` with its quotient atlas
(`TauCeti.torusFamilyLogMultipleFiberChartedSpace`) is `C^n` diffeomorphic to `E / L'`
(`TauCeti.torusFamilyLogMultipleFiberDiffeomorph`), biholomorphically for holomorphic periods and
`n = ω`. So the topology of the multiple fibre, for instance its fundamental group and its first
homology, is that of the torus of the lattice `P₀ Λ + ℤ · P₀ l / m`.

## Main definitions

* `TauCeti.logTranslationFiberMulAction`: the action of the `m`-th roots of unity on `T₀`.
* `TauCeti.torusFamilyLogMultipleFiberChartedSpace`: the quotient atlas of `T₀ / C_m`.
* `TauCeti.torusFamilyLogMultipleFiberDiffeomorph`: the diffeomorphism `T₀ / C_m ≃ E / L'`.

## Main results

* `TauCeti.logTranslationFiberMulAction_smul_mk`: on the central torus, the rotation by
  `ζ = exp (2πik/m)` translates by `(k / m) • P₀ l`.
* `TauCeti.mk_mem_orbit_logTranslationFiberMulAction_iff`: two points `[v]` and `[w]`
  of the central torus lie in one orbit exactly when `w - v ∈ P₀ Λ + ℤ · P₀ l / m`.
* `TauCeti.isManifold_torusFamilyLogMultipleFiber`,
  `TauCeti.isLocalDiffeomorph_torusFamilyLogMultipleFiber_mk`: `T₀ / C_m` is a `C^n` manifold and
  the orbit map `T₀ → T₀ / C_m` is a `C^n` local diffeomorphism.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* F. Bogomolov, Yu. Tschinkel, *Special elliptic fibrations*, §3, arXiv:math/0303044, for the
  multiple fibre of the logarithmic transform of an elliptic fibration.
-/

public section

open MulAction Complex
open scoped Real Manifold ContDiff

namespace TauCeti

section Algebra

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  [Module ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ)
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The action of the roots of unity on the central torus.** The centre `u₀` of the disc is fixed
by every rotation, so the normalized pure translation action `TauCeti.logTranslationMulAction`
restricts to an action of the `m`-th roots of unity on the central torus `E / P₀ Λ`: the action
`TauCeti.torusFamilyFiberMulAction` on the fibre over `u₀`. -/
@[expose, instance_reducible]
noncomputable def logTranslationFiberMulAction :
    MulAction (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E) :=
  torusFamilyFiberMulAction (fun _ _ ↦ AddMonoidHom.id E) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (powPullbackPeriod m r P)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (logTranslationSection_mul P l) (smul_rootsOfUnityBall_of_coe_eq_zero hu₀)

/-- **The rotations on the central torus.** At the centre `u₀` of the disc, the rotation by
`ζ = exp (2πik/m)` acts on the central torus `E / P₀ Λ` of the normalized pure translation action
as translation by `k • (1 / m) • P₀ l`. -/
theorem logTranslationFiberMulAction_smul_mk {ζ : rootsOfUnity m ℂ} {k : ℤ}
    (hζ : exp (k * (2 * π * I / m)) = ((ζ : ℂˣ) : ℂ)) (v : E) :
    letI := logTranslationFiberMulAction P l hu₀
    ζ • (Quotient.mk _ v :
        AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E) =
      Quotient.mk _ (v + k • ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l)) := by
  -- The translation section of `ζ` at the fixed point `u₀` is the class of `(k / m) • P₀ l`.
  have hβ : logTranslationSection P l ζ u₀ =
      Quotient.mk _ (u₀, (k * (m : ℂ)⁻¹) • powPullbackPeriod m r P u₀ l) := by
    rw [logTranslationSection_eq_mk_of_exp_eq P l hζ, smul_rootsOfUnityBall_of_coe_eq_zero hu₀ ζ,
      show k * (2 * π * I / m) / (2 * π * I) = k * (m : ℂ)⁻¹ by field_simp [two_pi_I_ne_zero]]
  rw [torusFamilyFiberMulAction_smul_mk, AddMonoidHom.id_apply,
    torusFamilyFiberTranslationPart_eq_mk _ _ _ _ hβ, ← Submodule.orbitRelQuotient_mk_add, mul_smul,
    Int.cast_smul_eq_zsmul]

/-- **The orbits on the central torus.** For the normalized pure translation action, two points
`[v]` and `[w]` of the central torus `E / P₀ Λ` lie in one orbit of the `m`-th roots of unity
exactly when `w - v` lies in the lattice `P₀ Λ + ℤ · P₀ l / m`. -/
theorem mk_mem_orbit_logTranslationFiberMulAction_iff (v w : E) :
    letI := logTranslationFiberMulAction P l hu₀
    (Quotient.mk _ w : AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀))
        E) ∈ orbit (rootsOfUnity m ℂ) (Quotient.mk _ v) ↔
      w - v ∈ LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) := by
  let _ := logTranslationFiberMulAction P l hu₀
  set u := (m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l
  constructor
  · intro hw
    obtain ⟨ζ, hζw⟩ := mem_orbit_iff.1 hw
    -- Write `ζ = exp (2πik/m)`.
    obtain ⟨i, -, hi⟩ := (Complex.mem_rootsOfUnity m _).1 ζ.property
    have hk : exp ((i : ℤ) * (2 * π * I / m)) = ((ζ : ℂˣ) : ℂ) := by
      rw [← hi]
      congr 1
      push_cast
      ring
    generalize (i : ℤ) = k at hk
    rw [logTranslationFiberMulAction_smul_mk P l hu₀ hk,
      Submodule.orbitRelQuotient_mk_eq_mk_iff] at hζw
    rw [show w - v = -(v + k • u - w) + k • u by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.neg_mem _ hζw))
      (Submodule.mem_sup_right (Submodule.smul_mem _ k (Submodule.mem_span_singleton_self u)))
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hb
    -- The root of unity `exp (2πik/m)` translates by `k • u`.
    have hζ : exp (k * (2 * π * I / m)) =
        (((isPrimitiveRoot_exp m (NeZero.ne m)).toRootsOfUnity ^ k : rootsOfUnity m ℂ) : ℂˣ) := by
      rw [exp_intCast_mul, Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val,
        IsPrimitiveRoot.val_toRootsOfUnity_coe]
    refine mem_orbit_iff.2 ⟨(isPrimitiveRoot_exp m (NeZero.ne m)).toRootsOfUnity ^ k, ?_⟩
    rw [logTranslationFiberMulAction_smul_mk P l hu₀ hζ,
      Submodule.orbitRelQuotient_mk_eq_mk_iff,
      show v + k • u - w = -a by
        rw [← sub_eq_zero, show v + k • u - w - -a = a + k • u - (w - v) by abel, hab, sub_self]]
    exact Submodule.neg_mem _ ha

end Algebra

section Manifold

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l : Λ) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Function.Injective (P t))
  (hfree : letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P l
    IsCancelSMul (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))
  {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0)

/-- **The atlas of the multiple fibre.** For a `C^n` family of full lattices `P` over the disc of
radius `r ^ m` and `l : Λ` whose normalized pure translation action on the pulled-back family is
free, this is the quotient atlas `TauCeti.torusFamilyFiberQuotientChartedSpace` on the orbit space
`T₀ / C_m` of the central torus, the source of the multiple-fibre embedding
`TauCeti.torusFamilyMultipleFiberEmbedding`. It does not depend on the proofs of the hypotheses,
and it is exposed so that it unfolds to that atlas. -/
@[expose, instance_reducible]
noncomputable def torusFamilyLogMultipleFiberChartedSpace :
    letI := logTranslationFiberMulAction P l hu₀
    ChartedSpace E (orbitRel.Quotient (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E)) :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  torusFamilyFiberQuotientChartedSpace (powPullbackPeriod m r P)
    (fun _ _ ↦ AddMonoidHom.id E) (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ)
    (powPullbackPeriod_smul_apply P) (logTranslationSection P l)
    (torusFamilyProjection_logTranslationSection P l) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (logTranslationSection_mul P l) (smul_rootsOfUnityBall_of_coe_eq_zero hu₀)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous) (fun _ ↦ continuous_snd)
    (fun ζ ↦ (contMDiff_logTranslationSection P hP hinj l ζ).continuous) hfree

/-- **The multiple fibre is a manifold.** For a `C^n` family of full lattices `P` over the disc of
radius `r ^ m` and `l : Λ` whose normalized pure translation action on the pulled-back family is
free, the quotient `T₀ / C_m` of the central torus with its quotient atlas is a `C^n` manifold
modelled on `E`. -/
theorem isManifold_torusFamilyLogMultipleFiber :
    letI := logTranslationFiberMulAction P l hu₀
    letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
    IsManifold 𝓘(ℂ, E) n (orbitRel.Quotient (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E)) :=
  isManifold_torusFamilyFiberQuotient (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    (fun l ↦ contMDiff_powPullbackPeriod P (hP l)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun _ ↦ contMDiff_snd) (contMDiff_logTranslationSection P hP hinj l) hfree
    (smul_rootsOfUnityBall_of_coe_eq_zero hu₀)

/-- **The orbit map onto the multiple fibre is a local diffeomorphism.** Under the hypotheses of
`TauCeti.isManifold_torusFamilyLogMultipleFiber`, the orbit map `T₀ → T₀ / C_m` is a `C^n` local
diffeomorphism for the quotient atlas. -/
theorem isLocalDiffeomorph_torusFamilyLogMultipleFiber_mk :
    letI := logTranslationFiberMulAction P l hu₀
    letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) n (Quotient.mk (orbitRel (rootsOfUnity m ℂ)
      (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E))) :=
  isLocalDiffeomorph_torusFamilyFiberQuotient_mk (powPullbackPeriod m r P)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
    (fun l ↦ contMDiff_powPullbackPeriod P (hP l)) (fun _ _ ↦ AddMonoidHom.id E)
    (Representation.trivial ℤ (rootsOfUnity m ℂ) Λ) (powPullbackPeriod_smul_apply P)
    (logTranslationSection P l) (torusFamilyProjection_logTranslationSection P l)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (logTranslationSection_mul P l)
    (fun _ ↦ contMDiff_snd) (contMDiff_logTranslationSection P hP hinj l) hfree
    (smul_rootsOfUnityBall_of_coe_eq_zero hu₀)

/-- **The multiple fibre of a logarithmic transform is a torus.** Let `P` be a `C^n` family of full
lattices over the disc of radius `r ^ m`, and let `l : Λ` be such that the normalized pure
translation action of the `m`-th roots of unity on the pulled-back family is free. Then the
quotient `T₀ / C_m` of the central torus `T₀ = E / P₀ Λ`, which is the multiple fibre of the cyclic
quotient (`TauCeti.torusFamilyMultipleFiberEmbedding`), is `C^n` diffeomorphic to the torus
`E / (P₀ Λ + ℤ · P₀ l / m)` by the map sending the orbit of `[v]` to the class of `v`. For
holomorphic periods and `n = ω` this is a biholomorphism of complex tori. -/
noncomputable def torusFamilyLogMultipleFiberDiffeomorph :
    letI := logTranslationFiberMulAction P l hu₀
    letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
    Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E)
      (orbitRel.Quotient (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E))
      (AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E) n :=
  letI := periodAddAction (powPullbackPeriod m r P)
  letI := torusFamilyChartedSpace (H := ℂ) (powPullbackPeriod m r P)
    (fun l ↦ (contMDiff_powPullbackPeriod P (hP l)).continuous)
    (fun z ↦ powPullbackPeriod_injective P z (hinj _))
  letI := logTranslationFiberMulAction P l hu₀
  letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
  Submodule.orbitRelQuotientOrbitRelQuotientDiffeomorph _ _ (rootsOfUnity m ℂ)
    (mk_mem_orbit_logTranslationFiberMulAction_iff P l hu₀)
    (isLocalDiffeomorph_torusFamilyLogMultipleFiber_mk P l hP hinj hfree hu₀)

/-- The diffeomorphism of the multiple fibre onto the torus `E / (P₀ Λ + ℤ · P₀ l / m)` sends the
orbit of the class of `v` to the class of `v`. -/
@[simp]
theorem torusFamilyLogMultipleFiberDiffeomorph_mk (v : E) :
    letI := logTranslationFiberMulAction P l hu₀
    letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
    torusFamilyLogMultipleFiberDiffeomorph P l hP hinj hfree hu₀
        (Quotient.mk _ (Quotient.mk _ v :
          AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E)) =
      (Quotient.mk _ v : AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
        ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E) := by
  simp [torusFamilyLogMultipleFiberDiffeomorph]

/-- The inverse of the diffeomorphism of the multiple fibre onto the torus
`E / (P₀ Λ + ℤ · P₀ l / m)` sends the class of `v` to the orbit of the class of `v`. -/
@[simp]
theorem torusFamilyLogMultipleFiberDiffeomorph_symm_mk (v : E) :
    letI := logTranslationFiberMulAction P l hu₀
    letI := torusFamilyLogMultipleFiberChartedSpace P l hP hinj hfree hu₀
    (torusFamilyLogMultipleFiberDiffeomorph P l hP hinj hfree hu₀).symm
        (Quotient.mk _ v : AddAction.orbitRel.Quotient
          (LinearMap.range (powPullbackPeriod m r P u₀) ⊔
            ℤ ∙ ((m : ℂ)⁻¹ • powPullbackPeriod m r P u₀ l) : Submodule ℤ E) E) =
      Quotient.mk _ (Quotient.mk _ v :
        AddAction.orbitRel.Quotient (LinearMap.range (powPullbackPeriod m r P u₀)) E) := by
  simp [torusFamilyLogMultipleFiberDiffeomorph]

end Manifold

end TauCeti
