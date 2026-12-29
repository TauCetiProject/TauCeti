/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Cylinder.Area
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homotopy.CylinderLoops.Integral

/-!
# The energy of a Floer cylinder at cap classes of its asymptotic loops

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a closed manifold,
whose loops `t ↦ u(s, t)` converge to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, in `C¹` through
charts as the loops of a finite-energy Floer cylinder converge at nondegenerate orbits. Its loops
sweep out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`), along which
cap classes `κ₁` of `γ₁` lift to cap classes of `γ₀`
(`TauCeti.Floer.SphericalCapClass.transportAlong`). The differentials and continuation maps of
capped Floer theory count Floer cylinders in the class `κ₁ ⊔_u -ᵥ κ₀` of the period group relative
to cap classes `κ₁`, `κ₀` of the two ends, where `κ₁ ⊔_u` is the lift of `κ₁` along `u`. This file
writes the energy identity of a Floer cylinder in these terms, using the area of the lifted cap
class (`TauCeti.Floer.SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area`).

* **The energy identity at cap classes.** For a perturbation `K = K_s ds + K_t dt` which is `H₀ dt`
  on `s ≤ -c` and `H₁ dt` on `s ≥ c`, with curvature `R_K` integrable along `u`, the energies of `u`
  over the rectangles `[-T, T] × [0, 1]` converge to

  `A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + ω(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`,

  where `A_H(γ, κ)` is the capped action `TauCeti.Floer.SphericalCapClass.action`. So when the
  energy density is integrable this is the energy of `u`
  (`integral_floerEnergyDensity_eq_action_sub_action` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`, and
  `integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit` when the loops converge in `C¹`
  without lying in charts). For a Floer cylinder, `K = H dt` and `R_K = 0`; for a
  continuation cylinder, `K = H_s dt` and `R_K = ∂_s H`. No integrability of `u^* σ` is needed.
* **The energy cutoff and the lower area bound.** When `u` solves the Floer equation for almost
  complex structures tamed by `ω`, its energy density is nonnegative and its energies over the
  rectangles `[-T, T] × [0, 1]` converge, so it is integrable, and if `∫ R_K(u) ≥ -C`, its energy
  over every region of the cylinder is at most
  `A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + ω(κ₁ ⊔_u -ᵥ κ₀) + C`
  (`integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add`), and this
  combination is at least `-C` (`neg_le_action_sub_action_of_isComplexLinearMap`). This is the
  lower bound on the area of the classes of Floer cylinders between given capped orbits behind the
  support of the matrices of the Floer differential and of continuation maps over the Novikov
  ring.

**Orientations.** The torsor `TauCeti.Floer.SphericalCapClass` orients caps from the loop to their
centre, so recapping by a class `B` lowers the capped action by the area of `B`
(`TauCeti.Floer.SphericalCapClass.action_vadd`), and the class `κ₁ ⊔_u -ᵥ κ₀` enters the identity
with a plus sign. For the lifted cap class `κ₀ = κ₁ ⊔_u` the area term vanishes, and the identity
is `E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₁ ⊔_u) - ∫ R_K(u)`; for a Floer cylinder, where `R_K = 0`,
this is the drop of the capped action from the input at `s → ∞` to the output at `s → -∞`.

**The proof.** The energy identity follows from the identity on the rectangles
`[-T, T] × [0, 1]` (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`):
its symplectic area converges to the change of area of the lifted cap class, and its Hamiltonian
terms converge to those of the asymptotic loops
(`TauCeti.tendsto_intervalIntegral_of_tendsto_cylinderLoops`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the energy of Floer
  cylinders.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the action filtration.
-/

public section

open Set Real Function MeasureTheory Filter CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G V₀ V₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {Ks Kt : ℝ × ℝ → M → ℝ} {H₀ H₁ : ℝ → M → ℝ} {c₀ : ℝ} {u : ℝ × ℝ → M}
  {Φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₀ : ℝ → V₀}
  {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
  {x₀ x₁ : M} {γ₀ : Path x₀ x₀} {γ₁ : Path x₁ x₁}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- If the ends of `u` converge in `C¹` through charts of `M`, their loops converge in `C¹`. -/
private theorem hasLoopLimit_of_partialDiffeomorph
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε) :
    HasLoopLimit I (fun z ↦ u (-z.1, z.2)) (Φ₀.symm ∘ ξ₀) ∧ HasLoopLimit I u (Φ₁.symm ∘ ξ₁) :=
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by simp)
  have hneg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 fun z : ℝ × ℝ ↦ (-z.1, z.2) :=
    (contDiff_neg.prodMap contDiff_id).contMDiff
  ⟨.of_partialDiffeomorph (a := 0) (hu₁.comp hneg).contMDiffOn hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀,
    .of_partialDiffeomorph (a := 0) hu₁.contMDiffOn hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁⟩

/-- **The energies over growing rectangles.** Under the hypotheses of
`integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit`, without integrability of the
energy density, the energies of `u` over the rectangles `[-T, T] × [0, 1]` converge to
`A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`. -/
private theorem tendsto_setIntegral_floerEnergyDensity_Icc_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    {g₀ g₁ : ℝ → M} (hg₀ : HasLoopLimit I (fun z ↦ u (-z.1, z.2)) g₀) (hg₁ : HasLoopLimit I u g₁)
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    Tendsto (fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) atTop
      (𝓝 (SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₀ (-c₀, t) le_rfl
  have hH₁c : Continuous (uncurry H₁) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₁ (c₀, t) le_rfl
  -- The symplectic area over `[-T, T] × [0, 1]` converges to the change of area along `u`.
  have hA := SphericalCapClass.tendsto_rectangleIntegral_area_transportAlong_sub_area hu hup h₀ h₁
    hg₀ hg₁ ha₀ ha₁ hc₀ hc₁ κ₁
  -- The Hamiltonian terms at the two ends converge to those of the asymptotic loops.
  have hh₁ := tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₁c hu.continuous h₁
  have hh₀ := (tendsto_intervalIntegral_of_tendsto_cylinderLoops hH₀c hu.continuous h₀).comp
    tendsto_neg_atTop_atBot
  have hRT := tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hR
  have hT := (((hA.add hh₁).sub hh₀).sub hRT).congr'
    (f₂ := fun T ↦ ∫ z in Icc (-T) T ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z) ?_
  · -- The limit is the combination of capped actions and the area of the class.
    convert hT using 2
    rw [SphericalCapClass.action_eq_neg_area_add, SphericalCapClass.action_eq_neg_area_add,
      ← SphericalCapClass.area_sub_area ha₀ hc₀]
    ring
  · -- Far out on the ends, the energy identity holds on the rectangle `[-T, T] × [0, 1]`.
    filter_upwards [eventually_ge_atTop |c₀|] with T hT
    have hT₀ : 0 ≤ T := (abs_nonneg c₀).trans hT
    rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ (hu.of_le (by simp))
      (fun s _ ↦ hKsu s) (by linarith) (by linarith [le_abs_self c₀])
      (by linarith [le_abs_self c₀])]
    simp only [eval₂_mfderiv_stdComplexLine ω, id, comp_apply]
    rw [← (hσ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨by linarith, zero_le_one⟩), ← Icc_prod_Icc]

/-- **The energy identity of a cylinder at cap classes of its asymptotic loops, for `C¹` convergence
of the loops.** This is
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` with the
convergence of the ends through charts of `M` replaced by the `C¹` convergence of their loops
(`TauCeti.Floer.HasLoopLimit`): those of `u` as `s → ∞`, and those of `(s, t) ↦ u(-s, t)`. This
applies when the asymptotic loops do not lie in charts. -/
theorem integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit
    (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    {g₀ g₁ : ℝ → M} (hg₀ : HasLoopLimit I (fun z ↦ u (-z.1, z.2)) g₀) (hg₁ : HasLoopLimit I u g₁)
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) :=
  tendsto_nhds_unique
    (tendsto_setIntegral_Icc_prod tendsto_neg_atTop_atBot tendsto_id measurableSet_Icc hE)
    (tendsto_setIntegral_floerEnergyDensity_Icc_prod hω hKs hKt hK₀ hK₁ hu hup hKsu hR h₀ h₁ hg₀ hg₁
      ha₀ ha₁ hc₀ hc₁ κ₀ κ₁)

/-- **The energy identity of a Floer cylinder at cap classes of its asymptotic loops.** Let `ω` be
a closed nondegenerate two-form on a compact manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)`
which is the integral of `ω` on spherical classes based at the base points of the loops `γ₀` and
`γ₁` below. Let `K = K_s ds + K_t dt` be a `C¹` perturbation with `K_t = H₀` for `s ≤ -c₀` and
`K_t = H₁` for `s ≥ c₀`, whose `ds` components agree along the two edges of `u`, such as `H dt`
for a Floer cylinder or `H_s dt` for a continuation cylinder. Let `u` be a smooth map of period one
in its second coordinate whose energy density and curvature term are integrable over the cylinder
`ℝ × [0, 1]`, and whose loops converge to `γ₀` as `s → -∞` and `γ₁` as `s → ∞`, in `C¹` through
charts as for a Floer solution at nondegenerate orbits. Then for cap classes `κ₀`, `κ₁` of these
loops

`∫ E = A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) - ∫ R_K(u)`,

where `A_H` is the capped action `TauCeti.Floer.SphericalCapClass.action`, `κ₁ ⊔_u` the cap class
of `γ₀` lifted from `κ₁` along `u`, and `a(κ₁ ⊔_u -ᵥ κ₀)` the area `TauCeti.Floer.PeriodGroup.area`
of the class of `u` relative to the two cap classes. The smooth based caps `hc₀`, `hc₁` of the
asymptotic loops define their actions. -/
theorem integral_floerEnergyDensity_eq_action_sub_action (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) :=
  have hg := hasLoopLimit_of_partialDiffeomorph hu hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁
    hconv₁
  integral_floerEnergyDensity_eq_action_sub_action_of_hasLoopLimit hω hKs hKt hK₀ hK₁ hu hup hKsu hE
    hR h₀ h₁ hg.1 hg.2 ha₀ ha₁ hc₀ hc₁ κ₀ κ₁

/-- **The energy cutoff of a Floer cylinder at cap classes of its asymptotic loops.** Under the
hypotheses of `integral_floerEnergyDensity_eq_action_sub_action`, without integrability of the
energy density, let `u` solve the Floer equation `(du - X_K)^{0,1} = 0` on the cylinder for almost
complex structures `J z` on the tangent spaces `T_{u(z)} M` tamed by `ω`, with integrated curvature
at least `-C`. Then the energy density of `u` is integrable over the cylinder, and its energy over
every region `Ω` of the cylinder is at most
`A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀) + C`: bounding the actions and the area of the
class of `u` bounds its energy. -/
theorem integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add
    (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁)
    {C : ℝ} (hC : -C ≤ ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ univ ×ˢ Icc 0 1) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) ∧
      ∫ z in Ω, ω.floerEnergyDensity Ks Kt u z ≤
        SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
          SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
          PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
            (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) + C := by
  have hnn : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, 0 ≤ ω.floerEnergyDensity Ks Kt u z :=
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  have hg := hasLoopLimit_of_partialDiffeomorph hu hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁
    hconv₁
  have hlim := tendsto_setIntegral_floerEnergyDensity_Icc_prod hω hKs hKt hK₀ hK₁ hu hup hKsu hR h₀
    h₁ hg.1 hg.2 ha₀ ha₁ hc₀ hc₁ κ₀ κ₁
  -- The energies over `[-n, n] × [0, 1]` converge, so they are bounded, and the energy density is
  -- integrable.
  have hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) :=
    integrableOn_univ_prod_of_setIntegral_Icc_prod_le measurableSet_Icc hnn
      (fun n ↦ hω.integrableOn_floerEnergyDensity isOpen_univ (hu.of_le (by simp)).contMDiffOn
        hKs.contMDiffOn hKt.contMDiffOn (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
        (hR.mono_set (prod_mono (subset_univ _) le_rfl)))
      ((hlim.comp tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (lt_add_one _)))
  refine ⟨hE, ?_⟩
  have hmono : ∫ z in Ω, ω.floerEnergyDensity Ks Kt u z ≤
      ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z :=
    setIntegral_mono_set hE
      ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).2 (ae_of_all _ hnn))
      (Eventually.of_forall hΩ)
  rw [integral_floerEnergyDensity_eq_action_sub_action hω hKs hKt hK₀ hK₁ hu hup hKsu hE hR h₀ h₁
    hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ ha₀ ha₁ hc₀ hc₁ κ₀ κ₁] at hmono
  linarith

/-- **The capped actions of a Floer cylinder are bounded below.** Under the hypotheses of
`integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add`, the capped action of
the input minus that of the output plus the area of the class of `u` is at least `-C`:

`-C ≤ A_{H₁}(γ₁, κ₁) - A_{H₀}(γ₀, κ₀) + a(κ₁ ⊔_u -ᵥ κ₀)`.

This is the lower bound on the area of the classes of Floer cylinders between given capped orbits
behind the support of the matrices of the Floer differential (`C = 0`) and of continuation maps
over the Novikov ring. -/
theorem neg_le_action_sub_action_of_isComplexLinearMap (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₀ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1))
    (h₀ : Tendsto (cylinderLoops u hu.continuous) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu.continuous) atTop (𝓝 γ₁.toContinuousMap))
    (hξ₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₀) (hξp₀ : Periodic ξ₀ 1)
    (hξΦ₀ : ∀ t, ξ₀ t ∈ Φ₀.target) (hsrc₀ : ∀ᶠ s in atTop, ∀ t, u (-s, t) ∈ Φ₀.source)
    (hconv₀ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₀ (u (-s, t)) - ξ₀ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ₀ (u (-z.1, z.2))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₀ t)‖ ≤ ε)
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target) (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (s, t)) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (ha₀ : ∀ b, a (hurewiczIntHom M x₀ 1 b) = sphereIntegralHom x₀ hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M x₁ 1 b) = sphereIntegralHom x₁ hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (κ₀ : SphericalCapClass a c γ₀) (κ₁ : SphericalCapClass a c γ₁)
    {C : ℝ} (hC : -C ≤ ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z) (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    -C ≤ SphericalCapClass.action hσ hdσ ha₁ H₁ hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha₀ H₀ hc₀ κ₀ +
        PeriodGroup.area _ _ (SphericalCapClass.transportAlong (cylinderLoopHomotopy hu.continuous
          (apply_mk_zero_eq_apply_mk_one hup) h₀ h₁) κ₁ -ᵥ κ₀) := by
  have h := (integrableOn_floerEnergyDensity_and_setIntegral_le_action_sub_action_add hω hKs hKt
    hK₀ hK₁ hu hup hKsu hR h₀ h₁ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ ha₀ ha₁
    hc₀ hc₁ κ₀ κ₁ hC hJ hfloer (empty_subset _)).2
  rw [Measure.restrict_empty, integral_zero_measure] at h
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
