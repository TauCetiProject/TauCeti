/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere

/-!
# The class of a map of the pair of pants relative to caps of its orbits

Let `u` be a map of the pair of pants `S = ℂ ∖ {0, 1}`, continuous on `S`, whose loops along the
ends converge to those of contractible one-periodic orbits `x_q`, with cap classes `κ_q`. The class
of `u` relative to the `κ_q` is the class of the period group by which the cap class glued from
`κ_0` and `κ_1` along `u` differs from `κ_∞`. For a Floer pair of pants its area enters the energy
of `u`, and its first Chern number the index of the linearized operator at `u`; but the Floer
equation plays no role in the class, so it is defined here for every such map. This also covers
solutions whose output end is recentred, read through a diffeomorphism of `S`.

The class is defined for every target. If the target is path-connected, the cap classes of an orbit
form a torsor under the period group, and the class of `u` is an instance of
`TauCeti.Floer.productClass`.

## Main definitions

* `TauCeti.Floer.pairOfPantsClass`: the class of a map of the pair of pants relative to cap classes
  of its asymptotic orbits.

## Main results

In the namespace `TauCeti.Floer`:

* `SphericalCapClass.pairOfPantsGlue_congr`: the cap class glued along a map depends only on the
  values of the map on `S`.
* `pairOfPantsClass_eq_zero_iff`: when the class vanishes.
* `pairOfPantsClass_congr`: the class depends only on the values of the map on `S`.
* `pairOfPantsClass_sub_pairOfPantsClass`: how the class depends on the cap classes.
* `pairOfPantsClass_eq_productClass`: the comparison with `TauCeti.Floer.productClass`.
* `pairOfPantsClass_update_zero`, `pairOfPantsClass_update_one`, `pairOfPantsClass_update_inf`
  and `pairOfPantsClass_vadd`: the recapping laws for the action of the period group, at one end
  and at all ends together.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the class of a pair of pants.
-/

public section

open Filter Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup

namespace TauCeti.Floer

/-- **The cap class glued along a map of the pair of pants depends only on the values of the map on
`S`.** If `u` and `u'` agree on `S`, then gluing cap classes of `γ₀` and `γ₁` along `u` and along
`u'` gives the same cap class of `γ`. The continuity and convergence of `u'`, which follow from
those of `u`, are arguments because the statement involves them. -/
theorem SphericalCapClass.pairOfPantsGlue_congr {X : Type} [TopologicalSpace X]
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℤ}
    {u u' : ℝ × ℝ → X} {y₀ y₁ y : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (h'γ₀ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h'γ₁ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (h'γ : ∀ t : unitInterval, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (h : EqOn u u' thricePuncturedSphereReal) (κ₀ : SphericalCapClass a c γ₀)
    (κ₁ : SphericalCapClass a c γ₁) :
    pairOfPantsGlue hu hγ₀ hγ₁ hγ κ₀ κ₁ = pairOfPantsGlue hu' h'γ₀ h'γ₁ h'γ κ₀ κ₁ := by
  -- The family which is `u` at the parameter `0` and `u'` at all others is constant on `S`, so it
  -- is continuous there, and the glued cap class is constant along it.
  obtain ⟨U, hU, rfl, rfl⟩ : ∃ U : unitInterval → ℝ × ℝ → X,
      (∀ μ, EqOn u (U μ) thricePuncturedSphereReal) ∧ U 0 = u ∧ U 1 = u' := by
    classical
    refine ⟨fun μ ↦ if μ = 0 then u else u', fun μ ↦ ?_, ite_eq_left rfl, ite_eq_right one_ne_zero⟩
    by_cases hμ : μ = 0
    · simpa [hμ] using eqOn_refl u _
    · simpa [hμ] using h
  have hin {q : Puncture} (hq : q ≠ .inf) {z : X} {t : ℝ}
      (hz : Tendsto (U 0 ∘ endChart q) (atTop ×ˢ 𝓝 t) (𝓝 z)) (μ : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart q z.2)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t))
        (𝓝 z) := by
    refine (hz.comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with w hw
    exact hU w.1 (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hw _)
  have hout (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ t)) := by
    refine ((hγ t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with w hw
    exact hU w.1 (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hw _)
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def]
  exact pantsGlue_pairOfPantsHom_eq_of_continuous
    ((hu.comp continuousOn_snd mapsTo_snd_prod).congr fun z hz ↦ (hU z.1 hz.2).symm)
    (fun μ t ↦ hin (by decide) (hγ₀ t) μ) (fun μ t ↦ hin (by decide) (hγ₁ t) μ) hout hu hγ₀ hγ₁ hγ
    hu' h'γ₀ h'γ₁ h'γ κ₀ κ₁

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {X : Puncture → ℝ → (x : M) → TangentSpace I x} {x : ∀ q, contractiblePeriodicSolutions (X q) 1}
  {u u' : ℝ × ℝ → M}

/-- **The class of a map of the pair of pants** relative to cap classes `κ_q` of its asymptotic
orbits. Let `u` be continuous on `S`, with loops converging to those of contractible orbits `x_q`
along the ends. The class is that by which the cap class of `x_∞` glued from `κ_0` and `κ_1` along
`u` (`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`. The difference is taken
in the cap classes of loops, whose orientation is opposite to that of `OrbitCapClass`
(`TauCeti.Floer.OrbitCapClass.vsub_def`), so in the cap classes of orbits it is `κ_∞` minus the
glued class, as in `TauCeti.Floer.productClass`. The two agree on a path-connected manifold
(`TauCeti.Floer.pairOfPantsClass_eq_productClass`); the definition here does not need the torsor
structure, so it needs no path-connectedness. -/
noncomputable def pairOfPantsClass (hu : ContinuousOn u thricePuncturedSphereReal)
    (hin : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout : ∀ t : unitInterval,
      Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    (κ : ∀ q, OrbitCapClass a c (x q)) : SphericalPeriodGroup a c :=
  SphericalCapClass.pairOfPantsGlue hu (hin .zero (by decide)) (hin .one (by decide)) hout
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
      OrbitCapClass.toSphericalCapClass (κ .inf)

variable (hu : ContinuousOn u thricePuncturedSphereReal)
  (hin : ∀ q ≠ .inf, ∀ t : unitInterval,
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
  (hout : ∀ t : unitInterval,
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
  (κ : ∀ q, OrbitCapClass a c (x q))

/-- The defining equation of `TauCeti.Floer.pairOfPantsClass`. -/
theorem pairOfPantsClass_def :
    pairOfPantsClass hu hin hout κ =
      SphericalCapClass.pairOfPantsGlue hu (hin .zero (by decide)) (hin .one (by decide)) hout
        (OrbitCapClass.toSphericalCapClass (κ .zero))
        (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
          OrbitCapClass.toSphericalCapClass (κ .inf) :=
  (rfl)

/-- The class of a map of the pair of pants vanishes exactly when the cap class glued from `κ_0` and
`κ_1` along it is `κ_∞`. -/
@[simp]
theorem pairOfPantsClass_eq_zero_iff :
    pairOfPantsClass hu hin hout κ = 0 ↔
      SphericalCapClass.pairOfPantsGlue hu (hin .zero (by decide)) (hin .one (by decide)) hout
        (OrbitCapClass.toSphericalCapClass (κ .zero))
        (OrbitCapClass.toSphericalCapClass (κ .one)) =
          OrbitCapClass.toSphericalCapClass (κ .inf) :=
  SphericalCapClass.vsub_eq_zero_iff_eq

/-- **The class of a map of the pair of pants depends only on its values on `S`.** -/
theorem pairOfPantsClass_congr (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout' : ∀ t : unitInterval,
      Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    (h : EqOn u u' thricePuncturedSphereReal) :
    pairOfPantsClass hu hin hout κ = pairOfPantsClass hu' hin' hout' κ := by
  rw [pairOfPantsClass_def, pairOfPantsClass_def, SphericalCapClass.pairOfPantsGlue_congr hu _ _ _
    hu' (hin' .zero (by decide)) (hin' .one (by decide)) hout' h]

/-- **The recapping law.** The classes of a map of the pair of pants relative to two choices of cap
classes of its orbits differ by the classes of the period group by which the caps of the inputs
differ, minus that by which the caps of the output differ. This needs no path-connectedness; for
the action of the period group on the cap classes see `TauCeti.Floer.pairOfPantsClass_update_zero`,
`TauCeti.Floer.pairOfPantsClass_update_one` and `TauCeti.Floer.pairOfPantsClass_update_inf`. -/
theorem pairOfPantsClass_sub_pairOfPantsClass (κ' : ∀ q, OrbitCapClass a c (x q)) :
    pairOfPantsClass hu hin hout κ - pairOfPantsClass hu hin hout κ' =
      (κ' .zero -ᵥ κ .zero) + (κ' .one -ᵥ κ .one) - (κ' .inf -ᵥ κ .inf) := by
  -- Pass from the glued class of `κ` to that of `κ'` by changing one input at a time.
  simp only [pairOfPantsClass_def, OrbitCapClass.vsub_def, SphericalCapClass.neg_vsub_eq_vsub_rev]
  rw [← SphericalCapClass.vsub_add_vsub_cancel _ (SphericalCapClass.pairOfPantsGlue hu
      (hin .zero (by decide)) (hin .one (by decide)) hout
      (OrbitCapClass.toSphericalCapClass (κ' .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)))
      (OrbitCapClass.toSphericalCapClass (κ .inf)),
    ← SphericalCapClass.vsub_add_vsub_cancel _ (SphericalCapClass.pairOfPantsGlue hu
      (hin .zero (by decide)) (hin .one (by decide)) hout
      (OrbitCapClass.toSphericalCapClass (κ' .zero)) (OrbitCapClass.toSphericalCapClass (κ' .one)))
      (OrbitCapClass.toSphericalCapClass (κ .inf)),
    ← SphericalCapClass.vsub_add_vsub_cancel _ (OrbitCapClass.toSphericalCapClass (κ' .inf))
      (OrbitCapClass.toSphericalCapClass (κ .inf))]
  simp only [SphericalCapClass.pairOfPantsGlue_def, SphericalCapClass.pantsGlue_vsub_pantsGlue_left,
    SphericalCapClass.pantsGlue_vsub_pantsGlue_right, SphericalCapClass.transport_vsub_transport]
  rw [← SphericalCapClass.neg_vsub_eq_vsub_rev (OrbitCapClass.toSphericalCapClass (κ .inf))]
  abel

variable [PathConnectedSpace M]

/-- On a path-connected manifold, where the cap classes of an orbit form a torsor, the class of a
map of the pair of pants is `TauCeti.Floer.productClass` of the gluing map of orbit cap classes
along its seamed pair of pants, so the laws of that class apply to it. -/
theorem pairOfPantsClass_eq_productClass :
    pairOfPantsClass hu hin hout κ = productClass
      (OrbitCapClass.pantsGlue (pairOfPantsSeam hu (by decide) (hin .zero (by decide)) hout)
        (pairOfPantsSeam hu (by decide) (hin .one (by decide)) hout)
        (pairOfPantsHom hu (hin .zero (by decide)) (hin .one (by decide)) hout))
      (κ .zero) (κ .one) (κ .inf) := by
  rw [pairOfPantsClass_def, productClass_def, OrbitCapClass.vsub_def,
    OrbitCapClass.toSphericalCapClass_pantsGlue, SphericalCapClass.pairOfPantsGlue_def,
    neg_vsub_eq_vsub_rev]

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a map of the pair of pants. -/
@[simp]
theorem pairOfPantsClass_update_zero (B : SphericalPeriodGroup a c) :
    pairOfPantsClass hu hin hout (Function.update κ .zero (B +ᵥ κ .zero)) =
      pairOfPantsClass hu hin hout κ - B := by
  simpa [pairOfPantsClass_eq_productClass] using
    productClass_vadd_fst (OrbitCapClass.pantsGlue_vadd_left _ _ _) B _ _ _

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a map of the pair of pants. -/
@[simp]
theorem pairOfPantsClass_update_one (B : SphericalPeriodGroup a c) :
    pairOfPantsClass hu hin hout (Function.update κ .one (B +ᵥ κ .one)) =
      pairOfPantsClass hu hin hout κ - B := by
  simpa [pairOfPantsClass_eq_productClass] using
    productClass_vadd_snd (OrbitCapClass.pantsGlue_vadd_right _ _ _) B _ _ _

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a map of
the pair of pants. -/
@[simp]
theorem pairOfPantsClass_update_inf (B : SphericalPeriodGroup a c) :
    pairOfPantsClass hu hin hout (Function.update κ .inf (B +ᵥ κ .inf)) =
      pairOfPantsClass hu hin hout κ + B := by
  simp [pairOfPantsClass_eq_productClass, add_comm]


/-- **The recapping law.** Recapping the orbits by classes `B_q` of the period group changes the
class of a map of the pair of pants by `B_∞ - B_0 - B_1`. -/
@[simp]
theorem pairOfPantsClass_vadd (B : Puncture → SphericalPeriodGroup a c) :
    pairOfPantsClass hu hin hout (fun q ↦ B q +ᵥ κ q) =
      pairOfPantsClass hu hin hout κ - B .zero - B .one + B .inf := by
  rw [pairOfPantsClass_eq_productClass, pairOfPantsClass_eq_productClass, productClass_vadd_out,
    productClass_vadd_fst (OrbitCapClass.pantsGlue_vadd_left _ _ _),
    productClass_vadd_snd (OrbitCapClass.pantsGlue_vadd_right _ _ _)]
  abel

end TauCeti.Floer
