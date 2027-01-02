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

* `pairOfPantsClass_eq_zero_iff`: when the class vanishes.
* `pairOfPantsClass_eq_of_continuous`: the class is constant along continuous families of maps with
  fixed asymptotic orbits.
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

/-- **The class of a map of the pair of pants is constant along continuous families** with fixed
asymptotic orbits. Let `U μ`, for `μ ∈ [0, 1]`, be maps of the pair of pants, continuous on `S`
jointly in `μ` and the point, whose loops along every end converge to the loop of the orbit of this
end, jointly with the angular coordinate and locally uniformly in `μ`. If `U 0` is `u` and `U 1` is
`u'` on `S`, then `u` and `u'` have the same class. -/
theorem pairOfPantsClass_eq_of_continuous (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout' : ∀ t : unitInterval,
      Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    {U : unitInterval → ℝ × ℝ → M}
    (hU : ContinuousOn (fun z : unitInterval × ℝ × ℝ ↦ U z.1 z.2)
      (univ ×ˢ thricePuncturedSphereReal))
    (hUin : ∀ q ≠ .inf, ∀ μ t : unitInterval,
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart q z.2))
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x q) t)))
    (hUout : ∀ μ t : unitInterval,
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x .inf) t)))
    (h₀ : EqOn u (U 0) thricePuncturedSphereReal) (h₁ : EqOn u' (U 1) thricePuncturedSphereReal) :
    pairOfPantsClass hu hin hout κ = pairOfPantsClass hu' hin' hout' κ := by
  -- Replace the ends of the family by `u` and `u'`, which changes nothing on `S`.
  let U' (μ : unitInterval) : ℝ × ℝ → M := if μ = 0 then u else if μ = 1 then u' else U μ
  have hUU' (μ : unitInterval) : EqOn (U μ) (U' μ) thricePuncturedSphereReal := fun z hz ↦ by
    by_cases hμ : μ = 0
    · simpa [U', hμ] using (h₀ hz).symm
    · by_cases hμ₁ : μ = 1
      · simpa [U', hμ₁] using (h₁ hz).symm
      · simp [U', hμ, hμ₁]
  have hU₀ : U' 0 = u := ite_eq_left rfl
  have hU₁ : U' 1 = u' := (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)
  have hUin' {q : Puncture} (hq : q ≠ .inf) (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U' z.1 (endChart q z.2))
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x q) t)) := by
    refine (hUin q hq μ t).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with z hz
    exact hUU' z.1 (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz _)
  have hUout' (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U' z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x .inf) t)) := by
    refine (hUout μ t).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with z hz
    exact hUU' z.1 (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz _)
  have key := SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous (u := U')
    (hU.congr fun z hz ↦ (hUU' z.1 hz.2).symm)
    (hUin' (by decide)) (hUin' (by decide)) hUout' (hU₀ ▸ hu) (hU₀ ▸ hin .zero (by decide))
    (hU₀ ▸ hin .one (by decide)) (hU₀ ▸ hout) (hU₁ ▸ hu') (hU₁ ▸ hin' .zero (by decide))
    (hU₁ ▸ hin' .one (by decide)) (hU₁ ▸ hout')
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
  rw [pairOfPantsClass_def, pairOfPantsClass_def, SphericalCapClass.pairOfPantsGlue_def,
    SphericalCapClass.pairOfPantsGlue_def]
  congr 1
  exact (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₀.symm ..).trans
    (key.trans (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₁ ..))

/-- **The class of a map of the pair of pants depends only on its values on `S`.** -/
theorem pairOfPantsClass_congr (hu' : ContinuousOn u' thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : unitInterval,
      Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)))
    (hout' : ∀ t : unitInterval,
      Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)))
    (h : EqOn u u' thricePuncturedSphereReal) :
    pairOfPantsClass hu hin hout κ = pairOfPantsClass hu' hin' hout' κ :=
  pairOfPantsClass_eq_of_continuous hu hin hout κ hu' hin' hout' (U := fun _ ↦ u)
    (hu.comp continuousOn_snd mapsTo_snd_prod) (fun q hq _ t ↦ (hin q hq t).comp tendsto_snd)
    (fun _ t ↦ (hout t).comp tendsto_snd) (eqOn_refl _ _) h.symm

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
