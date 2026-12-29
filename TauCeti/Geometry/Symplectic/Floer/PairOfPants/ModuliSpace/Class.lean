/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace

/-!
# The class of a Floer pair of pants relative to caps of its orbits

Let `u` be a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) whose asymptotic loops
are contractible one-periodic orbits `x_q`, with cap classes `κ_q`. The class of `u` relative to the
`κ_q` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along `u`
differs from `κ_∞`. Its area enters the energy of `u`
(`IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action`), and its first
Chern number enters the index of the linearized operator at `u`
(`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`), both in the
namespace `TauCeti.SmoothTwoForm`.

The Floer equation plays no role in this: the class `TauCeti.Floer.pairOfPantsClass` is defined for
every continuous map of `S` whose loops along the ends converge to the orbits, and its laws are
proved for such maps. This also covers solutions whose output end is recentred, read through a
diffeomorphism of `S` (`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass`).

The class is defined for every target. If the target is path-connected, the cap classes of an orbit
form a torsor under the period group, and the class of `u` is an instance of
`TauCeti.Floer.productClass`.

## Main definitions

* `TauCeti.Floer.pairOfPantsClass`: the class of a map of the pair of pants relative to cap classes
  of its asymptotic orbits.
* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`: the class of a Floer pair of pants
  relative to cap classes of its asymptotic orbits.

## Main results

In the namespace `TauCeti.Floer`:

* `pairOfPantsClass_eq_zero_iff`: when the class vanishes.
* `pairOfPantsClass_congr`: the class depends only on the values of the map on `S`.
* `pairOfPantsClass_eq_productClass`: the comparison with `TauCeti.Floer.productClass`.
* `pairOfPantsClass_update_zero`, `pairOfPantsClass_update_one` and `pairOfPantsClass_update_inf`:
  the recapping laws.

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.tendsto_input` and `IsFloerPairOfPants.tendsto_output`: the convergence of the
  ends to the loops of the orbits, in the end charts.
* `IsFloerPairOfPants.productClass_eq_pairOfPantsClass`: the class is that of the underlying map.
* `IsFloerPairOfPants.productClass_eq_zero_iff`: when the class vanishes.
* `IsFloerPairOfPants.productClass_congr`: the class depends only on the values of the map on `S`.
* `IsFloerPairOfPants.productClass_eq_productClass`: the comparison with
  `TauCeti.Floer.productClass`.
* `IsFloerPairOfPants.productClass_update_zero`, `IsFloerPairOfPants.productClass_update_one` and
  `IsFloerPairOfPants.productClass_update_inf`: the recapping laws.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the class of a pair of pants.
-/

public section

open Filter Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer

/-! ### The class of a map of the pair of pants -/

section Map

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
  -- The family which is `u` at the parameter `0` and `u'` at all others is constant on `S`, so it
  -- is continuous there, and the glued cap class is constant along it.
  let U (μ : unitInterval) : ℝ × ℝ → M := if μ = 0 then u else u'
  have hU (μ : unitInterval) : EqOn u (U μ) thricePuncturedSphereReal := fun z hz ↦ by
    by_cases hμ : μ = 0
    · simp [U, hμ]
    · simpa [U, hμ] using h hz
  have hU₀ : U 0 = u := ite_eq_left rfl
  have hU₁ : U 1 = u' := ite_eq_right one_ne_zero
  have hUin {q : Puncture} (hq : q ≠ .inf) (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart q z.2))
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x q) t)) := by
    refine ((hin q hq t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with z hz
    exact hU z.1 (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz _)
  have hUout (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x .inf) t)) := by
    refine ((hout t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with z hz
    exact hU z.1 (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz _)
  have key := SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous (u := U)
    ((hu.comp continuousOn_snd mapsTo_snd_prod).congr fun z hz ↦ (hU z.1 hz.2).symm)
    (hUin (by decide)) (hUin (by decide)) hUout (hU₀ ▸ hu) (hU₀ ▸ hin .zero (by decide))
    (hU₀ ▸ hin .one (by decide)) (hU₀ ▸ hout) (hU₁ ▸ hu') (hU₁ ▸ hin' .zero (by decide))
    (hU₁ ▸ hin' .one (by decide)) (hU₁ ▸ hout')
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
  rw [pairOfPantsClass_def, pairOfPantsClass_def, SphericalCapClass.pairOfPantsGlue_def,
    SphericalCapClass.pairOfPantsGlue_def]
  congr 1
  exact (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₀.symm ..).trans
    (key.trans (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₁ ..))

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

end Map

end TauCeti.Floer

/-! ### The class of a Floer pair of pants -/

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M} {X : Puncture → ℝ → (x : M) → TangentSpace I x}
  {x : ∀ q, contractiblePeriodicSolutions (X q) 1}

/-- Along an input end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_input
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) {q : Puncture}
    (hq : q ≠ .inf) (t : unitInterval) :
    Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)) := by
  have hq₁ : q.endSign = 1 := by cases q <;> simp_all
  simpa only [positiveEndChart_of_endSign_eq_one hq₁, hq₁, one_mul, orbitLoop_apply] using
    hu.tendsto q t

/-- Along the output end, a Floer pair of pants converges to the loop of its orbit. -/
theorem IsFloerPairOfPants.tendsto_output
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (t : unitInterval) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x .inf) t)) := by
  have h := (hu.tendsto .inf (-t)).comp
    (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto (t : ℝ)))
  simp only [endSign_inf, neg_mul, one_mul, neg_neg] at h
  rw [orbitLoop_apply]
  exact h.congr fun z ↦ by simp [Prod.map, positiveEndChart_inf]

/-- **The class of a Floer pair of pants** relative to cap classes `κ_q` of its asymptotic orbits:
the class `TauCeti.Floer.pairOfPantsClass` of the map, by which the cap class of `x_∞` glued from
`κ_0` and `κ_1` along `u` differs from `κ_∞`. -/
noncomputable def IsFloerPairOfPants.productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : SphericalPeriodGroup a c :=
  pairOfPantsClass hu.contMDiffOn_one.continuousOn (fun _ ↦ hu.tendsto_input) hu.tendsto_output κ

/-- The class of a Floer pair of pants is the class `TauCeti.Floer.pairOfPantsClass` of the map. -/
theorem IsFloerPairOfPants.productClass_eq_pairOfPantsClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = pairOfPantsClass hu.contMDiffOn_one.continuousOn
      (fun _ ↦ hu.tendsto_input) hu.tendsto_output κ :=
  (rfl)

/-- The class of a Floer pair of pants in terms of the cap class glued along it. -/
theorem IsFloerPairOfPants.productClass_def
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  pairOfPantsClass_def ..

/-- The class of a Floer pair of pants vanishes exactly when the cap class glued from `κ_0` and
`κ_1` along it is `κ_∞`. -/
@[simp]
theorem IsFloerPairOfPants.productClass_eq_zero_iff
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = 0 ↔ SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) =
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  pairOfPantsClass_eq_zero_iff ..

/-- **The class of a Floer pair of pants depends only on its values on `S`.** -/
theorem IsFloerPairOfPants.productClass_congr {u' : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hu' : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u')
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = hu'.productClass κ :=
  pairOfPantsClass_congr _ _ _ κ _ _ _ h

variable [PathConnectedSpace M]

/-- On a path-connected manifold, where the cap classes of an orbit form a torsor, the class of a
Floer pair of pants is `TauCeti.Floer.productClass` of the gluing map of orbit cap classes along
its seamed pair of pants, so the laws of that class apply to it. -/
theorem IsFloerPairOfPants.productClass_eq_productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = Floer.productClass
      (OrbitCapClass.pantsGlue
        (pairOfPantsSeam hu.contMDiffOn_one.continuousOn (by decide)
          (hu.tendsto_input (by decide)) hu.tendsto_output)
        (pairOfPantsSeam hu.contMDiffOn_one.continuousOn (by decide)
          (hu.tendsto_input (by decide)) hu.tendsto_output)
        (pairOfPantsHom hu.contMDiffOn_one.continuousOn (hu.tendsto_input (by decide))
          (hu.tendsto_input (by decide)) hu.tendsto_output))
      (κ .zero) (κ .one) (κ .inf) :=
  pairOfPantsClass_eq_productClass ..

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .zero (B +ᵥ κ .zero)) = hu.productClass κ - B :=
  pairOfPantsClass_update_zero ..

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_one
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .one (B +ᵥ κ .one)) = hu.productClass κ - B :=
  pairOfPantsClass_update_one ..

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a Floer
pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_inf
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .inf (B +ᵥ κ .inf)) = hu.productClass κ + B :=
  pairOfPantsClass_update_inf ..

end TauCeti.SmoothTwoForm
