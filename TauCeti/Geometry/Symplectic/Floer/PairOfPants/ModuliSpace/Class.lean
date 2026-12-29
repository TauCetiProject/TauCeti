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

The class is defined for every target. If the target is path-connected, the cap classes of an orbit
form a torsor under the period group, and the class of `u` is an instance of
`TauCeti.Floer.productClass`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`: the class of a Floer pair of pants
  relative to cap classes of its asymptotic orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.tendsto_input` and `IsFloerPairOfPants.tendsto_output`: the convergence of the
  ends to the loops of the orbits, in the end charts.
* `IsFloerPairOfPants.productClass_eq_zero_iff`: when the class vanishes.
* `IsFloerPairOfPants.productClass_congr`: the class depends only on the values of the map on `S`.
* `IsFloerPairOfPants.productClass_eq_productClass`: the comparison with
  `TauCeti.Floer.productClass`.
* `IsFloerPairOfPants.productClass_update_zero`, `IsFloerPairOfPants.productClass_update_one` and
  `IsFloerPairOfPants.productClass_update_inf`: the recapping laws at one end.
* `IsFloerPairOfPants.productClass_vadd`: the recapping law at all ends together.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the class of a pair of pants.
-/

public section

open Filter Set Topology TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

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
the class by which the cap class of `x_∞` glued from `κ_0` and `κ_1` along `u`
(`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`. The difference is taken in
the cap classes of loops, whose orientation is opposite to that of `OrbitCapClass`
(`TauCeti.Floer.OrbitCapClass.vsub_def`), so in the cap classes of orbits it is `κ_∞` minus the
glued class, as in `TauCeti.Floer.productClass`. The two agree on a path-connected manifold
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass_eq_productClass`); the definition here
does not need the torsor structure, so it needs no path-connectedness. -/
noncomputable def IsFloerPairOfPants.productClass
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : SphericalPeriodGroup a c :=
  SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
    (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
      OrbitCapClass.toSphericalCapClass (κ .inf)

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`. -/
theorem IsFloerPairOfPants.productClass_def
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = SphericalCapClass.pairOfPantsGlue hu.contMDiffOn_one.continuousOn
      (hu.tendsto_input (by decide)) (hu.tendsto_input (by decide)) hu.tendsto_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  (rfl)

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
  SphericalCapClass.vsub_eq_zero_iff_eq

/-- **The class of a Floer pair of pants depends only on its values on `S`.** -/
theorem IsFloerPairOfPants.productClass_congr {u' : ℝ × ℝ → M}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (hu' : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u')
    (h : EqOn u u' thricePuncturedSphereReal) (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.productClass κ = hu'.productClass κ := by
  -- The family which is `u` at the parameter `0` and `u'` at all others is constant on `S`, so it
  -- is continuous there, and the glued cap class is constant along it.
  let U (μ : unitInterval) : ℝ × ℝ → M := if μ = 0 then u else u'
  have hU (μ : unitInterval) : EqOn u (U μ) thricePuncturedSphereReal := fun z hz ↦ by
    by_cases hμ : μ = 0
    · simp [U, hμ]
    · simpa [U, hμ] using h hz
  have hU₀ : U 0 = u := ite_eq_left rfl
  have hU₁ : U 1 = u' := ite_eq_right one_ne_zero
  have hUu (μ : unitInterval) := hu.congr (hU μ)
  have hin {q : Puncture} (hq : q ≠ .inf) (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart q z.2))
        (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x q) t)) := by
    refine ((hu.tendsto_input hq t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_ge_atTop 0))]
      with z hz
    exact hU z.1 (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz _)
  have hout (μ t : unitInterval) :
      Tendsto (fun z : unitInterval × ℝ × ℝ ↦ U z.1 (endChart .inf z.2))
        (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (orbitLoop (x .inf) t)) := by
    refine ((hu.tendsto_output t).comp tendsto_snd).congr' ?_
    filter_upwards [tendsto_snd.eventually (tendsto_fst.eventually (eventually_le_atBot 0))]
      with z hz
    exact hU z.1 (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz _)
  have key := SphericalCapClass.pantsGlue_pairOfPantsHom_eq_of_continuous (u := U)
    ((hu.contMDiffOn_one.continuousOn.comp continuousOn_snd mapsTo_snd_prod).congr
      fun z hz ↦ (hU z.1 hz.2).symm) (hin (by decide)) (hin (by decide)) hout
    (hUu 0).contMDiffOn_one.continuousOn ((hUu 0).tendsto_input (by decide))
    ((hUu 0).tendsto_input (by decide)) (hUu 0).tendsto_output
    (hUu 1).contMDiffOn_one.continuousOn ((hUu 1).tendsto_input (by decide))
    ((hUu 1).tendsto_input (by decide)) (hUu 1).tendsto_output
    (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one))
  rw [productClass_def, productClass_def, SphericalCapClass.pairOfPantsGlue_def,
    SphericalCapClass.pairOfPantsGlue_def]
  congr 1
  exact (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₀.symm ..).trans
    (key.trans (SphericalCapClass.pantsGlue_pairOfPantsHom_congr hU₁ ..))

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
      (κ .zero) (κ .one) (κ .inf) := by
  rw [productClass_def, Floer.productClass_def, OrbitCapClass.vsub_def,
    OrbitCapClass.toSphericalCapClass_pantsGlue, SphericalCapClass.pairOfPantsGlue_def,
    neg_vsub_eq_vsub_rev]

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_zero
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .zero (B +ᵥ κ .zero)) = hu.productClass κ - B := by
  simpa [productClass_eq_productClass] using
    Floer.productClass_vadd_fst (OrbitCapClass.pantsGlue_vadd_left _ _ _) B _ _ _

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a Floer pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_one
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .one (B +ᵥ κ .one)) = hu.productClass κ - B := by
  simpa [productClass_eq_productClass] using
    Floer.productClass_vadd_snd (OrbitCapClass.pantsGlue_vadd_right _ _ _) B _ _ _

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a Floer
pair of pants. -/
@[simp]
theorem IsFloerPairOfPants.productClass_update_inf
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : SphericalPeriodGroup a c) :
    hu.productClass (Function.update κ .inf (B +ᵥ κ .inf)) = hu.productClass κ + B := by
  simp [productClass_eq_productClass, add_comm]

/-- **The recapping law.** Recapping the orbits by classes `B_q` of the period group changes the
class of a Floer pair of pants by `B_∞ - B_0 - B_1`. -/
@[simp]
theorem IsFloerPairOfPants.productClass_vadd
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (B : Puncture → SphericalPeriodGroup a c) :
    hu.productClass (fun q ↦ B q +ᵥ κ q) = hu.productClass κ - B .zero - B .one + B .inf := by
  rw [productClass_eq_productClass, productClass_eq_productClass, Floer.productClass_vadd_out,
    Floer.productClass_vadd_fst (OrbitCapClass.pantsGlue_vadd_left _ _ _),
    Floer.productClass_vadd_snd (OrbitCapClass.pantsGlue_vadd_right _ _ _)]
  abel

end TauCeti.SmoothTwoForm
