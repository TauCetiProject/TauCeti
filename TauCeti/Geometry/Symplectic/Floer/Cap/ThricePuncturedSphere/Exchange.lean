/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation
public import TauCeti.Geometry.Symplectic.Floer.Cap.ThricePuncturedSphere.Class
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.OutputSweep

/-!
# The class of a pair of pants under the exchange of its inputs

The pair-of-pants product counts maps `u` of the pair of pants `S = ℂ ∖ {0, 1}` by their classes
relative to caps of their asymptotic orbits. For its graded commutativity one compares `u` with the
map `z ↦ u (1 - z)`, whose inputs are exchanged. This file proves that the two have the same class.

The exchange `z ↦ 1 - z` turns the output end by half a period, and moves its centre from `a` to
`1 - a`. So the output orbit of the exchanged map is the output orbit `x_∞` of `u` rotated by half a
period, and a cap of `x_∞` has to be rotated with it (`TauCeti.rotationHomotopy`). For
`0 ≤ a ≤ 1` the ends centred at `a` and `1 - a` are read through the diffeomorphisms `Φ_a` and
`Φ_(1 - a)` of `S` (`TauCeti.Floer.exchangeMap`), as for the input-exchange family of Floer data.

The caps glued along a map of `S` are obtained by moving the input caps along the input ends,
placing them side by side at `1/2`, and moving the result along the output sweep
(`TauCeti.Floer.SphericalCapClass.pantsGlue_pairOfPantsHom`). The proof follows these steps.

* The exchange swaps the input ends, so the same two caps are placed side by side, in the other
  order. That is a rotation by half a period
  (`TauCeti.Floer.SphericalCapClass.transportAlong_rotationHomotopy_pantsGlue`).
* The exchange carries the output sweep to itself turned by half a period, up to a deformation with
  fixed ends (`TauCeti.Floer.segment_const_sub_exchangeMap_pairOfPantsOutputSweep_subset`).
* Moving caps along a cylinder commutes with rotating them
  (`TauCeti.Floer.SphericalCapClass.transportAlong_transportAlong_rotationHomotopy`).

## Main definitions

* `TauCeti.Floer.OrbitCapClass.exchange`: the cap classes of the exchanged orbits.

## Main results

* `TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_comp_const_sub_comp_exchangeMap`: the exchange
  preserves the cap class glued along a map, up to the rotation by half a period.
* `TauCeti.Floer.OrbitCapClass.exchange_bijective`: the exchange is a bijection of cap classes. It
  preserves their differences and commutes with recapping, end by end, with the inputs exchanged
  (`TauCeti.Floer.OrbitCapClass.exchange_zero_vsub_exchange_zero`,
  `TauCeti.Floer.OrbitCapClass.exchange_vadd_zero`, and likewise at the other ends).
* `TauCeti.Floer.pairOfPantsClass_exchange`: the exchange preserves the class of a map relative to
  caps of its orbits.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the classes of pairs of pants relative to caps of their asymptotic orbits.
-/

public section

noncomputable section

open Filter Function Set Topology CategoryTheory ContinuousMap AlgebraicTopology
  TauCeti.ThricePuncturedSphere
open scoped unitInterval Topology.Homotopy

namespace TauCeti.Floer

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₀ y₁ y y' : X} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y} {γ' : Path y' y'}

/-- Caps glued side by side along free homotopies of loops, and the same caps glued in the other
order. The loops `a'`, `b'` are `b`, `a`, but only pointwise, since their base point `x'` need not
be `x` by definition. -/
private theorem transportAlong_pantsGlue_exchange {x x' : X} (hx : x' = x) {a b : Path x x}
    {a' b' : Path x' x'} (ha : ∀ t, a' t = b t) (hb : ∀ t, b' t = a t)
    {F₀ : HomotopyWith γ₀.toContinuousMap a.toContinuousMap fun g ↦ g 0 = g 1}
    {F₁ : HomotopyWith γ₁.toContinuousMap b.toContinuousMap fun g ↦ g 0 = g 1}
    {F₁' : HomotopyWith γ₁.toContinuousMap a'.toContinuousMap fun g ↦ g 0 = g 1}
    {F₀' : HomotopyWith γ₀.toContinuousMap b'.toContinuousMap fun g ↦ g 0 = g 1}
    (hF₀ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₀' (r, t) = F₀ (r, t))
    (hF₁ : ∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → F₁' (r, t) = F₁ (r, t))
    {O : HomotopyWith (a.collaredTrans b).toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1}
    {O' : HomotopyWith (a'.collaredTrans b').toContinuousMap γ'.toContinuousMap
      fun g ↦ g 0 = g 1}
    (hO : ∀ s : I, (s : ℝ) ∈ Ioo 0 1 → ∃ g : ℝ → X, Periodic g 1 ∧ (∀ t : I, O (s, t) = g t) ∧
      ∀ t : I, O' (s, t) = g (t + 1 / 2))
    {f₀ f : ℝ → X} (hf₀ : Continuous f₀) (hp₀ : Periodic f₀ 1)
    (h₀ : ∀ t : I, a.collaredTrans b t = f₀ t) (hf : Continuous f) (hp : Periodic f 1)
    (h : ∀ t : I, γ t = f t) (h' : ∀ t : I, γ' t = f (t + 1 / 2))
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    transportAlong O' (pantsGlue (Groupoid.inv (Path.collaredTransHom a' b'))
        (transportAlong F₁' κ₁) (transportAlong F₀' κ₀)) =
      transportAlong (rotationHomotopy hf hp (1 / 2) h h')
        (transportAlong O (pantsGlue (Groupoid.inv (Path.collaredTransHom a b))
          (transportAlong F₀ κ₀) (transportAlong F₁ κ₁))) := by
  subst hx
  obtain rfl : a' = b := Path.ext (funext ha)
  obtain rfl : b' = a := Path.ext (funext hb)
  obtain rfl : F₀' = F₀ := HomotopyWith.ext_of_mem_Ioo hF₀
  obtain rfl : F₁' = F₁ := HomotopyWith.ext_of_mem_Ioo hF₁
  have h₀' := Path.collaredTrans_apply_eq_of_periodic hp₀ h₀
  rw [← transportAlong_transportAlong_rotationHomotopy hO hf₀ hp₀ h₀ h₀' hf hp h h',
    transportAlong_rotationHomotopy_pantsGlue]

variable {u : ℝ × ℝ → X} {a : ℝ}

/-- The output homotopy of `z ↦ u (1 - Φ_(1 - a)(z))` can be deformed, without changing transport of
a cap class along it, to a homotopy which runs along `u ∘ Φ_a` and the output sweep turned by half a
period. -/
private theorem exists_transportAlong_pairOfPantsOutputHomotopy_eq
    (hu : ContinuousOn u thricePuncturedSphereReal) (ha : a ∈ Icc 0 1)
    (hv : ContinuousOn ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) thricePuncturedSphereReal)
    (hγ' : ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘ endChart .inf)
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    (κ : SphericalCapClass ω c ((pairOfPantsInputLoop hv (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop hv (q := .one) (by decide)))) :
    ∃ G : HomotopyWith ((pairOfPantsInputLoop hv (q := .zero) (by decide)).collaredTrans
        (pairOfPantsInputLoop hv (q := .one) (by decide))).toContinuousMap γ'.toContinuousMap
          fun g ↦ g 0 = g 1,
      (∀ r t : I, (r : ℝ) ∈ Ioo 0 1 → G (r, t) =
        u (exchangeMap a (pairOfPantsOutputSweep (Real.log (r / (1 - r)), t + 1 / 2)))) ∧
      transportAlong (pairOfPantsOutputHomotopy hv hγ') κ = transportAlong G κ := by
  -- The cylinders at the two ends of the deformation, and the straight-line homotopy in between.
  let e₁ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (1, 0) - exchangeMap (1 - a) (pairOfPantsOutputSweep z)
  let e₂ : ℝ × ℝ → ℝ × ℝ := fun z ↦ exchangeMap a (pairOfPantsOutputSweep (z.1, z.2 + 1 / 2))
  have hΦ (b : ℝ) : Continuous (exchangeMap b) := (contDiff_exchangeMap (n := 0) b).continuous
  have he₁ : Continuous e₁ :=
    continuous_const.sub ((hΦ _).comp continuous_pairOfPantsOutputSweep)
  have he₂ : Continuous e₂ :=
    (hΦ _).comp (continuous_pairOfPantsOutputSweep.comp (by fun_prop))
  let w : I → ℝ × ℝ → X := fun μ z ↦ u (AffineMap.lineMap (e₁ z) (e₂ z) (μ : ℝ))
  have hW : Continuous fun q : I × ℝ × ℝ ↦ w q.1 q.2 := by
    refine hu.comp_continuous ?_ fun q ↦ ?_
    · exact (he₁.comp continuous_snd).lineMap (he₂.comp continuous_snd) (by fun_prop)
    · exact segment_const_sub_exchangeMap_pairOfPantsOutputSweep_subset ha q.2.1 q.2.2
        (segment_eq_image_lineMap ℝ (e₁ q.2) (e₂ q.2) ▸ mem_image_of_mem _ q.1.property)
  have hw (μ : I) {z : ℝ × ℝ} (hz : e₁ z = e₂ z) :
      ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) (pairOfPantsOutputSweep z) = w μ z := by
    simp only [w, ← hz, AffineMap.lineMap_same_apply, comp_apply, e₁]
  obtain ⟨D, rfl⟩ := mk_surjective κ
  obtain ⟨G, hG, hGD⟩ := RawCap.exists_transportAlong_eq_of_continuous w hW
    (fun μ s ↦ by
      have h₁ : e₁ (s, 1) = e₁ (s, 0) := by
        simp only [e₁, ← pairOfPantsOutputSweep_apply_add_one s 0, zero_add]
      have h₂ : e₂ (s, 1) = e₂ (s, 0) := by
        simp only [e₂, ← pairOfPantsOutputSweep_apply_add_one s (0 + 1 / 2)]
        ring_nf
      simp only [w, h₁, h₂])
    (fun μ t ↦ ((tendsto_pairOfPantsOutputSweep_atBot hv t).comp tendsto_snd).congr' <| by
      filter_upwards [((eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with q hq
      exact hw _ (const_sub_exchangeMap_pairOfPantsOutputSweep_of_nonpos hq _))
    (fun μ t ↦ ((tendsto_pairOfPantsOutputSweep_atTop hγ' t).comp tendsto_snd).congr' <| by
      filter_upwards [((eventually_ge_atTop (3 : ℝ)).prod_inl (𝓝 (t : ℝ))).prod_inr (𝓝 μ)] with q hq
      exact hw _ (const_sub_exchangeMap_pairOfPantsOutputSweep_of_three_le hq _))
    (pairOfPantsOutputHomotopy hv hγ')
    (fun r t hr ↦ by
      rw [pairOfPantsOutputHomotopy_apply_of_mem_Ioo hv hγ' hr]
      simp [w, e₁]) D
  refine ⟨G, fun r t hr ↦ ?_, by rw [transportAlong_mk, transportAlong_mk, hGD]⟩
  rw [hG r t hr]
  simp [w, e₂]

/-- **The exchange of the inputs of a pair of pants preserves the glued cap class, up to a rotation
by half a period.** Let `0 ≤ a ≤ 1`, and let `u` be a map continuous on the pair of pants such that
`u ∘ Φ_a` has asymptotic loops `γ₀` and `γ₁` at the inputs and `γ` at the output, where
`Φ_a = TauCeti.Floer.exchangeMap a` recentres the output end at `a`. The exchanged map
`z ↦ u (1 - z)`, recentred at `1 - a`, has asymptotic loops `γ₁`, `γ₀` and the loop `γ'` obtained
from `γ` by a rotation by half a period. Gluing `κ₁` and `κ₀` along it gives the cap class glued
from `κ₀` and `κ₁` along `u ∘ Φ_a`, rotated by half a period (`TauCeti.rotationHomotopy`).
The continuity and convergence of the two maps, which follow from those of `u`, are arguments
because the statement involves them. -/
theorem pairOfPantsGlue_comp_const_sub_comp_exchangeMap
    (hu : ContinuousOn u thricePuncturedSphereReal) (ha : a ∈ Icc 0 1)
    (hv : ContinuousOn (u ∘ exchangeMap a) thricePuncturedSphereReal)
    (hγ₀ : ∀ t : I, Tendsto ((u ∘ exchangeMap a) ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : I, Tendsto ((u ∘ exchangeMap a) ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ₁ t)))
    (hγ : ∀ t : I, Tendsto ((u ∘ exchangeMap a) ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (γ t)))
    (hv' : ContinuousOn ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) thricePuncturedSphereReal)
    (hγ₁' : ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘ endChart .zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₀' : ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘ endChart .one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ' : ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘ endChart .inf)
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ' t)))
    {f : ℝ → X} (hf : Continuous f) (hp : Periodic f 1) (h : ∀ t : I, γ t = f t)
    (h' : ∀ t : I, γ' t = f (t + 1 / 2))
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    pairOfPantsGlue hv' hγ₁' hγ₀' hγ' κ₁ κ₀ =
      transportAlong (rotationHomotopy hf hp (1 / 2) h h')
        (pairOfPantsGlue hv hγ₀ hγ₁ hγ κ₀ κ₁) := by
  -- Along the input ends, at the heights `s ≥ 0`, the maps `Φ` are the identity.
  have hin₀ {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
      ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) (endChart .zero (s, t)) =
        (u ∘ exchangeMap a) (endChart .one (s, t)) := by
    simp only [comp_apply]
    rw [exchangeMap_endChart _ (by decide) hs, exchangeMap_endChart _ (by decide) hs,
      const_sub_endChart_zero]
  have hin₁ {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
      ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) (endChart .one (s, t)) =
        (u ∘ exchangeMap a) (endChart .zero (s, t)) := by
    simp only [comp_apply]
    rw [exchangeMap_endChart _ (by decide) hs, exchangeMap_endChart _ (by decide) hs,
      const_sub_endChart_one]
  have hsw : Continuous ((u ∘ exchangeMap a) ∘ pairOfPantsOutputSweep) :=
    hv.comp_continuous continuous_pairOfPantsOutputSweep
      pairOfPantsOutputSweep_mem_thricePuncturedSphereReal
  have hswp (s : ℝ) :
      Periodic (fun t ↦ ((u ∘ exchangeMap a) ∘ pairOfPantsOutputSweep) (s, t)) 1 := fun t ↦ by
    simp only [comp_apply, pairOfPantsOutputSweep_apply_add_one]
  rw [pairOfPantsGlue_def, pairOfPantsGlue_def, pantsGlue_pairOfPantsHom, pantsGlue_pairOfPantsHom]
  obtain ⟨G, hG, hGκ⟩ := exists_transportAlong_pairOfPantsOutputHomotopy_eq hu ha hv' hγ' _
  rw [hGκ]
  refine transportAlong_pantsGlue_exchange ?_ (fun t ↦ ?_) (fun t ↦ ?_) (fun r t hr ↦ ?_)
    (fun r t hr ↦ ?_) (fun s hs ↦ ⟨_, hswp (Real.log (s / (1 - s))), fun t ↦ ?_, fun t ↦ ?_⟩)
    (hsw.comp (Continuous.prodMk_right 0)) (hswp 0) (fun t ↦ ?_) hf hp h h' κ₀ κ₁
  · simpa only [endChart_mk_zero_zero (q := .zero) (by decide),
      endChart_mk_zero_zero (q := .one) (by decide)] using hin₀ le_rfl 0
  · rw [pairOfPantsInputLoop_apply, pairOfPantsInputLoop_apply, hin₀ le_rfl]
  · rw [pairOfPantsInputLoop_apply, pairOfPantsInputLoop_apply, hin₁ le_rfl]
  · rw [pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr,
      pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr, hin₁ (le_max_right _ _)]
  · rw [pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr,
      pairOfPantsInputHomotopy_apply_of_mem_Ioo _ _ _ hr, hin₀ (le_max_right _ _)]
  · exact pairOfPantsOutputHomotopy_apply_of_mem_Ioo hv hγ hs t
  · exact hG s t hs
  · refine (apply_pairOfPantsCoreChart_mk_zero hv t).symm.trans ?_
    rw [← pairOfPantsOutputSweep_mk_of_le_one zero_le_one]
    rfl

end SphericalCapClass

/-! ### The class relative to caps of the orbits -/

section Class

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓘 : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {V V' : Puncture → ℝ → (x : M) → TangentSpace 𝓘 x}
  {x : ∀ q, contractiblePeriodicSolutions (V q) 1}
  {x' : ∀ q, contractiblePeriodicSolutions (V' q) 1}

namespace OrbitCapClass

/-- **The cap classes of the exchanged orbits.** Let `x'` be the orbits `x` with exchanged inputs:
`x'_0 = x_1`, `x'_1 = x_0`, and `x'_∞` is `x_∞` rotated by half a period
(`TauCeti.Floer.exchangeEndData`). Cap classes `κ_q` of the `x_q` give the cap classes `κ_1` of
`x'_0` and `κ_0` of `x'_1`, and the cap class `κ_∞` rotated by half a period
(`TauCeti.Floer.OrbitCapClass.rotate`) of `x'_∞`. -/
def exchange (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass ω c (x q)) : ∀ q, OrbitCapClass ω c (x' q)
  | .zero => toSphericalCapClass.symm (SphericalCapClass.congrLoop
      (by rw [hx, exchangeEndData_zero])
      (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_zero])
      (toSphericalCapClass (κ .one)))
  | .one => toSphericalCapClass.symm (SphericalCapClass.congrLoop
      (by rw [hx, exchangeEndData_one])
      (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_one])
      (toSphericalCapClass (κ .zero)))
  | .inf => rotate (θ := 1 / 2) (fun t ↦ by rw [hx, exchangeEndData_inf]) (κ .inf)

variable (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
  (κ : ∀ q, OrbitCapClass ω c (x q))

/-- The exchanged cap class at the input `0` is the cap class at the input `1`. -/
@[simp]
theorem toSphericalCapClass_exchange_zero :
    toSphericalCapClass (exchange hx κ .zero) = SphericalCapClass.congrLoop
      (by rw [hx, exchangeEndData_zero])
      (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_zero])
      (toSphericalCapClass (κ .one)) :=
  Equiv.apply_symm_apply _ _

/-- The exchanged cap class at the input `1` is the cap class at the input `0`. -/
@[simp]
theorem toSphericalCapClass_exchange_one :
    toSphericalCapClass (exchange hx κ .one) = SphericalCapClass.congrLoop
      (by rw [hx, exchangeEndData_one])
      (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_one])
      (toSphericalCapClass (κ .zero)) :=
  Equiv.apply_symm_apply _ _

/-- The exchanged cap class at the output is the cap class at the output rotated by half a
period. -/
@[simp]
theorem exchange_inf :
    exchange hx κ .inf = rotate (θ := 1 / 2) (fun t ↦ by rw [hx, exchangeEndData_inf]) (κ .inf) :=
  (rfl)

/-- The exchanged cap classes at the input `0` differ as the cap classes at the input `1`. -/
@[simp]
theorem exchange_zero_vsub_exchange_zero (κ' : ∀ q, OrbitCapClass ω c (x q)) :
    exchange hx κ' .zero -ᵥ exchange hx κ .zero = κ' .one -ᵥ κ .one := by
  rw [vsub_def, vsub_def, toSphericalCapClass_exchange_zero, toSphericalCapClass_exchange_zero,
    SphericalCapClass.congrLoop_vsub_congrLoop]

/-- The exchanged cap classes at the input `1` differ as the cap classes at the input `0`. -/
@[simp]
theorem exchange_one_vsub_exchange_one (κ' : ∀ q, OrbitCapClass ω c (x q)) :
    exchange hx κ' .one -ᵥ exchange hx κ .one = κ' .zero -ᵥ κ .zero := by
  rw [vsub_def, vsub_def, toSphericalCapClass_exchange_one, toSphericalCapClass_exchange_one,
    SphericalCapClass.congrLoop_vsub_congrLoop]

/-- The exchanged cap classes at the output differ as the cap classes at the output. It is not
tagged `simp`, which proves it through `TauCeti.Floer.OrbitCapClass.exchange_inf`. -/
theorem exchange_inf_vsub_exchange_inf (κ' : ∀ q, OrbitCapClass ω c (x q)) :
    exchange hx κ' .inf -ᵥ exchange hx κ .inf = κ' .inf -ᵥ κ .inf := by
  rw [exchange_inf, exchange_inf, rotate_vsub_rotate]

/-- The exchange is a bijection from the cap classes of the orbits to those of the exchanged
orbits. -/
theorem exchange_bijective : Bijective (exchange (ω := ω) (c := c) hx) := by
  refine ⟨fun κ κ' h ↦ funext fun q ↦ ?_, fun κ' ↦ ?_⟩
  · cases q
    · have h := congrArg toSphericalCapClass (congrFun h .one)
      rw [toSphericalCapClass_exchange_one, toSphericalCapClass_exchange_one] at h
      exact toSphericalCapClass.injective ((SphericalCapClass.congrLoop _ _).injective h)
    · have h := congrArg toSphericalCapClass (congrFun h .zero)
      rw [toSphericalCapClass_exchange_zero, toSphericalCapClass_exchange_zero] at h
      exact toSphericalCapClass.injective ((SphericalCapClass.congrLoop _ _).injective h)
    · exact (rotate_bijective _).1 (congrFun h .inf)
  · have h₀ (t : ℝ) : (x' .one).val t = (x .zero).val t := by rw [hx, exchangeEndData_one]
    have h₁ (t : ℝ) : (x' .zero).val t = (x .one).val t := by rw [hx, exchangeEndData_zero]
    obtain ⟨κ, hκ⟩ := (rotate_bijective (θ := 1 / 2)
      fun t ↦ by rw [hx, exchangeEndData_inf]).2 (κ' .inf)
    refine ⟨fun
      | .zero => toSphericalCapClass.symm (SphericalCapClass.congrLoop (h₀ 0)
          (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, h₀]) (toSphericalCapClass (κ' .one)))
      | .one => toSphericalCapClass.symm (SphericalCapClass.congrLoop (h₁ 0)
          (fun t ↦ by rw [orbitLoop_apply, orbitLoop_apply, h₁]) (toSphericalCapClass (κ' .zero)))
      | .inf => κ, funext fun q ↦ ?_⟩
    cases q
    · exact toSphericalCapClass.injective (by simp)
    · exact toSphericalCapClass.injective (by simp)
    · exact hκ

section Recapping

variable [PathConnectedSpace M] (B : Puncture → SphericalPeriodGroup ω c)

/-- Recapping the orbits by `B` recaps the exchanged cap class at the input `0` by `B_1`. -/
@[simp]
theorem exchange_vadd_zero :
    exchange hx (fun q ↦ B q +ᵥ κ q) .zero = B .one +ᵥ exchange hx κ .zero :=
  toSphericalCapClass.injective (by
    simp only [toSphericalCapClass_exchange_zero, toSphericalCapClass_vadd,
      SphericalCapClass.congrLoop_vadd])

/-- Recapping the orbits by `B` recaps the exchanged cap class at the input `1` by `B_0`. -/
@[simp]
theorem exchange_vadd_one :
    exchange hx (fun q ↦ B q +ᵥ κ q) .one = B .zero +ᵥ exchange hx κ .one :=
  toSphericalCapClass.injective (by
    simp only [toSphericalCapClass_exchange_one, toSphericalCapClass_vadd,
      SphericalCapClass.congrLoop_vadd])

/-- Recapping the orbits by `B` recaps the exchanged cap class at the output by `B_∞`. It is not
tagged `simp`, which proves it through `TauCeti.Floer.OrbitCapClass.exchange_inf`. -/
theorem exchange_vadd_inf :
    exchange hx (fun q ↦ B q +ᵥ κ q) .inf = B .inf +ᵥ exchange hx κ .inf := by
  rw [exchange_inf, exchange_inf, rotate_vadd]

end Recapping

end OrbitCapClass

variable {u : ℝ × ℝ → M} {a : ℝ}

/-- **The exchange of the inputs preserves the class of a pair of pants.** Let `0 ≤ a ≤ 1`, and let
`u` be a map of the pair of pants whose loops converge to contractible orbits `x_0`, `x_1` along
the input ends and `x_∞` along the output end recentred at `a`. The map `z ↦ u (1 - z)` converges
to the exchanged orbits (`TauCeti.Floer.exchangeEndData`) along the input ends and the output end
recentred at `1 - a`. Its class relative to the exchanged cap classes
(`TauCeti.Floer.OrbitCapClass.exchange`) is the class of `u` relative to the `κ_q`. As in
`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue_comp_const_sub_comp_exchangeMap`, the recentred
ends are read through the diffeomorphisms `Φ` of `TauCeti.Floer.exchangeMap`. -/
theorem pairOfPantsClass_exchange (hu : ContinuousOn u thricePuncturedSphereReal)
    (ha : a ∈ Icc 0 1) (hv : ContinuousOn (u ∘ exchangeMap a) thricePuncturedSphereReal)
    (hin : ∀ q ≠ .inf, ∀ t : I, Tendsto ((u ∘ exchangeMap a) ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (x q) t)))
    (hout : ∀ t : I, Tendsto ((u ∘ exchangeMap a) ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (x .inf) t)))
    (hv' : ContinuousOn ((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) thricePuncturedSphereReal)
    (hin' : ∀ q ≠ .inf, ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘
      endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x' q) t)))
    (hout' : ∀ t : I, Tendsto (((fun z ↦ u ((1, 0) - z)) ∘ exchangeMap (1 - a)) ∘ endChart .inf)
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x' .inf) t)))
    (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
    (κ : ∀ q, OrbitCapClass ω c (x q)) :
    pairOfPantsClass hv' hin' hout' (OrbitCapClass.exchange hx κ) =
      pairOfPantsClass hv hin hout κ := by
  have h₀ (t : I) : orbitLoop (x' .zero) t = orbitLoop (x .one) t := by
    rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_zero]
  have h₁ (t : I) : orbitLoop (x' .one) t = orbitLoop (x .zero) t := by
    rw [orbitLoop_apply, orbitLoop_apply, hx, exchangeEndData_one]
  rw [pairOfPantsClass_def, pairOfPantsClass_def]
  simp only [OrbitCapClass.toSphericalCapClass_exchange_zero,
    OrbitCapClass.toSphericalCapClass_exchange_one, OrbitCapClass.exchange_inf,
    OrbitCapClass.toSphericalCapClass_rotate]
  rw [SphericalCapClass.pairOfPantsGlue_congrLoop _ _ _ _ hv'
      (fun t ↦ h₀ t ▸ hin' .zero (by decide) t) (fun t ↦ h₁ t ▸ hin' .one (by decide) t),
    SphericalCapClass.pairOfPantsGlue_comp_const_sub_comp_exchangeMap hu ha hv
      (hin .zero (by decide)) (hin .one (by decide)) hout hv' _ _ hout'
      (continuous_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset (x .inf).property))
      (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset (x .inf).property))
      (orbitLoop_apply _) fun t ↦ by rw [orbitLoop_apply, hx, exchangeEndData_inf],
    SphericalCapClass.transportAlong_vsub_transportAlong]

end Class

end TauCeti.Floer
