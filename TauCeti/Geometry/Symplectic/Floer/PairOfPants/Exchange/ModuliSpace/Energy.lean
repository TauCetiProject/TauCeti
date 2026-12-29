/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Class
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CapClass.LoopLimit

/-!
# The class and the energy of a recentred Floer pair of pants

Let `u` be a Floer pair of pants with the output end recentred at `c`, `|c| ≤ 1`
(`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`), as for the members of the input-exchange
family behind the graded commutativity of the pair-of-pants product. Let its asymptotic loops be
contractible one-periodic orbits `x_q` with cap classes `κ_q`.

The diffeomorphism `Φ_c` of the plane (`TauCeti.Floer.exchangeMap`) is the identity near the inputs
and the translation by `c` near the output end, so `u ∘ Φ_c` is a map of `S` with the same
asymptotic loops along the ends in their usual position. The **class** `A_u` of `u` relative to the
`κ_q` is the class of the period group by which the cap class glued from `κ_0` and `κ_1` along
`u ∘ Φ_c` differs from `κ_∞`. For `c = 0` it is the class of a Floer pair of pants
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`).

For a closed nondegenerate two-form `σ` on a closed manifold this file proves the energy identity

`E(u) = A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞) + σ(A_u) - ∫_S R_K(u)`,

with the capped actions `A` and the curvature `R_K` of the perturbation, for every smooth `K` and
every smooth tame `J` which are cylindrical on the input ends and on the recentred output end. The
map `u ∘ Φ_c` does not solve a Floer equation for the standard structure of `S`, since `Φ_c` is not
holomorphic. But `Φ_c` pulls `K` back to a perturbation which is cylindrical on the ends in their
usual position, and preserves the energy and the integrated curvature, so the energy identity of
maps of `S` with `C¹`-convergent ends applies to `u ∘ Φ_c`. The energy identities of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CapClass` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange.CompactCore` are for the
input-exchange data and assume that the ends converge through charts and that the area density is
integrable; here both assumptions are replaced by the Floer equation.

## Main definitions

* `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass`: the class of a recentred Floer
  pair of pants relative to cap classes of its orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`:

* `productClass_zero`: at `c = 0` the class is that of a Floer pair of pants.
* `productClass_update_zero`, `productClass_update_one`, `productClass_update_inf`: the recapping
  laws.
* `setIntegral_floerEnergyDensity_eq_action_add_action_sub_action`: the energy identity.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product and its energy
  estimate.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the class of a pair of pants.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

/-! ### The pullback of a perturbation with recentred output end -/

section Pullback

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {c T₀ : ℝ}

/-- A perturbation which is `C¹` over `S` in its components is `C¹` as a map into the covectors
of `ℂ`. -/
private theorem contMDiffAt_of_forall_apply
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (fun p : ℂ × M ↦ K p.1 p.2)
      (equivRealProdCLM.symm z, x) := by
  have he : ContMDiffAt (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
      (fun p : ℂ × M ↦ (equivRealProdCLM p.1, p.2)) (equivRealProdCLM.symm z, x) :=
    ((equivRealProdCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  refine contMDiffAt_clm_apply.2 fun v ↦ ?_
  have h := ContMDiffAt.comp (equivRealProdCLM.symm z, x)
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hK z hz x v) he
  simpa only [comp_def, uncurry_apply_pair, ContinuousLinearEquiv.symm_apply_apply] using h

/-- A covector on `ℂ`, read in real coordinates, in terms of its components. -/
private theorem apply_equivRealProdCLM_symm (L : ℂ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L (equivRealProdCLM.symm v) = v.1 * L 1 + v.2 * L Complex.I := by
  simpa using L.apply_eq_re_smul_one_add_im_smul_I (equivRealProdCLM.symm v)

/-- **Recentring a cylindrical perturbation.** Let `K` be a perturbation which is `C¹` over `S` and
`H_q(t) dt` beyond the height `T₀` of the input ends and of the output end recentred at `c`,
`|c| ≤ 1`. Its pullback along `Φ_c` is a perturbation `K₀` which is `C¹` over `S` and `H_q(t) dt`
beyond the height `max T₀ 2` of all three ends in their usual position. -/
private theorem exists_perturbationPullback_exchangeMap_eq (hc : |c| ≤ 1)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q ≠ .inf, ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w) :
    ∃ K₀ : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v y x, perturbationPullback (exchangeMap c) (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y x =
          K₀ (equivRealProdCLM.symm y) x (equivRealProdCLM.symm v)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
          (uncurry fun z x ↦ K₀ (equivRealProdCLM.symm z) x v) (z, x)) ∧
      ∀ q w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
        K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w := by
  refine ⟨fun w x ↦ (K (equivRealProdCLM.symm (exchangeMap c (equivRealProdCLM w))) x).comp
    ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((fderiv ℝ (exchangeMap c) (equivRealProdCLM w)).comp (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))),
    fun v y x ↦ by simp [perturbationPullback_apply, apply_equivRealProdCLM_symm],
    fun z hz x v ↦ ?_, fun q w x hw ↦ ?_⟩
  · -- The pullback is bilinear in `K ∘ Φ_c` and `dΦ_c`, which are both `C¹`.
    have hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℝ × ℝ).prod I) 1
        (fun p : (ℝ × ℝ) × M ↦ (exchangeMap c p.1, p.2)) :=
      ((contDiff_exchangeMap (n := 1) c).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have hd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) 1
        (fun p : (ℝ × ℝ) × M ↦ fderiv ℝ (exchangeMap c) p.1 (equivRealProdCLM v)) :=
      (((contDiff_exchangeMap (n := 2) c).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).contMDiff.comp contMDiff_fst
    have hcomp (v : ℂ) := (hK (exchangeMap c z)
      ((exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz) x v).comp (z, x)
        hΦ.contMDiffAt
    have h := ((contDiff_fst.contMDiff.comp hd).contMDiffAt.smul (hcomp 1)).add
      ((contDiff_snd.contMDiff.comp hd).contMDiffAt.smul (hcomp Complex.I))
    refine h.congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
    simp [uncurry, apply_equivRealProdCLM_symm]
  · have hw₂ : 2 ≤ q.endSign * (q.endCoord w).re := (le_max_right _ _).trans hw
    have hpos : (positiveEndCoord q (equivRealProdCLM w)).1 = q.endSign * (q.endCoord w).re := by
      rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
    rcases eq_or_ne q .inf with rfl | hq
    · -- Near the point `Φ_c` is the translation by `c`.
      have hΦ := exchangeMap_eventuallyEq_add_of_one_lt (c := c) (y := equivRealProdCLM w)
        (by linarith)
      rw [endSign_inf, neg_one_mul] at hw
      beta_reduce
      rw [← hKH' w x ((le_max_left _ _).trans hw), hΦ.fderiv_eq, hΦ.eq_of_nhds, fderiv_add_const,
        TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
        ContinuousLinearEquiv.symm_apply_apply]
      ext v
      simp
    · -- Near the point `Φ_c` is the identity.
      have hΦ := exchangeMap_eventuallyEq_id_of_pos hq (c := c) (z := equivRealProdCLM w)
        (by linarith)
      beta_reduce
      rw [← hKH q hq w x ((le_max_left _ _).trans hw), hΦ.fderiv_eq, hΦ.eq_of_nhds,
        id_eq, ContinuousLinearEquiv.symm_apply_apply]
      ext v
      simp

end Pullback

namespace IsRecenteredFloerPairOfPants

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {c : ℝ} {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M}

/-! ### The class -/

section Class

variable {X : Puncture → ℝ → (x : M) → TangentSpace I x}
  {x : ∀ q, contractiblePeriodicSolutions (X q) 1}

/-- Along an input end, `u ∘ Φ_c` converges to the loop of the orbit. -/
theorem tendsto_comp_exchangeMap_input
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) {q : Puncture}
    (hq : q ≠ .inf) (t : unitInterval) :
    Tendsto ((u ∘ exchangeMap c) ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop (x q) t)) := by
  rw [orbitLoop_apply]
  exact tendsto_comp_exchangeMap_comp_endChart hq (hu.tendsto_input q hq t)

/-- Along the output end, `u ∘ Φ_c` converges to the loop of the orbit. -/
theorem tendsto_comp_exchangeMap_output
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (t : unitInterval) :
    Tendsto ((u ∘ exchangeMap c) ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ))
      (𝓝 (orbitLoop (x .inf) t)) := by
  rw [orbitLoop_apply]
  exact tendsto_comp_exchangeMap_comp_endChart_inf (hu.tendsto_output t)

/-- **The class of a recentred Floer pair of pants** relative to cap classes `κ_q` of its asymptotic
orbits: the class by which the cap class of `x_∞` glued from `κ_0` and `κ_1` along `u ∘ Φ_c`
(`TauCeti.Floer.SphericalCapClass.pairOfPantsGlue`) differs from `κ_∞`. The difference is taken in
the cap classes of loops, whose orientation is opposite to that of `OrbitCapClass`, as for
`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`. -/
noncomputable def productClass
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) : SphericalPeriodGroup a ch :=
  SphericalCapClass.pairOfPantsGlue
    (continuousOn_comp_exchangeMap hc hu.contMDiffOn_one.continuousOn)
    (hu.tendsto_comp_exchangeMap_input (by decide)) (hu.tendsto_comp_exchangeMap_input (by decide))
    hu.tendsto_comp_exchangeMap_output (OrbitCapClass.toSphericalCapClass (κ .zero))
    (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ OrbitCapClass.toSphericalCapClass (κ .inf)

/-- The defining equation of
`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants.productClass`. -/
theorem productClass_def
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.productClass hc κ = SphericalCapClass.pairOfPantsGlue
      (continuousOn_comp_exchangeMap hc hu.contMDiffOn_one.continuousOn)
      (hu.tendsto_comp_exchangeMap_input (by decide))
      (hu.tendsto_comp_exchangeMap_input (by decide)) hu.tendsto_comp_exchangeMap_output
      (OrbitCapClass.toSphericalCapClass (κ .zero)) (OrbitCapClass.toSphericalCapClass (κ .one)) -ᵥ
        OrbitCapClass.toSphericalCapClass (κ .inf) :=
  (rfl)

/-- **Without recentring the class is that of a Floer pair of pants.** -/
theorem productClass_zero (hu : IsRecenteredFloerPairOfPants σ 0 K J (fun q ↦ (x q).val) u)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    hu.productClass (by simp) κ =
      (isRecenteredFloerPairOfPants_zero_iff.1 hu).productClass κ := by
  rw [productClass_def, IsFloerPairOfPants.productClass_def, SphericalCapClass.pairOfPantsGlue_def,
    SphericalCapClass.pairOfPantsGlue_def]
  congr 1
  exact SphericalCapClass.pantsGlue_pairOfPantsHom_congr (by rw [exchangeMap_zero, comp_id]) ..

variable [PathConnectedSpace M]

/-- Recapping the first input orbit by a class `B` of the period group subtracts `B` from the class
of a recentred Floer pair of pants. -/
@[simp]
theorem productClass_update_zero
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (B : SphericalPeriodGroup a ch) :
    hu.productClass hc (Function.update κ .zero (B +ᵥ κ .zero)) = hu.productClass hc κ - B := by
  simp [productClass_def, vadd_vsub_assoc, sub_eq_neg_add]

/-- Recapping the second input orbit by a class `B` of the period group subtracts `B` from the
class of a recentred Floer pair of pants. -/
@[simp]
theorem productClass_update_one
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (B : SphericalPeriodGroup a ch) :
    hu.productClass hc (Function.update κ .one (B +ᵥ κ .one)) = hu.productClass hc κ - B := by
  simp [productClass_def, vadd_vsub_assoc, sub_eq_neg_add]

/-- Recapping the output orbit by a class `B` of the period group adds `B` to the class of a
recentred Floer pair of pants. -/
@[simp]
theorem productClass_update_inf
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (κ : ∀ q, OrbitCapClass a ch (x q)) (B : SphericalPeriodGroup a ch) :
    hu.productClass hc (Function.update κ .inf (B +ᵥ κ .inf)) = hu.productClass hc κ + B := by
  simp [productClass_def, vsub_vadd_eq_vsub_sub]

end Class

/-! ### The energy identity -/

section Energy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {H : Puncture → ℝ → M → ℝ} {T₀ T₁ : ℝ}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **The energy identity of a recentred Floer pair of pants at capped orbits.** Let `(M, σ)` be a
closed symplectic manifold, whose symplectic form has the integral over spheres given by `a` of
their Hurewicz classes, and let `|c| ≤ 1`. Let `K` be a smooth perturbation on the pair of pants
which beyond the height `T₀` is `H_q(t) dt` on the input ends and on the output end recentred at
`c`, for smooth one-periodic Hamiltonians `H_q`, and let `J` be smooth, tamed by `σ`, and equal to
`J_q(t)` beyond the height `T₁` of these ends. Let `u` be a Floer pair of pants recentred at `c`
whose asymptotic loops are contractible orbits `x_q`. Then for all cap classes `κ_q` of the orbits
the energy of `u` is `A(x_0, κ_0) + A(x_1, κ_1) - A(x_∞, κ_∞)`, plus the area of the class of `u`
relative to the `κ_q`, minus the integrated curvature of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_action_add_action_sub_action
    (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u) (hc : |c| ≤ 1)
    (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q ≠ .inf, ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hJe' : ∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x)
    (κ : ∀ q, OrbitCapClass a ch (x q)) :
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      CappedOrbit.hamiltonianAction hσ ha (hHs .zero) ⟨x .zero, κ .zero⟩ +
        CappedOrbit.hamiltonianAction hσ ha (hHs .one) ⟨x .one, κ .one⟩ -
        CappedOrbit.hamiltonianAction hσ ha (hHs .inf) ⟨x .inf, κ .inf⟩ +
        PeriodGroup.area _ _ (hu.productClass hc κ) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hω := hσ.isNondegenerate
  have hK₁ (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :=
    (hK z hz x v).of_le (m := 1) (by simp)
  obtain ⟨K₀, hpull, hK₀, hKH₀⟩ := exists_perturbationPullback_exchangeMap_eq hc hK₁ hKH hKH'
  have hKc (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) := contMDiffAt_of_forall_apply hK₁ hz
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have himage := image_exchangeMap_thricePuncturedSphereReal hc
  -- Energy and integrated curvature are those of `u ∘ Φ_c` for the pulled-back perturbation.
  have hE := hu.integrableOn
  rw [← himage] at hE
  have hE₀ := integrableOn_of_integrableOn_image_exchangeMap hc hS hE
    fun w hw ↦ σ.floerEnergyDensity_comp_exchangeMap hKc hpull hc hu.contMDiffOn_one hw
  have hEeq := σ.integral_floerEnergyDensity_image_exchangeMap hKc hpull hc hu.contMDiffOn_one hS
    subset_rfl
  have hReq := σ.integral_hamiltonianCurvature_image_exchangeMap hKc hpull hc u hS subset_rfl
  rw [himage] at hEeq hReq
  -- The loops of `u ∘ Φ_c` along the ends are those of `u`, which converge in `C¹`.
  have hin {q : Puncture} (hq : q ≠ .inf) :
      HasLoopLimit I ((u ∘ exchangeMap c) ∘ endChart q) (x q).val :=
    (hu.hasLoopLimit_input hω hc hK hKH hKH' hH hHs hJ hJt hJe hJe' hq).congr (a := 0)
      fun s t hs ↦ by simp only [comp_apply, exchangeMap_endChart c hq hs.le]
  have hout : HasLoopLimit I (fun z ↦ (u ∘ exchangeMap c) (endChart .inf (-z.1, z.2)))
      (x .inf).val :=
    (hu.hasLoopLimit_output hω hc hK hKH hKH' hH hHs hJ hJt hJe hJe').congr (a := 1)
      fun s t hs ↦ by simp only [comp_apply, exchangeMap_endChart_inf c (neg_le_neg hs.le)]
  simp only [CappedOrbit.hamiltonianAction, CappedOrbit.action_def, productClass_def]
  rw [hEeq, hReq]
  exact hω.integral_floerEnergyDensity_eq_action_add_action_sub_action_of_hasLoopLimit hK₀ hKH₀ hH
    (fun q ↦ (hHs q).of_le (by simp)) (contMDiffOn_comp_exchangeMap hc (hu.contMDiffOn hω hK hJ))
    hE₀ (hu.tendsto_comp_exchangeMap_input (by decide))
    (hu.tendsto_comp_exchangeMap_input (by decide)) hu.tendsto_comp_exchangeMap_output
    (hin (by decide)) (hin (by decide)) hout (ha _) (ha _) (ha _) _ _ _ _ _ _

end Energy

end IsRecenteredFloerPairOfPants

end TauCeti.SmoothTwoForm
