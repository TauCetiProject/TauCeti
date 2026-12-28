/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding
import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Products of vector-valued `W^{1,p}` functions

Let `E` be a real inner product space of finite dimension `d`, let `F` and `G` be real Hilbert
spaces, and let `L : F × G → H` be a continuous bilinear map into a Banach space. Let `p⋆ < ∞` be
the Sobolev conjugate of `p ≥ 1`, so that `1/p⋆ + 1/d = 1/p`. By the Sobolev embedding and Hölder's
inequality, the pointwise product `(u, v) ↦ L(u, v)` maps `W^{1,p}(E; F) × W^{1,p}(E; G)` to
`W^{1,r}(E; H)`, where `1/r = 1/p + 1/p⋆ ≤ 1`. Every bound contains the weak derivative of at least
one of the two factors. The weak derivative of the product is bounded by the weak derivatives alone.

For example, in dimension three the product maps `H¹ × H¹` to `W^{1,3/2}`. Applied to the tensor
product of two vector fields, this puts the quadratic term of the Navier–Stokes equations in
`W^{1,3/2}`.

## Main declarations

* `ContinuousLinearMap.hasWeakFDerivOn_bilin_prev`: the product rule.
* `ContinuousLinearMap.holderW1pL`: the product as a continuous bilinear map, represented by the
  pointwise product (`ContinuousLinearMap.coeFn_prev_holderW1pL`), with the weak derivative given by
  the product rule (`ContinuousLinearMap.coeFn_weakFDeriv_holderW1pL`).
* `ContinuousLinearMap.norm_prev_holderW1pL_le_left`,
  `ContinuousLinearMap.norm_prev_holderW1pL_le_right`,
  `ContinuousLinearMap.norm_weakFDeriv_holderW1pL_le`: the bounds in terms of the components.
* `ContinuousLinearMap.norm_holderW1pL_le`: the same bounds for a bilinear map of norm at most one.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

variable {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
  (L : F →L[ℝ] G →L[ℝ] H) (hpstar : pstar ≠ ∞)
  (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
  (u : WeakDerivStep volume ⊤ p
    (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E)))))
  (v : WeakDerivStep volume ⊤ p
    (ContinuousLinearMap.id ℝ (Lp G p ((volume : Measure E).restrict (⊤ : Opens E)))))

include hpstar hexp in
/-- **The product rule on `W^{1,p}`.** Let `L : F × G → H` be a continuous bilinear map, and let
`1/p⋆ + 1/d = 1/p` with `p⋆ < ∞` and `1/p + 1/p⋆ ≤ 1`. For `u ∈ W^{1,p}(E; F)` and
`v ∈ W^{1,p}(E; G)`, the function `L(u, v)` has the weak derivative `L(Du, v) + L(u, Dv)`. -/
theorem _root_.ContinuousLinearMap.hasWeakFDerivOn_bilin_prev (hp : p⁻¹ + pstar⁻¹ ≤ 1) :
    HasWeakFDerivOn volume ⊤ (fun x ↦ L (prev _ u x) (prev _ v x))
      (fun x ↦ L.precompL E (weakFDeriv _ u x) (prev _ v x) +
        L.precompR E (prev _ u x) (weakFDeriv _ v x)) := by
  have hp' : p ≠ ∞ := ENNReal.ne_top_of_inv_add_inv_eq_inv (ENNReal.natCast_ne_top _) hexp
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  have hle : pstar⁻¹ ≤ p⁻¹ := hexp ▸ le_self_add
  exact (hasWeakFDerivOn_base_prev _ u).bilin_of_memLp L hpstar hp' hpstar hp'
    ((add_le_add_left hle _).trans hp) hp (by rwa [add_comm]) (hasWeakFDerivOn_base_prev _ v)
    (fun K _ _ ↦ (memLp_prev_of_inv_add_inv_eq_inv hpstar hexp u).restrict K)
    (fun K _ _ ↦ (Lp.memLp_of_restrict_coe_opens_top (weakFDeriv _ u)).restrict K)
    (fun K _ _ ↦ (memLp_prev_of_inv_add_inv_eq_inv hpstar hexp v).restrict K)
    (fun K _ _ ↦ (Lp.memLp_of_restrict_coe_opens_top (weakFDeriv _ v)).restrict K)

variable {r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ pstar)] [ENNReal.HolderTriple p pstar r]

/-- The class in `Lʳ` of the product `L(u, v)`. -/
private def bilinPrev : Lp H r (volume : Measure E) :=
  L.holderL volume p pstar r (topBaseL _ u) (sobolevEmbeddingTopL hpstar hexp v)

/-- The class in `Lʳ` of the weak derivative `L(Du, v) + L(u, Dv)` of the product. -/
private def bilinDeriv : Lp (E →L[ℝ] H) r (volume : Measure E) :=
  have : pstar.HolderTriple p r := .symm
  (L.precompL E).holderL volume p pstar r
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ u))
      (sobolevEmbeddingTopL hpstar hexp v) +
    (L.precompR E).holderL volume pstar p r (sobolevEmbeddingTopL hpstar hexp u)
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ v))

omit [CompleteSpace H] in
private theorem coeFn_bilinPrev :
    ⇑(bilinPrev (r := r) L hpstar hexp u v) =ᵐ[volume] fun x ↦ L (prev _ u x) (prev _ v x) := by
  filter_upwards [L.coeFn_holder (r := r) (topBaseL _ u) (sobolevEmbeddingTopL hpstar hexp v),
    coeFn_sobolevEmbeddingTopL hpstar hexp v] with x hx hv
  rw [bilinPrev, ContinuousLinearMap.holderL_apply_apply, hx, hv, coeFn_topBaseL,
    ContinuousLinearMap.id_apply]

omit [CompleteSpace H] in
private theorem coeFn_bilinDeriv :
    ⇑(bilinDeriv (r := r) L hpstar hexp u v) =ᵐ[volume]
      fun x ↦ L.precompL E (weakFDeriv _ u x) (prev _ v x) +
        L.precompR E (prev _ u x) (weakFDeriv _ v x) := by
  have : pstar.HolderTriple p r := .symm
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [(L.precompL E).coeFn_holder (r := r)
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ u))
      (sobolevEmbeddingTopL hpstar hexp v),
    (L.precompR E).coeFn_holder (r := r) (sobolevEmbeddingTopL hpstar hexp u)
      (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ v)),
    coeFn_sobolevEmbeddingTopL hpstar hexp u, coeFn_sobolevEmbeddingTopL hpstar hexp v]
    with x h₁ h₂ hu hv
  rw [Pi.add_apply, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.holderL_apply_apply, h₁, h₂, hu, hv, coeFn_castLpₗᵢ, coeFn_castLpₗᵢ]

/-- The product `L(u, v)` of `u ∈ W^{1,p}(E; F)` and `v ∈ W^{1,p}(E; G)`, as an element of
`W^{1,r}(E; H)`. -/
private def bilin : WeakDerivStep volume ⊤ r
    (ContinuousLinearMap.id ℝ (Lp H r ((volume : Measure E).restrict (⊤ : Opens E)))) :=
  mk _ ((castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume)).symm
      (bilinPrev (r := r) L hpstar hexp u v))
    ((castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume)).symm
      (bilinDeriv (r := r) L hpstar hexp u v)) <| by
    have hr : p⁻¹ + pstar⁻¹ ≤ 1 := by
      rw [ENNReal.HolderTriple.inv_add_inv_eq_inv p pstar r, ENNReal.inv_le_one]
      exact Fact.out
    refine ((L.hasWeakFDerivOn_bilin_prev hpstar hexp u v hr).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_of_ae (coeFn_bilinPrev (r := r) L hpstar hexp u v)] with x hx
      rw [ContinuousLinearMap.id_apply, castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]
    · filter_upwards [ae_restrict_of_ae (coeFn_bilinDeriv (r := r) L hpstar hexp u v)] with x hx
      rw [castLpₗᵢ_symm, coeFn_castLpₗᵢ, hx]

private theorem prev_bilin : prev _ (bilin (r := r) L hpstar hexp u v) =
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume)).symm
      (bilinPrev (r := r) L hpstar hexp u v) :=
  prev_mk _ _ _ _

private theorem norm_weakFDeriv_bilin_le : ‖weakFDeriv _ (bilin (r := r) L hpstar hexp u v)‖ ≤
    2 * (‖L‖ * sobolevConst (finrank ℝ E) p.toReal) * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) := by
  have : pstar.HolderTriple p r := .symm
  rw [bilin, weakFDeriv_mk, LinearIsometryEquiv.norm_map, bilinDeriv]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.holderL_apply_apply]
  have h₁ := (L.precompL E).norm_holder_apply_apply_le (r := r)
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ u))
    (sobolevEmbeddingTopL hpstar hexp v)
  have h₂ := (L.precompR E).norm_holder_apply_apply_le (r := r)
    (sobolevEmbeddingTopL hpstar hexp u)
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top volume) (weakFDeriv _ v))
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  have hu := norm_sobolevEmbeddingTopL_apply_le hpstar hexp u
  have hv := norm_sobolevEmbeddingTopL_apply_le hpstar hexp v
  calc _ ≤ ‖L‖ * ‖weakFDeriv _ u‖ * (sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ v‖) +
        ‖L‖ * (sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ u‖) * ‖weakFDeriv _ v‖ := by
        refine add_le_add (h₁.trans ?_) (h₂.trans ?_)
        · gcongr
          exact L.norm_precompL_le E
        · gcongr
          exact L.norm_precompR_le E
    _ = _ := by ring

private theorem norm_prev_bilin_le : ‖prev _ (bilin (r := r) L hpstar hexp u v)‖ ≤
    ‖L‖ * sobolevConst (finrank ℝ E) p.toReal * (‖prev _ u‖ * ‖weakFDeriv _ v‖) := by
  rw [prev_bilin, LinearIsometryEquiv.norm_map, bilinPrev,
    ContinuousLinearMap.holderL_apply_apply]
  refine (L.norm_holder_apply_apply_le _ _).trans ?_
  rw [norm_topBaseL, ContinuousLinearMap.id_apply]
  calc _ ≤ ‖L‖ * ‖prev _ u‖ * (sobolevConst (finrank ℝ E) p.toReal * ‖weakFDeriv _ v‖) := by
        gcongr
        exact norm_sobolevEmbeddingTopL_apply_le hpstar hexp v
    _ = _ := by ring

omit u v in
/-- **The product of `W^{1,p}` functions** as a continuous bilinear map. Let `L : F × G → H` be a
continuous bilinear map, with `F` and `G` real Hilbert spaces, and let `1/p⋆ + 1/d = 1/p` with
`p⋆ < ∞`, where `d` is the dimension of `E`. If `1/p + 1/p⋆ = 1/r` with `1 ≤ r`, then
`(u, v) ↦ L(u, v)` maps `W^{1,p}(E; F) × W^{1,p}(E; G)` to `W^{1,r}(E; H)`. -/
def _root_.ContinuousLinearMap.holderW1pL :
    WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp F p ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp G p ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
    WeakDerivStep volume ⊤ r
      (ContinuousLinearMap.id ℝ (Lp H r ((volume : Measure E).restrict (⊤ : Opens E)))) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ bilin (r := r) L hpstar hexp u v)
      (fun u₁ u₂ v ↦ WeakDerivStep.ext <| by
        simp only [prev_add, prev_bilin, bilinPrev, map_add, add_apply])
      (fun c u v ↦ WeakDerivStep.ext <| by
        simp only [prev_smul, prev_bilin, bilinPrev, map_smul, smul_apply])
      (fun u v₁ v₂ ↦ WeakDerivStep.ext <| by simp only [prev_add, prev_bilin, bilinPrev, map_add])
      (fun c u v ↦ WeakDerivStep.ext <| by simp only [prev_smul, prev_bilin, bilinPrev, map_smul]))
    (3 * (‖L‖ * sobolevConst (finrank ℝ E) p.toReal)) fun u v ↦ by
      refine (norm_le_norm_prev_add_norm_weakFDeriv _ _).trans ?_
      calc _ ≤ ‖L‖ * sobolevConst (finrank ℝ E) p.toReal * (‖u‖ * ‖v‖) +
            2 * (‖L‖ * sobolevConst (finrank ℝ E) p.toReal) * (‖u‖ * ‖v‖) := by
            refine add_le_add ((norm_prev_bilin_le L hpstar hexp u v).trans ?_)
              ((norm_weakFDeriv_bilin_le L hpstar hexp u v).trans ?_)
            all_goals gcongr
            exacts [norm_prev_le _ u, norm_weakFDeriv_le _ v, norm_weakFDeriv_le _ u,
              norm_weakFDeriv_le _ v]
        _ = _ := by ring

/-- The product map is represented by the pointwise product `x ↦ L (u x) (v x)`. -/
theorem _root_.ContinuousLinearMap.coeFn_prev_holderW1pL :
    ⇑(prev _ (L.holderW1pL (r := r) hpstar hexp u v)) =ᵐ[volume]
      fun x ↦ L (prev _ u x) (prev _ v x) := by
  filter_upwards [coeFn_bilinPrev (r := r) L hpstar hexp u v] with x hx
  rw [← hx, ContinuousLinearMap.holderW1pL, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
    prev_bilin, castLpₗᵢ_symm, coeFn_castLpₗᵢ]

/-- **The product rule for the product map.** The weak derivative of `L(u, v)` is represented by
`x ↦ L(Du(x), v(x)) + L(u(x), Dv(x))`. -/
theorem _root_.ContinuousLinearMap.coeFn_weakFDeriv_holderW1pL :
    ⇑(weakFDeriv _ (L.holderW1pL (r := r) hpstar hexp u v)) =ᵐ[volume]
      fun x ↦ L.precompL E (weakFDeriv _ u x) (prev _ v x) +
        L.precompR E (prev _ u x) (weakFDeriv _ v x) := by
  filter_upwards [coeFn_bilinDeriv (r := r) L hpstar hexp u v] with x hx
  rw [← hx, ContinuousLinearMap.holderW1pL, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
    bilin, weakFDeriv_mk, castLpₗᵢ_symm, coeFn_castLpₗᵢ]

/-- The bound `‖L(u, v)‖_r ≤ ‖L‖ C(d, p) ‖u‖_p ‖Dv‖_p`, where `C(d, p) = TauCeti.sobolevConst d p`
is the constant of the Sobolev inequality. -/
theorem _root_.ContinuousLinearMap.norm_prev_holderW1pL_le_left :
    ‖prev _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
      ‖L‖ * sobolevConst (finrank ℝ E) p.toReal * (‖prev _ u‖ * ‖weakFDeriv _ v‖) :=
  norm_prev_bilin_le L hpstar hexp u v

/-- The bound `‖L(u, v)‖_r ≤ ‖L‖ C(d, p) ‖Du‖_p ‖v‖_p`, where `C(d, p) = TauCeti.sobolevConst d p`
is the constant of the Sobolev inequality. -/
theorem _root_.ContinuousLinearMap.norm_prev_holderW1pL_le_right :
    ‖prev _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
      ‖L‖ * sobolevConst (finrank ℝ E) p.toReal * (‖weakFDeriv _ u‖ * ‖prev _ v‖) := by
  have h : prev _ (L.holderW1pL (r := r) hpstar hexp u v) =
      prev _ (L.flip.holderW1pL (r := r) hpstar hexp v u) := by
    refine Lp.ext (ae_restrict_of_ae ?_)
    filter_upwards [L.coeFn_prev_holderW1pL (r := r) hpstar hexp u v,
      L.flip.coeFn_prev_holderW1pL (r := r) hpstar hexp v u] with x h₁ h₂
    rw [h₁, h₂, ContinuousLinearMap.flip_apply]
  rw [h, mul_comm ‖weakFDeriv _ u‖, ← L.opNorm_flip]
  exact L.flip.norm_prev_holderW1pL_le_left hpstar hexp v u

/-- The bound `‖D(L(u, v))‖_r ≤ 2 ‖L‖ C(d, p) ‖Du‖_p ‖Dv‖_p`, where
`C(d, p) = TauCeti.sobolevConst d p` is the constant of the Sobolev inequality. -/
theorem _root_.ContinuousLinearMap.norm_weakFDeriv_holderW1pL_le :
    ‖weakFDeriv _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
      2 * (‖L‖ * sobolevConst (finrank ℝ E) p.toReal) * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) :=
  norm_weakFDeriv_bilin_le L hpstar hexp u v

/-- The bounds for the product along a bilinear map `L` with `‖L(x, y)‖ ≤ ‖x‖ ‖y‖`:
`‖L(u, v)‖_r` is at most `C(d, p) ‖u‖_p ‖Dv‖_p` and at most `C(d, p) ‖Du‖_p ‖v‖_p`, and
`‖D(L(u, v))‖_r` is at most `2 C(d, p) ‖Du‖_p ‖Dv‖_p`, where `C(d, p) = TauCeti.sobolevConst d p`.
The bound on `L` is stated pointwise because instance search need not find the norm on the
bilinear maps of a concrete application, such as the tensor product `E × E → (E →L[ℝ] E)`. -/
theorem _root_.ContinuousLinearMap.norm_holderW1pL_le (hL : ∀ x y, ‖L x y‖ ≤ ‖x‖ * ‖y‖) :
    ‖prev _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) p.toReal * (‖prev _ u‖ * ‖weakFDeriv _ v‖) ∧
      ‖prev _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
        sobolevConst (finrank ℝ E) p.toReal * (‖weakFDeriv _ u‖ * ‖prev _ v‖) ∧
      ‖weakFDeriv _ (L.holderW1pL (r := r) hpstar hexp u v)‖ ≤
        2 * sobolevConst (finrank ℝ E) p.toReal * (‖weakFDeriv _ u‖ * ‖weakFDeriv _ v‖) := by
  have hL₁ : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound₂ zero_le_one fun x y ↦ by simpa only [one_mul] using hL x y
  have hK : ‖L‖ * sobolevConst (finrank ℝ E) p.toReal ≤ sobolevConst (finrank ℝ E) p.toReal :=
    mul_le_of_le_one_left NNReal.zero_le_coe hL₁
  refine ⟨(L.norm_prev_holderW1pL_le_left hpstar hexp u v).trans ?_,
    (L.norm_prev_holderW1pL_le_right hpstar hexp u v).trans ?_,
    (L.norm_weakFDeriv_holderW1pL_le hpstar hexp u v).trans ?_⟩
  all_goals gcongr

end TauCeti.WeakDerivStep
