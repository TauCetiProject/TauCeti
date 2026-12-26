/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.NeckConstraint
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ConnectingTrajectory
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Continuity
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation

/-!
# The continuous family of solutions glued from a broken connecting trajectory

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `u` and `v` be connecting
trajectories of the Floer equation from `x₀` to `x` and from `x` to `x₁`. Let
`w_R = TauCeti.Floer.preglue x u v R` be the pre-glued maps. The solutions `w_R + ξ_R` of the Floer
equation near `w_R`, normalized by the neck constraints
`TauCeti.CylinderSobolev.neckConstraint`, exist and are unique for each large `R`
(`TauCeti.SymplecticForm.`
`exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add`), under uniform bounds on the
data and hypotheses on the decay of `u` and `v`. This file makes them into a family.

* **Continuity.** The corrections `ξ_R` tend to zero as `R → ∞` and depend continuously on `R` in
  `W^{1,q}(ℝ × S¹, V)`, for large `R` (`TauCeti.SymplecticForm.`
  `exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add_of_bounds`).
* **Connecting trajectories.** If `u` and `v` lie in a compact set `K` on which `ω` tames `J`, the
  orbits `x₀`, `x`, `x₁` are nondegenerate, and `D_u` and `D_v` are onto with kernels of dimension
  one, then the family exists for the data `(H, J)` themselves
  (`TauCeti.SymplecticForm.exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add`). No
  bound on `J`, or on the derivatives of the zeroth-order term, is needed away from `K`; the only
  global condition is that the suspended Hamiltonian vector field of `H` is Lipschitz, which
  defines its flow and hence the nondegeneracy of the orbits.

The second statement follows from the first. Only the values of `H` and `J` near `K` enter, so the
data can be truncated outside a neighbourhood of `K`
(`TauCeti.SymplecticForm.exists_floerData_eventually_nhdsSet_eq_and_bounds`); the decay of `u` and
`v` and the integrability of the jets of `∂_s u` and `∂_s v` hold for connecting trajectories
between nondegenerate orbits.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure)

section Bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}

/-- **The one-parameter family of glued solutions is continuous.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add`, the
solutions `ξ_R` of the Floer equation near the pre-glued maps that satisfy the neck constraints
tend to zero as `R → ∞` and depend continuously on `R` in `W^{1,q}`, for large `R`. For large `R`
the solution `ξ_R` is the only one of norm at most `r`. -/
theorem exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add_of_bounds
    (ω : SymplecticForm V) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) {C₀ : ℝ}
    {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huper : ∀ s t, u (s, t + 1) = u (s, t)) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (huF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hju : MemLp (jet fun z ↦ fderiv ℝ u z (1, 0)) q stripMeasure)
    (hjv : MemLp (jet fun z ↦ fderiv ℝ v z (1, 0)) q stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] CylinderSobolev.W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    (hiu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index = 1)
    (hiv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index = 1)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) :
    ∃ r > 0, ∃ (R₀ : ℝ) (ξ : ℝ → CylinderSobolev.W1p V q), Tendsto ξ atTop (𝓝 0) ∧
      ContinuousOn ξ (Ioi R₀) ∧
      ∀ R > R₀, neckConstraint q zu zv lu lv R (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : CylinderSobolev.W1p V q, neckConstraint q zu zv lu lv R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
          fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
            J z.2 (preglue x u v R z + continuousValue q η z)
              (fderiv ℝ (preglue x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) =
            0) ↔ η = ξ R) := by
  obtain ⟨C', r, ξ, hr, hξ⟩ :=
    ω.exists_eventually_exists_neckConstraint_eq_zero_ae_floer_preglue_add hq hqt hJ hH hJp hHp hJC
      hJ'K hJ'L hG'K hG'L hx hxp hu hv hκ huB hvB hue hdue hve hdve huper hvper huF hvF hju hjv hQu
      hQv hiu hiv hlu hlv
  -- The linearized operators with the neck constraints are uniformly invertible.
  obtain ⟨hux, hdux, hvx, hdvx⟩ := ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds hHp hxp huper
    hvper hκ hue hdue hve hdve
  obtain ⟨A, hA⟩ :=
    ω.exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint_of_fderiv hq
      hqt hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hQu hQv hiu hiv huper hvper huF hvF hju hjv
      hlu hlv
  obtain ⟨r', hr', hcont⟩ := ω.exists_pos_continuousOn_of_ae_floer_preglue_add_of_eval_eq_zero hq
    hqt hJ hH hJC hJ'K hJ'L hG'K hG'L hx hxp (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) huper
    hvper huB hvB hju hjv A.toNNReal zu zv lu lv
  have hξ0 : Tendsto ξ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hξ.mono fun R hR ↦ hR.2.1) ?_
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    simpa [comp_def] using h.const_mul C'
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (hξ.and (hA.and (hξ0.norm.eventually_le_const (by simpa using hr'))))
  -- The continuity theorem writes the neck constraints out as a composite of evaluations.
  have hneck (R : ℝ) : ((lu.comp (BoundedContinuousFunction.evalCLM ℝ (zu - (R, 0)))).prod
      (lv.comp (BoundedContinuousFunction.evalCLM ℝ (zv + (R, 0))))).comp (continuousValue q) =
        neckConstraint q zu zv lu lv R :=
    ContinuousLinearMap.ext fun η ↦ by simp
  refine ⟨r, hr, R₀, ξ, hξ0, (hcont (Ioi R₀) ξ (fun R hR ↦ ?_) (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    fun R hR ↦ ?_).1, fun R hR ↦ ?_⟩
  · obtain ⟨-, ⟨S, -, hS, hSA⟩, -⟩ := hR₀ R (le_of_lt hR)
    exact ⟨S, by rw [hneck, hS], hSA.trans (Real.le_coe_toNNReal A)⟩
  · exact (hR₀ R (le_of_lt hR)).2.2
  · simpa [Prod.mk_eq_zero] using (hR₀ R (le_of_lt hR)).1.1
  · obtain ⟨⟨h0, -, hr, h⟩, -⟩ := hR₀ R (le_of_lt hR)
    exact (h _ h0 hr).2 rfl
  · obtain ⟨⟨h0, -, hr, h⟩, -⟩ := hR₀ R (le_of_lt hR)
    exact ⟨h0, hr, h⟩

end Bounds

section Connecting

/-- An operator from `W^{1,q}` onto `L^q` with a kernel of dimension one has a continuous right
inverse and index one. -/
private theorem exists_comp_eq_id_and_index_eq_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : W1p V q →L[ℝ] Lp V q stripMeasure} (hs : Surjective T)
    (hk : Module.finrank ℝ T.ker = 1) :
    FiniteDimensional ℝ T.ker ∧ (∃ Q : _ →L[ℝ] _, T.comp Q = .id ℝ _) ∧ T.index = 1 := by
  have : FiniteDimensional ℝ T.ker := .of_finrank_eq_succ hk
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional_ker hs
  exact ⟨this, ⟨Q, ContinuousLinearMap.ext hQ⟩, by simp [T.index_of_surjective hs, hk]⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The family glued from a broken connecting trajectory.** Let `K` be a compact set on which `ω`
tames `J`, for a Hamiltonian whose suspended vector field is globally Lipschitz, and let `u` and `v`
be connecting trajectories in `K` from `x₀` to `x` and from `x` to `x₁` between nondegenerate
orbits. Let `2 < q < ∞`, suppose that the linearized operators `D_u` and `D_v` on
`W^{1,q}(ℝ × S¹, V)` are onto with kernels of dimension one, and let `lu`, `lv` be functionals with
`lu (∂_s u zu) ≠ 0` and `lv (∂_s v zv) ≠ 0`. Then there are `r > 0` and `ξ_R ∈ W^{1,q}` that tend to
zero as `R → ∞` and depend continuously on `R`, for large `R`, such that `ξ_R` is the only element
of norm at most `r` that satisfies the neck constraints and for which `w_R + ξ_R` solves the Floer
equation almost everywhere, where `w_R` is the pre-glued map. -/
theorem exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).ker = 1)
    (hsv : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1)
    {zu zv : ℝ × ℝ} {lu lv : V →L[ℝ] ℝ} (hlu : lu (fderiv ℝ u zu (1, 0)) ≠ 0)
    (hlv : lv (fderiv ℝ v zv (1, 0)) ≠ 0) :
    ∃ r > 0, ∃ (R₀ : ℝ) (ξ : ℝ → CylinderSobolev.W1p V q), Tendsto ξ atTop (𝓝 0) ∧
      ContinuousOn ξ (Ioi R₀) ∧ ∀ R > R₀, neckConstraint q zu zv lu lv R (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : CylinderSobolev.W1p V q, neckConstraint q zu zv lu lv R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              (J z.2 (preglue x u v R z + continuousValue q η z)).toLinearMap.toContinuousLinearMap
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2)
                    (preglue x u v R z + continuousValue q η z)) = 0) ↔ η = ξ R) := by
  -- `hfu` and `hfv` are used as instances: `memLp_jet_fderiv_apply_one_zero` asks for
  -- finite-dimensional kernels.
  obtain ⟨hfu, ⟨Qu, hQu⟩, hiu⟩ := exists_comp_eq_id_and_index_eq_one hsu hku
  obtain ⟨hfv, ⟨Qv, hQv⟩, hiv⟩ := exists_comp_eq_id_and_index_eq_one hsv hkv
  have hju := hu.memLp_jet_fderiv_apply_one_zero hq hqt hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx hnd
    (by rw [LinearMap.range_eq_top.2 hsu]; exact isClosed_univ)
  have hjv := hv.memLp_jet_fderiv_apply_one_zero hq hqt hH hHper hJ hJper hK hJt hL hx hnd hx₁ hnd₁
    (by rw [LinearMap.range_eq_top.2 hsv]; exact isClosed_univ)
  obtain ⟨κ, hκ, C, -, hux, hvx, -⟩ := exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp hu
    hv hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx hnd hx₁ hnd₁
  obtain ⟨Bu, hBu⟩ := hu.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  obtain ⟨Bv, hBv⟩ := hv.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  -- Truncate the data outside a neighbourhood of `K`.
  obtain ⟨J', H', hJ', hH', hJ'p, hH'p, hKJ, A₀, hJC, hJ'K, hJ'L, hG'K, hG'L⟩ :=
    ω.exists_floerData_eventually_nhdsSet_eq_and_bounds (n := 2) le_rfl
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hJ (H := H)
      (by norm_num; exact hH) (fun t ↦ by simp only [hJper t]) hHper hK
  have hKX := ω.eventually_nhdsSet_forall_hamiltonianVectorField_eq hKJ
  have hxX (t : ℝ) := (hKX.self_of_nhdsSet _ (hu.right_mem hK.isClosed t) t).2
  rw [← ω.floerSobolevOperator_congr_data_of_eventually_nhdsSet q hKJ hu.mem] at hQu hiu
  rw [← ω.floerSobolevOperator_congr_data_of_eventually_nhdsSet q hKJ hv.mem] at hQv hiv
  simp only [← hxX] at hux hvx
  obtain ⟨r₁, hr₁, R₁, ξ, hξ0, hξc, hξ⟩ :=
    ω.exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add_of_bounds hq hqt
      (hJ'.of_le (by norm_num)) (hH'.of_le (by norm_num)) hJ'p hH'p hJC hJ'K hJ'L hG'K hG'L
      (fun t ↦ hxX t ▸ hx t) hu.right_periodic (hu.contDiff_nat 3) (hv.contDiff_nat 3) hκ
      (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans
        ((hBu z).trans (le_max_left _ _)))
      (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans
        ((hBv z).trans (le_max_right _ _)))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      hu.periodic hv.periodic
      (fun z ↦ (ω.floerOperator_congr_data_of_eventually_nhdsSet hKJ (hu.mem z)).trans
        (hu.floerOperator_eq_zero z))
      (fun z ↦ (ω.floerOperator_congr_data_of_eventually_nhdsSet hKJ (hv.mem z)).trans
        (hv.floerOperator_eq_zero z)) hju hjv (B := max Bu Bv)
      hQu hQv hiu hiv hlu hlv
  -- Near the pre-glued maps the truncated data and the original ones give the same equation.
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hu hv hK hKX q
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (hU.and (hξ0.norm.eventually_le_const (u := min r₁ r₂) (by simpa using ⟨hr₁, hr₂⟩)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max R₁ R₂, ξ, hξ0,
    hξc.mono (Ioi_subset_Ioi (le_max_left _ _)), fun R hR ↦ ?_⟩
  obtain ⟨hRU, hRr⟩ := hR₂ R ((le_max_right _ _).trans (le_of_lt hR))
  obtain ⟨h0, -, h⟩ := hξ R ((le_max_left _ _).trans_lt hR)
  refine ⟨h0, hRr, fun η hη hηr ↦ Iff.trans (eventually_congr (.of_forall fun z ↦ ?_))
    (h η hη (hηr.trans (min_le_left _ _)))⟩
  simp only [hRU η (hηr.trans (min_le_right _ _)) z z.2]

end Connecting

end TauCeti.SymplecticForm
