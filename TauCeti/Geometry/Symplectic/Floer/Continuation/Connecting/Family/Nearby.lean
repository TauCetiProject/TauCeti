/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate.Cylinder

/-!
# Nearby solutions of a family of continuation data are small perturbations

Let `(V, ω)` be a symplectic vector space and let `(J_p, H_p)` be Floer data on the cylinder that
depend smoothly on a parameter `p` in an open subset `O` of a finite-dimensional space, of period
one in `t` and cylindrical near the ends, with ends `(J₋, H₋)` and `(J₊, H₊)` that do not depend on
`p`, and with `J_p` tamed by `ω`. Let `B` be a compact set in which the one-periodic orbits of `H₋`
and `H₊` are nondegenerate, and let the suspended Hamiltonian vector fields of `H₋` and `H₊` be
globally Lipschitz, so that the time-one flows are defined. The solutions of the family from an
orbit `x₋` of `H₋` to an orbit `x₊` of `H₊` with values in `B` form the space
`TauCeti.SymplecticForm.connectingCylinderFamilySpace` of pairs `(p, u)`, with the compact-open
topology on the maps `u`. Let `(p₀, w)` be a solution whose linearized operator `D_w` on
`W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, has closed range and a finite-dimensional kernel. This file shows
that every solution `(p, v)` near `(p₀, w)` is of the form `v = w + ξ` with `ξ` small in `W^{1,q}`
(`TauCeti.SymplecticForm.`
`eventually_nhds_connectingCylinderFamilySpace_exists_eq_add_continuousValue`).

* **Uniform convergence.** If solutions `(p_n, v_n)` converge to `(p₀, w)`, then along a subsequence
  `v_n → w` in `C¹` on compact sets, by compactness of the spaces of solutions of bounded energy.
  The ends of the `v_n` are those of `w`, so no energy is lost at the ends, and as the orbits in `B`
  are nondegenerate the convergence is uniform.
* **Estimate.** By nondegeneracy `v_n` and `w` converge exponentially to their common ends, so the
  difference `ξ = v_n - w` lies in `W^{1,q}`. It solves the linearized equation of the family,
  `D_w ξ + S (p_n - p₀) = 0`, up to a small multiple of `ξ` and `p_n - p₀`
  (`TauCeti.SymplecticForm.forall_pos_eventually_norm_floerLinearization_add_le`). As the norm of
  `ξ` in `W^{1,q}` is controlled by those of `D_w ξ` in `L^q` and of `ξ` in `C⁰`, it tends to zero.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {O : Set P} {p₀ : P} {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The absorption argument of
`eventually_nhds_connectingCylinderFamilySpace_exists_eq_add_continuousValue`. -/
private theorem le_of_le_mul_add_add {a c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ)
    (h : a ≤ c * (1 / (2 * (c + 1)) * a + ρ / (4 * (c + 1)) + ρ / (4 * (c + 1)))) : a ≤ ρ := by
  have h' : a * (2 * (c + 1)) ≤ c * (a + ρ) := by
    calc a * (2 * (c + 1)) ≤ c * (1 / (2 * (c + 1)) * a + ρ / (4 * (c + 1)) +
          ρ / (4 * (c + 1))) * (2 * (c + 1)) := by gcongr
      _ = c * (a + ρ) := by field_simp; ring
  by_contra! hlt
  nlinarith [mul_le_mul_of_nonneg_left hlt.le hc]

variable (hO : IsOpen O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : (P × (ℝ × ℝ)) × V ↦
    (J r.1.1 r.1.2 r.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t)) (hB : IsCompact B)
include hO hcyl hH hJ hHper hJper hB

/-- The linearized equation of the family, in `L^q`. Let `w_k` be cylinders for the data at
`p_k → p₀` that converge uniformly to `w`, with derivatives converging locally uniformly. There is a
constant `C` such that, for every `ε > 0` and all large `k`, an element `ξ` of `W^{1,q}` represented
by `w_k - w` satisfies `‖D_w ξ‖ ≤ ε ‖ξ‖ + C ‖p_k - p₀‖`. -/
private theorem exists_forall_pos_eventually_norm_floerSobolevOperator_le
    (hJt : ∀ p ∈ O, ∀ z, ∀ x ∈ B, ω.Tames (J p z x)) (hp₀ : p₀ ∈ O) {E : ℝ}
    (hw : w ∈ ω.floerCylinderSet (J p₀) (fun _ _ ↦ 0) (H p₀) B E) {ι : Type*} {l : Filter ι}
    {p : ι → P} (hp : ∀ k, p k ∈ O) (hpp₀ : Tendsto p l (𝓝 p₀)) {v : ι → ℝ × ℝ → V}
    (hv : ∀ k, v k ∈ ω.floerCylinderSet (J (p k)) (fun _ _ ↦ 0) (H (p k)) B E)
    (hvw : TendstoUniformly v w l)
    (hdvw : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (v k)) (fderiv ℝ w) l) :
    ∃ C : ℝ, ∀ ε, 0 < ε → ε ≤ 1 → ∀ᶠ k in l, ∀ ξ : CylinderSobolev.W1p V q,
      ((ξ : Lp (V × V × V) q stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v k - w) →
        ‖ω.floerSobolevOperator q (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (H p₀) w ξ‖ ≤ ε * ‖ξ‖ + C * ‖p k - p₀‖ := by
  have hH₀ := hH.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry fun (_ : P) (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)))
      ((O ×ˢ univ) ×ˢ univ) := contDiffOn_const
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet (hcyl p₀ hp₀)
    contDiff_const (hH₀.of_le (by simp)) (hJ₀.of_le (by simp)) (fun _ _ ↦ rfl) (hHper p₀ hp₀) hB
    (hJt p₀ hp₀) E
  have hcoeff := memLp_floerJetCoeff_of_isCompact (ω := ω)
    (J := fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (hJ₀.of_le (by simp))
    contDiff_const (hH₀.of_le (by simp)) (isCompact_Icc.prod isCompact_Icc)
    (fun z ↦ ((hcyl p₀ hp₀).exists_mem_Icc_prod_Icc_eq (hJper p₀ hp₀) (fun _ _ ↦ rfl)
      (hHper p₀ hp₀) z).imp fun z' h ↦ ⟨h.1, by simp only [h.2.1], h.2.2⟩) hB
    (contDiff_of_mem_floerCylinderSet hw) (mem_of_mem_floerCylinderSet hw)
    (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM w hw z))
  -- The errors that are proportional to `p_k - p₀` are bounded by one function in `L^q`.
  set S := ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
    (fun _ _ _ ↦ 0) H w p₀
  have hS : MemLp S q stripMeasure := memLp_floerParameterDeriv_of_isCylindricalNearEnds hO hcyl hK
    hH hJ hp₀ (contDiff_of_mem_floerCylinderSet hw) q
  set L : Set (ℝ × ℝ) := Icc (-|R|) |R| ×ˢ Icc 0 1
  have hL : IsCompact L := isCompact_Icc.prod isCompact_Icc
  have hg := hS.norm.add (memLp_indicator_const q hL.measurableSet.nullMeasurableSet (1 : ℝ)
    (.inr (hL.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne))
  refine ⟨‖hg.toLp _‖, fun ε hε hε1 ↦ ?_⟩
  filter_upwards [forall_pos_eventually_norm_floerLinearization_add_le hO hcyl hK hH hJ
    (fun _ _ _ _ ↦ rfl) hHper hJper hB hJt hp₀ hw hp hpp₀ hv hvw hdvw hε] with k hk ξ hξ
  have hξn := (Lp.memLp (ξ : Lp (V × V × V) q stripMeasure)).norm
  have hξ' : ‖hξn.toLp _‖ = ‖ξ‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def, Submodule.norm_coe]
  have h : ‖ω.floerSobolevOperator q (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (H p₀) w ξ‖ ≤ ‖ε • hξn.toLp _ + ‖p k - p₀‖ • hg.toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [ω.coeFn_floerSobolevOperator hcoeff ξ, hξ, hξn.coeFn_toLp, hg.coeFn_toLp,
      Lp.coeFn_add (ε • hξn.toLp _) (‖p k - p₀‖ • hg.toLp _), Lp.coeFn_smul ε (hξn.toLp _),
      Lp.coeFn_smul ‖p k - p₀‖ (hg.toLp _),
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ hz
    rw [h₁, h₂, floerJetCoeff_jet, h₅, Pi.add_apply, h₆, h₇, Pi.smul_apply, Pi.smul_apply, h₃, h₄,
      h₂, Pi.add_apply, smul_eq_mul, smul_eq_mul]
    refine le_trans ?_ (le_abs_self _)
    have hi : L.indicator (fun _ ↦ ‖p k - p₀‖) z = ‖p k - p₀‖ * L.indicator (fun _ ↦ 1) z := by
      rw [← indicator_const_mul, mul_one]
    have hi0 : 0 ≤ ‖p k - p₀‖ * L.indicator (fun _ ↦ 1) z :=
      mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    have h₈ := (norm_le_add_norm_add _ (S z (p k - p₀))).trans
      (add_le_add (hk z hz) ((S z).le_opNorm (p k - p₀)))
    rw [hi] at h₈
    linarith [mul_le_of_le_one_left hi0 hε1]
  refine h.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, norm_smul, hξ', Real.norm_of_nonneg hε.le, norm_norm, mul_comm ‖p k - p₀‖]

variable [FiniteDimensional ℝ P] (hJt : ∀ p ∈ O, ∀ z x, ω.Tames (J p z x))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hJt hLm hLp hndm hndp hxm hxp

/-- **Convergent solutions of a family converge uniformly in `C¹_loc`.** If solutions `(p_n, v_n)`
of the family converge to a solution `(p₀, w)`, for the compact-open topology on the maps, then
along a subsequence they have one energy bound, `v_n → w` uniformly, and the derivatives converge
locally uniformly. -/
private theorem exists_subseq_tendstoUniformly_of_tendsto
    (x₀ : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp)
    {y : ℕ → ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp}
    (hy : Tendsto y atTop (𝓝 x₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E,
      ⇑x₀.val.2 ∈ ω.floerCylinderSet (J x₀.val.1) (fun _ _ ↦ 0) (H x₀.val.1) B E ∧
      (∀ n, ⇑(y (φ n)).val.2 ∈
        ω.floerCylinderSet (J (y (φ n)).val.1) (fun _ _ ↦ 0) (H (y (φ n)).val.1) B E) ∧
      TendstoUniformly (fun n ↦ ⇑(y (φ n)).val.2) x₀.val.2 atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (y (φ n)).val.2) (fderiv ℝ x₀.val.2) atTop := by
  have hp := (continuous_fst.comp continuous_subtypeVal).tendsto x₀ |>.comp hy
  have hv := (continuous_snd.comp continuous_subtypeVal).tendsto x₀ |>.comp hy
  have hmem (x : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp) :=
    mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 x.property).2
  have hp₀ : x₀.val.1 ∈ O := (mem_connectingCylinderFamilySpace.1 x₀.property).1
  -- The parameters eventually lie in a compact subset of `O`, over which the energy is bounded.
  obtain ⟨C, hCn, hCO, hC⟩ := local_compact_nhds (hO.mem_nhds hp₀)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually hCn)
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet hO hC hCO
    (fun p hp ↦ hcyl p (hCO hp)) hH (fun p hp ↦ hJ.contDiff_slice (hCO hp))
    (fun p hp ↦ hHper p (hCO hp)) hB (fun p hp z x _ ↦ hJt p (hCO hp) z x) hxm hxp
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry fun (_ : P) (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)))
      ((O ×ˢ univ) ×ˢ univ) := contDiffOn_const
  obtain ⟨φ, hφ, p', -, hp', f, hf, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family hO hK hH hJ (fun _ _ _ _ ↦ rfl)
      hHper hB hJt hC hCO (p := fun n ↦ (y (N + n)).val.1) (fun n ↦ hN _ (Nat.le_add_right N n))
      (u := fun n ↦ (y (N + n)).val.2)
      fun n ↦ hE _ (hN _ (Nat.le_add_right N n)) (hmem (y (N + n)))
  have hψ : StrictMono fun n ↦ N + φ n := hφ.const_add N
  -- The limit is `(p₀, w)`.
  obtain rfl : p' = x₀.val.1 := tendsto_nhds_unique hp' (hp.comp hψ.tendsto_atTop)
  obtain rfl : f = x₀.val.2 := funext fun z ↦ tendsto_nhds_unique
    (hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
    (((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hv).tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ z)).comp hψ.tendsto_atTop)
  obtain ⟨-, -, hunif⟩ := eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq
    (J := fun c : O ↦ J c) (Ks := fun _ _ _ ↦ 0) (Kt := fun c : O ↦ H c)
    (c := fun n ↦ ⟨(y (N + φ n)).val.1,
      (mem_connectingCylinderFamilySpace.1 (y (N + φ n)).property).1⟩) (c₀ := ⟨_, hp₀⟩)
    (fun c ↦ hcyl c c.property) (fun _ ↦ contDiff_const) (fun c ↦ hH.contDiff_slice c.property)
    (fun c ↦ hJ.contDiff_slice c.property) (fun _ _ _ ↦ rfl) (fun c ↦ hHper c c.property)
    (fun c ↦ hJper c c.property) hB (fun c z x _ ↦ hJt c c.property z x)
    (fun n ↦ hE _ (hN _ (Nat.le_add_right N _)) (hmem (y (N + φ n)))) hf hlim hdlim hLm hLp hndm
    hndp hxm hxp hxm hxp (fun n ↦ (mem_connectingCylinderSet.1 (hmem (y (N + φ n)))).2.1)
    (fun n ↦ (mem_connectingCylinderSet.1 (hmem (y (N + φ n)))).2.2)
    (mem_connectingCylinderSet.1 (hmem x₀)).2.1 (mem_connectingCylinderSet.1 (hmem x₀)).2.2 rfl rfl
  exact ⟨_, hψ, E, hf, fun n ↦ hE _ (hN _ (Nat.le_add_right N _)) (hmem (y (N + φ n))), hunif,
    hdlim⟩

/-- **Solutions of a family near a given one are small perturbations of it.** Let `(J_p, H_p)` be
Floer data that are smooth in `(p, z, x)` for `p` in the open subset `O` of a finite-dimensional
space, of period one in `t` and cylindrical near the ends, with end data and radius independent of
`p`, and with `J_p` tamed by `ω`. Let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, let the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate, and
let `x₋` and `x₊` be orbits of `H₋` and `H₊`.

Let `(p₀, w)` be a solution of the family in `B` from `x₋` to `x₊` whose linearized operator `D_w`
on `W^{1,q}(ℝ × S¹, V)`, for some `2 < q < ∞`, has closed range and a finite-dimensional kernel. For
every `ρ > 0`, the solutions `(p, v)` near `(p₀, w)`, for the compact-open topology on the maps, are
of the form `v = w + ξ` with `ξ ∈ W^{1,q}` of norm at most `ρ`. -/
theorem eventually_nhds_connectingCylinderFamilySpace_exists_eq_add_continuousValue
    (hq : 2 < q) (hqt : q ≠ ∞)
    (x₀ : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp)
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H x₀.val.1)
        x₀.val.2).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H x₀.val.1)
        x₀.val.2).ker] {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ y in 𝓝 x₀, ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ ρ ∧
      ∀ z, y.val.2 z = x₀.val.2 z + continuousValue q ξ z := by
  by_contra hcon
  obtain ⟨y', hy', hyρ'⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨φ, hφ, E, hwE, hvE, hunif, hdlim⟩ := exists_subseq_tendstoUniformly_of_tendsto hO hcyl hH
    hJ hHper hJper hB hJt hLm hLp hndm hndp hxm hxp x₀ hy'
  set y := fun n ↦ y' (φ n)
  have hyO (n : ℕ) := mem_connectingCylinderFamilySpace.1 (y n).property
  obtain ⟨hp₀, hw⟩ := mem_connectingCylinderFamilySpace.1 x₀.property
  have hw := mem_connectingCylinderSpace.1 hw
  have hpp₀ : Tendsto (fun n ↦ (y n).val.1) atTop (𝓝 x₀.val.1) :=
    ((continuous_fst.comp continuous_subtypeVal).tendsto x₀).comp (hy'.comp hφ.tendsto_atTop)
  have hwm := (mem_connectingCylinderSet.1 hw).2.1
  have hwp := (mem_connectingCylinderSet.1 hw).2.2
  have hndm₀ := hndm xm (periodic_of_tendsto_of_mem_floerCylinderSet hwE hwm.tendsto_at) hxm
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hwE hwm.tendsto_at)
  have hndp₀ := hndp xp (periodic_of_tendsto_of_mem_floerCylinderSet hwE hwp.tendsto_at) hxp
    (mem_of_tendsto_of_mem_floerCylinderSet hB.isClosed hwE hwp.tendsto_at)
  have hJt' (p : P) (hp : p ∈ O) (z : ℝ × ℝ) (x : V) (_ : x ∈ B) := hJt p hp z x
  obtain ⟨C, hD⟩ := exists_forall_pos_eventually_norm_floerSobolevOperator_le (q := q) hO hcyl
    hH hJ hHper hJper hB hJt' hp₀ hwE (fun n ↦ (hyO n).1) hpp₀ hvE hunif hdlim
  obtain ⟨c, hc0, hc⟩ :=
    exists_forall_norm_le_mul_norm_add_norm_continuousValue_of_isClosed_range hq hqt hcl
  -- All error terms are at most `δ` for large `n`.
  set δ : ℝ := ρ / (4 * (c + 1))
  have hδ0 : 0 < δ := by positivity
  have hCp : Tendsto (fun n ↦ C * ‖(y n).val.1 - x₀.val.1‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hpp₀).const_mul C
  obtain ⟨n, hn, hnC, hnu⟩ := ((hD (1 / (2 * (c + 1))) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith))).and ((hCp.eventually_le_const hδ0).and
      (Metric.tendstoUniformly_iff.1 hunif δ hδ0))).exists
  obtain ⟨ξ, hξ, hvξ⟩ :=
    exists_ae_eq_jet_sub_and_eq_add_continuousValue_of_mem_connectingCylinderSet (hcyl _ hp₀)
      (hH.contDiff_slice hp₀) (hHper _ hp₀) (hJ.contDiff_slice hp₀) (hJper _ hp₀) hB (hJt' _ hp₀)
      hLm hLp hxm hndm₀ hxp hndp₀ hq hqt (hcyl _ (hyO n).1) (hH.contDiff_slice (hyO n).1)
      (hHper _ (hyO n).1) (hJ.contDiff_slice (hyO n).1) (hJper _ (hyO n).1) (hJt' _ (hyO n).1) hw
      (mem_connectingCylinderSpace.1 (hyO n).2)
  refine hyρ' (φ n) ⟨ξ, ?_, hvξ⟩
  have hξu : ‖continuousValue q ξ‖ ≤ δ := (BoundedContinuousFunction.norm_le hδ0.le).2 fun z ↦ by
    rw [← add_sub_cancel_left (x₀.val.2 z) (continuousValue q ξ z), ← hvξ, ← dist_eq_norm,
      dist_comm]
    exact (hnu z).le
  exact le_of_le_mul_add_add hc0 hρ ((hc ξ).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((hn ξ hξ).trans (add_le_add_right hnC _)) hξu) hc0))

end TauCeti.SymplecticForm
