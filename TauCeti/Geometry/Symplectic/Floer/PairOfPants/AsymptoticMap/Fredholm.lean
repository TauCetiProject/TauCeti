/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AsymptoticMap.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Analysis.Fredholm.Closure
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Parametrix
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame

/-!
# Fredholm operators along the maps of the pair of pants with fixed asymptotics

Let `S = ℂ ∖ {0, 1}` be the pair of pants, and let `K` and `J` be a perturbation and almost complex
structures on a symplectic vector space, smooth on `S` and cylindrical far out on every end `q`. Let
`u` be a map of `S` asymptotic to loops `y_q` along the ends, not necessarily a solution of the
Floer equation. This file studies the linearized Floer operator `D_u : W^{1,2}_0(S) → L²(S)` as a
function of `u`.

* `D_u` depends continuously on `u` in the operator norm. The coefficient field of `D_u` is a
  continuous function of the point, of `u` and of the derivative of `u` in the cylindrical metric,
  which stay in a compact set once the ends are read in their charts.
* If the loops `y_q` are nondegenerate one-periodic orbits of the end Hamiltonians, `D_u` is
  Fredholm of index `∑ q, CZ(y_q) - dim_ℂ F`. For maps which are equal to the orbits far out on the
  ends this is the index theorem of
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder`. In general the coefficients
  converge along the ends to those of invertible operators, which gives a right parametrix `P` with
  `D_u P - 1` compact. Since `D_u` is a limit of Fredholm operators, it is then Fredholm
  (`ContinuousLinearMap.IsFredholm.of_mem_closure_of_comp`), and its index is that of the nearby
  operators. No rate of convergence of `u` to the orbits is needed.

## Main results

* `TauCeti.Floer.PairOfPantsAsymptoticMap.continuous_floerConformalSobolevOperator`: `D_u` depends
  continuously on `u`.
* `TauCeti.Floer.PairOfPantsAsymptoticMap.isFredholm_floerConformalSobolevOperator_and_index_eq`:
  `D_u` is Fredholm, with its index.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on families of Fredholm operators over the maps with fixed
  asymptotics.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory for surfaces with cylindrical ends.
-/

public section

noncomputable section

open Filter Function Set Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer TauCeti.ConformalSobolev
open TauCeti.SymplecticForm
  (isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq
    isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub)
open scoped ENNReal NNReal Manifold

namespace TauCeti.Floer.PairOfPantsAsymptoticMap

section Continuity

/-- The coefficients `(A, T(·) a + S)` of the linearized operator depend continuously on the value
`A` of the structures, on their derivative `T`, on the derivative `a` of the map and on `S`. -/
private theorem norm_firstOrderJetCoeff_flip_add_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {A A' S S' : V →L[ℝ] V} {T T' : V →L[ℝ] V →L[ℝ] V} {a b : V} {η L C : ℝ}
    (hA : ‖A - A'‖ ≤ η) (hT : ‖T - T'‖ ≤ η) (hS : ‖S - S'‖ ≤ η) (hL : ‖T‖ ≤ L)
    (hab : ‖a - b‖ ≤ η) (hb : ‖b‖ ≤ C) :
    ‖firstOrderJetCoeff A (T.flip a + S) - firstOrderJetCoeff A' (T'.flip b + S')‖ ≤
      η + (L * η + η * C + η) := by
  have hsplit : T.flip a + S - (T'.flip b + S') =
      T.flip (a - b) + (T - T').flip b + (S - S') := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.flip_apply, map_sub]
    abel
  have hflip (T : V →L[ℝ] V →L[ℝ] V) (c : V) : ‖T.flip c‖ ≤ ‖T‖ * ‖c‖ :=
    (T.flip.le_opNorm c).trans_eq (by rw [ContinuousLinearMap.opNorm_flip])
  have hη : 0 ≤ η := (norm_nonneg _).trans hA
  have hL₀ : 0 ≤ L := T.opNorm_nonneg.trans hL
  refine (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans ?_
  rw [hsplit]
  refine add_le_add hA ((norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) hS))
  · exact (hflip _ _).trans (by gcongr)
  · exact (hflip _ _).trans (by gcongr)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {y : Puncture → ℝ → V}
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))

include hKH hH hJeq hKs hKt hJ

/-- **The coefficients of the linearized operator over a compact set.** For maps with values in a
compact set `B`, the coefficient field of the linearized Floer operator on conformal jets is
`(A(z, v), dA(z, v) (ρ^(-1/2) ∂t v) + dG(z, v))`, for a bounded field `A` of structures and a
zeroth-order term `G`, both uniformly `C¹` in the target point over the pair of pants. -/
private theorem exists_floerConformalJetCoeff_eq {B : Set V} (hB : IsCompact B) :
    ∃ (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V),
      IsUniformlyC1On thricePuncturedSphereReal univ A ∧
      IsUniformlyC1On thricePuncturedSphereReal univ G ∧ (∃ C, ∀ z x, ‖A z x‖ ≤ C) ∧
      ∀ v : ℝ × ℝ → V, ∀ z ∈ thricePuncturedSphereReal, v z ∈ B →
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z =
        firstOrderJetCoeff (A z (v z)) ((fderiv ℝ (A z) (v z)).flip
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (0, 1)) + fderiv ℝ (G z) (v z)) := by
  obtain ⟨A, Ks, Kt, -, -, hKt', -, hev, -, hC, hn⟩ :=
    ω.exists_pairOfPantsData_eventually_nhdsSet_eq_and_isUniformlyContDiffOn hKH hH
      (J := fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (Je := fun r t x ↦ (Je r t x).toLinearMap.toContinuousLinearMap)
      (fun r ζ hζ ↦ by rw [hJeq r ζ hζ]) hKs hKt hJ hB
  have hA := (hn 1).1.isUniformlyC1On one_ne_zero
  have hG := (hn 1).2.isUniformlyC1On one_ne_zero
  refine ⟨A, _, hA, hG, hC, fun v z hz hv ↦ ?_⟩
  have hev' := (eventually_nhdsSet_iff_forall.1 hev (v z) hv)
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hX : DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (v z) :=
    (ω.contDiff_hamiltonianVectorField (n := 1) ((hKt'.of_le
      (hle (n := 2))).comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun x ↦ ⟨hz, mem_univ x⟩)).differentiable one_ne_zero _
  rw [← ω.floerConformalJetCoeff_eq_firstOrderJetCoeff
    (hA.differentiableAt z hz _ (mem_univ _)).hasFDerivAt
    (hG.differentiableAt z hz _ (mem_univ _)).hasFDerivAt hX,
    SymplecticForm.floerConformalJetCoeff_def, SymplecticForm.floerConformalJetCoeff_def,
    ω.floerLinearizationCoeff_congr_data_of_eventuallyEq v
      (hev'.mono fun x hx ↦ ((hx z hz).1).symm) (hev'.mono fun x hx ↦ ((hx z hz).2.1).symm)
      (hev'.mono fun x hx ↦ ((hx z hz).2.2).symm), (hev'.self_of_nhds z hz).1]

/-- The coefficients of the linearized Floer operator along an asymptotic map are essentially
bounded. -/
theorem memLp_floerConformalJetCoeff (u : PairOfPantsAsymptoticMap y) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le
  obtain ⟨A, G, hA, hG, ⟨CA, hCA⟩, hM⟩ := exists_floerConformalJetCoeff_eq (ω := ω) hKH hH hJeq hKs
    hKt hJ (isCompact_closedBall (0 : V) C)
  obtain ⟨L₁, hL₁⟩ := hA.exists_norm_fderiv_le
  obtain ⟨L₂, hL₂⟩ := hG.exists_norm_fderiv_le
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have hae : ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), z ∈ thricePuncturedSphereReal :=
    ae_restrict_mem hS
  refine (memLp_congr_ae (hae.mono fun z hz ↦ hM u z hz ?_)).2
    (memLp_top_firstOrderJetCoeff_flip_add hae hA.continuousOn hA.continuousOn_fderiv
      hG.continuousOn_fderiv (u.contDiffOn.continuousOn.aestronglyMeasurable hS)
      (aestronglyMeasurable_inv_sqrt_smul_fderiv measurable_cylindricalWeight.aemeasurable u (0, 1))
      (.of_forall fun z ↦ hCA z _) (hae.mono fun z hz ↦ hL₁ z hz _ (mem_univ _))
      (hae.mono fun z hz ↦ hL₂ z hz _ (mem_univ _)) (B := C) (hae.mono fun z hz ↦ ?_))
  · simpa using (norm_fst_le _).trans (hC z hz)
  · exact (((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z).unit_le_opNorm (0, 1) (by simp)).trans
      ((norm_snd_le _).trans (hC z hz))

/-- **The coefficients depend continuously on the map**: those of the linearized Floer operators
along the asymptotic maps near `u` are uniformly close over the pair of pants to those along `u`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_sub_lt
    (u : PairOfPantsAsymptoticMap y) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v : PairOfPantsAsymptoticMap y in 𝓝 u, ∀ z ∈ thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v z -
        ω.floerConformalJetCoeff cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z‖ < r := by
  obtain ⟨C, hC⟩ := u.exists_forall_norm_le
  obtain ⟨A, G, hA, hG, -, hM⟩ := exists_floerConformalJetCoeff_eq (ω := ω) hKH hH hJeq hKs
    hKt hJ (isCompact_closedBall (0 : V) (C + 1))
  obtain ⟨L, hL⟩ := hA.exists_norm_fderiv_le
  have hS₁ := positiveEndChart_mem_thricePuncturedSphereReal (q := inf) (z := (1, 0)) one_pos
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ hS₁)
  set η := r / (2 * (3 + L + C))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.uniformEquicontinuous_iff.1
    ((uniformEquicontinuousOn_univ _).1 (hA.uniformEquicontinuousOn convex_univ)) η hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformEquicontinuous_iff.1
    ((uniformEquicontinuousOn_univ _).1 hA.uniformEquicontinuousOn_fderiv) η hη
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.uniformEquicontinuous_iff.1
    ((uniformEquicontinuousOn_univ _).1 hG.uniformEquicontinuousOn_fderiv) η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_nhds_iff.1 tendsto_id)
    (min (min 1 η) (min δ₁ (min δ₂ δ₃))) (by positivity)] with v hv z hz
  have hd := hv z hz
  rw [dist_comm, id, Prod.dist_eq, max_lt_iff] at hd
  simp only [lt_min_iff] at hd
  obtain ⟨⟨⟨hv₁, -⟩, hvδ₁, hvδ₂, hvδ₃⟩, ⟨-, hwη⟩, -⟩ := hd
  have hCz := hC z hz
  have huz : ‖u z‖ ≤ C := (norm_fst_le _).trans hCz
  have hvz : ‖v z‖ ≤ C + 1 := by
    rw [dist_eq_norm] at hv₁
    linarith [norm_le_norm_add_norm_sub' (v z) (u z)]
  rw [hM v z hz (by simpa using hvz), hM u z hz (by simpa using huz.trans (by linarith))]
  -- The weighted `t`-derivatives are close and bounded.
  have hw : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (0, 1) -
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ η := by
    rw [dist_eq_norm] at hwη
    exact (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans hwη.le
  have hwu : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ C :=
    (((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z).unit_le_opNorm (0, 1) (by simp)).trans
      ((norm_snd_le _).trans hCz)
  have hA₀ := (h₁ (v z) (u z) hvδ₁ ⟨z, hz⟩).le
  have hA₁ := (h₂ (v z) (u z) hvδ₂ ⟨z, hz⟩).le
  have hG₁ := (h₃ (v z) (u z) hvδ₃ ⟨z, hz⟩).le
  have hLz := hL z hz (v z) (mem_univ _)
  rw [dist_eq_norm] at hA₀ hA₁ hG₁
  refine (norm_firstOrderJetCoeff_flip_add_sub_le hA₀ hA₁ hG₁ hLz hw hwu).trans_lt ?_
  have : η * (2 * (3 + L + C)) = r := div_mul_cancel₀ r (by positivity)
  nlinarith [L.coe_nonneg]

/-- **The linearized Floer operator of the pair of pants depends continuously on the map.** For the
topology of uniform convergence over the pair of pants of the maps and of their derivatives in the
cylindrical metric, `u ↦ D_u` is continuous in the operator norm on `W^{1,2}_0 → L²`, on the maps
with fixed asymptotic loops. -/
theorem continuous_floerConformalSobolevOperator :
    Continuous fun u : PairOfPantsAsymptoticMap y ↦
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u := by
  have hM := memLp_floerConformalJetCoeff (ω := ω) (y := y) hKH hH hJeq hKs hKt hJ
  simp only [SymplecticForm.floerConformalSobolevOperator_def]
  refine Continuous.clm_comp (continuous_iff_continuousAt.2 fun u ↦
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_) continuous_const
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_sub_lt (ω := ω) hKH hH hJeq hKs hKt
    hJ u (half_pos hε)] with v hv
  rw [dist_eq_norm]
  exact (norm_jetOperator_sub_le_of_ae_norm_sub_le
    ((hM v).aestronglyMeasurable.sub (hM u).aestronglyMeasurable) (half_pos hε).le
    ((ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet).mono
      fun z hz ↦ (hv z hz).le)).trans_lt (half_lt_self hε)

/-! ### The ends -/

omit hKs hKt in
/-- Along a map which is equal to the orbits far out on the ends, the coefficient field of the
linearized Floer operator, read in the positive end chart, is close to the end model. -/
private theorem eventually_forall_norm_comp_transferCoeff_sub_lt_of_forall_positiveEndChart_eq
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    (hy : ∀ q t, HasDerivAt (y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    {w : PairOfPantsAsymptoticMap y} {R : ℝ}
    (hR : ∀ q, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2)
    (q : Puncture) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w
          (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun t ↦ Je q t (y q t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (y q t))
          (s, t)‖ < ε := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  set T := max (max T₀ R) 2
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTR : R ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT₂ : 2 ≤ T := le_max_right _ _
  have hK (r : Puncture) (z : ℝ × ℝ) (hz : T ≤ (positiveEndCoord r z).1) :=
    eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH r)
      ((max_le hT₀ hT₂).trans hz)
  obtain ⟨hfl, hwy, hδ⟩ :=
    isComplexLinearMap_perturbedFDeriv_and_tendstoUniformlyOn_of_comp_positiveEndChart_eq
      hH hHs hy hT₂ (fun r ζ hζ ↦ hJeq r ζ (hT₀.trans hζ))
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun r z _ hz ↦ by simp only [hK r z hz, and_self]) (fun z hz ↦ w.differentiableAt hz)
      (fun r ζ hζ ↦ hR r ζ (hTR.trans hζ))
  have hS (ζ : ℝ × ℝ) (hζ : T + 1 ≤ ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  exact ω.eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt hH
    (hHs q) ((contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq q)).of_le
      (hle (n := 1))) (T := T + 1) (fun ζ hζ ↦ hJeq q ζ (by linarith))
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (fun ζ hζ ↦ by simp only [hK q (positiveEndChart q ζ)
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith), and_self])
    (fun ζ hζ ↦ w.differentiableAt (hS ζ hζ))
    (fun ζ hζ ↦ hfl q _ (hS ζ hζ) (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (β := fun _ ↦ 1) (fun _ _ ↦ ⟨rfl, by simp⟩) (w.continuous_end q) (hwy q) (hδ q) hε

/-- **The linearized operator along an asymptotic map converges to the end models.** If the loops
`y_q` are one-periodic orbits of the end Hamiltonians `H'_q`, then far out on the end `q` the
coefficient field of the linearized Floer operator along an asymptotic map, read in the positive end
chart, is uniformly close to the end model of the structures `J_q(t, y_q(t))` and the linearized
vector fields `dX_{H'_q(t)}(y_q(t))`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    (hy : ∀ q t, HasDerivAt (y q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
    (u : PairOfPantsAsymptoticMap y) (q : Puncture) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (positiveEndChart q (s, t))).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)) -
        endModelCoeff q (fun t ↦ Je q t (y q t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) (y q t))
          (s, t)‖ < ε := by
  obtain ⟨τ, hτ₀, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  have hyc (q : Puncture) : ContDiff ℝ 1 (y q) := contDiff_one_of_hasDerivAt
    (X := fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian (hHs q))).continuous (hy q)
  -- Compare `u` with a close map `w` equal to the orbits far out.
  have hclose := eventually_forall_norm_floerConformalJetCoeff_sub_lt (ω := ω) hKH hH hJeq hKs hKt
    hJ u (by positivity : 0 < ε / (2 * (τ + 1)))
  obtain ⟨w, ⟨R, hR⟩, hw⟩ :=
    ((dense_setOfPred_forall_positiveEndChart_eq hyc).inter_nhds_nonempty hclose)
  have hmodel := eventually_forall_norm_comp_transferCoeff_sub_lt_of_forall_positiveEndChart_eq
    (ω := ω) hKH hH hJeq hJ hHs hy hR q (half_pos hε)
  filter_upwards [hmodel, eventually_ge_atTop 2] with s hs hsT t ht
  have hz : positiveEndChart q (s, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (two_pos.trans_le hsT)
  have hτ' : ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1)
      (s, t)‖ ≤ τ := by
    rw [← transferCoeff_endCutoff_of_add_one_le (T := 1) (by linarith : (1 : ℝ) + 1 ≤ s)]
    exact hτ 1 le_rfl _
  have h := hw _ hz
  rw [norm_sub_rev] at h
  have hcomp := (ContinuousLinearMap.opNorm_comp_le (ω.floerConformalJetCoeff cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (positiveEndChart q (s, t)) -
    ω.floerConformalJetCoeff cylindricalWeight
      (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w (positiveEndChart q (s, t)))
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))).trans
        (mul_le_mul h.le hτ' (norm_nonneg _) (by positivity))
  have hτε : ε / (2 * (τ + 1)) * τ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [ContinuousLinearMap.sub_comp] at hcomp
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add_of_le_of_lt (hcomp.trans hτε) (hs t ht)) |>.trans_eq (add_halves ε)

end Continuity

section Fredholm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {L : Puncture → ℝ≥0} {y : Puncture → ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hy : ∀ q t, HasDerivAt (y q)
    (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (y q t)) t)
  (hnd : ∀ q, IsNondegenerateFixedPt 𝓘(ℝ, F)
    (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hL q) 0 1) (y q 0))

include hω hKH hH hJeq hKs hKt hJ hJc hnd hy

/-- The linearized operator along an asymptotic map has a right parametrix modulo compact
operators. -/
private theorem exists_isCompactOperator_floerConformalSobolevOperator_comp_sub_one
    (u : PairOfPantsAsymptoticMap y) :
    ∃ P : Lp F 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 F thricePuncturedSphereReal cylindricalWeight,
      IsCompactOperator ((ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp P -
          1 : Lp F 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
            Lp F 2 (volume.restrict thricePuncturedSphereReal)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs (q : Puncture) : ContDiff ℝ 3 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
      (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
  have hHs₂ (q : Puncture) : ContDiff ℝ 2 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hH'p (q : Puncture) : Periodic (positiveEndHamiltonian H q) 1 :=
    periodic_positiveEndHamiltonian (hH q)
  have hyc (q : Puncture) : ContDiff ℝ 2 (y q) :=
    contDiff_succ_of_hasDerivAt (n := 1)
      (X := fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
      (ω.contDiff_hamiltonianVectorField_uncurry
        (contDiff_uncurry_positiveEndHamiltonian (hHs₂ q))) (hy q)
  have hM := u.memLp_floerConformalJetCoeff (ω := ω) hKH hH hJeq hKs hKt hJ
  have hJu (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      ContinuousAt (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) z :=
    ContinuousAt.comp (f := fun z ↦ (z, u z)) (hJ.continuousOn.continuousAt
      ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ (u z)⟩))
        (continuousAt_id.prodMk (u.differentiableAt hz).continuousAt)
  refine ω.exists_isCompactOperator_floerConformalSobolevOperator_comp_sub_one_of_endParametrix hω
    (hL inf) (contDiff_uncurry_positiveEndHamiltonian (hHs inf)) (hH'p inf) (hy inf)
    (u.periodic_end inf) (hnd inf) hJu (fun z hz ↦ hJc z hz _) hM fun q ↦ ?_
  -- On each end the coefficients converge to an end model which is invertible.
  have hJeC := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
    (hJ.of_le (hle (n := 2))) (hJeq q)
  have hJy : ContDiff ℝ 2 fun t ↦ (Je q t (y q t)).toLinearMap.toContinuousLinearMap :=
    hJeC.comp (contDiff_id.prodMk (hyc q))
  have hJec (t : ℝ) : ω.Compatible (Je q t (y q t)) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq q) t _ (mem_univ _)
  have hJp : Periodic (fun t ↦ Je q t (y q t)) 1 := fun t ↦ by
    simp only [periodic_of_forall_positiveEndChart_eq q (hJeq q) t, u.periodic_end q t]
  refine hasEndParametrixPiece_of_tendsto_endModelCoeff q hM hJy.continuous
    (ω.continuous_fderiv_hamiltonianVectorField_positiveEndHamiltonian (hHs₂ q)
      (u.continuous_end q))
    (ω.isInvertible_stationarySobolevOperator_of_compatible hω (hL q)
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)) (hH'p q) (hy q) (u.periodic_end q) (hnd q)
      hJec hJy hJp) fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (eventually_forall_norm_floerConformalJetCoeff_comp_transferCoeff_sub_lt (ω := ω) hKH hH hJeq
      hKs hKt hJ hHs₂ hy u q hε)
  refine ⟨T, (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hTζ ↦ ?_⟩
  exact (hT ζ.1 hTζ.le ζ.2 hζ.2).le

/-- **The index formula for the maps equal to the orbits far out.** -/
private theorem isFredholm_and_index_eq_of_forall_positiveEndChart_eq
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {u : PairOfPantsAsymptoticMap y} {R : ℝ}
    (hR : ∀ q, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → u (positiveEndChart q ζ) = y q ζ.2) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index : ℝ) =
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  obtain rfl : ω = imInnerSymplecticForm F := SymplecticForm.toBilinForm_injective <|
    LinearMap.ext₂ fun v w ↦ (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hnhds {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  -- The values of `J` at the punctures do not matter.
  obtain ⟨J', hJJ', hJ', hJ'c⟩ :=
    SymplecticForm.exists_eqOn_forall_compatible (hJ.of_le (hle (n := 1))) hJc
  rw [← SymplecticForm.floerConformalSobolevOperator_congr_structure hJJ']
  exact isFredholm_floerConformalSobolevOperator_and_index_eq_sum_orbitConleyZehnderIndex_sub hH
    (fun q ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
      (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))) hL hy u.periodic_end hnd
    (R := max (max T₀ 2) R) (fun z hz ↦ hJ'.contDiffAt (hnhds hz _)) (fun z x ↦ (hJ'c z x).tames)
    (fun q ↦ (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq q)).of_le
      (hle (n := 1)))
    (fun q ζ hζ ↦ (hJJ' (positiveEndChart_mem_thricePuncturedSphereReal (two_pos.trans_le
      (((le_max_right _ _).trans (le_max_left _ _)).trans hζ)))).trans
        (hJeq q ζ (((le_max_left _ _).trans (le_max_left _ _)).trans hζ)))
    (fun z _ ↦ hJ'c z _) u.contDiffOn (fun q ζ hζ ↦ hR q ζ ((le_max_right _ _).trans hζ))
    (fun z hz ↦ (hKs.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (hKt.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun q z _ hz ↦ by
      rw [eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH q)
        ((le_max_left _ _).trans hz)]
      exact ⟨rfl, rfl⟩)

/-- **The linearized Floer operator along a map of the pair of pants asymptotic to nondegenerate
orbits is Fredholm**, and its index depends only on the orbits. Let `F` be a complex inner product
space with the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each
end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on
`S × F`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω` and equal to `J_q(t, x)` beyond
`T₀` in the positive end chart of `q`. Let the suspended Hamiltonian vector field of every end
Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`) be globally Lipschitz, and let `y_q` be
nondegenerate `1`-periodic orbits of `H'_q`. Then for every map `u` of the pair of pants asymptotic
to the loops `y_q` the operator `D_u : W^{1,2}_0(S) → L²(S)` is Fredholm, of index
`∑ q, CZ(y_q) - dim_ℂ F`. The map `u` need not solve the Floer equation. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (u : PairOfPantsAsymptoticMap y) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).IsFredholm ∧
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index : ℝ) =
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  have hyc (q : Puncture) : ContDiff ℝ 1 (y q) := contDiff_one_of_hasDerivAt
    (X := fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
      (contDiff_uncurry_positiveEndHamiltonian (hHs q))).continuous (hy q)
  have hcont := continuous_floerConformalSobolevOperator (ω := ω) (y := y) hKH hH hJeq hKs hKt hJ
  have hdense := dense_setOfPred_forall_positiveEndChart_eq hyc
  have hend (w : PairOfPantsAsymptoticMap y)
      (hw : ∃ R, ∀ q, ∀ ζ : ℝ × ℝ, R ≤ ζ.1 → w (positiveEndChart q ζ) = y q ζ.2) :=
    isFredholm_and_index_eq_of_forall_positiveEndChart_eq hω hKH hH hJeq hKs hKt hJ hJc hL hy hnd
      hHs hw.choose_spec
  obtain ⟨P, hP⟩ := exists_isCompactOperator_floerConformalSobolevOperator_comp_sub_one hω hKH hH
    hJeq hKs hKt hJ hJc hL hy hnd u
  have hDP := isFredholm_one_add hP
  rw [add_sub_cancel] at hDP
  have hF := ContinuousLinearMap.IsFredholm.of_mem_closure_of_comp
    (map_mem_closure hcont (hdense u) fun w hw ↦ (hend w hw).1) hDP
  -- The index is locally constant, and it is known on a dense set of maps.
  obtain ⟨w, hw, hwi⟩ := hdense.inter_nhds_nonempty
    (hcont.continuousAt.eventually hF.eventually_nhds_index_eq)
  have h := (hend w hw).2
  rw [ContinuousLinearMap.index_def, show LinearMap.index _ = _ from hwi,
    ← ContinuousLinearMap.index_def] at h
  exact ⟨hF, h⟩

end Fredholm

end TauCeti.Floer.PairOfPantsAsymptoticMap
