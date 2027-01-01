/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.LevelSet.Embedding
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Charts of the solutions of a regular family of Floer equations

Let `(K_p, J_p)` be a smooth family of data on the pair of pants `S = ℂ ∖ {0, 1}` with values in a
symplectic vector space `(V, ω)`, for `p` in an open subset `O` of a finite-dimensional space `P`,
with the same ends for all `p`. Consider the pairs `(p, u)` of a parameter and a Floer pair of pants
`u` for the data at `p`, in a compact set `B` and with given nondegenerate orbits at the ends, as a
subspace of `P × C(S, V)`. Linearizing the equation in the map and in the parameter gives the
extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,q}_0(S, V) × P → L^q(S, V)`, `2 < q < ∞`
(`TauCeti.SymplecticForm.floerConformalExtendedOperator`), whose index is `ind D_{p,u} + dim P`. At
a solution `(p, u)` whose image has closure in the interior of `B`, this file proves the following.

* If the extended operator is onto, the space of solutions is homeomorphic near `(p, u)` to an open
  subset of `ℝᵐ`, `m = ind D_{p,u} + dim P`
  (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsFamilySpace`). If this holds
  at all solutions, they form a topological manifold
  (`TauCeti.SymplecticForm.nonempty_chartedSpace_floerPairOfPantsFamilySpace`).
* If `D_{p,u}` itself is onto, so that `u` is a regular solution for the data at `p`, then near
  `(p, u)` the space is homeomorphic to an open subset of `ℝⁿ × P`, `n = ind D_{p,u}`, by a map that
  preserves the parameter
  (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsFamilySpace_snd_eq`).

The second statement describes the solutions over the ends of a path of data that joins two regular
data, where the space of solutions over the path has its boundary.

The solutions near `(p, u)` are the zeros of one section of Banach spaces near `(0, p)`, by the
identification of the space of solutions with a subspace of `W^{1,q}_0(S, V) × P` in
`TauCeti.SymplecticForm.exists_isEmbedding_floerPairOfPantsFamilySpace`, so both statements follow
from the implicit function theorem. The section is smooth if the data are bounded uniformly in the
target point. Since only the solutions in `B` matter, the data are first replaced by data with such
bounds that agree with them near `B`
(`TauCeti.SymplecticForm.exists_isCompactlyVaryingFloerFamily_eventually_nhdsSet_eq`). No bounds are
assumed on the given data.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Theorem 3.1.8, on regular homotopies and the
  parametrized moduli spaces, and Appendix A.3, on zero sets of Fredholm sections.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on homotopies of the data on a surface.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O : Set P} {L : Puncture → ℝ≥0}
  {y : Puncture → ℝ → V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The zero element of `W^{1,q}_0(S, V)` is the class of the orthonormal jet of `w - w`. -/
private theorem coeFn_zero_ae_eq_orthonormalJet_sub_self [NormedSpace ℝ V] {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (w : ℝ × ℝ → V) :
    ((0 : W1p V thricePuncturedSphereReal cylindricalWeight q) :
      Lp (V × V × V) q (areaMeasure thricePuncturedSphereReal cylindricalWeight))
        =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
          orthonormalJet cylindricalWeight (w - w) :=
  (Lp.coeFn_zero ..).trans <| .of_eq <| funext fun z ↦ by simp [orthonormalJet_apply, Prod.ext_iff]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The Floer operator in jet form at `(ξ, p)` and `z` only depends on the data at `p` and `z` near
the point `w(z) + ξ(z)`. -/
private theorem floerConformalFamilyField_eq_of_eventually {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {A A' : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt Ks' Kt' : P → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    {r : W1p V thricePuncturedSphereReal cylindricalWeight q × P} {z : ℝ × ℝ}
    (h : ∀ᶠ y in 𝓝 (w z + continuousValue q hasBoundedGeometry_cylindricalWeight r.1 z),
      A' r.2 z y = A r.2 z y ∧ Ks' r.2 z y = Ks r.2 z y ∧ Kt' r.2 z y = Kt r.2 z y) :
    ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight A' Ks' Kt' w r z =
      ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight A Ks Kt w r z := by
  simp only [floerConformalFamilyField_def, floerConformalZerothOrder_def, floerZerothOrder_def,
    h.self_of_nhds.1, ω.hamiltonianVectorField_congr_of_eventuallyEq (h.mono fun _ h ↦ h.2.1),
    ω.hamiltonianVectorField_congr_of_eventuallyEq (h.mono fun _ h ↦ h.2.2)]

variable (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J p z x))
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))

include hO hKH hH hB hJt hJeq hL hnd hKs hKt hJ

/-- **The section whose zeros are the solutions of the family.** Around a Floer pair of pants `w` in
`B` for the data at `p₀` there is a map `Φ` from `W^{1,q}_0(S, V) × P` to `L^q(S, V)`, strictly
differentiable at `(0, p₀)` with derivative the extended operator, such that for `p ∈ O` and `w + ξ`
with values in `B` the equation `Φ(ξ, p) = 0` is the Floer equation of the data at `p` for
`w + ξ`. -/
private theorem exists_hasStrictFDerivAt_and_forall_eq_zero_iff {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) {p₀ : P} (hp₀ : p₀ ∈ O) {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a) :
    ∃ Φ : W1p V thricePuncturedSphereReal cylindricalWeight q × P →
        Lp V q (areaMeasure thricePuncturedSphereReal cylindricalWeight),
      HasStrictFDerivAt Φ
        (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w p₀) (0, p₀) ∧
      Φ (0, p₀) = 0 ∧ ∀ r, r.2 ∈ O → (∀ z ∈ thricePuncturedSphereReal,
          w z + continuousValue q hasBoundedGeometry_cylindricalWeight r.1 z ∈ B) →
        (Φ r = 0 ↔ ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
          ω.floerConformalFamilyField hasBoundedGeometry_cylindricalWeight
            (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
            (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w r z = 0) := by
  have hS := isOpen_thricePuncturedSphereReal
  have hρ := hasBoundedGeometry_cylindricalWeight
  obtain ⟨J', Ks', Kt', hag, -, hfam, hu⟩ :=
    ω.exists_isCompactlyVaryingFloerFamily_eventually_nhdsSet_eq hO hKH hH hJeq hKs hKt hJ hB
  obtain ⟨⟨M, hM⟩, hu⟩ := hu p₀ hp₀
  replace hfam := hfam p₀ hp₀ 0
  have hwB := mapsTo_of_mem_floerPairsOfPants hw
  have hw₁ := contDiffOn_one_of_mem_floerPairsOfPants hw
  have hwd (z) (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ w z :=
    (hw₁.contDiffAt (hS.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  have hwF (z) (hz : z ∈ thricePuncturedSphereReal) :=
    floerOperator_eq_zero_of_eventually_nhdsSet_eq_of_mem_floerPairsOfPants
      (hag.mono fun y h ↦ h p₀) hw hz
  have hwF' : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
      ω.floerOperator (J' p₀) (Ks' p₀) (Kt' p₀) w z) q
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    MemLp.zero.ae_eq ((ae_areaMeasure_mem hS.measurableSet).mono fun z hz ↦ by simp [hwF z hz])
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_inv_sqrt_smul_fderiv_apply_le_of_mem_floerPairsOfPants
      (hKH p₀ hp₀) hH hB (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ hJt p₀ hp₀ z hz x) (hJeq p₀ hp₀ r)) (hJeq p₀ hp₀) hL hnd
      (hKs.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp₀)
      (hKt.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp₀)
      (hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp₀) hw (0, 1)
  have hsec := contDiff_floerConformalSection_of_isUniformlyContDiffOn (n := 0)
    (fst_ae_eq_continuousValue hρ hq hqt) (ae_areaMeasure_mem hS.measurableSet)
    hρ.isWeight.aemeasurable ((hw₁.continuousOn.aestronglyMeasurable hS.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous) (fun z hz ↦ hR _ (hwB hz)) (fun z _ ↦ hC z)
    (fun z _ ↦ hM z) (hu 1).1 (hu 1).2
  rw [Nat.cast_zero, zero_add] at hsec
  refine ⟨ω.floerConformalFamilySection hρ J' Ks' Kt' w, ?_,
    hfam.floerConformalFamilySection_eq_zero hρ hq hqt hwd hC hwF' hp₀ hwd hwF
      (coeFn_zero_ae_eq_orthonormalJet_sub_self w),
    fun r hr hrB ↦ ?_⟩
  · have h := (hfam.contDiffAt_floerConformalFamilySection hρ hq hqt hw₁.continuousOn hC hwF'
      (m := 1) (by simp) (r := (0, p₀)) hsec.contDiffAt hp₀).hasStrictFDerivAt_fderiv one_ne_zero
    rwa [hfam.fderiv_floerConformalFamilySection hρ hq hqt hwd hC hwF' hsec.contDiffAt hp₀ hw₁
      (fun z _ ↦ hC z) (coeFn_zero_ae_eq_orthonormalJet_sub_self w),
      ω.floerConformalExtendedOperator_congr_data_of_eventuallyEq
        hS.measurableSet fun z hz ↦ .of_forall fun p ↦
          (eventually_nhdsSet_iff_forall.1 hag _ (hwB hz)).mono fun y h ↦ h p z hz] at h
  · have hrep := hfam.coeFn_floerConformalFamilySection hρ hq hqt hw₁.continuousOn hC hwF' hr
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine eventually_congr ?_
    filter_upwards [hrep, ae_areaMeasure_mem hS.measurableSet] with z hz hzS
    rw [hz, Pi.zero_apply]
    exact Eq.congr_left <| floerConformalFamilyField_eq_of_eventually <|
      (eventually_nhdsSet_iff_forall.1 hag _ (hrB z hzS)).mono fun y h ↦ h r.2 z hzS

variable [FiniteDimensional ℝ P]

/-- **The solutions of the family near one of them are the zeros of a section.** Let `(p₀, w)` be a
solution whose image has closure in the interior of `B`. The space of solutions embeds in
`W^{1,q}_0(S, V) × P`, compatibly with the parameter, with `(p₀, w)` mapped to `(0, p₀)`, into the
zero set of a map `Φ` to `L^q(S, V)` which is strictly differentiable at `(0, p₀)` with derivative
the extended operator. Near `(0, p₀)` all zeros of `Φ` are in the image. -/
private theorem exists_isEmbedding_and_hasStrictFDerivAt {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞) (f₀ : ω.floerPairOfPantsFamilySpace K J H B O y)
    (hf₀ : closure (range f₀.val.2) ⊆ interior B) {w : ℝ × ℝ → V} (hfw : ∀ z, f₀.val.2 z = w z) :
    ∃ (Ψ : ω.floerPairOfPantsFamilySpace K J H B O y →
        W1p V thricePuncturedSphereReal cylindricalWeight q × P)
      (Φ : W1p V thricePuncturedSphereReal cylindricalWeight q × P →
        Lp V q (areaMeasure thricePuncturedSphereReal cylindricalWeight)),
      IsEmbedding Ψ ∧ Ψ f₀ = (0, f₀.val.1) ∧ (∀ f, (Ψ f).2 = f.val.1) ∧
      HasStrictFDerivAt Φ
        (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w f₀.val.1)
        (0, f₀.val.1) ∧
      (∀ f, Φ (Ψ f) = 0) ∧ ∀ᶠ r in 𝓝 (0, f₀.val.1), Φ r = 0 → r ∈ range Ψ := by
  have hρ := hasBoundedGeometry_cylindricalWeight
  obtain ⟨⟨p₀, g₀⟩, hmem⟩ := f₀
  obtain ⟨hp₀, hg₀⟩ := mem_floerPairOfPantsFamilySpace.1 hmem
  obtain ⟨⟨E, hw⟩, hwy⟩ := (mem_floerPairOfPantsSpace_iff_of_forall_apply_eq hfw).1 hg₀
  obtain ⟨Ψ, hΨ, hΨp, hev, hrange⟩ := exists_isEmbedding_floerPairOfPantsFamilySpace hO hKH hH hB
    hJt hJeq hL hnd hKs hKt hJ hq hqt hp₀ ⟨E, hw⟩ hwy
  obtain ⟨Φ, hΦ, hΦw, hΦ0⟩ := exists_hasStrictFDerivAt_and_forall_eq_zero_iff hO hKH hH hB hJt hJeq
    hL hnd hKs hKt hJ hq hqt hp₀ hw
  rw [Set.ext_iff] at hrange
  have hΦΨ (f) : Φ (Ψ f) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := (hrange _).1 (mem_range_self f)
    exact (hΦ0 _ h₁ h₂).2 h₃
  -- `w` itself is the zero solution.
  have hf0 : Ψ ⟨(p₀, g₀), hmem⟩ = (0, p₀) := by
    have hwB (z) (hz : z ∈ thricePuncturedSphereReal) : w z + continuousValue q hρ 0 z ∈ B := by
      simpa using mapsTo_of_mem_floerPairsOfPants hw hz
    obtain ⟨g, hg⟩ := (hrange (0, p₀)).2 ⟨hp₀, hwB, (hΦ0 _ hp₀ hwB).1 hΦw⟩
    rw [← hg, show (⟨(p₀, g₀), hmem⟩ : ω.floerPairOfPantsFamilySpace K J H B O y) = g from
      Subtype.ext (Prod.ext (by rw [← hΨp g, hg]) (ContinuousMap.ext fun z ↦ ?_))]
    have h := hev g z
    rw [hg, map_zero, FunLike.coe_zero, Pi.zero_apply, eq_comm, sub_eq_zero] at h
    exact (hfw z).trans h.symm
  -- The solutions `w + ξ` with `ξ` uniformly small take values in `B`.
  obtain ⟨δ, hδ, hδB⟩ := (hB.of_isClosed_subset isClosed_closure
    (hf₀.trans interior_subset)).exists_thickening_subset_open isOpen_interior hf₀
  have hB' (x : W1p V thricePuncturedSphereReal cylindricalWeight q)
      (hx : ‖continuousValue q hρ x‖ < δ) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      w z + continuousValue q hρ x z ∈ B := by
    refine interior_subset (hδB (Metric.mem_thickening_iff.2 ⟨w z, subset_closure
      ⟨⟨z, hz⟩, hfw ⟨z, hz⟩⟩, ?_⟩))
    simpa using ((continuousValue q hρ x).norm_coe_le_norm z).trans_lt hx
  refine ⟨Ψ, Φ, hΨ, hf0, hΨp, hΦ, hΦΨ, ?_⟩
  have hc : Continuous fun r : W1p V thricePuncturedSphereReal cylindricalWeight q × P ↦
      ‖continuousValue q hρ r.1‖ := ((continuousValue q hρ).continuous.comp continuous_fst).norm
  filter_upwards [hc.continuousAt.eventually_lt_const (u := δ) (by simpa using hδ),
    continuous_snd.continuousAt.eventually_mem (hO.mem_nhds hp₀)] with r hr hrO h0
  exact (hrange r).2 ⟨hrO, hB' _ hr, (hΦ0 r hrO (hB' _ hr)).1 h0⟩

/-- **Charts at a regular solution of a family of Floer equations.** Let `(K_p, J_p)`, `p ∈ O`, be a
smooth family of data on `S = ℂ ∖ {0, 1}` with values in `V` and the same ends for all `p`, with
every structure `J_p(z, x)` tamed by `ω` and every `1`-periodic orbit in the compact set `B` of the
Hamiltonians at the ends nondegenerate. Let `f₀ = (p₀, w)` be a solution with ends `y_r` whose image
has closure in the interior of `B`. Suppose that, for some `2 < q < ∞`, the linearized operator
`D_{p₀,w}` on `W^{1,q}` is Fredholm and the extended operator `(ξ, μ) ↦ D_{p₀,w} ξ + S μ` is onto.
Then a neighbourhood of `f₀` in the space of solutions is homeomorphic to an open subset of `ℝᵐ`,
for `m = ind D_{p₀,w} + dim P`. -/
theorem exists_openPartialHomeomorph_floerPairOfPantsFamilySpace {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) (f₀ : ω.floerPairOfPantsFamilySpace K J H B O y)
    (hf₀ : closure (range f₀.val.2) ⊆ interior B) {w : ℝ × ℝ → V} (hfw : ∀ z, f₀.val.2 z = w z)
    (hFred : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J f₀.val.1 z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm)
    (hsurj : Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal
        cylindricalWeight q (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w f₀.val.1))
    {m : ℕ} (hm : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J f₀.val.1 z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x Complex.I) w).index +
          Module.finrank ℝ P = m) :
    ∃ e : OpenPartialHomeomorph (ω.floerPairOfPantsFamilySpace K J H B O y)
      (EuclideanSpace ℝ (Fin m)), f₀ ∈ e.source := by
  obtain ⟨Ψ, Φ, hΨ, hΨ0, -, hΦ, hΦΨ, hr⟩ := exists_isEmbedding_and_hasStrictFDerivAt hO hKH hH hB
    hJt hJeq hL hnd hKs hKt hJ hq hqt f₀ hf₀ hfw
  obtain ⟨hF, hi⟩ := ω.isFredholm_and_index_floerConformalExtendedOperator (q := f₀.val.1)
    (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) hFred
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_of_isEmbedding_levelSet hΦ hF
    hF.closedComplemented_ker hsurj (hi.trans hm) hΨ hΨ0 hΦΨ hr
  exact ⟨e.transHomeomorph (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph, he⟩

/-- **The space of solutions of a regular family is a manifold.** For data as in
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsFamilySpace`, suppose that the
image of every solution `(p, u)` with ends `y_r` has its closure in the interior of `B`, and that,
for some `2 < q < ∞`, at every solution the linearized operator `D_{p,u}` on `W^{1,q}` is Fredholm
of index `m - dim P` and the extended operator is onto. Then the space of solutions, which is
Hausdorff as a subspace of `P × C(S, V)`, is a topological manifold modelled on `ℝᵐ`. -/
theorem nonempty_chartedSpace_floerPairOfPantsFamilySpace {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (hqt : q ≠ ∞)
    (hconf : ∀ p ∈ O, ∀ f ∈ ω.floerPairOfPantsSpace (K p) (J p) H B y,
      closure (range f) ⊆ interior B) {m : ℕ}
    (hreg : ∀ p ∈ O, ∀ w : ℝ × ℝ → V, (∃ E, w ∈ ω.floerPairsOfPants (K p) (J p) H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm ∧
      Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal
        cylindricalWeight q (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w p) ∧
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w).index +
          Module.finrank ℝ P = m) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin m))
      (ω.floerPairOfPantsFamilySpace K J H B O y)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun f ↦ ?_
  obtain ⟨hp, hf⟩ := mem_floerPairOfPantsFamilySpace.1 f.property
  obtain ⟨w, hfw, hw, hwy⟩ := mem_floerPairOfPantsSpace.1 hf
  obtain ⟨hFred, hsurj, hm⟩ := hreg _ hp w hw hwy
  exact exists_openPartialHomeomorph_floerPairOfPantsFamilySpace hO hKH hH hB hJt hJeq hL hnd hKs
    hKt hJ hq hqt f (hconf _ hp _ hf) hfw hFred hsurj hm

/-- **Charts at a regular solution of one datum of the family preserve the parameter.** Let the data
be as in `TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPairOfPantsFamilySpace`, and let
`f₀ = (p₀, w)` be a solution with ends `y_r` whose image has closure in the interior of `B`. Suppose
that `w` is a regular solution for the data at `p₀`: for some `2 < q < ∞` the linearized operator
`D_{p₀,w}` on `W^{1,q}` is Fredholm and onto, of index `n`. Then a neighbourhood of `f₀` in the
space of solutions of the family is homeomorphic to an open subset of `ℝⁿ × P`, by a homeomorphism
whose second component is the parameter. -/
theorem exists_openPartialHomeomorph_floerPairOfPantsFamilySpace_snd_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hqt : q ≠ ∞) (f₀ : ω.floerPairOfPantsFamilySpace K J H B O y)
    (hf₀ : closure (range f₀.val.2) ⊆ interior B) {w : ℝ × ℝ → V} (hfw : ∀ z, f₀.val.2 z = w z)
    (hFred : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J f₀.val.1 z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm)
    (hsurj : Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J f₀.val.1 z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x Complex.I) w))
    {n : ℕ} (hn : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J f₀.val.1 z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K f₀.val.1 (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = n) :
    ∃ e : OpenPartialHomeomorph (ω.floerPairOfPantsFamilySpace K J H B O y)
      (EuclideanSpace ℝ (Fin n) × P), f₀ ∈ e.source ∧ ∀ f ∈ e.source, (e f).2 = f.val.1 := by
  obtain ⟨Ψ, Φ, hΨ, hΨ0, hΨp, hΦ, hΦΨ, hr⟩ := exists_isEmbedding_and_hasStrictFDerivAt hO hKH hH hB
    hJt hJeq hL hnd hKs hKt hJ hq hqt f₀ hf₀ hfw
  rw [floerConformalExtendedOperator_def] at hΦ
  obtain ⟨e, he, hev⟩ := exists_openPartialHomeomorph_of_isEmbedding_levelSet_snd_eq hΦ hFred
    hFred.closedComplemented_ker hsurj hn hΨ hΨ0 hΦΨ hr
  exact ⟨e.transHomeomorph ((EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.prodCongr
    (Homeomorph.refl P)), he, fun f hf ↦ (hev f hf).trans (hΨp f)⟩

end TauCeti.SymplecticForm
