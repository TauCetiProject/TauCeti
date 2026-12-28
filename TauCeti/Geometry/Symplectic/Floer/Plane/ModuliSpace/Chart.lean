/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Compact
import TauCeti.Analysis.Sobolev.Conformal.WeakJet
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Plane.Truncation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation.CompactSupport
import TauCeti.Topology.ContinuousMap.Bounded.Perturbation
import TauCeti.Topology.Maps.IsOpenMap
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Charts of the moduli space of Floer planes

Let `K` be a Hamiltonian perturbation and `J` a family of almost complex structures on the plane
`ℂ`, which far out on the cylindrical end are given by a one-periodic Hamiltonian `H` on a
symplectic vector space `(V, ω)`. Let `B` be a compact set in which the one-periodic orbits of `H`
are nondegenerate, and let `w` be a Floer plane in the interior of `B` asymptotic to an orbit `x`.
Call `w` *regular* if for some `2 < p < ∞` its linearized operator `D_w : W^{1,p}(ℂ, V) → Lᵖ(ℂ, V)`,
for the cylindrical metric, is onto. This file shows that near a regular plane `w` with
`dim ker D_w = d` the space of Floer planes in `B` asymptotic to `x` is homeomorphic to an open
subset of `ℝ^d` (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPlaneSpace`). If all
planes are regular, with kernels of the same dimension `d`, and lie in the interior of `B`, this
Hausdorff second countable space is a topological manifold of dimension `d`
(`TauCeti.SymplecticForm.nonempty_chartedSpace_floerPlaneSpace`).

For `d = 1` such spaces enter the proof that the Piunikhin–Salamon–Schwarz map is a chain map and
that the unit is a cycle, by counting their ends. This file does not describe the ends.

* **The zero set.** For small `ξ ∈ W^{1,p}`, the map `w + ξ` is a Floer plane exactly when `ξ` is a
  zero of a section that is strictly differentiable at `0`, with derivative `D_w`
  (`TauCeti.SymplecticForm.IsFloerPlane.exists_hasStrictFDerivAt_eventually_eq_zero_iff`). The
  condition at the end needs no estimate for `ξ` there: a solution near `w` stays in `B`, so it is
  asymptotic to some orbit, which is close to `x` and hence is `x`.
* **A chart of the zero set.** By the implicit function theorem the small zeros form a set
  homeomorphic to an open subset of `ℝ^d`, whose small closed pieces about `0` are compact
  (`TauCeti.SymplecticForm.IsFloerPlane.eventually_isCompact_and_exists_isOpenEmbedding`).
* **Every nearby plane is a small zero.** A Floer plane near `w` in the compact-open topology is
  `w + ξ` with `ξ` small in `W^{1,p}`
  (`TauCeti.SymplecticForm.eventually_nhds_floerPlaneSpace_exists_eq_add_continuousValue`), since
  no energy is lost at the end.

The map `ξ ↦ w + ξ` is then a continuous injection of the zero set, open near `0` by compactness.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. **80** (1995), 251–292.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 3, on moduli spaces as zero sets of Fredholm sections.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open ConformalSobolev Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
  {B B₀ : Set V} {x : ℝ → V} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Increments in `W^{1,p}` of the plane with the same values are equal. -/
private theorem eq_of_continuousValue_eq (hp : 2 < p) (hpt : p ≠ ∞)
    {ξ ζ : ConformalSobolev.W1p V univ cylindricalWeight p}
    (h : continuousValue p hasBoundedGeometry_cylindricalWeight ξ =
      continuousValue p hasBoundedGeometry_cylindricalWeight ζ) : ξ = ζ := by
  have hρ := hasBoundedGeometry_cylindricalWeight
  have h0 := fst_ae_eq_continuousValue hρ hp hpt (ξ - ζ)
  simp only [map_sub, h, sub_self, FunLike.coe_zero, Pi.zero_apply] at h0
  have h1 := (areaMeasure_absolutelyContinuous (ρ := cylindricalWeight)).ae_le <|
    (isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ.isWeight (ξ - ζ))).ae_eq_zero hρ.isWeight
      (hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le h0)
  exact sub_eq_zero.1 <| Subtype.ext <| Lp.ext <|
    EventuallyEq.trans h1 (Lp.coeFn_zero _ _ _).symm

namespace IsFloerPlane

variable {w : ℝ × ℝ → V}

/-- **Maps near a Floer plane are Floer planes when they solve the equation weakly.** Let `w` be a
Floer plane asymptotic to `x` with values in a compact set `B₀` of which `B` is a neighbourhood. The
data are as in `TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`: they are
smooth and given by `H` and `J_e` beyond the height `T₀` of the end, `B` is compact, `ω` tames `J`
on `B`, and the one-periodic orbits of `H` in `B` are nondegenerate. Then for `2 < p < ∞` and small
`ξ ∈ W^{1,p}`, the map `w + ξ` is a Floer plane in `B` asymptotic to `x` exactly when it solves the
Floer equation almost everywhere, in the orthonormal frame of the cylindrical metric. The regularity
of `w + ξ` and its convergence to `x` at the end are consequences of the equation. -/
theorem eventually_add_continuousValue_iff_ae_floerConformal (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) (hw : ω.IsFloerPlane K J B₀ x w) :
    ∀ᶠ ξ : ConformalSobolev.W1p V univ cylindricalWeight p in 𝓝 0,
      ω.IsFloerPlane K J B x
          (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) ↔
        ∀ᵐ z ∂areaMeasure univ cylindricalWeight,
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
            (J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
              (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  have hwB := hw.mono (subset_of_mem_nhdsSet hB₀B)
  obtain ⟨ε, hε, hnear⟩ := hwB.exists_pos_forall_isFloerPlane_of_norm_sub_le hKH hH hB hJt hJeq hL
    hnd hKs hKt hJ
  have hcv := (continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight).continuous.tendsto'
    0 0 (map_zero _)
  filter_upwards [hcv.eventually (BoundedContinuousFunction.eventually_forall_add_mem hB₀ hw.mem
    hB₀B), hcv.eventually (Metric.closedBall_mem_nhds 0 hε)] with ξ hξB hξε
  constructor
  · intro h
    refine ω.ae_floerConformal_add_of_floerOperator_eq_zero hasBoundedGeometry_cylindricalWeight hp
      hpt (fun z _ ↦ hw.contDiff.differentiable one_ne_zero z)
      (fun z _ ↦ h.contDiff.differentiable one_ne_zero z)
      (fun z _ ↦ (ω.floerOperator_eq_zero_iff J _ _ _ z).2 (h.isComplexLinearMap z)) ?_
    have hξ1 : ContDiff ℝ 1 (continuousValue p hasBoundedGeometry_cylindricalWeight ξ) := by
      simpa using h.contDiff.sub hw.contDiff
    have hρ := hasBoundedGeometry_cylindricalWeight
    have hjet := (areaMeasure_absolutelyContinuous (ρ := cylindricalWeight)).ae_le <|
      (isWeakJet_iff.2 (hasWeakFDerivOn_of_mem_W1p hρ.isWeight ξ)).ae_eq_orthonormalJet hρ.isWeight
        hξ1.contDiffOn <| hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le
          (fst_ae_eq_continuousValue hρ hp hpt ξ)
    have hsub : (fun z ↦ w z + continuousValue p hρ ξ z) - w = continuousValue p hρ ξ := by
      ext z
      simp
    rw [hsub]
    exact hjet
  · intro h
    obtain ⟨hu, hF⟩ :=
      ω.contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
        hasBoundedGeometry_cylindricalWeight hp hpt (ℓ := ⊤) le_top hJ.contDiffOn
        (hKs.of_le (by simp)).contDiffOn (hKt.of_le (by simp)).contDiffOn hw.contDiff.contDiffOn h
    refine hnear _ ((contDiffOn_univ.1 hu).of_le (by exact_mod_cast le_top)) hξB
      (fun z ↦ (ω.floerOperator_eq_zero_iff J _ _ _ z).1 (hF z (mem_univ z))) fun z ↦ ?_
    rw [add_sub_cancel_left]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ z).trans (mem_closedBall_zero_iff.1 hξε)

/-- **The Floer section of uniformly bounded data on the plane.** Let the data `J`, `K_s`, `K_t` be
such that `J`, its derivative in `y` and that of the zeroth-order term in the orthonormal frame are
bounded, with derivatives Lipschitz in `y`, uniformly in `z`. Around a `C¹` solution `w` of the
Floer equation with bounded `ρ^(-1/2) ∂t w`, the conformal Floer section on `W^{1,p}` is strictly
differentiable at `0` with derivative `D_w`, and its zeros are the weak solutions `w + ξ`. -/
private theorem hasStrictFDerivAt_and_floerConformalSection_eq_zero_iff (hp : 2 < p) (hpt : p ≠ ∞)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} (hJ : ContDiff ℝ 2 (uncurry J))
    (hKs : ContDiff ℝ 3 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt)) {A : ℝ≥0}
    (hJA : ∀ z y, ‖J z y‖ ≤ A) (hJ'A : ∀ z y, ‖fderiv ℝ (J z) y‖ ≤ A)
    (hJ'L : ∀ z, LipschitzWith A (fderiv ℝ (J z)))
    (hGA : ∀ z y, ‖fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) y‖ ≤ A)
    (hGL : ∀ z, LipschitzWith A
      (fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z)))
    (hw : ContDiff ℝ 1 w) {C : ℝ}
    (hwC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ C)
    (hF : ∀ z, ω.floerOperator J Ks Kt w z = 0) :
    HasStrictFDerivAt (ω.floerConformalSection cylindricalWeight
        (continuousValue p hasBoundedGeometry_cylindricalWeight) J Ks Kt w)
      (ω.floerConformalW1pOperator univ cylindricalWeight p J Ks Kt w) 0 ∧
    ∀ ξ : ConformalSobolev.W1p V univ cylindricalWeight p,
      ω.floerConformalSection cylindricalWeight
          (continuousValue p hasBoundedGeometry_cylindricalWeight) J Ks Kt w ξ = 0 ↔
        ∀ᵐ z ∂areaMeasure univ cylindricalWeight,
          fderiv ℝ w z (1, 0) + √(cylindricalWeight z) •
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 -
              ω.hamiltonianVectorField (Ks z)
                (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) +
            J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
              (fderiv ℝ w z (0, 1) + √(cylindricalWeight z) •
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2 -
                ω.hamiltonianVectorField (Kt z)
                  (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)) = 0 := by
  have hKs2 := hKs.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hKt2 := hKt.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hJd (z : ℝ × ℝ) (y : V) : HasFDerivAt (J z) (fderiv ℝ (J z) y) y :=
    ((hJ.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero y).hasFDerivAt
  have hGd (z : ℝ × ℝ) (y : V) :
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z)
        (fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) y) y :=
    (ω.hasFDerivAt_floerConformalZerothOrder _ (((ω.contDiff_uncurry_floerZerothOrder hJ hKs
      hKt).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
        y).hasFDerivAt).differentiableAt.hasFDerivAt
  have hpos (z : ℝ × ℝ) : 0 < cylindricalWeight z :=
    isWeight_cylindricalWeight.pos z (mem_univ z)
  obtain ⟨hGc, hJ'c, hG'c⟩ := ω.continuous_fderiv_structure_and_floerConformalZerothOrder
    continuous_cylindricalWeight hpos (hJ.of_le one_le_two) hKs2 hKt2 hJd hGd
  have hwm := hw.continuous.aestronglyMeasurable (μ := areaMeasure univ cylindricalWeight)
  constructor
  · exact hasStrictFDerivAt_floerConformalSection_zero hasBoundedGeometry_cylindricalWeight hp hpt
      hJ.continuous.continuousOn hGc.continuousOn hJ'c.continuousOn hG'c.continuousOn hwm hwC hJA
      hJd hJ'A (LipschitzWith.uniformEquicontinuous _ A hJ'L) hGd hGA
      (LipschitzWith.uniformEquicontinuous _ A hGL)
      (fun z ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKs2 z _)
      (fun z ↦ ω.differentiable_hamiltonianVectorField_of_contDiff_uncurry hKt2 z _)
  · exact floerConformalSection_eq_zero_iff
      (fst_ae_eq_continuousValue hasBoundedGeometry_cylindricalWeight hp hpt)
      (ae_areaMeasure_mem MeasurableSet.univ) hJ.continuous.continuousOn hGc.continuousOn
      isWeight_cylindricalWeight.aemeasurable (.of_forall hpos) hwm hwC hJA
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'A z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hGA z)) (.of_forall hF)

/-- **Floer planes near a Floer plane are the zeros of a section.** Let `w` be a Floer plane
asymptotic to `x` with values in a compact set `B₀` of which `B` is a neighbourhood, for data as in
`TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction`, and let `2 < p < ∞`.
There is a map `S : W^{1,p}(ℂ, V) → Lᵖ(ℂ, V)` with `S 0 = 0`, strictly differentiable at `0` with
derivative the linearized operator `D_w`, such that for small `ξ` the map `w + ξ` is a Floer plane
in `B` asymptotic to `x` exactly when `S ξ = 0`. -/
theorem exists_hasStrictFDerivAt_eventually_eq_zero_iff (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) (hw : ω.IsFloerPlane K J B₀ x w) :
    ∃ S : ConformalSobolev.W1p V univ cylindricalWeight p →
        Lp V p (areaMeasure univ cylindricalWeight),
      S 0 = 0 ∧ HasStrictFDerivAt S (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w) 0 ∧
      ∀ᶠ ξ in 𝓝 0, S ξ = 0 ↔ ω.IsFloerPlane K J B x
        (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJet (t : ℝ) (x : V) (hx : x ∈ B) : ω.Tames (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJt (realChart positive.cylindricalEndLift (T₀, t)) x hx
  obtain ⟨E, hE⟩ := exists_forall_mem_floerPlanes hKH hH hB hJt hJeq hL hnd hKs hKt hJ
  obtain ⟨C₀, hC₀⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes hKH hH hB hJet
      hJeq hL hnd hKs hKt hJ (hE x w (hw.mono (subset_of_mem_nhdsSet hB₀B)))
  have hwd (z : ℝ × ℝ) : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ C₀ :=
    (ContinuousLinearMap.unit_le_opNorm ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z) (0, 1)
      (by simp)).trans (hC₀ z)
  -- Truncate the data outside a neighbourhood of `B₀`.
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', hdata, A, hJA, hJ'A, hJ'L, hGA, hGL⟩ :=
    ω.exists_planeData_eventually_nhdsSet_eq_and_bounds hKH hH
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Je := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
      (fun ζ hζ ↦ by simp only [hJeq ζ hζ]) (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
      (hJ.of_le (hle (n := 2))) hB₀
  have hdata' (z : ℝ × ℝ) := eventually_nhdsSet_iff_forall.1 hdata (w z) (hw.mem z)
  obtain ⟨hS, hSiff⟩ := hasStrictFDerivAt_and_floerConformalSection_eq_zero_iff (ω := ω) hp hpt hJ'
    hKs' hKt' hJA hJ'A hJ'L hGA hGL hw.contDiff hwd fun z ↦
      (ω.floerOperator_congr_data_of_eventuallyEq w ((hdata' z).self_of_nhds z).1
        ((hdata' z).mono fun y hy ↦ (hy z).2.1) ((hdata' z).mono fun y hy ↦ (hy z).2.2)).trans
          ((ω.floerOperator_eq_zero_iff J _ _ w z).2 (hw.isComplexLinearMap z))
  rw [ω.floerConformalW1pOperator_congr_data_of_eventuallyEq MeasurableSet.univ
    cylindricalWeight p fun z _ ↦ (hdata' z).mono fun y hy ↦ hy z] at hS
  refine ⟨_, floerConformalSection_zero .., hS, ?_⟩
  -- Near `B₀` the truncated data and the original ones give the same equation.
  have hcv := (continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight).continuous.tendsto'
    0 0 (map_zero _)
  filter_upwards [hw.eventually_add_continuousValue_iff_ae_floerConformal hp hpt hKH hH hB hJt hJeq
    hL hnd hKs hKt hJ hB₀ hB₀B, hcv.eventually (BoundedContinuousFunction.eventually_forall_add_mem
      hB₀ hw.mem hdata.eventually_nhdsSet)] with ξ hξ hξd
  rw [hξ, hSiff]
  refine eventually_congr (.of_forall fun z ↦ ?_)
  have hz : ∀ᶠ y in 𝓝 (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z), ∀ z,
      _ := hξd z
  rw [(hz.self_of_nhds z).1,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hz.mono fun y hy ↦ (hy z).2.1),
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hz.mono fun y hy ↦ (hy z).2.2),
    floerConformalZerothOrder_def, floerZerothOrder_def]
  exact (inv_sqrt_smul_floer_eq_zero_iff (isWeight_cylindricalWeight.pos z (mem_univ z))
    _ _ _ _ _ _ _).symm

/-- **The increments of the Floer planes near a regular plane.** Let `w` be as in
`TauCeti.SymplecticForm.IsFloerPlane.exists_hasStrictFDerivAt_eventually_eq_zero_iff`, with a
linearized operator `D_w` on `W^{1,p}(ℂ, V)` which is onto with a kernel of finite dimension `d`.
For small `r > 0`, the set of the `ξ ∈ W^{1,p}` of norm at most `r` for which `w + ξ` is a Floer
plane in `B` asymptotic to `x` is compact, and the set of those of norm less than `r` is
homeomorphic to an open subset of `ℝ^d`. -/
theorem eventually_isCompact_and_exists_isOpenEmbedding (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) (hw : ω.IsFloerPlane K J B₀ x w)
    (hs : Surjective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w))
    [FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).ker] {d : ℕ}
    (hd : Module.finrank ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).ker = d) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCompact {ξ : ConformalSobolev.W1p V univ cylindricalWeight p | ‖ξ‖ ≤ r ∧
        ω.IsFloerPlane K J B x
          fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z} ∧
      ∃ e : {ξ : ConformalSobolev.W1p V univ cylindricalWeight p | ‖ξ‖ < r ∧
        ω.IsFloerPlane K J B x
          fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z} →
            EuclideanSpace ℝ (Fin d), IsOpenEmbedding e := by
  obtain ⟨S, hS0, hS, hSiff⟩ := hw.exists_hasStrictFDerivAt_eventually_eq_zero_iff hp hpt hKH hH hB
    hJt hJeq hL hnd hKs hKt hJ hB₀ hB₀B
  have hlevel := hS.eventually_isCompact_and_exists_isOpenEmbedding_levelSet hs
    (.of_surjective hs) hd
  obtain ⟨ε, hε, hεS⟩ := Metric.eventually_nhds_iff.1 hSiff
  filter_upwards [hlevel, Ioo_mem_nhdsGT hε] with r ⟨hr, e, he⟩ hrε
  have hiff (ξ : ConformalSobolev.W1p V univ cylindricalWeight p) (hξ : ‖ξ‖ ≤ r) : S ξ = S 0 ↔
      ω.IsFloerPlane K J B x
        fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z := by
    rw [hS0, hεS (by simpa using hξ.trans_lt hrε.2)]
  constructor
  · convert hr using 1
    ext ξ
    simpa using fun hξ ↦ (hiff ξ hξ).symm
  · have heq : {ξ : ConformalSobolev.W1p V univ cylindricalWeight p | ‖ξ‖ < r ∧
        ω.IsFloerPlane K J B x
          fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z} =
          Metric.ball 0 r ∩ {ξ | S ξ = S 0} := by
      ext ξ
      simpa using fun hξ ↦ (hiff ξ (le_of_lt hξ)).symm
    exact ⟨_, ((EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.isOpenEmbedding.comp he).comp
      (Homeomorph.setCongr heq).isOpenEmbedding⟩

end IsFloerPlane

/-- **Floer planes near a Floer plane are close to it in `W^{1,p}`.** For data as in
`TauCeti.SymplecticForm.exists_isFloerPlane_and_tendsto_hamiltonianAction` and `2 < p < ∞`, the
Floer planes in `B` asymptotic to `x` that are close enough to `w` in the compact-open topology are
of the form `w + ξ` with `ξ ∈ W^{1,p}(ℂ, V)` of norm at most `r`. So the compact-open topology of
the moduli space is that of `W^{1,p}` near each point, although it does not see the end of the
plane. -/
theorem eventually_nhds_floerPlaneSpace_exists_eq_add_continuousValue (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (w : ω.floerPlaneSpace K J B x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ u : ω.floerPlaneSpace K J B x in 𝓝 w,
      ∃ ξ : ConformalSobolev.W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r ∧
        ∀ z, u.val z = w.val z +
          continuousValue p hasBoundedGeometry_cylindricalWeight ξ z := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJet (t : ℝ) (x : V) (hx : x ∈ B) : ω.Tames (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJt (realChart positive.cylindricalEndLift (T₀, t)) x hx
  have hmem (u : ω.floerPlaneSpace K J B x) : ω.IsFloerPlane K J B x u.val :=
    mem_floerPlaneSpace.1 u.property
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes hKH hH hB hJt hJeq hL hnd hKs hKt hJ
  have hconv : TendstoLocallyUniformly (fun u : ω.floerPlaneSpace K J B x ↦ ⇑u.val) w.val (𝓝 w) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (continuous_subtypeVal.tendsto w)
  have hdconv := IsFloerPlane.tendstoLocallyUniformly_fderiv hKH hH hB hJt hJeq hKs hKt hJ hmem
    (hmem w).contDiff fun z ↦ hconv.tendsto_at z
  have hsob := eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes hKH hH hB
    hJet hJeq hL hnd hKs hKt hJ (hE x _ (hmem w)) (fun u ↦ hE x _ (hmem u)) hconv hdconv p hpt
  have hsm (u : ω.floerPlaneSpace K J B x) : ContDiff ℝ 2 u.val :=
    ((hmem u).contDiff_of_contDiff (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ).of_le
      (hle (n := 2))
  filter_upwards [hsob.1, hsob.2.eventually_le_const (ENNReal.ofReal_pos.2 hr)] with u hu hur
  refine ⟨⟨hu.toLp _, toLp_orthonormalJet_mem_W1p hpt ((hsm u).sub (hsm w)) hu⟩, ?_, fun z ↦ ?_⟩
  · rw [← Submodule.norm_coe, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hr.le hur
  · rw [eqOn_continuousValue_of_ae_eq hasBoundedGeometry_cylindricalWeight hp hpt
      ((hsm u).continuous.sub (hsm w).continuous).continuousOn ?_ (mem_univ z), Pi.sub_apply,
      add_sub_cancel]
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz, orthonormalJet_apply]

/-- **The moduli space of Floer planes is locally Euclidean at a regular plane.** Let `K` be a
smooth Hamiltonian perturbation on the plane which is `H(t) dt` beyond the height `T₀` of the end,
for a one-periodic Hamiltonian `H` with a globally Lipschitz suspended vector field, and `J(z, x)` a
smooth family of almost complex structures which beyond `T₀`, read in the end lift, is `J_e(t, x)`.
Let `B` be a compact set on which `ω` tames `J` and in which all one-periodic orbits of `H` are
nondegenerate. Let `w` be a Floer plane in `B` asymptotic to `x`, with values in a compact set `B₀`
of which `B` is a neighbourhood, and suppose that, for some `2 < p < ∞`, its linearized operator on
`W^{1,p}(ℂ, V)` is onto with a kernel of finite dimension `d`. Then a neighbourhood of `w` in the
space `TauCeti.SymplecticForm.floerPlaneSpace` is homeomorphic to an open subset of `ℝ^d`. -/
theorem exists_openPartialHomeomorph_floerPlaneSpace (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀) (w : ω.floerPlaneSpace K J B x)
    (hw : ∀ z, w.val z ∈ B₀)
    (hs : Surjective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w.val))
    [FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w.val).ker]
    {d : ℕ} (hd : Module.finrank ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w.val).ker =
      d) :
    ∃ φ : OpenPartialHomeomorph (ω.floerPlaneSpace K J B x) (EuclideanSpace ℝ (Fin d)),
      w ∈ φ.source := by
  have hwB : ω.IsFloerPlane K J B x w.val := mem_floerPlaneSpace.1 w.property
  have hcv : Continuous fun ξ : ConformalSobolev.W1p V univ cylindricalWeight p ↦
      (continuousValue p hasBoundedGeometry_cylindricalWeight ξ).toContinuousMap :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue p hasBoundedGeometry_cylindricalWeight).continuous.comp
        continuous_fst).eval continuous_snd)
  -- For small `r`, the planes `w + ξ` with `‖ξ‖ < r` have a chart, and those with `‖ξ‖ ≤ ρ`, for
  -- `ρ < r`, are a compact set that contains all planes near `w`.
  have hzero := IsFloerPlane.eventually_isCompact_and_exists_isOpenEmbedding hp hpt hKH hH hB hJt
    hJeq hL hnd hKs hKt hJ hB₀ hB₀B { hwB with mem := hw } hs hd
  obtain ⟨r, ⟨-, e, he⟩, hr⟩ := (hzero.and self_mem_nhdsWithin).exists
  obtain ⟨ρ, ⟨hρc, -⟩, hρ, hρr⟩ := (hzero.and (Ioo_mem_nhdsGT hr)).exists
  set X : Set (ConformalSobolev.W1p V univ cylindricalWeight p) := {ξ | ‖ξ‖ < r ∧
    ω.IsFloerPlane K J B x
      fun z ↦ w.val z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z}
  let G (ξ : X) : ω.floerPlaneSpace K J B x :=
    ⟨w.val + (continuousValue p hasBoundedGeometry_cylindricalWeight ξ.val).toContinuousMap,
      mem_floerPlaneSpace.2 ξ.property.2⟩
  have hG : Continuous G :=
    (continuous_const.add (hcv.comp continuous_subtypeVal)).subtype_mk _
  have hGinj : Injective G := fun ξ ζ h ↦ Subtype.ext <|
    eq_of_continuousValue_eq hp hpt <| DFunLike.ext _ _
      fun z ↦ add_left_cancel (congrArg (fun u : ω.floerPlaneSpace K J B x ↦ u.val z) h)
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1
    (eventually_nhds_floerPlaneSpace_exists_eq_add_continuousValue hp hpt hKH hH hB hJt hJeq hL hnd
      hKs hKt hJ w hρ)
  have hi : IsOpenEmbedding (Subtype.val : G ⁻¹' O → X) :=
    (hOo.preimage hG).isOpenEmbedding_subtypeVal
  have hF : IsOpenEmbedding (G ∘ (Subtype.val : G ⁻¹' O → X)) := by
    refine hG.isOpenEmbedding_comp_of_isCompact_image_mem_nhds hGinj hi fun ξ ↦
      ⟨Subtype.val ⁻¹' {ξ | ‖ξ‖ ≤ ρ}, ?_, ?_⟩
    · refine IsInducing.subtypeVal.isCompact_iff.2 ?_
      convert hρc using 1
      rw [Subtype.image_preimage_coe]
      exact ext fun ξ ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans_lt hρr, h.2⟩, h.1⟩⟩
    · filter_upwards [hOo.mem_nhds ξ.property] with u hu
      obtain ⟨ζ, hζ, hu'⟩ := hO u hu
      exact ⟨⟨ζ, hζ.trans_lt hρr, funext hu' ▸ mem_floerPlaneSpace.1 u.property⟩, hζ,
        Subtype.ext (ContinuousMap.ext fun z ↦ (hu' z).symm)⟩
  have hX0 : (0 : ConformalSobolev.W1p V univ cylindricalWeight p) ∈ X := by
    simpa [X] using ⟨hr, hwB⟩
  have hG0 : G ⟨0, hX0⟩ = w := Subtype.ext (ContinuousMap.ext fun z ↦ by simp [G])
  have h0 : (⟨0, hX0⟩ : X) ∈ G ⁻¹' O := by rwa [mem_preimage, hG0]
  have : Nonempty (G ⁻¹' O) := ⟨⟨_, h0⟩⟩
  exact ⟨((he.comp hi).toOpenPartialHomeomorph _).liftOpenEmbedding hF, ⟨_, h0⟩,
    ((he.comp hi).toOpenPartialHomeomorph_source _).ge (mem_univ _), hG0⟩

/-- **A regular moduli space of Floer planes is a manifold.** Let the data and the compact set `B`
be as in `TauCeti.SymplecticForm.exists_openPartialHomeomorph_floerPlaneSpace`. Suppose that each
Floer plane in `B` asymptotic to `x` has values in a compact set of which `B` is a neighbourhood,
and that, for some `2 < p < ∞` and `d`, their linearized operators on `W^{1,p}(ℂ, V)` are onto with
kernels of the same finite dimension `d`. Then the space `TauCeti.SymplecticForm.floerPlaneSpace` of
these planes, which is Hausdorff and second countable as a subspace of `C(ℝ × ℝ, V)`, is a
topological manifold modelled on `ℝ^d`. -/
theorem nonempty_chartedSpace_floerPlaneSpace (hp : 2 < p) (hpt : p ≠ ∞)
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hconf : ∀ w, ω.IsFloerPlane K J B x w → ∃ B₀, IsCompact B₀ ∧ B ∈ 𝓝ˢ B₀ ∧ ∀ z, w z ∈ B₀) {d : ℕ}
    (hreg : ∀ w, ω.IsFloerPlane K J B x w →
      Surjective (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w) ∧
      FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).ker ∧
      Module.finrank ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) w).ker = d) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (ω.floerPlaneSpace K J B x)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun w ↦ ?_
  have hw := mem_floerPlaneSpace.1 w.property
  obtain ⟨B₀, hB₀, hB₀B, hwB₀⟩ := hconf _ hw
  obtain ⟨hs, hfin, hd⟩ := hreg _ hw
  exact exists_openPartialHomeomorph_floerPlaneSpace hp hpt hKH hH hB hJt hJeq hL hnd hKs hKt hJ hB₀
    hB₀B w hwB₀ hs hd

end TauCeti.SymplecticForm
