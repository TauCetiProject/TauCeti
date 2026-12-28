/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet
import TauCeti.Topology.OpenPartialHomeomorph.CompactImage

/-!
# Regular moduli spaces of continuation cylinders are manifolds

Let `(V, ω)` be a symplectic vector space, let `H_{(s, t)}` be a homotopy from the Hamiltonian `H₋`
to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical near the ends, let `B`
be a compact set on which `ω` tames `J`, and let `x₋` and `x₊` be nondegenerate one-periodic orbits
of `H₋` and `H₊`. A Floer cylinder `w` from `x₋` to `x₊` is *regular* if, for some `2 < q < ∞`, its
linearized operator `D_w : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` is Fredholm and onto. This file
shows that near a regular cylinder `w` in the interior of `B` the moduli space of the Floer
cylinders in `B` from `x₋` to `x₊` is homeomorphic to an open subset of `ℝ^d`, where `d` is the
index of `D_w` (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingCylinderSpace`). If
all cylinders from `x₋` to `x₊` are regular of index `d` and stay in the interior of `B`, the moduli
space, which is Hausdorff and second countable, is a topological manifold of dimension `d`
(`TauCeti.SymplecticForm.nonempty_chartedSpace_connectingCylinderSpace`).

The case `d = 0` concerns the cylinders counted by the continuation map of Floer homology, and the
case `d = 1` the spaces whose ends show that this map commutes with the differentials. This file
does not describe the ends of the one-dimensional spaces.

The data are not invariant under translations in `s`, so, in contrast to connecting trajectories, no
slice of a group action is needed.

* **The zero set.** For small `ξ ∈ W^{1,q}`, the map `w + ξ` is a Floer cylinder from `x₋` to `x₊`
  exactly when `ξ` is a zero of a section that is strictly differentiable at `0`, with derivative
  `D_w` (`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem`). By the
  implicit function theorem the small zeros are an open subset of `ℝ^d`.
* **Every nearby cylinder is a small zero.** A Floer cylinder from `x₋` to `x₊` near `w` in the
  compact-open topology is uniformly close to `w`, and therefore of the form `w + ξ` with `ξ` small
  in `W^{1,q}`
  (`TauCeti.SymplecticForm.exists_pos_forall_exists_eq_add_continuousValue_of_mem`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the spaces of solutions of the equation with `s`-dependent data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the moduli spaces of continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Truncation of cylindrical Floer data near a compact set.** Smooth data `(J, 0, H)` of period
one in `t` and cylindrical near the ends agree near a compact set `B₀` with data `(J', 0, H')` for
which `J'`, the zeroth-order term of the Floer operator and their derivatives are bounded, and the
derivatives Lipschitz, uniformly on the cylinder. -/
private theorem exists_floerData_eventually_eq_and_bounds
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB₀ : IsCompact B₀) :
    ∃ (J' : ℝ × ℝ → V → V →L[ℝ] V) (H' : ℝ × ℝ → V → ℝ), ContDiff ℝ 2 (uncurry J') ∧
      ContDiff ℝ 3 (uncurry H') ∧
      (∀ᶠ y in 𝓝ˢ B₀, ∀ z, J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        H' z =ᶠ[𝓝 y] H z) ∧
      ∃ A : ℝ≥0, (∀ z y, ‖J' z y‖ ≤ A) ∧ (∀ z y, ‖fderiv ℝ (J' z) y‖ ≤ A) ∧
        (∀ z, LipschitzWith A (fderiv ℝ (J' z))) ∧
        (∀ z y, ‖fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y‖ ≤ A) ∧
        ∀ z, LipschitzWith A (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z)) := by
  obtain ⟨χ, hχ, hχ1, A, hbd⟩ := ω.exists_cutoff_eventually_nhdsSet_eq_one_and_floerData_bounds
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ ↦ 0)
    (hJ.of_le (by simp)) contDiff_const (hH.of_le (by simp)) (isCompact_Icc.prod isCompact_Icc)
    (fun z ↦ (hcyl.exists_mem_Icc_prod_Icc_eq hJper (fun _ _ ↦ rfl) hHper z).imp
      fun z' h ↦ ⟨h.1, by simp only [h.2.1], h.2.2⟩) hB₀
  simp only [mul_zero] at hbd
  have hχs {n : ℕ∞} : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ χ p.2 :=
    (hχ.of_le (mod_cast le_top)).comp contDiff_snd
  exact ⟨fun z y ↦ χ y • (J z y).toLinearMap.toContinuousLinearMap, fun z y ↦ χ y * H z y,
    (hχs (n := 2)).smul (hJ.of_le (by simp)), (hχs (n := 3)).mul (hH.of_le (by simp)),
    hχ1.eventually_nhdsSet.mono fun y hy z ↦
      ⟨hy.mono fun y hy ↦ by simp [hy], hy.mono fun y hy ↦ by simp [hy]⟩, A, hbd⟩

section Zeros

variable (hq : 2 < q) (hqt : q ≠ ∞)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hq hqt hcyl hH hHper hJ hJper hB hJt hxm hxp

/-- **Continuation cylinders near a cylinder are the zeros of a section.** Let `H` be a smooth
homotopy and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical
near the ends, with `J` tamed by `ω` on the compact set `B`. Let `w` be a Floer cylinder from the
orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`, with values in a compact set `B₀` of which `B` is a
neighbourhood, and let `2 < q < ∞`. There is a map
`S : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` with `S 0 = 0`, strictly differentiable at `0` with
derivative the linearized operator `D_w`, such that, for small `ξ`, the map `w + ξ` is a Floer
cylinder in `B` from `x₋` to `x₊` exactly when `S ξ = 0`. -/
theorem exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem (hB₀ : IsCompact B₀)
    (hB₀B : B ∈ 𝓝ˢ B₀) (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hwB₀ : ∀ z, w z ∈ B₀) :
    ∃ S : CylinderSobolev.W1p V q → Lp V q stripMeasure, S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerSobolevOperator q
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w) 0 ∧
      ∀ᶠ ξ in 𝓝 0, S ξ = 0 ↔ (fun z ↦ w z + continuousValue q ξ z) ∈
        ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp := by
  obtain ⟨⟨E, hwE⟩, -, -⟩ := mem_connectingCylinderSet.1 hw
  -- Truncate the data outside a neighbourhood of `B₀`.
  obtain ⟨J', H', hJ', hH', hev, A, hJC, hJ'K, hJ'L, hG'K, hG'L⟩ :=
    exists_floerData_eventually_eq_and_bounds (ω := ω) hcyl hH hHper hJ hJper hB₀
  have hJd (z : ℝ × ℝ) (y : V) : HasFDerivAt (J' z) (fderiv ℝ (J' z) y) y :=
    ((hJ'.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero y).hasFDerivAt
  have hGd (z : ℝ × ℝ) (y : V) : HasFDerivAt (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z)
      (fderiv ℝ (ω.floerZerothOrder J' (fun _ _ ↦ 0) H' z) y) y :=
    (((ω.contDiff_uncurry_floerZerothOrder (n := 2) hJ' contDiff_const hH').comp
      (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero y).hasFDerivAt
  obtain ⟨⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ :=
    ω.continuous_uncurry_floerData_and_differentiableAt_hamiltonianVectorField_of_contDiff
      (ℓ := 1) le_rfl (hJ'.of_le one_le_two) contDiff_const (hH'.of_le (by norm_num)) hJd hGd
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  have hwM (z : ℝ × ℝ) : ‖fderiv ℝ w z (0, 1)‖ ≤ M :=
    (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM w hwE z)
  have hwm := (contDiff_of_mem_floerCylinderSet (n := 1) hwE).continuous.aestronglyMeasurable
    (μ := stripMeasure)
  have hww (z : ℝ × ℝ) := hev.self_of_nhdsSet _ (hwB₀ z) z
  refine ⟨ω.floerSection (continuousValue q) J' (fun _ _ ↦ 0) H' w, floerSection_zero .., ?_, ?_⟩
  · have hcoeff : ω.floerJetCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) H w = ω.floerJetCoeff J' (fun _ _ ↦ 0) H' w := funext fun z ↦
      ω.floerJetCoeff_congr_data_of_eventuallyEq w (hww z).1.symm .rfl (hww z).2.symm
    rw [floerSobolevOperator_def, hcoeff, ← floerSobolevOperator_def]
    exact hasStrictFDerivAt_floerSection_zero hq hqt hJc hGc hJ'c hG'c hwm hwM hJC hJd hJ'K
      (LipschitzWith.uniformEquicontinuous _ A hJ'L) hGd hG'K
      (LipschitzWith.uniformEquicontinuous _ A hG'L) (fun z ↦ (hX z _).1) fun z ↦ (hX z _).2
  filter_upwards [eventually_forall_add_continuousValue_mem hB₀ hwB₀ hB₀B,
    eventually_forall_add_continuousValue_mem hB₀ hwB₀ hev] with ξ hξB hξ
  rw [floerSection_eq_zero_iff (fst_ae_eq_continuousValue hq hqt) hJc hGc hwm hwM hJC
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z))
    (.of_forall fun z ↦ (ω.floerOperator_congr_data_of_eventuallyEq w (hww z).1.eq_of_nhds .rfl
      (hww z).2).trans ((ω.floerOperator_eq_zero_iff J _ H w z).2
        (isComplexLinearMap_of_mem_floerCylinderSet hwE z))) ξ,
    add_continuousValue_mem_connectingCylinderSet_iff_ae_floer hcyl hH hJ hJper hB hJt hHper hxm hxp
      hq hqt hw hξB]
  refine eventually_congr (.of_forall fun z ↦ ?_)
  rw [ω.hamiltonianVectorField_congr_of_eventuallyEq (hξ z z).2, (hξ z z).1.eq_of_nhds]
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

end Zeros

/-- **The chart of the moduli space from the parameters.** The topological part of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingCylinderSpace`: if the `ξ` for which
`w + ξ` is a cylinder have a chart at `0`, and all cylinders uniformly near `w` have small
parameters `ξ`, the moduli space has a chart at `w` with values in the same space. -/
private theorem exists_openPartialHomeomorph_of_parameters {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] (hq : 2 < q) (hqt : q ≠ ∞) {Ks Kt : ℝ × ℝ → V → ℝ}
    (w : ω.connectingCylinderSpace J Ks Kt B xm xp)
    (φ : OpenPartialHomeomorph {ξ : CylinderSobolev.W1p V q | (fun z ↦ w.val z +
      continuousValue q ξ z) ∈ ω.connectingCylinderSet J Ks Kt B xm xp} E)
    (h0 : (fun z ↦ w.val z + continuousValue q (0 : CylinderSobolev.W1p V q) z) ∈
      ω.connectingCylinderSet J Ks Kt B xm xp) (hφ : ⟨0, h0⟩ ∈ φ.source)
    (hnear : ∀ ρ > 0, ∃ η > 0, ∀ v ∈ ω.connectingCylinderSet J Ks Kt B xm xp,
      (∀ z, ‖v z - w.val z‖ ≤ η) → ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ ρ ∧
        ∀ z, v z = w.val z + continuousValue q ξ z)
    (hunif : ∀ u : ω.connectingCylinderSpace J Ks Kt B xm xp, ∀ ε > 0,
      ∀ᶠ v in 𝓝 u, ∀ z, ‖v.val z - u.val z‖ ≤ ε) :
    ∃ ψ : OpenPartialHomeomorph (ω.connectingCylinderSpace J Ks Kt B xm xp) E, w ∈ ψ.source := by
  -- The parameters inject continuously into the moduli space.
  let X : Set (CylinderSobolev.W1p V q) := {ξ | (fun z ↦ w.val z + continuousValue q ξ z) ∈
    ω.connectingCylinderSet J Ks Kt B xm xp}
  let G (ξ : X) : ω.connectingCylinderSpace J Ks Kt B xm xp :=
    ⟨w.val + (continuousValue q ξ.val).toContinuousMap, mem_connectingCylinderSpace.2 ξ.property⟩
  have hGz (ξ : X) (z : ℝ × ℝ) : (G ξ).val z = w.val z + continuousValue q ξ.val z := rfl
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue q).continuous.comp continuous_subtypeVal.fst').eval continuous_snd)
  have hGi : Injective G := fun ξ ζ h ↦ Subtype.ext <| continuousValue_injective hq hqt <|
    DFunLike.ext _ _ fun z ↦ by simpa [hGz] using congrArg (fun v ↦ v.val z) h
  have hG0 : G ⟨0, h0⟩ = w := Subtype.ext (ContinuousMap.ext fun z ↦ by simp [hGz])
  refine hG0 ▸ φ.exists_mem_source_of_continuous_of_eventually_image_mem_nhds hG univ_mem
    hGi.injOn (fun C hC ↦ ?_) hφ
  -- The cylinders near `w + ξ`, for small `ξ`, are near `w`, so they are `w + ζ` with `ζ ∈ C`.
  obtain ⟨ρ, hρ, hρC⟩ := Metric.mem_nhds_iff.1 hC
  obtain ⟨η, hη, hnear⟩ := hnear _ (half_pos hρ)
  have hev : ∀ᶠ ξ : X in 𝓝 ⟨0, h0⟩, ‖continuousValue q ξ.val‖ < η / 2 :=
    ((continuousValue q).continuous.comp continuous_subtypeVal).norm.continuousAt.eventually_lt
      continuousAt_const (by simpa using half_pos hη)
  filter_upwards [hev] with ξ hξ
  filter_upwards [hunif (G ξ) _ (half_pos hη)] with v hv
  have hvs := mem_connectingCylinderSpace.1 v.property
  obtain ⟨ζ, hζ, hvζ⟩ := hnear v.val hvs fun z ↦ by
    have h := norm_sub_le_norm_sub_add_norm_sub (v.val z) ((G ξ).val z) (w.val z)
    rw [show (G ξ).val z - w.val z = continuousValue q ξ.val z by
      rw [hGz, add_sub_cancel_left]] at h
    linarith [hv z, (continuousValue q ξ.val).norm_coe_le_norm z]
  exact ⟨⟨ζ, by rwa [funext hvζ] at hvs⟩,
    hρC (by simpa [Subtype.dist_eq] using hζ.trans_lt (half_lt_self hρ)),
    Subtype.ext (ContinuousMap.ext fun z ↦ (hvζ z).symm)⟩

variable (hq : 2 < q) (hqt : q ≠ ∞)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hq hqt hcyl hH hHper hJ hJper hB hJt hLm hLp hxm hxp

/-- **Continuation cylinders near a cylinder are small perturbations of it.** Let `H` be a smooth
homotopy and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical
near the ends, with `J` tamed by `ω` on the compact set `B`, and let the suspended vector fields of
`H₋` and `H₊` be globally Lipschitz. Let `w` be a Floer cylinder in `B` from the nondegenerate orbit
`x₋` of `H₋` to the nondegenerate orbit `x₊` of `H₊`, whose linearized operator on
`W^{1,q}(ℝ × S¹, V)`, for some `2 < q < ∞`, has closed range and a finite-dimensional kernel. For
every `ρ > 0`, a Floer cylinder in `B` from `x₋` to `x₊` that is uniformly close enough to `w` is of
the form `w + ξ` with `ξ ∈ W^{1,q}` of norm at most `ρ`. -/
theorem exists_pos_forall_exists_eq_add_continuousValue_of_mem
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w).range :
        Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w).ker]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp, (∀ z, ‖v z - w z‖ ≤ η) →
      ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ ρ ∧ ∀ z, v z = w z + continuousValue q ξ z := by
  obtain ⟨⟨E, hwE⟩, hwm, hwp⟩ := mem_connectingCylinderSet.1 hw
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hH
  have hfloer {v : ℝ × ℝ → V} {E' : ℝ} (hv : v ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E')
      (z : ℝ × ℝ) := (ω.floerOperator_eq_zero_iff J _ H v z).2
    (isComplexLinearMap_of_mem_floerCylinderSet hv z)
  have hcoeff := memLp_floerJetCoeff_of_cylindrical ω
    (isCylindricalNearEnds_of_contDiff hcyl (hJ.of_le (by simp)) contDiff_const
      (hH.of_le (by simp)) w) (contDiff_of_mem_floerCylinderSet hwE) (hHm.of_le (by simp))
    (hJm.of_le (by simp)) hwm.tendstoUniformlyOn
    (tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt hwE hxm hwm) (hHp.of_le (by simp)) (hJp.of_le (by simp))
    hwp.tendstoUniformlyOn
    (tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt hwE hxp hwp)
  obtain ⟨δ, hδ, C, hC, hnear⟩ := exists_pos_forall_norm_le_mul_of_ae_eq_jet_sub
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (hJ.of_le (by simp)) contDiff_const
    (hH.of_le (by simp)) (isCompact_Icc.prod isCompact_Icc)
    (fun z ↦ (hcyl.exists_mem_Icc_prod_Icc_eq hJper (fun _ _ ↦ rfl) hHper z).imp
      fun z' h ↦ ⟨h.1, by simp only [h.2.1], h.2.2⟩) hB (contDiff_of_mem_floerCylinderSet hwE)
    (mem_of_mem_floerCylinderSet hwE)
    (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM w hwE z))
    (hfloer hwE) hcoeff hq hqt (periodic_of_mem_floerCylinderSet hwE) hcl
  refine ⟨min δ (ρ / (C + 1)), lt_min hδ (by positivity), fun v hv hvw ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_ae_eq_jet_sub_of_mem hcyl hH hHper hJ hJper hB hJt hLm hLp hxm hndm hxp
    hndp hqt hw hv
  obtain ⟨⟨E', hvE⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  refine ⟨ξ, (hnear v (contDiff_of_mem_floerCylinderSet hvE) (periodic_of_mem_floerCylinderSet hvE)
    (hfloer hvE) _ (min_le_left _ _) hvw ξ hξ).trans ?_, fun z ↦ ?_⟩
  · calc C * min δ (ρ / (C + 1)) ≤ (C + 1) * (ρ / (C + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = ρ := by field_simp
  · rw [coe_continuousValue_eq_of_ae_eq_jet hq hqt
      ((contDiff_of_mem_floerCylinderSet (n := 1) hvE).continuous.sub
        (contDiff_of_mem_floerCylinderSet (n := 1) hwE).continuous)
      (fun s t ↦ congrArg₂ (· - ·) (periodic_of_mem_floerCylinderSet hvE s t)
        (periodic_of_mem_floerCylinderSet hwE s t)) ξ hξ]
    simp

variable
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
include hndm hndp

/-- **The moduli space of continuation cylinders is locally Euclidean at a regular cylinder.** Let
`H` be a smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t`
and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`. Let the suspended
vector fields of `H₋` and `H₊` be globally Lipschitz, let the one-periodic orbits of `H₋` and `H₊`
in `B` be nondegenerate, and let `x₋` and `x₊` be orbits of `H₋` and `H₊`. Let `w` be a Floer
cylinder in `B` from `x₋` to `x₊`, with values in a compact set `B₀` of which `B` is a
neighbourhood, and suppose that, for some `2 < q < ∞`, its linearized operator `D_w` on
`W^{1,q}(ℝ × S¹, V)` is Fredholm of index `d` and onto. Then a neighbourhood of `w` in
`TauCeti.SymplecticForm.connectingCylinderSpace` is homeomorphic to an open subset of `ℝ^d`. -/
theorem exists_openPartialHomeomorph_connectingCylinderSpace (hB₀ : IsCompact B₀)
    (hB₀B : B ∈ 𝓝ˢ B₀) (w : ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp)
    (hwB₀ : ∀ z, w.val z ∈ B₀) {d : ℕ}
    (hF : (ω.floerSobolevOperator q (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) H w.val).IsFredholm)
    (hs : Surjective (ω.floerSobolevOperator q
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w.val))
    (hd : (ω.floerSobolevOperator q (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) H w.val).index = d) :
    ∃ φ : OpenPartialHomeomorph (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp)
      (EuclideanSpace ℝ (Fin d)), w ∈ φ.source := by
  have hw := mem_connectingCylinderSpace.1 w.property
  obtain ⟨S, hS0, hS, hSiff⟩ := exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem hq hqt hcyl
    hH hHper hJ hJper hB hJt hxm hxp hB₀ hB₀B hw hwB₀
  have hfin := hF.finite_ker
  obtain ⟨⟨E, hwE⟩, hwm, hwp⟩ := mem_connectingCylinderSet.1 hw
  have hndm₀ := hndm xm (periodic_of_tendsto_of_mem_floerCylinderSet hwE hwm.tendsto_at) hxm
    fun t ↦ hB.isClosed.mem_of_tendsto (hwm.tendsto_at t)
      (.of_forall fun s ↦ mem_of_mem_floerCylinderSet hwE (s, t))
  have hndp₀ := hndp xp (periodic_of_tendsto_of_mem_floerCylinderSet hwE hwp.tendsto_at) hxp
    fun t ↦ hB.isClosed.mem_of_tendsto (hwp.tendsto_at t)
      (.of_forall fun s ↦ mem_of_mem_floerCylinderSet hwE (s, t))
  -- The set of the `ξ` for which `w + ξ` is a cylinder has a chart at `0`.
  have h0 : (0 : CylinderSobolev.W1p V q) ∈ {ξ | (fun z ↦ w.val z + continuousValue q ξ z) ∈
      ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp} := by simpa using hw
  obtain ⟨φ, hφ⟩ := OpenPartialHomeomorph.exists_mem_source_of_eventually_mem_iff
    (t := {ξ | S ξ = 0}) (hSiff.mono fun ξ h ↦ h.symm) h0 hS0
    (levelSetChartModel hS (LinearMap.range_eq_top.2 hs) hF.closedComplemented_ker hfin
      ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hs).2 hd) hS0)
    (mem_levelSetChartModel_source ..)
  obtain ⟨ψ, hψ⟩ := exists_openPartialHomeomorph_of_parameters hq hqt w φ h0 hφ
    (fun ρ hρ ↦ exists_pos_forall_exists_eq_add_continuousValue_of_mem hq hqt hcyl hH hHper hJ hJper
      hB hJt hLm hLp hxm hxp hndm₀ hndp₀ hw hF.isClosed_range hρ)
    fun u ε hε ↦ eventually_nhds_connectingCylinderSpace_forall_norm_sub_le hcyl hH hHper hJ hJper
      hB hJt hLm hLp hndm hndp hxm hxp u hε
  exact ⟨ψ.transHomeomorph (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph, by simpa using hψ⟩

/-- **A regular moduli space of continuation cylinders is a manifold.** Let `H` be a smooth homotopy
and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` tamed by `ω` on the compact set `B`. Let the suspended vector fields of `H₋` and `H₊`
be globally Lipschitz, let the one-periodic orbits of `H₋` and `H₊` in `B` be nondegenerate, and let
`x₋` and `x₊` be orbits of `H₋` and `H₊`. Suppose that each Floer cylinder in `B` from `x₋` to `x₊`
takes values in a compact set of which `B` is a neighbourhood, and that, for some `2 < q < ∞` and
`d`, their linearized operators on `W^{1,q}(ℝ × S¹, V)` are Fredholm of index `d` and onto. Then the
moduli space `TauCeti.SymplecticForm.connectingCylinderSpace`, which is Hausdorff and second
countable as a subspace of `C(ℝ × ℝ, V)`, is a topological manifold modelled on `ℝ^d`. -/
theorem nonempty_chartedSpace_connectingCylinderSpace
    (hconf : ∀ w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp,
      ∃ B₀, IsCompact B₀ ∧ B ∈ 𝓝ˢ B₀ ∧ ∀ z, w z ∈ B₀) {d : ℕ}
    (hreg : ∀ w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp,
      (ω.floerSobolevOperator q (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) H w).IsFredholm ∧
      Surjective (ω.floerSobolevOperator q
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w) ∧
      (ω.floerSobolevOperator q (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) H w).index = d) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      (ω.connectingCylinderSpace J (fun _ _ ↦ 0) H B xm xp)) := by
  refine nonempty_chartedSpace_of_forall_exists_mem_source fun w ↦ ?_
  have hw := mem_connectingCylinderSpace.1 w.property
  obtain ⟨B₀, hB₀, hB₀B, hwB₀⟩ := hconf _ hw
  obtain ⟨hF, hs, hd⟩ := hreg _ hw
  exact exists_openPartialHomeomorph_connectingCylinderSpace hq hqt hcyl hH hHper hJ hJper hB hJt
    hLm hLp hxm hxp hndm hndp hB₀ hB₀B w hwB₀ hF hs hd

end TauCeti.SymplecticForm
