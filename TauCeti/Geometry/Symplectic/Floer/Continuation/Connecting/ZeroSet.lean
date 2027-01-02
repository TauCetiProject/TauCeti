/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet

/-!
# Continuation cylinders as the zeros of a section

Let `(V, ω)` be a symplectic vector space, let `H_{(s, t)}` be a homotopy from the Hamiltonian `H₋`
to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical near the ends, let `B`
be a compact set on which `ω` tames `J`, and let `w` be a Floer cylinder from an orbit `x₋` of `H₋`
to an orbit `x₊` of `H₊`, with values in a compact set of which `B` is a neighbourhood. For
`2 < q < ∞` and small `ξ ∈ W^{1,q}(ℝ × S¹, V)`, this file shows that `w + ξ` is a Floer cylinder in
`B` from `x₋` to `x₊` exactly when `ξ` is a zero of a section with values in `L^q(ℝ × S¹, V)` that
is strictly differentiable at `0`, with derivative the linearized operator `D_w`
(`TauCeti.SymplecticForm.`
`exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet`).
The orbits need not be nondegenerate. Connecting trajectories are the case of data that do not
depend on `s`.

For small `ξ` the section is represented by the Floer operator of `w + ξ`
(`TauCeti.SymplecticForm.`
`exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_floerCylinderSet`). It is the section of data
truncated outside a neighbourhood of the values of `w`
(`TauCeti.SymplecticForm.exists_floerData_eventually_eq_and_bounds`), which are bounded with their
derivatives, uniformly on the cylinder. Its small zeros solve the original Floer equation almost
everywhere, and such weak solutions are Floer cylinders
(`TauCeti.SymplecticForm.add_continuousValue_mem_connectingCylinderSet_iff_ae_floer`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the spaces of solutions of the equation with `s`-dependent data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the moduli spaces of continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (hq : 2 < q) (hqt : q ≠ ∞)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hq hqt hcyl hH hHper hJ hJper hB hJt

/-- **The Floer operator near a continuation cylinder is a strictly differentiable section.** Let
`H` be a smooth homotopy and `J` a smooth family of almost complex structures, of period one in `t`
and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`. Let `w` be a Floer
cylinder of finite energy in `B`, with values in a compact set `B₀`, and let `2 < q < ∞`. There is a
map `S : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` with `S 0 = 0`, strictly differentiable at `0` with
derivative the linearized operator `D_w`, such that, for small `ξ`, the class `S ξ` is represented
by the Floer operator `∂s w + ξ_s + J(w + ξ) (∂t w + ξ_t - X_H(w + ξ))` of `w + ξ`. -/
theorem exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_floerCylinderSet
    (hB₀ : IsCompact B₀) {E : ℝ}
    (hwE : w ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E) (hwB₀ : ∀ z, w z ∈ B₀) :
    ∃ S : CylinderSobolev.W1p V q → Lp V q stripMeasure, S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerSobolevOperator q
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w) 0 ∧
      ∀ᶠ ξ in 𝓝 0, S ξ =ᵐ[stripMeasure] fun z ↦
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
          (J z (w z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z) (w z + continuousValue q ξ z)) := by
  -- Truncate the data outside a neighbourhood of `B₀`.
  obtain ⟨J', H', hJ', hH', hev, -, A, hJC, hJ'K, hJ'L, hG'K, hG'L⟩ :=
    exists_floerData_eventually_eq_and_bounds (ω := ω) hcyl (hH.of_le (by simp)) hHper
      (hJ.of_le (by simp)) hJper hB₀
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff_uncurry
    (Ks := fun _ _ ↦ 0) (hJ'.of_le one_le_two) contDiff_const (hH'.of_le (by norm_num))
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet hcyl contDiff_const
    (hH.of_le (by simp)) (hJ.of_le (by simp)) (fun _ _ ↦ rfl) hHper hB hJt E
  have hwM (z : ℝ × ℝ) : ‖fderiv ℝ w z (0, 1)‖ ≤ M :=
    (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM w hwE z)
  have hwm := (contDiff_of_mem_floerCylinderSet (n := 1) hwE).continuous.aestronglyMeasurable
    (μ := stripMeasure)
  have hww (z : ℝ × ℝ) := hev.self_of_nhdsSet _ (hwB₀ z) z
  refine ⟨ω.floerSection (continuousValue q) J' (fun _ _ ↦ 0) H' w, floerSection_zero .., ?_, ?_⟩
  · rw [ω.floerSobolevOperator_congr_data_of_eventuallyEq q w (fun z ↦ (hww z).1.symm)
      (fun _ ↦ .rfl) fun z ↦ (hww z).2.symm]
    exact hasStrictFDerivAt_floerSection_zero hq hqt hJc hGc hJ'c hG'c hwm hwM hJC hJd hJ'K
      (LipschitzWith.uniformEquicontinuous _ A hJ'L) hGd hG'K
      (LipschitzWith.uniformEquicontinuous _ A hG'L) (fun z ↦ (hX z _).1) fun z ↦ (hX z _).2
  filter_upwards [eventually_forall_add_continuousValue_mem hB₀ hwB₀ hev] with ξ hξ
  refine (floerSection_ae_eq_of_ae_floerOperator_eq_zero (fst_ae_eq_continuousValue hq hqt) hJc hGc
    hwm hwM hJC (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z))
    (.of_forall fun z ↦ (ω.floerOperator_congr_data_of_eventuallyEq w (hww z).1.eq_of_nhds .rfl
      (hww z).2).trans ((ω.floerOperator_eq_zero_iff J _ H w z).2
        (isComplexLinearMap_of_mem_floerCylinderSet hwE z))) ξ).trans (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [ω.hamiltonianVectorField_congr_of_eventuallyEq (hξ z z).2, (hξ z z).1.eq_of_nhds]
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

variable (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hxm hxp

/-- **Continuation cylinders near a cylinder are the zeros of a section.** In the situation of
`TauCeti.SymplecticForm.`
`exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_floerCylinderSet`, let `w` run from the orbit `x₋`
of `H₋` to the orbit `x₊` of `H₊`, and let `B` be a neighbourhood of `B₀`. There is a map
`S : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` with `S 0 = 0`, strictly differentiable at `0` with
derivative the linearized operator `D_w`, such that, for small `ξ`, the map `w + ξ` is a Floer
cylinder in `B` from `x₋` to `x₊` exactly when `S ξ = 0`. -/
theorem exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
    (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) (hwB₀ : ∀ z, w z ∈ B₀) :
    ∃ S : CylinderSobolev.W1p V q → Lp V q stripMeasure, S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerSobolevOperator q
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H w) 0 ∧
      ∀ᶠ ξ in 𝓝 0, S ξ = 0 ↔ (fun z ↦ w z + continuousValue q ξ z) ∈
        ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp := by
  obtain ⟨⟨E, hwE⟩, -, -⟩ := mem_connectingCylinderSet.1 hw
  obtain ⟨S, hS0, hS, hSξ⟩ :=
    exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_floerCylinderSet hq hqt hcyl hH hHper hJ
      hJper hB hJt hB₀ hwE hwB₀
  refine ⟨S, hS0, hS, ?_⟩
  filter_upwards [eventually_forall_add_continuousValue_mem hB₀ hwB₀ hB₀B, hSξ] with ξ hξB hξ
  rw [add_continuousValue_mem_connectingCylinderSet_iff_ae_floer hcyl hH hJ hJper hB hJt hHper hxm
    hxp hq hqt hw hξB, Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun h ↦ hξ.symm.trans h, fun h ↦ hξ.trans h⟩

end TauCeti.SymplecticForm
