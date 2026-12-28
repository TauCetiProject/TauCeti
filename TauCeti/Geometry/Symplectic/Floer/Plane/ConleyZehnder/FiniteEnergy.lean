/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Along
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Plane.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance
import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance.EndStructure
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Sobolev.NondegenerateOrbit
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The index of a finite-energy PSS plane, for arbitrary structures on its end

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`), and let `H` be a period-one
Hamiltonian whose one-periodic orbits in a compact set `K` are nondegenerate. Let `u` be a map of
the plane which far out on the end solves the Floer equation of the positive PSS plane of `H`, with
finite energy and values in `K`, for almost complex structures compatible with `ω` which there are
a family `J_e(t)` of the end coordinate `t`. The loops of `u` along the end converge to an orbit
`y` of `H`. This file proves that the realization `D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the
linearized Floer operator is Fredholm, of index

`ind D_u = n + CZ(H, y)`

(`isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_finite_energy`, in the namespace
`TauCeti.SymplecticForm`). In particular this is the index of every Floer plane
(`TauCeti.SymplecticForm.floerPlanes`) asymptotic to `y`
(`isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes`, in the same
namespace). When `u` is the orbit beyond some height and `J_e(t)` is the complex structure `i`, this
is `isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex`, in
the same namespace, to which the general case is reduced in two steps.

* **Closing the end by gluing.** The convergence to `y` is exponential in `C¹`. The stationary
  cylinder `v(s, t) = y(t)` solves the Floer equation of the end data, and its linearized operator
  is invertible, as `y` is nondegenerate
  (`floerOperator_comp_snd_eq_zero_and_exists_forall_norm_floerJetCoeff_comp_snd_le_and_isInvertible`,
  in the namespace `TauCeti.SymplecticForm`). Gluing `v` into the end of `u` along a long neck adds
  the indices
  (`TauCeti.Floer.PSSPlane.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`),
  so the pre-glued plane has the index of `u`, and beyond the neck it is `y`.
* **The structures on the end.** Along a plane whose end is an orbit, the index does not depend on
  the structures, not even on the end
  (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_endStructure`), so
  they can be replaced by `i`.

The pre-glued plane leaves `u` on the neck. So the structures are asked to be regular, and
compatible with `ω`, at every point rather than only along `u`.

The negative plane given by `H` is the positive plane given by `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), and reversing time changes the sign of the
Conley–Zehnder index (`TauCeti.SymplecticForm.orbitConleyZehnderIndex_comp_neg`), so its index is
`n - CZ(H, y)`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  index of the PSS planes.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of surfaces with cylindrical ends and its additivity.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

/-- **The index along a plane whose end is an orbit, for arbitrary end structures.** The formula
`ind D_w = n + CZ(H, y)` for the positive PSS plane of `H` along a `C³` map `w` with `w ∘ φ = y`
beyond the height `T` of the end, for `C³` structures compatible with `ω` which beyond `T` are a
family of the end coordinate. The structures can be replaced by the complex structure `i`. -/
private theorem index_eq_finrank_add_orbitConleyZehnderIndex_of_comp_realChart_eq
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1) (hyK : ∀ t, y t ∈ K)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {T : ℝ}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z x, (imInnerSymplecticForm F).Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {w : ℝ × ℝ → F} (hw : ContDiff ℝ 3 w)
    (hwr : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → w (realChart positive.cylindricalEndLift ζ) = y ζ.2) :
    (((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) w).index : ℝ) =
      Module.finrank ℂ F + (imInnerSymplecticForm F).orbitConleyZehnderIndex
        (hHs.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hP (c : ℂ) (z : ℝ × ℝ) : ContDiffAt ℝ 2
      (uncurry fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x c) (z, w z) :=
    (contDiff_uncurry_perturbation (p := positive) hH (hHs.of_le (by norm_num)) c).contDiffAt
  rw [(imInnerSymplecticForm F).index_floerConformalSobolevOperator_eq_of_pssPlane_endStructure hH
    hHs hL hK hnd hy hyK (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (Je := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const hJ (fun _ _ ↦ hi)
    hJc (fun _ _ ↦ rfl) hJeq hw hwr]
  exact (isFredholm_floerConformalSobolevOperator_and_index_eq_finrank_add_orbitConleyZehnderIndex
    hH hHs hL hK hnd hy hyp hyK (r := 0) (fun _ ↦ contDiffAt_const) (fun _ _ ↦ hi.tames)
    (fun _ _ ↦ rfl) (fun _ _ ↦ hi) hw hwr (hP 1) (hP I) (fun _ _ ↦ rfl) fun _ _ ↦ rfl).2

/-- **Closing the end of a converging plane.** Let `u` be a `C³` map of the plane which beyond the
height `T ≥ 2` solves the Floer equation of the positive PSS plane of `H`, for `C³` structures
compatible with `ω` which there are a family of the end coordinate, and which converges
exponentially in `C¹` to a nondegenerate orbit `y`. If `D_u` is Fredholm with an essentially bounded
coefficient field, then there is a `C³` map `w` with `w ∘ φ = y` beyond some height `T' ≥ T` whose
linearized operator has the index of `D_u`: the stationary cylinder over `y` glued into the end of
`u`. -/
private theorem exists_comp_realChart_eq_and_index_eq
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (hyp : Periodic y 1)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {T : ℝ}
    (hT : 2 ≤ T)
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z x, (imInnerSymplecticForm F).Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 3 u)
    (hF : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] F))
    (hexp : (imInnerSymplecticForm F).ConvergesExpAlong (realChart positive.cylindricalEndLift) H
      y u)
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u) ∞
      (volume.restrict univ))
    (hD : ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u).IsFredholm) :
    ∃ w : ℝ × ℝ → F, ContDiff ℝ 3 w ∧ ∃ T' ≥ T,
      (∀ ζ : ℝ × ℝ, T' ≤ ζ.1 → w (realChart positive.cylindricalEndLift ζ) = y ζ.2) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) w).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u).index := by
  have hyc : ContDiff ℝ 3 y :=
    contDiff_of_hasDerivAt_hamiltonianVectorField _ (n := 2) (hHs.of_le (by norm_num)) hy
  have hJe : ContDiff ℝ 3 fun p : ℝ × F ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ
  have hJper : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T)
      fun t ↦ hJeq (T, t) le_rfl
  have hJec (t : ℝ) (x : F) : (imInnerSymplecticForm F).Compatible (Je t x) := by
    rw [← hJeq (T, t) le_rfl]
    exact hJc _ x
  have hvc : ContDiff ℝ 1 fun ζ : ℝ × ℝ ↦ y ζ.2 := (hyc.of_le (by norm_num)).comp contDiff_snd
  -- The linearized operator along the stationary cylinder over `y` is invertible.
  obtain ⟨hvF, ⟨Bv, hvB⟩, hDv⟩ :=
    floerOperator_comp_snd_eq_zero_and_exists_forall_norm_floerJetCoeff_comp_snd_le_and_isInvertible
      hH (hHs.of_le (by norm_num)) hL hy hnd hJper (fun t ↦ hJec t _)
      ((hJe.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp
        (contDiff_id.prodMk (hyc.of_le (by norm_num))))
  obtain ⟨C, κ, hκ, hux, hdux, hvx, hdvx⟩ := hexp.exists_norm_sub_le_and_stationary hy
  -- Gluing it into the end of `u` adds the indices, and it has index `0`.
  obtain ⟨R, ⟨-, hind⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd
      (imInnerSymplecticForm F) hH (hHs.of_le (by norm_num)) (hJe.of_le (by norm_num))
      (hJ.of_le (by norm_num)) hT hJeq hy hyp (hu.of_le (by norm_num)) hF
      hvc (fun _ ↦ hyp) hvF hvB hκ hux hdux
      (.of_forall fun s t _ ↦ hvx s t) (.of_forall fun s t _ ↦ hdvx s t) hM hD
      hDv.isFredholm).and (eventually_ge_atTop T)).exists
  refine ⟨preglueEnd y u (fun ζ : ℝ × ℝ ↦ y ζ.2) R, contDiff_preglueEnd hyc hyp hu
    (hyc.comp contDiff_snd) (fun _ ↦ hyp) (by linarith), R + 1, by linarith, fun ζ hζ ↦
      preglueEnd_realChart_of_add_one_le hyp (fun _ ↦ hyp) (by linarith) hζ ζ.2, ?_⟩
  rw [hind, ContinuousLinearMap.index_eq_zero_of_bijective _ hDv.bijective, add_zero]

/-- **The index of a finite-energy PSS plane.** Let `F` be a finite-dimensional complex inner
product space of complex dimension `n`, with the symplectic form `ω = Im ⟪·, ·⟫`. Let `H` be a
period-one, jointly `C⁴` Hamiltonian with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `J` be `C³` almost complex
structures on the plane, compatible with `ω`, which beyond the height `T₀` of the end lift
`φ(s, t) = exp (2π (s + i t))` are a family `J_e(t)` of the end coordinate. Let `u` be a `C³` map
which on the end `‖w‖ > exp (2π T₀)` solves the Floer equation of the positive PSS plane of `H`,
with finite energy there and values in `K`, and whose loops `t ↦ u(φ(s, t))` converge pointwise, as
`s → ∞`, to an orbit `y` of `H`. Let `(K_s, K_t)` be a Hamiltonian perturbation, `C²` along `u` and
equal on that end to that of the PSS plane. Then the realization
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized Floer operator of `(J, K_s, K_t)` along `u` is
Fredholm, of index

`ind D_u = n + CZ(H, y)`.

The map `u` need not solve any equation over the disc. -/
theorem isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_finite_energy
    {H : ℝ → F → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H))
    {K : Set F} (hK : IsCompact K)
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (x t)) t) →
      (∀ t, x t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {T₀ : ℝ}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z x, (imInnerSymplecticForm F).Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 3 u)
    (huK : ∀ z, Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖ → u z ∈ K)
    (hF : ∀ z, Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        ((imInnerSymplecticForm F).perturbedFDeriv
          (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u z :
            ℝ × ℝ →ₗ[ℝ] F))
    (hE : ∫⁻ z in {z | Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖},
      ENNReal.ofReal ((imInnerSymplecticForm F).floerEnergyDensity
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u z) ≠ ⊤)
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H t) (y t)) t)
    (huy : ∀ t, Tendsto (fun s ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t)))
    {Ks Kt : ℝ × ℝ → F → ℝ} (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    (((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      Module.finrank ℂ F + (imInnerSymplecticForm F).orbitConleyZehnderIndex
        (hHs.of_le (by norm_num)) (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  set ω := imInnerSymplecticForm F
  have hHs₃ : ContDiff ℝ 3 (uncurry H) := hHs.of_le (by norm_num)
  have hJe₂ := contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le)
    (hJ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  have hJper : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl
  have hJec (t : ℝ) (x : F) : ω.Compatible (Je t x) := by
    rw [← hJeq (T₀, t) le_rfl]
    exact hJc _ x
  have hJr (z : ℝ × ℝ) (hz : Real.exp (2 * π * T₀) < ‖equivRealProdCLM.symm z‖) :=
    positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq (f := J) (g := Je)
      (fun ζ hζ ↦ hJeq ζ (by simpa using hζ.le)) hz
  -- The plane converges exponentially to an orbit, which is `y`.
  obtain ⟨x, hxp, -, κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_pssPlanePerturbation (ω := ω)
      positive hH hHs₃ hu.contDiffOn hK huK hF hE isOpen_univ hJe₂.contDiffOn hJper
      (subset_univ _) (fun t x _ ↦ (hJec t x).tames) (fun z hz ↦ congrFun (hJr z hz) (u z)) hL hnd
  simp only [endSign_positive, one_mul, ← TauCeti.Complex.realChart_mk] at hexp
  have hxy : x = y := funext fun t ↦ tendsto_nhds_unique
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (hexp.mono fun s hs ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t))
      (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ))) (huy t)
  subst hxy
  have hcexp : ω.ConvergesExpAlong (realChart positive.cylindricalEndLift) H x u :=
    convergesExpAlong_iff.2 ⟨C, κ, hκ,
      hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t),
      hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t)⟩
  have hxK (t : ℝ) : x t ∈ K := hK.isClosed.mem_of_tendsto (huy t) <|
    (eventually_gt_atTop T₀).mono fun s hs ↦ huK _ (exp_lt_norm_realChart_positive hs)
  -- The perturbation can be changed to that of the PSS plane of `H`, whose operator is Fredholm
  -- with an essentially bounded coefficient field.
  have hpert := ω.isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation hH
    hHs hL hK hJe₂ hJper (fun t x _ ↦ hJec t x) (fun _ ↦ hJ.contDiffAt) hJr hu
    (fun z _ ↦ hJc z _) huK hF hE hnd hKs hKt hKsr hKtr
  have hD := ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive hH hHs hL hK hJe₂
    hJper (fun t x _ ↦ hJec t x) (fun _ ↦ hJ.contDiffAt) hJr hu (fun z _ ↦ hJc z _) huK hF hE hnd
  have hM := ω.memLp_floerConformalJetCoeff_of_finite_energy_positive hH hHs₃ hL hK hJe₂ hJper
    (fun t x _ ↦ (hJec t x).tames) (fun _ ↦ (hJ.of_le (by norm_num)).contDiffAt) hJr
    (hu.of_le (by norm_num)) hu.contDiffOn huK hF hE hnd
  -- Close the end with the stationary cylinder over the orbit, and apply the formula there.
  have hT : T₀ < max T₀ 1 + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨w, hw, T', hT', hwr, hind⟩ := exists_comp_realChart_eq_and_index_eq hH hHs hL hy hxp
    (hnd x hxp hy hxK) (T := max T₀ 1 + 1) (by linarith [le_max_right T₀ 1]) hJ hJc
    (fun ζ hζ ↦ hJeq ζ (hT.le.trans hζ)) hu
    (fun ζ hζ ↦ hF _ (exp_lt_norm_realChart_positive (hT.trans_le hζ))) hcexp hM hD
  refine ⟨hpert.1, ?_⟩
  rw [hpert.2, ← hind]
  exact index_eq_finrank_add_orbitConleyZehnderIndex_of_comp_realChart_eq hH hHs hL hK hnd hy hxp
    hxK hJ hJc (fun ζ hζ ↦ hJeq ζ ((hT.le.trans hT').trans hζ)) hw hwr

/-- **The index of a Floer plane.** Let `F` be a finite-dimensional complex inner product space with
the symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H(t) dt` beyond the height `T₀` of the
end, for a `1`-periodic Hamiltonian `H`, and let the perturbation and `J(z, x)` be smooth, with
`J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the structures `J(z, x)` read in the end
lift `φ` are `J_e(t, x)`, that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
and that every `1`-periodic orbit of `H` in the compact set `B` is nondegenerate.

Let `v` be a Floer plane in `B` (`TauCeti.SymplecticForm.floerPlanes`) whose loops along the end
converge pointwise to an orbit `y` of `H`. Then its linearized operator
`D_v : W^{1,2}(ℂ, F) → L²(ℂ, F)` is Fredholm, of index `dim_ℂ F + CZ(H, y)`. The hypothesis `hHs`
follows from the smoothness of the perturbation; it is there because the Conley–Zehnder index in the
statement refers to it. -/
theorem isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_mem_floerPlanes
    {ω : SymplecticForm F} (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {B : Set F} (hB : IsCompact B)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → F, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) {E a : ℝ} {v : ℝ × ℝ → F}
    (hv : v ∈ ω.floerPlanes K J H B E a) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hvy : ∀ t, Tendsto (fun s ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) atTop
      (𝓝 (y t))) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x I) v).IsFredholm ∧
    ((ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x I) v).index : ℝ) =
      Module.finrank ℂ F + ω.orbitConleyZehnderIndex hHs
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) := by
  obtain rfl : ω = imInnerSymplecticForm F := toBilinForm_injective <| LinearMap.ext₂ fun v w ↦
    (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs₄ : ContDiff ℝ 4 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH (hKs.of_le (hle (n := 4))) (hKt.of_le (hle (n := 4)))
  -- Beyond the height `max T₀ 2` the perturbation is that of the positive PSS plane of `H`.
  have hKP (z : ℝ × ℝ) (hz : Real.exp (2 * π * max T₀ 2) < ‖equivRealProdCLM.symm z‖) :
      K (equivRealProdCLM.symm z) = positive.perturbation H (equivRealProdCLM.symm z) := by
    have hre := le_re_endCoord_positive_of_le_norm hz.le
    exact eq_perturbation_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) (by simpa using hre)
  have hKP' (c : ℂ) (z : ℝ × ℝ)
      (hz : Real.exp (2 * π * max T₀ 2) < ‖equivRealProdCLM.symm z‖) :
      (fun x ↦ K (equivRealProdCLM.symm z) x c) =
        fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x c := by rw [hKP z hz]
  refine isFredholm_and_index_eq_finrank_add_orbitConleyZehnderIndex_of_finite_energy hH hHs₄ hL hB
    hnd (hJ.of_le (hle (n := 3))) hJc
    (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ))
    ((contDiff_of_mem_floerPlanes (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hv).of_le
      (hle (n := 3))) (fun z _ ↦ apply_mem_of_mem_floerPlanes hv z) (fun z hz ↦ ?_) ?_ hy hvy
    (fun _ ↦ (hKs.of_le (hle (n := 2))).contDiffAt) (fun _ ↦ (hKt.of_le (hle (n := 2))).contDiffAt)
    (hKP' 1) (hKP' I)
  · rw [← perturbedFDeriv_congr _ (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x I) v (hKP' 1 z hz) (hKP' I z hz)]
    exact isComplexLinearMap_of_mem_floerPlanes hv z
  · rw [← setLIntegral_congr_fun
      (measurableSet_lt measurable_const (by fun_prop)) fun z hz ↦ congrArg ENNReal.ofReal
        (floerEnergyDensity_congr_perturbation _
          (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x I) v (hKP' 1 z hz) (hKP' I z hz))]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((setLIntegral_le_lintegral _ _).trans
      (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hv))

end TauCeti.SymplecticForm
