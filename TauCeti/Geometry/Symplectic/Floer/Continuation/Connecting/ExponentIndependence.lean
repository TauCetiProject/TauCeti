/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm

/-!
# The linearized operator of a continuation cylinder at every exponent

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, let `H` be a smooth homotopy between the time-dependent Hamiltonians `H₋` and `H₊`
and `J` a smooth family of compatible almost complex structures, of period one in `t` and
cylindrical near the ends, and let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz. This file specializes the Fredholm theory of the linearized Floer operator `D_u` on
`W^{1,p}(ℝ × S¹, F)`, `2 ≤ p < ∞`, and its independence from the exponent
(`TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence`) to a Floer cylinder `u` in a
compact set between nondegenerate orbits `x₋` of `H₋` and `x₊` of `H₊`
(`TauCeti.SymplecticForm.isFredholm_and_index_eq_and_surjective_iff_of_mem_connectingCylinderSet`):
`D_u` is Fredholm, its index is the difference of the Conley–Zehnder indices of `x₊` and `x₋`, and
it is onto exactly when it is onto on `W^{1,2}`. This is the counterpart for continuation cylinders
of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ExponentIndependence`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps.
-/

public section

open Function Set
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {B : Set F}
  {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The linearized operator of a continuation cylinder on `W^{1,p}`**, `2 ≤ p < ∞`. Let
`ω = Im ⟪·, ·⟫`, let `H` be a smooth homotopy and `J` a smooth family of `ω`-compatible almost
complex structures, of period one in `t` and cylindrical near the ends, and let the suspended vector
fields of the ends `H₋` and `H₊` be globally Lipschitz. Along a Floer cylinder in the compact set
`B` from a nondegenerate orbit `x₋` of `H₋` to a nondegenerate orbit `x₊` of `H₊`, the linearized
operator `D_u` on `W^{1,p}(ℝ × S¹, F)` is Fredholm, its index is the difference of the
Conley–Zehnder indices of `x₊` and `x₋`, and it is onto exactly when the operator on `W^{1,2}`
is. -/
theorem isFredholm_and_index_eq_and_surjective_iff_of_mem_connectingCylinderSet
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHp : ContDiff ℝ 3 (uncurry Hp))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {u : ℝ × ℝ → F} (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        H u).IsFredholm ∧
      ((ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) H u).index : ℝ) =
        ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
          ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) ∧
      (Surjective (ω.floerSobolevOperator p (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) H u) ↔
        Surjective (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) H u)) := by
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  have hJ₂ := hJ.of_le (hle (n := 2))
  have hKs : ContDiff ℝ 2 (uncurry fun (_ : ℝ × ℝ) (_ : F) ↦ (0 : ℝ)) := contDiff_const
  have hKt := hH.of_le (hle (n := 2))
  obtain ⟨hcu, hδm, hδp, hxmper, hxpper, hHmper, hHpper⟩ :=
    isCylindricalNearEnds_and_tendstoUniformlyOn_and_periodic_of_mem_floerCylinderSet hcyl
      contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt hu hxm hxp hum hup
  have hu₂ := contDiff_of_mem_floerCylinderSet (n := 2) hu
  have huper := periodic_of_mem_floerCylinderSet hu
  exact ⟨ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcu hJ₂ hJper
      hJc hu₂ huper hLm hHm hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp
      hxpper hndp hup.tendstoUniformlyOn hδp hp hpt,
    ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hcu hJ₂ hJper hJc
      hu₂ huper hLm hHm hHmper hxm hxmper hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp hxpper
      hndp hup.tendstoUniformlyOn hδp hp hpt hKs hKt,
    ω.surjective_floerSobolevOperator_iff hω hcu hJ₂ hJper hJc hu₂ huper hLm hHm hHmper hxm hxmper
      hndm hum.tendstoUniformlyOn hδm hLp hHp hHpper hxp hxpper hndp hup.tendstoUniformlyOn hδp
      hp hpt le_rfl ENNReal.ofNat_ne_top⟩

end TauCeti.SymplecticForm
