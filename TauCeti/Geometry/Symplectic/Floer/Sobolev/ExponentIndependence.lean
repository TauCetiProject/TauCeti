/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Sobolev.Cylinder.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm

/-!
# The linearized Floer operator does not depend on the Sobolev exponent

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, and let `u` be a map of the cylinder converging to nondegenerate orbits `x±` of
the end Hamiltonians of Floer data `(J, K_s, K_t)`. For every `2 ≤ p < ∞` the linearized Floer
operator `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)`
(`TauCeti.SymplecticForm.floerSobolevOperator p`) is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le`).
These are different operators on different spaces. This file shows that they share their Fredholm
data:

* `TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_eq`: the dimension of the kernel does
  not depend on `p`;
* `TauCeti.SymplecticForm.surjective_floerSobolevOperator_iff`: `D_u` is surjective on `W^{1,p}`
  for one `2 ≤ p < ∞` exactly when it is for every other;
* `TauCeti.SymplecticForm.index_floerSobolevOperator_eq`: the index does not depend on `p`;
* `TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le`: for
  every `2 ≤ p < ∞` the index is the difference `CZ(H₊, x₊) - CZ(H₋, x₋)` of the Conley–Zehnder
  indices of the asymptotic orbits, which for `p = 2` is
  `TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`.

The index and the transversality theory of the linearized operator live on `W^{1,2}`, a Hilbert
space on which `D_u` is an operator `d/ds + A(s)`. The nonlinear Floer section and the gluing map
live on `W^{1,p}` for `p > 2`, whose elements are continuous. The results here carry regularity of
the data from the first setting to the second.

The proof applies the comparison of
`TauCeti.Analysis.Sobolev.Cylinder.ExponentIndependence` to an auxiliary operator with the
principal part of `D_u` that is an isomorphism at both exponents
(`TauCeti.SymplecticForm.exists_isInvertible_jetOperator_of_cylindrical_of_compatible`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the Fredholm theory of `D_u` on `W^{1,p}`.
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann.
  Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447, on the independence of the kernel and
  cokernel of an elliptic operator on a manifold with cylindrical ends from the exponent.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
  (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
  (hJ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hJc : ∀ z y, ω.Compatible (J z y))
  (hu : ContDiff ℝ 2 u) (hup : ∀ s t, u (s, t + 1) = u (s, t))
  {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
  (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
  (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
  (hδm : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot (Icc 0 1))
  {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
  (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
  (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
  (hδp : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop (Icc 0 1))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 ≤ p) (hpt : p ≠ ∞) (hq : 2 ≤ q)
  (hqt : q ≠ ∞)

include hω hcyl hJ hJper hJc hu hup hHm hHmper hxm hxmper hndm huxm hδm hHp hHpper hxp hxpper hndp
  huxp hδp hp hpt hq hqt in
/-- The three invariants of `D_u` on `W^{1,p}` and on `W^{1,q}` agree for `2 ≤ p ≤ q < ∞`. -/
private theorem floerSobolevOperator_eq_of_le (hpq : p ≤ q) :
    Module.finrank ℝ (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker =
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ∧
    (Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ↔
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) ∧
    (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hHm₂ : ContDiff ℝ 2 (uncurry Hm) := hHm.of_le (by norm_num)
  have hHp₂ : ContDiff ℝ 2 (uncurry Hp) := hHp.of_le (by norm_num)
  obtain ⟨G, -, hGu, hGp, hGq⟩ := ω.exists_isInvertible_jetOperator_of_cylindrical_of_compatible
    hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper hndm huxm
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) hHp₂ hxp) hxpper huxp hp hpt hq hqt
  have hM := ω.memLp_floerJetCoeff_of_cylindrical hcyl (hu.of_le one_le_two) hHm₂
    (hcyl.contDiff_almostComplex_neg (hJ.of_le one_le_two)) huxm hδm hHp₂
    (hcyl.contDiff_almostComplex_pos (hJ.of_le one_le_two)) huxp hδp
  have hFp := ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcyl hJ
    hJper hJc hu hup hXm hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp
    hδp hp hpt
  have hFq := ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcyl hJ
    hJper hJc hu hup hXm hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp
    hδp hq hqt
  rw [floerSobolevOperator_def] at hFp hFq
  have hpq' : p⁻¹ ≤ q⁻¹ + 2⁻¹ := (ENNReal.inv_le_inv.2 hp).trans le_add_self
  rw [floerSobolevOperator_def, floerSobolevOperator_def]
  have hGq' := hGq.surjective
  exact ⟨CylinderSobolev.finrank_ker_jetOperator_eq_of_isInvertible hpq hqt hpq' hM hGp hGq'
      (.of_forall hGu) hFp.isStrictMap hFp.finite_ker,
    CylinderSobolev.surjective_jetOperator_iff_of_isInvertible hpq hqt hpq' hM hGp hGq'
      (.of_forall hGu) hFp hFq.isClosed_range,
    CylinderSobolev.index_jetOperator_eq_of_isInvertible hpq hqt hpq' hM hGp hGq'
      (.of_forall hGu) hFp hFq.isClosed_range⟩

include hω hcyl hJ hJper hJc hu hup hHm hHmper hxm hxmper hndm huxm hδm hHp hHpper hxp hxpper hndp
  huxp hδp hp hpt hq hqt in
/-- The three invariants of `D_u` on `W^{1,p}` and on `W^{1,q}` agree for `2 ≤ p, q < ∞`. -/
private theorem floerSobolevOperator_eq_of_exponent :
    Module.finrank ℝ (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker =
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ∧
    (Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ↔
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u)) ∧
    (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index := by
  rcases le_total p q with h | h
  · exact ω.floerSobolevOperator_eq_of_le hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper
      hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hp hpt hq hqt h
  · obtain ⟨hker, hsurj, hidx⟩ := ω.floerSobolevOperator_eq_of_le hω hcyl hJ hJper hJc hu hup hXm
      hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hq hqt hp hpt h
    exact ⟨hker.symm, hsurj.symm, hidx.symm⟩

include hω hcyl hJ hJper hJc hu hup hHm hHmper hxm hxmper hndm huxm hδm hHp hHpper hxp hxpper hndp
  huxp hδp hp hpt hq hqt in
/-- **The dimension of the kernel of the linearized Floer operator does not depend on the
exponent.** Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω`
is `Im ⟪·, ·⟫`. Let the Floer data `(J, K_s, K_t)` be cylindrical near the ends, with `J` a `C²`
family of compatible structures of period one in `t`, and with one-periodic, jointly `C³` end
Hamiltonians `H±` whose suspended vector fields are globally Lipschitz. Let `u` be a `C²` map of
period one in `t` whose loops converge uniformly to nondegenerate one-periodic orbits `x±` of `H±`,
with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end. Then
for `2 ≤ p, q < ∞` the kernels of `D_u` on `W^{1,p}(ℝ × S¹, F)` and on `W^{1,q}(ℝ × S¹, F)` have
the same dimension. -/
theorem finrank_ker_floerSobolevOperator_eq :
    Module.finrank ℝ (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker =
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker :=
  (ω.floerSobolevOperator_eq_of_exponent hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper
    hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hp hpt hq hqt).1

include hω hcyl hJ hJper hJc hu hup hHm hHmper hxm hxmper hndm huxm hδm hHp hHpper hxp hxpper hndp
  huxp hδp hp hpt hq hqt in
/-- **Surjectivity of the linearized Floer operator does not depend on the exponent.** Under the
hypotheses of `TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_eq` on the data and the map
`u`, for `2 ≤ p, q < ∞` the operator `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` is surjective
exactly when `D_u : W^{1,q}(ℝ × S¹, F) → L^q(ℝ × S¹, F)` is. -/
theorem surjective_floerSobolevOperator_iff :
    Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ↔
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) :=
  (ω.floerSobolevOperator_eq_of_exponent hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper
    hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hp hpt hq hqt).2.1

include hω hcyl hJ hJper hJc hu hup hHm hHmper hxm hxmper hndm huxm hδm hHp hHpper hxp hxpper hndp
  huxp hδp hp hpt hq hqt in
/-- **The index of the linearized Floer operator does not depend on the exponent.** Under the
hypotheses of `TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_eq` on the data and the map
`u`, for `2 ≤ p, q < ∞` the operators `D_u` on `W^{1,p}(ℝ × S¹, F)` and on `W^{1,q}(ℝ × S¹, F)`
have the same Fredholm index. -/
theorem index_floerSobolevOperator_eq :
    (ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index :=
  (ω.floerSobolevOperator_eq_of_exponent hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper
    hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hp hpt hq hqt).2.2

include hω hcyl hJ hJper hJc hu hup hHmper hxmper hndm huxm hδm hHpper hxpper hndp huxp hδp hp
  hpt in
/-- **The index of the linearized Floer operator on `W^{1,p}`.** Under the hypotheses of
`TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_eq` on the data and the map `u`, and for
`C²` Hamiltonians `K_s` and `K_t`, the index of `D_u : W^{1,p}(ℝ × S¹, F) → Lᵖ(ℝ × S¹, F)` is
`CZ(H₊, x₊) - CZ(H₋, x₋)` for every `2 ≤ p < ∞`. For `p = 2` this is
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`, which needs one
derivative less on `J` and `u`, and no periodicity of `J` and `u` in `t`. -/
theorem index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) :
    ((ω.floerSobolevOperator p
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  rw [ω.index_floerSobolevOperator_eq hω hcyl hJ hJper hJc hu hup hXm hHm hHmper hxm hxmper
    hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hp hpt le_rfl ENNReal.ofNat_ne_top]
  exact ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω hcyl
    (hJ.of_le one_le_two) hKs hKt hJc (hu.of_le one_le_two) hXm hHm hHmper hxm hxmper hndm huxm hδm
    hXp hHp hHpper hxp hxpper hndp huxp hδp

end TauCeti.SymplecticForm
