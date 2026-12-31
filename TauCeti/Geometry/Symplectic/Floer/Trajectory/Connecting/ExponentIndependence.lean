/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection

/-!
# Regular connecting trajectories are regular at every exponent

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, let `H` be a one-periodic Hamiltonian and `J` a one-periodic family of compatible
almost complex structures, and let `u` be a connecting trajectory between nondegenerate orbits
`x₀` and `x₁`. This file proves that the linearized Floer operator `D_u` is Fredholm, and
specializes its independence from the Sobolev exponent
(`TauCeti.Geometry.Symplectic.Floer.Sobolev.ExponentIndependence`) to `u`:

* `TauCeti.SymplecticForm.IsConnectingTrajectory.isFredholm_floerSobolevOperator`: `D_u` is Fredholm
  on `W^{1,p}`, for `2 ≤ p < ∞`;
* `TauCeti.SymplecticForm.IsConnectingTrajectory.surjective_floerSobolevOperator_iff`: `D_u` is
  surjective on `W^{1,p}` exactly when it is on `W^{1,q}`, for `2 ≤ p, q < ∞`;
* `TauCeti.SymplecticForm.IsConnectingTrajectory.finrank_ker_floerSobolevOperator_eq`: the kernels
  of `D_u` on `W^{1,p}` and on `W^{1,q}` have the same dimension, for `2 ≤ p, q < ∞`;
* `finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le`, in the namespace
  `TauCeti.SymplecticForm.IsConnectingTrajectory`: if `D_u` is surjective on `W^{1,2}`, then for
  every `2 ≤ q < ∞` the dimension of the kernel of `D_u` on `W^{1,q}` is the difference of the
  Conley–Zehnder indices of the orbits;
* `TauCeti.SymplecticForm.IsConnectingTrajectory.finrank_ker_floerSobolevOperator_eq_one`: if `D_u`
  is surjective on `W^{1,2}` and the Conley–Zehnder indices of the orbits differ by one, then the
  kernel of `D_u` on `W^{1,q}` has dimension one for every `2 ≤ q < ∞`;
* `TauCeti.SymplecticForm.bijective_floerSobolevOperator_comp_snd`: at the stationary cylinder over
  a nondegenerate orbit, the linearized operator is bijective on `W^{1,q}` for every `2 ≤ q < ∞`;
* `TauCeti.SymplecticForm.surjective_floerSobolevOperator_and_finrank_ker_eq`: if `D_u` is
  onto on `W^{1,2}`, then for every `2 ≤ q < ∞` it is onto on `W^{1,q}`, with a kernel whose
  dimension is the difference of the degrees of the orbits;
* `TauCeti.SymplecticForm.surjective_floerSobolevOperator_comp_neg_and_finrank_ker_eq`: if the
  linearized operators on `W^{1,2}` of all nonstationary trajectories in `K` are onto, the same
  holds for the reflected trajectories `z ↦ u(-z)` of the reversed data `(-H(-t), J(-t))`, for `u`
  between different orbits in `K`.

The finiteness of the counts of trajectories that define the Floer differential assumes that `D_u`
is surjective on `W^{1,2}`
(`TauCeti.SymplecticForm.exists_finite_isConnectingTrajectory_of_orbitConleyZehnderIndex_eq`),
while the gluing of a broken trajectory `(u, v)` assumes that `D_u` and `D_v` are surjective with
one-dimensional kernels on `W^{1,q}` for some `2 < q < ∞`
(`TauCeti.SymplecticForm.exists_continuousOn_isConnectingTrajectory_tendstoLocallyUniformly`). By
the results here, the first assumption gives the second for the broken trajectories between
orbits whose indices differ by two, the ones that enter the proof that the differential squares to
zero.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lectures 2 and 3.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapters 8 and 9.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm.IsConnectingTrajectory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0} {x₀ x₁ : ℝ → F} {u : ℝ × ℝ → F}

/-- A connecting trajectory between nondegenerate orbits satisfies the analytic hypotheses of the
Fredholm theory on the cylinder: the slice defect tends to zero uniformly at both ends, the data are
cylindrical near the ends, and the pullback of `J` to the plane is `C²`. -/
private theorem cylindrical_hypotheses
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0
        atBot (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t))
        0 atTop (Icc 0 1) ∧
      Floer.IsCylindricalNearEnds (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) J J H H 0 u ∧
      ContDiff ℝ 2 fun p : (ℝ × ℝ) × F ↦ (J p.1.2 p.2).toLinearMap.toContinuousLinearMap := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨r, hb⟩ := h.exists_closedBall
  obtain ⟨hδ₀, hδ₁⟩ := hb.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper
    (isCompact_closedBall 0 r) (fun t x _ ↦ (hJc t x).tames) hL hx₀ hnd₀ hx₁ hnd₁
  exact ⟨hδ₀, hδ₁, Floer.isCylindricalNearEnds_comp_snd (hJ.of_le one_le_two)
    (hH.of_le (by norm_num)) u, hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)⟩

/-- **The linearized operator of a connecting trajectory is Fredholm.** Let `ω = Im ⟪·, ·⟫`, let the
Hamiltonian `H` be one-periodic and jointly `C³` with globally Lipschitz suspended vector field, let
`J` be a one-periodic, jointly `C²` family of structures compatible with `ω`, and let `x₀`, `x₁` be
nondegenerate one-periodic orbits. For `2 ≤ p < ∞`, the linearized operator of a connecting
trajectory from `x₀` to `x₁` is Fredholm from `W^{1,p}` to `Lᵖ`. -/
theorem isFredholm_floerSobolevOperator
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨hδ₀, hδ₁, hcyl, hJ'⟩ :=
    h.cylindrical_hypotheses hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁
  exact ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible_of_two_le hω hcyl
    hJ' (fun _ ↦ hJper)
    (fun _ _ ↦ hJc _ _) (h.contDiff_nat 2) h.periodic hL hH hHper hx₀ h.left_periodic hnd₀
    h.tendstoUniformly_atBot.tendstoUniformlyOn hδ₀ hL hH hHper hx₁ h.right_periodic hnd₁
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₁ hp hpt

/-- The general comparison of `D_u` at two exponents
(`TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_eq` and
`TauCeti.SymplecticForm.surjective_floerSobolevOperator_iff`) applied to a connecting trajectory:
the kernels have the same dimension, and surjectivity holds at both exponents or at neither. -/
private theorem floerSobolevOperator_eq_of_exponent
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 ≤ p) (hpt : p ≠ ∞) (hq : 2 ≤ q)
    (hqt : q ≠ ∞) :
    Module.finrank ℝ (ω.floerSobolevOperator p
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u).ker =
        Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
            u).ker ∧
      (Surjective (ω.floerSobolevOperator p
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
            u) ↔
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
            u)) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨hδ₀, hδ₁, hcyl, hJ'⟩ :=
    h.cylindrical_hypotheses hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁
  exact ⟨ω.finrank_ker_floerSobolevOperator_eq hω hcyl hJ' (fun _ ↦ hJper) (fun _ _ ↦ hJc _ _)
      (h.contDiff_nat 2) h.periodic hL hH hHper hx₀ h.left_periodic hnd₀
      h.tendstoUniformly_atBot.tendstoUniformlyOn hδ₀ hL hH hHper hx₁ h.right_periodic hnd₁
      h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₁ hp hpt hq hqt,
    ω.surjective_floerSobolevOperator_iff hω hcyl hJ' (fun _ ↦ hJper) (fun _ _ ↦ hJc _ _)
      (h.contDiff_nat 2) h.periodic hL hH hHper hx₀ h.left_periodic hnd₀
      h.tendstoUniformly_atBot.tendstoUniformlyOn hδ₀ hL hH hHper hx₁ h.right_periodic hnd₁
      h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₁ hp hpt hq hqt⟩

/-- **Regularity of a connecting trajectory does not depend on the exponent.** Let
`ω = Im ⟪·, ·⟫`, let the Hamiltonian `H` be one-periodic and jointly `C³` with globally Lipschitz
suspended vector field, let `J` be a one-periodic, jointly `C²` family of structures compatible with
`ω`, and let `x₀`, `x₁` be nondegenerate one-periodic orbits. For `2 ≤ p, q < ∞`, the linearized
operator of a connecting trajectory from `x₀` to `x₁` is surjective from `W^{1,p}` onto `Lᵖ` exactly
when it is surjective from `W^{1,q}` onto `L^q`. -/
theorem surjective_floerSobolevOperator_iff
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 ≤ p) (hpt : p ≠ ∞) (hq : 2 ≤ q)
    (hqt : q ≠ ∞) :
    Surjective (ω.floerSobolevOperator p
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u) ↔
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u) :=
  (h.floerSobolevOperator_eq_of_exponent hω hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁ hp hpt hq
    hqt).2

/-- **The dimension of the kernel of a connecting trajectory does not depend on the exponent.** Let
`ω = Im ⟪·, ·⟫`, let the Hamiltonian `H` be one-periodic and jointly `C³` with globally Lipschitz
suspended vector field, let `J` be a one-periodic, jointly `C²` family of structures compatible with
`ω`, and let `x₀`, `x₁` be nondegenerate one-periodic orbits. For `2 ≤ p, q < ∞`, the kernels of
the linearized operator of a connecting trajectory from `x₀` to `x₁` on `W^{1,p}` and on `W^{1,q}`
have the same dimension. -/
theorem finrank_ker_floerSobolevOperator_eq
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 2 ≤ p) (hpt : p ≠ ∞) (hq : 2 ≤ q)
    (hqt : q ≠ ∞) :
    Module.finrank ℝ (ω.floerSobolevOperator p
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u).ker =
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u).ker :=
  (h.floerSobolevOperator_eq_of_exponent hω hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁ hp hpt hq
    hqt).1

/-- **The kernel of a regular trajectory at every exponent.** Let `ω = Im ⟪·, ·⟫`, let the
Hamiltonian `H` be one-periodic and jointly `C³` with globally Lipschitz suspended vector field, let
`J` be a one-periodic, jointly `C²` family of structures compatible with `ω`, and let `x₀`, `x₁` be
nondegenerate one-periodic orbits. If the linearized operator of a connecting trajectory from `x₀`
to `x₁` is surjective from `W^{1,2}` onto `L²`, then for every `2 ≤ q < ∞` the dimension of its
kernel on `W^{1,q}` is the difference `CZ(H, x₁) - CZ(H, x₀)` of the Conley–Zehnder indices. -/
theorem finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    (Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).ker : ℝ) =
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) -
        ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) := by
  rw [h.finrank_ker_floerSobolevOperator_eq hω hH hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁ hq hqt
    le_rfl ENNReal.ofNat_ne_top]
  exact h.finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω hH hHper hJ hJper hJc
    hL hx₀ hnd₀ hx₁ hnd₁ hsurj

/-- **The kernel of a rigid regular trajectory at every exponent.** Under the hypotheses of
`finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le`, if the Conley–Zehnder
indices of the orbits differ by one, then the kernel of the linearized operator on `W^{1,q}` has
dimension one for every `2 ≤ q < ∞`. -/
theorem finrank_ker_floerSobolevOperator_eq_one
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hμ : ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 1)
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).ker = 1 := by
  have hker := h.finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hH
    hHper hJ hJper hJc hL hx₀ hnd₀ hx₁ hnd₁ hsurj hq hqt
  rw [hμ, add_sub_cancel_left] at hker
  exact_mod_cast hker

end TauCeti.SymplecticForm.IsConnectingTrajectory

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0}

/-- **The linearized operator at a stationary trajectory is bijective.** Let `ω = Im ⟪·, ·⟫`, let
the Hamiltonian `H` be one-periodic and smooth with globally Lipschitz suspended vector field, and
let `J` be a one-periodic, jointly `C²` family of structures compatible with `ω`. At the stationary
cylinder `(s, t) ↦ x(t)` over a nondegenerate one-periodic orbit `x`, the linearized Floer operator
is bijective on `W^{1,q}` for every `2 ≤ q < ∞`.

For the constant structure `J = i` this is contained in
`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_comp_snd`. -/
theorem bijective_floerSobolevOperator_comp_snd (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {x : ℝ → F}
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    Bijective (ω.floerSobolevOperator q (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ x w.2) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hH₃ : ContDiff ℝ 3 (uncurry H) := hH.of_le (hle (n := 3))
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hu := isConnectingTrajectory_comp_snd hH J hxper hx fun t ↦ mem_univ (x t)
  -- On `W^{1,2}` the operator is injective of index zero.
  have hker := ω.ker_floerSobolevOperator_eq_bot_of_isNondegenerateFixedPt (J := J) hL
    (hH.of_le (hle (n := 2))) hx (hJ.continuous.comp (continuous_id.prodMk hxc)) (fun _ ↦ hJc _ _)
    hnd
  have hidx := hu.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω hH₃ hHper hJ hJper
    hJc hL hx hnd hx hnd
  rw [sub_self, Int.cast_eq_zero] at hidx
  have := (hu.isFredholm_floerSobolevOperator hω hH₃ hHper hJ hJper hJc hL hx hnd hx hnd
    (p := 2) le_rfl ENNReal.ofNat_ne_top).finite_coker
  have hbij := ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _
    (LinearMap.ker_eq_bot.1 hker) hidx
  -- Surjectivity and the dimension of the kernel do not depend on the exponent.
  have hfin := (hu.isFredholm_floerSobolevOperator hω hH₃ hHper hJ hJper hJc hL hx hnd hx hnd hq
    hqt).finite_ker
  have hdim := hu.finrank_ker_floerSobolevOperator_eq hω hH₃ hHper hJ hJper hJc hL hx hnd hx hnd hq
    hqt le_rfl ENNReal.ofNat_ne_top
  rw [hker, finrank_bot, Submodule.finrank_eq_zero] at hdim
  exact ⟨LinearMap.ker_eq_bot.1 hdim, (hu.surjective_floerSobolevOperator_iff hω hH₃ hHper hJ hJper
    hJc hL hx hnd hx hnd le_rfl ENNReal.ofNat_ne_top hq hqt).1 hbij.surjective⟩

/-- **A regular connecting trajectory on `W^{1,q}`.** Let `ω = Im ⟪·, ·⟫`, let the Hamiltonian `H`
be one-periodic and jointly `C³` with globally Lipschitz suspended vector field, and let `J` be a
one-periodic, jointly `C²` family of structures compatible with `ω`. Let `v` be a connecting
trajectory in `K` from the nondegenerate orbit `y₀` to the nondegenerate orbit `y₁` whose
linearized operator on `W^{1,2}` is onto. Then for every `2 ≤ q < ∞` its linearized operator on
`W^{1,q}` is onto, and its kernel has dimension `deg y₁ - deg y₀`. -/
theorem surjective_floerSobolevOperator_and_finrank_ker_eq (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    {hH₂ : ContDiff ℝ 2 (uncurry H)} {y₀ y₁ : ω.periodicOrbitsIn H K}
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y₀.val 0))
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y₁.val 0))
    {v : ℝ × ℝ → F} (hv : ω.IsConnectingTrajectory H J K y₀ y₁ v)
    (hs : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) :
    Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v) ∧
    (Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker : ℤ) = floerDegree hH₂ y₁ - floerDegree hH₂ y₀ := by
  refine ⟨(hv.surjective_floerSobolevOperator_iff hω hH hHper hJ hJper hJc hL
    (periodicOrbitsIn.hasDerivAt y₀) hnd₀ (periodicOrbitsIn.hasDerivAt y₁) hnd₁ le_rfl
    ENNReal.ofNat_ne_top hq hqt).1 hs, ?_⟩
  have hker := hv.finrank_ker_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub_of_two_le hω hH
    hHper hJ hJper hJc hL (periodicOrbitsIn.hasDerivAt y₀) hnd₀ (periodicOrbitsIn.hasDerivAt y₁)
    hnd₁ hs hq hqt
  rw [← intCast_floerDegree hH₂ hL y₀ hnd₀, ← intCast_floerDegree hH₂ hL y₁ hnd₁] at hker
  exact_mod_cast hker

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)} {q : ℝ≥0∞} [Fact (1 ≤ q)]

include hω hH hHper hJ hJper hJc hnd hreg

/-- **Reflected regular trajectories at every exponent.** Let `ω = Im ⟪·, ·⟫`, let `H` be
one-periodic and jointly `C³` with globally Lipschitz suspended vector field, let `J` be
one-periodic, jointly `C²` and compatible with `ω`, and let all one-periodic orbits in `K` be
nondegenerate. Suppose that the linearized operators on `W^{1,2}` of the nonstationary connecting
trajectories in `K` are onto, and let `g` be a connecting trajectory in `K` between different orbits
`x` and `y`. Then for every `2 ≤ q < ∞` the linearized operator on `W^{1,q}` of the reflected
trajectory `z ↦ g(-z)`, for the reversed data `(-H(-t), J(-t))`, is onto, with a kernel of dimension
`deg y - deg x`. -/
theorem surjective_floerSobolevOperator_comp_neg_and_finrank_ker_eq (hq : 2 ≤ q) (hqt : q ≠ ∞)
    {x y : ω.periodicOrbitsIn H K} (hxy : x ≠ y) {g : ℝ × ℝ → F}
    (hg : ω.IsConnectingTrajectory H J K x y g) :
    Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)) ∧
    (Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J (-w.2) y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) fun z ↦ g (-z)).ker : ℤ) =
      floerDegree hH₂ y - floerDegree hH₂ x := by
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hnd' := ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hH₂
    hHper hnd
  -- The reversed orbits, whose degrees are the opposites of the degrees of the orbits.
  let rev (w : ω.periodicOrbitsIn H K) : ω.periodicOrbitsIn (fun t x ↦ -H (-t) x) K :=
    ⟨fun t ↦ w.val (-t), mem_periodicOrbitsIn.2 ⟨(periodicOrbitsIn.periodic w).comp_neg,
      ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField
        (periodicOrbitsIn.hasDerivAt w), fun t ↦ periodicOrbitsIn.apply_mem w (-t)⟩⟩
  have hndr (w : ω.periodicOrbitsIn H K) := hnd' _ (periodicOrbitsIn.periodic (rev w))
    (periodicOrbitsIn.hasDerivAt (rev w)) (periodicOrbitsIn.apply_mem (rev w))
  have hdeg (w : ω.periodicOrbitsIn H K) :
      (floerDegree hH₂.uncurry_neg_comp_neg (rev w) : ℝ) = -floerDegree hH₂ w :=
    (intCast_floerDegree _ hL' (rev w) (hndr w)).trans
      (orbitConleyZehnderIndex_comp_neg_eq_neg_floerDegree hH₂ hHper hL w (hnd _
        (periodicOrbitsIn.periodic w) (periodicOrbitsIn.hasDerivAt w)
        (periodicOrbitsIn.apply_mem w)))
  have hne : rev y ≠ rev x := fun h ↦ hxy <| Subtype.ext <| funext fun t ↦ by
    simpa [rev] using (congrFun (congrArg Subtype.val h) (-t)).symm
  have hg' : ω.IsConnectingTrajectory (fun t x ↦ -H (-t) x) (fun t ↦ J (-t)) K (rev y) (rev x)
      fun z ↦ g (-z) := hg.comp_neg hHper
  obtain ⟨hs, hk⟩ := surjective_floerSobolevOperator_and_finrank_ker_eq (H := fun t x ↦ -H (-t) x)
    (J := fun t ↦ J (-t)) hω hH.uncurry_neg_comp_neg (fun t ↦ by simp only [neg_add', hHper.sub_eq])
    (hJ.comp (contDiff_fst.neg.prodMk contDiff_snd)) hJper.comp_neg (fun t ↦ hJc (-t)) hL'
    (hH₂ := hH₂.uncurry_neg_comp_neg) (hndr y) (hndr x) hg'
    (hg'.surjective_floerSobolevOperator_of_neg_comp_neg
      (hg'.exists_apply_ne_apply_zero fun h ↦ hne (Subtype.ext h)) hHper hJper hreg) hq hqt
  refine ⟨hs, hk.trans (Int.cast_injective (α := ℝ) ?_)⟩
  push_cast
  rw [hdeg, hdeg]
  ring

end TauCeti.SymplecticForm
