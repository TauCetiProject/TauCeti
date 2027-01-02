/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basis
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Propagator
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.Module.Exp
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic

/-!
# The quadratic Hamiltonian `a ‖z‖²` and the index of the origin

Let `G` be a complex inner product space of complex dimension `n`, a real symplectic vector space
for the form `ω = Im ⟪·, ·⟫_ℂ` (`TauCeti.imInnerSymplecticForm`); for `G = ℂⁿ` this is the
standard symplectic space `(ℝ²ⁿ, Σ dqⱼ ∧ dpⱼ)`. With the convention `ι_{X_H} ω = dH`, the
quadratic Hamiltonian `H(z) = a ‖z‖²` has the linear Hamiltonian vector field `X_H(z) = -2 a i z`
(`TauCeti.hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq`), so its evolution from time
`s` to time `t` multiplies every vector by the unit complex number `e^{-2 i a (t - s)}`
(`TauCeti.timeDependentHamiltonianFlow_mul_norm_sq`). Hence:

* **One-periodic orbits.** A point `z` is fixed by the time-one map exactly when `z = 0` or
  `a ∈ π ℤ` (`TauCeti.isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff`). For `a ∉ π ℤ` the
  only one-periodic orbit is the constant orbit at the origin
  (`TauCeti.fixedPoints_timeDependentHamiltonianFlow_mul_norm_sq_eq_singleton`,
  `TauCeti.periodicOrbitsIn_mul_norm_sq_subset_singleton`), while for
  `a ∈ π ℤ` every point lies on a one-periodic orbit
  (`TauCeti.fixedPoints_timeDependentHamiltonianFlow_mul_norm_sq_eq_univ`).
* **Nondegeneracy.** The time-one map is the complex scalar `e^{-2 i a}`, so on a nonzero space the
  origin is a nondegenerate fixed point exactly when `a ∉ π ℤ`
  (`TauCeti.isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero_iff`).
* **The index.** The linearized flow along the constant orbit at `0` is the path
  `t ↦ e^{-2 i a t}`, `t ∈ [0, 1]`. In the symplectic basis `(i e, e)` of an orthonormal basis `e`
  (`OrthonormalBasis.imInnerSymplecticBasis`), in which `ω` has the matrix `J`, its matrices are
  the realified diagonal unitary matrices `diag (e^{2 i a t})`, the conjugate, since multiplication
  by `i` sends `i eⱼ` to `-eⱼ`. Their Conley–Zehnder index is given by
  `TauCeti.GLSymplectic.conleyZehnderIndex_map_ofUnitary_eq_neg_sum_of_diagonal`. So the
  Conley–Zehnder index of the orbit (`TauCeti.SymplecticForm.orbitConleyZehnderIndex`) is
  `-n (⌊a / π⌋ + ⌈a / π⌉)` (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq`), that is
  `-n (2 k + 1)` for `k π < a < (k + 1) π`
  (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`): it is constant between consecutive
  multiples of `π` and drops by `2 n` across each of them. For `a ∉ π ℤ` every one-periodic orbit
  is the origin, so every one-periodic orbit has index `-n (2 ⌊a / π⌋ + 1)`
  (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_periodic`).
* **The index in the coordinates of `ℂⁿ`.** In the real basis `(e, i e)`, the real and imaginary
  parts of the coordinates, `ω` has the matrix `-J`
  (`OrthonormalBasis.toMatrix_reindex_sumComm_imInnerSymplecticForm`) and the matrices of the
  linearized flow are the realified `diag (e^{-2 i a t})` themselves. Their index is
  `n (⌊a / π⌋ + ⌈a / π⌉)`
  (`TauCeti.conleyZehnderIndex_eq_of_toMatrix_fderiv_timeDependentHamiltonianFlow_mul_norm_sq`).
  This is the convention in which a nondegenerate critical point of a small Hamiltonian has index
  `n - ind` (`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`), the
  grading convention `CZ = n - ind` of Hamiltonian Floer homology, and in it the index of the
  origin rises by `2 n` each time the slope crosses a multiple of `π`.

For small `a > 0` the origin is a nondegenerate minimum of `H`, and the two values `-n` and `n`
are the two conventions `ind - n` and `n - ind` of
`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_sigNeg_sub` and
`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`. For `a = 1 / 2`,
the harmonic oscillator `(‖q‖² + ‖p‖²) / 2`, the time-one map is multiplication by `e^{-i}`,
whose only fixed point is the nondegenerate origin.

These are the Hamiltonians that compute the symplectic homology of the ball. The unit ball
`D²ⁿ ⊆ ℂⁿ` is a Liouville domain whose completion is `ℂⁿ`, with radial coordinate `‖z‖²` outside
the ball (`TauCeti.liouvilleRadialCoordinate_closedBall`), so `a ‖z‖²` is linear at infinity with
slope `a` (`TauCeti.isLinearAtInfinity_mul_norm_sq`), and the closed Reeb orbits of the boundary
sphere, the Hopf circles and their multiples, have the periods `k π`. Symplectic homology is the
direct limit over the slope: for a slope outside `π ℤ` the only generator is the origin, and as the
slope grows its degree leaves every bounded window, which is why `SH_*(D²ⁿ) = 0`.

## Main results

* `TauCeti.hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq`: `X_{a ‖z‖²}(z) = -2 a i z`,
  a linear vector field, its own derivative
  (`TauCeti.fderiv_hamiltonianVectorField_mul_norm_sq`).
* `TauCeti.timeDependentHamiltonianFlow_mul_norm_sq`: its evolution is `z ↦ e^{-2 i a (t - s)} z`,
  with derivative `TauCeti.fderiv_timeDependentHamiltonianFlow_mul_norm_sq`.
* `TauCeti.isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff`: the fixed points of the
  evolution.
* `TauCeti.periodicOrbitsIn_mul_norm_sq` and `TauCeti.subsingleton_periodicOrbitsIn_mul_norm_sq`:
  for `a ∉ π ℤ` the constant orbit at the origin is the only one-periodic orbit with values in a set
  containing the origin, and there is at most one with values in any set
  (`TauCeti.fintypePeriodicOrbitsInMulNormSq` is the resulting `Fintype` structure). An orbit in
  `B` at one non-resonant slope puts the origin in `B`, hence on the orbits of every slope
  (`TauCeti.zero_mem_periodicOrbitsIn_mul_norm_sq`).
* `TauCeti.isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero`: the origin is
  nondegenerate when `a (t - s) ∉ π ℤ`, on every space, including the zero space.
* `TauCeti.isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero_iff`: the origin
  is nondegenerate exactly when `a (t - s) ∉ π ℤ`.
* `TauCeti.isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero`: the
  origin is nondegenerate for the time-one map of `(c / 2) ‖z‖²` when `c ∉ 2π ℤ`.
* `TauCeti.orbitConleyZehnderIndex_mul_norm_sq`: the Conley–Zehnder index of the origin is
  `-n (⌊a / π⌋ + ⌈a / π⌉)`.
* `TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_periodic`: every one-periodic orbit, for
  `a ∉ π ℤ`, has index `-n (2 ⌊a / π⌋ + 1)`.
* `TauCeti.conleyZehnderIndex_eq_of_toMatrix_fderiv_timeDependentHamiltonianFlow_mul_norm_sq`:
  in the coordinates of `ℂⁿ` it is `n (⌊a / π⌋ + ⌈a / π⌉)`.
* `TauCeti.not_hasEigenvalue_dysonSeriesLeft_const_mul_I` and
  `TauCeti.conleyZehnderIndex_propagatorPath_const_mul_I`: the constant loop `-2 a i`, the
  linearization of the vector field of `a ‖z‖²`, is nondegenerate for `a ∉ π ℤ`, and its propagator
  has Conley–Zehnder index `-n (2 k + 1)` for `k π < a < (k + 1) π`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (the symplectic homology of the ball).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Section 2.4 (the Conley–Zehnder index).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3 (the grading of Floer homology).
-/

public section

noncomputable section

open Complex Function Matrix Module
open scoped InnerProductSpace NNReal Manifold

namespace TauCeti

/- The real inner product `Re ⟪·, ·⟫_ℂ` of a complex inner product space is not a global instance
in Mathlib; it is used here to differentiate `‖z‖²`. -/
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-! ### The vector field and the evolution -/

/-- The Hamiltonian vector field of `a ‖z‖²` is `-2 a` times multiplication by `i`, as a
real-linear map. -/
private theorem hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq_eq_smul (a : ℝ) :
    (imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) =
      ⇑((-(2 * a)) •
        (AlmostComplexStructure.ofComplexModule G).toLinearMap.toContinuousLinearMap) := by
  have h := SymplecticForm.hamiltonianVectorField_div_two_mul_norm_sq
    (imInnerSymplecticForm_apply_ofComplexModule_eq_inner (E := G)) (2 * a)
  have hH : (fun y : G ↦ 2 * a / 2 * ‖y‖ ^ 2) = fun y ↦ a * ‖y‖ ^ 2 := by
    funext y
    ring
  rwa [hH] at h

/-- **The Hamiltonian vector field of `a ‖z‖²`.** For the symplectic form `Im ⟪·, ·⟫_ℂ` and the
convention `ι_{X_H} ω = dH`, the quadratic Hamiltonian `a ‖z‖²` has the linear vector field
`X(z) = -2 a i z`, which turns every complex line clockwise when `a > 0`. -/
theorem hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq (a : ℝ) :
    (imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) =
      fun z ↦ ((-2 * a : ℝ) * I : ℂ) • z := by
  rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq_eq_smul]
  funext z
  simp [AlmostComplexStructure.ofComplexModule_apply, mul_smul, ← Complex.coe_smul]

/-- The Hamiltonian vector field `-2 a i z` of `a ‖z‖²` is linear, so it is its own derivative. -/
theorem fderiv_hamiltonianVectorField_mul_norm_sq (a : ℝ) (y : G) :
    fderiv ℝ ((imInnerSymplecticForm G).hamiltonianVectorField fun y ↦ a * ‖y‖ ^ 2) y =
      (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ G := by
  have h : (imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) =
      ⇑((((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ G) := by
    rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    ext
    simp
  rw [h, ContinuousLinearMap.fderiv]

/-- The constant loop at the origin is a one-periodic orbit of `a ‖z‖²`: the vector field vanishes
there. -/
theorem hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (a t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (0 : G))
      ((imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) 0) t := by
  rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simpa using hasDerivAt_const t (0 : G)

/-- The time suspension of the Hamiltonian vector field of `a ‖z‖²` is Lipschitz with constant
`2 |a|`, so its evolution is defined for all times. -/
theorem lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (a : ℝ) :
    LipschitzWith (2 * ‖a‖₊)
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2) := by
  refine (imInnerSymplecticForm G).lipschitzWith_timeDependentHamiltonianSuspension_const _ ?_
  rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  convert lipschitzWith_smul (β := G) ((-2 * a : ℝ) * I : ℂ) using 1
  ext
  simp

/-- **The evolution of `a ‖z‖²` is a rotation.** For the symplectic form `Im ⟪·, ·⟫_ℂ`, the
Hamiltonian evolution of `a ‖z‖²` from time `s` to time `t` is multiplication by the unit complex
number `e^{-2 i a (t - s)}`. -/
@[simp]
theorem timeDependentHamiltonianFlow_mul_norm_sq (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) (z : G) :
    (imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ a * ‖y‖ ^ 2) hX s t z =
      exp ((-2 * a * (t - s) : ℝ) * I) • z := by
  have hy (r : ℝ) : HasDerivAt (fun r : ℝ ↦ exp ((-2 * a * (r - s) : ℝ) * I) • z)
      ((imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2)
        (exp ((-2 * a * (r - s) : ℝ) * I) • z)) r := by
    rw [hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
    have hθ : HasDerivAt (fun r : ℝ ↦ ((-2 * a * (r - s) : ℝ) : ℂ) * I)
        (((-2 * a : ℝ) : ℂ) * I) r := by
      have := (((hasDerivAt_id r).sub_const s).const_mul (-2 * a)).ofReal_comp.mul_const I
      simpa using this
    convert hθ.cexp.smul_const z using 1
    dsimp only
    rw [smul_smul, mul_comm]
  have h := (imInnerSymplecticForm G).eq_timeDependentHamiltonianFlow _ hX hy s t
  have hs : exp ((-2 * a * (s - s) : ℝ) * I) • z = z := by simp
  rw [hs] at h
  exact h.symm

/-- The evolution of `a ‖z‖²` from time `s` to time `t` is the real-linear map of multiplication
by `e^{-2 i a (t - s)}`. -/
private theorem timeDependentHamiltonianFlow_mul_norm_sq_eq_lsmul (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) :
    (imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ a * ‖y‖ ^ 2) hX s t =
      ⇑(ContinuousLinearMap.lsmul ℝ ℂ (exp ((-2 * a * (t - s) : ℝ) * I)) : G →L[ℝ] G) := by
  funext z
  rw [timeDependentHamiltonianFlow_mul_norm_sq, ContinuousLinearMap.lsmul_apply]

/-- **The linearized evolution of `a ‖z‖²`.** At every point, the derivative of the evolution of
`a ‖z‖²` from time `s` to time `t` is multiplication by `e^{-2 i a (t - s)}`. -/
theorem fderiv_timeDependentHamiltonianFlow_mul_norm_sq (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) (z : G) :
    fderiv ℝ ((imInnerSymplecticForm G).timeDependentHamiltonianFlow
        (fun _ y ↦ a * ‖y‖ ^ 2) hX s t) z =
      ContinuousLinearMap.lsmul ℝ ℂ (exp ((-2 * a * (t - s) : ℝ) * I)) := by
  rw [timeDependentHamiltonianFlow_mul_norm_sq_eq_lsmul, ContinuousLinearMap.fderiv]

/-! ### One-periodic orbits and their nondegeneracy -/

/-- **The fixed points of the evolution of `a ‖z‖²`.** A point `z` is fixed by the evolution of
`a ‖z‖²` from time `s` to time `t` exactly when `z = 0` or `a (t - s)` is a multiple of `π`. -/
theorem isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) {z : G} :
    IsFixedPt ((imInnerSymplecticForm G).timeDependentHamiltonianFlow
        (fun _ y ↦ a * ‖y‖ ^ 2) hX s t) z ↔
      z = 0 ∨ ∃ k : ℤ, a * (t - s) = k * Real.pi := by
  set θ : ℝ := -2 * a * (t - s)
  have hsub : exp (θ * I) • z - z = (exp (θ * I) - 1) • z := by rw [sub_smul, one_smul]
  rw [IsFixedPt, timeDependentHamiltonianFlow_mul_norm_sq, ← sub_eq_zero, hsub, smul_eq_zero,
    sub_eq_zero, Complex.exp_eq_one_iff, or_comm]
  -- `e^{θ i} = 1` exactly when `θ = 2 π n`, and `θ = -2 a (t - s)`.
  refine or_congr_right ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
  · have hn' : ((θ : ℂ) - 2 * n * Real.pi) * I = 0 := by rw [sub_mul, hn]; ring
    have h := sub_eq_zero.1 ((mul_eq_zero.1 hn').resolve_right I_ne_zero)
    have hθ : θ = 2 * n * Real.pi := by exact_mod_cast h
    push_cast
    linarith
  · have hk' : (a : ℂ) * ((t : ℂ) - s) = k * Real.pi := by exact_mod_cast hk
    simp only [θ]
    push_cast
    linear_combination (-2 * I) * hk'

/-- **The only one-periodic orbit is the origin.** If `a (t - s)` is not a multiple of `π`, the
evolution of `a ‖z‖²` from time `s` to time `t` fixes only the origin. -/
theorem fixedPoints_timeDependentHamiltonianFlow_mul_norm_sq_eq_singleton {a : ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    {s t : ℝ} (h : ∀ k : ℤ, a * (t - s) ≠ k * Real.pi) :
    fixedPoints ((imInnerSymplecticForm G).timeDependentHamiltonianFlow
      (fun _ y ↦ a * ‖y‖ ^ 2) hX s t) = {0} := by
  ext z
  rw [mem_fixedPoints, isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff,
    Set.mem_singleton_iff]
  exact or_iff_left fun ⟨k, hk⟩ ↦ h k hk

/-- **The one-periodic orbits of `a ‖z‖²`.** If `a` is not a multiple of `π`, every one-periodic
orbit of `a ‖z‖²` is the constant orbit at the origin. The set `B` need not contain the origin; if
it does not, there are no orbits in `B`. -/
theorem periodicOrbitsIn_mul_norm_sq_subset_singleton {a : ℝ} (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    {B : Set G} :
    (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B ⊆ {0} := fun _ hx ↦
  SymplecticForm.eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
    (imInnerSymplecticForm_apply_ofComplexModule_eq_inner (E := G)) ha
    (SymplecticForm.mem_periodicOrbitsIn.1 hx).2.1 (SymplecticForm.mem_periodicOrbitsIn.1 hx).1

/-- **At a slope in `π ℤ` every orbit is periodic.** If `a (t - s)` is a multiple of `π`, the
evolution of `a ‖z‖²` from time `s` to time `t` is the identity, and fixes every point. -/
theorem fixedPoints_timeDependentHamiltonianFlow_mul_norm_sq_eq_univ {a : ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    {s t : ℝ} (h : ∃ k : ℤ, a * (t - s) = k * Real.pi) :
    fixedPoints ((imInnerSymplecticForm G).timeDependentHamiltonianFlow
      (fun _ y ↦ a * ‖y‖ ^ 2) hX s t) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    (isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff a hX s t).2 (.inr h)

/-- A vector is fixed by the derivative of the evolution of `a ‖z‖²` at the origin exactly when
it is fixed by the evolution, which is linear. -/
private theorem isFixedPt_mfderiv_timeDependentHamiltonianFlow_mul_norm_sq_iff (a : ℝ)
    {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) (v : G) :
    mfderiv 𝓘(ℝ, G) 𝓘(ℝ, G)
        ((imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ a * ‖y‖ ^ 2) hX s t)
        0 v = v ↔
      v = 0 ∨ ∃ k : ℤ, a * (t - s) = k * Real.pi := by
  have hD := ((imInnerSymplecticForm G).differentiable_timeDependentHamiltonianFlow hX
    (contDiff_uncurry_mul_norm_sq ℂ a) s t 0).hasFDerivAt
  have hfix := isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff a hX s t (z := v)
  rw [timeDependentHamiltonianFlow_mul_norm_sq_eq_lsmul] at hfix
  rw [hD.hasMFDerivAt.mfderiv, fderiv_timeDependentHamiltonianFlow_mul_norm_sq]
  exact hfix

/-- **The origin is nondegenerate off the resonances.** If `a (t - s)` is not a multiple of `π`,
the origin is a nondegenerate fixed point of the evolution of `a ‖z‖²` from time `s` to time `t`:
the evolution is multiplication by `e^{-2 i a (t - s)} ≠ 1`, which fixes no nonzero vector. No
`Nontrivial` assumption is needed, so this also applies on the zero space. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    {s t : ℝ} (h : ∀ k : ℤ, a * (t - s) ≠ k * Real.pi) :
    IsNondegenerateFixedPt 𝓘(ℝ, G)
      ((imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ a * ‖y‖ ^ 2) hX s t)
      0 :=
  isNondegenerateFixedPt_iff.2
  ⟨(isFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_iff a hX s t).2 (.inl rfl),
    ((imInnerSymplecticForm G).differentiable_timeDependentHamiltonianFlow hX
      (contDiff_uncurry_mul_norm_sq ℂ a) s t
        0).hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    fun v hv ↦ ((isFixedPt_mfderiv_timeDependentHamiltonianFlow_mul_norm_sq_iff a hX s t v).1
      hv).resolve_right fun ⟨k, hk⟩ ↦ h k hk⟩

/-- **Nondegeneracy of the origin.** On a nonzero complex inner product space, the origin is a
nondegenerate fixed point of the evolution of `a ‖z‖²` from time `s` to time `t` exactly when
`a (t - s)` is not a multiple of `π`: the evolution is multiplication by `e^{-2 i a (t - s)}`, which
fixes a nonzero vector exactly when this scalar is `1`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero_iff [Nontrivial G]
    (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    (s t : ℝ) :
    IsNondegenerateFixedPt 𝓘(ℝ, G)
        ((imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ a * ‖y‖ ^ 2) hX s t)
        0 ↔
      ∀ k : ℤ, a * (t - s) ≠ k * Real.pi := by
  refine ⟨fun h k hk ↦ ?_,
    isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero a hX⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : G)
  exact hv ((isNondegenerateFixedPt_iff.1 h).2.2 v
    ((isFixedPt_mfderiv_timeDependentHamiltonianFlow_mul_norm_sq_iff a hX s t v).2 (.inr ⟨k, hk⟩)))

/-- **The origin is nondegenerate for a non-resonant rate.** For `c` not a multiple of `2π`, the
origin is a nondegenerate fixed point of the time-one map of `(c / 2) ‖y‖²`, which is
multiplication by `e^{-i c} ≠ 1`. -/
theorem isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero {c : ℝ}
    {K : ℝ≥0} (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ c / 2 * ‖y‖ ^ 2))
    (hc : ∀ k : ℤ, c ≠ 2 * Real.pi * k) :
    IsNondegenerateFixedPt 𝓘(ℝ, G)
      ((imInnerSymplecticForm G).timeDependentHamiltonianFlow (fun _ y ↦ c / 2 * ‖y‖ ^ 2) hX 0 1)
      0 :=
  isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (c / 2) hX
    fun k hk ↦ hc k (by linarith)

/-- **The generators at a non-resonant slope.** For `a ∉ π ℤ` the constant orbit at the origin is
the only one-periodic orbit of `a ‖z‖²` with values in a set `B` containing the origin. -/
theorem periodicOrbitsIn_mul_norm_sq {a : ℝ} {B : Set G}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hB : 0 ∈ B) :
    (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨SymplecticForm.mem_periodicOrbitsIn.2 ⟨fun _ ↦ rfl,
    hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq a, fun _ ↦ hB⟩, fun x hx ↦ ?_⟩
  obtain ⟨hper, hx, -⟩ := SymplecticForm.mem_periodicOrbitsIn.1 hx
  exact SymplecticForm.eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
    imInnerSymplecticForm_apply_ofComplexModule_eq_inner ha hx hper

/-- At a non-resonant slope there is at most one generator. -/
theorem subsingleton_periodicOrbitsIn_mul_norm_sq {a : ℝ} {B : Set G}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) :
    Subsingleton ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :=
  Set.subsingleton_coe _ |>.2 <| (Set.subsingleton_singleton (a := (0 : ℝ → G))).anti <|
    (SymplecticForm.periodicOrbitsIn_mono (Set.subset_univ B)).trans
      (periodicOrbitsIn_mul_norm_sq ha (Set.mem_univ 0)).subset

/-- **An orbit at a non-resonant slope puts the origin on every slope.** If `a ∉ π ℤ` and `B`
contains a one-periodic orbit of `a ‖z‖²`, that orbit is the origin, so the constant orbit at the
origin is a one-periodic orbit of `a' ‖z‖²` with values in `B`, for every slope `a'`. -/
theorem zero_mem_periodicOrbitsIn_mul_norm_sq {a a' : ℝ} {B : Set G} {x : ℝ → G}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hx : x ∈ (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :
    (0 : ℝ → G) ∈ (imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a' * ‖y‖ ^ 2) B := by
  have hB : x 0 ∈ B := (SymplecticForm.mem_periodicOrbitsIn.1 hx).2.2 0
  rw [Set.mem_singleton_iff.1 (periodicOrbitsIn_mul_norm_sq_subset_singleton ha hx)] at hB
  exact SymplecticForm.mem_periodicOrbitsIn.2
    ⟨fun _ ↦ rfl, hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq a', fun _ ↦ hB⟩

/-- The `Fintype` structure on the set of one-periodic orbits of `a ‖z‖²` at a non-resonant slope,
where there is at most one. It depends on the hypothesis on `a`, so it is not an instance. -/
abbrev fintypePeriodicOrbitsInMulNormSq {a : ℝ} {B : Set G}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) :
    Fintype ((imInnerSymplecticForm G).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :=
  haveI := subsingleton_periodicOrbitsIn_mul_norm_sq (G := G) (B := B) ha
  Fintype.ofFinite _

/-! ### The Conley–Zehnder index of the origin -/

/-- **The Conley–Zehnder index of the origin for `a ‖z‖²`.** On a complex inner product space of
complex dimension `n` with the symplectic form `Im ⟪·, ·⟫_ℂ`, the constant orbit at the origin of
the quadratic Hamiltonian `a ‖z‖²` has Conley–Zehnder index `-n (⌊a / π⌋ + ⌈a / π⌉)`, read in
symplectic bases, in which `ω` has the matrix `J`. Its linearized flow is `t ↦ e^{-2 i a t}`: for
`a > 0` the start `t = 0` contributes `-n`, each multiple of `π` in `(0, a)` contributes `-2 n`,
and a multiple equal to `a` contributes `-n`; for `a < 0` the signs are reversed, and the index
is `0` at `a = 0`. -/
theorem orbitConleyZehnderIndex_mul_norm_sq (a : ℝ)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm G).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : G)) =
      -(finrank ℂ G : ℝ) * (⌊a / Real.pi⌋ + ⌈a / Real.pi⌉ : ℤ) := by
  set ω := imInnerSymplecticForm G
  set e := stdOrthonormalBasis ℂ G
  have hb := e.toMatrix_imInnerSymplecticForm
  have hx : Continuous fun _ : ℝ ↦ (0 : G) := continuous_const
  -- The linearized flow along the origin is multiplication by `e^{-2 i a t}`.
  have hΨ (t : unitInterval) : ω.linearizedFlowPath hH hx t =
      ContinuousLinearMap.lsmul ℝ ℂ (exp ((-2 * a * t : ℝ) * I)) := by
    rw [SymplecticForm.linearizedFlowPath_apply]
    simp only [ω, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq_eq_smul,
      ContinuousLinearMap.fderiv, dysonSeriesLeft_const, smul_smul,
      AlmostComplexStructure.exp_smul_ofComplexModule]
    rw [show (t : ℝ) * -(2 * a) = -2 * a * t by ring]
  -- In the symplectic basis `(i e, e)` its matrices are the realified `diag (e^{2 i a t})`, the
  -- conjugates of the complex matrices.
  have hmat (t : unitInterval) : ω.matrixPath hb (ω.linearizedFlowPath hH hx)
      (ω.apply_linearizedFlowPath_apply hH hx) t =
        (diagonalExpPath (Fin (finrank ℂ G)) (2 * a)).map GLSymplectic.continuous_ofUnitary t := by
    have hconj : starRingEnd ℂ (exp ((-2 * a * t : ℝ) * I)) = exp ((2 * a * t : ℝ) * I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
    refine Subtype.ext (Units.ext ?_)
    rw [SymplecticForm.matrixPath_apply, SymplecticForm.coe_toGLSymplectic, hΨ t,
      e.toMatrix_imInnerSymplecticBasis_lsmul, hconj, Path.map_coe, Function.comp_apply,
      GLSymplectic.coe_ofUnitary, coe_diagonalExpPath_apply]
  have h2 : 2 * a / (2 * Real.pi) = a / Real.pi := mul_div_mul_left _ _ two_ne_zero
  rw [SymplecticForm.orbitConleyZehnderIndex_def, ω.conleyZehnderIndex_eq hb,
    GLSymplectic.conleyZehnderIndex_congr _ _ hmat,
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath, h2, Fintype.card_fin]

/-- **The index jumps by `2 n` at each multiple of `π`.** For `k π < a < (k + 1) π`, the constant
orbit at the origin of `a ‖z‖²` has Conley–Zehnder index `-n (2 k + 1)`, where `n` is the complex
dimension. -/
theorem orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo {a : ℝ} {k : ℤ}
    (ha : a ∈ Set.Ioo (k * Real.pi) ((k + 1) * Real.pi))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm G).orbitConleyZehnderIndex hH
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : G)) =
      -(finrank ℂ G : ℝ) * (2 * k + 1) := by
  have h₁ : k < a / Real.pi := by rw [lt_div_iff₀ Real.pi_pos]; exact ha.1
  have h₂ : a / Real.pi < k + 1 := by rw [div_lt_iff₀ Real.pi_pos]; exact ha.2
  have hfloor : ⌊a / Real.pi⌋ = k := Int.floor_eq_iff.2 ⟨h₁.le, h₂⟩
  have hceil : ⌈a / Real.pi⌉ = k + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by
    push_cast; exact h₂.le⟩
  rw [orbitConleyZehnderIndex_mul_norm_sq, hfloor, hceil]
  push_cast
  ring

/-- **The index of a one-periodic orbit of `a ‖z‖²`.** For a slope `a` that is not a multiple of
`π`, a one-periodic orbit `γ` of the quadratic Hamiltonian `a ‖z‖²` on a complex inner product space
of complex dimension `n`, with the symplectic form `Im ⟪·, ·⟫_ℂ`, has Conley–Zehnder index
`-n (2 ⌊a / π⌋ + 1)`: it is the constant orbit at the origin. -/
theorem orbitConleyZehnderIndex_mul_norm_sq_of_periodic {a : ℝ}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : G) ↦ a * ‖y‖ ^ 2)) {γ : ℝ → G}
    (hγ : ∀ t, HasDerivAt γ
      ((imInnerSymplecticForm G).hamiltonianVectorField (fun y ↦ a * ‖y‖ ^ 2) (γ t)) t)
    (hper : Periodic γ 1) :
    (imInnerSymplecticForm G).orbitConleyZehnderIndex hH
        (continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt) =
      -(finrank ℂ G : ℝ) * (2 * ⌊a / Real.pi⌋ + 1 : ℤ) := by
  obtain rfl := SymplecticForm.eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
    imInnerSymplecticForm_apply_ofComplexModule_eq_inner ha hγ hper
  refine (orbitConleyZehnderIndex_mul_norm_sq a hH).trans ?_
  rw [ceil_div_eq_floor_div_add_one Real.pi_ne_zero fun k hk ↦ ha k (hk.trans (mul_comm _ _))]
  congr 2
  ring

/-- **The index of the origin in the coordinates of `ℂⁿ`.** Let `e` be an orthonormal basis of a
complex inner product space indexed by `ι`, and read the linearized evolutions of `a ‖z‖²` at the
origin as matrices in the real basis `(e, i e)`, in which `Im ⟪·, ·⟫_ℂ` has the matrix `-J`
(`OrthonormalBasis.toMatrix_reindex_sumComm_imInnerSymplecticForm`). Every path of symplectic
matrices made of them has Conley–Zehnder index `n (⌊a / π⌋ + ⌈a / π⌉)`, with `n = card ι`. This is
the convention in which the constant orbit at a nondegenerate critical point of a small Hamiltonian
has index `n - ind` (`TauCeti.SymplecticForm.eventually_conleyZehnderIndex_eq_card_sub_morseIndex`);
in it the index of the origin rises by `2 n` each time `a` crosses a multiple of `π`. -/
theorem conleyZehnderIndex_eq_of_toMatrix_fderiv_timeDependentHamiltonianFlow_mul_norm_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ G) (a : ℝ) {K : ℝ≥0}
    (hX : LipschitzWith K
      ((imInnerSymplecticForm G).timeDependentHamiltonianSuspension fun _ y ↦ a * ‖y‖ ^ 2))
    {A B : GLSymplectic ι ℝ} (γ : Path A B)
    (hγ : ∀ t : unitInterval, ((γ t : GL (ι ⊕ ι) ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) =
      LinearMap.toMatrix (e.imInnerSymplecticBasis.reindex (Equiv.sumComm ι ι))
        (e.imInnerSymplecticBasis.reindex (Equiv.sumComm ι ι))
        (fderiv ℝ ((imInnerSymplecticForm G).timeDependentHamiltonianFlow
          (fun _ y ↦ a * ‖y‖ ^ 2) hX 0 t) 0)) :
    GLSymplectic.conleyZehnderIndex γ = Fintype.card ι * (⌊a / Real.pi⌋ + ⌈a / Real.pi⌉ : ℤ) := by
  -- In the basis `(e, i e)` the linearized evolutions are the realified `diag (e^{-2 i a t})`.
  have hmat (t : unitInterval) :
      γ t = (diagonalExpPath ι (-2 * a)).map GLSymplectic.continuous_ofUnitary t := by
    refine Subtype.ext (Units.ext ?_)
    rw [hγ t, fderiv_timeDependentHamiltonianFlow_mul_norm_sq, sub_zero,
      e.toMatrix_reindex_sumComm_imInnerSymplecticBasis_lsmul, Path.map_coe, Function.comp_apply,
      GLSymplectic.coe_ofUnitary, coe_diagonalExpPath_apply]
  have h2 : -2 * a / (2 * Real.pi) = -(a / Real.pi) := by
    rw [neg_mul, neg_div, mul_div_mul_left _ _ two_ne_zero]
  rw [GLSymplectic.conleyZehnderIndex_congr _ _ hmat,
    GLSymplectic.conleyZehnderIndex_map_ofUnitary_diagonalExpPath, h2, Int.floor_neg, Int.ceil_neg]
  push_cast
  ring

/-! ### The constant loop of the linearized flow -/

/-- The constant loop `-2 a i` is the linearization at the origin of the Hamiltonian vector field
of `a ‖y‖²`. -/
private theorem const_mul_I_eq_fderiv (a : ℝ) :
    (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ G =
      fderiv ℝ ((imInnerSymplecticForm G).hamiltonianVectorField fun y ↦ a * ‖y‖ ^ 2) 0 := by
  rw [fderiv_hamiltonianVectorField_mul_norm_sq]

/-- **The constant loop of `a ‖y‖²` is nondegenerate** for `a ∉ π ℤ`: the propagator of
`ζ' = -2 a i ζ` at time `1` has no eigenvalue `1`. -/
theorem not_hasEigenvalue_dysonSeriesLeft_const_mul_I {a : ℝ}
    (ha : ∀ k : ℤ, 2 * a ≠ 2 * Real.pi * k) :
    ¬ Module.End.HasEigenvalue ((dysonSeriesLeft
      (fun _ ↦ (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ G) 1 : G →L[ℝ] G) :
        G →ₗ[ℝ] G) 1 := by
  have h := (imInnerSymplecticForm G).eigenspace_linearizedFlowPath_one_eq_bot
    (contDiff_uncurry_mul_norm_sq ℂ a)
    (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq a)
    (hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq a)
    (isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero _ _ (s := 0) (t := 1)
      fun k hk ↦ ha k (by linarith))
  rw [Module.End.hasEigenvalue_iff, not_not, const_mul_I_eq_fderiv]
  simpa only [Path.target] using h

/-- **The Conley–Zehnder index of the constant loop of `a ‖y‖²`** is `-n (2 k + 1)` for
`k π < a < (k + 1) π`, where `n` is the complex dimension. -/
theorem conleyZehnderIndex_propagatorPath_const_mul_I {a : ℝ} {k : ℤ}
    (ha : a ∈ Set.Ioo (k * Real.pi) ((k + 1) * Real.pi)) :
    (imInnerSymplecticForm G).conleyZehnderIndex
        (propagatorPath (p := fun _ ↦ (((-2 * a : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ G)
          continuous_const)
        (imInnerSymplecticForm_propagatorPath_apply continuous_const
          fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero (-2 * a)) =
      -(finrank ℂ G : ℝ) * (2 * k + 1) := by
  rw [← orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo ha (contDiff_uncurry_mul_norm_sq ℂ a),
    SymplecticForm.orbitConleyZehnderIndex_def]
  exact SymplecticForm.conleyZehnderIndex_congr _ _ _ _ fun t ↦ by
    rw [propagatorPath_apply, SymplecticForm.linearizedFlowPath_apply, const_mul_I_eq_fderiv]

end TauCeti
