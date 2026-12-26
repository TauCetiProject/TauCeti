/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.ODE.Nonautonomous
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Calculus.FDeriv.Uncurry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.ODE.VariationalEquation
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Classical solutions of Hamilton–Jacobi equations by characteristics

Let `E` be a real Hilbert space and `H t : E × E → ℝ` a time-dependent Hamiltonian, a function of
the position `x` and the momentum `p`. A classical solution of the Cauchy problem

    ∂ₜu + H(t, x, ∇u) = 0,   u(t₀, ·) = u₀

is built from the solutions of Hamilton's equations `x' = ∂ₚH`, `p' = -∂ₓH` which start at time `t₀`
at the points `(y, ∇u₀(y))`. Write `(x(t, y), p(t, y))` for these characteristics and

    U(t, y) = u₀(y) + ∫ s in t₀..t, (⟪p, ∂ₚH⟫ - H)(s, x(s, y), p(s, y))

for the value they carry. The identity behind the method is

    dU = ⟪p, dx⟫ - H dt

for the pullbacks to the `(t, y)` space (`IsRegularHamiltonian.hasFDerivAt_charValue`). It says that
`⟪p, ∂_y x⟫` and `∂_y U` agree: they do at time `t₀`, and by the variational equation both have
time derivative `∂_y(⟪p, ∂ₚH⟫ - H)`. Hence, on every open set `Ω` of the `(t, y)` space on which
`(t, y) ↦ (t, x(t, y))` is injective with invertible derivative, that is, as long as the
characteristics do not cross, the function `u(t, x(t, y)) = U(t, y)` is differentiable with
`∇u = p` and `∂ₜu = -H`.

Only continuity in time is asked of `H`, so that a Hamiltonian given on a closed time interval may
be continued by its values at the endpoints. Its second derivative in `(x, p)` is supposed
bounded. For a datum with Lipschitz gradient the characteristics then do not cross for a time
which depends only on that bound and on the Lipschitz constant, uniformly in space.

## Main definitions

* `TauCeti.symplecticGradient`: the vector `(∂ₚφ, -∂ₓφ)` of a covector `φ` of `E × E`.
* `TauCeti.hamiltonianField`: the vector field of Hamilton's equations.
* `TauCeti.IsRegularHamiltonian`: the regularity in which the characteristics are defined for all
  times and are `C¹` in time and initial point.
* `TauCeti.IsRegularHamiltonian.charFlow`, `TauCeti.IsRegularHamiltonian.charMap` and
  `TauCeti.IsRegularHamiltonian.charValue`: the characteristics of a datum, their positions in
  spacetime, and the values which they carry.
* `TauCeti.IsRegularHamiltonian.solution`: the solution on the image of a set on which the
  characteristics do not cross.

## Main statements

* `TauCeti.IsRegularHamiltonian.hasFDerivAt_charValue`: the identity `dU = ⟪p, dx⟫ - H dt`.
* `TauCeti.IsRegularHamiltonian.hasFDerivAt_solution`: `∇u = p` and `∂ₜu = -H` where the
  characteristics do not cross.
* `TauCeti.IsRegularHamiltonian.contDiffOn_one_solution` and
  `TauCeti.IsRegularHamiltonian.contDiffOn_two_solution`: the solution is `C¹`, and it is `C²` over
  a set of times on which `H` is jointly `C¹`.
* `TauCeti.IsRegularHamiltonian.bijOn_charMap`: the characteristics do not cross for a uniform time
  and cover the slab.
* `TauCeti.IsRegularHamiltonian.exists_classical_solution`: a classical solution on a slab around
  the initial time.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.2.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A time-dependent Hamiltonian `H t (x, p)` whose first and second derivatives in `(x, p)` exist
and are jointly continuous in `(t, x, p)`, the second one being bounded by `K`. No differentiability
in time is asked. -/
structure IsRegularHamiltonian (H : ℝ → E × E → ℝ) (K : ℝ≥0) : Prop where
  /-- At each time `H` is `C²` in the position and the momentum. -/
  contDiff (t : ℝ) : ContDiff ℝ 2 (H t)
  /-- The second derivative in the position and the momentum is bounded by `K`. -/
  lipschitzWith_fderiv (t : ℝ) : LipschitzWith K (fderiv ℝ (H t))
  /-- `H` is jointly continuous. -/
  continuous_uncurry : Continuous fun q : ℝ × (E × E) ↦ H q.1 q.2
  /-- The first derivative in the position and the momentum is jointly continuous. -/
  continuous_fderiv : Continuous fun q : ℝ × (E × E) ↦ fderiv ℝ (H q.1) q.2
  /-- The second derivative in the position and the momentum is jointly continuous. -/
  continuous_fderiv_fderiv :
    Continuous fun q : ℝ × (E × E) ↦ fderiv ℝ (fderiv ℝ (H q.1)) q.2

/-- The covector `⟪p, dx⟫ - H(t, x, p) dt` on spacetime, at the point `z = (x, p)` of phase space:
the differential at `(t, x)` of a solution of `∂ₜu + H(t, x, ∇u) = 0` with gradient `p` there. -/
noncomputable def hamiltonJacobiCovector (H : ℝ → E × E → ℝ) (t : ℝ)
    (z : E × E) : ℝ × E →L[ℝ] ℝ :=
  (innerSL ℝ z.2) ∘L ContinuousLinearMap.snd ℝ ℝ E - H t z • ContinuousLinearMap.fst ℝ ℝ E

/-- The value of the covector `⟪p, dx⟫ - H dt`. -/
@[simp]
theorem hamiltonJacobiCovector_apply (H : ℝ → E × E → ℝ) (t : ℝ)
    (z : E × E) (q : ℝ × E) :
    hamiltonJacobiCovector H t z q = ⟪z.2, q.2⟫ - H t z * q.1 := by
  simp [hamiltonJacobiCovector]

variable [CompleteSpace E]

/-- The symplectic gradient `(∂ₚφ, -∂ₓφ)` of a covector `φ` of the phase space `E × E`, with the
partial derivatives represented by vectors of `E`. -/
noncomputable def symplecticGradient : (E × E →L[ℝ] ℝ) →L[ℝ] E × E :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E))).prod
  (-(toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)))

/-- The first component of the symplectic gradient represents `φ` on momenta. -/
@[simp]
theorem inner_symplecticGradient_fst (φ : E × E →L[ℝ] ℝ) (w : E) :
    ⟪(symplecticGradient φ).1, w⟫ = φ (0, w) := by
  simp [symplecticGradient]

/-- The second component of the symplectic gradient represents `-φ` on positions. -/
@[simp]
theorem inner_symplecticGradient_snd (φ : E × E →L[ℝ] ℝ) (w : E) :
    ⟪(symplecticGradient φ).2, w⟫ = -φ (w, 0) := by
  simp [symplecticGradient]

/-- A covector is recovered from its symplectic gradient. -/
theorem apply_eq_inner_symplecticGradient (φ : E × E →L[ℝ] ℝ) (z : E × E) :
    φ z = ⟪(symplecticGradient φ).1, z.2⟫ - ⟪(symplecticGradient φ).2, z.1⟫ := by
  rw [inner_symplecticGradient_fst, inner_symplecticGradient_snd, sub_neg_eq_add, ← map_add]
  simp

/-- The symplectic gradient does not increase norms, for the maximum norm on `E × E`. -/
theorem norm_symplecticGradient_apply_le (φ : E × E →L[ℝ] ℝ) :
    ‖symplecticGradient φ‖ ≤ ‖φ‖ := by
  have h₁ : (symplecticGradient φ).1 = (toDual ℝ E).symm (φ ∘L .inr ℝ E E) :=
    ext_inner_right ℝ fun w ↦ by simp
  have h₂ : (symplecticGradient φ).2 = -(toDual ℝ E).symm (φ ∘L .inl ℝ E E) :=
    ext_inner_right ℝ fun w ↦ by simp
  rw [Prod.norm_def, h₁, h₂, norm_neg, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  refine max_le ?_ ?_
  · grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.norm_inr_le_one, mul_one]
  · grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.norm_inl_le_one, mul_one]

/-- The vector field `(∂ₚH, -∂ₓH)` of Hamilton's equations. -/
noncomputable def hamiltonianField (H : ℝ → E × E → ℝ) (t : ℝ) (z : E × E) : E × E :=
  symplecticGradient (fderiv ℝ (H t) z)

/-- The Hamiltonian vector field is the symplectic gradient of the derivative of `H t`. -/
theorem hamiltonianField_def (H : ℝ → E × E → ℝ) (t : ℝ) (z : E × E) :
    hamiltonianField H t z = symplecticGradient (fderiv ℝ (H t) z) := (rfl)

/-- A function with derivative `⟪p, dx⟫ - H(t, z) dt` at `(t, x)` has spatial gradient `p`. -/
theorem gradient_eq_of_hasFDerivAt_hamiltonJacobiCovector {H : ℝ → E × E → ℝ} {t : ℝ}
    {z : E × E} {u : ℝ × E → ℝ} {p : ℝ × E}
    (h : HasFDerivAt u (hamiltonJacobiCovector H t z) p) :
    gradient (fun x ↦ u (p.1, x)) p.2 = z.2 := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).congr_fderiv ?_
  ext w
  simp

namespace IsRegularHamiltonian

variable {H : ℝ → E × E → ℝ} {K : ℝ≥0}

omit [CompleteSpace E] in
/-- A Hamiltonian that is `C²` jointly on `I × (E × E)`, with `I` a set of times of unique
differentiability such as a half-open interval, becomes a regular Hamiltonian for all times on
precomposing with a continuous map `ρ` of the times into `I`, such as the retraction onto a compact
subinterval, provided its second derivative in the phase variables is bounded. -/
theorem of_contDiffOn {h : ℝ × (E × E) → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hh : ContDiffOn ℝ 2 h (I ×ˢ univ)) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρI : ∀ t, ρ t ∈ I)
    (hK : ∀ t z, ‖iteratedFDeriv ℝ 2 (fun z ↦ h (ρ t, z)) z‖ ≤ K) :
    IsRegularHamiltonian (fun t z ↦ h (ρ t, z)) K := by
  have hmaps : Continuous fun q : ℝ × (E × E) ↦ (ρ q.1, q.2) := by fun_prop
  have hmem (q : ℝ × (E × E)) : (ρ q.1, q.2) ∈ I ×ˢ (univ : Set (E × E)) := ⟨hρI _, mem_univ _⟩
  have h₁ := hh.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen (m := 1) hI isOpen_univ (by norm_num)
  have h₂ := h₁.fderiv_timeSlice_of_uniqueDiffOn_prod_isOpen (m := 0) hI isOpen_univ (by simp)
  have hC (t : ℝ) : ContDiff ℝ 2 fun z ↦ h (ρ t, z) :=
    contDiffOn_univ.1 (hh.curry_right (hρI t))
  refine ⟨hC, fun t ↦ ?_, hh.continuousOn.comp_continuous hmaps hmem,
    h₁.continuousOn.comp_continuous hmaps hmem, h₂.continuousOn.comp_continuous hmaps hmem⟩
  simpa using lipschitzWith_fderiv_of_norm_iteratedFDeriv_le
    (((hC t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (hK t)

section Field

variable (hH : IsRegularHamiltonian H K)

include hH

/-- The Hamiltonian vector field is jointly continuous. -/
theorem continuous_hamiltonianField :
    Continuous fun q : ℝ × (E × E) ↦ hamiltonianField H q.1 q.2 :=
  symplecticGradient.continuous.comp hH.continuous_fderiv

/-- The Hamiltonian vector field is Lipschitz in phase space, uniformly in time. -/
theorem lipschitzWith_hamiltonianField (t : ℝ) : LipschitzWith K (hamiltonianField H t) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ by
    rw [dist_eq_norm, hamiltonianField, hamiltonianField, ← map_sub]
    exact (norm_symplecticGradient_apply_le _).trans
      (by simpa only [dist_eq_norm] using (hH.lipschitzWith_fderiv t).dist_le_mul z z')

/-- The derivative of the Hamiltonian vector field is the symplectic gradient of the second
derivative of `H t`. -/
theorem hasFDerivAt_hamiltonianField (t : ℝ) (z : E × E) :
    HasFDerivAt (hamiltonianField H t)
      (symplecticGradient ∘L fderiv ℝ (fderiv ℝ (H t)) z) z := by
  have h := (((hH.contDiff t).fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero z).hasFDerivAt
  exact (symplecticGradient (E := E)).hasFDerivAt.comp z h

/-- The derivative in phase space of the Hamiltonian vector field is jointly continuous. -/
theorem continuous_fderiv_hamiltonianField :
    Continuous fun q : ℝ × (E × E) ↦ fderiv ℝ (hamiltonianField H q.1) q.2 := by
  simp only [(hH.hasFDerivAt_hamiltonianField _ _).fderiv]
  exact (ContinuousLinearMap.compL ℝ (E × E) (E × E →L[ℝ] ℝ) (E × E)
    symplecticGradient).continuous.comp hH.continuous_fderiv_fderiv

end Field

section Flow

variable (hH : IsRegularHamiltonian H K)

/-- The characteristic of the datum `u₀` issuing from `y`, at time `t`: the value at `q = (t, y)` is
the pair `(x, p)` at time `t` of the solution of Hamilton's equations equal to `(y, ∇u₀(y))` at time
`t₀`. -/
noncomputable def charFlow (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ) (q : ℝ × E) :
    E × E :=
  ODE.nonautonomousSolution (hamiltonianField H)
    (fun _ ↦ hH.continuous_hamiltonianField.comp (continuous_id.prodMk continuous_const))
    hH.lipschitzWith_hamiltonianField t₀ (q.2, gradient u₀ q.2) q.1

/-- The spacetime position `(t, x(t, y))` of the characteristic of `u₀` issuing from `y`. -/
noncomputable def charMap (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ) (q : ℝ × E) :
    ℝ × E :=
  (q.1, (hH.charFlow t₀ u₀ q).1)

/-- The value `u₀(y) + ∫ s in t₀..t, (⟪p, ∂ₚH⟫ - H)` carried at time `t` by the characteristic of
`u₀` issuing from `y`. -/
noncomputable def charValue (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ) (q : ℝ × E) :
    ℝ :=
  u₀ q.2 + ∫ s in t₀..q.1, (⟪(hH.charFlow t₀ u₀ (s, q.2)).2,
    (hamiltonianField H s (hH.charFlow t₀ u₀ (s, q.2))).1⟫ - H s (hH.charFlow t₀ u₀ (s, q.2)))

variable (t₀ : ℝ) {u₀ : E → ℝ}

/-- The value carried by a characteristic, as an integral along it. -/
theorem charValue_apply (u₀ : E → ℝ) (q : ℝ × E) :
    hH.charValue t₀ u₀ q = u₀ q.2 + ∫ s in t₀..q.1, (⟪(hH.charFlow t₀ u₀ (s, q.2)).2,
      (hamiltonianField H s (hH.charFlow t₀ u₀ (s, q.2))).1⟫ -
        H s (hH.charFlow t₀ u₀ (s, q.2))) := (rfl)

/-- The characteristic issuing from `y`, as the solution of Hamilton's equations. -/
theorem charFlow_apply (u₀ : E → ℝ) (q : ℝ × E) :
    hH.charFlow t₀ u₀ q = ODE.nonautonomousSolution (hamiltonianField H)
      (fun _ ↦ hH.continuous_hamiltonianField.comp (continuous_id.prodMk continuous_const))
      hH.lipschitzWith_hamiltonianField t₀ (q.2, gradient u₀ q.2) q.1 := (rfl)

/-- The spacetime position of a characteristic. -/
theorem charMap_apply (u₀ : E → ℝ) (q : ℝ × E) :
    hH.charMap t₀ u₀ q = (q.1, (hH.charFlow t₀ u₀ q).1) := (rfl)

/-- The characteristic issuing from `y` starts at `(y, ∇u₀(y))`. -/
@[simp]
theorem charFlow_self (u₀ : E → ℝ) (y : E) :
    hH.charFlow t₀ u₀ (t₀, y) = (y, gradient u₀ y) := by
  simp [charFlow_apply]

/-- At the initial time a characteristic is at its initial point. -/
@[simp]
theorem charMap_self (u₀ : E → ℝ) (y : E) : hH.charMap t₀ u₀ (t₀, y) = (t₀, y) := by
  simp [charMap_apply]

/-- At the initial time a characteristic carries the value of the datum. -/
@[simp]
theorem charValue_self (u₀ : E → ℝ) (y : E) : hH.charValue t₀ u₀ (t₀, y) = u₀ y := by
  simp [charValue_apply]

/-- The characteristics solve Hamilton's equations. -/
theorem hasDerivAt_charFlow (u₀ : E → ℝ) (t : ℝ) (y : E) :
    HasDerivAt (fun s ↦ hH.charFlow t₀ u₀ (s, y))
      (hamiltonianField H t (hH.charFlow t₀ u₀ (t, y))) t := by
  simpa only [charFlow_apply] using ODE.hasDerivAt_nonautonomousSolution (hamiltonianField H) _
    hH.lipschitzWith_hamiltonianField t₀ (y, gradient u₀ y) t

/-- Hamilton's equation `x' = ∂ₚH` for the position. -/
theorem hasDerivAt_charFlow_fst (u₀ : E → ℝ) (t : ℝ) (y : E) :
    HasDerivAt (fun s ↦ (hH.charFlow t₀ u₀ (s, y)).1)
      (hamiltonianField H t (hH.charFlow t₀ u₀ (t, y))).1 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hH.hasDerivAt_charFlow t₀ u₀ t y)

/-- Hamilton's equation `p' = -∂ₓH` for the momentum. -/
theorem hasDerivAt_charFlow_snd (u₀ : E → ℝ) (t : ℝ) (y : E) :
    HasDerivAt (fun s ↦ (hH.charFlow t₀ u₀ (s, y)).2)
      (hamiltonianField H t (hH.charFlow t₀ u₀ (t, y))).2 t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hH.hasDerivAt_charFlow t₀ u₀ t y)

/-- The characteristics of a `C²` datum are `C¹` in time and initial point. -/
theorem contDiff_charFlow (hu₀ : ContDiff ℝ 2 u₀) : ContDiff ℝ 1 (hH.charFlow t₀ u₀) := by
  rw [show hH.charFlow t₀ u₀ = fun q ↦ ODE.nonautonomousSolution (hamiltonianField H) _
    hH.lipschitzWith_hamiltonianField t₀ (q.2, gradient u₀ q.2) q.1 from
      funext (hH.charFlow_apply t₀ u₀)]
  exact (ODE.contDiff_one_nonautonomousSolution _ hH.lipschitzWith_hamiltonianField
    (fun t z ↦ (hH.hasFDerivAt_hamiltonianField t z).differentiableAt)
    hH.continuous_fderiv_hamiltonianField).comp
    (contDiff_const.prodMk ((contDiff_snd.prodMk
      ((hu₀.gradient_right (m := 1) (by norm_num)).comp contDiff_snd)).prodMk contDiff_fst))

/-- The spacetime positions of the characteristics of a `C²` datum are `C¹`. -/
theorem contDiff_charMap (hu₀ : ContDiff ℝ 2 u₀) : ContDiff ℝ 1 (hH.charMap t₀ u₀) := by
  rw [show hH.charMap t₀ u₀ = fun q ↦ (q.1, (hH.charFlow t₀ u₀ q).1) from
    funext (hH.charMap_apply t₀ u₀)]
  exact contDiff_fst.prodMk (hH.contDiff_charFlow t₀ hu₀).fst

/-- The derivative of the spacetime position map is `(dt, dx)`, with `dx` the derivative of the
position of the characteristics. -/
theorem hasFDerivAt_charMap (hu₀ : ContDiff ℝ 2 u₀) (q : ℝ × E) :
    HasFDerivAt (hH.charMap t₀ u₀) ((ContinuousLinearMap.fst ℝ ℝ E).prod
      (ContinuousLinearMap.fst ℝ E E ∘L fderiv ℝ (hH.charFlow t₀ u₀) q)) q := by
  rw [show hH.charMap t₀ u₀ = fun q ↦ (q.1, (hH.charFlow t₀ u₀ q).1) from
    funext (hH.charMap_apply t₀ u₀)]
  exact hasFDerivAt_fst.prodMk
    ((hH.contDiff_charFlow t₀ hu₀).differentiable one_ne_zero q).hasFDerivAt.fst

/-- The derivative of the characteristic flow in the initial point. -/
private noncomputable def dFlow (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ)
    (q : ℝ × E) : E →L[ℝ] E × E :=
  fderiv ℝ (hH.charFlow t₀ u₀) q ∘L ContinuousLinearMap.inr ℝ ℝ E

private theorem hasFDerivAt_charFlow_slice (hu₀ : ContDiff ℝ 2 u₀) (t : ℝ) (y : E) :
    HasFDerivAt (fun y ↦ hH.charFlow t₀ u₀ (t, y)) (hH.dFlow t₀ u₀ (t, y)) y :=
  ((hH.contDiff_charFlow t₀ hu₀).differentiable one_ne_zero (t, y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right t y)

private theorem continuous_dFlow (hu₀ : ContDiff ℝ 2 u₀) : Continuous (hH.dFlow t₀ u₀) :=
  ((hH.contDiff_charFlow t₀ hu₀).continuous_fderiv one_ne_zero).clm_comp continuous_const

/-- The variational equation along the characteristics. -/
private theorem hasDerivAt_dFlow (hu₀ : ContDiff ℝ 2 u₀) (t : ℝ) (y : E) :
    HasDerivAt (fun s ↦ hH.dFlow t₀ u₀ (s, y))
      (fderiv ℝ (hamiltonianField H t) (hH.charFlow t₀ u₀ (t, y)) ∘L hH.dFlow t₀ u₀ (t, y)) t := by
  set hvc := fun z : E × E ↦ hH.continuous_hamiltonianField.comp
    (continuous_id.prodMk (continuous_const (y := z)))
  have hd := fun t z ↦ (hH.hasFDerivAt_hamiltonianField t z).differentiableAt
  have hγ : HasFDerivAt (fun y ↦ (y, gradient u₀ y))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (gradient u₀) y)) y :=
    (hasFDerivAt_id y).prodMk
      ((hu₀.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
  have key (s : ℝ) : hH.dFlow t₀ u₀ (s, y) =
      fderiv ℝ (fun z ↦ ODE.nonautonomousSolution (hamiltonianField H) hvc
        hH.lipschitzWith_hamiltonianField t₀ z s) (y, gradient u₀ y) ∘L
        (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (gradient u₀) y) := by
    have hs := hH.hasFDerivAt_charFlow_slice t₀ hu₀ s y
    simp only [charFlow_apply] at hs
    exact hs.unique ((ODE.differentiable_nonautonomousSolution hvc
      hH.lipschitzWith_hamiltonianField hd hH.continuous_fderiv_hamiltonianField t₀ s
      _).hasFDerivAt.comp y hγ)
  simp only [key]
  exact (ODE.hasDerivAt_fderiv_nonautonomousSolution hvc hH.lipschitzWith_hamiltonianField hd
        hH.continuous_fderiv_hamiltonianField t₀ _ t).clm_comp (hasDerivAt_const t _)
     |>.congr_deriv (by simp only [charFlow_apply, ContinuousLinearMap.comp_zero, add_zero,
       Function.comp_def, id, ContinuousLinearMap.comp_assoc])

/-- The derivative in the initial point of the integrand `⟪p, ∂ₚH⟫ - H` of `charValue`. -/
private noncomputable def dLagrangian (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ)
    (q : ℝ × E) : E →L[ℝ] ℝ :=
  innerSL ℝ (hH.charFlow t₀ u₀ q).2 ∘L ContinuousLinearMap.fst ℝ E E ∘L
      fderiv ℝ (hamiltonianField H q.1) (hH.charFlow t₀ u₀ q) ∘L hH.dFlow t₀ u₀ q +
    innerSL ℝ (hamiltonianField H q.1 (hH.charFlow t₀ u₀ q)).2 ∘L
      ContinuousLinearMap.fst ℝ E E ∘L hH.dFlow t₀ u₀ q

/-- The integrand `⟪p, ∂ₚH⟫ - H` of the value carried by a characteristic. -/
private noncomputable def lagrangian (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ)
    (q : ℝ × E) : ℝ :=
  ⟪(hH.charFlow t₀ u₀ q).2, (hamiltonianField H q.1 (hH.charFlow t₀ u₀ q)).1⟫ -
    H q.1 (hH.charFlow t₀ u₀ q)

/-- The value carried by a characteristic is the integral of `lagrangian` along it. -/
private theorem charValue_eq_add_integral_lagrangian (u₀ : E → ℝ) (q : ℝ × E) :
    hH.charValue t₀ u₀ q = u₀ q.2 + ∫ s in t₀..q.1, hH.lagrangian t₀ u₀ (s, q.2) := by
  simp only [charValue_apply, lagrangian]

private theorem continuous_field_charFlow (hu₀ : ContDiff ℝ 2 u₀) :
    Continuous fun q : ℝ × E ↦ hamiltonianField H q.1 (hH.charFlow t₀ u₀ q) :=
  hH.continuous_hamiltonianField.comp
    (continuous_fst.prodMk (hH.contDiff_charFlow t₀ hu₀).continuous)

private theorem continuous_lagrangian (hu₀ : ContDiff ℝ 2 u₀) :
    Continuous (hH.lagrangian t₀ u₀) :=
  ((hH.contDiff_charFlow t₀ hu₀).continuous.snd.inner
    (hH.continuous_field_charFlow t₀ hu₀).fst).sub
    (hH.continuous_uncurry.comp
      (continuous_fst.prodMk (hH.contDiff_charFlow t₀ hu₀).continuous))

private theorem continuous_dLagrangian (hu₀ : ContDiff ℝ 2 u₀) :
    Continuous (hH.dLagrangian t₀ u₀) := by
  have hΦ := (hH.contDiff_charFlow t₀ hu₀).continuous
  have hV := hH.continuous_field_charFlow t₀ hu₀
  have hD : Continuous fun q : ℝ × E ↦
      fderiv ℝ (hamiltonianField H q.1) (hH.charFlow t₀ u₀ q) :=
    hH.continuous_fderiv_hamiltonianField.comp (continuous_fst.prodMk hΦ)
  have hA := hH.continuous_dFlow t₀ hu₀
  exact (((innerSL ℝ).continuous.comp hΦ.snd).clm_comp
    (continuous_const.clm_comp (hD.clm_comp hA))).add
    (((innerSL ℝ).continuous.comp hV.snd).clm_comp (continuous_const.clm_comp hA))

private theorem hasFDerivAt_lagrangian (hu₀ : ContDiff ℝ 2 u₀) (t : ℝ) (y : E) :
    HasFDerivAt (fun y ↦ hH.lagrangian t₀ u₀ (t, y)) (hH.dLagrangian t₀ u₀ (t, y)) y := by
  have hΦ := hH.hasFDerivAt_charFlow_slice t₀ hu₀ t y
  have hV := ((hH.hasFDerivAt_hamiltonianField t _).differentiableAt.hasFDerivAt).comp y hΦ
  have hHt := (((hH.contDiff t).differentiable two_ne_zero)
    (hH.charFlow t₀ u₀ (t, y))).hasFDerivAt.comp y hΦ
  refine ((hΦ.snd.inner ℝ hV.fst).sub hHt).congr_fderiv ?_
  ext w
  have h := apply_eq_inner_symplecticGradient (fderiv ℝ (H t) (hH.charFlow t₀ u₀ (t, y)))
    (hH.dFlow t₀ u₀ (t, y) w)
  rw [← hamiltonianField_def] at h
  simp only [dLagrangian, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', coe_innerSL_apply, Function.comp_apply, h]
  rw [real_inner_comm (hamiltonianField H t (hH.charFlow t₀ u₀ (t, y))).1]
  ring

/-- The derivative of the characteristic value in the initial point is `⟪p, D_y x⟫`. -/
private theorem hasFDerivAt_charValue_slice (hu₀ : ContDiff ℝ 2 u₀) (t : ℝ) (y : E) :
    HasFDerivAt (fun y ↦ hH.charValue t₀ u₀ (t, y))
      (innerSL ℝ (hH.charFlow t₀ u₀ (t, y)).2 ∘L ContinuousLinearMap.fst ℝ E E ∘L
        hH.dFlow t₀ u₀ (t, y)) y := by
  have hℓ := hH.hasFDerivAt_lagrangian t₀ hu₀
  -- Along the characteristic, `⟪p, D_y x⟫` has derivative `D_y ℓ`.
  have hW (s : ℝ) : HasDerivAt (fun s ↦ innerSL ℝ (hH.charFlow t₀ u₀ (s, y)).2 ∘L
      ContinuousLinearMap.fst ℝ E E ∘L hH.dFlow t₀ u₀ (s, y)) (hH.dLagrangian t₀ u₀ (s, y)) s := by
    have h₁ := (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt s
      (hH.hasDerivAt_charFlow_snd t₀ u₀ s y)
    have h₂ := (hasDerivAt_const s (ContinuousLinearMap.fst ℝ E E)).clm_comp
      (hH.hasDerivAt_dFlow t₀ hu₀ s y)
    refine (h₁.clm_comp h₂).congr_deriv ?_
    ext w
    simp only [dLagrangian, add_apply, ContinuousLinearMap.comp_apply, zero_apply, zero_add,
      Function.comp_apply]
    exact add_comm _ _
  have hint : Continuous fun s ↦ hH.dLagrangian t₀ u₀ (s, y) :=
    (hH.continuous_dLagrangian t₀ hu₀).comp (continuous_id.prodMk continuous_const)
  have hI : HasFDerivAt (fun y ↦ ∫ s in t₀..t, hH.lagrangian t₀ u₀ (s, y))
      (∫ s in t₀..t, hH.dLagrangian t₀ u₀ (s, y)) y := by
    have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
      (μ := MeasureTheory.volume) (f := fun y s ↦ hH.lagrangian t₀ u₀ (s, y)) (x₀ := y)
      (u := univ) univ_mem (a := t₀) (b := t)
      ((hH.continuous_lagrangian t₀ hu₀).comp continuous_swap).continuousOn
      (fun s _ y _ ↦ (hℓ s y).differentiableAt.differentiableWithinAt) (by
        simp only [(hℓ _ _).fderiv]
        exact ((hH.continuous_dLagrangian t₀ hu₀).comp continuous_swap).continuousOn)
    simpa only [(hℓ _ _).fderiv] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hW s)
    (hint.intervalIntegrable t₀ t)] at hI
  simp only [charValue_eq_add_integral_lagrangian]
  refine ((hu₀.differentiable two_ne_zero y).hasFDerivAt.add hI).congr_fderiv ?_
  -- At the initial time, `⟪p, D_y x⟫ = Du₀`.
  have h₀ : ContinuousLinearMap.fst ℝ E E ∘L hH.dFlow t₀ u₀ (t₀, y) =
      ContinuousLinearMap.id ℝ E := by
    refine (hH.hasFDerivAt_charFlow_slice t₀ hu₀ t₀ y).fst.unique ?_
    simp only [charFlow_self]
    exact hasFDerivAt_id y
  have h₁ : innerSL ℝ (hH.charFlow t₀ u₀ (t₀, y)).2 = fderiv ℝ u₀ y := by
    ext w
    simp [gradient]
  rw [h₀, h₁, ContinuousLinearMap.comp_id, add_sub_cancel]

/-- **The canonical relation along characteristics.** The value `U` carried by the characteristics
satisfies `dU = ⟪p, dx⟫ - H dt`, both sides being forms in the time and the initial point. -/
theorem hasFDerivAt_charValue (hu₀ : ContDiff ℝ 2 u₀) (q : ℝ × E) :
    HasFDerivAt (hH.charValue t₀ u₀)
      (hamiltonJacobiCovector H q.1 (hH.charFlow t₀ u₀ q) ∘L fderiv ℝ (hH.charMap t₀ u₀) q)
      q := by
  have hΦ := (hH.contDiff_charFlow t₀ hu₀).continuous
  -- The time derivative of the value carried by the characteristic issuing from `q'.2`.
  have hdt (q' : ℝ × E) :
      HasDerivAt (fun t ↦ hH.charValue t₀ u₀ (t, q'.2)) (hH.lagrangian t₀ u₀ q') q'.1 := by
    simp only [charValue_eq_add_integral_lagrangian]
    exact ((hH.continuous_lagrangian t₀ hu₀).comp (continuous_id.prodMk continuous_const)
      |>.integral_hasStrictDerivAt t₀ q'.1).hasDerivAt.const_add (u₀ q'.2)
  have h := (hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt (p := q)
    (U := fun t y ↦ hH.charValue t₀ u₀ (t, y)) (g := fun t y ↦ hH.lagrangian t₀ u₀ (t, y))
    (DU := fun t y ↦ innerSL ℝ (hH.charFlow t₀ u₀ (t, y)).2 ∘L ContinuousLinearMap.fst ℝ E E ∘L
        hH.dFlow t₀ u₀ (t, y))
    (.of_forall hdt) (.of_forall fun q ↦ hH.hasFDerivAt_charValue_slice t₀ hu₀ q.1 q.2)
    (hH.continuous_lagrangian t₀ hu₀).continuousAt
    (((innerSL ℝ).continuous.comp hΦ.snd).clm_comp
      (continuous_const.clm_comp (hH.continuous_dFlow t₀ hu₀))).continuousAt).hasFDerivAt
  refine h.congr_fderiv ?_
  have hd := ((hH.contDiff_charFlow t₀ hu₀).differentiable one_ne_zero q).hasFDerivAt
  have hm := hH.hasFDerivAt_charMap t₀ hu₀ q
  have hτ : fderiv ℝ (hH.charFlow t₀ u₀) q (1, 0) =
      hamiltonianField H q.1 (hH.charFlow t₀ u₀ q) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, q.2)) q.1 hd
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).unique
      (hH.hasDerivAt_charFlow t₀ u₀ q.1 q.2)
  rw [hm.fderiv]
  ext w
  · simp [lagrangian, hτ]
  · simp [dFlow]

end Flow

section Solution

variable (hH : IsRegularHamiltonian H K) (t₀ : ℝ) {u₀ : E → ℝ} {Ω : Set (ℝ × E)}

/-- The function `u` on spacetime with `u(t, x(t, y)) = U(t, y)` for `(t, y) ∈ Ω`, for `U` the value
`charValue` carried by the characteristics. It is meaningful on the image of `Ω` when the
characteristics do not cross on `Ω`. -/
noncomputable def solution (hH : IsRegularHamiltonian H K) (t₀ : ℝ) (u₀ : E → ℝ)
    (Ω : Set (ℝ × E)) : ℝ × E → ℝ :=
  hH.charValue t₀ u₀ ∘ Function.invFunOn (hH.charMap t₀ u₀) Ω

/-- The solution takes along each characteristic the value which it carries. -/
theorem solution_charMap (hinj : InjOn (hH.charMap t₀ u₀) Ω) {q : ℝ × E} (hq : q ∈ Ω) :
    hH.solution t₀ u₀ Ω (hH.charMap t₀ u₀ q) = hH.charValue t₀ u₀ q := by
  rw [solution, Function.comp_apply, hinj.leftInvOn_invFunOn hq]

/-- The solution has the prescribed initial values. -/
theorem solution_self (hinj : InjOn (hH.charMap t₀ u₀) Ω) {x : E} (hx : (t₀, x) ∈ Ω) :
    hH.solution t₀ u₀ Ω (t₀, x) = u₀ x := by
  simpa using hH.solution_charMap t₀ hinj hx

/-- **The method of characteristics.** On an open set `Ω` where the characteristics do not cross, at
the spacetime position of a characteristic the solution has differential `⟪p, dx⟫ - H dt`, with
`p` the momentum of the characteristic: `∇u = p` and `∂ₜu = -H(t, x, ∇u)`. -/
theorem hasFDerivAt_solution (hu₀ : ContDiff ℝ 2 u₀) (hΩ : IsOpen Ω)
    (hinj : InjOn (hH.charMap t₀ u₀) Ω) {q : ℝ × E} (hq : q ∈ Ω)
    (hinv : (fderiv ℝ (hH.charMap t₀ u₀) q).IsInvertible) :
    HasFDerivAt (hH.solution t₀ u₀ Ω)
      (hamiltonJacobiCovector H q.1 (hH.charFlow t₀ u₀ q)) (hH.charMap t₀ u₀ q) := by
  obtain ⟨A, hA⟩ := hinv
  have hd := (hH.contDiff_charMap t₀ hu₀).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero (x := q)
  rw [← hA] at hd
  have hψ := (hd.hasStrictFDerivAt_invFunOn (hΩ.mem_nhds hq) hinj).hasFDerivAt
  have hU := hH.hasFDerivAt_charValue t₀ hu₀ q
  rw [← hinj.leftInvOn_invFunOn hq] at hU
  rw [solution]
  refine (hU.comp _ hψ).congr_fderiv ?_
  rw [hinj.leftInvOn_invFunOn hq, ← hA]
  ext w <;> simp

/-- The solution is `C¹` where the characteristics do not cross. -/
theorem contDiffOn_one_solution (hu₀ : ContDiff ℝ 2 u₀) (hΩ : IsOpen Ω)
    (hinj : InjOn (hH.charMap t₀ u₀) Ω)
    (hinv : ∀ q ∈ Ω, (fderiv ℝ (hH.charMap t₀ u₀) q).IsInvertible) :
    ContDiffOn ℝ 1 (hH.solution t₀ u₀ Ω) (hH.charMap t₀ u₀ '' Ω) := by
  have hU : ContDiff ℝ 1 (hH.charValue t₀ u₀) := by
    refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hH.hasFDerivAt_charValue t₀ hu₀⟩
    have hΦ := (hH.contDiff_charFlow t₀ hu₀).continuous
    refine Continuous.clm_comp ?_ ((hH.contDiff_charMap t₀ hu₀).continuous_fderiv one_ne_zero)
    exact (((innerSL ℝ).continuous.comp hΦ.snd).clm_comp continuous_const).sub
      ((hH.continuous_uncurry.comp (continuous_fst.prodMk hΦ)).smul continuous_const)
  rw [solution]
  exact hU.comp_contDiffOn
    ((hH.contDiff_charMap t₀ hu₀).contDiffOn.contDiffOn_invFunOn one_ne_zero hΩ hinj hinv)

/-- The solution is `C²`, where the characteristics do not cross, over a set `I` of times on which
the Hamiltonian is jointly `C¹`. The set `I` may be a closed interval, and the regularity is then
up to its endpoints. -/
theorem contDiffOn_two_solution (hu₀ : ContDiff ℝ 2 u₀) (hΩ : IsOpen Ω)
    (hinj : InjOn (hH.charMap t₀ u₀) Ω)
    (hinv : ∀ q ∈ Ω, (fderiv ℝ (hH.charMap t₀ u₀) q).IsInvertible) {I : Set ℝ}
    (hHI : ContDiffOn ℝ 1 (fun q : ℝ × (E × E) ↦ H q.1 q.2) (I ×ˢ univ)) :
    ContDiffOn ℝ 2 (hH.solution t₀ u₀ Ω) (hH.charMap t₀ u₀ '' Ω ∩ I ×ˢ univ) := by
  set ψ := Function.invFunOn (hH.charMap t₀ u₀) Ω
  have hψ : ContDiffOn ℝ 1 ψ (hH.charMap t₀ u₀ '' Ω) :=
    (hH.contDiff_charMap t₀ hu₀).contDiffOn.contDiffOn_invFunOn one_ne_zero hΩ hinj hinv
  have hmem (p) (hp : p ∈ hH.charMap t₀ u₀ '' Ω) : ψ p ∈ Ω ∧ hH.charMap t₀ u₀ (ψ p) = p :=
    ⟨Function.invFunOn_mem hp, Function.invFunOn_eq hp⟩
  have hΦ : ContDiffOn ℝ 1 (fun p ↦ hH.charFlow t₀ u₀ (ψ p))
      (hH.charMap t₀ u₀ '' Ω ∩ I ×ˢ univ) :=
    (hH.contDiff_charFlow t₀ hu₀).comp_contDiffOn (hψ.mono inter_subset_left)
  have hcov : ContDiffOn ℝ 1
      (fun p ↦ hamiltonJacobiCovector H (ψ p).1 (hH.charFlow t₀ u₀ (ψ p)))
      (hH.charMap t₀ u₀ '' Ω ∩ I ×ˢ univ) := by
    refine (((innerSL ℝ).contDiff.comp_contDiffOn hΦ.snd).clm_comp contDiffOn_const).sub
      (ContDiffOn.smul (hHI.comp ((hψ.mono inter_subset_left).fst.prodMk hΦ) fun p hp ↦ ?_)
        contDiffOn_const)
    have h := congrArg Prod.fst (hmem p hp.1).2
    simp only [charMap_apply] at h
    exact ⟨h ▸ hp.2.1, mem_univ _⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
  refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun p₀ hp₀ ↦
    ⟨_, self_mem_nhdsWithin, by simp, fun p ↦
      hamiltonJacobiCovector H (ψ p).1 (hH.charFlow t₀ u₀ (ψ p)), fun p hp ↦ ?_, ?_⟩
  · rw [insert_eq_of_mem hp₀] at hp ⊢
    have h := hH.hasFDerivAt_solution t₀ hu₀ hΩ hinj (hmem p hp.1).1 (hinv _ (hmem p hp.1).1)
    rw [(hmem p hp.1).2] at h
    exact h.hasFDerivWithinAt
  · rw [insert_eq_of_mem hp₀]
    exact hcov

end Solution

section Uniform

variable (hH : IsRegularHamiltonian H K) (t₀ : ℝ) {u₀ : E → ℝ} {L : ℝ≥0}

/-- The displacement `y ↦ x(t, y) - y` of the characteristics is Lipschitz, with a constant that
tends to `0` with `t - t₀`. -/
theorem norm_charFlow_fst_sub_sub_le (hL : LipschitzWith L (gradient u₀)) (t : ℝ) (y y' : E) :
    ‖(hH.charFlow t₀ u₀ (t, y)).1 - (hH.charFlow t₀ u₀ (t, y')).1 - (y - y')‖ ≤
      |t - t₀| * (K * Real.exp (K * |t - t₀|) * max 1 L) * ‖y - y'‖ := by
  have key := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ (hH.charFlow t₀ u₀ (s, y)).1 - (hH.charFlow t₀ u₀ (s, y')).1)
    (C := K * Real.exp (K * |t - t₀|) * max 1 L * ‖y - y'‖)
    (fun s _ ↦ ((hH.hasDerivAt_charFlow_fst t₀ u₀ s y).sub
      (hH.hasDerivAt_charFlow_fst t₀ u₀ s y')).hasDerivWithinAt)
    (fun s hs ↦ ?_) left_mem_uIcc right_mem_uIcc
  · simp only [charFlow_self, Real.norm_eq_abs] at key
    exact key.trans_eq (by ring)
  · have hst : |s - t₀| ≤ |t - t₀| := abs_sub_left_of_mem_uIcc hs
    have h₁ := (hH.lipschitzWith_hamiltonianField s).norm_sub_le
      (hH.charFlow t₀ u₀ (s, y)) (hH.charFlow t₀ u₀ (s, y'))
    have h₂ : ‖hH.charFlow t₀ u₀ (s, y) - hH.charFlow t₀ u₀ (s, y')‖ ≤
        max 1 L * ‖y - y'‖ * Real.exp (K * |s - t₀|) := by
      have h := ODE.dist_nonautonomousSolution_le (hamiltonianField H)
        (fun _ ↦ hH.continuous_hamiltonianField.comp (continuous_id.prodMk continuous_const))
        hH.lipschitzWith_hamiltonianField t₀ (y, gradient u₀ y) (y', gradient u₀ y') s
      rw [dist_eq_norm, dist_eq_norm] at h
      rw [charFlow_apply, charFlow_apply]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      refine max_le ?_ ?_
      · simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (L : ℝ)) (norm_nonneg (y - y'))
      · exact (hL.norm_sub_le y y').trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (L : ℝ)) (norm_nonneg _))
    refine ((norm_fst_le _).trans h₁).trans ?_
    calc (K : ℝ) * ‖hH.charFlow t₀ u₀ (s, y) - hH.charFlow t₀ u₀ (s, y')‖
        ≤ K * (max 1 L * ‖y - y'‖ * Real.exp (K * |t - t₀|)) := by
          gcongr
          exact h₂.trans (by gcongr)
      _ = _ := by ring

/-- The momentum along a characteristic moves at most at the speed bounding the derivative of the
Hamiltonian. -/
theorem norm_charFlow_snd_sub_le {M : ℝ} (hM : ∀ t z, ‖fderiv ℝ (H t) z‖ ≤ M) (t : ℝ) (y : E) :
    ‖(hH.charFlow t₀ u₀ (t, y)).2 - gradient u₀ y‖ ≤ M * |t - t₀| := by
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (f := fun s ↦ (hH.charFlow t₀ u₀ (s, y)).2) (C := M)
    (fun s _ ↦ (hH.hasDerivAt_charFlow_snd t₀ u₀ s y).hasDerivWithinAt)
    (fun s _ ↦ (norm_snd_le _).trans ((norm_symplecticGradient_apply_le _).trans (hM _ _)))
    (mem_univ t₀) (mem_univ t)
  simpa using key

variable {τ : ℝ}

/-- For short times the positions of the characteristics approximate the identity. -/
private theorem approximatesLinearOn_charFlow (hL : LipschitzWith L (gradient u₀))
    {t : ℝ} (ht : |t - t₀| < τ) :
    ApproximatesLinearOn (fun y ↦ (hH.charFlow t₀ u₀ (t, y)).1)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ
      (τ * (K * Real.exp (K * τ) * max 1 L)).toNNReal := by
  intro y _ y' _
  refine (hH.norm_charFlow_fst_sub_sub_le t₀ hL t y y').trans ?_
  have hτ := (abs_nonneg _).trans ht.le
  rw [Real.coe_toNNReal _ (by positivity)]
  gcongr

/-- Below every `τ₀ > 0` there is a time `τ` satisfying the smallness condition of
`IsRegularHamiltonian.bijOn_charMap`, so that the characteristics do not cross up to time `τ`. Here
`K` bounds the second derivative of the Hamiltonian and `L` is a Lipschitz constant for the
gradient of the datum. -/
theorem exists_mem_Ioo_mul_exp_lt_one (K L : ℝ≥0) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ τ ∈ Ioo 0 τ₀, τ * (K * Real.exp (K * τ) * max 1 L) < 1 := by
  have h : Tendsto (fun τ : ℝ ↦ τ * (K * Real.exp (K * τ) * max 1 L)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun τ : ℝ ↦ τ * (K * Real.exp (K * τ) * max 1 (L : ℝ)) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨τ, h₁, h₂⟩ := ((h.eventually_lt_const one_pos).and (Ioo_mem_nhdsGT hτ₀)).exists
  exact ⟨τ, h₂, h₁⟩

/-- **Characteristics do not cross for a uniform time.** If `K` bounds the second derivative of `H`,
`∇u₀` is `L`-Lipschitz and `τ K exp(K τ) max(1, L) < 1`, then the characteristics issuing from the
points of `E` cover the slab `(t₀ - τ, t₀ + τ) × E` exactly once. -/
theorem bijOn_charMap (hL : LipschitzWith L (gradient u₀))
    (hτ : τ * (K * Real.exp (K * τ) * max 1 L) < 1) :
    BijOn (hH.charMap t₀ u₀) (Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ) (Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ) := by
  have habs {t : ℝ} (ht : t ∈ Ioo (t₀ - τ) (t₀ + τ)) : |t - t₀| < τ :=
    abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun q hq ↦ by rw [charMap_apply]; exact ⟨hq.1, mem_univ _⟩, ?_, ?_⟩
  · rintro ⟨t, y⟩ hq ⟨t', y'⟩ - h
    rw [charMap_apply, charMap_apply] at h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact congrArg _ ((hH.approximatesLinearOn_charFlow t₀ hL (habs hq.1)).injOn
      (subsingleton_or_lt_inv_nnNorm_refl_symm (Real.toNNReal_lt_one.2 hτ))
      (mem_univ y) (mem_univ y') h)
  · rintro ⟨t, x⟩ hq
    obtain ⟨y, hy⟩ := (hH.approximatesLinearOn_charFlow t₀ hL (habs hq.1)).surjective
      (subsingleton_or_lt_inv_nnNorm_refl_symm (Real.toNNReal_lt_one.2 hτ)) x
    exact ⟨(t, y), ⟨hq.1, mem_univ _⟩, by rw [charMap_apply]; exact Prod.ext rfl hy⟩

/-- On the slab of `bijOn_charMap` the spacetime position map has invertible derivative. -/
theorem isInvertible_fderiv_charMap (hu₀ : ContDiff ℝ 2 u₀) (hL : LipschitzWith L (gradient u₀))
    (hτ : τ * (K * Real.exp (K * τ) * max 1 L) < 1) {q : ℝ × E}
    (hq : q ∈ Ioo (t₀ - τ) (t₀ + τ) ×ˢ (univ : Set E)) :
    (fderiv ℝ (hH.charMap t₀ u₀) q).IsInvertible := by
  have habs : |q.1 - t₀| < τ :=
    abs_sub_lt_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
  rw [(hH.hasFDerivAt_charMap t₀ hu₀ q).fderiv,
    ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq (ContinuousLinearMap.fst_comp_prod _ _),
    ← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.snd_comp_prod]
  have hslice (y : E) := (hH.hasFDerivAt_charFlow_slice t₀ hu₀ q.1 y).fst
  have h := (convex_univ.injOn_and_isInvertible_of_norm_fderiv_sub_id_le
    (NNReal.coe_lt_one.2 (Real.toNNReal_lt_one.2 hτ)) (fun y _ ↦ (hslice y).differentiableAt)
    fun y _ ↦ by
      rw [(hslice y).fderiv]
      exact (hH.approximatesLinearOn_charFlow t₀ hL habs).norm_sub_le_of_hasFDerivAt univ_mem
        (hslice y)).2 q.2 (mem_univ _)
  rwa [(hslice q.2).fderiv] at h

include hH in
/-- **Classical solutions of the Hamilton–Jacobi equation for a short uniform time.** For a
Hamiltonian with bounded second derivative in `(x, p)` and a `C²` datum `u₀` with Lipschitz
gradient, the Cauchy problem `∂ₜu + H(t, x, ∇u) = 0`, `u(t₀, ·) = u₀` has a `C¹` solution on a slab
`(t₀ - τ, t₀ + τ) × E`. -/
theorem exists_classical_solution (hu₀ : ContDiff ℝ 2 u₀)
    (hL : LipschitzWith L (gradient u₀)) :
    ∃ τ > 0, ∃ u : ℝ × E → ℝ, ContDiffOn ℝ 1 u (Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ) ∧
      (∀ x, u (t₀, x) = u₀ x) ∧ ∀ p ∈ Ioo (t₀ - τ) (t₀ + τ) ×ˢ (univ : Set E),
        fderiv ℝ u p (1, 0) + H p.1 (p.2, gradient (fun x ↦ u (p.1, x)) p.2) = 0 := by
  obtain ⟨τ, hτ₀, hτ⟩ := exists_mem_Ioo_mul_exp_lt_one K L one_pos
  have hbij := hH.bijOn_charMap t₀ hL hτ
  have hΩ : IsOpen (Ioo (t₀ - τ) (t₀ + τ) ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have hinv := fun q ↦ hH.isInvertible_fderiv_charMap t₀ hu₀ hL hτ (q := q)
  refine ⟨τ, hτ₀.1, hH.solution t₀ u₀ (Ioo (t₀ - τ) (t₀ + τ) ×ˢ univ), ?_, fun x ↦ ?_, ?_⟩
  · simpa only [hbij.image_eq] using hH.contDiffOn_one_solution t₀ hu₀ hΩ hbij.injOn hinv
  · exact hH.solution_self t₀ hbij.injOn ⟨by simp [hτ₀.1], mem_univ _⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := hbij.surjOn hp
    have h := hH.hasFDerivAt_solution t₀ hu₀ hΩ hbij.injOn hq (hinv q hq)
    rw [gradient_eq_of_hasFDerivAt_hamiltonJacobiCovector h, h.fderiv]
    simp [charMap_apply]

end Uniform

end IsRegularHamiltonian

end TauCeti
