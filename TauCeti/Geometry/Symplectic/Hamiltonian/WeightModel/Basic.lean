/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Geometry.Convex.Cone.Basis
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Data.Set.Card
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Integral

/-!
# The weight model of a torus action at a fixed point

Let `ι` be a finite index set and let `α : ι → StrongDual ℝ 𝔱` be a family of weights on a real
normed space `𝔱` (the Lie algebra of a torus). On `ℂ^ι`, written in real coordinates
`z_i = q_i + i p_i` as `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι` with the standard symplectic form
`ω = Σ dq_i ∧ dp_i`, the weights determine the linear action of `𝔱`

`ξ • z = (exp(i α_i(ξ)) z_i)_i`,

and its moment map

`μ(q, p) = -½ Σ_i (q_i² + p_i²) α_i`.

This is the local model of a Hamiltonian torus action near a fixed point: by the equivariant
Darboux theorem, such an action is isomorphic near the fixed point to this model, with `α_i` the
weights of the isotropy representation, and the moment map is the model one up to the constant
value at the fixed point.

This file develops the model. The rotation `TauCeti.weightRotation θ` by angles `θ : ι → ℝ` is a
linear symplectomorphism, additive in `θ`, preserving `μ`; the action of `ξ` is the rotation by
the angles `α_i(ξ)`. Its generator `TauCeti.weightGenerator θ` is the velocity of the rotation, and
the Hamiltonian vector field of the component `μ^ξ = ⟨μ, ξ⟩` is the generator for the angles
`α_i(ξ)`, so `μ` is a moment map for the action and `t ↦ (t ξ) • z` is the integral curve of the
Hamiltonian vector field of `μ^ξ` through `z`. With the sign convention `ι_{X_H} ω = dH`, the
field of `-½ a (q² + p²)` is `a (-p ∂_q + q ∂_p)`, the generator of `z ↦ exp(i a t) z`; this fixes
the minus sign in `μ`.

The local invariants of the model are explicit:

* `μ` is homogeneous of degree two (`TauCeti.weightMomentMap_smul`), and its image is the cone
  `-cone{α_i}` spanned by the negated weights;
* the rotation by `θ` fixes `z` exactly when `θ_i ∈ 2πℤ` for every `i` with `z_i ≠ 0`, and the
  generator of `θ` vanishes at `z` exactly when `θ_i = 0` for those `i`.

The orbits and fixed points of the model, its infinitesimal action, and the action of the torus
`(ℝ / 2πℤ)^ι` are in `TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit`.

## Main definitions

* `TauCeti.weightRotation θ`: the rotation `z_i ↦ exp(i θ_i) z_i`.
* `TauCeti.weightGenerator θ`: its infinitesimal generator `z_i ↦ i θ_i z_i`.
* `TauCeti.weightMomentMap α`: the moment map `μ(q, p) = -½ Σ_i (q_i² + p_i²) α_i`.
* `TauCeti.halfSqRadii`: the half squared radii `((q_i² + p_i²) / 2)_i`, through which `μ`
  factors (`TauCeti.weightMomentMap_eq_linearCombination_comp_halfSqRadii`).
* `TauCeti.weightOrbitSetoid α c`: the orbit relation of the action of `𝔱` on the level
  `μ⁻¹(c)`.
* `TauCeti.weightModelCoords`: the real coordinates `(q_i)_i ⊔ (p_i)_i` of `ℂ^ι`, indexed by
  `ι ⊕ ι`.

## Main results

* `TauCeti.stdSymplecticForm_weightRotation`: rotations are symplectic.
* `TauCeti.weightRotation_add`, `TauCeti.weightRotation_zero`: rotations form an action of the
  additive group `ι → ℝ`; in particular `weightRotation θ ^ n` is the rotation by `n • θ`
  (`TauCeti.weightRotation_nsmul`), and `weightRotation (-θ)` is inverse to `weightRotation θ`
  (`TauCeti.weightRotation_neg_apply_weightRotation`,
  `TauCeti.weightRotation_apply_weightRotation_neg`). For weights `α`,
  `ξ ↦ weightRotation (α · ξ)` is an action of `𝔱` (`TauCeti.weightRotation_map_add_apply`,
  `TauCeti.weightRotation_map_zero_apply`).
* `TauCeti.weightRotation_product_apply`: rotations commute with the complex structure
  `J(q, p) = (-p, q)`.
* `TauCeti.weightRotation_stdDarbouxBasis_zero`, `TauCeti.weightRotation_stdDarbouxBasis_one`: the
  rotation by the angles `θ` rotates the `k`-th plane of the standard Darboux basis of `ℂⁿ` by
  `θ k`.
* `TauCeti.complexEuclideanEquivRealProd_symm_weightRotation_apply`: in the complex coordinates
  `z_i = q_i + i p_i`, the rotation by `θ` multiplies `z_i` by `cos θ_i + i sin θ_i`.
* `TauCeti.complexCoordCLM_weightRotation`, `TauCeti.norm_complexCoordCLM_apply`: the rotation by
  `θ` multiplies the coordinate `z_i` by `exp(i θ_i)`, and `|z_i|` is the square root of twice its
  half squared radius.
* `TauCeti.contDiff_weightRotation`, `TauCeti.fderiv_weightRotation_apply`: the rotation is
  jointly smooth in the angles and the point, and varying the angles by `a` moves the rotated point
  by the generator of `a`.
* `TauCeti.contDiffAt_weightRotation_of_cos_sin`: rotating by angles with smooth cosines and sines
  is smooth.
* `TauCeti.frequently_halfSqRadii_eq`: there are points arbitrarily close to `0` with equal
  positive half squared radii on a given set of coordinates, and vanishing elsewhere.
* `TauCeti.halfSqRadii_weightRotation`, `TauCeti.contDiff_halfSqRadii`,
  `TauCeti.fderiv_halfSqRadii_apply`: the half squared radii are invariant under every rotation
  and smooth, with derivative `(δq, δp) ↦ (q_i δq_i + p_i δp_i)_i`.
* `TauCeti.continuous_weightMomentMap`, `TauCeti.weightMomentMap_weightRotation`: `μ` is
  continuous and invariant under every rotation.
* `TauCeti.exists_isOpen_preimage_weightMomentMap_subset`: when `ξ ↦ (α_i(ξ))_i` maps `𝔱` onto
  `ℝ^ι`, the preimages under `μ` of the neighbourhoods of `0 ∈ 𝔱*` are small near `0 ∈ ℂ^ι`.
* `TauCeti.contDiff_weightMomentMap`, `TauCeti.contDiff_weightMomentMap_apply`: `μ` and its
  components `μ^ξ` are smooth.
* `TauCeti.hamiltonianVectorField_weightMomentMap`: the Hamiltonian vector field of `μ^ξ` is the
  generator for the angles `α_i(ξ)`.
* `TauCeti.fderiv_weightMomentMap_apply_eq_zero_iff`: the critical points of `μ^ξ` are the zeros
  of the generator for the angles `α_i(ξ)`.
* `TauCeti.hasDerivAt_weightRotation_hamiltonianVectorField`: `t ↦ (t ξ) • z` is the integral
  curve of the Hamiltonian vector field of `μ^ξ` through `z`.
* `TauCeti.range_weightMomentMap`: the image of `μ` is the cone spanned by the `-α_i`; in
  particular `μ` takes values in the span of the weights (`TauCeti.weightMomentMap_mem_span`).
* `Module.Basis.range_weightMomentMap_neg`: when the negated weights form a basis `b` of `𝔱*`,
  the image of `μ` is the cone of covectors with nonnegative coordinates in `b`.
* `Module.Basis.range_weightMomentMap_of_repr`: when the weights are the coordinates in a basis `b`
  of `𝔱`, the image of `μ` is the cone of covectors which are nonpositive on `b`.
* `TauCeti.exists_nonneg_forall_apply_eq_sum_of_add_range_weightMomentMap_eq`: if two families of
  weights give the same image modulo the annihilator of a set `S`, then on `S` every weight of
  either family is a nonnegative combination of the weights of the other.
* `TauCeti.exists_equiv_forall_apply_eq_of_add_range_weightMomentMap_eq`: two families of weights
  with the same image modulo the annihilator of a subspace `S`, the same points of `S` with values
  in `2πℤ`, and at most `dim S` members not vanishing on `S`, agree on `S` after reindexing.
* `TauCeti.weightRotation_apply_eq_self_iff`, `TauCeti.weightGenerator_apply_eq_zero_iff`: the
  stabilizer and the infinitesimal stabilizer of a point; coordinatewise,
  `TauCeti.weightRotation_apply_eq_self_iff_apply`.
* `TauCeti.weightRotation_neg_apply_eq_self_iff`, `TauCeti.weightRotation_neg_apply_eq_iff`: the
  stabilizer of a point, and when two rotations agree at a point, with angles in `ℝ / 2πℤ`.
* `TauCeti.mem_ker_weightGenerator_iff`: the kernel of the generator of `θ` is the subspace of
  `z` with `z_i = 0` whenever `θ_i ≠ 0`.
* `TauCeti.finrank_ker_weightGenerator`: the kernel of the generator of `θ` has dimension twice
  the number of `i` with `θ_i = 0`.

## References

* Victor Guillemin and Shlomo Sternberg, *Convexity properties of the moment mapping*, Invent.
  Math. 67 (1982), Section 2.
* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Math. 1764, Springer
  (2001), Sections 22 and 27–29.
-/

public section

noncomputable section

namespace TauCeti

open Real

variable {ι : Type*}

/-- The half squared radii `Φ(q, p) = ((q_i² + p_i²) / 2)_i` of a point `(q, p)` of `ℂ^ι`, that
is, the halved squared moduli `|z_i|² / 2` of its coordinates `z_i = q_i + i p_i`. -/
def halfSqRadii (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ι → ℝ :=
  fun i ↦ (x.1 i ^ 2 + x.2 i ^ 2) / 2

-- Let hypotheses about a radius simplify it before expanding it into real coordinates.
@[simp low]
theorem halfSqRadii_apply (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    halfSqRadii x i = (x.1 i ^ 2 + x.2 i ^ 2) / 2 :=
  (rfl)

/-- The squared norm of a complex coordinate is twice its half squared radius. -/
@[grind =]
theorem norm_complexEuclideanEquivRealProd_symm_apply_sq
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    ‖(complexEuclideanEquivRealProd ι).symm x i‖ ^ 2 = 2 * halfSqRadii x i := by
  rw [complexEuclideanEquivRealProd_symm_apply, Complex.sq_norm, Complex.normSq_add_mul_I,
    halfSqRadii_apply, mul_div_cancel₀ _ two_ne_zero]

/-- The norm of a complex coordinate is the square root of twice its half squared radius. -/
theorem norm_complexCoordCLM_apply (i : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖complexCoordCLM i x‖ = √(2 * halfSqRadii x i) := by
  rw [complexCoordCLM_apply, ← norm_complexEuclideanEquivRealProd_symm_apply_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- A complex coordinate vanishes exactly when its half squared radius vanishes. -/
@[simp↓]
theorem complexEuclideanEquivRealProd_symm_apply_eq_zero_iff
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    (complexEuclideanEquivRealProd ι).symm x i = 0 ↔ halfSqRadii x i = 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero,
    norm_complexEuclideanEquivRealProd_symm_apply_sq, mul_eq_zero]
  simp

/-- The half squared radii lie in the closed orthant. -/
theorem halfSqRadii_nonneg (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : 0 ≤ halfSqRadii x :=
  fun i ↦ by rw [Pi.zero_apply, halfSqRadii_apply]; positivity

/-- The half squared radii depend continuously on the point. -/
@[fun_prop]
theorem continuous_halfSqRadii : Continuous (halfSqRadii (ι := ι)) :=
  continuous_pi fun i ↦ by simp only [halfSqRadii_apply]; fun_prop

/-- The half squared radii take every value in the closed orthant. -/
theorem range_halfSqRadii : Set.range (halfSqRadii (ι := ι)) = Set.Ici 0 := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 halfSqRadii_nonneg) fun s hs ↦
    ⟨(WithLp.toLp 2 fun i ↦ √(2 * s i), 0), ?_⟩
  ext i
  simp only [halfSqRadii_apply, PiLp.zero_apply]
  rw [sq_sqrt (mul_nonneg zero_le_two (hs i))]
  ring

open Filter Topology in
/-- **Points of `ℂ^ι` supported on given coordinates.** For an injective family `κ` of coordinates
and a finite set `S` of its indices, there are points `z` of `ℂ^ι` arbitrarily close to `0` whose
coordinates `κ i`, `i ∈ S`, have the same half squared radius `ε > 0`, and whose other coordinates
vanish. -/
theorem frequently_halfSqRadii_eq {ι' : Type*} [DecidableEq ι'] {κ : ι' → ι}
    (hκ : Function.Injective κ) (S : Finset ι') :
    ∃ᶠ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι in 𝓝 0, ∃ ε > 0,
      (∀ i, halfSqRadii z (κ i) = if i ∈ S then ε else 0) ∧
      ∀ k, (z.1 k ≠ 0 ∨ z.2 k ≠ 0) → ∃ i ∈ S, κ i = k := by
  classical
  let w₁ : ι → ℝ := fun k ↦ if k ∈ S.image κ then 1 else 0
  let w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (WithLp.toLp 2 w₁, 0)
  -- `t • w` is continuous in `t`, read in the product topology of `ℝ^ι`.
  have hc : Continuous fun t : ℝ ↦ t • w := by
    have : (fun t : ℝ ↦ t • w) = fun t ↦ (WithLp.toLp 2 (t • w₁), 0) := by
      ext t <;> simp [w]
    rw [this]
    exact ((PiLp.continuous_toLp 2 _).comp (continuous_id.smul continuous_const)).prodMk
      continuous_const
  have ht : Tendsto (fun t : ℝ ↦ t • w) (𝓝[>] 0) (𝓝 0) :=
    (hc.tendsto' 0 0 (zero_smul ℝ w)).mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
  refine ⟨t ^ 2 / 2, by positivity, fun i ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hi : i ∈ S <;> simp [halfSqRadii_apply, w, w₁, hκ.eq_iff, hi]
  · by_contra hne
    simp [w, w₁, hne] at hk

section Smooth

/-- The derivative of the half squared radii at `(q, p)`: `(δq, δp) ↦ (q_i δq_i + p_i δp_i)_i`. -/
theorem hasFDerivAt_halfSqRadii [Finite ι] (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    HasFDerivAt halfSqRadii
      (ContinuousLinearMap.pi fun i ↦
        x.1 i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _) +
          x.2 i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) x := by
  have := Fintype.ofFinite ι
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.1 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 i).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 i).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  convert ((h1.pow 2).add (h2.pow 2)).mul_const (1 / 2 : ℝ) using 1
  · funext y
    simp only [halfSqRadii_apply, Pi.add_apply]
    ring
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
    ring

/-- The derivative of the half squared radii at `(q, p)` sends `(δq, δp)` to
`(q_i δq_i + p_i δp_i)_i`. -/
@[simp]
theorem fderiv_halfSqRadii_apply [Finite ι] (x v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (i : ι) :
    fderiv ℝ halfSqRadii x v i = x.1 i * v.1 i + x.2 i * v.2 i := by
  have := Fintype.ofFinite ι
  simp [(hasFDerivAt_halfSqRadii x).fderiv]

/-- The half squared radii depend smoothly on the point. -/
@[fun_prop]
theorem contDiff_halfSqRadii [Fintype ι] {n : WithTop ℕ∞} :
    ContDiff ℝ n (halfSqRadii (ι := ι)) := by
  refine contDiff_pi.2 fun i ↦ ?_
  simp only [halfSqRadii_apply]
  fun_prop

end Smooth

section WeightRotation

variable [Fintype ι]

/-- The rotation `z_i ↦ exp(i θ_i) z_i` of `ℂ^ι`, written in the real coordinates
`z_i = q_i + i p_i` of `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
def weightRotation (θ : ι → ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.toLp 2 fun i ↦ cos (θ i) * x.1 i - sin (θ i) * x.2 i,
        WithLp.toLp 2 fun i ↦ sin (θ i) * x.1 i + cos (θ i) * x.2 i)
      map_add' := fun x y ↦ by ext i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i <;> simp <;> ring }

/-- The rotation `weightRotation θ` sends `(q, p)` to
`(cos θ_i q_i - sin θ_i p_i, sin θ_i q_i + cos θ_i p_i)_i`. -/
theorem weightRotation_apply (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation θ x = (WithLp.toLp 2 fun i ↦ cos (θ i) * x.1 i - sin (θ i) * x.2 i,
      WithLp.toLp 2 fun i ↦ sin (θ i) * x.1 i + cos (θ i) * x.2 i) :=
  (rfl)

@[simp]
theorem weightRotation_apply_fst (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (i : ι) : (weightRotation θ x).1 i = cos (θ i) * x.1 i - sin (θ i) * x.2 i :=
  (rfl)

@[simp]
theorem weightRotation_apply_snd (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (i : ι) : (weightRotation θ x).2 i = sin (θ i) * x.1 i + cos (θ i) * x.2 i :=
  (rfl)

/-- The rotation by the angles `θ` rotates the `k`-th plane of the standard Darboux basis of `ℂⁿ`
by the angle `θ k`; this is the image of its first vector. -/
theorem weightRotation_stdDarbouxBasis_zero {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    weightRotation θ (stdDarbouxBasis n (k, 0)) =
      cos (θ k) • stdDarbouxBasis n (k, 0) + sin (θ k) • stdDarbouxBasis n (k, 1) := by
  simp only [stdDarbouxBasis_zero, stdDarbouxBasis_one]
  ext j <;> by_cases hj : j = k <;> simp [weightRotation_apply_fst, weightRotation_apply_snd, hj]

/-- The rotation by the angles `θ` rotates the `k`-th plane of the standard Darboux basis of `ℂⁿ`
by the angle `θ k`; this is the image of its second vector. -/
theorem weightRotation_stdDarbouxBasis_one {n : ℕ} (θ : Fin n → ℝ) (k : Fin n) :
    weightRotation θ (stdDarbouxBasis n (k, 1)) =
      -sin (θ k) • stdDarbouxBasis n (k, 0) + cos (θ k) • stdDarbouxBasis n (k, 1) := by
  simp only [stdDarbouxBasis_zero, stdDarbouxBasis_one]
  ext j <;> by_cases hj : j = k <;> simp [weightRotation_apply_fst, weightRotation_apply_snd, hj]

/-- In the complex coordinates `z_i = q_i + i p_i` (`TauCeti.complexEuclideanEquivRealProd`), the
rotation `weightRotation θ` multiplies `z_i` by `cos θ_i + i sin θ_i`. -/
theorem complexEuclideanEquivRealProd_symm_weightRotation_apply (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    (complexEuclideanEquivRealProd ι).symm (weightRotation θ x) i =
      (cos (θ i) + sin (θ i) * Complex.I) * (complexEuclideanEquivRealProd ι).symm x i := by
  apply Complex.ext <;>
    simp only [complexEuclideanEquivRealProd_symm_apply, weightRotation_apply_fst,
      weightRotation_apply_snd, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im] <;>
    ring

/-- The rotation by the angles `θ` multiplies the complex coordinate `z_i` by `exp(i θ_i)`. -/
theorem complexCoordCLM_weightRotation (i : ι) (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexCoordCLM i (weightRotation θ x) =
      Complex.exp (θ i * Complex.I) * complexCoordCLM i x := by
  rw [complexCoordCLM_apply, complexCoordCLM_apply,
    complexEuclideanEquivRealProd_symm_weightRotation_apply,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The infinitesimal rotation `z_i ↦ i θ_i z_i` of `ℂ^ι`, that is `(q, p) ↦ (-θ p, θ q)`
coordinatewise: the velocity of `t ↦ weightRotation (t • θ)` at `t = 0`. -/
def weightGenerator (θ : ι → ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.toLp 2 fun i ↦ -(θ i * x.2 i), WithLp.toLp 2 fun i ↦ θ i * x.1 i)
      map_add' := fun x y ↦ by ext i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i <;> simp <;> ring }

@[simp]
theorem weightGenerator_apply_fst (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (i : ι) : (weightGenerator θ x).1 i = -(θ i * x.2 i) :=
  (rfl)

@[simp]
theorem weightGenerator_apply_snd (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (i : ι) : (weightGenerator θ x).2 i = θ i * x.1 i :=
  (rfl)

@[simp]
theorem weightRotation_zero : weightRotation (0 : ι → ℝ) = ContinuousLinearMap.id ℝ _ := by
  ext x i <;> simp

/-- Rotations preserve the half squared radii. -/
@[simp]
theorem halfSqRadii_weightRotation (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    halfSqRadii (weightRotation θ x) = halfSqRadii x := by
  ext i
  simp only [halfSqRadii_apply, weightRotation_apply_fst, weightRotation_apply_snd]
  linear_combination (x.1 i ^ 2 + x.2 i ^ 2) / 2 * sin_sq_add_cos_sq (θ i)

/-- Rotations compose by adding angles. -/
theorem weightRotation_add (θ θ' : ι → ℝ) :
    weightRotation (θ + θ') = (weightRotation θ).comp (weightRotation θ') := by
  ext x i <;> simp [cos_add, sin_add] <;> ring

/-- The `n`-th power of a rotation, for composition, is the rotation by `n` times the angles. -/
theorem weightRotation_nsmul (n : ℕ) (θ : ι → ℝ) :
    weightRotation (n • θ) = weightRotation θ ^ n := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih => rw [succ_nsmul, weightRotation_add, ih, pow_succ, ContinuousLinearMap.mul_def]

/-- Rotating by the angles `θ` and then by `-θ` gives back the point. -/
@[simp]
theorem weightRotation_neg_apply_weightRotation (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (-θ) (weightRotation θ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← weightRotation_add, neg_add_cancel,
    weightRotation_zero, ContinuousLinearMap.id_apply]

/-- Rotating by the angles `-θ` and then by `θ` gives back the point. -/
@[simp]
theorem weightRotation_apply_weightRotation_neg (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation θ (weightRotation (-θ) x) = x := by
  simpa only [neg_neg] using weightRotation_neg_apply_weightRotation (-θ) x

/-- Every rotation is injective, with inverse the rotation by the opposite angles. -/
theorem weightRotation_injective (θ : ι → ℝ) : Function.Injective (weightRotation θ) :=
  Function.LeftInverse.injective (weightRotation_neg_apply_weightRotation θ)

/-- The standard symplectic form `ω = Σ dq_j ∧ dp_j` of `ℂ^ι = ℝ^ι × ℝ^ι` in coordinates:
`ω(a, b) = Σ_j (a_{q,j} b_{p,j} - a_{p,j} b_{q,j})`. -/
theorem stdSymplecticForm_euclideanSpace_apply (a b : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm a b = ∑ j, (a.1 j * b.2 j - a.2 j * b.1 j) := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rotations preserve the standard symplectic form. -/
theorem stdSymplecticForm_weightRotation (θ : ι → ℝ)
    (x y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm (weightRotation θ x) (weightRotation θ y) = stdSymplecticForm x y := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    weightRotation_apply_fst, weightRotation_apply_snd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination (y.2 i * x.1 i - y.1 i * x.2 i) * sin_sq_add_cos_sq (θ i)

/-- Rotations commute with the complex structure `J(q, p) = (-p, q)` of `ℂ^ι`, multiplication by
`i`. -/
theorem weightRotation_product_apply (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation θ (AlmostComplexStructure.product _ x) =
      AlmostComplexStructure.product _ (weightRotation θ x) := by
  ext i <;> simp <;> ring

/-- The velocity of the rotation by the angles `t • θ` is the generator of `θ`. -/
theorem hasDerivAt_weightRotation_smul (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weightRotation (s • θ) x)
      (weightGenerator θ (weightRotation (t • θ) x)) t := by
  have h (f : ℝ → ι → ℝ) (f' : ι → ℝ) (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
      HasDerivAt (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ ι)) (WithLp.toLp 2 f') t :=
    (PiLp.hasFDerivAt_toLp 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.2 hf)
  have hc (i : ι) : HasDerivAt (fun s ↦ cos (s * θ i)) (-sin (t * θ i) * θ i) t := by
    simpa using ((hasDerivAt_id t).mul_const (θ i)).cos
  have hs (i : ι) : HasDerivAt (fun s ↦ sin (s * θ i)) (cos (t * θ i) * θ i) t := by
    simpa using ((hasDerivAt_id t).mul_const (θ i)).sin
  convert (h _ _ fun i ↦ ((hc i).mul_const (x.1 i)).sub ((hs i).mul_const (x.2 i))).prodMk
    (h _ _ fun i ↦ ((hs i).mul_const (x.1 i)).add ((hc i).mul_const (x.2 i))) using 1
  · funext s
    ext i <;> simp
  · ext i <;> simp <;> ring

/-- The rotation `weightRotation θ y` is jointly smooth in the angles `θ` and the point `y`. -/
theorem contDiff_weightRotation {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      weightRotation p.1 p.2 := by
  refine ContDiff.prodMk ((contDiff_piLp 2).2 fun i ↦ ?_) ((contDiff_piLp 2).2 fun i ↦ ?_) <;>
    fun_prop

/-- Rotating by angles whose cosines and sines are smooth at a point is smooth there, even if the
angles themselves are not. -/
theorem contDiffAt_weightRotation_of_cos_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {θ : E → ι → ℝ} {f : E → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} {x : E}
    (hcos : ∀ i, ContDiffAt ℝ n (fun y ↦ cos (θ y i)) x)
    (hsin : ∀ i, ContDiffAt ℝ n (fun y ↦ sin (θ y i)) x) (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y ↦ weightRotation (θ y) (f y)) x := by
  have h₁ (i) : ContDiffAt ℝ n (fun y ↦ (f y).1 i) x := (contDiffAt_piLp 2).1 hf.fst i
  have h₂ (i) : ContDiffAt ℝ n (fun y ↦ (f y).2 i) x := (contDiffAt_piLp 2).1 hf.snd i
  simp only [weightRotation_apply]
  refine ContDiffAt.prodMk ((contDiffAt_piLp 2).2 fun i ↦ ?_) ((contDiffAt_piLp 2).2 fun i ↦ ?_)
  · exact ((hcos i).mul (h₁ i)).sub ((hsin i).mul (h₂ i))
  · exact ((hsin i).mul (h₁ i)).add ((hcos i).mul (h₂ i))

/-- The derivative of the rotation `weightRotation θ y` in the angles and the point: varying the
angles by `a` and the point by `v` moves it by `weightRotation θ v + weightGenerator a
(weightRotation θ y)`. -/
theorem fderiv_weightRotation_apply (θ a : ι → ℝ)
    (y v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fderiv ℝ (fun p : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      weightRotation p.1 p.2) (θ, y) (a, v) =
      weightRotation θ v + weightGenerator a (weightRotation θ y) := by
  have hf := (contDiff_weightRotation (ι := ι) (n := 1).differentiable one_ne_zero
    (θ, y)).hasFDerivAt
  -- In the point, the rotation is the linear map `weightRotation θ`.
  have hv : fderiv ℝ (fun p : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
      weightRotation p.1 p.2) (θ, y) (0, v) = weightRotation θ v := by
    simpa using congrArg (· v)
      ((weightRotation θ).hasFDerivAt.unique (hf.comp y (hasFDerivAt_prodMk_right θ y))).symm
  -- In the angles, it is `t ↦ weightRotation (t • a) (weightRotation θ y)`, whose velocity at
  -- `t = 0` is the generator of `a` (`hasDerivAt_weightRotation_smul`).
  have hR : HasDerivAt (fun t : ℝ ↦ weightRotation (θ + t • a) y)
      (weightGenerator a (weightRotation θ y)) 0 := by
    have h := hasDerivAt_weightRotation_smul a (weightRotation θ y) 0
    rw [zero_smul, weightRotation_zero, ContinuousLinearMap.id_apply] at h
    refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_comm, weightRotation_add, ContinuousLinearMap.comp_apply]
  have hγ : HasDerivAt (fun t : ℝ ↦ (θ + t • a, y)) (a, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add θ).prodMk
      (hasDerivAt_const (0 : ℝ) y)
  have ha := (hf.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)).unique hR
  rw [show ((a, v) : (ι → ℝ) × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) = (a, 0) + (0, v) by
    simp, map_add, ha, hv, add_comm]

variable {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

/-- The moment map `μ(q, p) = -½ Σ_i (q_i² + p_i²) α_i` of the action of `𝔱` on `ℂ^ι` with
weights `α`, in the real coordinates `z_i = q_i + i p_i`. -/
def weightMomentMap (α : ι → StrongDual ℝ 𝔱) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    StrongDual ℝ 𝔱 :=
  ∑ i, (-(1 / 2) * (x.1 i ^ 2 + x.2 i ^ 2)) • α i

theorem weightMomentMap_def (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α x = ∑ i, (-(1 / 2) * (x.1 i ^ 2 + x.2 i ^ 2)) • α i :=
  (rfl)

@[simp]
theorem weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (ξ : 𝔱) :
    weightMomentMap α x ξ = -(1 / 2) * ∑ i, α i ξ * (x.1 i ^ 2 + x.2 i ^ 2) := by
  rw [weightMomentMap_def, _root_.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp; ring

@[simp]
theorem weightMomentMap_zero (α : ι → StrongDual ℝ 𝔱) : weightMomentMap α 0 = 0 := by
  simp [weightMomentMap]

/-- Precomposing the moment map of the weight model with a continuous linear map `r` gives the
moment map of the weight model of the weights `αᵢ ∘ r`. -/
@[simp]
theorem weightMomentMap_comp {𝔥 : Type*} [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]
    (α : ι → StrongDual ℝ 𝔱) (r : 𝔥 →L[ℝ] 𝔱) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (weightMomentMap α x).comp r = weightMomentMap (fun i ↦ (α i).comp r) x := by
  ext ξ
  simp

/-- The moment map of the weight model is homogeneous of degree two. -/
theorem weightMomentMap_smul (α : ι → StrongDual ℝ 𝔱) (c : ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α (c • x) = c ^ 2 • weightMomentMap α x := by
  simp only [weightMomentMap_def, Finset.smul_sum, smul_smul, Prod.smul_fst, Prod.smul_snd,
    PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring_nf

/-- The moment map of the weight model is continuous. -/
@[fun_prop]
theorem continuous_weightMomentMap (α : ι → StrongDual ℝ 𝔱) : Continuous (weightMomentMap α) := by
  unfold weightMomentMap
  fun_prop

open Topology in
/-- For linearly independent weights, in the form that `ξ ↦ (α_i(ξ))_i` maps `𝔱` onto `ℝ^ι`, the
preimages under the moment map of the neighbourhoods of `0 ∈ 𝔱*` form a basis of neighbourhoods
of `0 ∈ ℂ^ι`: every neighbourhood of `0` contains `μ⁻¹ U` for an open set `U ∋ 0`. -/
theorem exists_isOpen_preimage_weightMomentMap_subset
    {α : ι → StrongDual ℝ 𝔱} (hα : Function.Surjective (LinearMap.pi fun j ↦ (α j : 𝔱 →ₗ[ℝ] ℝ)))
    {N : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hN : N ∈ 𝓝 0) :
    ∃ U : Set (StrongDual ℝ 𝔱), IsOpen U ∧ 0 ∈ U ∧ weightMomentMap α ⁻¹' U ⊆ N := by
  -- For `ξ₁` with every weight `1`, `μ^{ξ₁} = -½ (‖q‖² + ‖p‖²)`, so a half-space does it.
  obtain ⟨ξ₁, hξ₁⟩ := hα fun _ ↦ (1 : ℝ)
  have hwξ₁ (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      weightMomentMap α z ξ₁ = -(1 / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    have h1 (k : ι) : α k ξ₁ = 1 := by simpa using congrFun hξ₁ k
    simp [h1, EuclideanSpace.real_norm_sq_eq, Finset.sum_add_distrib]
  obtain ⟨ε, hε, hball⟩ := exists_setOf_norm_fst_sq_add_norm_snd_sq_lt_subset hN
  refine ⟨{c | -(ε ^ 2 / 2) < c ξ₁},
    isOpen_lt continuous_const (ContinuousLinearMap.apply ℝ ℝ ξ₁).continuous,
    by simp [hε], fun z (hz : -(ε ^ 2 / 2) < weightMomentMap α z ξ₁) ↦
      hball (show ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < ε ^ 2 by rw [hwξ₁] at hz; linarith)⟩

/-- The moment map of the weight model is smooth. -/
@[fun_prop]
theorem contDiff_weightMomentMap (α : ι → StrongDual ℝ 𝔱) {n : WithTop ℕ∞} :
    ContDiff ℝ n (weightMomentMap α) := by
  unfold weightMomentMap
  fun_prop

/-- The component `μ^ξ = ⟨μ, ξ⟩` of the moment map of the weight model is smooth. -/
@[fun_prop]
theorem contDiff_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ weightMomentMap α x ξ :=
  (ContinuousLinearMap.apply ℝ ℝ ξ).contDiff.comp (contDiff_weightMomentMap α)

/-- The moment map of the weight model is the linear map `a ↦ Σ_i a_i (-α_i)` composed with the
half squared radii `(q_i² + p_i²) / 2`. -/
theorem weightMomentMap_eq_linearCombination_comp_halfSqRadii (α : ι → StrongDual ℝ 𝔱) :
    weightMomentMap α = Fintype.linearCombination ℝ (-α) ∘ halfSqRadii := by
  ext x : 1
  rw [weightMomentMap_def, Function.comp_apply, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [halfSqRadii_apply, Pi.neg_apply, smul_neg, ← neg_smul]
  congr 1
  ring

/-- The moment map is invariant under every rotation. -/
@[simp]
theorem weightMomentMap_weightRotation (α : ι → StrongDual ℝ 𝔱) (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α (weightRotation θ x) = weightMomentMap α x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simp only [weightRotation_apply_fst, weightRotation_apply_snd]
  linear_combination (x.1 i ^ 2 + x.2 i ^ 2) * sin_sq_add_cos_sq (θ i)

/-- The action of `𝔱` with weights `α` is additive: the rotation by `ξ + η` is the rotation by `η`
followed by the rotation by `ξ`. -/
theorem weightRotation_map_add_apply (α : ι → StrongDual ℝ 𝔱) (ξ η : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ α j (ξ + η)) x =
      weightRotation (fun j ↦ α j ξ) (weightRotation (fun j ↦ α j η) x) := by
  rw [← ContinuousLinearMap.comp_apply, ← weightRotation_add]
  congr 2
  funext j
  simp

/-- The element `0 ∈ 𝔱` acts as the identity. -/
theorem weightRotation_map_zero_apply (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (fun j ↦ α j 0) x = x := by
  simp [← Pi.zero_def]

/-- The orbit relation of the action of `𝔱` with weights `α` on the level `μ⁻¹(c)` of its moment
map: two points are related when a rotation carries one to the other. The rotations preserve the
level (`TauCeti.weightMomentMap_weightRotation`), so its classes are the orbits in the level. -/
def weightOrbitSetoid (α : ι → StrongDual ℝ 𝔱) (c : StrongDual ℝ 𝔱) :
    Setoid {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι // weightMomentMap α x = c} where
  r x y := ∃ ξ : 𝔱, weightRotation (fun j ↦ α j ξ) x.val = y.val
  iseqv :=
    ⟨fun x ↦ ⟨0, weightRotation_map_zero_apply α x.val⟩,
      fun ⟨ξ, h⟩ ↦ ⟨-ξ, by rw [← h, ← weightRotation_map_add_apply, neg_add_cancel,
        weightRotation_map_zero_apply]⟩,
      fun ⟨ξ, h⟩ ⟨η, h'⟩ ↦ ⟨η + ξ, by rw [weightRotation_map_add_apply, h, h']⟩⟩

/-- Two points of a level are related by the orbit setoid exactly when a rotation carries one to
the other. -/
@[simp]
theorem weightOrbitSetoid_apply {α : ι → StrongDual ℝ 𝔱} {c : StrongDual ℝ 𝔱}
    {x y : {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι // weightMomentMap α x = c}} :
    weightOrbitSetoid α c x y ↔ ∃ ξ : 𝔱, weightRotation (fun j ↦ α j ξ) x.val = y.val :=
  Iff.rfl

/-- The derivative of the moment map at `(q, p)`:
`(δq, δp) ↦ -Σ_i (q_i δq_i + p_i δp_i) α_i`. -/
theorem hasFDerivAt_weightMomentMap (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    HasFDerivAt (weightMomentMap α)
      (∑ i, ContinuousLinearMap.smulRight
        (-(x.1 i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _) +
          x.2 i • (PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))) (α i))
      x := by
  rw [show weightMomentMap α = fun y ↦ ∑ i, (-(1 / 2) * (y.1 i ^ 2 + y.2 i ^ 2)) • α i from
    funext (weightMomentMap_def α)]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.1 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.1 i).comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ y.2 i)
      ((PiLp.proj 2 (fun _ ↦ ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x.2 i).comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  refine ((((h1.pow 2).add (h2.pow 2)).const_mul (-(1 / 2) : ℝ)).smul_const
    (α i)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [one_div, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_add,
    neg_smul, ContinuousLinearMap.smulRight_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', PiLp.proj_apply, smul_eq_mul,
    ContinuousLinearMap.coe_snd']
  ring

/-- The derivative of the component `μ^ξ = ⟨μ, ξ⟩` of the moment map, in the form of Hamilton's
equations: its partial gradients at `(q, p)` are `-α(ξ) q` and `-α(ξ) p`, coordinatewise. -/
theorem hasFDerivAt_weightMomentMap_apply (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ weightMomentMap α y ξ)
      ((innerSL ℝ (WithLp.toLp 2 fun i ↦ -(α i ξ * x.1 i) : EuclideanSpace ℝ ι)).coprod
        (innerSL ℝ (WithLp.toLp 2 fun i ↦ -(α i ξ * x.2 i) : EuclideanSpace ℝ ι))) x := by
  refine ((ContinuousLinearMap.apply ℝ ℝ ξ).hasFDerivAt.comp x
    (hasFDerivAt_weightMomentMap α x)).congr_fderiv ?_
  ext v <;> simp [PiLp.inner_apply, mul_comm, mul_assoc]

/-- **The weight model is Hamiltonian.** The Hamiltonian vector field of the component
`μ^ξ = ⟨μ, ξ⟩` of the moment map is the generator of the rotation by the angles `α_i(ξ)`. -/
theorem hamiltonianVectorField_weightMomentMap (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    stdSymplecticForm.hamiltonianVectorField (fun y ↦ weightMomentMap α y ξ) x =
      weightGenerator (fun i ↦ α i ξ) x := by
  rw [stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_weightMomentMap_apply α ξ x)]
  ext i <;> simp

/-- **Critical points of a component of the moment map.** A point is critical for `μ^ξ` exactly
when the generator `ξ_M`, the rotation generator for the angles `α_i(ξ)`, vanishes there. -/
theorem fderiv_weightMomentMap_apply_eq_zero_iff (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    fderiv ℝ (fun y ↦ weightMomentMap α y ξ) x = 0 ↔ weightGenerator (fun i ↦ α i ξ) x = 0 := by
  rw [← SymplecticForm.hamiltonianVectorField_eq_zero_iff stdSymplecticForm,
    hamiltonianVectorField_weightMomentMap]

/-- The curve `t ↦ (t ξ) • z` is the integral curve of the Hamiltonian vector field of `μ^ξ`
through `z`. -/
theorem hasDerivAt_weightRotation_hamiltonianVectorField (α : ι → StrongDual ℝ 𝔱) (ξ : 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weightRotation (fun i ↦ α i (s • ξ)) x)
      (stdSymplecticForm.hamiltonianVectorField (fun y ↦ weightMomentMap α y ξ)
        (weightRotation (fun i ↦ α i (t • ξ)) x)) t := by
  simp only [map_smul, hamiltonianVectorField_weightMomentMap]
  exact hasDerivAt_weightRotation_smul (fun i ↦ α i ξ) x t

/-- The moment map of the weight model takes values in the span of the weights. -/
theorem weightMomentMap_mem_span (α : ι → StrongDual ℝ 𝔱)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightMomentMap α x ∈ Submodule.span ℝ (Set.range α) := by
  rw [weightMomentMap_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- **The local moment cone.** The image of the moment map is the convex cone spanned by the
negated weights `-α_i`. -/
theorem range_weightMomentMap (α : ι → StrongDual ℝ 𝔱) :
    Set.range (weightMomentMap α) = (PointedCone.hull ℝ (Set.range (-α)) : Set _) := by
  ext ν
  rw [SetLike.mem_coe, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i ↦ ⟨(1 / 2) * (x.1 i ^ 2 + x.2 i ^ 2), by positivity⟩, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nonneg.mk_smul, Pi.neg_apply, smul_neg, neg_mul]
    exact (neg_smul (1 / 2 * (x.1 i ^ 2 + x.2 i ^ 2)) (α i)).symm
  · rintro ⟨c, rfl⟩
    refine ⟨(WithLp.toLp 2 fun i ↦ √(2 * c i), 0), Finset.sum_congr rfl fun i _ ↦ ?_⟩
    have h : √(2 * (c i : ℝ)) ^ 2 = 2 * c i :=
      Real.sq_sqrt (mul_nonneg zero_le_two (c i).val_nonneg)
    rw [← Nonneg.coe_smul, Pi.neg_apply, smul_neg, ← neg_smul]
    congr 1
    simp only [PiLp.zero_apply, h]
    ring

/-- **The image of the weight model with a basis of negated weights.** If `b` is a basis of `𝔱*`,
the moment map `μ = ½ Σ_i (q_i² + p_i²) b_i` has image the cone of covectors whose coordinates in
`b` are nonnegative. -/
theorem _root_.Module.Basis.range_weightMomentMap_neg (b : Module.Basis ι ℝ (StrongDual ℝ 𝔱)) :
    Set.range (weightMomentMap (-⇑b)) = {ν | ∀ i, 0 ≤ b.repr ν i} := by
  rw [range_weightMomentMap, neg_neg]
  ext ν
  exact b.mem_pointedCone_hull_range_iff ν

/-- **The image of the weight model with a basis of weights is a simplicial cone.** If the weights
`α k` are the coordinates in a basis `b` of `𝔱`, the image of the moment map is the cone
`{ν | ν (b k) ≤ 0 for all k}`. -/
theorem _root_.Module.Basis.range_weightMomentMap_of_repr {α : ι → StrongDual ℝ 𝔱}
    (b : Module.Basis ι ℝ 𝔱) (hα : ∀ ξ k, b.repr ξ k = α k ξ) :
    Set.range (weightMomentMap α) = {ν | ∀ k, ν (b k) ≤ 0} := by
  classical
  have := Module.Finite.of_basis b
  -- The negated weights are the dual basis of `b`, read in `𝔱*`.
  let b' := (b.dualBasis.map LinearMap.toContinuousLinearMap).map (LinearEquiv.neg ℝ)
  have hb' : -⇑b' = α := funext fun k ↦ ContinuousLinearMap.ext fun ξ ↦ by
    simp [b', hα]
  rw [← hb', b'.range_weightMomentMap_neg]
  ext ν
  simp [b', Module.Basis.dualBasis_repr]

open scoped Pointwise in
/-- **Weights with the same cone modulo an annihilator.** If the annihilator of a set `S` plus the
image of the weight model of `α'` equals the annihilator of `S` plus the image of the weight model
of `α`, then on `S` every weight `α' j` is a nonnegative combination of the weights `α i`. -/
theorem exists_nonneg_forall_apply_eq_sum_of_add_range_weightMomentMap_eq {κ : Type*} [Fintype κ]
    {S : Set 𝔱} {α : ι → StrongDual ℝ 𝔱} {α' : κ → StrongDual ℝ 𝔱}
    (h : {ν : StrongDual ℝ 𝔱 | ∀ ξ ∈ S, ν ξ = 0} + Set.range (weightMomentMap α') =
      {ν : StrongDual ℝ 𝔱 | ∀ ξ ∈ S, ν ξ = 0} + Set.range (weightMomentMap α)) (j : κ) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ ∀ ξ ∈ S, α' j ξ = ∑ i, t i * α i ξ := by
  rw [range_weightMomentMap, range_weightMomentMap] at h
  have hj : -α' j ∈ {ν : StrongDual ℝ 𝔱 | ∀ ξ ∈ S, ν ξ = 0} +
      (PointedCone.hull ℝ (Set.range (-α')) : Set (StrongDual ℝ 𝔱)) :=
    ⟨0, fun _ _ ↦ rfl, _, Submodule.subset_span ⟨j, rfl⟩, zero_add _⟩
  rw [h] at hj
  obtain ⟨ν, hν, _, hc, hsum⟩ := hj
  rw [SetLike.mem_coe, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨c, rfl⟩ := hc
  refine ⟨fun i ↦ c i, fun i ↦ (c i).val_nonneg, fun ξ hξ ↦ ?_⟩
  have h1 := congrArg (fun φ : StrongDual ℝ 𝔱 ↦ φ ξ) hsum
  simp only [add_apply, neg_apply, hν ξ hξ, zero_add, sum_apply] at h1
  rw [← neg_neg (α' j ξ), ← h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [← Nonneg.coe_smul]

open scoped Pointwise in
/-- **Weights with the same cone, lattice and count agree.** Let `α` and `α'` be families of
weights on `𝔱`, indexed by finite types of the same cardinality, which separate the points of a
subspace `S` and each have at most `dim S` members not vanishing on `S`. If the annihilator of `S`
plus the image of the weight model is the same for `α` and `α'`, and a point of `S` has all values
`α i ξ` in `2πℤ` exactly when it has all values `α' j ξ` in `2πℤ`, then `α` and `α'` agree on `S`
after reindexing. -/
theorem exists_equiv_forall_apply_eq_of_add_range_weightMomentMap_eq
    {κ : Type*} [Fintype κ] {S : Submodule ℝ 𝔱} {α : ι → StrongDual ℝ 𝔱}
    {α' : κ → StrongDual ℝ 𝔱} (hcard : Fintype.card ι = Fintype.card κ)
    (hsep : ∀ ξ ∈ S, (∀ i, α i ξ = 0) → ξ = 0) (hsep' : ∀ ξ ∈ S, (∀ j, α' j ξ = 0) → ξ = 0)
    (hcnt : ∀ s : Finset ι, (∀ i ∈ s, ∃ ξ ∈ S, α i ξ ≠ 0) → s.card ≤ Module.finrank ℝ S)
    (hcnt' : ∀ s : Finset κ, (∀ j ∈ s, ∃ ξ ∈ S, α' j ξ ≠ 0) → s.card ≤ Module.finrank ℝ S)
    (hcone : {ν : StrongDual ℝ 𝔱 | ∀ ξ ∈ S, ν ξ = 0} + Set.range (weightMomentMap α) =
      {ν : StrongDual ℝ 𝔱 | ∀ ξ ∈ S, ν ξ = 0} + Set.range (weightMomentMap α'))
    (hint : ∀ ξ ∈ S, (∀ i, (2 * π)⁻¹ * α i ξ ∈ Set.range Int.cast) ↔
      ∀ j, (2 * π)⁻¹ * α' j ξ ∈ Set.range Int.cast) :
    ∃ e : ι ≃ κ, ∀ i, ∀ ξ ∈ S, α' (e i) ξ = α i ξ := by
  classical
  -- The weights restricted to `S`, normalized by `2π`.
  let r (φ : StrongDual ℝ 𝔱) : Module.Dual ℝ S := (2 * π)⁻¹ • ((φ : 𝔱 →ₗ[ℝ] ℝ) ∘ₗ S.subtype)
  have hr (φ : StrongDual ℝ 𝔱) (ξ : S) : r φ ξ = (2 * π)⁻¹ * φ ξ := rfl
  have h2π : (2 * π)⁻¹ ≠ 0 := by positivity
  have hr0 {φ : StrongDual ℝ 𝔱} {ξ : S} (h : r φ ξ = 0) : φ ξ = 0 :=
    (mul_eq_zero.1 h).resolve_left h2π
  have hne {φ : StrongDual ℝ 𝔱} (h : r φ ≠ 0) : ∃ ξ ∈ S, φ ξ ≠ 0 := by
    obtain ⟨ξ, hξ⟩ := not_forall.1 fun h' ↦ h (LinearMap.ext h')
    exact ⟨ξ, ξ.property, fun h0 ↦ hξ (by simp [hr, h0])⟩
  have hab (j : κ) : ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ r (α' j) = ∑ i, t i • r (α i) := by
    obtain ⟨t, ht, h⟩ := exists_nonneg_forall_apply_eq_sum_of_add_range_weightMomentMap_eq
      hcone.symm j
    exact ⟨t, ht, LinearMap.ext fun ξ ↦ by simp [hr, h ξ ξ.property, Finset.mul_sum, mul_left_comm]⟩
  have hba (i : ι) : ∃ t : κ → ℝ, (∀ j, 0 ≤ t j) ∧ r (α i) = ∑ j, t j • r (α' j) := by
    obtain ⟨t, ht, h⟩ := exists_nonneg_forall_apply_eq_sum_of_add_range_weightMomentMap_eq hcone i
    exact ⟨t, ht, LinearMap.ext fun ξ ↦ by simp [hr, h ξ ξ.property, Finset.mul_sum, mul_left_comm]⟩
  obtain ⟨e, he⟩ := exists_equiv_apply_eq_of_eq_sum_nonneg_of_mem_range_intCast_iff
    (a := fun i ↦ r (α i)) (b := fun j ↦ r (α' j)) hcard
    (fun ξ h0 ↦ Subtype.ext (hsep ξ ξ.property fun i ↦ hr0 (h0 i)))
    (fun ξ h0 ↦ Subtype.ext (hsep' ξ ξ.property fun j ↦ hr0 (h0 j)))
    (by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hcnt _ fun i hi ↦ hne (Finset.mem_filter.1 hi).2)
    (by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact hcnt' _ fun j hj ↦ hne (Finset.mem_filter.1 hj).2)
    hab hba fun ξ ↦ hint ξ ξ.property
  exact ⟨e, fun i ξ hξ ↦ mul_left_cancel₀ h2π (LinearMap.congr_fun (he i) ⟨ξ, hξ⟩)⟩

/-- **Stabilizers in the weight model, coordinatewise.** The rotation by `θ` fixes the
coordinate `z_i = q_i + i p_i` exactly when `z_i = 0` or `θ_i ∈ 2πℤ`. -/
theorem weightRotation_apply_eq_self_iff_apply (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    (weightRotation θ x).1 i = x.1 i ∧ (weightRotation θ x).2 i = x.2 i ↔
      (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → ∃ k : ℤ, k * (2 * π) = θ i := by
  rw [weightRotation_apply_fst, weightRotation_apply_snd, ← cos_eq_one_iff]
  constructor
  · rintro ⟨h1, h2⟩ hx
    have hpos : 0 < x.1 i ^ 2 + x.2 i ^ 2 := by
      rcases hx with hx | hx
      · positivity
      · positivity
    have h : (cos (θ i) - 1) * (x.1 i ^ 2 + x.2 i ^ 2) = 0 := by
      linear_combination x.1 i * h1 + x.2 i * h2
    linarith [(mul_eq_zero.mp h).resolve_right hpos.ne']
  · intro h
    by_cases hx : x.1 i ≠ 0 ∨ x.2 i ≠ 0
    · have hc := h hx
      have hs : sin (θ i) = 0 := by nlinarith [sin_sq_add_cos_sq (θ i)]
      simp [hc, hs]
    · obtain ⟨h1, h2⟩ := not_or.1 hx
      simp [not_not.1 h1, not_not.1 h2]

/-- **Stabilizers in the weight model.** The rotation by `θ` fixes `z` exactly when `θ_i ∈ 2πℤ`
for every coordinate `z_i = q_i + i p_i` that is nonzero. -/
theorem weightRotation_apply_eq_self_iff (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation θ x = x ↔ ∀ i, (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → ∃ k : ℤ, k * (2 * π) = θ i := by
  simp only [Prod.ext_iff, PiLp.ext_iff, ← forall_and]
  exact forall_congr' (weightRotation_apply_eq_self_iff_apply θ x)

/-- **Stabilizers in the weight model, on the circle.** The rotation by `-θ` fixes `z` exactly when
the class of `θ_i` in `ℝ / 2πℤ` vanishes for every coordinate `z_i = q_i + i p_i` that is
nonzero. -/
theorem weightRotation_neg_apply_eq_self_iff (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (-θ) x = x ↔
      ∀ i, (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → (θ i : AddCircle (2 * π)) = 0 := by
  rw [weightRotation_apply_eq_self_iff]
  refine forall₂_congr fun i _ ↦ ?_
  rw [AddCircle.coe_eq_zero_iff, Pi.neg_apply]
  simp only [zsmul_eq_mul]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

/-- The rotations of `z` by `-θ` and by `-t` agree exactly when `θ_i - t_i ∈ 2πℤ` at every
coordinate `z_i = q_i + i p_i` of `z` that is nonzero. -/
theorem weightRotation_neg_apply_eq_iff (θ t : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightRotation (-θ) x = weightRotation (-t) x ↔
      ∀ i, (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → ((θ i - t i : ℝ) : AddCircle (2 * π)) = 0 := by
  -- Rotating by `-θ` is rotating by `-(θ - t)` and then by `-t`. Cancel the injective rotation
  -- by `-t` and apply the fixed-point criterion to the angles `θ - t`.
  have hθ : -θ = -t + -(θ - t) := by abel
  rw [hθ, weightRotation_add, ContinuousLinearMap.comp_apply,
    (weightRotation_injective (-t)).eq_iff, weightRotation_neg_apply_eq_self_iff]
  simp only [Pi.sub_apply]

/-- **Infinitesimal stabilizers in the weight model.** The generator of `θ` vanishes at `z` exactly
when `θ_i = 0` for every coordinate `z_i = q_i + i p_i` that is nonzero. -/
theorem weightGenerator_apply_eq_zero_iff (θ : ι → ℝ)
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    weightGenerator θ x = 0 ↔ ∀ i, (x.1 i ≠ 0 ∨ x.2 i ≠ 0) → θ i = 0 := by
  simp only [Prod.ext_iff, PiLp.ext_iff, weightGenerator_apply_fst, weightGenerator_apply_snd,
    Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases hi with hi | hi
    · exact (h2 i).resolve_right hi
    · exact (h1 i).resolve_right hi
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> by_cases hi : x.1 i ≠ 0 ∨ x.2 i ≠ 0
    · exact Or.inl (h i hi)
    · exact Or.inr (by tauto)
    · exact Or.inl (h i hi)
    · exact Or.inr (by tauto)

/-- The kernel of the generator of the rotation by the angles `θ` is the subspace of `z` with
`z_i = q_i + i p_i = 0` whenever `θ_i ≠ 0`. -/
theorem mem_ker_weightGenerator_iff (θ : ι → ℝ) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    x ∈ LinearMap.ker (weightGenerator θ).toLinearMap ↔
      ∀ i, θ i ≠ 0 → x.1 i = 0 ∧ x.2 i = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, weightGenerator_apply_eq_zero_iff]
  exact forall_congr' fun i ↦ by tauto

end WeightRotation

/-- The real coordinates `(q, p) ↦ (q_i)_i ⊔ (p_i)_i` of `ℂ^ι`, indexed by `ι ⊕ ι`. -/
def weightModelCoords :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (ι → ℝ))).trans
    (LinearEquiv.sumArrowLequivProdArrow ι ι ℝ ℝ).symm

@[simp]
theorem weightModelCoords_apply_inl (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    weightModelCoords v (Sum.inl i) = v.1 i :=
  (rfl)

@[simp]
theorem weightModelCoords_apply_inr (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (i : ι) :
    weightModelCoords v (Sum.inr i) = v.2 i :=
  (rfl)

@[simp]
theorem weightModelCoords_symm_apply_fst (u : ι ⊕ ι → ℝ) (i : ι) :
    (weightModelCoords.symm u).1 i = u (Sum.inl i) :=
  (rfl)

@[simp]
theorem weightModelCoords_symm_apply_snd (u : ι ⊕ ι → ℝ) (i : ι) :
    (weightModelCoords.symm u).2 i = u (Sum.inr i) :=
  (rfl)

/-- In the real coordinates `(q_i)_i ⊔ (p_i)_i`, a subspace `W` of `ℂ^ι` cut out by `z_i = 0` for
every `i ∉ s` is spanned by the coordinates of the indices in `s`. -/
theorem map_weightModelCoords_eq_spanSubset [Finite ι]
    {W : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (s : Set ι)
    (hW : ∀ x, x ∈ W ↔ ∀ i ∉ s, x.1 i = 0 ∧ x.2 i = 0) :
    W.map weightModelCoords.toLinearMap = Pi.spanSubset ℝ (Sum.elim id id ⁻¹' s) := by
  ext u
  obtain ⟨v, rfl⟩ := weightModelCoords.surjective u
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, hW, Pi.mem_spanSubset_iff]
  simp only [Sum.forall, Set.mem_preimage, Sum.elim_inl, Sum.elim_inr, id_eq,
    weightModelCoords_apply_inl, weightModelCoords_apply_inr]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩

/-- A subspace `W` of `ℂ^ι` cut out by `z_i = 0` for every `i ∉ s` has real dimension twice the
number of elements of `s`. -/
theorem finrank_eq_two_mul_ncard_of_mem_iff [Finite ι]
    {W : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (s : Set ι)
    (hW : ∀ x, x ∈ W ↔ ∀ i ∉ s, x.1 i = 0 ∧ x.2 i = 0) :
    Module.finrank ℝ W = 2 * s.ncard := by
  rw [← weightModelCoords.finrank_map_eq, map_weightModelCoords_eq_spanSubset s hW,
    Pi.dim_spanSubset, Set.preimage, Set.ncard_setOf_sumElim id (· ∈ s)]
  simp only [id_eq, Set.ofPred_mem_eq]

section KerWeightGenerator

variable [Fintype ι]

/-- In the real coordinates `(q_i)_i ⊔ (p_i)_i`, the kernel of the generator of the rotation by the
angles `θ` is spanned by the coordinates whose angle vanishes. -/
theorem map_weightModelCoords_ker_weightGenerator (θ : ι → ℝ) :
    (LinearMap.ker (weightGenerator θ).toLinearMap).map weightModelCoords.toLinearMap =
      Pi.spanSubset ℝ {j | Sum.elim θ θ j = 0} := by
  rw [map_weightModelCoords_eq_spanSubset {i | θ i = 0} fun x ↦ by
    simpa only [Set.mem_ofPred_eq, ne_eq] using mem_ker_weightGenerator_iff θ x]
  congr 1
  ext (i | i) <;> simp

/-- **Fixed tangent directions in the weight model.** The kernel of the generator of the rotation
by the angles `θ` has dimension twice the number of `i` with `θ_i = 0`. -/
theorem finrank_ker_weightGenerator (θ : ι → ℝ) :
    Module.finrank ℝ (LinearMap.ker (weightGenerator θ).toLinearMap) =
      2 * {i | θ i = 0}.ncard :=
  finrank_eq_two_mul_ncard_of_mem_iff {i | θ i = 0} fun x ↦ by
    simpa only [Set.mem_ofPred_eq, ne_eq] using mem_ker_weightGenerator_iff θ x

end KerWeightGenerator

end TauCeti
