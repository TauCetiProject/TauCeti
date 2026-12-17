/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import TauCeti.Algebra.Star.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Geometry.Lie.MaurerCartan.Unitary
import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The connection form of a metric connection on the orthonormal frame bundle

Let `E → B` be a smooth Riemannian vector bundle with a covariant derivative `∇`
(Mathlib's `CovariantDerivative`), and let `V` be a real inner product space of the rank of `E`.
The orthonormal frames `V ≃ₗᵢ[ℝ] E b` form a smooth principal bundle
`TauCeti.OrthonormalFrameBundle.Fiber ℝ F E V` with structure group the orthogonal group
`O(V) = unitary (V →L[ℝ] V)`, whose Lie algebra is identified with the skew-adjoint endomorphisms of
`V` (`Unitary.lieAlgebraEquiv`). This file constructs the connection form on this principal bundle
that a metric-compatible `∇` induces; for the Levi-Civita connection of a Riemannian manifold it is
the Levi-Civita connection form on the orthonormal frame bundle
(`CovariantDerivative.leviCivitaConnection` is metric-compatible by
`CovariantDerivative.isMetricCompatible_leviCivitaConnection`).

**The connection matrix.** A family `s` of orthonormal frames, a local section of the frame bundle,
gives the sections `y ↦ s y v` of `E` for `v : V`. Read in the frame, their covariant derivatives
are the **connection matrix** of `∇` in `s`,

`Γ_s (X) v = (s b)⁻¹ (∇_X (s · v))`

(`CovariantDerivative.orthonormalFrameConnectionMatrix`, characterized by
`CovariantDerivative.orthonormalFrameConnectionMatrix_apply_apply` wherever the sections `s · v`
are differentiable). The definition writes `Γ_s` in a fixed orthonormal basis `(eₖ)` of `V`, with
entries `⟪s eⱼ, ∇_X (s eₖ)⟫` (`CovariantDerivative.inner_orthonormalFrameConnectionMatrix_apply`),
which makes it linear in `v` at every point. If `∇` is metric-compatible, then `Γ_s (X)` is
skew-adjoint (`CovariantDerivative.orthonormalFrameConnectionMatrix_mem_skewAdjoint`), since the
inner products `⟪s v, s w⟫ = ⟪v, w⟫` are constant. Its entries are the values of the covector
fields `⟪s eⱼ, ∇ (s eₖ)⟫`, so it is smooth where `s` and `∇` are, after composing with any
continuous linear map `L` out of the endomorphisms of `V`, for instance the identity
(`CovariantDerivative.contMDiffOn_clm_comp_orthonormalFrameConnectionMatrix`).

**The transformation law.** If `s' = s · g` near `b` for a map `g` into `O(V)`, so that
`s' y v = s y (g y v)`, then the Leibniz rule gives

`Γ_(s') = g⋆ dg + g⋆ Γ_s g`

(`CovariantDerivative.orthonormalFrameConnectionMatrix_of_eventuallyEq_smul`), where `g⋆ = g⁻¹`.
Under `Unitary.lieAlgebraEquiv`, `g⋆ dg` is the pullback `g^* θ` of the left Maurer–Cartan form
(`Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv`) and `g⋆ Γ g` is `Ad(g⁻¹) Γ`
(`Unitary.coe_lieAlgebraEquiv_adjointRepresentation`), so this is the transformation law
`A_(s') = Ad(g⁻¹) A_s + g^* θ` of the local potentials of a connection form.

**The connection form.** By the gluing of local potentials
(`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`), there is therefore a unique
connection form on the orthonormal frame bundle whose local potential along every smooth local
orthonormal frame `s` is the connection matrix `Γ_s`, read in the Lie algebra through the
projection `Unitary.skewAdjointPartLieAlgebra`
(`CovariantDerivative.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix`). It is
`CovariantDerivative.orthonormalFrameConnectionForm`, characterized by
`CovariantDerivative.isConnectionForm_orthonormalFrameConnectionForm`,
`CovariantDerivative.coe_lieAlgebraEquiv_mpullback_orthonormalFrameConnectionForm` and
`CovariantDerivative.eq_orthonormalFrameConnectionForm`. The local Gram–Schmidt frames of the
trivializations of `E` (`Bundle.Trivialization.contMDiffOn_orthonormalFrameAt`) supply a smooth
local orthonormal frame through every point.

## Main definitions

* `CovariantDerivative.orthonormalFrameConnectionMatrix`: the connection matrix `Γ_s` of `∇` in a
  family of orthonormal frames `s`.
* `CovariantDerivative.orthonormalFrameConnectionForm`: the connection form on the orthonormal
  frame bundle induced by a metric-compatible covariant derivative.

## Main results

* `CovariantDerivative.orthonormalFrameConnectionMatrix_apply_apply`:
  `Γ_s (X) v = (s b)⁻¹ (∇_X (s · v))`.
* `CovariantDerivative.contMDiffOn_clm_comp_orthonormalFrameConnectionMatrix`: the connection
  matrix, composed with any continuous linear map `L` (for instance the identity), is smooth where
  the frames and `∇` are.
* `CovariantDerivative.orthonormalFrameConnectionMatrix_mem_skewAdjoint`: for a metric connection
  the connection matrix is skew-adjoint.
* `CovariantDerivative.orthonormalFrameConnectionMatrix_of_eventuallyEq_smul`: the transformation
  law `Γ_(s · g) = g⋆ dg + g⋆ Γ_s g`.
* `CovariantDerivative.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix`: there is a
  unique connection form on the orthonormal frame bundle with local potentials the connection
  matrices.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter III, §1–§2 (the connection in the bundle of linear frames determined by a covariant
  derivative, and its local forms) and Chapter IV, §2 (metric connections and the bundle of
  orthonormal frames).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.4 (local descriptions of principal connections) and §11.10 (induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold Topology InnerProductSpace

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The connection matrix in a family of orthonormal frames -/

section Matrix

variable (cov : CovariantDerivative IB F E)

/-- The **connection matrix** `Γ_s` of a covariant derivative `∇` in a family `s` of orthonormal
frames of `E`, modelled on `V`: at `b` it sends a tangent vector `X` to the endomorphism of `V`
whose matrix entries in the standard orthonormal basis `(eₖ)` of `V` are `⟪s eⱼ, ∇_X (s eₖ)⟫`.
Where the sections `s · v` are differentiable it is `X ↦ (v ↦ (s b)⁻¹ (∇_X (s · v)))`
(`CovariantDerivative.orthonormalFrameConnectionMatrix_apply_apply`). -/
def orthonormalFrameConnectionMatrix (s : ∀ b, Fiber ℝ F E V b) (b : B) :
    TangentSpace IB b →L[ℝ] V →L[ℝ] V :=
  ∑ j, ∑ k, (innerSL ℝ ((s b).frame (stdOrthonormalBasis ℝ V j)) ∘L
      cov (fun y ↦ (s y).frame (stdOrthonormalBasis ℝ V k)) b).smulRight
    ((innerSL ℝ (stdOrthonormalBasis ℝ V k)).smulRight (stdOrthonormalBasis ℝ V j))

omit [VectorBundle ℝ F E] in
/-- The entries of the connection matrix in the standard orthonormal basis `(eₖ)` of `V` are
`⟪eⱼ, Γ_s (X) eₖ⟫ = ⟪s eⱼ, ∇_X (s · eₖ)⟫`. -/
theorem inner_orthonormalFrameConnectionMatrix_apply (s : ∀ b, Fiber ℝ F E V b) (b : B)
    (X : TangentSpace IB b) (j k : Fin (Module.finrank ℝ V)) :
    ⟪stdOrthonormalBasis ℝ V j,
        cov.orthonormalFrameConnectionMatrix s b X (stdOrthonormalBasis ℝ V k)⟫_ℝ =
      ⟪(s b).frame (stdOrthonormalBasis ℝ V j),
        cov (fun y ↦ (s y).frame (stdOrthonormalBasis ℝ V k)) b X⟫_ℝ := by
  simp [orthonormalFrameConnectionMatrix, inner_sum, inner_smul_right,
    OrthonormalBasis.inner_eq_ite]

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The section `y ↦ s y v` of `E` is the combination `∑ₖ ⟪eₖ, v⟫ • (s · eₖ)` of the sections of
the frame vectors, with constant coefficients. -/
private theorem frame_apply_eq_sum (s : ∀ b, Fiber ℝ F E V b) (v : V) :
    (fun y ↦ (s y).frame v) =
      ∑ k, ⟪stdOrthonormalBasis ℝ V k, v⟫_ℝ •
        fun y ↦ (s y).frame (stdOrthonormalBasis ℝ V k) := by
  funext y
  conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' v]
  simp [Finset.sum_apply, map_sum]

/-- **The connection matrix reads covariant derivatives in the frame.** Where the sections
`s · v` are differentiable, `Γ_s (X) v = (s b)⁻¹ (∇_X (s · v))`. -/
theorem orthonormalFrameConnectionMatrix_apply_apply {s : ∀ b, Fiber ℝ F E V b} {b : B}
    (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b) (X : TangentSpace IB b) (v : V) :
    cov.orthonormalFrameConnectionMatrix s b X v =
      (s b).frame.symm (cov (fun y ↦ (s y).frame v) b X) := by
  rw [frame_apply_eq_sum s v, cov.isCovariantDerivativeOnUniv.sum_smul_const _
    fun k _ ↦ hs (stdOrthonormalBasis ℝ V k), orthonormalFrameConnectionMatrix]
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, _root_.smul_apply, map_sum,
    _root_.map_smul]
  simp only [(s b).frame.symm_apply_eq_sum_inner (stdOrthonormalBasis ℝ V), smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- The covariant derivatives of the frame vectors are the columns of the connection matrix:
`s b (Γ_s (X) v) = ∇_X (s · v)`. -/
theorem frame_orthonormalFrameConnectionMatrix_apply_apply {s : ∀ b, Fiber ℝ F E V b} {b : B}
    (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b) (X : TangentSpace IB b) (v : V) :
    (s b).frame (cov.orthonormalFrameConnectionMatrix s b X v) =
      cov (fun y ↦ (s y).frame v) b X := by
  rw [cov.orthonormalFrameConnectionMatrix_apply_apply hs, LinearIsometryEquiv.apply_symm_apply]

/-- **The local expression of a covariant derivative in an orthonormal frame.** A section of `E`
that reads `y ↦ s y (u y)` in a family `s` of orthonormal frames, with `u : B → V` differentiable
at `b`, has covariant derivative `∇_X (s · u) = s b (du X + Γ_s (X) (u b))` at `b`: in the frame,
`∇` is `d + Γ_s`. -/
theorem frame_mvfderiv_add_orthonormalFrameConnectionMatrix_apply {s : ∀ b, Fiber ℝ F E V b}
    {u : B → V} {b : B} (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b) (hu : MDiffAt u b)
    (X : TangentSpace IB b) :
    (s b).frame (mvfderiv IB u b X + cov.orthonormalFrameConnectionMatrix s b X (u b)) =
      cov (fun y ↦ (s y).frame (u y)) b X := by
  set e := stdOrthonormalBasis ℝ V
  -- The coordinates `⟪eₖ, u⟫` of `u`, through which `s · u = ∑ₖ ⟪eₖ, u⟫ • (s · eₖ)`.
  let c (k : Fin (Module.finrank ℝ V)) (y : B) : ℝ := innerSL ℝ (e k) (u y)
  have hc (k) : MDiffAt (c k) b := (innerSL ℝ (e k)).mdifferentiableAt.comp b hu
  have hdc (k) : mvfderiv IB (c k) b X = ⟪e k, mvfderiv IB u b X⟫_ℝ := by
    have h := mvfderiv_comp_apply_of_differentiableAt (innerSL ℝ (e k)).differentiableAt hu X
    rw [(innerSL ℝ (e k)).fderiv] at h
    exact h
  have hsum : (fun y ↦ (s y).frame (u y)) = ∑ k, c k • fun y ↦ (s y).frame (e k) := by
    funext y
    conv_lhs => rw [← e.sum_repr' (u y)]
    simp [c, Finset.sum_apply, map_sum]
  rw [hsum, cov.isCovariantDerivativeOnUniv.sum fun k _ ↦ (hc k).smul_section (hs (e k)),
    _root_.sum_apply, Finset.sum_congr rfl fun k _ ↦
      cov.isCovariantDerivativeOnUniv.leibniz_apply (hs (e k)) (hc k) X]
  conv_lhs => rw [← e.sum_repr' (mvfderiv IB u b X), ← e.sum_repr' (u b)]
  -- Expand both sides in the frame; `hdc` is used before `c` is unfolded.
  simp only [hdc]
  simp only [map_add, map_sum, _root_.map_smul, Finset.sum_add_distrib, c, innerSL_apply_apply,
    cov.frame_orthonormalFrameConnectionMatrix_apply_apply hs]
  exact add_comm _ _

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F E IB]
  [IsContMDiffRiemannianBundle IB 1 F E]

/-- **The connection matrix of a metric connection is skew-adjoint.** If `∇` is
metric-compatible, then `Γ_s (X)` is a skew-adjoint endomorphism of `V` wherever the sections
`s · v` are differentiable, because the inner products `⟪s · v, s · w⟫ = ⟪v, w⟫` are constant. -/
theorem orthonormalFrameConnectionMatrix_mem_skewAdjoint (hcov : cov.IsMetricCompatible)
    {s : ∀ b, Fiber ℝ F E V b} {b : B} (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b)
    (X : TangentSpace IB b) :
    cov.orthonormalFrameConnectionMatrix s b X ∈ skewAdjoint (V →L[ℝ] V) := by
  set e := stdOrthonormalBasis ℝ V
  set Γ := cov.orthonormalFrameConnectionMatrix s b X
  let φ := (s b).frame
  -- The endomorphism `φ Γ φ⁻¹` of the fibre sends the frame vector `φ eₖ` to `∇_X (s · eₖ)`.
  let A : E b →ₗ[ℝ] E b :=
    (φ.toLinearEquiv : V →ₗ[ℝ] E b) ∘ₗ Γ.toLinearMap ∘ₗ (φ.symm.toLinearEquiv : E b →ₗ[ℝ] V)
  have hA (k : Fin (Module.finrank ℝ V)) :
      A ((e.toBasis.map φ.toLinearEquiv) k) = cov (fun y ↦ (s y).frame (e k)) b X := by
    simp [A, φ, Γ, cov.frame_orthonormalFrameConnectionMatrix_apply_apply hs]
  have hskew (p q : E b) : ⟪A p, q⟫_ℝ = -⟪p, A q⟫_ℝ :=
    hcov.inner_apply_eq_neg_inner_apply_of_eventuallyEq_const (e.toBasis.map φ.toLinearEquiv)
      (e := fun k y ↦ (s y).frame (e k)) (fun k ↦ hs (e k)) (fun k ↦ by simp [φ])
      (fun i j ↦ .of_forall fun y ↦ by simp [φ]) X hA p q
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  have h := hskew (φ v) (φ w)
  simp only [A, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.coe_coe, LinearIsometryEquiv.inner_map_map] at h
  rw [neg_apply, inner_neg_left, h, neg_neg]

end Matrix

/-! ### The transformation law -/

section Transformation

variable (cov : CovariantDerivative IB F E)

/-- **The transformation law of connection matrices.** If `s' = s · g` near `b` for a map `g`
into the orthogonal group differentiable at `b`, and the sections `s · v` are differentiable at
`b`, then `Γ_(s') = g⋆ dg + g⋆ Γ_s g` at `b`, with `g` read in `End(V)`. -/
theorem orthonormalFrameConnectionMatrix_of_eventuallyEq_smul {s s' : ∀ b, Fiber ℝ F E V b}
    {g : B → unitary (V →L[ℝ] V)} {b : B} (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b)
    (hg : MDifferentiableAt IB (Unitary.model (V →L[ℝ] V)) g b)
    (hss' : ∀ᶠ y in 𝓝 b, s' y = op (g y) • s y) (X : TangentSpace IB b) :
    cov.orthonormalFrameConnectionMatrix s' b X =
      star (g b : V →L[ℝ] V) * mvfderiv IB (fun y ↦ (g y : V →L[ℝ] V)) b X +
        star (g b : V →L[ℝ] V) * cov.orthonormalFrameConnectionMatrix s b X *
          (g b : V →L[ℝ] V) := by
  set e := stdOrthonormalBasis ℝ V
  have hgR : MDifferentiableAt IB 𝓘(ℝ, V →L[ℝ] V) (fun y ↦ (g y : V →L[ℝ] V)) b :=
    (Unitary.contMDiff_val.mdifferentiableAt (by simp)).comp b hg
  -- The coefficient `⟪eₖ, g y v⟫` of `s' y v` along `s y eₖ` is `g` read through a linear map.
  let L (v : V) (k : Fin (Module.finrank ℝ V)) : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (innerSL ℝ (e k)).comp (ContinuousLinearMap.apply ℝ V v)
  let c (v : V) (k : Fin (Module.finrank ℝ V)) (y : B) : ℝ := L v k (g y : V →L[ℝ] V)
  have hc (v : V) (k) : MDiffAt (c v k) b := (L v k).mdifferentiableAt.comp b hgR
  have hdc (v : V) (k) : mvfderiv IB (c v k) b X =
      ⟪e k, mvfderiv IB (fun y ↦ (g y : V →L[ℝ] V)) b X v⟫_ℝ := by
    have h := mvfderiv_comp_apply_of_differentiableAt (L v k).differentiableAt hgR X
    rw [(L v k).fderiv] at h
    exact h
  -- Near `b` the section `s' · v` is `∑ₖ cₖ • (s · eₖ)`.
  have hsum (v : V) : ∀ᶠ y in 𝓝 b,
      (s' y).frame v = (∑ k, c v k • fun y ↦ (s y).frame (e k)) y := by
    filter_upwards [hss'] with y hy
    rw [Finset.sum_apply, hy, Fiber.frame_smul_apply, unop_op]
    conv_lhs => rw [← e.sum_repr' ((g y : V →L[ℝ] V) v)]
    simp [c, L, map_sum]
  have hdiff (v : V) : MDiffAt (T% (∑ k, c v k • fun y ↦ (s y).frame (e k))) b := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun k (y : B) ↦ c v k y • (s y).frame (e k)) (s := Finset.univ)
      fun k _ ↦ (hc v k).smul_section (hs (e k))
  have hs' (v : V) : MDiffAt (T% fun y ↦ (s' y).frame v) b :=
    (hdiff v).congr_of_eventuallyEq <| (hsum v).mono fun y hy ↦ by simp only [hy]
  have hb : s' b = op (g b) • s b := hss'.self_of_nhds
  have h₁ (v : V) : ∑ k, c v k b • cov.orthonormalFrameConnectionMatrix s b X (e k) =
      cov.orthonormalFrameConnectionMatrix s b X ((g b : V →L[ℝ] V) v) := by
    conv_rhs => rw [← e.sum_repr' ((g b : V →L[ℝ] V) v), map_sum]
    simp [c, L]
  ext v
  rw [cov.orthonormalFrameConnectionMatrix_apply_apply hs',
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem (hs' v) (hsum v),
    cov.isCovariantDerivativeOnUniv.sum fun k _ ↦ (hc v k).smul_section (hs (e k)),
    _root_.sum_apply, Finset.sum_congr rfl fun k _ ↦
      cov.isCovariantDerivativeOnUniv.leibniz_apply (hs (e k)) (hc v k) X,
    hb, Fiber.frame_smul_symm_apply, unop_op, map_sum]
  simp only [map_add, _root_.map_smul, LinearIsometryEquiv.symm_apply_apply,
    ← cov.orthonormalFrameConnectionMatrix_apply_apply hs, hdc, Finset.sum_add_distrib, h₁,
    e.sum_repr']
  -- Both sides are `g⋆ (Γ_s (X) (g v)) + g⋆ (dg (X) v)`, in the opposite order.
  rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
  exact add_comm _ _

end Transformation

/-! ### The connection form -/

section ConnectionForm

/- The model space of the orthogonal group `unitary (V →L[ℝ] V)`, which is its Lie algebra. -/
local notation "𝔬(" V ")" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (unitarySubgroup (V →L[ℝ] V)ˣ))

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The norm of the model space of the orthogonal group, cached here: searching for it through the
ambient Lie algebra of the units exceeds the default typeclass search budget. -/
private local instance instNormedAddCommGroupOrthogonalModel : NormedAddCommGroup 𝔬(V) :=
  Unitary.instNormedAddCommGroupModel

/-- The real normed space structure of the model space of the orthogonal group, cached as
`instNormedAddCommGroupOrthogonalModel` is. -/
private local instance instNormedSpaceOrthogonalModel : NormedSpace ℝ 𝔬(V) :=
  Unitary.instNormedSpaceModel

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] (cov : CovariantDerivative IB F E)

/-- The local potential of the connection form along a family of orthonormal frames: the skew part
of the connection matrix, read in the Lie algebra of the orthogonal group. -/
private def framePotential (s : ∀ b, Fiber ℝ F E V b) : RoughForm IB B 𝔬(V) 1 := fun b ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB b) 𝔬(V) (0 : Fin 1)
    (Unitary.skewAdjointPartLieAlgebra (V →L[ℝ] V) ∘L cov.orthonormalFrameConnectionMatrix s b)

/-- The local potential is the connection matrix, read in the Lie algebra. -/
private theorem coe_lieAlgebraEquiv_framePotential (hcov : cov.IsMetricCompatible)
    {s : ∀ b, Fiber ℝ F E V b} {b : B} (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b)
    (X : TangentSpace IB b) :
    (Unitary.lieAlgebraEquiv (V →L[ℝ] V) (framePotential cov s b ![X]) : V →L[ℝ] V) =
      cov.orthonormalFrameConnectionMatrix s b X := by
  simp only [framePotential, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  -- The composite applied to `X` is `skewAdjointPartLieAlgebra (Γ_s X)` by definition of the
  -- composite; `ContinuousLinearMap.comp_apply` does not fire because the codomain of
  -- `Unitary.skewAdjointPartLieAlgebra` is only definitionally the model space `𝔬(V)`.
  exact Unitary.coe_lieAlgebraEquiv_skewAdjointPartLieAlgebra_of_mem
    (cov.orthonormalFrameConnectionMatrix_mem_skewAdjoint hcov hs X)

/-- **The transformation law of the local potentials.** If `s' = s · g` near `b`, then the local
potentials satisfy `A_(s') - g^* θ = Ad(g⁻¹) A_s` at `b`, the transformation law of the local
potentials of a connection form, with `θ` the left Maurer–Cartan form of the orthogonal group. -/
private theorem framePotential_sub_mpullback_leftMaurerCartanForm (hcov : cov.IsMetricCompatible)
    {s s' : ∀ b, Fiber ℝ F E V b} {g : B → unitary (V →L[ℝ] V)} {b : B}
    (hs : ∀ v, MDiffAt (T% fun y ↦ (s y).frame v) b)
    (hs' : ∀ v, MDiffAt (T% fun y ↦ (s' y).frame v) b)
    (hg : MDifferentiableAt IB (Unitary.model (V →L[ℝ] V)) g b)
    (hss' : ∀ᶠ y in 𝓝 b, s' y = op (g y) • s y) (X : TangentSpace IB b) :
    framePotential cov s' b ![X] - mpullback (F := 𝔬(V)) IB (Unitary.model (V →L[ℝ] V)) g
        (leftMaurerCartanForm (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))).val b ![X] =
      Lie.adjointContinuousLinearMap (I := Unitary.model (V →L[ℝ] V)) (g b)⁻¹
        (framePotential cov s b ![X]) := by
  have hv : (fun k ↦ mfderiv IB (Unitary.model (V →L[ℝ] V)) g b (![X] k)) =
      ![mfderiv IB (Unitary.model (V →L[ℝ] V)) g b X] := by
    ext k
    fin_cases k
    rfl
  -- The subtraction is that of the model space, which `map_sub` sees through the Lie algebra.
  have hsub := map_sub (Unitary.lieAlgebraEquiv (V →L[ℝ] V)) (framePotential cov s' b ![X])
    (mpullback (F := 𝔬(V)) IB (Unitary.model (V →L[ℝ] V)) g
      (leftMaurerCartanForm (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))).val b ![X])
  refine (Unitary.lieAlgebraEquiv (V →L[ℝ] V)).injective (Subtype.ext ?_)
  refine (congrArg Subtype.val hsub).trans ?_
  rw [AddSubgroupClass.coe_sub, mpullback_apply, hv]
  have h₁ := coe_lieAlgebraEquiv_framePotential cov hcov hs' X
  have h₂ := Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv hg X
  have h₃ := Unitary.coe_lieAlgebraEquiv_adjointRepresentation (g b)⁻¹
    (framePotential cov s b ![X])
  rw [coe_lieAlgebraEquiv_framePotential cov hcov hs,
    Lie.adjointRepresentation_apply (𝕜 := ℝ) (I := Unitary.model (V →L[ℝ] V)) (g b)⁻¹
      (framePotential cov s b ![X])] at h₃
  refine (congrArg₂ (· - ·) h₁ h₂).trans (Eq.trans ?_ h₃.symm)
  rw [cov.orthonormalFrameConnectionMatrix_of_eventuallyEq_smul hs hg hss']
  simp [← Unitary.star_eq_inv]

variable [IsManifold IB ∞ B] [T2Space B] [FiniteDimensional ℝ EB]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB] in
/-- **The connection matrix is smooth.** If `∇` is `C^∞` and the frame vectors of `s` are `C^∞`
sections over an open set `U`, then the connection matrix `Γ_s`, read through any continuous linear
map `L` out of the endomorphisms of `V` (for instance the identity), is a `C^∞` section over `U` of
the bundle of linear maps from the tangent bundle to the trivial bundle with fibre `W`. -/
theorem contMDiffOn_clm_comp_orthonormalFrameConnectionMatrix [ContMDiffCovariantDerivative cov ∞]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (V →L[ℝ] V) →L[ℝ] W)
    {s : ∀ b, Fiber ℝ F E V b} {U : Set B} (hU : IsOpen U)
    (hs : ∀ v, CMDiff[U] ∞ (T% fun y ↦ (s y).frame v)) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, EB →L[ℝ] W)) ∞
      (fun b ↦ TotalSpace.mk' (EB →L[ℝ] W) (E := fun y : B ↦ TangentSpace IB y →L[ℝ] Trivial B W y)
        b (L ∘L cov.orthonormalFrameConnectionMatrix s b)) U := by
  intro b hb
  refine ContMDiffAt.contMDiffWithinAt ?_
  set e := stdOrthonormalBasis ℝ V
  have hcov := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hU
  have hs' (v : V) : CMDiff[U] (∞ + 1) (T% fun y ↦ (s y).frame v) :=
    (hs v).of_le (by simp)
  -- `L Γ_s` is the combination of the entries `⟪s eⱼ, ∇ (s eₖ)⟫` of `Γ_s` with the images under `L`
  -- of the matrix units as constant coefficients.
  have hsum (y : B) : L ∘L cov.orthonormalFrameConnectionMatrix s y =
      ∑ j, ∑ k, (innerSL ℝ ((s y).frame (e j)) ∘L
        cov (fun y ↦ (s y).frame (e k)) y).smulRight (L ((innerSL ℝ (e k)).smulRight (e j))) := by
    ext X
    simp [orthonormalFrameConnectionMatrix, e]
  simp only [hsum]
  refine ContMDiffAt.sum_section fun j _ ↦ ContMDiffAt.sum_section fun k _ ↦ ?_
  have hθ := (((hs' (e j) b hb).of_le le_self_add).innerSL_bundle.clm_bundle_comp
    (hcov.contMDiff (hs' (e k)) b hb)).contMDiffAt (hU.mem_nhds hb)
  exact hθ.clm_bundle_smulRight (F' := W) (W := Trivial B W)
    (Bundle.Trivial.contMDiffAt_mk_iff.2 ⟨contMDiffAt_id, contMDiffAt_const⟩)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F E IB] in
/-- The local potential is smooth where the frames are. -/
private theorem contMDiffOn_framePotential [ContMDiffCovariantDerivative cov ∞]
    {s : ∀ b, Fiber ℝ F E V b} {U : Set B} (hU : IsOpen U)
    (hs : ∀ v, CMDiff[U] ∞ (T% fun y ↦ (s y).frame v)) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] 𝔬(V))) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] 𝔬(V)) b (framePotential cov s b)) U :=
  fun b hb ↦ ContMDiffAt.contMDiffWithinAt <|
    (contMDiffAt_ofSubsingleton_iff (V := Trivial B 𝔬(V))).2 <|
      (cov.contMDiffOn_clm_comp_orthonormalFrameConnectionMatrix (W := 𝔬(V))
        (Unitary.skewAdjointPartLieAlgebra (V →L[ℝ] V)) hU hs b hb).contMDiffAt (hU.mem_nhds hb)

variable [SigmaCompactSpace B] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ V = Module.finrank ℝ F)] [ContMDiffCovariantDerivative cov ∞]

/-- **The connection form of a metric connection on the orthonormal frame bundle.** A
metric-compatible `C^∞` covariant derivative `∇` on a smooth Riemannian vector bundle `E`
determines a unique connection form on its orthonormal frame bundle whose local potential along
every smooth local orthonormal frame `s` is the connection matrix `Γ_s` of `∇`, read in the Lie
algebra of the orthogonal group through `Unitary.lieAlgebraEquiv`. -/
theorem existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix
    (hcov : cov.IsMetricCompatible) :
    ∃! A : SmoothForm (IB.prod (Unitary.model (V →L[ℝ] V)))
        (ManifoldTotalSpace (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)) 𝔬(V) 1,
      PrincipalBundle.IsConnectionForm A ∧
        ∀ (U : Set B) (s : ∀ b, Fiber ℝ F E V b), IsOpen U →
          ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) ∞
            (fun b ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
              ⟨b, s b⟩) U →
          ∀ b ∈ U, ∀ X : TangentSpace IB b,
            (Unitary.lieAlgebraEquiv (V →L[ℝ] V)
              (mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
                (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
                  ⟨y, s y⟩) A.val b ![X]) : V →L[ℝ] V) =
              cov.orthonormalFrameConnectionMatrix s b X := by
  -- Glue the potentials along all smooth local orthonormal frames.
  let ι := {p : Set B × (∀ b, Fiber ℝ F E V b) // IsOpen p.1 ∧
    ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
        ⟨b, p.2 b⟩) p.1}
  -- The frame vectors of a smooth local frame are smooth sections over its domain.
  have hframe (i : ι) (v : V) : CMDiff[i.val.1] ∞ (T% fun y ↦ (i.val.2 y).frame v) :=
    OrthonormalFrameBundle.contMDiffOn_totalSpace_iff.1 i.property.2 v
  have hframeAt (i : ι) {b : B} (hb : b ∈ i.val.1) (v : V) :
      MDiffAt (T% fun y ↦ (i.val.2 y).frame v) b :=
    ((hframe i v b hb).contMDiffAt (i.property.1.mem_nhds hb)).mdifferentiableAt (by simp)
  -- The Gram–Schmidt frames of the trivializations of `E` cover the base.
  have hcover (b : B) : ∃ i : ι, b ∈ i.val.1 := by
    let e := trivializationAt F E b
    let c := Module.finBasis ℝ F
    let o := (stdOrthonormalBasis ℝ V).reindex (finCongr (Fact.out :
      Module.finrank ℝ V = Module.finrank ℝ F))
    exact ⟨⟨(e.baseSet, fun y ↦ .ofFrame (e.orthonormalFrameAt c o y)), e.open_baseSet,
      e.contMDiffOn_orthonormalFrameAt c o⟩, mem_baseSet_trivializationAt F E b⟩
  obtain ⟨A, ⟨hA, hpot⟩, huniq⟩ := PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq
    (U := fun i : ι ↦ i.val.1) (fun i ↦ i.property.1) hcover (σ := fun i ↦ i.val.2)
    (fun i ↦ i.property.2) (a := fun i ↦ framePotential cov i.val.2)
    (fun i ↦ contMDiffOn_framePotential cov i.property.1 (hframe i))
    fun i j g b hbi hbj hg hji X ↦ framePotential_sub_mpullback_leftMaurerCartanForm cov hcov
      (hframeAt i hbi) (hframeAt j hbj) hg hji X
  refine ExistsUnique.intro A ⟨hA, ?_⟩ ?_
  · intro U s hU hs b hb X
    let i : ι := ⟨(U, s), hU, hs⟩
    exact (congrArg (fun ξ : 𝔬(V) ↦ (Unitary.lieAlgebraEquiv (V →L[ℝ] V) ξ : V →L[ℝ] V))
      (hpot i b hb X)).trans (coe_lieAlgebraEquiv_framePotential cov hcov (hframeAt i hb) X)
  · rintro A' ⟨hA', h'⟩
    refine huniq A' ⟨hA', fun i b hb X ↦ ?_⟩
    refine (Unitary.lieAlgebraEquiv (V →L[ℝ] V)).injective (Subtype.ext ?_)
    exact (h' i.val.1 i.val.2 i.property.1 i.property.2 b hb X).trans
      (coe_lieAlgebraEquiv_framePotential cov hcov (hframeAt i hb) X).symm

variable (V) in
/-- **The connection form of a metric connection** on the orthonormal frame bundle: the unique
connection form whose local potential along every smooth local orthonormal frame `s` is the
connection matrix `Γ_s` of `∇`
(`CovariantDerivative.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix`). For the
Levi-Civita connection of a Riemannian manifold it is the Levi-Civita connection form. -/
def orthonormalFrameConnectionForm (hcov : cov.IsMetricCompatible) :
    SmoothForm (IB.prod (Unitary.model (V →L[ℝ] V)))
      (ManifoldTotalSpace (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)) 𝔬(V) 1 :=
  (cov.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix (V := V) hcov).exists.choose

/-- The connection form of a metric connection is a connection form. -/
theorem isConnectionForm_orthonormalFrameConnectionForm (hcov : cov.IsMetricCompatible) :
    PrincipalBundle.IsConnectionForm (cov.orthonormalFrameConnectionForm V hcov) :=
  (cov.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix (V := V)
    hcov).exists.choose_spec.1

/-- **The local potentials of the connection form are the connection matrices.** Along a local
orthonormal frame `s`, smooth on an open set `U`, the connection form of a metric connection pulls
back to the connection matrix `Γ_s`, read in the Lie algebra of the orthogonal group. -/
theorem coe_lieAlgebraEquiv_mpullback_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) {U : Set B} {s : ∀ b, Fiber ℝ F E V b} (hU : IsOpen U)
    (hs : ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) ∞
      (fun b ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨b, s b⟩) U)
    {b : B} (hb : b ∈ U) (X : TangentSpace IB b) :
    (Unitary.lieAlgebraEquiv (V →L[ℝ] V)
      (mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
        (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩)
        (cov.orthonormalFrameConnectionForm V hcov).val b ![X]) : V →L[ℝ] V) =
      cov.orthonormalFrameConnectionMatrix s b X :=
  (cov.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix (V := V)
    hcov).exists.choose_spec.2 U s hU hs b hb X

/-- **Uniqueness of the connection form.** A connection form on the orthonormal frame bundle whose
local potential along every smooth local orthonormal frame is the connection matrix of `∇` is the
connection form of `∇`. -/
theorem eq_orthonormalFrameConnectionForm (hcov : cov.IsMetricCompatible)
    {A : SmoothForm (IB.prod (Unitary.model (V →L[ℝ] V)))
      (ManifoldTotalSpace (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)) 𝔬(V) 1}
    (hA : PrincipalBundle.IsConnectionForm A)
    (h : ∀ (U : Set B) (s : ∀ b, Fiber ℝ F E V b), IsOpen U →
      ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) ∞
        (fun b ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
          ⟨b, s b⟩) U →
      ∀ b ∈ U, ∀ X : TangentSpace IB b,
        (Unitary.lieAlgebraEquiv (V →L[ℝ] V)
          (mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
            (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
              ⟨y, s y⟩) A.val b ![X]) : V →L[ℝ] V) =
          cov.orthonormalFrameConnectionMatrix s b X) :
    A = cov.orthonormalFrameConnectionForm V hcov :=
  (cov.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix (V := V) hcov).unique ⟨hA, h⟩
    (cov.existsUnique_isConnectionForm_orthonormalFrameConnectionMatrix (V := V)
      hcov).exists.choose_spec

end ConnectionForm

end CovariantDerivative
