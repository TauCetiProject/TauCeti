/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Normal.Segment
import TauCeti.Analysis.Calculus.IteratedFDeriv.SliceLimit
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Normal rescaling of an almost complex structure along a pseudoholomorphic curve

Near an embedded pseudoholomorphic curve `C` in an almost complex manifold, choose coordinates
`(z, W) ∈ E × N` in which `C` is the zero section `E × {0}`, for instance through a tubular
map `F` of the normal bundle with `F(z, 0) = z`. The almost complex structure becomes a field
`J : E × N → (E × N →L[ℝ] E × N)`, and `C` is `J`-holomorphic exactly when `J(z, 0)` preserves the
tangent spaces `E × {0}` of the zero section, that is, the normal component of `J(z, 0) (v, 0)`
vanishes. Taubes studies pseudoholomorphic curves and Seiberg–Witten solutions near `C` in the
coordinates `Φ_a(z, W) = F(z, a W)`, which magnify the normal directions by `a⁻¹` as `a → 0`. In
the local coordinates this is the normal dilation `δ_a(z, W) = (z, a W)`, and the structure read
in the dilated coordinates is the pullback

`(δ_a^* J)(z, W) = S_a⁻¹ ∘ J(z, a W) ∘ S_a`,  `S_a (v, n) = (v, a n)`

(`TauCeti.normalDilation J a`; for `a ≠ 0` it is `OpenPartialHomeomorph.pullbackEnd` along the
dilation, `TauCeti.normalDilation_eq_pullbackEnd`, and the dilations compose,
`TauCeti.normalDilation_normalDilation`). For `a ≠ 0` the pullback of a family of almost complex
structures is again one (`TauCeti.AlmostComplexStructure.normalDilation`). Writing `J` in blocks
along `E × N`, the dilation multiplies the block `N → E` by `a` and divides the block `E → N` by
`a`. The latter vanishes on the zero section, so its quotient by `a` converges to its normal
derivative, and the limit is the
**normal linearization** of `J` along the zero section (`TauCeti.normalLinearization J`):

`J_N(z, W) (v, n) = (J_EE(z, 0) v,  ∂_W J_NE(z, 0)[W] v + J_NN(z, 0) n)`.

Read off from this coordinate formula (`TauCeti.normalLinearization_apply`), the vertical
directions `{0} × N` are `J_N`-invariant and the projection to `E` intertwines `J_N(z, W)` with
the structure `j(z) = J_EE(z, 0)` of the curve. The term `∂_W J_NE(z, 0)[W]`, linear in `W`, is
retained in the limit: it is the zeroth-order coefficient of the real-linear equation cut out by
the `J_N`-holomorphic graphs (last item below), the normal Cauchy–Riemann equation of the zero
section in these coordinates.

The coordinate field is only required to be defined, differentiable and almost complex on an open
set `Ω ⊆ E × N` around the relevant points of the zero section, as for the pullback of `J` by a
tubular map defined on a disk bundle. This file proves:

* **convergence in `Cᵏ`**: if `J` is `C^(k+1)` on an open `Ω` and the zero section is
  `J`-holomorphic where it meets `Ω`, then for every `i ≤ k` the `i`-th derivatives of `δ_a^* J`
  converge to those of `J_N` uniformly on every compact set `K` with `(z, 0) ∈ Ω` for
  `(z, W) ∈ K`, as `a → 0`, `a ≠ 0`
  (`TauCeti.tendstoUniformlyOn_iteratedFDeriv_normalDilation_of_isOpen`;
  `TauCeti.tendstoUniformlyOn_normalDilation_of_isOpen` for the fields themselves when `J` is
  `C¹`, and `TauCeti.tendstoUniformlyOn_iteratedFDeriv_normalDilation`,
  `TauCeti.tendstoUniformlyOn_normalDilation` for globally defined fields), so those derivatives
  are bounded on `K` uniformly in small `a`
  (`TauCeti.exists_eventually_forall_norm_iteratedFDeriv_normalDilation_le`). The proof writes
  `δ_a^* J` through Hadamard's lemma as a field depending smoothly on `(a, z, W)` jointly,
  including `a = 0`, where its value is `J_N`. It is smooth on the open set
  `TauCeti.normalSegmentDomain Ω` of parameters whose normal segments from `(z, 0)` to `(z, a W)`
  lie in `Ω`. Hadamard's lemma along these segments is stated for any function on `Ω` in
  `TauCeti.Analysis.Calculus.FDeriv.Normal.Segment`
  (`TauCeti.contDiffOn_integral_fderiv_normalSegmentDomain`,
  `TauCeti.inv_smul_sub_eq_integral_fderiv_of_mem_normalSegmentDomain`, and
  `TauCeti.integral_clm_fderiv_eq_integral_fderiv_of_mem_normalSegmentDomain` to pass a fixed
  linear map such as a block projection through the average), so that it also serves the normal
  dilations of maps. The convergence theorems take `N` complete, so that the average in
  Hadamard's lemma is a Bochner integral;
* **the rate `O(a)`**: if moreover `J` is `C²`, then `‖δ_a^* J(p) - J_N(p)‖ ≤ C |a|` for `p` in a
  compact set `K` as above and all small `a ≠ 0`
  (`TauCeti.exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen`,
  `TauCeti.exists_forall_norm_normalDilation_sub_normalLinearization_le`). At each point the
  constant is explicit:
  `‖δ_a^* J(z, W) - J_N(z, W)‖ ≤ |a| (‖J(z, a W)‖ + M₁ ‖W‖ + (M₂ / 2) ‖W‖²)` for a bound `M₁`
  on the derivative of `J` on the normal segment from `(z, 0)` to `(z, a W)` and a Lipschitz
  constant `M₂` of that derivative relative to `(z, 0)`, such as a bound on the second derivative
  (`TauCeti.norm_normalDilation_sub_normalLinearization_le`). The constant `M₂` enters through the
  block `E → N`, where `a⁻¹ J_NE(z, a W)` differs from `∂_W J_NE(z, 0)[W]` by a Taylor remainder
  divided by `a`;
* **the rate `O(a)` in `Cᵏ`**: if `J` is `C^(k+2)` on `Ω`, then for every `i ≤ k` the `i`-th
  derivatives satisfy `‖Dⁱ(δ_a^* J)(p) - Dⁱ J_N(p)‖ ≤ C |a|` for `p` in a compact set `K` as above
  and all small `a ≠ 0`
  (`TauCeti.exists_forall_norm_iteratedFDeriv_normalDilation_sub_normalLinearization_le_of_isOpen`,
  `TauCeti.exists_forall_norm_iteratedFDeriv_normalDilation_sub_normalLinearization_le`). This is
  the controlled `Cᵏ` convergence of Taubes's rescaled structures `Φ_a^* J → J_N` in the chart.
  The Hadamard form of `δ_a^* J` is `C^(k+1)` in `(a, z, W)` jointly, and the mean value
  inequality in `a` bounds the distance of its `i`-th derivatives in `(z, W)` from their values at
  `a = 0` (`ContDiffOn.exists_forall_norm_iteratedFDeriv_slice_sub_le`). For `i = 0` the previous
  item gives the same rate with explicit constants, and without completeness of `N`;
* the base block of `δ_a^* J` at `(z, W)` is that of `J` at `(z, a W)`
  (`TauCeti.fst_comp_normalDilation_comp_inl`), so it converges to the base block of `J` on the
  zero section uniformly on compact sets as `a → 0` when `J` is only continuous along the zero
  section (`TauCeti.tendstoUniformlyOn_fst_comp_normalDilation_comp_inl`);
* `J_N(z, W)` squares to `-1` when `J` squares to `-1` near `(z, 0)` and `J(z, 0)` preserves
  `E × {0}`
  (`TauCeti.normalLinearization_apply_normalLinearization_apply`); `J_N` is `Cᵐ` near `(z, W)`
  when `J` is `C^(m+1)` near `(z, 0)` (`TauCeti.contDiffAt_normalLinearization`); and it is
  invariant under every nonzero normal dilation (`TauCeti.normalDilation_normalLinearization`);
* a linear map `(v ↦ (v, D v))`, such as the derivative at `z` of the graph of a section `s` with
  `s(z) = W` and `D = ds(z)`, is complex linear from `j(z)` to `J_N(z, W)` exactly when
  `D ∘ j(z) = ∂_W J_NE(z, 0)[W] + J_NN(z, 0) ∘ D`
  (`TauCeti.normalLinearization_comp_prod_eq_iff`). So the `J_N`-holomorphic graphs are the
  solutions of a real-linear first-order equation in `s`, with the zeroth-order coefficient
  `W ↦ ∂_W J_NE(z, 0)[W]`. In terms of `TauCeti.cauchyRiemannOperator`, the Cauchy–Riemann defect
  of the graph of `s` for `J_N` is the normal component of the linearization
  `TauCeti.cauchyRiemannLinearization` of the Cauchy–Riemann operator of `J` at the zero section
  in the direction `(0, s)` (`TauCeti.cauchyRiemannOperator_normalLinearization`).

The coordinates are those of a fixed tubular chart: the global choice of `F` (Taubes uses a
foliation by `J`-holomorphic normal disks) is a separate construction.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N]

/-- **The normal dilation of an endomorphism field.** For a field `J` on `E × N` and `a : ℝ`, the
field `(z, W) ↦ S_a⁻¹ ∘ J(z, a W) ∘ S_a`, where `S_a (v, n) = (v, a n)`. For `a ≠ 0` it is the
pullback of `J` along the normal dilation `(z, W) ↦ (z, a W)`. -/
def normalDilation (J : E × N → E × N →L[ℝ] E × N) (a : ℝ) (p : E × N) : E × N →L[ℝ] E × N :=
  (ContinuousLinearMap.id ℝ E).prodMap (a⁻¹ • ContinuousLinearMap.id ℝ N) ∘L J (p.1, a • p.2) ∘L
    (ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ N)

theorem normalDilation_def (J : E × N → E × N →L[ℝ] E × N) (a : ℝ) (p : E × N) :
    normalDilation J a p =
      (ContinuousLinearMap.id ℝ E).prodMap (a⁻¹ • ContinuousLinearMap.id ℝ N) ∘L
        J (p.1, a • p.2) ∘L (ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ N) :=
  (rfl)

@[simp]
theorem normalDilation_apply (J : E × N → E × N →L[ℝ] E × N) (a : ℝ) (p v : E × N) :
    normalDilation J a p v =
      ((J (p.1, a • p.2) (v.1, a • v.2)).1, a⁻¹ • (J (p.1, a • p.2) (v.1, a • v.2)).2) := by
  simp [normalDilation, Prod.map]

@[simp]
theorem normalDilation_one (J : E × N → E × N →L[ℝ] E × N) : normalDilation J 1 = J := by
  funext p
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- Normal dilations compose: dilating by `a` and then by `b` is dilating by `a b`. -/
@[simp]
theorem normalDilation_normalDilation (J : E × N → E × N →L[ℝ] E × N) (a b : ℝ) :
    normalDilation (normalDilation J a) b = normalDilation J (a * b) := by
  funext p
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_smul, mul_comm]

/-- For `a ≠ 0` the normal dilation of `J` is its pullback (`OpenPartialHomeomorph.pullbackEnd`)
along the linear automorphism `(z, W) ↦ (z, a W)` of `E × N`. -/
theorem normalDilation_eq_pullbackEnd (J : E × N → E × N →L[ℝ] E × N) {a : ℝ} (ha : a ≠ 0) :
    normalDilation J a = OpenPartialHomeomorph.pullbackEnd
      (Homeomorph.toOpenPartialHomeomorph (ContinuousLinearEquiv.toHomeomorph
        ((ContinuousLinearEquiv.refl ℝ E).prodCongr
          (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : N ≃L[ℝ] N)))) J := by
  funext p
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [OpenPartialHomeomorph.pullbackEnd_apply, ContinuousLinearEquiv.fderiv, Prod.map,
    Units.smul_def]

/-- **The normal linearization of an endomorphism field along the zero section**:
`J_N(z, W) (v, n) = (J_EE(z, 0) v, ∂_W J_NE(z, 0)[W] v + J_NN(z, 0) n)`, where `J_EE`, `J_NE`
and `J_NN` are the blocks of `J` along `E × N`. It is the limit of the normal dilations of `J` when
`J` is `C¹` near the zero section and the zero section is `J`-holomorphic
(`TauCeti.tendstoUniformlyOn_normalDilation_of_isOpen`, which takes `N` complete). -/
def normalLinearization (J : E × N → E × N →L[ℝ] E × N) (p : E × N) : E × N →L[ℝ] E × N :=
  ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N ∘L J (p.1, 0) ∘L
      ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N +
    ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N ∘L
      (fderiv ℝ J (p.1, 0) (0, p.2) ∘L ContinuousLinearMap.inl ℝ E N ∘L
          ContinuousLinearMap.fst ℝ E N +
        J (p.1, 0) ∘L ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N)

theorem normalLinearization_def (J : E × N → E × N →L[ℝ] E × N) (p : E × N) :
    normalLinearization J p =
      ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N ∘L J (p.1, 0) ∘L
          ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N +
        ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N ∘L
          (fderiv ℝ J (p.1, 0) (0, p.2) ∘L ContinuousLinearMap.inl ℝ E N ∘L
              ContinuousLinearMap.fst ℝ E N +
            J (p.1, 0) ∘L ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N) :=
  (rfl)

@[simp]
theorem normalLinearization_apply (J : E × N → E × N →L[ℝ] E × N) (p v : E × N) :
    normalLinearization J p v =
      ((J (p.1, 0) (v.1, 0)).1,
        (fderiv ℝ J (p.1, 0) (0, p.2) (v.1, 0)).2 + (J (p.1, 0) (0, v.2)).2) := by
  simp [normalLinearization]

/-- The normal linearization preserves the vertical directions `{0} × N`, acting on them by the
block `J_NN(z, 0)`. -/
theorem normalLinearization_apply_zero_mk (J : E × N → E × N →L[ℝ] E × N) (p : E × N) (n : N) :
    normalLinearization J p (0, n) = (0, (J (p.1, 0) (0, n)).2) := by
  simp [Prod.mk_zero_zero]

/-- The normal linearization acts on a general vector `(v, n)` as on `(v, 0)`, plus the block
`J_NN(z, 0)` acting on the vertical part `(0, n)`. -/
theorem normalLinearization_apply_mk (J : E × N → E × N →L[ℝ] E × N) (p : E × N) (v : E)
    (n : N) : normalLinearization J p (v, n) =
      normalLinearization J p (v, 0) + (0, (J (p.1, 0) (0, n)).2) := by
  rw [← normalLinearization_apply_zero_mk, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The operator norm of the normal linearization grows at most linearly in the normal
coordinate: `‖J_N(z, W)‖ ≤ ‖J(z, 0)‖ + ‖dJ(z, 0)‖ ‖W‖`. -/
theorem norm_normalLinearization_le (J : E × N → E × N →L[ℝ] E × N) (p : E × N) :
    ‖normalLinearization J p‖ ≤ ‖J (p.1, 0)‖ + ‖fderiv ℝ J (p.1, 0)‖ * ‖p.2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set A := J (p.1, 0)
  set D := fderiv ℝ J (p.1, 0)
  have h₁ : ‖((v.1, 0) : E × N)‖ ≤ ‖v‖ := by simpa using norm_fst_le v
  have h₂ : ‖((0, v.2) : E × N)‖ ≤ ‖v‖ := by simpa using norm_snd_le v
  have hA₁ : ‖A (v.1, 0)‖ ≤ ‖A‖ * ‖v‖ := (A.le_opNorm _).trans (by gcongr)
  have hA₂ : ‖A (0, v.2)‖ ≤ ‖A‖ * ‖v‖ := (A.le_opNorm _).trans (by gcongr)
  have hD : ‖D (0, p.2) (v.1, 0)‖ ≤ ‖D‖ * ‖p.2‖ * ‖v‖ := by
    calc ‖D (0, p.2) (v.1, 0)‖ ≤ ‖D (0, p.2)‖ * ‖((v.1, 0) : E × N)‖ := (D (0, p.2)).le_opNorm _
      _ ≤ ‖D‖ * ‖((0, p.2) : E × N)‖ * ‖v‖ := by gcongr; exact D.le_opNorm _
      _ = ‖D‖ * ‖p.2‖ * ‖v‖ := by simp
  have hDv : 0 ≤ ‖D‖ * ‖p.2‖ * ‖v‖ := by positivity
  rw [normalLinearization_apply, Prod.norm_mk]
  refine max_le ((norm_fst_le (A (v.1, 0))).trans (hA₁.trans ?_)) ?_
  · nlinarith
  · calc ‖(D (0, p.2) (v.1, 0)).2 + (A (0, v.2)).2‖
        ≤ ‖D (0, p.2) (v.1, 0)‖ + ‖A (0, v.2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_snd_le _) (norm_snd_le _))
      _ ≤ (‖A‖ + ‖D‖ * ‖p.2‖) * ‖v‖ := by nlinarith

/-! ### Algebraic properties -/

/-- For `a ≠ 0` the normal dilation of `J` squares to `-1` at `p` when `J` squares to `-1` at the
dilated point `(p.1, a • p.2)`. -/
theorem normalDilation_apply_normalDilation_apply {J : E × N → E × N →L[ℝ] E × N} {a : ℝ}
    (ha : a ≠ 0) {p : E × N} (hJ : ∀ w, J (p.1, a • p.2) (J (p.1, a • p.2) w) = -w)
    (v : E × N) : normalDilation J a p (normalDilation J a p v) = -v := by
  have hw (w : E × N) : (w.1, a • a⁻¹ • w.2) = w := by
    rw [smul_inv_smul₀ ha]
  simp only [normalDilation_apply, hw, hJ, Prod.fst_neg, Prod.snd_neg, smul_neg,
    inv_smul_smul₀ ha]
  rfl

/-- **The normal dilation of a family of almost complex structures.** For `a ≠ 0`, the pullback
`δ_a^* J` of a family `J` of almost complex structures of `E × N` along the normal dilation
`δ_a (z, W) = (z, a W)`: at `p` it is `S_a⁻¹ ∘ J(p.1, a p.2) ∘ S_a`, the transport
(`TauCeti.AlmostComplexStructure.transport`) of `J(p.1, a p.2)` along `S_a⁻¹`. Its endomorphisms
are the normal dilation `TauCeti.normalDilation` of those of `J`
(`TauCeti.AlmostComplexStructure.toContinuousLinearMap_normalDilation`), and `δ_a` intertwines it
with `J` (`TauCeti.AlmostComplexStructure.mk_fst_smul_snd_normalDilation_apply`). -/
def AlmostComplexStructure.normalDilation (J : E × N → AlmostComplexStructure (E × N))
    {a : ℝ} (ha : a ≠ 0) (p : E × N) : AlmostComplexStructure (E × N) :=
  (J (p.1, a • p.2)).transport
    ((LinearEquiv.refl ℝ E).prodCongr (LinearEquiv.smulOfNeZero ℝ N a ha)).symm

@[simp]
theorem AlmostComplexStructure.normalDilation_apply (J : E × N → AlmostComplexStructure (E × N))
    {a : ℝ} (ha : a ≠ 0) (p v : E × N) :
    normalDilation J ha p v =
      ((J (p.1, a • p.2) (v.1, a • v.2)).1, a⁻¹ • (J (p.1, a • p.2) (v.1, a • v.2)).2) := by
  simp [normalDilation, Units.smul_def]

/-- The endomorphisms of the normal dilation of a family of almost complex structures are the
normal dilations of the endomorphisms of the family. -/
@[simp]
theorem AlmostComplexStructure.toContinuousLinearMap_normalDilation [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ N] (J : E × N → AlmostComplexStructure (E × N)) {a : ℝ} (ha : a ≠ 0)
    (p : E × N) :
    LinearMap.toContinuousLinearMap (normalDilation J ha p).toLinearMap =
      TauCeti.normalDilation (fun q ↦ LinearMap.toContinuousLinearMap (J q).toLinearMap) a p := by
  ext v <;> simp [AlmostComplexStructure.normalDilation_apply, TauCeti.normalDilation_apply]

/-- The normal dilation `δ_a (z, W) = (z, a W)` intertwines the normal dilation `δ_a^* J` of a
family of almost complex structures with `J`: `δ_a ∘ (δ_a^* J)(p) = J(δ_a p) ∘ δ_a`. -/
theorem AlmostComplexStructure.mk_fst_smul_snd_normalDilation_apply
    (J : E × N → AlmostComplexStructure (E × N)) {a : ℝ} (ha : a ≠ 0) (p v : E × N) :
    ((normalDilation J ha p v).1, a • (normalDilation J ha p v).2) =
      J (p.1, a • p.2) (v.1, a • v.2) := by
  rw [normalDilation_apply, smul_inv_smul₀ ha]

/-- **The normal linearization is invariant under nonzero normal dilations**: its block `E → N`
is linear in the normal coordinate and its other blocks do not depend on it. -/
@[simp]
theorem normalDilation_normalLinearization (J : E × N → E × N →L[ℝ] E × N) {b : ℝ}
    (hb : b ≠ 0) : normalDilation (normalLinearization J) b = normalLinearization J := by
  funext p
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hdir : ((0 : E), b • p.2) = b • ((0 : E), p.2) := by simp
  have hv : ((0 : E), b • v.2) = b • ((0 : E), v.2) := by simp
  simp only [normalDilation_apply, normalLinearization_apply, hdir, hv, map_smul]
  simp [inv_smul_smul₀ hb]

/-- **Holomorphic graphs of the normal linearization.** Let `j = J_EE(z, 0)` be the structure of
the zero section at `z`. A linear map `v ↦ (v, D v)`, such as the derivative at `z` of the graph of
a section `s` with `s(z) = W` and `D = ds(z)`, is complex linear from `j` to `J_N(z, W)` exactly
when `D` solves the real-linear equation `D ∘ j = ∂_W J_NE(z, 0)[W] + J_NN(z, 0) ∘ D`. -/
theorem normalLinearization_comp_prod_eq_iff (J : E × N → E × N →L[ℝ] E × N) (z : E) (W : N)
    (D : E →L[ℝ] N) :
    normalLinearization J (z, W) ∘L (ContinuousLinearMap.id ℝ E).prod D =
        (ContinuousLinearMap.id ℝ E).prod D ∘L
          (ContinuousLinearMap.fst ℝ E N ∘L J (z, 0) ∘L ContinuousLinearMap.inl ℝ E N) ↔
      D ∘L (ContinuousLinearMap.fst ℝ E N ∘L J (z, 0) ∘L ContinuousLinearMap.inl ℝ E N) =
        ContinuousLinearMap.snd ℝ E N ∘L fderiv ℝ J (z, 0) (0, W) ∘L
            ContinuousLinearMap.inl ℝ E N +
          ContinuousLinearMap.snd ℝ E N ∘L J (z, 0) ∘L ContinuousLinearMap.inr ℝ E N ∘L D := by
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, normalLinearization_apply,
    Prod.ext_iff, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    true_and]
  exact forall_congr' fun _ ↦ eq_comm

/-- **The Cauchy–Riemann defect of a graph for the normal linearization.** For a section `s`
differentiable at `z`, the Cauchy–Riemann defect at `z` of its graph `w ↦ (w, s w)` for `J_N`, with
source structure `j = J_EE(z, 0)`, is the normal component of the linearization at the zero
section `w ↦ (w, 0)` of the Cauchy–Riemann operator of `J` in the direction `w ↦ (0, s w)`. -/
theorem cauchyRiemannOperator_normalLinearization (J : E × N → E × N →L[ℝ] E × N) {s : E → N}
    {z : E} (hs : DifferentiableAt ℝ s z) :
    cauchyRiemannOperator (ContinuousLinearMap.fst ℝ E N ∘L J (z, 0) ∘L
        ContinuousLinearMap.inl ℝ E N) (normalLinearization J) (fun w ↦ (w, s w)) z =
      ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N ∘L
        cauchyRiemannLinearization (ContinuousLinearMap.fst ℝ E N ∘L J (z, 0) ∘L
          ContinuousLinearMap.inl ℝ E N) J (fun w ↦ (w, 0)) (fun w ↦ (0, s w)) z := by
  have hgraph : fderiv ℝ (fun w ↦ (w, s w)) z = (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ s z) :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk hs.hasFDerivAt).fderiv
  have hzero : fderiv ℝ (fun w : E ↦ (w, (0 : N))) z = ContinuousLinearMap.inl ℝ E N :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : N) z)).fderiv
  have hdir : fderiv ℝ (fun w ↦ ((0 : E), s w)) z = (0 : E →L[ℝ] E).prod (fderiv ℝ s z) :=
    ((hasFDerivAt_const (0 : E) z).prodMk hs.hasFDerivAt).fderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [cauchyRiemannOperator_apply, cauchyRiemannLinearization_apply, hgraph, hzero, hdir,
    normalLinearization_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_sub]
    abel

/-- **The normal linearization of an almost complex structure is an almost complex structure.**
At `p`, it suffices that `J` squares to `-1` near `(p.1, 0)` and `J(p.1, 0)` preserves `E × {0}`:
the identity `J' J + J J' = 0` obtained by differentiating `J² = -1` in the direction `(0, p.2)`
(`TauCeti.fderiv_apply_apply_eq_neg_of_eventually_sq`) makes the block `E → N` of `J_N(p)`
anticommute with the diagonal blocks. -/
theorem normalLinearization_apply_normalLinearization_apply {J : E × N → E × N →L[ℝ] E × N}
    {p : E × N} (hJ₀ : ∀ w, (J (p.1, 0) (w, 0)).2 = 0)
    (hJ₂ : ∀ᶠ q in 𝓝 (p.1, 0), ∀ w, J q (J q w) = -w) (v : E × N) :
    normalLinearization J p (normalLinearization J p v) = -v := by
  rw [normalLinearization_apply, normalLinearization_apply]
  set x : E × N := (p.1, 0)
  set J' := fderiv ℝ J x ((0 : E), p.2)
  -- Differentiating `q ↦ J q (J q w) = -w` at `x`.
  have hderiv (w : E × N) : J' (J x w) + J x (J' w) = 0 := by
    rw [fderiv_apply_apply_eq_neg_of_eventually_sq hJ₂, neg_add_cancel]
  have hJx := hJ₂.self_of_nhds
  have hA : J x (v.1, 0) = ((J x (v.1, 0)).1, 0) := Prod.ext rfl (hJ₀ v.1)
  -- The normal component of `J x u` only depends on the normal component of `u`.
  have hsplit (u : E × N) : (J x u).2 = (J x (0, u.2)).2 := by
    have hu : u = (u.1, 0) + (0, u.2) := by simp
    conv_lhs => rw [hu, map_add, Prod.snd_add, hJ₀, zero_add]
  refine Prod.ext ?_ ?_
  · rw [← hA, hJx]
    simp
  · have hadd : J x (0, (J' (v.1, 0)).2 + (J x (0, v.2)).2) =
        J x (0, (J' (v.1, 0)).2) + J x (0, (J x (0, v.2)).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero]
    have h := congrArg Prod.snd (hderiv (v.1, 0))
    rw [Prod.snd_add, hsplit (J' (v.1, 0))] at h
    rw [hadd, Prod.snd_add, ← hsplit (J x (0, v.2)), ← hA, ← add_assoc, h]
    simp [hJx]

/-! ### The base block of the normal dilation -/

/-- The base block of the normal dilation of `J` at `p` is the base block of `J` at the dilated
point `(p.1, a p.2)`: the dilation only rescales the normal directions. -/
theorem fst_comp_normalDilation_comp_inl (J : E × N → E × N →L[ℝ] E × N) (a : ℝ) (p : E × N) :
    ContinuousLinearMap.fst ℝ E N ∘L normalDilation J a p ∘L ContinuousLinearMap.inl ℝ E N =
      ContinuousLinearMap.fst ℝ E N ∘L J (p.1, a • p.2) ∘L ContinuousLinearMap.inl ℝ E N := by
  ext v
  simp

/-- **The base blocks of the normal dilations converge to that of the zero section.** If `J` is
continuous along the zero section over a compact set `K`, the base blocks of `δ_a^* J` converge to
the base block of `J` on the zero section, uniformly on `K`, as `a → 0`. -/
theorem tendstoUniformlyOn_fst_comp_normalDilation_comp_inl {J : E × N → E × N →L[ℝ] E × N}
    {K : Set (E × N)} (hK : IsCompact K) (hJ : ∀ p ∈ K, ContinuousAt J (p.1, 0)) :
    TendstoUniformlyOn
      (fun a p ↦ ContinuousLinearMap.fst ℝ E N ∘L normalDilation J a p ∘L
        ContinuousLinearMap.inl ℝ E N)
      (fun p ↦ ContinuousLinearMap.fst ℝ E N ∘L J (p.1, 0) ∘L ContinuousLinearMap.inl ℝ E N)
      (𝓝 0) K := by
  simp only [fst_comp_normalDilation_comp_inl]
  have h := hK.tendstoUniformlyOn_of_continuousAt (q := (0 : ℝ))
    (Φ := fun a p ↦ ContinuousLinearMap.fst ℝ E N ∘L J (p.1, a • p.2) ∘L
      ContinuousLinearMap.inl ℝ E N) fun p hp ↦ by
    have hd : ContinuousAt (fun q : ℝ × (E × N) ↦ (q.2.1, q.1 • q.2.2)) (0, p) :=
      (continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)).continuousAt
    have hJd : ContinuousAt (fun q : ℝ × (E × N) ↦ J (q.2.1, q.1 • q.2.2)) (0, p) := by
      refine ContinuousAt.comp (g := J) ?_ hd
      simpa using hJ p hp
    exact continuousAt_const.clm_comp (hJd.clm_comp continuousAt_const)
  simpa using h

/-! ### Regularity -/

/-- The normal dilation of `J` by `a` is `Cⁿ` at `p` when `J` is `Cⁿ` at `(p.1, a • p.2)`. -/
theorem contDiffAt_normalDilation {J : E × N → E × N →L[ℝ] E × N} {n : WithTop ℕ∞} {a : ℝ}
    {p : E × N} (hJ : ContDiffAt ℝ n J (p.1, a • p.2)) :
    ContDiffAt ℝ n (normalDilation J a) p := by
  have hg : ContDiffAt ℝ n (fun q : E × N ↦ J (q.1, a • q.2)) p :=
    hJ.comp p (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul a))
  exact contDiffAt_const.clm_comp (hg.clm_comp contDiffAt_const)

/-- The normal dilation of `J` by `a` is `Cⁿ` on the preimage of a set where `J` is `Cⁿ`. -/
theorem contDiffOn_normalDilation {J : E × N → E × N →L[ℝ] E × N} {n : WithTop ℕ∞} {a : ℝ}
    {s : Set (E × N)} (hJ : ContDiffOn ℝ n J s) :
    ContDiffOn ℝ n (normalDilation J a) {p | (p.1, a • p.2) ∈ s} := by
  have hg : ContDiffOn ℝ n (fun q : E × N ↦ J (q.1, a • q.2)) {p | (p.1, a • p.2) ∈ s} :=
    hJ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul a)).contDiffOn fun _ hp ↦ hp
  exact contDiffOn_const.clm_comp (hg.clm_comp contDiffOn_const)

/-- The normal dilations of a `Cⁿ` field are `Cⁿ`. -/
theorem contDiff_normalDilation {J : E × N → E × N →L[ℝ] E × N} {n : WithTop ℕ∞}
    (hJ : ContDiff ℝ n J) (a : ℝ) : ContDiff ℝ n (normalDilation J a) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_normalDilation hJ.contDiffAt

/-- The normal linearization of `J` is `Cᵐ` at `p` when `J` is `Cⁿ` at `(p.1, 0)` and
`m + 1 ≤ n`. -/
theorem contDiffAt_normalLinearization {J : E × N → E × N →L[ℝ] E × N} {m n : WithTop ℕ∞}
    {p : E × N} (hJ : ContDiffAt ℝ n J (p.1, 0)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (normalLinearization J) p := by
  have hz : ContDiffAt ℝ m (fun q : E × N ↦ ((q.1, 0) : E × N)) p :=
    contDiffAt_fst.prodMk contDiffAt_const
  have hJ₀ : ContDiffAt ℝ m (fun q : E × N ↦ J (q.1, 0)) p :=
    (hJ.of_le (le_self_add.trans hmn)).comp p hz
  have hD : ContDiffAt ℝ m (fun q : E × N ↦ fderiv ℝ J (q.1, 0) ((0 : E), q.2)) p :=
    ((hJ.fderiv_right hmn).comp p hz).clm_apply (contDiffAt_const.prodMk contDiffAt_snd)
  unfold normalLinearization
  exact (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp (hJ₀.clm_comp contDiffAt_const))).add
    (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp
      ((hD.clm_comp contDiffAt_const).add (hJ₀.clm_comp contDiffAt_const))))

/-- The normal linearization of `J` is `Cᵐ` wherever the zero-section point lies in an open set
on which `J` is `Cⁿ`, for `m + 1 ≤ n`. -/
theorem contDiffOn_normalLinearization {J : E × N → E × N →L[ℝ] E × N} {m n : WithTop ℕ∞}
    {Ω : Set (E × N)} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ n J Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (normalLinearization J) {p | (p.1, 0) ∈ Ω} := fun _ hp ↦
  (contDiffAt_normalLinearization (hJ.contDiffAt (hΩ.mem_nhds hp)) hmn).contDiffWithinAt

/-- The normal linearization of a `Cⁿ` field is `Cᵐ` for `m + 1 ≤ n`. -/
theorem contDiff_normalLinearization {J : E × N → E × N →L[ℝ] E × N} {m n : WithTop ℕ∞}
    (hJ : ContDiff ℝ n J) (hmn : m + 1 ≤ n) : ContDiff ℝ m (normalLinearization J) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_normalLinearization hJ.contDiffAt hmn

/-! ### The rate of convergence of the normal dilations -/

/-- The difference of the normal dilation and the normal linearization in blocks: with
`A = J(z, a W)`, `A₀ = J(z, 0)` and `D = DJ(z, 0)`, its base component is
`(A - A₀)(v, 0) + a A(0, n)` and its normal component is
`a⁻¹ (A - A₀ - D(0, a W))(v, 0) + (A - A₀)(0, n)`, read through the projections. -/
private theorem normalDilation_sub_normalLinearization_apply {J : E × N → E × N →L[ℝ] E × N}
    {a : ℝ} (ha : a ≠ 0) {z : E} {W : N} (hJ₀ : ∀ v, (J (z, 0) (v, 0)).2 = 0) (v : E × N) :
    (normalDilation J a (z, W) - normalLinearization J (z, W)) v =
      (((J (z, a • W) - J (z, 0)) (v.1, 0)).1 + a • (J (z, a • W) (0, v.2)).1,
        a⁻¹ • ((J (z, a • W) - J (z, 0) - fderiv ℝ J (z, 0) ((0 : E), a • W)) (v.1, 0)).2 +
          ((J (z, a • W) - J (z, 0)) (0, v.2)).2) := by
  have hD : fderiv ℝ J (z, 0) ((0 : E), a • W) = a • fderiv ℝ J (z, 0) ((0 : E), W) := by
    rw [show ((0 : E), a • W) = a • ((0 : E), W) by simp, map_smul]
  have hv : (v.1, a • v.2) = (v.1, 0) + a • ((0 : E), v.2) := by simp
  have h₀ := hJ₀ v.1
  simp only [sub_apply, smul_apply, normalDilation_apply, normalLinearization_apply, hv, map_add,
    map_smul, hD]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst]
    abel
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_add, smul_sub, inv_smul_smul₀ ha,
      h₀, sub_zero]
    abel

/-- The rate of convergence of the normal dilations from bounds on the increment
`A - A₀ = J(z, a W) - J(z, 0)` and on the Taylor remainder `A - A₀ - DJ(z, 0)(0, a W)`. -/
private theorem norm_normalDilation_sub_normalLinearization_le_of_norm_sub_le
    {J : E × N → E × N →L[ℝ] E × N} {a M₁ M₂ : ℝ} (ha : a ≠ 0) {z : E} {W : N}
    (hJ₀ : ∀ v, (J (z, 0) (v, 0)).2 = 0) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : ‖J (z, a • W) - J (z, 0)‖ ≤ |a| * M₁ * ‖W‖)
    (h₂ : ‖J (z, a • W) - J (z, 0) - fderiv ℝ J (z, 0) ((0 : E), a • W)‖ ≤
      |a| * (|a| * (M₂ / 2 * ‖W‖ ^ 2))) :
    ‖normalDilation J a (z, W) - normalLinearization J (z, W)‖ ≤
      |a| * (‖J (z, a • W)‖ + M₁ * ‖W‖ + M₂ / 2 * ‖W‖ ^ 2) := by
  set A := J (z, a • W)
  set R := A - J (z, 0) - fderiv ℝ J (z, 0) ((0 : E), a • W)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv₁ : ‖((v.1, 0) : E × N)‖ ≤ ‖v‖ := by simpa using norm_fst_le v
  have hv₂ : ‖((0, v.2) : E × N)‖ ≤ ‖v‖ := by simpa using norm_snd_le v
  have hAv : ‖A (0, v.2)‖ ≤ ‖A‖ * ‖v‖ := (A.le_opNorm _).trans (by gcongr)
  have h₁v {w : E × N} (hw : ‖w‖ ≤ ‖v‖) : ‖(A - J (z, 0)) w‖ ≤ |a| * M₁ * ‖W‖ * ‖v‖ :=
    ((A - J (z, 0)).le_opNorm _).trans (mul_le_mul h₁ hw (norm_nonneg _) (by positivity))
  -- The Taylor remainder is of order `a²`, so its quotient by `a` is of order `a`.
  have h₂v : ‖a⁻¹ • (R (v.1, 0)).2‖ ≤ |a| * (M₂ / 2 * ‖W‖ ^ 2) * ‖v‖ := by
    simp only [norm_smul, norm_inv, Real.norm_eq_abs]
    calc |a|⁻¹ * ‖(R (v.1, 0)).2‖ ≤ |a|⁻¹ * (|a| * (|a| * (M₂ / 2 * ‖W‖ ^ 2)) * ‖v‖) := by
          gcongr
          exact (norm_snd_le _).trans
            ((R.le_opNorm _).trans (mul_le_mul h₂ hv₁ (norm_nonneg _) (by positivity)))
      _ = |a| * (M₂ / 2 * ‖W‖ ^ 2) * ‖v‖ := by field_simp
  have hfst : ‖((A - J (z, 0)) (v.1, 0)).1 + a • (A (0, v.2)).1‖ ≤
      |a| * M₁ * ‖W‖ * ‖v‖ + |a| * (‖A‖ * ‖v‖) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans (h₁v hv₁)) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact (norm_fst_le _).trans hAv
  have hsnd : ‖a⁻¹ • (R (v.1, 0)).2 + ((A - J (z, 0)) (0, v.2)).2‖ ≤
      |a| * (M₂ / 2 * ‖W‖ ^ 2) * ‖v‖ + |a| * M₁ * ‖W‖ * ‖v‖ :=
    (norm_add_le _ _).trans (add_le_add h₂v ((norm_snd_le _).trans (h₁v hv₂)))
  rw [normalDilation_sub_normalLinearization_apply ha hJ₀, Prod.norm_mk]
  have h₃ : 0 ≤ |a| * (M₂ / 2 * ‖W‖ ^ 2) * ‖v‖ := by positivity
  have h₄ : 0 ≤ |a| * ‖A‖ * ‖v‖ := by positivity
  exact max_le (hfst.trans (by nlinarith)) (hsnd.trans (by nlinarith))

/-- **The normal dilations converge to the normal linearization at rate `O(a)`.** Let `J` be
differentiable on the normal segment from `(z, 0)` to `(z, a W)`, with derivative of norm at most
`M₁` there and moving by at most `M₂ ≥ 0` times the distance to `(z, 0)` (as when `M₂` bounds the
second derivative), and let `J(z, 0)` preserve `E × {0}`. Then for `a ≠ 0`,

`‖δ_a^* J(z, W) - J_N(z, W)‖ ≤ |a| (‖J(z, a W)‖ + M₁ ‖W‖ + (M₂ / 2) ‖W‖²)`.

The block `E → N` of `δ_a^* J` is `a⁻¹ J_NE(z, a W)`, and its distance to `∂_W J_NE(z, 0)[W]` is
the Taylor remainder of `J_NE` divided by `a`, which is where `M₂` enters. -/
theorem norm_normalDilation_sub_normalLinearization_le {J : E × N → E × N →L[ℝ] E × N}
    {a M₁ M₂ : ℝ} {p : E × N} (ha : a ≠ 0)
    (hJ : ∀ x ∈ segment ℝ (p.1, 0) (p.1, a • p.2), DifferentiableAt ℝ J x)
    (hM₁ : ∀ x ∈ segment ℝ (p.1, 0) (p.1, a • p.2), ‖fderiv ℝ J x‖ ≤ M₁)
    (hM₂ : ∀ x ∈ segment ℝ (p.1, 0) (p.1, a • p.2),
      ‖fderiv ℝ J x - fderiv ℝ J (p.1, 0)‖ ≤ M₂ * ‖x - (p.1, 0)‖) (hM₂₀ : 0 ≤ M₂)
    (hJ₀ : ∀ v, (J (p.1, 0) (v, 0)).2 = 0) :
    ‖normalDilation J a p - normalLinearization J p‖ ≤
      |a| * (‖J (p.1, a • p.2)‖ + M₁ * ‖p.2‖ + M₂ / 2 * ‖p.2‖ ^ 2) := by
  obtain ⟨z, W⟩ := p
  have hs : Convex ℝ (segment ℝ ((z, 0) : E × N) (z, a • W)) := convex_segment _ _
  have h0 := left_mem_segment ℝ ((z, 0) : E × N) (z, a • W)
  have h1 := right_mem_segment ℝ ((z, 0) : E × N) (z, a • W)
  have hd : ((z, a • W) : E × N) - (z, 0) = ((0 : E), a • W) := by simp
  -- `simp` turns `max ‖0‖ ‖a • W‖ = |a| * ‖W‖` into the side condition `0 ≤ |a| * ‖W‖`.
  have haW : ‖((0 : E), a • W)‖ = |a| * ‖W‖ := by
    simpa [norm_smul] using (by positivity : 0 ≤ |a| * ‖W‖)
  refine norm_normalDilation_sub_normalLinearization_le_of_norm_sub_le ha hJ₀
    ((norm_nonneg (fderiv ℝ J (z, 0))).trans (hM₁ _ h0)) hM₂₀ ?_ ?_
  · -- The increment of `J` along the segment, by the mean value inequality.
    have h := hs.norm_image_sub_le_of_norm_fderiv_le hJ hM₁ h0 h1
    rw [hd, haW] at h
    linarith
  · -- The Taylor remainder, by the quadratic mean value inequality.
    have h := hs.norm_image_sub_sub_le_of_norm_fderiv_sub_le hJ hM₂ h0 h1
    simp only [hd, haW, sub_self, norm_zero, zero_add] at h
    linarith [show M₂ / 2 * (|a| * ‖W‖) * (|a| * ‖W‖) = |a| * (|a| * (M₂ / 2 * ‖W‖ ^ 2)) by ring]

/-- **The normal dilations converge to the normal linearization at rate `O(a)`, uniformly on
compact sets.** If `J` is `C²` on an open set `Ω` and the zero section is `J`-holomorphic where it
meets `Ω`, then for every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K` there is a constant
`C` with `‖δ_a^* J(p) - J_N(p)‖ ≤ C |a|` for all `p ∈ K` and all small `a ≠ 0`. -/
theorem exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen
    {J : E × N → E × N →L[ℝ] E × N} {Ω K : Set (E × N)} (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ C, ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K,
      ‖normalDilation J a p - normalLinearization J p‖ ≤ C * |a| := by
  obtain ⟨S, hSΩ, hS, hseg⟩ := exists_isCompact_forall_normalSegment_subset hΩ hK hKΩ
  -- `J` and its first two derivatives are bounded on `S`, and the normal coordinate on `K`.
  have hJ₁ : ContDiffOn ℝ 1 (fderiv ℝ J) Ω := hJ.fderiv_of_isOpen hΩ (by norm_num)
  have hJ₂ : ContinuousOn (iteratedFDeriv ℝ 2 J) Ω :=
    (hJ.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn).congr fun _ hx ↦
      (iteratedFDerivWithin_of_isOpen 2 hΩ hx).symm
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn (f := J) (hJ.continuousOn.mono hSΩ)
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn (f := fderiv ℝ J)
    (hJ₁.continuousOn.mono hSΩ)
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ 2 J) (hJ₂.mono hSΩ)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun p : E × N ↦ p.2)
    continuous_snd.continuousOn
  refine ⟨M₀ + max M₁ 0 * max R 0 + max M₂ 0 / 2 * max R 0 ^ 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hseg] with a ha haS p hp
  have hx {x : E × N} (hx : x ∈ segment ℝ (p.1, 0) (p.1, a • p.2)) : x ∈ Ω := hSΩ (haS p hp hx)
  -- On the segment, the derivative of `J` moves by at most `max M₂ 0` times the distance to
  -- `(z, 0)`, by the mean value inequality for `fderiv ℝ J`. The second derivative is bounded
  -- through `iteratedFDeriv ℝ 2 J`, because Lean does not synthesize the norm instance on the
  -- triply nested operator space of `fderiv ℝ (fderiv ℝ J)`.
  have hLip (x : E × N) (hx' : x ∈ segment ℝ (p.1, 0) (p.1, a • p.2)) :
      ‖fderiv ℝ J x - fderiv ℝ J (p.1, 0)‖ ≤ max M₂ 0 * ‖x - (p.1, 0)‖ :=
    (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ J)
      (fun y hy ↦ (hJ₁.contDiffAt (hΩ.mem_nhds (hx hy))).differentiableAt (by norm_num))
      (fun y hy ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hM₂ y (haS p hp hy)).trans (le_max_left _ _))
      (left_mem_segment ℝ _ _) hx'
  have h := norm_normalDilation_sub_normalLinearization_le (M₁ := max M₁ 0) ha
    (fun x hx' ↦ (hJ.contDiffAt (hΩ.mem_nhds (hx hx'))).differentiableAt (by norm_num))
    (fun x hx' ↦ (hM₁ x (haS p hp hx')).trans (le_max_left _ _)) hLip (le_max_right _ _)
    (hJ₀ p.1 (hKΩ p hp))
  have hJa : ‖J (p.1, a • p.2)‖ ≤ M₀ := hM₀ _ (haS p hp (right_mem_segment ℝ _ _))
  have hW : ‖p.2‖ ≤ max R 0 := (hR p hp).trans (le_max_left _ _)
  refine h.trans ?_
  rw [mul_comm _ |a|]
  gcongr

/-- **The normal dilations converge to the normal linearization at rate `O(a)`.** If `J` is `C²`
and the zero section `E × {0}` is `J`-holomorphic, then for every compact set `K` there is a
constant `C` with `‖δ_a^* J(p) - J_N(p)‖ ≤ C |a|` for all `p ∈ K` and all small `a ≠ 0`. -/
theorem exists_forall_norm_normalDilation_sub_normalLinearization_le
    {J : E × N → E × N →L[ℝ] E × N} (hJ : ContDiff ℝ 2 J) (hJ₀ : ∀ z v, (J (z, 0) (v, 0)).2 = 0)
    {K : Set (E × N)} (hK : IsCompact K) :
    ∃ C, ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K,
      ‖normalDilation J a p - normalLinearization J p‖ ≤ C * |a| :=
  exists_forall_norm_normalDilation_sub_normalLinearization_le_of_isOpen isOpen_univ
    hJ.contDiffOn (fun z _ ↦ hJ₀ z) hK fun _ _ ↦ mem_univ _

/-! ### The normal dilation through Hadamard's lemma -/

/-- The normal dilation of `J` at `(a, p)`, written with Hadamard's lemma so that it is defined
and smooth in `(a, p)` jointly, including `a = 0`: the block `E → N` of `J(z, a W)` divided by
`a` is replaced by the average `∫₀¹ ∂_W J_NE(z, t a W)[W] dt` of the normal derivative. -/
private def hadamardField (J : E × N → E × N →L[ℝ] E × N) (q : ℝ × (E × N)) :
    E × N →L[ℝ] E × N :=
  ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N ∘L J (q.2.1, q.1 • q.2.2) ∘L
      ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N +
    q.1 • (ContinuousLinearMap.inl ℝ E N ∘L ContinuousLinearMap.fst ℝ E N ∘L
      J (q.2.1, q.1 • q.2.2) ∘L ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N) +
    ContinuousLinearMap.inr ℝ E N ∘L
      (∫ t in (0 : ℝ)..1, ContinuousLinearMap.snd ℝ E N ∘L
        fderiv ℝ J (q.2.1, t • q.1 • q.2.2) (0, q.2.2) ∘L ContinuousLinearMap.inl ℝ E N) ∘L
        ContinuousLinearMap.fst ℝ E N +
    ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N ∘L
      J (q.2.1, q.1 • q.2.2) ∘L ContinuousLinearMap.inr ℝ E N ∘L ContinuousLinearMap.snd ℝ E N

private theorem hadamardField_apply (J : E × N → E × N →L[ℝ] E × N) (q : ℝ × (E × N))
    (v : E × N) :
    hadamardField J q v =
      ((J (q.2.1, q.1 • q.2.2) (v.1, 0)).1 + q.1 • (J (q.2.1, q.1 • q.2.2) (0, v.2)).1,
        (∫ t in (0 : ℝ)..1, ContinuousLinearMap.snd ℝ E N ∘L
            fderiv ℝ J (q.2.1, t • q.1 • q.2.2) (0, q.2.2) ∘L ContinuousLinearMap.inl ℝ E N) v.1 +
          (J (q.2.1, q.1 • q.2.2) (0, v.2)).2) := by
  simp only [hadamardField, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero,
    Prod.mk_add_mk, add_zero, zero_add]

/-- On `normalSegmentDomain Ω`, the block `E → N` of the average normal derivative of `J` is the
average normal derivative of the block `x ↦ J_NE(x)` of `J`. -/
private theorem integral_fderiv_blockNE_eq {J : E × N → E × N →L[ℝ] E × N} {Ω : Set (E × N)}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 1 J Ω) {q : ℝ × (E × N)} (hq : q ∈ normalSegmentDomain Ω) :
    ∫ t in (0 : ℝ)..1, ContinuousLinearMap.snd ℝ E N ∘L
        fderiv ℝ J (q.2.1, t • q.1 • q.2.2) (0, q.2.2) ∘L ContinuousLinearMap.inl ℝ E N =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ ContinuousLinearMap.snd ℝ E N ∘L J x ∘L
        ContinuousLinearMap.inl ℝ E N) (q.2.1, t • q.1 • q.2.2) (0, q.2.2) := by
  have h := integral_clm_fderiv_eq_integral_fderiv_of_mem_normalSegmentDomain
    ((ContinuousLinearMap.compL ℝ E (E × N) N (ContinuousLinearMap.snd ℝ E N)).comp
      ((ContinuousLinearMap.compL ℝ E (E × N) (E × N)).flip (ContinuousLinearMap.inl ℝ E N)))
    hΩ (hJ.differentiableOn one_ne_zero) hq
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply] using h

/-- The Hadamard form of the normal dilation is `Cⁿ` in `(a, z, W)` where the segments lie in an
open set on which `J` is `C^(n+1)`. -/
private theorem contDiffOn_hadamardField {J : E × N → E × N →L[ℝ] E × N} {Ω : Set (E × N)}
    (hΩ : IsOpen Ω) {n : ℕ∞} (hJ : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) J Ω) :
    ContDiffOn ℝ n (hadamardField J) (normalSegmentDomain Ω) := by
  have hJa : ContDiffOn ℝ n (fun q : ℝ × (E × N) ↦ J (q.2.1, q.1 • q.2.2))
      (normalSegmentDomain Ω) :=
    (hJ.of_le le_self_add).comp_normalSegmentDomain
  have hI : ContDiffOn ℝ n (fun q : ℝ × (E × N) ↦ ∫ t in (0 : ℝ)..1,
      ContinuousLinearMap.snd ℝ E N ∘L fderiv ℝ J (q.2.1, t • q.1 • q.2.2) (0, q.2.2) ∘L
        ContinuousLinearMap.inl ℝ E N) (normalSegmentDomain Ω) :=
    (contDiffOn_integral_fderiv_normalSegmentDomain hΩ
      (contDiffOn_const.clm_comp (hJ.clm_comp contDiffOn_const))).congr fun q hq ↦
        integral_fderiv_blockNE_eq hΩ (hJ.of_le le_add_self) hq
  unfold hadamardField
  -- Every term is a fixed linear map composed with one of the smooth fields above.
  exact (((contDiffOn_const.clm_comp
      (contDiffOn_const.clm_comp (hJa.clm_comp contDiffOn_const))).add
    (contDiffOn_fst.smul (contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
      (hJa.clm_comp contDiffOn_const))))).add
    (contDiffOn_const.clm_comp (hI.clm_comp contDiffOn_const))).add
    (contDiffOn_const.clm_comp (contDiffOn_const.clm_comp (hJa.clm_comp contDiffOn_const)))

variable [CompleteSpace N]

/-- At `a = 0` the Hadamard form of the normal dilation is the normal linearization. -/
private theorem hadamardField_zero (J : E × N → E × N →L[ℝ] E × N) (p : E × N) :
    hadamardField J (0, p) = normalLinearization J p := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hadamardField_apply, normalLinearization_apply]
  simp

/-- Away from `a = 0` the Hadamard form is the normal dilation, provided `J` is `C¹` on an open
set containing the segment from `(p.1, 0)` to `(p.1, a • p.2)` and `J(p.1, 0)` preserves
`E × {0}`. -/
private theorem hadamardField_of_ne_zero {J : E × N → E × N →L[ℝ] E × N} {Ω : Set (E × N)}
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 1 J Ω) {a : ℝ} {p : E × N}
    (hJ₀ : ∀ v, (J (p.1, 0) (v, 0)).2 = 0) (ha : a ≠ 0) (hq : (a, p) ∈ normalSegmentDomain Ω) :
    hadamardField J (a, p) = normalDilation J a p := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  -- The block `E → N` of `J(z, a W)` is `a` times the average of the normal derivative.
  have hNE : a⁻¹ • (J (p.1, a • p.2) (v.1, 0)).2 =
      (∫ t in (0 : ℝ)..1, ContinuousLinearMap.snd ℝ E N ∘L
        fderiv ℝ J (p.1, t • a • p.2) (0, p.2) ∘L ContinuousLinearMap.inl ℝ E N) v.1 := by
    have h₀ : ContinuousLinearMap.snd ℝ E N ∘L J (p.1, 0) ∘L ContinuousLinearMap.inl ℝ E N = 0 :=
      ContinuousLinearMap.ext fun w ↦ by simp [hJ₀]
    have h := inv_smul_sub_eq_integral_fderiv_of_mem_normalSegmentDomain (f := fun x ↦
      ContinuousLinearMap.snd ℝ E N ∘L J x ∘L ContinuousLinearMap.inl ℝ E N) hΩ
      (contDiffOn_const.clm_comp (hJ.clm_comp contDiffOn_const)) ha hq
    rw [h₀, sub_zero, ← integral_fderiv_blockNE_eq hΩ hJ hq] at h
    simpa using congr($h v.1)
  have hv : (v.1, a • v.2) = (v.1, 0) + a • ((0 : E), v.2) := by simp
  rw [hadamardField_apply, normalDilation_apply, hv, map_add, map_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_add, inv_smul_smul₀ ha, hNE]

/-! ### Convergence of the normal dilations -/

variable {J : E × N → E × N →L[ℝ] E × N}

/-- For `a ≠ 0`, the normal dilation is the Hadamard form on `normalSegmentDomain Ω`, when `J` is
`C¹` on `Ω` and the zero section is `J`-holomorphic where it meets `Ω`. -/
private theorem eventually_normalDilation_eq_hadamardField {Ω : Set (E × N)} (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 1 J Ω) (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p, (a, p) ∈ normalSegmentDomain Ω →
      normalDilation J a p = hadamardField J (a, p) :=
  eventually_nhdsWithin_of_forall fun _ ha p hp ↦ (hadamardField_of_ne_zero hΩ hJ
    (hJ₀ p.1 (mk_zero_mem_of_mem_normalSegmentDomain hp)) ha hp).symm

/-- **The normal dilations of `J` converge to its normal linearization in `Cᵏ`.** Let `J` be
`Cⁿ` on an open set `Ω`, with `i + 1 ≤ n`, and let the zero section be `J`-holomorphic where it
meets `Ω`. Then the `i`-th derivatives of `δ_a^* J` converge to those of `J_N` uniformly on every
compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, as `a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_normalDilation_of_isOpen {Ω K : Set (E × N)}
    {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ n J Ω)
    (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hi : (i + 1 : WithTop ℕ∞) ≤ n)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (fun a ↦ iteratedFDeriv ℝ i (normalDilation J a))
      (iteratedFDeriv ℝ i (normalLinearization J)) (𝓝[≠] 0) K := by
  have h := ContDiffOn.tendstoUniformlyOn_iteratedFDeriv_slice
    (contDiffOn_hadamardField (n := i) hΩ (hJ.of_le (by exact_mod_cast hi)))
    (isOpen_normalSegmentDomain hΩ) hK (fun p hp ↦ zero_mem_normalSegmentDomain (hKΩ p hp))
    nhdsWithin_le_nhds (g := normalDilation J) (eventually_normalDilation_eq_hadamardField hΩ
      (hJ.of_le (le_trans (by exact_mod_cast Nat.le_add_left 1 i) hi)) hJ₀)
  rwa [funext (hadamardField_zero J)] at h

/-- **The normal dilations of `J` converge to its normal linearization.** If `J` is `C¹` on an
open set `Ω` and the zero section is `J`-holomorphic where it meets `Ω`, then `δ_a^* J → J_N`
uniformly on every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, as `a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_normalDilation_of_isOpen {Ω K : Set (E × N)} (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 1 J Ω) (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    TendstoUniformlyOn (normalDilation J) (normalLinearization J) (𝓝[≠] 0) K := by
  have h := (continuousMultilinearCurryFin0 ℝ (E × N) (E × N →L[ℝ] E × N)).isometry
    |>.uniformContinuous.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_iteratedFDeriv_normalDilation_of_isOpen (i := 0) hΩ hJ hJ₀ (by simp)
        hK hKΩ)
  simpa [Function.comp_def] using h

/-- **The normal dilations of `J` converge to its normal linearization in `Cᵏ`.** If `J` is `Cⁿ`
with `i + 1 ≤ n` and the zero section `E × {0}` is `J`-holomorphic, then the `i`-th derivatives of
`δ_a^* J` converge to those of `J_N` uniformly on every compact set as `a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_normalDilation {n : WithTop ℕ∞} {i : ℕ}
    (hJ : ContDiff ℝ n J) (hJ₀ : ∀ z v, (J (z, 0) (v, 0)).2 = 0)
    (hi : (i + 1 : WithTop ℕ∞) ≤ n) {K : Set (E × N)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun a ↦ iteratedFDeriv ℝ i (normalDilation J a))
      (iteratedFDeriv ℝ i (normalLinearization J)) (𝓝[≠] 0) K :=
  tendstoUniformlyOn_iteratedFDeriv_normalDilation_of_isOpen isOpen_univ hJ.contDiffOn
    (fun z _ ↦ hJ₀ z) hi hK fun _ _ ↦ mem_univ _

/-- **The normal dilations of `J` converge to its normal linearization.** If `J` is `C¹` and the
zero section `E × {0}` is `J`-holomorphic, then `δ_a^* J → J_N` uniformly on every compact set as
`a → 0`, `a ≠ 0`. -/
theorem tendstoUniformlyOn_normalDilation (hJ : ContDiff ℝ 1 J)
    (hJ₀ : ∀ z v, (J (z, 0) (v, 0)).2 = 0) {K : Set (E × N)} (hK : IsCompact K) :
    TendstoUniformlyOn (normalDilation J) (normalLinearization J) (𝓝[≠] 0) K :=
  tendstoUniformlyOn_normalDilation_of_isOpen isOpen_univ hJ.contDiffOn (fun z _ ↦ hJ₀ z) hK
    fun _ _ ↦ mem_univ _

/-- **The normal dilations of `J` have uniformly bounded derivatives.** Let `J` be `Cⁿ` on an open
set `Ω`, with `i + 1 ≤ n`, and let the zero section be `J`-holomorphic where it meets `Ω`. For every
compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K`, the `i`-th derivatives of `δ_a^* J` are bounded
on `K` uniformly in `a` near `0`, `a ≠ 0`. -/
theorem exists_eventually_forall_norm_iteratedFDeriv_normalDilation_le {Ω K : Set (E × N)}
    {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ n J Ω)
    (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hi : (i + 1 : WithTop ℕ∞) ≤ n)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ M, ∀ᶠ a in 𝓝[≠] 0, ∀ p ∈ K, ‖iteratedFDeriv ℝ i (normalDilation J a) p‖ ≤ M := by
  -- The limit `J_N` is `Cⁱ` on an open set containing `K`, so its `i`-th derivative is continuous
  -- on `K`, and the derivatives of the dilations converge to it uniformly on `K`.
  have hO : IsOpen {p : E × N | (p.1, 0) ∈ Ω} :=
    hΩ.preimage (continuous_fst.prodMk continuous_const)
  have hcont : ContinuousOn (iteratedFDeriv ℝ i (normalLinearization J)) K :=
    (((contDiffOn_normalLinearization (m := i) hΩ hJ hi).continuousOn_iteratedFDerivWithin
      le_rfl hO.uniqueDiffOn).congr fun _ hp ↦ (iteratedFDerivWithin_of_isOpen i hO hp).symm).mono
        hKΩ
  exact hK.exists_eventually_forall_norm_le_of_tendstoUniformlyOn hcont continuous_snd
    (tendstoUniformlyOn_iteratedFDeriv_normalDilation_of_isOpen hΩ hJ hJ₀ hi hK hKΩ)

/-! ### The rate of convergence in `Cᵏ` -/

/-- **The derivatives of the normal dilations converge at rate `O(a)`.** Let `J` be `Cⁿ` on an
open set `Ω`, with `i + 2 ≤ n`, and let the zero section be `J`-holomorphic where it meets `Ω`.
Then for every compact set `K` with `(z, 0) ∈ Ω` for `(z, W) ∈ K` there is a constant `C` with
`‖Dⁱ(δ_a^* J)(p) - Dⁱ J_N(p)‖ ≤ C |a|` for all `p ∈ K` and all small `a ≠ 0`. -/
theorem exists_forall_norm_iteratedFDeriv_normalDilation_sub_normalLinearization_le_of_isOpen
    {Ω K : Set (E × N)} {n : WithTop ℕ∞} {i : ℕ} (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ n J Ω)
    (hJ₀ : ∀ z, (z, 0) ∈ Ω → ∀ v, (J (z, 0) (v, 0)).2 = 0) (hi : (i + 2 : WithTop ℕ∞) ≤ n)
    (hK : IsCompact K) (hKΩ : ∀ p ∈ K, (p.1, 0) ∈ Ω) :
    ∃ C, ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ i (normalDilation J a) p - iteratedFDeriv ℝ i (normalLinearization J) p‖ ≤
        C * |a| := by
  have hH : ContDiffOn ℝ (i + 1) (hadamardField J) (normalSegmentDomain Ω) := by
    have h := contDiffOn_hadamardField (n := (i + 1 : ℕ)) hΩ (hJ.of_le (by exact_mod_cast hi))
    exact_mod_cast h
  obtain ⟨C, hC⟩ := hH.exists_forall_norm_iteratedFDeriv_slice_sub_le
    (isOpen_normalSegmentDomain hΩ) hK (fun p hp ↦ zero_mem_normalSegmentDomain (hKΩ p hp))
    nhdsWithin_le_nhds (g := normalDilation J) (eventually_normalDilation_eq_hadamardField hΩ
      (hJ.of_le (le_trans (by exact_mod_cast Nat.le_add_left 1 (i + 1)) hi)) hJ₀)
  refine ⟨C, ?_⟩
  simpa [funext (hadamardField_zero J)] using hC

/-- **The derivatives of the normal dilations converge at rate `O(a)`.** If `J` is `Cⁿ` with
`i + 2 ≤ n` and the zero section `E × {0}` is `J`-holomorphic, then for every compact set `K` there
is a constant `C` with `‖Dⁱ(δ_a^* J)(p) - Dⁱ J_N(p)‖ ≤ C |a|` for all `p ∈ K` and all small
`a ≠ 0`. -/
theorem exists_forall_norm_iteratedFDeriv_normalDilation_sub_normalLinearization_le
    {n : WithTop ℕ∞} {i : ℕ} (hJ : ContDiff ℝ n J) (hJ₀ : ∀ z v, (J (z, 0) (v, 0)).2 = 0)
    (hi : (i + 2 : WithTop ℕ∞) ≤ n) {K : Set (E × N)} (hK : IsCompact K) :
    ∃ C, ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∀ p ∈ K,
      ‖iteratedFDeriv ℝ i (normalDilation J a) p - iteratedFDeriv ℝ i (normalLinearization J) p‖ ≤
        C * |a| :=
  exists_forall_norm_iteratedFDeriv_normalDilation_sub_normalLinearization_le_of_isOpen isOpen_univ
    hJ.contDiffOn (fun z _ ↦ hJ₀ z) hi hK fun _ _ ↦ mem_univ _

end TauCeti
