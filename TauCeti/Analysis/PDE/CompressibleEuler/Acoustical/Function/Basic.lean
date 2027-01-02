/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.PDE.CompressibleEuler.Solution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.ConstSMul
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.Dual.InnerSL
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.ODE.BoundedSlab
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Acoustical functions: the propagation equation for `κ` and uniqueness on slabs

A sound-cone field on the Galilean spacetime `ℝ × E` is a pair `(c, v)` of a sound speed and a
velocity at each point. Where `c ≠ 0`, its acoustical metric has inverse
`g⁻¹ = −c⁻² B ⊗ B + Σᵢ ∂ᵢ ⊗ ∂ᵢ`, with `B = ∂ₜ + v · ∇` the material derivative. An acoustical
function of the field is a `C¹` function `u` with nonzero spatial gradient that satisfies the
eikonal equation

    ∂ₜ u + v · ∇u = c |∇u|.

The equation makes sense for every real `c`, and the definition does not restrict the sign of `c`.
For `c > 0` it says that the differential of `u` is future null for the acoustical metric.

Its level sets are sound fronts. With `κ = 1 / |∇u|`, `T̂ = κ ∇u`, `T = κ T̂` and `L = B − c T̂`,
one has `L u = 0` and `T u = 1`: `L` is the generator of the level sets normalised by `L t = 1`,
and `κ` measures the spacing of the fronts. The main result is the propagation equation

    L κ = T̂ʲ T(vʲ) − T(c)

for a `C²` acoustical function of a differentiable field, obtained by differentiating the eikonal
equation along `T̂` and using the symmetry of the second derivative of `u`.

An acoustical function is nondecreasing along every curve whose velocity `x′` satisfies
`‖x′ − v‖ ≤ c`, and constant along the integral curves of `L`. For `c > 0` the inequality says that
the curve is future causal. Let `E` be finite-dimensional and let `(c, v)` be
a `C¹` field with `c ≥ 0` on a slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on each closed
subslab `[t₀, t₂] × E`, `t₂ < t₁`. Then every point of the slab is the endpoint of a curve from
the initial slice with `‖x′ − v‖ = c`, which is a null curve where `c > 0`, along which a given
`C²` acoustical function is constant; comparing a
second acoustical function along it shows that a `C²` acoustical function on the slab is
determined among `C²` ones by its values on `{t₀} × E`.

The main declarations are:

* `TauCeti.CompressibleEuler.IsAcousticalFunction`: acoustical functions of a sound-cone field
  on a set of spacetime;
* `TauCeti.CompressibleEuler.frontSpacing` and `TauCeti.CompressibleEuler.nullGenerator`: the
  spacing `κ` and the generator `L` of the level sets, with derivatives taken within a set;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.fderivWithin_apply_nullGenerator_eq_zero`:
  `L u = 0`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.of_fderivWithin_eq_smul`: a function whose
  differential is a positive multiple of that of an acoustical function is acoustical;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.mono`: restriction to subsets of unique
  differentiability, in particular to open subsets;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.comp_smul_add`: the pullback of an acoustical
  function along `q ↦ k q + b`, `k > 0`, is an acoustical function of the pulled back field;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa`: the propagation equation
  for `κ`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.transport_kappa_polytropic`: its form
  `L κ = m′ + e′ κ` for a polytropic gas, with `m′ = −((γ + 1) / (γ − 1)) T(c)` and
  `e′ = −c⁻¹ T̂ʲ L(vʲ)`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.monotoneOn_of_norm_sub_le`: acoustical
  functions are nondecreasing along curves with `‖x′ − v‖ ≤ c`, the future causal curves where
  `c > 0`;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.exists_null_curve_of_mem_slab`: on a slab,
  every point is the endpoint of a curve with `‖x′ − v‖ = c` from the initial slice along which `u`
  is constant;
* `TauCeti.CompressibleEuler.IsAcousticalFunction.le_of_mem_slab` and
  `TauCeti.CompressibleEuler.IsAcousticalFunction.eqOn_slab`: comparison and uniqueness of
  acoustical functions on a slab with given values on the initial slice;
* `TauCeti.CompressibleEuler.isAcousticalFunction_const`: the plane sound fronts of a constant
  field.
* `TauCeti.CompressibleEuler.EquationOfState.acousticalCone`: the sound-cone field `(c, v)` of a
  fluid field `(ρ, v, s)`.

See Demetrios Christodoulou and Shuang Miao, *Compressible Flow and Euler's Equations*, §2.1,
and Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves I: the
energy estimates*, §§2.1–2.2.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An acoustical function on `W ⊆ ℝ × E` for the sound-cone field `(c, v)`, given as a map
`κ : ℝ × E → ℝ × E` with `κ p = (c p, v p)`: `u` is `C¹` on `W`, its spatial differential is
nonzero, and `∂ₜ u + v · ∇u = c |∇u|`. The sign of `c` is not restricted; where `c > 0`, the
equation says that `du` is future null for the acoustical metric of `(c, v)`. Derivatives are taken
within `W`; the derivative of `u` applied to `(1, v)` is `∂ₜ u + v · ∇u`, and the norm of its
restriction to `E` is `|∇u|`. -/
structure IsAcousticalFunction (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) :
    Prop where
  /-- The function is continuously differentiable on `W`. -/
  contDiffOn : ContDiffOn ℝ 1 u W
  /-- The spatial differential `∇u` vanishes nowhere on `W`. -/
  fderivWithin_comp_inr_ne_zero :
    ∀ p ∈ W, (fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0
  /-- The eikonal equation `∂ₜ u + v · ∇u = c |∇u|`, whose sign is the future one for `c > 0`. -/
  fderivWithin_apply_eq : ∀ p ∈ W, fderivWithin ℝ u W p (1, (κ p).2) =
    (κ p).1 * ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖

variable {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- The spatial gradient `(toDual ℝ E).symm (du ∘ ι)` of an acoustical function is nonzero. -/
private theorem IsAcousticalFunction.toDual_symm_ne_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≠ 0 := by
  rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, norm_ne_zero_iff]
  exact hu.fderivWithin_comp_inr_ne_zero p hp

/-! ### The spacing and the null generator of a family of fronts -/

section Fronts

/-- The spacing `1 / |∇u|` at `p` of the level sets of a function `u` on `W ⊆ ℝ × E`, where `∇u` is
the spatial gradient within `W`. -/
noncomputable def frontSpacing (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹

/-- The spacing is the inverse of the norm of the spatial differential. -/
theorem frontSpacing_def (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) : frontSpacing W u p =
    ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖⁻¹ := (rfl)

/-- The spacing is positive wherever the spatial differential is nonzero. -/
theorem frontSpacing_pos {p : ℝ × E}
    (hd : (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) ≠ 0) : 0 < frontSpacing W u p := by
  rw [frontSpacing_def]
  exact inv_pos.mpr (norm_pos_iff.mpr hd)

/-- If the spatial differential of `u` at `p` is `w ↦ ⟪g, w⟫`, then the spacing is `‖g‖⁻¹`. -/
theorem frontSpacing_eq_inv_norm {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E} {g : E}
    (hg : ∀ w, fderivWithin ℝ u W p (0, w) = ⟪g, w⟫) : frontSpacing W u p = ‖g‖⁻¹ := by
  rw [frontSpacing_def, norm_comp_inr_eq hg]

/-- On a set of unique differentiability, the spacing of the levels of a `C^(n+1)` function without
critical points in space is `C^n`. -/
theorem contDiffOn_frontSpacing [CompleteSpace E] {n : WithTop ℕ∞} (hW : UniqueDiffOn ℝ W)
    (hu : ContDiffOn ℝ (n + 1) u W)
    (hd : ∀ p ∈ W, (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) ≠ 0) :
    ContDiffOn ℝ n (frontSpacing W u) W := by
  have h : ContDiffOn ℝ n (fun p ↦
      (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E))) W :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn
      ((hu.fderivWithin hW le_rfl).clm_comp contDiffOn_const)
  have h0 (p : ℝ × E) (hp : p ∈ W) :
      (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≠ 0 :=
    (map_ne_zero_iff _ (toDual ℝ E).symm.injective).mpr (hd p hp)
  refine ((h.norm ℝ h0).inv fun p hp ↦ norm_ne_zero_iff.mpr (h0 p hp)).congr fun p _ ↦ ?_
  rw [frontSpacing_def, Pi.inv_apply, LinearIsometryEquiv.norm_map]

variable [CompleteSpace E]

/-- The null generator `L = B − c T̂ = (1, v − c |∇u|⁻¹ ∇u)` at `p` of the level sets of an
acoustical function `u` on `W` of the field `κ = (c, v)`, normalised by `L t = 1`. Here `∇u` is the
gradient of the spatial differential `du ∘ ι` of `u` within `W`, written as
`(toDual ℝ E).symm (du ∘ ι)`. It is tangent to the level sets by
`IsAcousticalFunction.fderivWithin_apply_nullGenerator_eq_zero`. -/
noncomputable def nullGenerator (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ)
    (p : ℝ × E) : ℝ × E :=
  let grad : E :=
    (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E))
  (1, (κ p).2 - ((κ p).1 * ‖grad‖⁻¹) • grad)

/-- The formula `(1, v - c |∇u|⁻¹ ∇u)` for the null generator, with `∇u` written as
`(toDual ℝ E).symm (du ∘ ι)`. -/
theorem nullGenerator_def (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) :
    nullGenerator κ W u p = (1, (κ p).2 - ((κ p).1 *
      ‖(toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E))‖⁻¹) •
        (toDual ℝ E).symm ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E))) := (rfl)

/-- The null generator is normalised by `L t = 1`: its time component is `1`. -/
@[simp]
theorem nullGenerator_fst (κ : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (p : ℝ × E) :
    (nullGenerator κ W u p).1 = 1 := (rfl)

/-- If the spatial differential of `u` at `p` is `w ↦ ⟪g, w⟫`, then the null generator is
`(1, v - c ‖g‖⁻¹ g)`. -/
theorem nullGenerator_eq {κ : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {p : ℝ × E}
    {g : E} (hg : ∀ w, fderivWithin ℝ u W p (0, w) = ⟪g, w⟫) :
    nullGenerator κ W u p = (1, (κ p).2 - ((κ p).1 * ‖g‖⁻¹) • g) := by
  rw [nullGenerator_def, toDual_symm_comp_inr_eq hg]

omit [CompleteSpace E] in
/-- If the differentials of `u` at `p` and of `u'` at `p'` are related by `du' = a du`, then the
spacings are related by `κ' = a⁻¹ κ` for `a > 0`. -/
theorem frontSpacing_of_fderivWithin_eq_smul {W W' : Set (ℝ × E)} {u u' : ℝ × E → ℝ}
    {p p' : ℝ × E} {a : ℝ} (ha : 0 < a) (h : fderivWithin ℝ u' W' p' = a • fderivWithin ℝ u W p) :
    frontSpacing W' u' p' = a⁻¹ * frontSpacing W u p := by
  rw [frontSpacing_def, frontSpacing_def, h, ContinuousLinearMap.smul_comp, norm_smul,
    Real.norm_of_nonneg ha.le, mul_inv]

/-- If the cones at `p` and `p'` agree and the differentials are related by `du' = a du`, `a > 0`,
then the null generators agree: they depend only on the direction of the gradient. -/
theorem nullGenerator_of_fderivWithin_eq_smul {κ κ' : ℝ × E → ℝ × E} {W W' : Set (ℝ × E)}
    {u u' : ℝ × E → ℝ} {p p' : ℝ × E} {a : ℝ} (ha : 0 < a) (hκ : κ' p' = κ p)
    (h : fderivWithin ℝ u' W' p' = a • fderivWithin ℝ u W p) :
    nullGenerator κ' W' u' p' = nullGenerator κ W u p := by
  have hg (w : E) : fderivWithin ℝ u W p (0, w) = ⟪(toDual ℝ E).symm
      ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)), w⟫ := by
    rw [InnerProductSpace.toDual_symm_apply]; simp
  have hg' (w : E) : fderivWithin ℝ u' W' p' (0, w) = ⟪a • (toDual ℝ E).symm
      ((fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)), w⟫ := by
    rw [h, real_inner_smul_left, ← hg, smul_apply, smul_eq_mul]
  rw [nullGenerator_eq hg, nullGenerator_eq hg', hκ, norm_smul, Real.norm_of_nonneg ha.le,
    smul_smul]
  congr 3
  field_simp

end Fronts

/-- The null generator `L` of the level sets of an acoustical function is tangent to them:
`L u = 0`. At an interior point where `u` is differentiable, `fderivWithin_of_mem_nhds` and
`TauCeti.gradient_slice_right` identify the gradient in `nullGenerator_def` with the gradient of
`x ↦ u (t, x)` used in `IsAcousticalFunction.transport_kappa`. -/
@[simp] theorem IsAcousticalFunction.fderivWithin_apply_nullGenerator_eq_zero [CompleteSpace E]
    (hu : IsAcousticalFunction κ W u) {p : ℝ × E} (hp : p ∈ W) :
    fderivWithin ℝ u W p (nullGenerator κ W u p) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : E, ∀ w, fderivWithin ℝ u W p (0, w) = ⟪g, w⟫ :=
    ⟨_, fun w ↦ (inner_toDual_symm_comp_inr _ w).symm⟩
  have hnorm : ‖(fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖ = ‖g‖ :=
    inv_injective ((frontSpacing_def W u p).symm.trans (frontSpacing_eq_inv_norm hg))
  have : ‖g‖ ≠ 0 := hnorm ▸ norm_ne_zero_iff.2 (hu.fderivWithin_comp_inr_ne_zero p hp)
  rw [nullGenerator_eq hg, Prod.mk_sub_smul, map_sub, map_smul, hg, real_inner_self_eq_norm_sq,
    hu.fderivWithin_apply_eq p hp, hnorm, smul_eq_mul]
  field_simp
  ring

/-- The differential of an acoustical function is nonnegative on every vector `(1, w)` in the
sound cone, `‖w − v‖ ≤ c`: `∂ₜ u + w · ∇u = c |∇u| + (w − v) · ∇u ≥ 0`. -/
theorem IsAcousticalFunction.fderivWithin_apply_nonneg (hu : IsAcousticalFunction κ W u)
    {p : ℝ × E} (hp : p ∈ W) {w : E} (hw : ‖w - (κ p).2‖ ≤ (κ p).1) :
    0 ≤ fderivWithin ℝ u W p (1, w) := by
  set φ := (fderivWithin ℝ u W p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hsplit : fderivWithin ℝ u W p (1, w) =
      fderivWithin ℝ u W p (1, (κ p).2) + φ (w - (κ p).2) := by
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    ext <;> simp
  have hφ := (abs_le.1 (by simpa only [Real.norm_eq_abs] using φ.le_opNorm (w - (κ p).2))).1
  rw [hsplit, hu.fderivWithin_apply_eq p hp]
  nlinarith [mul_nonneg (norm_nonneg φ) (sub_nonneg.2 hw)]

/-- The eikonal equation is invariant under positive rescaling of the differential: if `u` is an
acoustical function of `κ` on `W`, and a `C¹` function `u'` on `W'` has `du'(p) = a(p) du(f p)`
with `a(p) > 0`, `f p ∈ W` and `κ' p = κ (f p)` at every `p ∈ W'`, then `u'` is an acoustical
function of `κ'` on `W'`. -/
theorem IsAcousticalFunction.of_fderivWithin_eq_smul {κ' : ℝ × E → ℝ × E} {W' : Set (ℝ × E)}
    {u' : ℝ × E → ℝ} (hu : IsAcousticalFunction κ W u) (hu' : ContDiffOn ℝ 1 u' W')
    {f : ℝ × E → ℝ × E} (hf : MapsTo f W' W) {a : ℝ × E → ℝ} (ha : ∀ p ∈ W', 0 < a p)
    (hκ : ∀ p ∈ W', κ' p = κ (f p))
    (h : ∀ p ∈ W', fderivWithin ℝ u' W' p = a p • fderivWithin ℝ u W (f p)) :
    IsAcousticalFunction κ' W' u' := by
  refine ⟨hu', fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [h p hp, ContinuousLinearMap.smul_comp]
    exact smul_ne_zero (ha p hp).ne' (hu.fderivWithin_comp_inr_ne_zero _ (hf hp))
  · rw [h p hp, ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg (ha p hp).le,
      smul_apply, hκ p hp, hu.fderivWithin_apply_eq _ (hf hp), smul_eq_mul]
    ring

/-- An acoustical function on `W` is one on every subset `V` of unique differentiability, for
example on every open subset. In particular an acoustical function on a slab `[t₀, t₁) × E` is one
on the open slab `(t₀, t₁) × E`. -/
theorem IsAcousticalFunction.mono (hu : IsAcousticalFunction κ W u) {V : Set (ℝ × E)}
    (hV : UniqueDiffOn ℝ V) (hVW : V ⊆ W) : IsAcousticalFunction κ V u :=
  hu.of_fderivWithin_eq_smul (hu.contDiffOn.mono hVW) (f := id) (fun _ hp ↦ hVW hp)
    (a := fun _ ↦ 1) (fun _ _ ↦ one_pos) (fun _ _ ↦ rfl) fun p hp ↦ by
      rw [one_smul, id_eq]
      exact ((hu.contDiffOn.differentiableOn one_ne_zero p (hVW hp)).hasFDerivWithinAt.mono
        hVW).fderivWithin (hV p hp)

/-- The pullback `q ↦ u (k q + b)`, `k > 0`, of an acoustical function on `W` is an acoustical
function of the pulled back cone field on the preimage of `W`. -/
theorem IsAcousticalFunction.comp_smul_add (hu : IsAcousticalFunction κ W u)
    (hW : UniqueDiffOn ℝ W) {k : ℝ} (hk : 0 < k) (b : ℝ × E) :
    IsAcousticalFunction (fun q ↦ κ (k • q + b)) ((fun q ↦ k • q + b) ⁻¹' W)
      (fun q ↦ u (k • q + b)) :=
  hu.of_fderivWithin_eq_smul (hu.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _))
    (mapsTo_preimage _ _) (a := fun _ ↦ k) (fun _ _ ↦ hk) (fun _ _ ↦ rfl)
    fun _ hq ↦ fderivWithin_comp_smul_add (f := u) (hW _ hq) hk.ne'

section Transport

variable [CompleteSpace E]

/-- Differentiating the eikonal equation `du(1, v) = c |∇u|` at an interior point `p` in the
direction `X`, where `N` is the derivative of `|∇u|` at `p`:
`d²u(X)(1, v) + du(0, dv(X)) = dc(X) |∇u| + c N(X)`. -/
private theorem fderiv_eikonal {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p)
    {N : ℝ × E →L[ℝ] ℝ} (hN : HasFDerivAt (fun q ↦ ‖gradient (fun x ↦ u (q.1, x)) q.2‖) N p)
    (X : ℝ × E) :
    fderiv ℝ (fderiv ℝ u) p X (1, v p) + fderiv ℝ u p (0, fderiv ℝ v p X) =
      fderiv ℝ c p X * ‖gradient (fun x ↦ u (p.1, x)) p.2‖ + c p * N X := by
  have heik : ∀ᶠ q in 𝓝 p,
      fderiv ℝ u q (1, v q) - c q * ‖gradient (fun x ↦ u (q.1, x)) q.2‖ = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hW, hu₂.eventually (by simp)] with q hq hq₂
    rw [gradient_slice_right (a := q.1) (b := q.2) (hq₂.differentiableAt (by simp)),
      LinearIsometryEquiv.norm_map, Prod.mk.eta, ← fderivWithin_of_mem_nhds hq, sub_eq_zero]
    exact hu.fderivWithin_apply_eq q (mem_of_mem_nhds hq)
  have hF := ((hu₂.hasFDerivAt_fderiv le_rfl).clm_apply
    ((hasFDerivAt_const 1 p).prodMk hv.hasFDerivAt)).sub (hc.hasFDerivAt.mul hN)
  have key := congrArg (fun φ : ℝ × E →L[ℝ] ℝ ↦ φ X)
    (HasFDerivAt.eq_zero_of_eventually_const hF heik)
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul] at key
  linear_combination key

/-- **The propagation equation for `κ`.** Let `u` be an acoustical function on `W` for the field
`(c, v)`, `C²` at a point `p` of the interior of `W` where `c` and `v` are differentiable. With
`∇u` the spatial gradient, `κ = 1/|∇u|`, `T̂ = κ ∇u`, `T = κ T̂` and `L = ∂ₜ + v − c T̂`, at `p`

    L κ = T̂ʲ T(vʲ) − T(c). -/
theorem IsAcousticalFunction.transport_kappa {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {p : ℝ × E} (hW : W ∈ 𝓝 p)
    (hc : DifferentiableAt ℝ c p) (hv : DifferentiableAt ℝ v p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let grad : ℝ × E → E := fun q ↦ gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × E → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : E := kappa p • grad p
    let T : ℝ × E := (0, kappa p • That)
    fderiv ℝ kappa p (1, v p - c p • That) = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T := by
  intro grad kappa That T
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ u q :=
    (hu₂.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  -- The second derivative of `u` at `p` and its symmetry.
  have hD := hu₂.hasFDerivAt_fderiv le_rfl
  have hsymm := second_derivative_symmetric_of_eventually
    (hdiff.mono fun q hq ↦ hq.hasFDerivAt) hD
  have hgp : grad p = (toDual ℝ E).symm ((fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    gradient_slice_right hdiff.self_of_nhds
  have hinner (w : E) : ⟪grad p, w⟫ = fderiv ℝ u p (0, w) := by
    rw [hgp, inner_toDual_symm_comp_inr]
  have hg : grad p ≠ 0 := by
    rw [hgp, ← fderivWithin_of_mem_nhds hW]
    exact hu.toDual_symm_ne_zero (mem_of_mem_nhds hW)
  -- The derivatives `X ↦ |∇u|⁻¹ d²u(X)(0, ∇u)` of `|∇u|` and `X ↦ −|∇u|⁻² N(X)` of `κ` at `p`.
  have hN := hasFDerivAt_norm_gradient_slice_right hdiff hD hg
  have hK : HasFDerivAt kappa (-(‖grad p‖ ^ 2)⁻¹ • ‖grad p‖⁻¹ •
      (fderiv ℝ (fderiv ℝ u) p).flip (0, grad p)) p :=
    (hasDerivAt_inv (norm_ne_zero_iff.2 hg)).comp_hasFDerivAt p hN
  have key := fderiv_eikonal hu hW hc hv hu₂ hN (0, grad p)
  rw [hK.fderiv]
  simp only [That, T, kappa, grad] at hg hinner key ⊢
  generalize gradient (fun x ↦ u (p.1, x)) p.2 = g at hg hinner key ⊢
  simp only [smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at key ⊢
  have hL : ((1 : ℝ), v p - c p • ‖g‖⁻¹ • g) = (1, v p) - (c p * ‖g‖⁻¹) • ((0 : ℝ), g) := by
    rw [smul_smul, Prod.mk_sub_smul]
  have hT : ((0 : ℝ), ‖g‖⁻¹ • ‖g‖⁻¹ • g) = (‖g‖⁻¹ ^ 2) • ((0 : ℝ), g) := by
    ext <;> simp [smul_smul, sq]
  rw [← hinner] at key
  rw [hsymm, hL, hT]
  simp only [map_sub, map_smul, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  have hgne : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  field_simp at key ⊢
  linear_combination -key

end Transport

/-- **The propagation equation for `κ` in a polytropic gas.** Let `U = (ρ, v, s)` be a classical
solution on `W` for the polytropic law `P = k ρ ^ γ`, `γ ≠ 1`, with sound speed `c`, and `u` an
acoustical function on `W` of its acoustical field `(c, v)`, `C²` at an interior point `p` of `W`.
With `κ`, `T̂`, `T` and `L` as in `IsAcousticalFunction.transport_kappa`, at `p`

    L κ = m′ + e′ κ,   m′ = −((γ + 1) / (γ − 1)) T(c),   e′ = −c⁻¹ T̂ʲ L(vʲ).

This is the general propagation equation rewritten with the momentum equation `Bv = −∇h`, where
`h = c² / (γ − 1)` is the enthalpy. -/
theorem IsAcousticalFunction.transport_kappa_polytropic {n : ℕ} {k γ : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (hγ1 : γ ≠ 1)
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : (BarotropicEquationOfState.polytropic k γ hk hγ).toEquationOfState.IsSolution W U)
    (hu : IsAcousticalFunction (fun q ↦
      ((BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1,
        (U q).2.1)) W u)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hW : W ∈ 𝓝 p) (hu₂ : ContDiffAt ℝ 2 u p) :
    let c : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
      (BarotropicEquationOfState.polytropic k γ hk hγ).soundSpeed (U q).1
    let v : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦ (U q).2.1
    let grad : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦
      gradient (fun x ↦ u (q.1, x)) q.2
    let kappa : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ ‖grad q‖⁻¹
    let That : EuclideanSpace ℝ (Fin n) := kappa p • grad p
    let T : ℝ × EuclideanSpace ℝ (Fin n) := (0, kappa p • That)
    let L : ℝ × EuclideanSpace ℝ (Fin n) := (1, v p - c p • That)
    fderiv ℝ kappa p L = -((γ + 1) / (γ - 1)) * fderiv ℝ c p T +
      (-(c p)⁻¹ * ⟪That, fderiv ℝ v p L⟫) * kappa p := by
  intro c v grad kappa That T L
  set P := BarotropicEquationOfState.polytropic k γ hk hγ
  have hp := mem_of_mem_nhds hW
  have hρp : (U p).1 ∈ P.domain := by simpa [P] using hU.density_pos hp
  have hdU : HasFDerivAt U (fderiv ℝ U p) p :=
    ((hU.contDiffOn.contDiffAt hW).differentiableAt one_ne_zero).hasFDerivAt
  have hv : HasFDerivAt v ((ContinuousLinearMap.fst ℝ _ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (fderiv ℝ U p))) p := hdU.snd.fst
  have hc : DifferentiableAt ℝ c p :=
    ((P.contDiffOn_soundSpeed.contDiffAt (P.isOpen_domain.mem_nhds hρp)).differentiableAt
      (by simp)).comp p hdU.fst.differentiableAt
  have hcp : 0 < c p := P.soundSpeed_pos hρp
  have key : fderiv ℝ kappa p (1, v p - c p • That) =
      ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T :=
    hu.transport_kappa hW hc hv.differentiableAt hu₂
  -- The momentum equation along `T̂`: `⟪Bv, T̂⟫ = −(2 / (γ − 1)) c T̂(c)`.
  have hmom : ⟪fderiv ℝ v p (1, v p), That⟫ = -(2 / (γ - 1)) * c p * fderiv ℝ c p (0, That) := by
    have h := hU.inner_fderivWithin_velocity_polytropic hk hγ hγ1 hp That
    rw [fderivWithin_of_mem_nhds hW, fderivWithin_of_mem_nhds hW] at h
    rw [hv.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simpa only [c, v, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using h
  have hT : T = kappa p • ((0 : ℝ), That) := by ext <;> simp [T]
  have hL : L = (1, v p) - c p • ((0 : ℝ), That) := Prod.mk_sub_smul _ _ _ _
  -- `key` is stated for the unfolded value of the local definition `L`.
  rw [show fderiv ℝ kappa p L = ⟪That, fderiv ℝ v p T⟫ - fderiv ℝ c p T from key, hT, hL]
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right, smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ v p (1, v p)) That, hmom]
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  field_simp
  ring

section Slab

/-- **Acoustical functions are nondecreasing along future causal curves.** Let `u` be an
acoustical function on `W` of the field `(c, v)`, and `t ↦ (t, x t)` a curve in `W` over a convex
set `D ⊆ ℝ` whose velocity lies in the sound cone, `‖x′ − v‖ ≤ c`. Then `t ↦ u (t, x t)` is
monotone on `D`. -/
theorem IsAcousticalFunction.monotoneOn_of_norm_sub_le {c : ℝ × E → ℝ} {v : ℝ × E → E}
    (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) W u) {D : Set ℝ} (hD : Convex ℝ D)
    {x x' : ℝ → E} (hxW : ∀ t ∈ D, (t, x t) ∈ W) (hx : ∀ t ∈ D, HasDerivWithinAt x (x' t) D t)
    (hcausal : ∀ t ∈ D, ‖x' t - v (t, x t)‖ ≤ c (t, x t)) :
    MonotoneOn (fun t ↦ u (t, x t)) D := by
  -- The derivative of `t ↦ u (t, x t)` is `du(1, x′)`.
  have hdu (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt (fun s ↦ u (s, x s))
      (fderivWithin ℝ u W (t, x t) (1, x' t)) D t :=
    (hu.contDiffOn.differentiableOn one_ne_zero _ (hxW t ht)).hasFDerivWithinAt
      |>.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t D).prodMk (hx t ht)) hxW
  refine monotoneOn_of_hasDerivWithinAt_nonneg hD (fun t ht ↦ (hdu t ht).continuousWithinAt)
    (fun t ht ↦ (hdu t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
  exact hu.fderivWithin_apply_nonneg (hxW t (interior_subset ht)) (hcausal t (interior_subset ht))

variable [FiniteDimensional ℝ E]

/-- **Null curves of constant `u` on a slab reach the initial slice.** Let `u` be a `C²`
acoustical function on the slab `[t₀, t₁) × E` of a `C¹` field `(c, v)` with `c ≥ 0`, such that
`c` and `‖v‖` are bounded on `[t₀, t₂] × E` for every `t₂ < t₁`. Through every point `p` of the
slab runs a curve `t ↦ (t, x t)`, `t₀ ≤ t ≤ p.1`, ending at `p`, with `‖x′ − v‖ = c` and along
which `u` is constant. Where `c > 0`, the velocity equation says that the curve is null for the
acoustical metric; where `c = 0`, it says `x′ = v`. -/
theorem IsAcousticalFunction.exists_null_curve_of_mem_slab {c : ℝ × E → ℝ} {v : ℝ × E → E}
    {t₀ t₁ : ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ)) (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ))
    (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ)) (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    {p : ℝ × E} (hp : p ∈ Ico t₀ t₁ ×ˢ univ) :
    ∃ x x' : ℝ → E, x p.1 = p.2 ∧ ∀ t ∈ Icc t₀ p.1, HasDerivWithinAt x (x' t) (Icc t₀ p.1) t ∧
      ‖x' t - v (t, x t)‖ = c (t, x t) ∧ u (t, x t) = u p := by
  set S := Ico t₀ t₁ ×ˢ (univ : Set E)
  have hp₀ := hp.1.1
  have hp₁ := hp.1.2
  have hsub : Icc t₀ p.1 ×ˢ (univ : Set E) ⊆ S := prod_mono (Icc_subset_Ico_right hp₁) le_rfl
  -- The gradient `∇u` and the spatial part `w = v − c T̂` of the generator `L` are `C¹`.
  set g : ℝ × E → E := fun q ↦
    (toDual ℝ E).symm ((fderivWithin ℝ u S q).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hg₀ (q : ℝ × E) (hq : q ∈ S) : g q ≠ 0 := hu.toDual_symm_ne_zero hq
  have hg : ContDiffOn ℝ 1 g S :=
    (toDual ℝ E).symm.contDiff.comp_contDiffOn
      ((hu₂.fderivWithin ((uniqueDiffOn_Ico t₀ t₁).prod uniqueDiffOn_univ) (by norm_num)).clm_comp
        contDiffOn_const)
  set w : ℝ × E → E := fun q ↦ v q - (c q * ‖g q‖⁻¹) • g q
  have hw : ContDiffOn ℝ 1 w S :=
    hv.sub ((hc.mul ((hg.norm ℝ hg₀).inv fun q hq ↦ norm_ne_zero_iff.2 (hg₀ q hq))).smul hg)
  have hnorm (q : ℝ × E) (hq : q ∈ S) : ‖w q - v q‖ = c q := by
    simp [w, norm_smul, abs_of_nonneg (hc₀ q hq), norm_ne_zero_iff.2 (hg₀ q hq)]
  -- The curve is the integral curve of the generator `L = B − c T̂`, run back from `p`.
  -- `w` is bounded on `[t₀, p.1] × E`, so its integral curve through `p` reaches `t₀`.
  obtain ⟨M, hM⟩ := hbdd p.1 hp₁
  have hwM (t : ℝ) (ht : t ∈ Icc t₀ p.1) (y : E) : ‖w (t, y)‖ ≤ (2 * M).toNNReal := by
    have hq : (t, y) ∈ S := hsub ⟨ht, mem_univ y⟩
    obtain ⟨hcM, hvM⟩ := hM (t, y) ⟨ht, mem_univ y⟩
    calc ‖w (t, y)‖ ≤ ‖v (t, y)‖ + ‖w (t, y) - v (t, y)‖ := norm_le_insert' _ _
      _ ≤ (2 * M).toNNReal := by
        rw [hnorm _ hq, Real.coe_toNNReal']
        exact (by linarith : ‖v (t, y)‖ + c (t, y) ≤ 2 * M).trans (le_max_left _ _)
  have hwL := (hw.mono hsub).locallyLipschitzOn ((convex_Icc t₀ p.1).prod convex_univ)
  obtain ⟨x, hx₀, hx, hconst⟩ := hwL.exists_material_curve_of_mem_slab
    (hu.contDiffOn.differentiableOn one_ne_zero)
    (fun _ hq ↦ by
      simpa only [nullGenerator_def] using hu.fderivWithin_apply_nullGenerator_eq_zero hq)
    hsub ⟨hp₀, le_rfl⟩ _ hwM p.2
  exact ⟨x, fun t ↦ w (t, x t), hx₀, fun t ht ↦
    ⟨hx t ht, hnorm _ (hsub ⟨ht, mem_univ _⟩), hconst t ht⟩⟩


/-- **Comparison of acoustical functions on a slab.** Let `(c, v)` be a `C¹` field with `c ≥ 0`
on the slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on `[t₀, t₂] × E` for every `t₂ < t₁`. If
`u` is a `C²` acoustical function and `u′` an acoustical function of this field on the slab, and
`u ≤ u′` on the initial slice `{t₀} × E`, then `u ≤ u′` on the slab. -/
theorem IsAcousticalFunction.le_of_mem_slab {c : ℝ × E → ℝ} {v : ℝ × E → E} {t₀ t₁ : ℝ}
    {u' : ℝ × E → ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ))
    (hu' : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u')
    (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ)) (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ))
    (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    (h₀ : ∀ y, u (t₀, y) ≤ u' (t₀, y)) {p : ℝ × E} (hp : p ∈ Ico t₀ t₁ ×ˢ univ) :
    u p ≤ u' p := by
  obtain ⟨x, x', hx₀, hx⟩ := hu.exists_null_curve_of_mem_slab hu₂ hc hv hc₀ hbdd hp
  have hxS (t : ℝ) (ht : t ∈ Icc t₀ p.1) : (t, x t) ∈ Ico t₀ t₁ ×ˢ (univ : Set E) :=
    ⟨⟨ht.1, ht.2.trans_lt hp.1.2⟩, mem_univ _⟩
  have hmono := hu'.monotoneOn_of_norm_sub_le (convex_Icc t₀ p.1) hxS (fun t ht ↦ (hx t ht).1)
    fun t ht ↦ (hx t ht).2.1.le
  have hstart : t₀ ∈ Icc t₀ p.1 := ⟨le_rfl, hp.1.1⟩
  have hend : p.1 ∈ Icc t₀ p.1 := ⟨hp.1.1, le_rfl⟩
  calc u p = u (t₀, x t₀) := ((hx t₀ hstart).2.2).symm
    _ ≤ u' (t₀, x t₀) := h₀ _
    _ ≤ u' (p.1, x p.1) := hmono hstart hend hp.1.1
    _ = u' p := by rw [hx₀]

/-- **Uniqueness of acoustical functions on a slab.** Let `(c, v)` be a `C¹` field with `c ≥ 0`
on the slab `[t₀, t₁) × E`, with `c` and `‖v‖` bounded on `[t₀, t₂] × E` for every `t₂ < t₁`. Two
`C²` acoustical functions of this field on the slab with the same values on the initial slice
`{t₀} × E` agree on the slab. -/
theorem IsAcousticalFunction.eqOn_slab {c : ℝ × E → ℝ} {v : ℝ × E → E} {t₀ t₁ : ℝ}
    {u' : ℝ × E → ℝ} (hu : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u)
    (hu₂ : ContDiffOn ℝ 2 u (Ico t₀ t₁ ×ˢ univ))
    (hu' : IsAcousticalFunction (fun q ↦ (c q, v q)) (Ico t₀ t₁ ×ˢ univ) u')
    (hu'₂ : ContDiffOn ℝ 2 u' (Ico t₀ t₁ ×ˢ univ))
    (hc : ContDiffOn ℝ 1 c (Ico t₀ t₁ ×ˢ univ)) (hv : ContDiffOn ℝ 1 v (Ico t₀ t₁ ×ˢ univ))
    (hc₀ : ∀ q ∈ Ico t₀ t₁ ×ˢ univ, 0 ≤ c q)
    (hbdd : ∀ t₂ < t₁, ∃ M, ∀ q ∈ Icc t₀ t₂ ×ˢ (univ : Set E), c q ≤ M ∧ ‖v q‖ ≤ M)
    (h₀ : ∀ y, u (t₀, y) = u' (t₀, y)) : EqOn u u' (Ico t₀ t₁ ×ˢ univ) := fun _ hp ↦
  le_antisymm (hu.le_of_mem_slab hu₂ hu' hc hv hc₀ hbdd (fun y ↦ (h₀ y).le) hp)
    (hu'.le_of_mem_slab hu'₂ hu hc hv hc₀ hbdd (fun y ↦ (h₀ y).ge) hp)

end Slab

/-- The differential within `W` of the plane-front function `a (t − t₀) − ⟪e, x⟫`, at a point of
unique differentiability, is `a dt − ⟪e, dx⟫`. -/
theorem fderivWithin_planeFront_apply {p : ℝ × E} (hW : UniqueDiffWithinAt ℝ W p) (a t₀ : ℝ)
    (e : E) (X : ℝ × E) :
    fderivWithin ℝ (fun q : ℝ × E ↦ a * (q.1 - t₀) - ⟪e, q.2⟫) W p X = a * X.1 - ⟪e, X.2⟫ := by
  have h : HasFDerivAt (fun q : ℝ × E ↦ a * (q.1 - t₀) - ⟪e, q.2⟫)
      (a • ContinuousLinearMap.fst ℝ ℝ E - (innerSL ℝ e).comp (.snd ℝ ℝ E)) p :=
    ((hasFDerivAt_fst.sub_const t₀).const_mul _).sub
      ((innerSL ℝ e).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h.hasFDerivWithinAt.fderivWithin hW]
  simp

/-- **Plane sound fronts.** For the constant field `(c₀, v₀)` and a unit vector `e`, the function
`u(t, x) = (⟪v₀, e⟫ + c₀) (t − t₀) − ⟪e, x⟫` is an acoustical function on every set of unique
differentiability. Its level sets are the hyperplanes `⟪e, x⟫ = (⟪v₀, e⟫ + c₀) (t − t₀) + const`,
moving in the direction `e` with speed `⟪v₀, e⟫ + c₀`. -/
theorem isAcousticalFunction_const (hW : UniqueDiffOn ℝ W) (c₀ : ℝ) (v₀ : E) {e : E}
    (he : ‖e‖ = 1) (t₀ : ℝ) :
    IsAcousticalFunction (fun _ ↦ (c₀, v₀)) W
      (fun q ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) := by
  have hcomp : ∀ q ∈ W, (fderivWithin ℝ (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      W q).comp (ContinuousLinearMap.inr ℝ ℝ E) = -innerSL ℝ e := fun q hq ↦ by
    ext x
    simp [fderivWithin_planeFront_apply (hW q hq)]
  have hcd : ContDiff ℝ 1 (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub (contDiff_const.inner ℝ contDiff_snd)
  refine ⟨hcd.contDiffOn, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hcomp q hq, neg_ne_zero, ← norm_ne_zero_iff, innerSL_apply_norm, he]
    exact one_ne_zero
  · rw [hcomp q hq, norm_neg, innerSL_apply_norm, he, fderivWithin_planeFront_apply (hW q hq)]
    simp [real_inner_comm]

/-! ### The acoustical cone field of a fluid -/

/-- The acoustical cone field of a fluid field `U = (ρ, v, s)`: at each point the sound speed
`c(ρ, s)` and the velocity `v`. -/
noncomputable def EquationOfState.acousticalCone (e : EquationOfState) {n : ℕ}
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (e.soundSpeed ((U q).1, (U q).2.2), (U q).2.1)

/-- The acoustical cone field at a point is the pair of the sound speed and the velocity. -/
@[simp]
theorem EquationOfState.acousticalCone_apply (e : EquationOfState) {n : ℕ}
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalCone U q = (e.soundSpeed ((U q).1, (U q).2.2), (U q).2.1) := (rfl)

/-- The acoustical cone field of the pullback of a fluid field is the pullback of its acoustical
cone field. -/
theorem EquationOfState.acousticalCone_comp (e : EquationOfState) {n : ℕ}
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)) :
    e.acousticalCone (fun q ↦ U (f q)) = fun q ↦ e.acousticalCone U (f q) := (rfl)

/-- The acoustical cone field of a constant state is constant. -/
theorem EquationOfState.acousticalCone_const (e : EquationOfState) {n : ℕ}
    (U₀ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.acousticalCone (fun _ ↦ U₀) = fun _ ↦ (e.soundSpeed (U₀.1, U₀.2.2), U₀.2.1) := (rfl)

/-- The acoustical cone field of a classical solution is `C¹`. -/
theorem EquationOfState.IsSolution.contDiffOn_acousticalCone {e : EquationOfState} {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsSolution D U) : ContDiffOn ℝ 1 (e.acousticalCone U) D := by
  have hU := h.contDiffOn
  have hs : ContDiffOn ℝ 1 (fun q ↦ ((U q).1, (U q).2.2)) D := hU.fst.prodMk hU.snd.snd
  exact (((e.contDiffOn_soundSpeed.of_le (by simp)).comp hs h.mem_domain).prodMk hU.snd.fst).congr
    fun q _ ↦ e.acousticalCone_apply U q

/-- The acoustical cone field of a classical solution is continuous. -/
theorem EquationOfState.IsSolution.continuousOn_acousticalCone {e : EquationOfState} {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsSolution D U) : ContinuousOn (e.acousticalCone U) D :=
  h.contDiffOn_acousticalCone.continuousOn

/-- The sound speed of a classical solution is positive. -/
theorem EquationOfState.IsSolution.acousticalCone_fst_pos {e : EquationOfState} {n : ℕ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsSolution D U) {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D) :
    0 < (e.acousticalCone U q).1 := by
  simpa using e.soundSpeed_pos (h.mem_domain q hq)

end TauCeti.CompressibleEuler
