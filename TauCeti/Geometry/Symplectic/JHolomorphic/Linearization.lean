/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Varying
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.JHolomorphic.Symbol

/-!
# Local-coordinate Cauchy–Riemann linearization

The Cauchy–Riemann defect is `du ∘ j - J(u) ∘ du`. Its zero set recovers
J-holomorphicity when the map is differentiable. We differentiate this actual nonlinear
operator for a jointly twice continuously differentiable family of maps and a differentiable
family of target endomorphisms. The parameter derivative includes both the
variation of the map and the variation of the target almost complex structure. At a zero of
the defect, the linearization for the half-normalized Cauchy–Riemann expression is obtained
by postcomposing with half the target complex structure. If every map of the family solves the
Cauchy–Riemann equation at the point, the linearization vanishes in the direction of the
parameter derivative of the family
(`cauchyRiemannLinearization_eq_zero_of_eventually_cauchyRiemannOperator_eq_zero`): variations
through solutions lie in its kernel.

These are local-coordinate formulas, without a Sobolev completion or a transversality
assertion. The Leibniz rule identifies the first-order symbol, and the reparametrization
formula proves that, for a `C²` curve J-holomorphic near the point, differentiable infinitesimal
source reparametrizations have tangent-valued linearization. This holds also for a source
structure `j` varying with the point, frozen at its value at the point in the linearization
(`cauchyRiemannLinearization_fderiv_apply_of_varying`), as for a curve read in a chart of a
Riemann surface. Consequently, at a curve with injective derivative, a direction tangent to the
curve near the point has tangent-valued linearization there
(`cauchyRiemannLinearization_apply_mem_range_of_eventually_mem_range`), so the normal class of
the linearization only depends on the normal class of the direction.
For square-minus-one structures, the defect equals twice the usual anti-complex-linear part
composed with the source structure.

At a point where the defect vanishes, the linearization `D ξ` is anti-linear in the source
direction when `j² = -1` and `J² = -1` near the image point: `D ξ (j v) = -J (D ξ v)`
(`cauchyRiemannLinearization_comp_eq_neg_comp`). It is complex linear in `ξ` only up to a term
of order zero: on the lift `y ↦ J (u y) (ξ y)` it equals `J (D ξ v)` plus the coordinate
expression of the Nijenhuis tensor of `J` on `du v` and `ξ x`
(`cauchyRiemannLinearization_clm_apply`).
The geometric linearization follows McDuff–Salamon, *J-holomorphic Curves and Symplectic
Topology*, Section 3.1. The exchange of map and parameter derivatives uses
`TauCeti.hasFDerivAt_spatialFDeriv`, based on Mathlib's `ContDiffAt.isSymmSndFDerivAt`.
-/

public section

namespace TauCeti

open ContinuousLinearMap Filter
open scoped ContDiff Topology

variable {P U V : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous-linear Cauchy–Riemann defect at a point. No square-minus-one
condition is needed for the construction or its differentiation. -/
noncomputable def cauchyRiemannOperator (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u : U → V) (x : U) : U →L[ℝ] V :=
  (fderiv ℝ u x).comp j - (J (u x)).comp (fderiv ℝ u x)

/-- Evaluation of the Cauchy–Riemann defect. -/
@[simp]
theorem cauchyRiemannOperator_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u : U → V) (x v : U) :
    cauchyRiemannOperator j J u x v =
      fderiv ℝ u x (j v) - J (u x) (fderiv ℝ u x v) :=
  (rfl)

/-- A vanishing Cauchy–Riemann defect makes the derivative intertwine the source and
target endomorphisms pointwise. -/
theorem fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u : U → V} {x : U}
    (h : cauchyRiemannOperator j J u x = 0) (v : U) :
    fderiv ℝ u x (j v) = J (u x) (fderiv ℝ u x v) := by
  have hv := congrArg (fun L : U →L[ℝ] V ↦ L v) h
  simpa only [cauchyRiemannOperator_apply, zero_apply, sub_eq_zero] using hv

/-- Vanishing of the defect is precisely the existing J-holomorphicity condition.
Finite dimensionality supplies continuity of the algebraic almost complex structures. -/
theorem cauchyRiemannOperator_eq_zero_iff [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (j : AlmostComplexStructure U) (J : V → AlmostComplexStructure V) (u : U → V) (x : U)
    (hu : DifferentiableAt ℝ u x) :
    cauchyRiemannOperator j.toLinearMap.toContinuousLinearMap
      (fun y ↦ (J y).toLinearMap.toContinuousLinearMap) u x = 0 ↔
      IsJHolomorphicAt (fun _ ↦ j) J u x := by
  constructor
  · intro h
    apply isJHolomorphicAt_of_hasFDerivAt hu.hasFDerivAt
    apply (isComplexLinearMap_iff_apply _ _ _).mpr
    exact fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero h
  · intro h
    ext v
    simp [h.fderiv_apply_commute]

/-- On an open set, the zero set of the defect agrees with J-holomorphicity on that set. -/
theorem cauchyRiemannOperator_eq_zero_on_iff [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (j : AlmostComplexStructure U) (J : V → AlmostComplexStructure V) (u : U → V)
    {s : Set U} (hs : IsOpen s) (hu : DifferentiableOn ℝ u s) :
    (∀ x ∈ s, cauchyRiemannOperator j.toLinearMap.toContinuousLinearMap
      (fun y ↦ (J y).toLinearMap.toContinuousLinearMap) u x = 0) ↔
      IsJHolomorphicOn (fun _ ↦ j) J u s := by
  rw [hs.isJHolomorphicOn_iff]
  exact forall₂_congr fun x hx ↦
    cauchyRiemannOperator_eq_zero_iff j J u x ((hu x hx).differentiableAt (hs.mem_nhds hx))

/-- The derivative of the Cauchy–Riemann defect in a map direction `ξ`, with the
target endomorphism field fixed. -/
noncomputable def cauchyRiemannLinearization (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ : U → V) (x : U) : U →L[ℝ] V :=
  (fderiv ℝ ξ x).comp j - (J (u x)).comp (fderiv ℝ ξ x) -
    (fderiv ℝ J (u x) (ξ x)).comp (fderiv ℝ u x)

/-- Evaluation of the local-coordinate map linearization. -/
@[simp]
theorem cauchyRiemannLinearization_apply (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ : U → V) (x v : U) :
    cauchyRiemannLinearization j J u ξ x v =
      fderiv ℝ ξ x (j v) - J (u x) (fderiv ℝ ξ x v) -
        fderiv ℝ J (u x) (ξ x) (fderiv ℝ u x v) :=
  (rfl)

/-- At a pseudoholomorphic map, the linearization takes values in complex-antilinear
maps, even when the target almost complex structure is not integrable. -/
theorem isComplexAntilinear_cauchyRiemannLinearization
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u : U → V} (ξ : U → V) {x : U}
    (hj : ∀ v, j (j v) = -v)
    (hJ : ∀ᶠ y in 𝓝 (u x), ∀ v, J y (J y v) = -v)
    (hu : cauchyRiemannOperator j J u x = 0) :
    IsComplexAntilinear j.toLinearMap (J (u x)).toLinearMap
      (cauchyRiemannLinearization j J u ξ x).toLinearMap := by
  apply isComplexAntilinear_of_apply
  intro v
  simp only [ContinuousLinearMap.coe_coe, cauchyRiemannLinearization_apply,
    hj, map_neg, fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hu,
    fderiv_apply_apply_eq_neg_of_eventually_const
      (hJ.mono fun _ hy ↦ hy (fderiv ℝ u x v)), map_sub, hJ.self_of_nhds]
  abel

/-- The local-coordinate linearization is additive on differentiable directions. -/
@[simp]
theorem cauchyRiemannLinearization_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ η : U → V) (x : U) (hξ : DifferentiableAt ℝ ξ x)
    (hη : DifferentiableAt ℝ η x) :
    cauchyRiemannLinearization j J u (ξ + η) x =
      cauchyRiemannLinearization j J u ξ x + cauchyRiemannLinearization j J u η x := by
  ext v
  simp only [cauchyRiemannLinearization_apply, fderiv_add hξ hη, _root_.add_apply,
    Pi.add_apply, map_add]
  abel

/-- The local-coordinate linearization respects real scaling, including for totalized
derivatives. -/
@[simp]
theorem cauchyRiemannLinearization_smul (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ : U → V) (x : U) (c : ℝ) :
    cauchyRiemannLinearization j J u (c • ξ) x = c • cauchyRiemannLinearization j J u ξ x := by
  ext v
  simp only [cauchyRiemannLinearization_apply, fderiv_const_smul_field c,
    _root_.smul_apply, Pi.smul_apply, map_smul, smul_sub]

/-- The local-coordinate linearization at `x` only depends on the germ of the direction at `x`. -/
theorem _root_.Filter.EventuallyEq.cauchyRiemannLinearization_eq {j : U →L[ℝ] U}
    {J : V → V →L[ℝ] V} {u ξ η : U → V} {x : U} (h : ξ =ᶠ[𝓝 x] η) :
    cauchyRiemannLinearization j J u ξ x = cauchyRiemannLinearization j J u η x := by
  ext v
  simp only [cauchyRiemannLinearization_apply, h.fderiv_eq, h.self_of_nhds]

/-- The half-normalized Cauchy–Riemann linearization in coordinates, obtained
by applying the target complex structure and dividing the defect linearization
by two at a pseudoholomorphic map. -/
noncomputable def normalizedCauchyRiemannLinearization
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) : U →L[ℝ] V :=
  (2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannLinearization j J u ξ x)

/-- The normalized operator is half the defect linearization postcomposed with the target
complex structure. -/
theorem normalizedCauchyRiemannLinearization_def
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x : U) :
    normalizedCauchyRiemannLinearization j J u ξ x =
      (2⁻¹ : ℝ) • (J (u x)).comp (cauchyRiemannLinearization j J u ξ x) := (rfl)

/-- Pointwise evaluation of the half-normalized linearization. -/
@[simp]
theorem normalizedCauchyRiemannLinearization_apply
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (x v : U) :
    normalizedCauchyRiemannLinearization j J u ξ x v =
      (2⁻¹ : ℝ) • J (u x) (cauchyRiemannLinearization j J u ξ x v) := by
  rfl

/-- The normalized linearization is additive on differentiable directions. -/
@[simp]
theorem normalizedCauchyRiemannLinearization_add (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ η : U → V) (x : U) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x) :
    normalizedCauchyRiemannLinearization j J u (ξ + η) x =
      normalizedCauchyRiemannLinearization j J u ξ x +
        normalizedCauchyRiemannLinearization j J u η x := by
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, _root_.add_apply,
    cauchyRiemannLinearization_add j J u ξ η x hξ hη, map_add, smul_add]

/-- The normalized linearization respects real scaling of the direction. -/
@[simp]
theorem normalizedCauchyRiemannLinearization_smul (j : U →L[ℝ] U) (J : V → V →L[ℝ] V)
    (u ξ : U → V) (x : U) (c : ℝ) :
    normalizedCauchyRiemannLinearization j J u (c • ξ) x =
      c • normalizedCauchyRiemannLinearization j J u ξ x := by
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_smul,
    _root_.smul_apply, map_smul]
  exact smul_comm _ _ _

/-- The normalized linearization depends only on the germ of its direction. -/
theorem _root_.Filter.EventuallyEq.normalizedCauchyRiemannLinearization_eq
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u ξ η : U → V} {x : U}
    (h : ξ =ᶠ[𝓝 x] η) :
    normalizedCauchyRiemannLinearization j J u ξ x =
      normalizedCauchyRiemannLinearization j J u η x := by
  rw [normalizedCauchyRiemannLinearization_def, normalizedCauchyRiemannLinearization_def,
    h.cauchyRiemannLinearization_eq]

/-- The normalized linearization depends only on the germs of the map and of the direction. -/
theorem normalizedCauchyRiemannLinearization_congr_of_eventuallyEq (j : U →L[ℝ] U)
    (J : V → V →L[ℝ] V) {u u' ξ η : U → V} {x : U} (hu : u =ᶠ[𝓝 x] u') (hξ : ξ =ᶠ[𝓝 x] η) :
    normalizedCauchyRiemannLinearization j J u ξ x =
      normalizedCauchyRiemannLinearization j J u' η x := by
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    hu.self_of_nhds, hu.fderiv_eq, hξ.self_of_nhds, hξ.fderiv_eq]

/-- The normalized linearization is `C^n` at a point where the map, the direction, and the
structure near the image of the point are `C^(n+1)`. -/
theorem _root_.ContDiffAt.contDiffAt_normalizedCauchyRiemannLinearization {n : WithTop ℕ∞}
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u ξ : U → V} {x : U}
    (hu : ContDiffAt ℝ (n + 1) u x) (hξ : ContDiffAt ℝ (n + 1) ξ x)
    (hJ : ContDiffAt ℝ (n + 1) J (u x)) :
    ContDiffAt ℝ n (normalizedCauchyRiemannLinearization j J u ξ) x := by
  have hn : n ≤ n + 1 := le_self_add
  have hJu := (hJ.of_le hn).comp x (hu.of_le hn)
  have hdJ := (hJ.fderiv_right le_rfl).comp x (hu.of_le hn)
  have hdu := hu.fderiv_right le_rfl
  have hdξ := hξ.fderiv_right le_rfl
  have hc := ((hdξ.clm_comp (contDiffAt_const (c := j))).sub (hJu.clm_comp hdξ)).sub
    ((hdJ.clm_apply (hξ.of_le hn)).clm_comp hdu)
  refine ((hJu.clm_comp hc).const_smul (2⁻¹ : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  ext v
  simp only [normalizedCauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply,
    smul_apply, sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply]

/-- The coefficients of the coordinate linearization are `C^n` when the map, direction and
target almost complex structure are `C^(n+1)` on their open domains. -/
theorem contDiffOn_normalizedCauchyRiemannLinearization {n : WithTop ℕ∞}
    (j : U →L[ℝ] U) {J : V → V →L[ℝ] V} {u ξ : U → V} {s : Set U} {t : Set V}
    (hs : IsOpen s) (ht : IsOpen t) (hu : Set.MapsTo u s t)
    (hJ : ContDiffOn ℝ (n + 1) J t) (hu' : ContDiffOn ℝ (n + 1) u s)
    (hξ : ContDiffOn ℝ (n + 1) ξ s) :
    ContDiffOn ℝ n (normalizedCauchyRiemannLinearization j J u ξ) s := fun _ hx ↦
  ((hu'.contDiffAt (hs.mem_nhds hx)).contDiffAt_normalizedCauchyRiemannLinearization
    (hξ.contDiffAt (hs.mem_nhds hx)) (hJ.contDiffAt (ht.mem_nhds (hu hx)))).contDiffWithinAt

/-- The normalized linearization varies continuously at a point where the map, the
structure near its image, and the direction have continuous first derivatives. -/
theorem _root_.ContDiffAt.continuousAt_normalizedCauchyRiemannLinearization
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u ξ : U → V} {x : U}
    (hu : ContDiffAt ℝ 1 u x) (hξ : ContDiffAt ℝ 1 ξ x)
    (hJ : ContDiffAt ℝ 1 J (u x)) :
    ContinuousAt (normalizedCauchyRiemannLinearization j J u ξ) x :=
  (ContDiffAt.contDiffAt_normalizedCauchyRiemannLinearization (n := 0) (j := j)
    (by simpa using hu) (by simpa using hξ) (by simpa using hJ)).continuousAt

/-- The nonlinear defect is differentiable along jointly `C²` map families and differentiable
endomorphism families. This is a derivative in the parameter normed space. -/
theorem differentiableAt_cauchyRiemannOperator
    (j : U →L[ℝ] U) (J : P → V → V →L[ℝ] V) (u : P → U → V)
    (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (p, u p x)) :
    DifferentiableAt ℝ (fun q ↦ cauchyRiemannOperator j (J q) (u q) x) p := by
  have hdu := (hu.fderiv (m := 1) contDiffAt_const (by norm_num)).differentiableAt
    (by norm_num)
  have huP := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)
  have hJP := hJ.hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk huP)
  simpa only [cauchyRiemannOperator, Function.comp_def, Function.uncurry_def, id_eq,
    Pi.sub_def] using
    (hdu.clm_comp (differentiableAt_const j)).sub (hJP.differentiableAt.clm_comp hdu)

/-- Universal variation of the nonlinear Cauchy–Riemann operator. The direction field is
the actual parameter derivative of `u`; equality of mixed derivatives follows from joint
`C²` regularity rather than being an additional assumption. -/
theorem fderiv_cauchyRiemannOperator_apply
    (j : U →L[ℝ] U) (J : P → V → V →L[ℝ] V) (u : P → U → V)
    (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ (Function.uncurry J) (p, u p x)) (h : P) (v : U) :
    fderiv ℝ (fun q ↦ cauchyRiemannOperator j (J q) (u q) x) p h v =
      cauchyRiemannLinearization j (J p) (u p)
        (fun y ↦ fderiv ℝ (fun q ↦ u q y) p h) x v -
      fderiv ℝ (fun q ↦ J q (u p x)) p h (fderiv ℝ (u p) x v) := by
  have hF := hu.differentiableAt (by norm_num)
  have hA := hasFDerivAt_spatialFDeriv (𝕜 := ℝ) (F := Function.uncurry u)
    (p := p) (x := x) (by simpa using hu)
  have hξ := hasFDerivAt_parameterFDeriv_apply (F := fun w ↦ u w.1 w.2) hu h
  have huP := hF.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)
  have hJP := hJ.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk huP)
  have hresF := ((hA.clm_comp (hasFDerivAt_const (x := p) j)).sub
    (hJP.clm_comp hA)).fderiv
  simp only [Function.comp_def, Function.uncurry_def, id_eq, Pi.sub_def] at hresF
  simp only [cauchyRiemannOperator]
  rw [hresF]
  simp only [cauchyRiemannLinearization_apply, _root_.sub_apply, _root_.add_apply, comp_apply,
    compL_apply, flip_apply, _root_.zero_apply, map_zero, zero_add]
  rw [hξ.fderiv]
  simp only [flip_apply]
  have hJp := hJ.hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (u p x))
  have hJx := hJ.hasFDerivAt.comp (u p x)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p (u p x))
  have eJp := hJp.fderiv
  have eJx := hJx.fderiv
  have euP := huP.fderiv
  simp only [Function.comp_def, Function.uncurry_def] at eJp eJx euP
  rw [eJp, eJx, euP]
  simp only [comp_apply, inl_apply, inr_apply, ContinuousLinearMap.prod_apply, id_apply]
  have hsplit (a : V) : (h, a) = (0, a) + (h, (0 : V)) := by simp
  rw [hsplit, map_add]
  simp only [_root_.add_apply]
  abel

/-- The half-normalized linearization differentiates the half-normalized
Cauchy–Riemann expression along a map family at a zero of the defect. -/
theorem fderiv_normalizedCauchyRiemannOperator_apply
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : P → U → V)
    (p : P) (x : U) (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x))
    (hJ : DifferentiableAt ℝ J (u p x))
    (hJ_sq : ∀ᶠ y in 𝓝 (u p x), ∀ w, J y (J y w) = -w)
    (hhol : cauchyRiemannOperator j J (u p) x = 0) (h : P) (v : U) :
    fderiv ℝ (fun q ↦ (2⁻¹ : ℝ) •
      (fderiv ℝ (u q) x v + J (u q x) (fderiv ℝ (u q) x (j v)))) p h =
      normalizedCauchyRiemannLinearization j J (u p) (fun y ↦ fderiv ℝ (u · y) p h) x v := by
  have hu_p : DifferentiableAt ℝ (u · x) p := by
    exact (hu.differentiableAt (by norm_num)).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x).differentiableAt
  have hJ_p : DifferentiableAt ℝ (Function.uncurry fun _ : P ↦ J) (p, u p x) :=
    hJ.comp (p, u p x) differentiableAt_snd
  have h_defect := differentiableAt_cauchyRiemannOperator j (fun _ : P ↦ J) u p x hu hJ_p
  have h_defect_eval : DifferentiableAt ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x v) p :=
    h_defect.clm_apply (differentiableAt_const v)
  have h_eq : (fun q ↦ (2⁻¹ : ℝ) •
      (fderiv ℝ (u q) x v + J (u q x) (fderiv ℝ (u q) x (j v)))) =ᶠ[𝓝 p]
      (fun q ↦ (2⁻¹ : ℝ) • J (u q x) (cauchyRiemannOperator j J (u q) x v)) := by
    filter_upwards [hu_p.continuousAt.eventually hJ_sq] with q hq
    simp only [cauchyRiemannOperator_apply, map_sub, hq, sub_neg_eq_add, add_comm]
  have h_eval :
      fderiv ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x v) p h =
        fderiv ℝ (fun q ↦ cauchyRiemannOperator j J (u q) x) p h v := by
    rw [fderiv_clm_apply h_defect (differentiableAt_const v)]
    simp
  rw [h_eq.fderiv_eq, normalizedCauchyRiemannLinearization_apply]
  have h_Ju : DifferentiableAt ℝ (fun q ↦ J (u q x)) p := hJ.comp p hu_p
  have h_prod := (h_Ju.hasFDerivAt.clm_apply h_defect_eval.hasFDerivAt
    |>.const_smul (2⁻¹ : ℝ)).fderiv
  rw [Pi.smul_def] at h_prod
  rw [h_prod]
  simp only [smul_apply, comp_apply, hhol, zero_apply, map_zero, add_zero]
  rw [h_eval, fderiv_cauchyRiemannOperator_apply j (fun _ : P ↦ J) u p x hu hJ_p]
  simp

/-- **Variations through solutions lie in the kernel of the linearization.** If the maps `u q` of
a jointly `C²` family solve the Cauchy–Riemann equation at `x` for every `q` near `p`, then the
linearization at `u p` vanishes at `x` in the direction of the parameter derivative
`y ↦ ∂_q u q y (h)` of the family, for every `h`. -/
theorem cauchyRiemannLinearization_eq_zero_of_eventually_cauchyRiemannOperator_eq_zero
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : P → U → V) (p : P) (x : U)
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, x)) (hJ : DifferentiableAt ℝ J (u p x))
    (hhol : ∀ᶠ q in 𝓝 p, cauchyRiemannOperator j J (u q) x = 0) (h : P) :
    cauchyRiemannLinearization j J (u p) (fun y ↦ fderiv ℝ (fun q ↦ u q y) p h) x = 0 := by
  ext v
  have hJ' : DifferentiableAt ℝ (Function.uncurry fun _ : P ↦ J) (p, u p x) :=
    hJ.comp (p, u p x) differentiableAt_snd
  have h0 := fderiv_cauchyRiemannOperator_apply j (fun _ : P ↦ J) u p x hu hJ' h v
  have hzero : (fun q ↦ cauchyRiemannOperator j J (u q) x) =ᶠ[𝓝 p] fun _ ↦ 0 := hhol
  rw [hzero.fderiv_eq] at h0
  simpa using h0.symm

/-- Differentiating the holomorphicity identity in a source direction, for a source structure `j`
that varies with the point. -/
private theorem fderiv_cauchyRiemannOperator_eq_zero
    (j : U → U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : U → V) (x a v : U)
    (hu : ContDiffAt ℝ 2 u x) (hj : DifferentiableAt ℝ j x) (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (j y) J u y = 0) :
    fderiv ℝ (fderiv ℝ u) x a (j x v) + fderiv ℝ u x (fderiv ℝ j x a v) -
      J (u x) (fderiv ℝ (fderiv ℝ u) x a v) -
      fderiv ℝ J (u x) (fderiv ℝ u x a) (fderiv ℝ u x v) = 0 := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hJu := hJ.comp x (hu.differentiableAt (by norm_num))
  have hh : (fun y ↦ fderiv ℝ u y (j y v)) =ᶠ[𝓝 x]
      (fun y ↦ J (u y) (fderiv ℝ u y v)) := by
    filter_upwards [hhol] with y hy
    exact fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hy v
  have hleft := (hdu.hasFDerivAt.clm_apply
    (hj.hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) v))).fderiv
  have hright := (hJu.hasFDerivAt.clm_apply
    (hdu.hasFDerivAt.clm_apply (hasFDerivAt_const (x := x) v))).fderiv
  have he := congrArg (fun L : U →L[ℝ] V ↦ L a)
    (hleft.symm.trans (hh.fderiv_eq.trans hright))
  simp only [add_apply, comp_apply, flip_apply, zero_add, comp_zero] at he
  rw [fderiv_comp x hJ (hu.differentiableAt (by norm_num))] at he
  simp only [comp_apply, Function.comp_apply] at he
  rw [sub_sub, sub_eq_zero, ← he]
  abel

/-- The ambient linearization on an infinitesimal reparametrization, for a source structure `j`
that varies with the point and is frozen at its value `j x` in the linearization: it is tangent,
`D_u(du · a) = du · (da ∘ j x - j x ∘ da - (dj a))`. The target structure may vary arbitrarily off
the curve. -/
theorem cauchyRiemannLinearization_fderiv_apply_of_varying
    (j : U → U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : U → V) (a : U → U) (x v : U)
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x) (hj : DifferentiableAt ℝ j x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (j y) J u y = 0) :
    cauchyRiemannLinearization (j x) J u (fun y ↦ fderiv ℝ u y (a y)) x v =
      fderiv ℝ u x (fderiv ℝ a x (j x v) - j x (fderiv ℝ a x v) - fderiv ℝ j x (a x) v) := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hu.isSymmSndFDerivAt (by norm_num)
  have he := fderiv_cauchyRiemannOperator_eq_zero j J u x (a x) v hu hj hJ hhol
  have ht : J (u x) (fderiv ℝ u x (fderiv ℝ a x v)) =
      fderiv ℝ u x (j x (fderiv ℝ a x v)) :=
    (fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol.self_of_nhds _).symm
  simp only [cauchyRiemannLinearization_apply, fderiv_clm_apply hdu ha,
    add_apply, comp_apply, flip_apply, map_add, map_sub]
  rw [hs (j x v) (a x), hs v (a x), ht]
  rw [sub_sub, sub_eq_zero] at he
  rw [eq_sub_of_add_eq he]
  abel

/-- The ambient linearization on an infinitesimal reparametrization is tangent:
`D_u(du · a) = du · (da ∘ j - j ∘ da)`. The target structure may vary arbitrarily off the curve. -/
theorem cauchyRiemannLinearization_fderiv_apply
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u : U → V) (a : U → U) (x v : U)
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator j J u y = 0) :
    cauchyRiemannLinearization j J u (fun y ↦ fderiv ℝ u y (a y)) x v =
      fderiv ℝ u x (fderiv ℝ a x (j v) - j (fderiv ℝ a x v)) := by
  simpa only [fderiv_const_apply, zero_apply, sub_zero] using
    cauchyRiemannLinearization_fderiv_apply_of_varying (fun _ ↦ j) J u a x v hu ha
      (differentiableAt_const j) hJ hhol

/-- **Tangent directions have tangent linearization.** Let `u` be `C²` at `x` with injective
derivative there, pseudoholomorphic near `x` for a source structure `j` that varies
differentiably, and let `ξ` be a direction differentiable at `x` that is tangent to `u` near `x`,
`ξ y ∈ range (du y)`. Then the linearization at `x`, with `j` frozen at `j x`, takes values in the
tangent space `range (du x)`. So the normal class of the linearization only depends on the normal
class of the direction near `x`. -/
theorem cauchyRiemannLinearization_apply_mem_range_of_eventually_mem_range
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (j : U → U →L[ℝ] U) (J : V → V →L[ℝ] V) {u ξ : U → V} {x : U} (v : U)
    (hu : ContDiffAt ℝ 2 u x) (hinj : Function.Injective (fderiv ℝ u x))
    (hξ : DifferentiableAt ℝ ξ x) (hj : DifferentiableAt ℝ j x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (j y) J u y = 0)
    (hmem : ∀ᶠ y in 𝓝 x, ξ y ∈ (fderiv ℝ u y).toLinearMap.range) :
    cauchyRiemannLinearization (j x) J u ξ x v ∈ (fderiv ℝ u x).toLinearMap.range := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- A left inverse `Λ` of `du x` makes `Λ ∘ du y` invertible near `x`, and solving
  -- `du y (a y) = ξ y` through it gives a differentiable source field `a`.
  obtain ⟨Λ, hΛ⟩ := (fderiv ℝ u x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let Λ' : V →L[ℝ] U := LinearMap.toContinuousLinearMap Λ
  have hA : DifferentiableAt ℝ (fun y ↦ Λ'.comp (fderiv ℝ u y)) x :=
    (differentiableAt_const Λ').clm_comp hdu
  have hAx : Λ'.comp (fderiv ℝ u x) = 1 := by
    ext w
    exact LinearMap.congr_fun hΛ w
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (Λ'.comp (fderiv ℝ u y)) :=
    hA.continuousAt.eventually
      (Units.isOpen.mem_nhds (by simpa only [Set.mem_ofPred_eq, hAx] using isUnit_one))
  let a : U → U := fun y ↦ Ring.inverse (Λ'.comp (fderiv ℝ u y)) (Λ' (ξ y))
  have ha : DifferentiableAt ℝ a x :=
    (hA.inverse (by rw [hAx]; exact isUnit_one)).clm_apply
      ((differentiableAt_const Λ').clm_apply hξ)
  have hξa : ξ =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y (a y) := by
    filter_upwards [hmem, hunit] with y ⟨b, hb⟩ hy
    rw [ContinuousLinearMap.coe_coe] at hb
    have hab : a y = b := by
      -- Unfold `a` at `y`.
      change Ring.inverse (Λ'.comp (fderiv ℝ u y)) (Λ' (ξ y)) = b
      rw [← hb, ← ContinuousLinearMap.comp_apply Λ', ← mul_apply_eq_comp,
        Ring.inverse_mul_cancel _ hy, one_apply_eq_self]
    rw [hab, hb]
  rw [hξa.cauchyRiemannLinearization_eq,
    cauchyRiemannLinearization_fderiv_apply_of_varying j J u a x v hu ha hj hJ hhol]
  exact LinearMap.mem_range_self _ _

/-- Leibniz rule for the ambient linearization. Its symbol is
`ξ ↦ df(jv) ξ - df(v) J ξ`, with no integrability assumption on `J`. -/
theorem cauchyRiemannLinearization_fun_smul
    (j : U →L[ℝ] U) (J : V → V →L[ℝ] V) (u ξ : U → V) (f : U → ℝ) (x v : U)
    (hf : DifferentiableAt ℝ f x) (hξ : DifferentiableAt ℝ ξ x) :
    cauchyRiemannLinearization j J u (fun y ↦ f y • ξ y) x v =
      f x • cauchyRiemannLinearization j J u ξ x v +
        fderiv ℝ f x (j v) • ξ x - fderiv ℝ f x v • J (u x) (ξ x) := by
  simp only [cauchyRiemannLinearization_apply, fderiv_fun_smul hf hξ, add_apply,
    smul_apply, smulRight_apply, map_add, map_smul, smul_sub]
  abel

/-- The ambient Leibniz remainder is the intrinsic real Cauchy–Riemann symbol.
Only the endomorphisms at the evaluation point must agree with the given structures. -/
theorem cauchyRiemannLinearization_fun_smul_eq_smul_add_cauchyRiemannSymbol
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V}
    (j₀ : AlmostComplexStructure U) (J₀ : AlmostComplexStructure V)
    (u ξ : U → V) (f : U → ℝ) (x : U)
    (hj : j.toLinearMap = j₀.toLinearMap) (hJ₀ : (J (u x)).toLinearMap = J₀.toLinearMap)
    (hf : DifferentiableAt ℝ f x) (hξ : DifferentiableAt ℝ ξ x) :
    (cauchyRiemannLinearization j J u (fun y ↦ f y • ξ y) x).toLinearMap =
      f x • (cauchyRiemannLinearization j J u ξ x).toLinearMap +
        cauchyRiemannSymbol j₀ J₀ (fderiv ℝ f x).toLinearMap (ξ x) := by
  ext v
  have hjv : j v = j₀ v := LinearMap.congr_fun hj v
  have hJξ : J (u x) (ξ x) = J₀ (ξ x) := LinearMap.congr_fun hJ₀ (ξ x)
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    cauchyRiemannSymbol_apply, hjv, hJξ, add_sub_assoc] using
    cauchyRiemannLinearization_fun_smul j J u ξ f x v hf hξ

/-- **Anti-linearity of the linearization.** At a point where the Cauchy–Riemann defect vanishes,
for `j² = -1` and `J² = -1` near `u x`, the linearization satisfies `D ξ (j v) = -J (D ξ v)`.
Its zeroth-order term cancels because each derivative of `J` anticommutes with `J`
(`TauCeti.fderiv_apply_apply_eq_neg_of_eventually_sq`). -/
theorem cauchyRiemannLinearization_comp_eq_neg_comp
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u : U → V} {x : U} (ξ : U → V)
    (hj : ∀ v, j (j v) = -v) (hJsq : ∀ᶠ y in 𝓝 (u x), ∀ w, J y (J y w) = -w)
    (hhol : cauchyRiemannOperator j J u x = 0) :
    (cauchyRiemannLinearization j J u ξ x).comp j =
      -(J (u x)).comp (cauchyRiemannLinearization j J u ξ x) := by
  ext v
  simp only [comp_apply, neg_apply, cauchyRiemannLinearization_apply, hj, map_neg, map_sub,
    fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol,
    fderiv_apply_apply_eq_neg_of_eventually_sq hJsq, hJsq.self_of_nhds]
  abel

/-- **The linearization on `J ξ`.** At a point where the Cauchy–Riemann defect vanishes, the
linearization on the lift `y ↦ J (u y) (ξ y)` is `J (D ξ v)` plus a term of order zero in `ξ`:
with `w = du v` and `J'` the derivative of `J` at `u x`,
`D (J ξ) v = J (D ξ v) + J' (J w) ξ - J' (J ξ) w + J (J' ξ w) - J (J' w ξ)`.
The correction is the coordinate expression of the Nijenhuis tensor `N_J (w, ξ x)`
(`TauCeti.SmoothAlmostComplexStructure.nijenhuis_eq_fderiv`); no `J² = -1` is needed. -/
theorem cauchyRiemannLinearization_clm_apply
    {j : U →L[ℝ] U} {J : V → V →L[ℝ] V} {u : U → V} {x : U} {ξ : U → V}
    (hu : DifferentiableAt ℝ u x) (hξ : DifferentiableAt ℝ ξ x)
    (hJ : DifferentiableAt ℝ J (u x)) (hhol : cauchyRiemannOperator j J u x = 0) (v : U) :
    cauchyRiemannLinearization j J u (fun y ↦ J (u y) (ξ y)) x v =
      J (u x) (cauchyRiemannLinearization j J u ξ x v) +
        (fderiv ℝ J (u x) (J (u x) (fderiv ℝ u x v)) (ξ x) -
          fderiv ℝ J (u x) (J (u x) (ξ x)) (fderiv ℝ u x v) +
          J (u x) (fderiv ℝ J (u x) (ξ x) (fderiv ℝ u x v)) -
          J (u x) (fderiv ℝ J (u x) (fderiv ℝ u x v) (ξ x))) := by
  have hJu : DifferentiableAt ℝ (fun y ↦ J (u y)) x := hJ.comp x hu
  have hd : fderiv ℝ (fun y ↦ J (u y)) x = (fderiv ℝ J (u x)).comp (fderiv ℝ u x) :=
    fderiv_comp x hJ hu
  simp only [cauchyRiemannLinearization_apply, fderiv_clm_apply hJu hξ, hd, add_apply,
    comp_apply, flip_apply, fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol, map_sub,
    map_add]
  abel

end TauCeti
