/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.SchemeAnalytification
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso

/-!
# Continuous metrics on line bundles over the Berkovich analytification

Let `X` be a scheme over `Spec k` for a seminormed commutative ring `k`, and `L` a line bundle on
`X`. A point `y = (x, |·|)` of the analytification `(X / k)^an` is a point `x` of `X` with an
absolute value `|·|_y` on the residue field `κ(x)`. A metric on `L` at `y` is a norm on the line
`L(x) ⊗ ℋ(y)` over the completed residue field `ℋ(y)`, where `L(x) = L_x ⊗ κ(x)` is the fibre,
that is compatible with `|·|_y`. Such a norm
is determined by the norm of one generator of the stalk `L_x` over the local ring `𝒪_{X,x}`, and
conversely any positive value on a generator extends uniquely. So this file records it as a
function `‖·‖_y` on the stalk `L_x` with `‖a • m‖_y = |a(x)|_y · ‖m‖_y` for `a ∈ 𝒪_{X,x}`, positive
on the generators of `L_x`.

A *continuous metric* on `L` (`TauCeti.SchemeAnalytification.LineBundleMetric X L`) is such a
family of norms over all points of `(X / k)^an` for which, for every section `s` of `L` over an
open `U`, the function `y ↦ ‖s(y)‖_y` is continuous on the points over `U`. These are the
metrized line bundles on `X^an` of Yuan–Zhang. For a line bundle with a global frame `e`, the
metric in which `e` has norm one gives `‖f • e‖_y = |f(y)|_y`, the functions that define the
topology of `(X / k)^an`.

## Main definitions and results

* `TauCeti.SchemeAnalytification.LineBundleMetric.norm_pos_iff`: the norm of a germ is positive
  exactly when the germ generates the stalk; it vanishes on the other germs.
* `TauCeti.SchemeAnalytification.LineBundleMetric.continuous_norm_germ_of_forall_exists`:
  continuity can be checked on one local frame around each point.
* `TauCeti.SchemeAnalytification.LineBundleMetric.ofFrame`: a line bundle with a global frame `e`
  carries the metric in which `e` has norm one.
* The continuous functions on `(X / k)^an` act on the metrics on `L`: `g +ᵥ ‖·‖` is the metric
  `e^{-g} ‖·‖`, so `g` is a Green function in the convention `g = -log ‖s‖`. Two metrics on `L`
  differ by a unique continuous function `‖·‖₁ -ᵥ ‖·‖₂ = log (‖·‖₂ / ‖·‖₁)`
  (`TauCeti.SchemeAnalytification.LineBundleMetric.vsub_vadd`,
  `TauCeti.SchemeAnalytification.LineBundleMetric.vadd_vsub`), and as soon as `L` has a
  continuous metric, the metrics on `L` form a torsor under `C((X / k)^an, ℝ)`
  (`TauCeti.SchemeAnalytification.LineBundleMetric.instAddTorsor`). For a global frame `e`,
  `‖·‖ -ᵥ ofFrame e` is the Green function `-log ‖e‖` of the frame
  (`TauCeti.SchemeAnalytification.LineBundleMetric.vsub_ofFrame_apply`). So once the instance
  `Nonempty (LineBundleMetric X L)` is provided by `⟨ofFrame e he⟩`, the equivalence
  `(Equiv.vaddConst (ofFrame e he)).symm`, that is `ρ ↦ ρ -ᵥ ofFrame e he`, identifies the metrics
  on a line bundle with a global frame with the continuous functions on `(X / k)^an`.
* `TauCeti.SchemeAnalytification.LineBundleMetric.ext_of_span_eq_top`: two metrics agreeing on
  one generator of the stalk at every point are equal.
* `TauCeti.SchemeAnalytification.LineBundleMetric.transport`: an isomorphism of line bundles
  carries metrics to metrics, compatibly with the action of continuous functions and with
  differences of metrics.
* `TauCeti.SchemeAnalytification.LineBundleMetric.transport_eq_iff` and
  `TauCeti.SchemeAnalytification.LineBundleMetric.transport_eq_iff_forall_exists`: an isomorphism
  `φ : L ≅ L'` is an isometry from `ρ` to `ρ'` exactly when it preserves the norms of all germs,
  or equivalently of one generator of the stalk at every analytic point.

## References

* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.2.
* X. Yuan, *Arithmetic bigness and a uniform Bogomolov-type result*, §2.1.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite Topology

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

namespace TauCeti.SchemeAnalytification

variable {k : Type u} [SeminormedCommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A continuous metric on a line bundle `L` on `X` over the Berkovich analytification
`(X / k)^an`. At every point `y = (x, |·|)` it is a function `‖·‖_y` on the stalk `L_x` that is
homogeneous for the absolute value `|·|_y` and positive on the generators of `L_x`; this is the
same as a norm on the one-dimensional `ℋ(y)`-line `L(x) ⊗ ℋ(y)` compatible with `|·|_y`. For every
section `s` of `L` over an open `U`, the norm `y ↦ ‖s(y)‖_y` is continuous on the points over
`U`. -/
@[ext]
structure LineBundleMetric (X : Over (Spec (CommRingCat.of k))) (L : InvertibleSheaf X.left) where
  /-- The norm `‖m‖_y` of a germ `m` of `L` at the point of `X` under `y`. -/
  norm : ∀ y : SchemeAnalytification X, L.obj.presheaf.stalk y.point → ℝ
  /-- The norm is homogeneous: `‖a • m‖_y = |a(x)|_y · ‖m‖_y`. -/
  norm_smul : ∀ (y : SchemeAnalytification X) (a : X.left.presheaf.stalk y.point)
    (m : L.obj.presheaf.stalk y.point),
      norm y (a • m) = y.seminorm (X.left.residue y.point a) * norm y m
  /-- A generator of the stalk has positive norm. -/
  norm_pos : ∀ (y : SchemeAnalytification X) (m : L.obj.presheaf.stalk y.point),
    Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤ → 0 < norm y m
  /-- The norm of a section is continuous on the points over its domain. -/
  continuous_norm_germ : ∀ (U : X.left.Opens) (s : Γ(L.obj, U)),
    Continuous fun y : {y : SchemeAnalytification X // y.point ∈ U} ↦
      norm y.val (L.obj.presheaf.germ U y.val.point y.property s)

namespace LineBundleMetric

attribute [simp] norm_smul

variable {L : InvertibleSheaf X.left}

variable (ρ : LineBundleMetric X L) (y : SchemeAnalytification X)

/-- The zero germ has norm zero. -/
@[simp]
theorem norm_zero : ρ.norm y 0 = 0 := by
  simpa using ρ.norm_smul y 0 0

/-- Norms are nonnegative. -/
theorem norm_nonneg (m : L.obj.presheaf.stalk y.point) : 0 ≤ ρ.norm y m := by
  obtain ⟨g, hg⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
  obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hg m
  rw [ρ.norm_smul]
  exact mul_nonneg (apply_nonneg _ _) (ρ.norm_pos y g hg).le

/-- The norm of a germ is positive exactly when the germ generates the stalk. -/
theorem norm_pos_iff {m : L.obj.presheaf.stalk y.point} :
    0 < ρ.norm y m ↔ Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤ := by
  refine ⟨fun h ↦ ?_, ρ.norm_pos y m⟩
  obtain ⟨g, hg⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
  obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hg m
  rw [Scheme.Modules.span_smul_eq_top_iff]
  refine ⟨?_, hg⟩
  by_contra ha
  rw [ρ.norm_smul, (seminorm_residue_eq_zero_iff y a).mpr ha, zero_mul] at h
  exact h.false

/-- The norm of a germ vanishes exactly when the germ does not generate the stalk. -/
theorem norm_eq_zero_iff {m : L.obj.presheaf.stalk y.point} :
    ρ.norm y m = 0 ↔ Submodule.span (X.left.presheaf.stalk y.point) {m} ≠ ⊤ := by
  rw [Ne, ← ρ.norm_pos_iff, not_lt, (ρ.norm_nonneg y m).ge_iff_eq']

/-- The norm of the germ of `f • s` is `|f(x)|_y` times the norm of the germ of `s`. -/
theorem norm_germ_smul {U : X.left.Opens} (hy : y.point ∈ U) (f : Γ(X.left, U))
    (s : Γ(L.obj, U)) :
    ρ.norm y (L.obj.presheaf.germ U y.point hy (f • s)) =
      evalAt U f y hy * ρ.norm y (L.obj.presheaf.germ U y.point hy s) := by
  rw [Scheme.Modules.germ_smul, ρ.norm_smul, evalAt, ← Scheme.germ_residue,
    CommRingCat.comp_apply]

/-- For two generators `m` and `m'` of the stalk, the ratio of the norms of `m` in two metrics is
the ratio of the norms of `m'`. -/
theorem norm_div_norm_eq (ρ' : LineBundleMetric X L) {m m' : L.obj.presheaf.stalk y.point}
    (hm : Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤)
    (hm' : Submodule.span (X.left.presheaf.stalk y.point) {m'} = ⊤) :
    ρ.norm y m / ρ'.norm y m = ρ.norm y m' / ρ'.norm y m' := by
  obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hm' m
  have ha : y.seminorm (X.left.residue y.point a) ≠ 0 :=
    (seminorm_residue_eq_zero_iff y a).not_left.mpr
      ((Scheme.Modules.span_smul_eq_top_iff L.obj y.point).mp hm).1
  rw [ρ.norm_smul, ρ'.norm_smul, mul_div_mul_left _ _ ha]

/-- Two metrics that agree on one generator of the stalk at every point are equal. -/
theorem ext_of_span_eq_top {ρ' : LineBundleMetric X L}
    (h : ∀ y : SchemeAnalytification X, ∃ m : L.obj.presheaf.stalk y.point,
      Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤ ∧ ρ.norm y m = ρ'.norm y m) :
    ρ = ρ' := by
  ext y n
  obtain ⟨m, hm, hρ⟩ := h y
  obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hm n
  rw [ρ.norm_smul, ρ'.norm_smul, hρ]

/-! ### Continuity on local frames -/

/-- Continuity of a homogeneous family of norms can be checked on local frames: if every point
of `X` has an open neighbourhood `V` with a section `e` over `V` whose germ there generates the
stalk and whose norm is continuous on the points over `V`, then the norm of every section is
continuous on the points over its domain. -/
theorem continuous_norm_germ_of_forall_exists
    (norm : ∀ y : SchemeAnalytification X, L.obj.presheaf.stalk y.point → ℝ)
    (norm_smul : ∀ (y : SchemeAnalytification X) (a : X.left.presheaf.stalk y.point)
      (m : L.obj.presheaf.stalk y.point),
        norm y (a • m) = y.seminorm (X.left.residue y.point a) * norm y m)
    (h : ∀ x : X.left, ∃ (V : X.left.Opens) (hx : x ∈ V) (e : Γ(L.obj, V)),
      Submodule.span (X.left.presheaf.stalk x) {L.obj.presheaf.germ V x hx e} = ⊤ ∧
        Continuous fun y : {y : SchemeAnalytification X // y.point ∈ V} ↦
          norm y.val (L.obj.presheaf.germ V y.val.point y.property e))
    (U : X.left.Opens) (s : Γ(L.obj, U)) :
    Continuous fun y : {y : SchemeAnalytification X // y.point ∈ U} ↦
      norm y.val (L.obj.presheaf.germ U y.val.point y.property s) := by
  refine continuous_of_forall_exists_le fun y ↦ ?_
  obtain ⟨V, hx, e, he, hcont⟩ := h y.val.point
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp he
    (L.obj.presheaf.germ U y.val.point y.property s)
  -- Near `y`, the section `s` is a regular multiple `r • e` of the frame.
  obtain ⟨W, hWV, hWU, hyW, r, hr⟩ := Scheme.Modules.exists_smul_map_eq_map_of_smul_germ_eq
    L.obj hx y.property ha
  refine ⟨W, hWU, hyW, ?_⟩
  have key (z : {z : SchemeAnalytification X // z.point ∈ W}) :
      norm z.val (L.obj.presheaf.germ U z.val.point (hWU z.property) s) =
        evalAt W r z.val z.property *
          norm z.val (L.obj.presheaf.germ V z.val.point (hWV z.property) e) := by
    rw [← TopCat.Presheaf.germ_res_apply L.obj.presheaf (homOfLE hWU) z.val.point z.property s,
      ← hr, Scheme.Modules.germ_smul, norm_smul, TopCat.Presheaf.germ_res_apply, evalAt,
      ← Scheme.germ_residue, CommRingCat.comp_apply]
  simp_rw [key]
  have hWV' : Continuous fun z : {z : SchemeAnalytification X // z.point ∈ W} ↦
      (⟨z.val, hWV z.property⟩ : {z : SchemeAnalytification X // z.point ∈ V}) :=
    continuous_subtypeVal.subtype_mk _
  exact (continuous_evalAt W r).mul (hcont.comp hWV')

/-! ### The metric of a global frame -/

section OfFrame

variable (e : Γ(L.obj, ⊤))
  (he : ∀ x : X.left,
    Submodule.span (X.left.presheaf.stalk x) {L.obj.presheaf.germ ⊤ x trivial e} = ⊤)

/-- The coordinate of a germ in the basis given by a global frame. -/
private noncomputable def frameCoord (x : X.left) :
    L.obj.presheaf.stalk x ≃ₗ[X.left.presheaf.stalk x] X.left.presheaf.stalk x :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (L.obj.presheaf.germ ⊤ x trivial e))
    (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L.obj x (he x))).symm

private theorem frameCoord_smul_germ (x : X.left) (m : L.obj.presheaf.stalk x) :
    frameCoord e he x m • L.obj.presheaf.germ ⊤ x trivial e = m := by
  have h := (LinearEquiv.ofBijective _
    (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L.obj x (he x))).apply_symm_apply m
  rwa [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply] at h

private theorem frameCoord_smul (x : X.left) (a : X.left.presheaf.stalk x) :
    frameCoord e he x (a • L.obj.presheaf.germ ⊤ x trivial e) = a :=
  (Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top L.obj x (he x)).1 (by
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, frameCoord_smul_germ])

/-- The metric on a line bundle with a global frame `e` in which `e` has norm one:
`‖a • e‖_y = |a(x)|_y`. -/
noncomputable def ofFrame : LineBundleMetric X L where
  norm y m := y.seminorm (X.left.residue y.point (frameCoord e he y.point m))
  norm_smul y a m := by rw [map_smul, smul_eq_mul, map_mul, map_mul]
  norm_pos y m hm := by
    rw [← frameCoord_smul_germ e he y.point m, Scheme.Modules.span_smul_eq_top_iff] at hm
    exact (apply_nonneg _ _).lt_of_ne' ((seminorm_residue_eq_zero_iff y _).not_left.mpr hm.1)
  continuous_norm_germ := by
    refine continuous_norm_germ_of_forall_exists (X := X) (L := L)
      (fun y m ↦ y.seminorm (X.left.residue y.point (frameCoord e he y.point m)))
      (fun y a m ↦ ?_) (fun x ↦ ⟨⊤, trivial, e, he x, ?_⟩)
    · rw [map_smul, smul_eq_mul, map_mul, map_mul]
    · have h1 (x : X.left) : frameCoord e he x (L.obj.presheaf.germ ⊤ x trivial e) = 1 := by
        simpa using frameCoord_smul e he x 1
      simp only [h1, map_one]
      exact continuous_const

private theorem ofFrame_norm (y : SchemeAnalytification X) (m : L.obj.presheaf.stalk y.point) :
    (ofFrame e he).norm y m = y.seminorm (X.left.residue y.point (frameCoord e he y.point m)) :=
  (rfl)

/-- In the metric of a global frame `e`, the norm of `a • e` is `|a(x)|_y`. -/
theorem ofFrame_norm_smul (y : SchemeAnalytification X) (a : X.left.presheaf.stalk y.point) :
    (ofFrame e he).norm y (a • L.obj.presheaf.germ ⊤ y.point trivial e) =
      y.seminorm (X.left.residue y.point a) := by
  rw [ofFrame_norm, frameCoord_smul]

/-- In the metric of a global frame `e`, the frame has norm one. -/
@[simp]
theorem ofFrame_norm_germ (y : SchemeAnalytification X) :
    (ofFrame e he).norm y (L.obj.presheaf.germ ⊤ y.point trivial e) = 1 := by
  simpa using ofFrame_norm_smul e he y 1

end OfFrame

/-! ### The action of continuous functions -/

/-- A continuous function `g` on the analytification acts on metrics by `‖·‖ ↦ e^{-g} ‖·‖`, so
that `g` is the Green function `-log ‖·‖` of the new metric relative to the old one. -/
noncomputable instance instVAdd : VAdd C(SchemeAnalytification X, ℝ) (LineBundleMetric X L) where
  vadd g ρ :=
    { norm y m := Real.exp (-g y) * ρ.norm y m
      norm_smul y a m := by rw [ρ.norm_smul, mul_left_comm]
      norm_pos y m hm := mul_pos (Real.exp_pos _) (ρ.norm_pos y m hm)
      continuous_norm_germ U s :=
        ((g.continuous.comp continuous_subtypeVal).neg.rexp).mul (ρ.continuous_norm_germ U s) }

/-- The norms of `g +ᵥ ρ` are those of `ρ` multiplied by `e^{-g}`. -/
@[simp]
theorem vadd_norm (g : C(SchemeAnalytification X, ℝ)) (m : L.obj.presheaf.stalk y.point) :
    (g +ᵥ ρ).norm y m = Real.exp (-g y) * ρ.norm y m :=
  (rfl)

noncomputable instance instAddAction :
    AddAction C(SchemeAnalytification X, ℝ) (LineBundleMetric X L) where
  zero_vadd ρ := by ext; simp
  add_vadd g g' ρ := by
    ext y m
    simp only [vadd_norm, FunLike.coe_add, Pi.add_apply, neg_add, Real.exp_add]
    ring

open Scheme.Modules in
/-- Two metrics on the same line bundle differ by the continuous function
`y ↦ log (‖m‖'_y / ‖m‖_y)`, for any generator `m` of the stalk at the point under `y`. -/
noncomputable instance instVSub : VSub C(SchemeAnalytification X, ℝ) (LineBundleMetric X L) where
  vsub ρ ρ' :=
    -- The ratio is computed on the image of `1` under an isomorphism `𝒪_{X,x} ≅ L_x`.
    { toFun y :=
        Real.log
          (ρ'.norm y ((nonempty_linearEquiv_stalk_of_isInvertible L.obj y.point).some 1) /
            ρ.norm y ((nonempty_linearEquiv_stalk_of_isInvertible L.obj y.point).some 1))
      continuous_toFun := by
        refine continuous_iff_continuousAt.mpr fun y ↦ ?_
        obtain ⟨V, t, hx⟩ := Scheme.Modules.exists_mem_trivialization L.obj y.point
        -- Over `V`, the ratio is computed on the germs of the frame of `t`.
        have hgen (z : X.left) (hz : z ∈ V) :=
          Scheme.Modules.span_germ_trivializationGenerator L.obj z t hz
        generalize Scheme.Modules.trivializationGenerator L.obj t = e at hgen
        refine ContinuousOn.continuousAt ?_ ((isOpen_setOf_point_mem V).mem_nhds hx)
        rw [continuousOn_iff_continuous_domRestrict]
        have hpos (ρ'' : LineBundleMetric X L) (z : {z : SchemeAnalytification X // z.point ∈ V}) :
            ρ''.norm z.val (L.obj.presheaf.germ V z.val.point z.property e) ≠ 0 :=
          (ρ''.norm_pos _ _ (hgen _ z.property)).ne'
        refine ((ρ'.continuous_norm_germ V e).div (ρ.continuous_norm_germ V e) (hpos ρ)).log
          (fun z ↦ div_ne_zero (hpos ρ' z) (hpos ρ z)) |>.congr fun z ↦ ?_
        exact congrArg Real.log (ρ'.norm_div_norm_eq z.val ρ (hgen _ z.property)
          ((LinearEquiv.span_singleton_apply_eq_top_iff _).mpr Ideal.span_singleton_one)) }

/-- The difference of two metrics at `y`, computed on any generator `m` of the stalk. -/
theorem vsub_apply (ρ' : LineBundleMetric X L) {m : L.obj.presheaf.stalk y.point}
    (hm : Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤) :
    (ρ -ᵥ ρ') y = Real.log (ρ'.norm y m / ρ.norm y m) :=
  congrArg Real.log (ρ'.norm_div_norm_eq y ρ
    ((LinearEquiv.span_singleton_apply_eq_top_iff _).mpr Ideal.span_singleton_one) hm)

/-- Adding the difference of two metrics to the second one gives back the first. -/
@[simp]
theorem vsub_vadd (ρ' : LineBundleMetric X L) : (ρ -ᵥ ρ') +ᵥ ρ' = ρ := by
  ext y m
  obtain ⟨g, hg⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
  obtain ⟨a, rfl⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp hg m
  have h := ρ.norm_pos y g hg
  have h' := ρ'.norm_pos y g hg
  rw [vadd_norm, ρ.vsub_apply y ρ' hg, ρ.norm_smul, ρ'.norm_smul, Real.exp_neg,
    Real.exp_log (div_pos h' h), inv_div]
  field_simp

/-- The difference of `g +ᵥ ρ` and `ρ` is `g`. -/
@[simp]
theorem vadd_vsub (g : C(SchemeAnalytification X, ℝ)) : (g +ᵥ ρ) -ᵥ ρ = g := by
  ext y
  obtain ⟨m, hm⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
  have h := ρ.norm_pos y m hm
  rw [vsub_apply _ y _ hm, vadd_norm, div_mul_cancel_right₀ h.ne', Real.log_inv, Real.log_exp,
    neg_neg]

/-- As soon as a line bundle has a continuous metric, its continuous metrics form a torsor under
the continuous functions on the analytification. -/
noncomputable instance instAddTorsor [Nonempty (LineBundleMetric X L)] :
    AddTorsor C(SchemeAnalytification X, ℝ) (LineBundleMetric X L) where
  vsub_vadd' := vsub_vadd
  vadd_vsub' g ρ := vadd_vsub ρ g

/-- For a global frame `e`, the difference of a metric and the metric of `e` is the Green function
`-log ‖e‖` of the frame. -/
theorem vsub_ofFrame_apply (e : Γ(L.obj, ⊤))
    (he : ∀ x : X.left,
      Submodule.span (X.left.presheaf.stalk x) {L.obj.presheaf.germ ⊤ x trivial e} = ⊤) :
    (ρ -ᵥ ofFrame e he) y = -Real.log (ρ.norm y (L.obj.presheaf.germ ⊤ y.point trivial e)) := by
  rw [vsub_apply _ y _ (he y.point), ofFrame_norm_germ, one_div, Real.log_inv]

/-! ### Transport along isomorphisms -/

section Transport

variable {L' L'' : InvertibleSheaf X.left}

/-- An isomorphism `φ : L ≅ L'` of line bundles carries a metric on `L` to the metric on `L'` for
which `φ` preserves norms: `‖m‖'_y = ‖φ⁻¹ m‖_y`. -/
noncomputable def transport (φ : L.obj ≅ L'.obj) (ρ : LineBundleMetric X L) :
    LineBundleMetric X L' where
  norm y m := ρ.norm y (Scheme.Modules.Hom.stalkₗ φ.inv y.point m)
  norm_smul y a m := by rw [map_smul, ρ.norm_smul]
  norm_pos y m hm := by
    refine ρ.norm_pos y _ (eq_top_iff.mpr fun n _ ↦ ?_)
    obtain ⟨a, ha⟩ :=
      (Submodule.span_singleton_eq_top_iff _ _).mp hm (Scheme.Modules.Hom.stalkₗ φ.hom y.point n)
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [← map_smul, ha, Scheme.Modules.stalkₗ_inv_stalkₗ_hom]
  continuous_norm_germ U s := by
    simp_rw [Scheme.Modules.Hom.stalkₗ_germ]
    exact ρ.continuous_norm_germ U _

/-- The norm of a germ in the transported metric is the norm of its image under `φ⁻¹`. -/
@[simp]
theorem transport_norm (φ : L.obj ≅ L'.obj) (m : L'.obj.presheaf.stalk y.point) :
    (ρ.transport φ).norm y m = ρ.norm y (Scheme.Modules.Hom.stalkₗ φ.inv y.point m) :=
  (rfl)

/-- The isomorphism `φ` preserves norms between `ρ` and its transport. -/
theorem transport_norm_stalkₗ_hom (φ : L.obj ≅ L'.obj) (m : L.obj.presheaf.stalk y.point) :
    (ρ.transport φ).norm y (Scheme.Modules.Hom.stalkₗ φ.hom y.point m) = ρ.norm y m := by
  rw [transport_norm, Scheme.Modules.stalkₗ_inv_stalkₗ_hom]

/-- `φ` is an isometry from `ρ` to `ρ'`, that is `ρ'` is the transport of `ρ`, exactly when `φ`
preserves the norms of all germs. -/
theorem transport_eq_iff (φ : L.obj ≅ L'.obj) (ρ' : LineBundleMetric X L') :
    ρ.transport φ = ρ' ↔ ∀ (y : SchemeAnalytification X) (m : L.obj.presheaf.stalk y.point),
      ρ'.norm y (Scheme.Modules.Hom.stalkₗ φ.hom y.point m) = ρ.norm y m := by
  refine ⟨fun h y m ↦ h ▸ ρ.transport_norm_stalkₗ_hom y φ m, fun h ↦ ?_⟩
  ext y n
  rw [transport_norm, ← h, Scheme.Modules.stalkₗ_hom_stalkₗ_inv]

/-- **Isometries are detected on local frames.** `φ` is an isometry from `ρ` to `ρ'` exactly when
at every analytic point it preserves the norm of one generator of the stalk. -/
theorem transport_eq_iff_forall_exists (φ : L.obj ≅ L'.obj) (ρ' : LineBundleMetric X L') :
    ρ.transport φ = ρ' ↔ ∀ y : SchemeAnalytification X, ∃ m : L.obj.presheaf.stalk y.point,
      Submodule.span (X.left.presheaf.stalk y.point) {m} = ⊤ ∧
        ρ'.norm y (Scheme.Modules.Hom.stalkₗ φ.hom y.point m) = ρ.norm y m := by
  refine ⟨fun h y ↦ ?_, fun h ↦ ext_of_span_eq_top _ fun y ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
    exact ⟨m, hm, (ρ.transport_eq_iff φ ρ').mp h y m⟩
  · obtain ⟨m, hm, hρ⟩ := h y
    -- The image of a generator has positive norm in the transported metric, so it generates.
    refine ⟨_, ((ρ.transport φ).norm_pos_iff y).mp ?_, by rw [transport_norm_stalkₗ_hom, hρ]⟩
    rw [transport_norm_stalkₗ_hom]
    exact ρ.norm_pos y m hm

/-- Transport along the identity does not change the metric. -/
@[simp]
theorem transport_refl : ρ.transport (Iso.refl L.obj) = ρ := by
  ext y m
  rw [transport_norm, Iso.refl_inv, Scheme.Modules.Hom.stalkₗ_id, LinearMap.id_apply]

/-- Transport along a composite is the composite of the transports. -/
theorem transport_trans (φ : L.obj ≅ L'.obj) (ψ : L'.obj ≅ L''.obj) :
    ρ.transport (φ ≪≫ ψ) = (ρ.transport φ).transport ψ := by
  ext y m
  rw [transport_norm, transport_norm, transport_norm, Iso.trans_inv,
    Scheme.Modules.Hom.stalkₗ_comp, LinearMap.comp_apply]

/-- Transport commutes with the action of continuous functions. -/
@[simp]
theorem transport_vadd (φ : L.obj ≅ L'.obj) (g : C(SchemeAnalytification X, ℝ)) :
    (g +ᵥ ρ).transport φ = g +ᵥ ρ.transport φ :=
  (rfl)

/-- Transport preserves differences of metrics. -/
@[simp]
theorem transport_vsub (φ : L.obj ≅ L'.obj) (ρ' : LineBundleMetric X L) :
    ρ.transport φ -ᵥ ρ'.transport φ = ρ -ᵥ ρ' := by
  ext y
  obtain ⟨m, hm⟩ := Scheme.Modules.exists_span_singleton_eq_top L.obj y.point
  -- The image of a generator has positive norm in the transported metric, so it generates.
  have hm' := ((ρ.transport φ).norm_pos_iff y).mp
    ((ρ.transport_norm_stalkₗ_hom y φ m).symm ▸ ρ.norm_pos y m hm)
  rw [vsub_apply _ y _ hm', vsub_apply _ y _ hm,
    transport_norm_stalkₗ_hom, transport_norm_stalkₗ_hom]

/-- Transport along `φ` is an equivalence between the metrics on `L` and on `L'`, with inverse
the transport along `φ.symm`. -/
noncomputable def transportEquiv (φ : L.obj ≅ L'.obj) :
    LineBundleMetric X L ≃ LineBundleMetric X L' where
  toFun := transport φ
  invFun := transport φ.symm
  left_inv ρ := by rw [← transport_trans, Iso.self_symm_id, transport_refl]
  right_inv ρ := by rw [← transport_trans, Iso.symm_self_id, transport_refl]

@[simp]
theorem transportEquiv_apply (φ : L.obj ≅ L'.obj) : transportEquiv φ ρ = ρ.transport φ :=
  (rfl)

@[simp]
theorem transportEquiv_symm_apply (φ : L.obj ≅ L'.obj) (ρ' : LineBundleMetric X L') :
    (transportEquiv φ).symm ρ' = ρ'.transport φ.symm :=
  (rfl)

end Transport

end LineBundleMetric

end TauCeti.SchemeAnalytification
