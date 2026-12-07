/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Connections and gauge transformations on the trivial principal bundle

On the trivial smooth principal `G`-bundle `Bundle.Trivial B G` over a manifold `B`, with total
space `TauCeti.ManifoldTotalSpace G (Bundle.Trivial B G) ≃ B × G`, every smooth `𝔤`-valued
one-form `a` on `B` determines a unique connection form whose local potential along the unit
section `s₁(b) = (b, 1)` is `a`:

`ω_{(b, g)} = Ad(g⁻¹) (π^* a) + g^* θ`,

where `π` is the base projection, `g` is the fibre coordinate, and `θ` is the left Maurer–Cartan
form of `G` (`TauCeti.PrincipalBundle.trivialConnectionForm`). Conversely, every connection form
`A` on `Bundle.Trivial B G` equals `trivialConnectionForm (s₁^* A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_trivialConnectionForm_mpullback_unitSection`). Because
the bundle is globally trivial, this correspondence needs neither finiteness of dimension nor
partitions of unity.

The curvature `F_ω = dω + ½ [ω ∧ ω]` pulls back along `s₁` to the curvature `F_a = da + ½ [a ∧ a]`
of the potential `a`
(`TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm`).

Every smooth map `O : B → G` defines an element `u(b, g) = g⁻¹ O(b) g` of the gauge group
(`TauCeti.PrincipalBundle.trivialGauge`), whose bundle automorphism is left multiplication
`Φ_u(b, g) = (b, O(b) g)` (`TauCeti.PrincipalBundle.gaugeMap_trivialGauge_homeomorph`). Under the
inverse-pullback left action `ω ↦ (Φ_{u⁻¹})^* ω`, the local potential along `s₁` transforms by

`s₁^* ((Φ_{u⁻¹})^* ω) = Ad(O) a + (O⁻¹)^* θ`

(`TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm`),
which for a matrix group is `Ad(O) a - (dO) O⁻¹`, and its curvature transforms by `Ad(O)`
(`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm`).

## Main definitions

* `TauCeti.PrincipalBundle.unitSection`: the canonical global section `b ↦ (b, 1)` of
  `Bundle.Trivial B G`.
* `TauCeti.PrincipalBundle.trivialFiberCoord`: the fibre projection `(b, g) ↦ g` of
  `Bundle.Trivial B G`.
* `TauCeti.PrincipalBundle.trivialConnectionForm`: the connection form `Ad(g⁻¹) (π^* a) + g^* θ`
  associated to a smooth `𝔤`-valued one-form `a` on `B`.
* `TauCeti.PrincipalBundle.trivialGauge`: the gauge transformation `u(b, g) = g⁻¹ O(b) g`
  determined by a smooth map `O : B → G`.

## Main results

* `TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`: `trivialConnectionForm a` is a
  connection form.
* `TauCeti.PrincipalBundle.mpullback_unitSection_trivialConnectionForm`: its local potential along
  `unitSection` is `a`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_trivialConnectionForm_mpullback_unitSection`: every
  connection form on `Bundle.Trivial B G` is determined by its local potential along `unitSection`.
* `TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm`: the
  curvature of `trivialConnectionForm a` pulls back along `unitSection` to `gaugeCurvature β a`.
* `TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm`:
  the left gauge action of `trivialGauge hO` sends the local potential `a` to `Ad(O) a + (O⁻¹)^* θ`.
* `mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm`:
  the left gauge action of `trivialGauge hO` sends the local curvature `F_a` to `Ad(O) F_a`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1, Proposition 1.4.
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_homeomorph proj_smul)

namespace TauCeti.PrincipalBundle

/-! ### The unit section and fibre coordinate -/

section Basic

variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G]

variable (B G) in
/-- The canonical global section `b ↦ (b, 1)` of the trivial principal bundle
`Bundle.Trivial B G`. -/
def unitSection [One G] (b : B) : ManifoldTotalSpace G (Bundle.Trivial B G) :=
  ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩

/-- Evaluating `unitSection` gives the point `(b, 1)` of the charted total space. -/
theorem unitSection_def [One G] (b : B) :
    unitSection B G b = ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, 1⟩ :=
  (rfl)

/-- The base projection of `unitSection B G b` is `b`. -/
@[simp]
theorem proj_unitSection [One G] (b : B) :
    proj G (Bundle.Trivial B G) (unitSection B G b) = b :=
  proj_homeomorph G b (1 : Bundle.Trivial B G b)

variable (B G) in
/-- The fibre coordinate `(b, g) ↦ g` of the trivial principal bundle `Bundle.Trivial B G`. -/
def trivialFiberCoord (x : ManifoldTotalSpace G (Bundle.Trivial B G)) : G :=
  ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm x).snd

/-- On `(b, g)`, the fibre coordinate returns `g`. -/
@[simp]
theorem trivialFiberCoord_homeomorph (b : B) (g : G) :
    trivialFiberCoord B G (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) = g := by
  rw [trivialFiberCoord, Homeomorph.symm_apply_apply]

/-- Along the unit section, the fibre coordinate is constantly `1`. -/
@[simp]
theorem trivialFiberCoord_unitSection [One G] (b : B) :
    trivialFiberCoord B G (unitSection B G b) = 1 :=
  trivialFiberCoord_homeomorph b 1

/-- The fibre coordinate intertwines the right bundle action with right multiplication in `G`. -/
@[simp]
theorem trivialFiberCoord_op_smul [Group G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    trivialFiberCoord B G (op g • x) = trivialFiberCoord B G x * g := by
  obtain ⟨⟨b, h⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, trivialFiberCoord_homeomorph,
    trivialFiberCoord_homeomorph]
  exact op_smul_eq_mul g h

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG} [ChartedSpace HG G]

/-- Under `ManifoldTotalSpace.diffeomorphProd`, `unitSection B G b` is `(b, 1)`. -/
theorem diffeomorphProd_unitSection [One G] (b : B) :
    ManifoldTotalSpace.diffeomorphProd n B G IB IG (unitSection B G b) = (b, 1) :=
  ManifoldTotalSpace.diffeomorphProd_homeomorph n IB IG ⟨b, 1⟩

/-- The unit section `b ↦ (b, 1)` is `C^n`. -/
theorem contMDiff_unitSection [One G] :
    ContMDiff IB (IB.prod IG) n (unitSection B G) :=
  ((ManifoldTotalSpace.diffeomorphProd n B G IB IG).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G))))).congr fun b ↦ by
      simp [unitSection_def]

/-- The fibre coordinate `(b, g) ↦ g` is `C^n`. -/
theorem contMDiff_trivialFiberCoord :
    ContMDiff (IB.prod IG) IG n (trivialFiberCoord B G) :=
  (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd n B G IB IG).contMDiff).congr
    fun x ↦ by simp [trivialFiberCoord]

end Smooth

end Basic

/-! ### Connection forms on the trivial principal bundle -/

section Connection

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]

/-- The smooth `0`-form `x ↦ Ad(g(x)⁻¹)` on the total space of `Bundle.Trivial B G`. -/
private def trivialAdInvMap :
    C^∞⟮IB.prod IG, ManifoldTotalSpace G (Bundle.Trivial B G); 𝓘(ℝ, EG →L[ℝ] EG), EG →L[ℝ] EG⟯ :=
  ⟨fun x ↦ Lie.adjointContinuousLinearMap (I := IG) (trivialFiberCoord B G x)⁻¹,
    (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).comp
      (contMDiff_trivialFiberCoord (IB := IB) (IG := IG)).inv⟩

variable (IG G) in
/-- **The connection form on the trivial principal bundle** determined by a smooth `𝔤`-valued
one-form `a` on the base: at `(b, g)` it is `Ad(g⁻¹) (π^* a) + g^* θ`, where `θ` is the left
Maurer–Cartan form of `G`. -/
def trivialConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1 :=
  SmoothForm.wedgeWith (ContinuousLinearMap.id ℝ (EG →L[ℝ] EG))
      (SmoothForm.ofFunction (trivialAdInvMap (IB := IB) (IG := IG)))
      (SmoothForm.mpullback (proj G (Bundle.Trivial B G))
        (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG) a) +
    SmoothForm.mpullback (trivialFiberCoord B G) contMDiff_trivialFiberCoord
      (leftMaurerCartanForm IG G)

/-- Pointwise evaluation of `trivialConnectionForm IG G a`: at `x` with fibre coordinate `g`,
`ω_x v - (g^* θ)_x v = Ad(g⁻¹) ((π^* a)_x v)`. -/
theorem trivialConnectionForm_apply_sub (a : SmoothForm IB B EG 1)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (v : TangentSpace (IB.prod IG) x) :
    (trivialConnectionForm IG G a).val x ![v] -
        mpullback (F := EG) (IB.prod IG) IG (trivialFiberCoord B G)
          (leftMaurerCartanForm IG G).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (trivialFiberCoord B G x)⁻¹
        (mpullback (F := EG) (IB.prod IG) IB (proj G (Bundle.Trivial B G)) a.val x ![v]) := by
  rw [trivialConnectionForm, Submodule.coe_add, Pi.add_apply, _root_.add_apply,
    SmoothForm.coe_mpullback, add_sub_cancel_right, SmoothForm.coe_wedgeWith,
    RoughForm.wedgeWith_apply_zero_left, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    ContinuousLinearMap.id_apply, SmoothForm.coe_mpullback]
  -- Reindex the single tangent vector along `0 + 1 = 1` and unfold `trivialAdInvMap`.
  rfl

omit [IsManifold IB ∞ B] in
private theorem mpullback_trivialFiberCoord_leftMaurerCartanForm_op_smul (g : G)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (v : TangentSpace (IB.prod IG) x) :
    mpullback (F := EG) (IB.prod IG) IG (trivialFiberCoord B G)
        (leftMaurerCartanForm IG G).val (op g • x)
        ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹
        (mpullback (F := EG) (IB.prod IG) IG (trivialFiberCoord B G)
          (leftMaurerCartanForm IG G).val x ![v]) := by
  have hd : MDifferentiableAt (IB.prod IG) IG (trivialFiberCoord B G) x :=
    (contMDiff_trivialFiberCoord (n := ∞) (IB := IB) (IG := IG) x).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (IB.prod IG) IG (trivialFiberCoord B G) (op g • x) :=
    (contMDiff_trivialFiberCoord (n := ∞) (IB := IB) (IG := IG) (op g • x)).mdifferentiableAt
      (by simp)
  rw [mpullback_apply_one, mpullback_apply_one,
    mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g hd hd'
      (.of_forall fun y ↦ trivialFiberCoord_op_smul y g),
    trivialFiberCoord_op_smul, leftMaurerCartanForm_apply_mfderiv_mul_right]

variable (IG G) in
/-- `trivialConnectionForm IG G a` is a principal connection form on `Bundle.Trivial B G`. -/
theorem isConnectionForm_trivialConnectionForm (a : SmoothForm IB B EG 1) :
    IsConnectionForm (trivialConnectionForm IG G a) where
  apply_rightFundamentalVectorField x ξ := by
    have hd : MDifferentiableAt (IB.prod IG) IG (trivialFiberCoord B G) x :=
      (contMDiff_trivialFiberCoord (n := ∞) (IB := IB) (IG := IG) x).mdifferentiableAt (by simp)
    have h := trivialConnectionForm_apply_sub (IG := IG) (G := G) a x
      (rightFundamentalVectorField (IB.prod IG) ξ x)
    rw [eq_add_of_sub_eq h, mpullback_apply_one, mpullback_apply_one,
      mfderiv_proj_rightFundamentalVectorField,
      mfderiv_rightFundamentalVectorField_of_apply_op_smul hd (trivialFiberCoord_op_smul x),
      leftMaurerCartanForm_apply_mulInvariantVectorField,
      ContinuousAlternatingMap.map_coord_zero _ (m := ![0]) 0 rfl]
    -- The adjoint operator is read as a linear map of the model space `EG`.
    have key (L : EG →L[ℝ] EG) (X : EG) : L 0 + X = X := by rw [map_zero, zero_add]
    exact key _ ξ
  apply_mfderiv_op_smul g x v := by
    have hsmul : MDifferentiableAt (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x :=
      (contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero
    have h₁ := trivialConnectionForm_apply_sub (IG := IG) (G := G) a (op g • x)
      (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v)
    have h₂ := trivialConnectionForm_apply_sub (IG := IG) (G := G) a x v
    have hpot := mpullback_comp_at (F := EG) hsmul (ManifoldTotalSpace.mdifferentiableAt_proj _)
      a.val
    rw [show proj G (Bundle.Trivial B G) ∘ (fun y ↦ op g • y) = proj G (Bundle.Trivial B G)
      from funext (proj_smul (op g))] at hpot
    have hpot' : mpullback (F := EG) (IB.prod IG) IB (proj G (Bundle.Trivial B G)) a.val
          (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        mpullback (F := EG) (IB.prod IG) IB (proj G (Bundle.Trivial B G)) a.val x ![v] := by
      rw [← mpullback_apply_one (fun y ↦ op g • y), ← hpot]
    -- The adjoint operators are read as linear maps of the model space `EG`.
    have key (L₂ L₃ : EG →L[ℝ] EG) (X X' Y Y' : EG) (hX : X = X') (hY : Y = L₃ Y') :
        (L₃.comp L₂) X + Y = L₃ (L₂ X' + Y') := by
      rw [hX, hY, ContinuousLinearMap.comp_apply, map_add]
    rw [eq_add_of_sub_eq h₁, eq_add_of_sub_eq h₂, trivialFiberCoord_op_smul, mul_inv_rev,
      Lie.adjointContinuousLinearMap_mul]
    exact key _ _ _ _ _ _ hpot'
      (mpullback_trivialFiberCoord_leftMaurerCartanForm_op_smul g x v)

/-- **The local potential of `trivialConnectionForm IG G a` along the unit section is `a`.** -/
@[simp]
theorem mpullback_unitSection_trivialConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (trivialConnectionForm IG G a) = a := by
  refine SmoothBundleForm.ext_eval₁ fun b v ↦ ?_
  have hs : MDifferentiableAt IB (IB.prod IG) (unitSection B G) b :=
    (contMDiff_unitSection (n := ∞) (IB := IB) (IG := IG) b).mdifferentiableAt (by simp)
  have hproj : mfderiv (IB.prod IG) IB (proj G (Bundle.Trivial B G)) (unitSection B G b)
      (mfderiv IB (IB.prod IG) (unitSection B G) b v) = v := by
    have hc := mfderiv_comp (I := IB) (I' := IB.prod IG) (I'' := IB) b
      (ManifoldTotalSpace.mdifferentiableAt_proj (unitSection B G b)) hs
    rw [show proj G (Bundle.Trivial B G) ∘ unitSection B G = id from funext proj_unitSection,
      mfderiv_id] at hc
    exact congrArg (fun L ↦ L v) hc.symm
  have hcoord : mfderiv (IB.prod IG) IG (trivialFiberCoord B G) (unitSection B G b)
      (mfderiv IB (IB.prod IG) (unitSection B G) b v) = 0 := by
    have hc := mfderiv_comp (I := IB) (I' := IB.prod IG) (I'' := IG) b
      ((contMDiff_trivialFiberCoord (n := ∞) (IB := IB) (IG := IG)
        (unitSection B G b)).mdifferentiableAt (by simp)) hs
    rw [show trivialFiberCoord B G ∘ unitSection B G = fun _ ↦ (1 : G)
      from funext trivialFiberCoord_unitSection, mfderiv_const] at hc
    exact congrArg (fun L ↦ L v) hc.symm
  have hsub := trivialConnectionForm_apply_sub (IG := IG) (G := G) a (unitSection B G b)
    (mfderiv IB (IB.prod IG) (unitSection B G) b v)
  rw [SmoothForm.mpullback_apply_one, eq_add_of_sub_eq hsub, mpullback_apply_one,
    mpullback_apply_one, hproj, hcoord, proj_unitSection, trivialFiberCoord_unitSection, inv_one,
    ContinuousAlternatingMap.map_coord_zero _ (m := ![0]) 0 rfl, Lie.adjointContinuousLinearMap_one]
  -- `ContinuousLinearMap.id ℝ (GroupLieAlgebra IG G)` acts as the identity on `EG`.
  have key (X : EG) : (ContinuousLinearMap.id ℝ EG) X + 0 = X := by simp
  exact key _

/-- **Every connection form on `Bundle.Trivial B G` is determined by its local potential along the
unit section**: `A = trivialConnectionForm IG G (s₁^* A)`. -/
theorem IsConnectionForm.eq_trivialConnectionForm_mpullback_unitSection
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1}
    (hA : IsConnectionForm A) :
    A = trivialConnectionForm IG G
      (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG)) A) := by
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  have h := hA.apply_eq_of_mpullback_apply_eq
    (isConnectionForm_trivialConnectionForm IG G
      (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG)) A))
    (s := unitSection B G) (b := proj G (Bundle.Trivial B G) x)
    ((contMDiff_unitSection (n := ∞) (IB := IB) (IG := IG) _).mdifferentiableAt (by simp))
    (.of_forall fun y ↦ proj_unitSection y)
    (fun v ↦ by
      have hm := congrArg (fun φ ↦ φ.val (proj G (Bundle.Trivial B G) x) ![v])
        (mpullback_unitSection_trivialConnectionForm (IB := IB) (IG := IG) (G := G)
          (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG)) A))
      simpa only [SmoothForm.coe_mpullback] using hm.symm)
    rfl
  exact congrArg (fun φ ↦ φ ![w]) h

/-- **Uniqueness of `trivialConnectionForm`**: a connection form on `Bundle.Trivial B G` whose
local potential along `unitSection` is `a` equals `trivialConnectionForm IG G a`. -/
theorem IsConnectionForm.eq_trivialConnectionForm_of_mpullback_unitSection_eq
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1}
    (hA : IsConnectionForm A) {a : SmoothForm IB B EG 1}
    (ha : SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG)) A =
      a) :
    A = trivialConnectionForm IG G a :=
  ha ▸ hA.eq_trivialConnectionForm_mpullback_unitSection

/-- **Curvature along the unit section**: the curvature `F_ω = dω + ½ [ω ∧ ω]` of
`trivialConnectionForm IG G a` pulls back along `unitSection` to the curvature
`F_a = da + ½ [a ∧ a]` of the potential `a`. -/
@[simp]
theorem mpullback_unitSection_gaugeCurvature_trivialConnectionForm (β : EG →L[ℝ] EG →L[ℝ] EG)
    (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (gaugeCurvature β (trivialConnectionForm IG G a)) = gaugeCurvature β a := by
  rw [mpullback_gaugeCurvature, mpullback_unitSection_trivialConnectionForm]

end Connection

/-! ### Gauge transformations on the trivial principal bundle -/

section Gauge

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [LieGroup IG ∞ G]

/-- **The gauge transformation on `Bundle.Trivial B G` determined by a smooth map `O : B → G`**:
the equivariant map `u(b, g) = g⁻¹ O(b) g`, whose bundle automorphism is left multiplication
`(b, g) ↦ (b, O(b) g)`. -/
def trivialGauge {O : B → G} (hO : ContMDiff IB IG ∞ O) :
    gaugeGroup G (Bundle.Trivial B G) IB IG where
  val x := (trivialFiberCoord B G x)⁻¹ * O (proj G (Bundle.Trivial B G) x) *
    trivialFiberCoord B G x
  property := mem_gaugeGroup_iff.mpr <| by
    refine ⟨((contMDiff_trivialFiberCoord.inv.mul
      (hO.comp (ManifoldTotalSpace.contMDiff_proj ∞ G (Bundle.Trivial B G) IB IG))).mul
        contMDiff_trivialFiberCoord), fun g x ↦ ?_⟩
    simp only [trivialFiberCoord_op_smul, proj_smul]
    group

/-- Evaluating `trivialGauge hO` at `(b, g)` gives `g⁻¹ * O b * g`. -/
@[simp]
theorem trivialGauge_apply_homeomorph {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) (g : G) :
    (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) =
      g⁻¹ * O b * g := by
  simp [trivialGauge]

/-- Along the unit section, `trivialGauge hO` evaluates to `O`. -/
@[simp]
theorem trivialGauge_apply_unitSection {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) :
    (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (unitSection B G b) = O b := by
  simp [unitSection_def]

/-- The bundle automorphism `Φ_u` of `trivialGauge hO` acts on `(b, g)` by left multiplication
`(b, O b * g)`. -/
theorem gaugeMap_trivialGauge_homeomorph {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) (g : G) :
    gaugeMap (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, g⟩) =
      ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, O b * g⟩ := by
  rw [gaugeMap_apply, trivialGauge_apply_homeomorph, ManifoldTotalSpace.smul_homeomorph]
  congr 1
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  exact (op_smul_eq_mul _ g).trans (by group)

/-- The bundle automorphism `Φ_u` of `trivialGauge hO` sends `unitSection B G b` to
`unitSection B G b · O b`. -/
theorem gaugeMap_trivialGauge_unitSection {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B) :
    gaugeMap (trivialGauge (IB := IB) (IG := IG) hO :
        ManifoldTotalSpace G (Bundle.Trivial B G) → G)
      (unitSection B G b) = op (O b) • unitSection B G b := by
  rw [gaugeMap_apply, trivialGauge_apply_unitSection]

/-- The constant map `1` gives the identity gauge transformation. -/
@[simp]
theorem trivialGauge_one :
    trivialGauge (B := B) (IB := IB) (IG := IG) (contMDiff_const (c := (1 : G))) = 1 := by
  ext x
  simp [trivialGauge]

/-- Pointwise multiplication of maps `B → G` corresponds to multiplication in the gauge group. -/
@[simp]
theorem trivialGauge_mul {O O' : B → G} (hO : ContMDiff IB IG ∞ O) (hO' : ContMDiff IB IG ∞ O') :
    trivialGauge (IB := IB) (IG := IG) (hO.mul hO') =
      trivialGauge (IB := IB) (IG := IG) hO * trivialGauge (IB := IB) (IG := IG) hO' := by
  ext x
  simp only [trivialGauge, Subgroup.coe_mul, Pi.mul_apply]
  group

/-- Pointwise inversion of a map `B → G` corresponds to inversion in the gauge group. -/
@[simp]
theorem trivialGauge_inv {O : B → G} (hO : ContMDiff IB IG ∞ O) :
    trivialGauge (IB := IB) (IG := IG) hO.inv = (trivialGauge (IB := IB) (IG := IG) hO)⁻¹ := by
  ext x
  simp only [trivialGauge, Subgroup.coe_inv, Pi.inv_apply]
  group

variable [IsManifold IB ∞ B]

/-- **Left gauge action on local potentials**: pulling back `trivialConnectionForm a` along the
inverse gauge automorphism `Φ_{u⁻¹}` (where `u = trivialGauge hO`) and restricting to the unit
section yields `Ad(O) a + (O⁻¹)^* θ`. -/
theorem mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm
    (a : SmoothForm IB B EG 1) {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B)
    (v : TangentSpace IB b) :
    (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (SmoothForm.mpullback
        (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property))
        (trivialConnectionForm IG G a))).val b ![v] -
      (SmoothForm.mpullback (fun y ↦ (O y)⁻¹) hO.inv (leftMaurerCartanForm IG G)).val b ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (O b) (a.val b ![v]) := by
  have hcomp : gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val ∘ unitSection B G =
      fun y ↦ op (O y)⁻¹ • unitSection B G y := by
    funext y
    rw [comp_apply, ← trivialGauge_inv hO, gaugeMap_trivialGauge_unitSection]
  have hf : ContMDiff IB (IB.prod IG) ∞
      (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val ∘ unitSection B G) :=
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
      (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property)).comp
      (contMDiff_unitSection (IB := IB) (IG := IG))
  have h :=
    (isConnectionForm_trivialConnectionForm IG G a).mpullback_op_smul_apply_sub_mpullback_apply
      (s := unitSection B G) (g := fun y ↦ (O y)⁻¹)
      ((contMDiff_unitSection (n := ∞) (IB := IB) (IG := IG) b).mdifferentiableAt (by simp))
      ((hO.inv b).mdifferentiableAt (by simp)) v
  have ha : mpullback (F := EG) IB (IB.prod IG) (unitSection B G)
      (trivialConnectionForm IG G a).val b ![v] = a.val b ![v] := by
    have hm := congrArg (fun φ ↦ φ.val b ![v])
      (mpullback_unitSection_trivialConnectionForm (IB := IB) (IG := IG) (G := G) a)
    simpa only [SmoothForm.coe_mpullback] using hm
  rw [inv_inv, ha] at h
  rw [SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr hf (hcomp ▸ hf) hcomp,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact h

/-- **Left gauge action on local curvature**: the curvature of
`(Φ_{u⁻¹})^* (trivialConnectionForm a)` pulled back along `unitSection` is `Ad(O) F_a`. -/
theorem mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm
    [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ ξ η : GroupLieAlgebra IG G, β ξ η = ⁅ξ, η⁆)
    (a : SmoothForm IB B EG 1) {O : B → G} (hO : ContMDiff IB IG ∞ O) (b : B)
    (v w : TangentSpace IB b) :
    (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (gaugeCurvature β (SmoothForm.mpullback
        (gaugeMap ((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property))
        (trivialConnectionForm IG G a)))).val b ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) (O b) ((gaugeCurvature β a).val b ![v, w]) := by
  have hcurv :=
    (isConnectionForm_trivialConnectionForm IG G a).gaugeCurvature_mpullback_gaugeMap_apply
      hβ (contMDiff_of_mem_gaugeGroup (trivialGauge (IB := IB) (IG := IG) hO)⁻¹.property)
      (unitSection B G b)
      (mfderiv IB (IB.prod IG) (unitSection B G) b v)
      (mfderiv IB (IB.prod IG) (unitSection B G) b w)
  have hF : (gaugeCurvature β (trivialConnectionForm IG G a)).val (unitSection B G b)
        ![mfderiv IB (IB.prod IG) (unitSection B G) b v,
          mfderiv IB (IB.prod IG) (unitSection B G) b w] =
      (gaugeCurvature β a).val b ![v, w] := by
    have hm := congrArg (fun φ ↦ φ.val b ![v, w])
      (mpullback_unitSection_gaugeCurvature_trivialConnectionForm (IB := IB) (IG := IG) (G := G)
        β a)
    simpa only [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair] using hm
  have hu : (((trivialGauge (IB := IB) (IG := IG) hO)⁻¹).val (unitSection B G b))⁻¹ = O b := by
    rw [← trivialGauge_inv hO, trivialGauge_apply_unitSection, inv_inv]
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply_pair, hcurv, hu]
  -- `Ad(O b)` acts on the fibre `Trivial B EG b` identified with `GroupLieAlgebra IG G`.
  exact congrArg (Lie.adjointContinuousLinearMap (I := IG) (O b)) hF

end Gauge

end TauCeti.PrincipalBundle
