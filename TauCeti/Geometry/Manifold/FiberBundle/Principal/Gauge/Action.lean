/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer

/-!
# The gauge group as a group acting on forms and on connections

Let `P → B` be a smooth principal `G`-bundle, with gauge group `𝒢`
(`TauCeti.PrincipalBundle.gaugeGroup`) acting on the total space by `Φ_u(x) = x · u(x)`. Pullback
along `Φ_u` is a right action of `𝒢` on the forms on the total space
(`TauCeti.PrincipalBundle.mpullback_gaugeMap_mul`). This file bundles the corresponding left
action

`u • φ = (Φ_{u⁻¹})^* φ`

as a `DistribMulAction` of `𝒢` on the smooth forms of every degree and coefficient space
(`TauCeti.PrincipalBundle.gaugeGroup_smul_def`), commuting with real scalars. On a connection form
it is the left gauge action `u • A = Ad(u) A + (u⁻¹)^* θ`, for a matrix group
`u A u⁻¹ - (du) u⁻¹`. So gauge orbits, stabilizers and orbit spaces of forms are Mathlib's
`MulAction.orbit`, `MulAction.stabilizer` and `MulAction.orbitRel.Quotient`. The stabilizer of a
form for this action is the stabilizer `TauCeti.PrincipalBundle.gaugeStabilizer` defined through
pullback (`TauCeti.PrincipalBundle.stabilizer_eq_gaugeStabilizer`).

The connection forms are invariant (`TauCeti.PrincipalBundle.connectionForms`), and the curvature
transforms by the adjoint action, `F_{u • A} = Ad(u) F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_smul_apply`). Hence the flat connection
forms, the connection forms with `F_A = 0`, are invariant as well
(`TauCeti.PrincipalBundle.flatConnectionForms`). More generally the connection forms with `F_A = ζ`
are invariant if the two-form `ζ` is fixed by the gauge group
(`TauCeti.PrincipalBundle.curvatureLevel`), and their orbit space is the moduli space of connections
with curvature `ζ` (`TauCeti.PrincipalBundle.curvatureModuli`). The moduli spaces of flat
connections, based and unbased, are constructed in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli`.

## Main definitions

* `TauCeti.PrincipalBundle.instDistribMulActionGaugeGroupSmoothForm`: the gauge group acts on the
  forms on the total space by `u • φ = (Φ_{u⁻¹})^* φ`
  (`TauCeti.PrincipalBundle.gaugeGroup_smul_def`).
* `TauCeti.PrincipalBundle.connectionForms`: the connection forms, as a sub-action.
* `TauCeti.PrincipalBundle.curvatureLevel`: the connection forms with a prescribed gauge-invariant
  curvature, as a sub-action.
* `TauCeti.PrincipalBundle.curvatureModuli`: the connection forms with a prescribed gauge-invariant
  curvature modulo the gauge group.
* `TauCeti.PrincipalBundle.flatConnectionForms`: the flat connection forms, as a sub-action.

## Main results

* `TauCeti.PrincipalBundle.inv_smul_eq_mpullback`: `u⁻¹ • φ = Φ_u^* φ`.
* `TauCeti.PrincipalBundle.stabilizer_eq_gaugeStabilizer`: the stabilizer of a form for this action
  is its stabilizer under pullback.
* `TauCeti.PrincipalBundle.gaugeCurvature_smul`: `F_{u • A} = u • F_A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_smul_apply`: `F_{u • A} = Ad(u) F_A`.
* `TauCeti.PrincipalBundle.gaugeCurvature_smul_eq_zero_iff`: flatness is gauge invariant.
* `TauCeti.PrincipalBundle.mpullback_mem_flatConnectionForms`: the pullback of a flat connection
  form along a smooth equivariant map of principal bundles is a flat connection form.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 2 (the gauge group acting on the space of
  connections).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19) (gauge transformations and their action on connections and curvature).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [TopologicalSpace (TotalSpace G P)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The action on forms -/

/-- **The gauge group acts on the forms on the total space** by `u • φ = (Φ_{u⁻¹})^* φ`, the
pullback along the inverse gauge transformation `x ↦ x · u(x)⁻¹`. This turns the right action by
pullback into a left action, by linear maps. On a connection form it is the left gauge action
`u • A = Ad(u) A + (u⁻¹)^* θ`. -/
instance instDistribMulActionGaugeGroupSmoothForm :
    DistribMulAction (gaugeGroup G P IB IG)
      (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) where
  smul u φ := SmoothForm.mpullback
    (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) φ
  one_smul φ := by
    refine (SmoothForm.mpullback_congr _ _ ?_ φ).trans (mpullback_gaugeMap_one φ)
    rw [inv_one]
  mul_smul u v φ := by
    refine (SmoothForm.mpullback_congr _ _ ?_ φ).trans (mpullback_gaugeMap_mul (v⁻¹).property
      (contMDiff_of_mem_gaugeGroup (u⁻¹).property) φ)
    rw [mul_inv_rev, Subgroup.coe_mul]
  smul_zero _ := map_zero _
  smul_add _ := map_add _

/-- The action of a gauge function on a form is the pullback along the inverse gauge
transformation. -/
theorem gaugeGroup_smul_def (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    u • φ = SmoothForm.mpullback
      (gaugeMap ((u⁻¹ : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u⁻¹.property)) φ :=
  (rfl)

/-- The inverse of a gauge function acts by pullback along its gauge transformation:
`u⁻¹ • φ = Φ_u^* φ`. -/
theorem inv_smul_eq_mpullback (u : gaugeGroup G P IB IG)
    (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    u⁻¹ • φ = SmoothForm.mpullback (gaugeMap (u : ManifoldTotalSpace G P → G))
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ := by
  rw [gaugeGroup_smul_def]
  exact SmoothForm.mpullback_congr _ _ (by rw [inv_inv]) φ

/-- The gauge action on forms commutes with real scalars: each gauge function acts linearly. -/
instance instSMulCommClassGaugeGroupSmoothForm :
    SMulCommClass (gaugeGroup G P IB IG) ℝ
      (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) where
  smul_comm u c φ := by
    rw [gaugeGroup_smul_def, gaugeGroup_smul_def, map_smul]

/-- **The stabilizer of a form for the gauge action** is its stabilizer
`TauCeti.PrincipalBundle.gaugeStabilizer` for pullback: `u • φ = φ` exactly when `Φ_u^* φ = φ`. -/
theorem stabilizer_eq_gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    MulAction.stabilizer (gaugeGroup G P IB IG) φ = gaugeStabilizer φ := by
  ext u
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff, inv_smul_eq_mpullback, mem_gaugeStabilizer_iff]

/-- **The curvature is equivariant for the gauge action**: `F_{u • A} = u • F_A`. -/
@[simp]
theorem gaugeCurvature_smul (β : EG →L[ℝ] EG →L[ℝ] EG) (u : gaugeGroup G P IB IG)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    gaugeCurvature β (u • A) = u • gaugeCurvature β A := by
  rw [gaugeGroup_smul_def, gaugeGroup_smul_def, mpullback_gaugeCurvature]

/-- **Flatness is gauge invariant**: `F_{u • A} = 0` exactly when `F_A = 0`. -/
theorem gaugeCurvature_smul_eq_zero_iff (β : EG →L[ℝ] EG →L[ℝ] EG) (u : gaugeGroup G P IB IG)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    gaugeCurvature β (u • A) = 0 ↔ gaugeCurvature β A = 0 := by
  rw [gaugeCurvature_smul, smul_eq_zero_iff_eq]

/-! ### Connection forms -/

variable (G P IB IG) in
/-- The **connection forms** on the total space, as a sub-action of the gauge action on
`𝔤`-valued `1`-forms: the gauge transform of a connection form is a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap`). -/
def connectionForms :
    SubMulAction (gaugeGroup G P IB IG) (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    where
  carrier := {A | IsConnectionForm A}
  smul_mem' u _ hA := IsConnectionForm.mpullback_gaugeMap hA (u⁻¹).property

@[simp]
theorem mem_connectionForms_iff {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    A ∈ connectionForms G P IB IG ↔ IsConnectionForm A :=
  Iff.rfl

variable (G P IB IG) in
/-- The **connection forms with curvature `ζ`** on the total space, the connection forms `A` with
`gaugeCurvature β A = dA + ½ [A ∧ A] = ζ`, where `[A ∧ A]` is formed with the bilinear map `β`, for
a two-form `ζ` fixed by the gauge group, as a sub-action of the gauge action on `𝔤`-valued
`1`-forms. When `β` is the Lie bracket of `𝔤`, `gaugeCurvature β A` is the curvature of `A`. Then,
for a connected group, the tensorial two-forms fixed by the gauge group are those with values in the
centre of `𝔤`
(`TauCeti.PrincipalBundle.forall_gaugePullback_eq_self_iff_forall_apply_mem_center`), so these are
the connections with a prescribed central curvature. -/
def curvatureLevel (β : EG →L[ℝ] EG →L[ℝ] EG)
    {ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P IB IG, u • ζ = ζ) :
    SubMulAction (gaugeGroup G P IB IG) (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    where
  carrier := {A | IsConnectionForm A ∧ gaugeCurvature β A = ζ}
  smul_mem' u A hA := ⟨(connectionForms G P IB IG).smul_mem u hA.1, by
    rw [gaugeCurvature_smul, hA.2, hζ]⟩

/-- `A` belongs to the level of `ζ` if and only if it is a connection form with curvature `ζ`. -/
@[simp]
theorem mem_curvatureLevel_iff {β : EG →L[ℝ] EG →L[ℝ] EG}
    {ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P IB IG, u • ζ = ζ)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    A ∈ curvatureLevel G P IB IG β hζ ↔ IsConnectionForm A ∧ gaugeCurvature β A = ζ :=
  Iff.rfl

variable (G P IB IG) in
/-- The **moduli space of connections with curvature `ζ`** on `P`, for a two-form `ζ` fixed by the
gauge group: the connection forms `A` with `gaugeCurvature β A = ζ` modulo the gauge group, where
the quadratic term of `gaugeCurvature β A` is formed with the bilinear map `β`. When `β` is the Lie
bracket of `𝔤`, this is the curvature of `A`, and over a surface `ζ` can be the harmonic
representative of the central curvature class of `P`. -/
abbrev curvatureModuli (β : EG →L[ℝ] EG →L[ℝ] EG)
    {ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P IB IG, u • ζ = ζ) :=
  MulAction.orbitRel.Quotient (gaugeGroup G P IB IG) (curvatureLevel G P IB IG β hζ)

namespace IsConnectionForm

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The curvature of a gauge transform**: `F_{u • A} = Ad(u) F_A`, pointwise. -/
theorem gaugeCurvature_smul_apply (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (u : gaugeGroup G P IB IG) (x : ManifoldTotalSpace G P)
    (v w : TangentSpace (IB.prod IG) x) :
    (gaugeCurvature β (u • A)).val x ![v, w] =
      Lie.adjointContinuousLinearMap (I := IG) ((u : ManifoldTotalSpace G P → G) x)
        ((gaugeCurvature β A).val x ![v, w]) := by
  rw [gaugeGroup_smul_def, hA.gaugeCurvature_mpullback_gaugeMap_apply hβ
    (contMDiff_of_mem_gaugeGroup u⁻¹.property), Subgroup.coe_inv, Pi.inv_apply, inv_inv]

/-- A gauge transform of a flat connection form is flat. -/
theorem gaugeCurvature_smul_eq_zero (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0) (u : gaugeGroup G P IB IG) :
    gaugeCurvature β (u • A) = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
    hA.gaugeCurvature_smul_apply hβ u, hF]
  exact map_zero _

end IsConnectionForm

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

variable (G P IB IG) in
/-- The **flat connection forms** on the total space, the connection forms `A` with `F_A = 0`, as
a sub-action of the gauge action on `𝔤`-valued `1`-forms. Here `β` is the bracket of `𝔤`, through
which the curvature `F_A = dA + ½ [A ∧ A]` is defined. -/
def flatConnectionForms (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    SubMulAction (gaugeGroup G P IB IG) (SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    where
  carrier := {A | IsConnectionForm A ∧ gaugeCurvature β A = 0}
  smul_mem' u _ hA := ⟨(connectionForms G P IB IG).smul_mem u hA.1,
    hA.1.gaugeCurvature_smul_eq_zero hβ hA.2 u⟩

@[simp]
theorem mem_flatConnectionForms_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} :
    A ∈ flatConnectionForms G P IB IG hβ ↔ IsConnectionForm A ∧ gaugeCurvature β A = 0 :=
  Iff.rfl

/-- The connection forms with curvature `0` are the flat connection forms. -/
theorem curvatureLevel_eq_flatConnectionForms (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2}
    (hζ : ∀ u : gaugeGroup G P IB IG, u • ζ = ζ) (h0 : ζ = 0) :
    curvatureLevel G P IB IG β hζ = flatConnectionForms G P IB IG hβ := by
  subst h0
  exact SetLike.ext fun A ↦ by rw [mem_curvatureLevel_iff, mem_flatConnectionForms_iff]

/-- **Pulling back a flat connection form along an equivariant map.** For a smooth map `f` from the
total space of `P` to that of a principal `G`-bundle `Q` over a manifold `B'`, with
`f (x · g) = f x · g`, the pullback `f^* A'` of a flat connection form `A'` on `Q` is a flat
connection form on `P`. -/
theorem mpullback_mem_flatConnectionForms (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {B' : Type*} [TopologicalSpace B'] {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} [ChartedSpace HB' B']
    [IsManifold IB' ∞ B'] {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] [ContMDiffFiberBundle ∞ G Q IB' IG]
    {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q} (hA' : IsConnectionForm A')
    (hF : gaugeCurvature β A' = 0) (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x) :
    SmoothForm.mpullback f hf A' ∈ flatConnectionForms G P IB IG hβ :=
  ⟨hA'.mpullback hf hfg, gaugeCurvature_mpullback_eq_zero hf hF⟩

/-- Flat connection forms are connection forms. -/
theorem flatConnectionForms_le_connectionForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    flatConnectionForms G P IB IG hβ ≤ connectionForms G P IB IG :=
  fun _ hA ↦ hA.1

end TauCeti.PrincipalBundle
