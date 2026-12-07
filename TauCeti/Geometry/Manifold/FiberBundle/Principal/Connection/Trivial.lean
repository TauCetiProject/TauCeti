/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Trivial

/-!
# Connection forms on the trivial principal bundle

On the trivial smooth principal `G`-bundle `Bundle.Trivial B G` over a manifold `B`, the relative
fibre coordinate `TauCeti.PrincipalBundle.relCoord` of the constant unit section `b ↦ (b, 1)`
equals `TauCeti.PrincipalBundle.trivialFiberCoord` via `TauCeti.PrincipalBundle.division_trivial`.
Specializing `TauCeti.PrincipalBundle.sectionConnectionForm` from `Principal.LocalPotential` to
this global section assigns to every smooth `𝔤`-valued one-form `a` on `B` a canonical connection
form (`TauCeti.PrincipalBundle.trivialConnectionForm`):

`ω_{(b, g)} = Ad(g⁻¹) (π^* a) + g^* θ`,

where `π` is the base projection, `g` is `trivialFiberCoord`, and `θ` is the left Maurer–Cartan
form of `G`. Connectionhood (`isConnectionForm_trivialConnectionForm`) and unit-section recovery
(`mpullback_unitSection_trivialConnectionForm`) follow immediately from
`TauCeti.PrincipalBundle.isConnectionForm_sectionConnectionForm` and
`TauCeti.PrincipalBundle.mpullback_sectionConnectionForm`.

Conversely, by `TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_of_mpullback_apply_eq`, every
connection form `A` on `Bundle.Trivial B G` equals `trivialConnectionForm (s₁^* A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_trivialConnectionForm_mpullback_unitSection`).
Because the bundle is globally trivial, this correspondence needs neither finiteness of dimension
nor partitions of unity.

By naturality of `gaugeCurvature` under pullback (`TauCeti.mpullback_gaugeCurvature`), for any
continuous bilinear map `β : EG →L[ℝ] EG →L[ℝ] EG`, pulling
`gaugeCurvature β (trivialConnectionForm a)` back along `unitSection` yields `gaugeCurvature β a`
(`TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm`). When `β` is
the Lie bracket of `𝔤`, this says the principal curvature `F_ω = dω + ½ [ω ∧ ω]` pulls back along
the unit section to the local curvature `F_a = da + ½ [a ∧ a]`.

## Main definitions

* `TauCeti.PrincipalBundle.trivialConnectionForm`: the connection form `Ad(g⁻¹) (π^* a) + g^* θ`
  associated to a smooth `𝔤`-valued one-form `a` on `B`.

## Main results

* `TauCeti.PrincipalBundle.trivialConnectionForm_apply`: pointwise evaluation
  `ω_x v = Ad(g⁻¹) ((π^* a)_x v) + (g^* θ)_x v`.
* `TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`: `trivialConnectionForm a` is a
  connection form.
* `TauCeti.PrincipalBundle.mpullback_unitSection_trivialConnectionForm`: its local potential along
  `unitSection` is `a`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_trivialConnectionForm_mpullback_unitSection`: every
  connection form on `Bundle.Trivial B G` is determined by its local potential along `unitSection`
  (specializing `IsConnectionForm.apply_eq_of_mpullback_apply_eq`).
* `TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm`: for any
  continuous bilinear map `β`, pulling `gaugeCurvature β (trivialConnectionForm a)` back along
  `unitSection` gives `gaugeCurvature β a` (specializing `TauCeti.mpullback_gaugeCurvature`).

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1, Proposition 1.4.
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_homeomorph)

namespace TauCeti.PrincipalBundle

section Connection

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]

/-- The relative fibre coordinate of the constant unit section on `Bundle.Trivial B G` is
`trivialFiberCoord B G`. -/
@[simp]
theorem relCoord_const_one :
    relCoord (B := B) (G := G) (P := Bundle.Trivial B G) (fun _ ↦ (1 : G)) =
      trivialFiberCoord B G := by
  funext x
  rw [← homeomorph_proj_trivialFiberCoord x, relCoord_homeomorph, trivialFiberCoord_homeomorph,
    division_trivial, inv_one, one_mul]

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
private theorem contMDiff_const_one_section :
    ContMDiff IB (IB.prod IG) ∞
      (fun b : B ↦ ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨b, (1 : G)⟩) :=
  (contMDiff_unitSection (IB := IB) (IG := IG)).congr fun b ↦ (unitSection_def b).symm

variable (IG G) in
/-- **The connection form on the trivial principal bundle** determined by a smooth `𝔤`-valued
one-form `a` on the base: at `(b, g)` it is `Ad(g⁻¹) (π^* a) + g^* θ`, where `θ` is the left
Maurer–Cartan form of `G`. -/
def trivialConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1 :=
  sectionConnectionForm IG (fun _ : B ↦ (1 : G))
    (contMDiff_const_one_section (IB := IB) (IG := IG)) a

/-- Pointwise evaluation of `trivialConnectionForm IG G a`: at `x` with fibre coordinate `g`,
`ω_x v = Ad(g⁻¹) ((π^* a)_x v) + (g^* θ)_x v`. -/
theorem trivialConnectionForm_apply (a : SmoothForm IB B EG 1)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (v : TangentSpace (IB.prod IG) x) :
    (trivialConnectionForm IG G a).val x ![v] =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (trivialFiberCoord B G x)⁻¹
          (mpullback (F := EG) (IB.prod IG) IB (proj G (Bundle.Trivial B G)) a.val x ![v]))
        (mpullback (F := EG) (IB.prod IG) IG (trivialFiberCoord B G)
          (leftMaurerCartanForm IG G).val x ![v]) := by
  rw [trivialConnectionForm, sectionConnectionForm_apply, relCoord_const_one]

variable (IG G) in
/-- `trivialConnectionForm IG G a` is a principal connection form on `Bundle.Trivial B G`. -/
theorem isConnectionForm_trivialConnectionForm (a : SmoothForm IB B EG 1) :
    IsConnectionForm (trivialConnectionForm IG G a) :=
  isConnectionForm_sectionConnectionForm (contMDiff_const_one_section (IB := IB) (IG := IG)) a

/-- **The local potential of `trivialConnectionForm IG G a` along the unit section is `a`.** -/
@[simp]
theorem mpullback_unitSection_trivialConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (trivialConnectionForm IG G a) = a := by
  rw [SmoothForm.mpullback_congr (contMDiff_unitSection (IB := IB) (IG := IG))
    (contMDiff_const_one_section (IB := IB) (IG := IG)) (funext unitSection_def)]
  exact mpullback_sectionConnectionForm (contMDiff_const_one_section (IB := IB) (IG := IG)) a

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

/-- **Curvature along the unit section**: for any continuous bilinear map `β`, pullback along
`unitSection` commutes with `gaugeCurvature β` on `trivialConnectionForm IG G a`, giving
`gaugeCurvature β a`. When `β` is the Lie bracket of `𝔤`, this recovers the principal curvature
formula `s₁^* (dω + ½ [ω ∧ ω]) = da + ½ [a ∧ a]`. -/
@[simp]
theorem mpullback_unitSection_gaugeCurvature_trivialConnectionForm (β : EG →L[ℝ] EG →L[ℝ] EG)
    (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IG := IG))
      (gaugeCurvature β (trivialConnectionForm IG G a)) = gaugeCurvature β a := by
  rw [mpullback_gaugeCurvature, mpullback_unitSection_trivialConnectionForm]

end Connection

end TauCeti.PrincipalBundle
