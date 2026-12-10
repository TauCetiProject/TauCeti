/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.Equation
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Trivial

/-!
# Connections on the trivial principal bundle

Let `P` be a smooth principal `G`-bundle and `f` a smooth map from its total space to `G` which
intertwines the right action with right multiplication, `f (x · g) = f x * g`, such as the second
coordinate of the trivial bundle `B × G`, or the fibre coordinate of a global trivialization. Then
the pullback `f^* θ` of the left Maurer–Cartan form `θ` of `G` (`TauCeti.leftMaurerCartanForm`)
is a connection form (`TauCeti.PrincipalBundle.isConnectionForm_mpullback_leftMaurerCartanForm`).
Indeed `f` carries the fundamental vector field `ξ♯` to the left-invariant vector field of `ξ`, on
which `θ` takes the value `ξ`, and right translation by `g` to right translation by `g`, which
transforms `θ` by `Ad(g⁻¹)`. By the Maurer–Cartan equation `dθ + ½ [θ ∧ θ] = 0`, this connection
is flat (`TauCeti.gaugeCurvature_mpullback_leftMaurerCartanForm`).

On the trivial bundle `B × G`, with `G` acting on the fibres by right multiplication, the fibre
coordinate `(b, g) ↦ g` is such a map
(`TauCeti.PrincipalBundle.snd_diffeomorphProd_op_smul`), and the pullback of `θ` along it is the
**trivial connection** `pr₂^* θ` (`TauCeti.PrincipalBundle.trivialConnectionForm`). It is a
connection form (`TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`) and its
curvature vanishes (`TauCeti.PrincipalBundle.gaugeCurvature_trivialConnectionForm`).

Specializing `TauCeti.PrincipalBundle.sectionConnectionForm` to the global unit section
`b ↦ (b, 1)` gives the connection form with prescribed potential `a`:

`ω_{(b, g)} = Ad(g⁻¹) (π^* a) + g^* θ`,

where `π` is the base projection, `g` is the fibre coordinate, and `θ` is the left Maurer–Cartan
form. The connection is determined by its potential along the unit section. Naturality of
`gaugeCurvature` then identifies its curvature pulled back along the unit section with the
curvature of the potential `a`.

## Main definitions

* `TauCeti.PrincipalBundle.trivialConnectionForm`: the trivial connection `pr₂^* θ` on `B × G`.

* `TauCeti.PrincipalBundle.unitSectionConnectionForm`: the connection form
  `Ad(g⁻¹) (π^* a) + g^* θ` associated to a smooth potential `a` on `B`.

## Main results

* `TauCeti.PrincipalBundle.isConnectionForm_mpullback_leftMaurerCartanForm`: the pullback of the
  Maurer–Cartan form along an equivariant map to `G` is a connection form.
* `TauCeti.PrincipalBundle.isConnectionForm_trivialConnectionForm`: the trivial connection is a
  connection form.
* `TauCeti.PrincipalBundle.gaugeCurvature_trivialConnectionForm`: the trivial connection is flat.

* `unitSectionConnectionForm_apply`: evaluation by the adjoint action and Maurer–Cartan form.
* `isConnectionForm_unitSectionConnectionForm`: the construction gives a connection form.
* `mpullback_unitSection_unitSectionConnectionForm`: the unit section recovers the potential.
* `IsConnectionForm.eq_unitSectionConnectionForm_mpullback_unitSection`: the potential determines
  the connection.
* `mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm`: the unit section pulls
  the curvature back to the curvature of the potential.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (local connection forms) and §9 (flat connections).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), §1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open TauCeti.ManifoldTotalSpace
  (contMDiff_unitSection homeomorph_proj_trivialFiberCoord proj trivialFiberCoord
    trivialFiberCoord_homeomorph unitSection)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

section Flat

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]

section Equivariant

variable {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Connections from equivariant maps to the group.** For a smooth map `f` from the total space
to `G` with `f (x · g) = f x * g`, the pullback `f^* θ` of the left Maurer–Cartan form is a
connection form. -/
theorem isConnectionForm_mpullback_leftMaurerCartanForm {f : ManifoldTotalSpace G P → G}
    (hf : ContMDiff (IB.prod IG) IG ∞ f) (hfg : ∀ x (g : G), f (op g • x) = f x * g) :
    IsConnectionForm (SmoothForm.mpullback f hf (leftMaurerCartanForm IG G)) := by
  refine ⟨fun x ξ ↦ ?_, fun g x v ↦ ?_⟩
  · rw [SmoothForm.mpullback_apply_one, mfderiv_rightFundamentalVectorField_of_apply_op_smul
      ((hf x).mdifferentiableAt (by simp)) (hfg x) ξ,
      leftMaurerCartanForm_apply_mulInvariantVectorField]
  · rw [SmoothForm.mpullback_apply_one, SmoothForm.mpullback_apply_one,
      mfderiv_mfderiv_op_smul_of_eventually_apply_op_smul g ((hf x).mdifferentiableAt (by simp))
        ((hf _).mdifferentiableAt (by simp)) (Filter.Eventually.of_forall fun y ↦ hfg y g) v,
      hfg x g, leftMaurerCartanForm_apply_mfderiv_mul_right]

end Equivariant

/-! ### The trivial bundle -/

section Trivial

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- The fibre coordinate `(b, g) ↦ g` of the trivial bundle `B × G` turns the right action into
right multiplication. -/
theorem snd_diffeomorphProd_op_smul {n : ℕ∞ω} (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (g : G) :
    (ManifoldTotalSpace.diffeomorphProd n B G IB IG (op g • x)).2 =
      (ManifoldTotalSpace.diffeomorphProd n B G IB IG x).2 * g := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_homeomorph]
  exact op_smul_eq_mul g p.snd

variable (B G IB IG) in
/-- The **trivial connection** `pr₂^* θ` on the trivial principal bundle `B × G`: the pullback of
the left Maurer–Cartan form of `G` along the fibre coordinate `(b, g) ↦ g`. -/
def trivialConnectionForm :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1 :=
  SmoothForm.mpullback _
    (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff)
    (leftMaurerCartanForm IG G)

variable (B G IB IG) in
/-- The trivial connection on `B × G` is the pullback of the left Maurer–Cartan form along the
fibre coordinate `(b, g) ↦ g`. -/
theorem trivialConnectionForm_def :
    trivialConnectionForm B G IB IG =
      SmoothForm.mpullback (fun x ↦ (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG x).2)
        (contMDiff_snd.comp (ManifoldTotalSpace.diffeomorphProd ∞ B G IB IG).contMDiff)
        (leftMaurerCartanForm IG G) :=
  (rfl)

/-- The trivial connection on `B × G` is a connection form. -/
theorem isConnectionForm_trivialConnectionForm :
    IsConnectionForm (trivialConnectionForm B G IB IG) := by
  rw [trivialConnectionForm_def]
  exact isConnectionForm_mpullback_leftMaurerCartanForm _ snd_diffeomorphProd_op_smul

/-- **The trivial connection is flat.** For the bracket `β` of the Lie algebra, the curvature of
the trivial connection on `B × G` vanishes. -/
theorem gaugeCurvature_trivialConnectionForm [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (trivialConnectionForm B G IB IG) = 0 := by
  rw [trivialConnectionForm_def]
  exact gaugeCurvature_mpullback_leftMaurerCartanForm hβ _

end Trivial

end Flat

/-! ### Connections with a prescribed potential -/

section Potential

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

variable (IG G) in
/-- **The connection form on the trivial principal bundle** determined by a smooth `𝔤`-valued
one-form `a` on the base: at `(b, g)` it is `Ad(g⁻¹) (π^* a) + g^* θ`, where `θ` is the left
Maurer–Cartan form of `G`. -/
def unitSectionConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1 :=
  sectionConnectionForm IG (fun _ : B ↦ (1 : G))
    (contMDiff_unitSection (IB := IB) (IF := IG)) a

/-- Pointwise evaluation of `unitSectionConnectionForm IG G a`: at `x` with fibre coordinate `g`,
`ω_x v = Ad(g⁻¹) ((π^* a)_x v) + (g^* θ)_x v`. -/
theorem unitSectionConnectionForm_apply (a : SmoothForm IB B EG 1)
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (v : TangentSpace (IB.prod IG) x) :
    (unitSectionConnectionForm IG G a).val x ![v] =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (trivialFiberCoord B G x)⁻¹
          (mpullback (F := EG) (IB.prod IG) IB (proj G (Bundle.Trivial B G)) a.val x ![v]))
        (mpullback (F := EG) (IB.prod IG) IG (trivialFiberCoord B G)
          (leftMaurerCartanForm IG G).val x ![v]) := by
  exact (sectionConnectionForm_apply (contMDiff_unitSection (IB := IB) (IF := IG)) a x v).trans
    (by rw [relCoord_const_one])

variable (IG G) in
/-- `unitSectionConnectionForm IG G a` is a principal connection form on `Bundle.Trivial B G`. -/
theorem isConnectionForm_unitSectionConnectionForm (a : SmoothForm IB B EG 1) :
    IsConnectionForm (unitSectionConnectionForm IG G a) :=
  isConnectionForm_sectionConnectionForm (contMDiff_unitSection (IB := IB) (IF := IG)) a

/-- Pulling `unitSectionConnectionForm IG G a` back along the unit section recovers `a`. -/
@[simp]
theorem mpullback_unitSection_unitSectionConnectionForm (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG))
      (unitSectionConnectionForm IG G a) = a :=
  mpullback_sectionConnectionForm (contMDiff_unitSection (IB := IB) (IF := IG)) a

/-- **Every connection form on `Bundle.Trivial B G` is determined by its local potential along the
unit section**: `A = unitSectionConnectionForm IG G (s₁^* A)`. -/
theorem IsConnectionForm.eq_unitSectionConnectionForm_mpullback_unitSection
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1}
    (hA : IsConnectionForm A) :
    A = unitSectionConnectionForm IG G
      (SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG)) A) :=
  hA.eq_sectionConnectionForm_mpullback (contMDiff_unitSection (IB := IB) (IF := IG))

/-- A connection form on `Bundle.Trivial B G` with potential `a` along the unit section
is `unitSectionConnectionForm IG G a`. -/
theorem IsConnectionForm.eq_unitSectionConnectionForm_of_mpullback_unitSection_eq
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1}
    (hA : IsConnectionForm A) {a : SmoothForm IB B EG 1}
    (ha : SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG)) A =
      a) :
    A = unitSectionConnectionForm IG G a :=
  hA.eq_sectionConnectionForm_of_mpullback_eq (contMDiff_unitSection (IB := IB) (IF := IG)) ha

/-- **Curvature along the unit section**: for any continuous bilinear map `β`, pullback along
`unitSection` commutes with `gaugeCurvature β` on `unitSectionConnectionForm IG G a`, giving
`gaugeCurvature β a`. When `β` is the Lie bracket of `𝔤`, this recovers the principal curvature
formula `s₁^* (dω + ½ [ω ∧ ω]) = da + ½ [a ∧ a]`. -/
@[simp]
theorem mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm (β : EG →L[ℝ] EG →L[ℝ] EG)
    (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG))
      (gaugeCurvature β (unitSectionConnectionForm IG G a)) = gaugeCurvature β a := by
  rw [mpullback_gaugeCurvature, mpullback_unitSection_unitSectionConnectionForm]

end Potential

end TauCeti.PrincipalBundle
