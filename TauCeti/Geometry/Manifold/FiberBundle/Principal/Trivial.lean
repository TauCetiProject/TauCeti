/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Coordinates and unit section on the trivial principal bundle

On the trivial smooth principal `G`-bundle `Bundle.Trivial B G` over a manifold `B`, with charted
total space `TauCeti.ManifoldTotalSpace G (Bundle.Trivial B G)` identified with `B × G` by
`TauCeti.ManifoldTotalSpace.diffeomorphProd`, this file defines the two basic bundle-level maps:

* the canonical global unit section `unitSection B G b = (b, 1)`
  (`TauCeti.PrincipalBundle.unitSection`), and
* the fibre coordinate `trivialFiberCoord B G (b, g) = g`
  (`TauCeti.PrincipalBundle.trivialFiberCoord`).

Every point of the total space is reconstructed from its base projection and fibre coordinate
(`TauCeti.PrincipalBundle.homeomorph_proj_trivialFiberCoord`), `trivialFiberCoord` intertwines the
right bundle action with right multiplication in `G`
(`TauCeti.PrincipalBundle.trivialFiberCoord_op_smul`), and both maps are `C^n`
(`TauCeti.PrincipalBundle.contMDiff_unitSection`,
`TauCeti.PrincipalBundle.contMDiff_trivialFiberCoord`).

Connection forms and gauge transformations on `Bundle.Trivial B G` are built on top of this layer
in `TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial` and
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`.

## Main definitions

* `TauCeti.PrincipalBundle.unitSection`: the canonical global section `b ↦ (b, 1)` of
  `Bundle.Trivial B G`.
* `TauCeti.PrincipalBundle.trivialFiberCoord`: the fibre projection `(b, g) ↦ g` of
  `Bundle.Trivial B G`.

## Main results

* `TauCeti.PrincipalBundle.homeomorph_proj_trivialFiberCoord`: reconstructs `x` from `proj x` and
  `trivialFiberCoord B G x`.
* `TauCeti.PrincipalBundle.trivialFiberCoord_op_smul`: `trivialFiberCoord` intertwines the right
  action with right multiplication in `G`.
* `TauCeti.PrincipalBundle.contMDiff_unitSection`,
  `TauCeti.PrincipalBundle.contMDiff_trivialFiberCoord`: both maps are `C^n`.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_homeomorph proj_smul)

namespace TauCeti.PrincipalBundle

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

/-- Reconstructing a point of `ManifoldTotalSpace G (Bundle.Trivial B G)` from its base projection
and fibre coordinate. -/
@[simp]
theorem homeomorph_proj_trivialFiberCoord (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)
        ⟨proj G (Bundle.Trivial B G) x, trivialFiberCoord B G x⟩ = x :=
  (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).apply_symm_apply x

/-- Every point of `Bundle.Trivial B G` is the right translate of the unit section at its base
point by its fibre coordinate. -/
theorem op_smul_unitSection_trivialFiberCoord [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    op (trivialFiberCoord B G x) • unitSection B G (proj G (Bundle.Trivial B G) x) = x := by
  rw [unitSection_def, ManifoldTotalSpace.smul_homeomorph]
  exact (congrArg (fun g : Bundle.Trivial B G (proj G (Bundle.Trivial B G) x) ↦
    ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G) ⟨proj G (Bundle.Trivial B G) x, g⟩)
    (one_mul (trivialFiberCoord B G x))).trans (homeomorph_proj_trivialFiberCoord x)

/-- The fibre coordinate intertwines the right bundle action with right multiplication in `G`. -/
@[simp]
theorem trivialFiberCoord_op_smul [Group G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    trivialFiberCoord B G (op g • x) = trivialFiberCoord B G x * g := by
  conv_lhs => rw [← homeomorph_proj_trivialFiberCoord x]
  rw [ManifoldTotalSpace.smul_homeomorph, trivialFiberCoord_homeomorph]
  exact op_smul_eq_mul g (trivialFiberCoord B G x)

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

end TauCeti.PrincipalBundle
