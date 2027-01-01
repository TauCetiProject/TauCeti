/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# The right action on the trivial principal bundle

On the trivial principal `G`-bundle `Bundle.Trivial B G` over a space `B`, the unit section
`TauCeti.ManifoldTotalSpace.unitSection` and the fibre coordinate
`TauCeti.ManifoldTotalSpace.trivialFiberCoord` are defined at the fibre-bundle layer in
`TauCeti.Geometry.Manifold.FiberBundle.Basic`.
Every point `x` of `Bundle.Trivial B G` is the right translate
`op (trivialFiberCoord B G x) • unitSection B G (proj x)`
(`TauCeti.PrincipalBundle.op_trivialFiberCoord_smul_unitSection`), and the preferred sections of
`Bundle.Trivial B G` are all the unit section
(`TauCeti.PrincipalBundle.preferredSection_trivial`). In the product coordinates
`TauCeti.ManifoldTotalSpace.diffeomorphProd`, the first coordinate is the projection
(`TauCeti.ManifoldTotalSpace.fst_diffeomorphProd`) and the right action of `g` multiplies the second
coordinate by `g` (`TauCeti.ManifoldTotalSpace.diffeomorphProd_op_smul`).

Connection forms and gauge transformations on `Bundle.Trivial B G` are built on top of this layer
in `TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial` and
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`.
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped ContDiff
open TauCeti.ManifoldTotalSpace
  (homeomorph_proj_trivialFiberCoord proj trivialFiberCoord unitSection unitSection_def)

namespace TauCeti.PrincipalBundle

section Basic

variable {B G : Type*} [TopologicalSpace B] [TopologicalSpace G]

/-- Every point of `Bundle.Trivial B G` is the right translate of the unit section at its base
point by its fibre coordinate. -/
theorem op_trivialFiberCoord_smul_unitSection [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    op (trivialFiberCoord B G x) • unitSection B G (proj G (Bundle.Trivial B G) x) = x := by
  rw [unitSection_def, ManifoldTotalSpace.smul_homeomorph, op_smul_eq_mul, one_mul]
  exact homeomorph_proj_trivialFiberCoord x

/-- The fibre coordinate `(b, g) ↦ g` of the trivial bundle `B × G` turns the right action into
right multiplication. -/
@[simp]
theorem trivialFiberCoord_op_smul [Monoid G]
    (x : ManifoldTotalSpace G (Bundle.Trivial B G)) (g : G) :
    trivialFiberCoord B G (op g • x) = trivialFiberCoord B G x * g := by
  obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).surjective x
  rw [ManifoldTotalSpace.smul_homeomorph, ManifoldTotalSpace.trivialFiberCoord_homeomorph,
    ManifoldTotalSpace.trivialFiberCoord_homeomorph]
  exact op_smul_eq_mul g p.snd

/-- The preferred sections of the trivial principal bundle `B × G` are its unit section. -/
@[simp]
theorem preferredSection_trivial [Group G] (x : B) :
    preferredSection G (Bundle.Trivial B G) x = unitSection B G := by
  funext y
  apply (ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm.injective
  have he := Bundle.Trivial.eq_trivialization B G (trivializationAt G (Bundle.Trivial B G) x)
  rw [homeomorph_symm_preferredSection (he ▸ Set.mem_univ y), he,
    Bundle.Trivial.toOpenPartialHomeomorph_trivialization_symm_apply,
    unitSection_def, Homeomorph.symm_apply_apply]

end Basic

end TauCeti.PrincipalBundle

namespace TauCeti.ManifoldTotalSpace

section DiffeomorphProd

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {B G : Type*} [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace G] [ChartedSpace HG G]
  (n : ℕ∞ω) (IB : ModelWithCorners 𝕜 EB HB) (IG : ModelWithCorners 𝕜 EG HG)

/-- In the coordinates `B × G` of the trivial bundle, the first coordinate is the projection. -/
theorem fst_diffeomorphProd (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    (diffeomorphProd n B G IB IG x).1 = proj G (Bundle.Trivial B G) x := by
  rw [diffeomorphProd_apply]

/-- In the coordinates `B × G` of the trivial bundle, the right action of `g` fixes the first
coordinate and multiplies the second one by `g` on the right. -/
theorem diffeomorphProd_op_smul [Monoid G] (g : G) (x : ManifoldTotalSpace G (Bundle.Trivial B G)) :
    diffeomorphProd n B G IB IG (op g • x) =
      ((diffeomorphProd n B G IB IG x).1, (diffeomorphProd n B G IB IG x).2 * g) := by
  obtain ⟨q, rfl⟩ := (homeomorph G (Bundle.Trivial B G)).surjective x
  rw [smul_homeomorph, diffeomorphProd_homeomorph, diffeomorphProd_homeomorph]
  exact Prod.ext rfl (op_smul_eq_mul g q.snd)

end DiffeomorphProd

end TauCeti.ManifoldTotalSpace
