/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Stabilizer

/-!
# The stabilizer of a form in the gauge group

Let `P → B` be a smooth principal `G`-bundle. Its gauge group acts on the right on the forms on
the total space by pullback, `φ ↦ Φ_u^* φ` along `Φ_u(x) = x · u(x)`. The **stabilizer** of a
form `φ` (`TauCeti.PrincipalBundle.gaugeStabilizer`) is the subgroup of gauge functions `u` with
`Φ_u^* φ = φ`: the preimage of the stabilizer of `φ` in the diffeomorphism group
(`TauCeti.SmoothForm.diffeomorphStabilizer`) under `u ↦ Φ_u`. For a connection form `A` it is the
isotropy group of the gauge action at `A`. Since `Φ_v ∘ Φ_u ∘ Φ_v⁻¹ = Φ_{v u v⁻¹}`
(`TauCeti.PrincipalBundle.diffCongr_gaugeDiffeomorph`), stabilizers along an orbit are conjugate
(`TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`). The ineffective kernel of
the gauge action on connections is the intersection of the stabilizers of all connection forms
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`, in the module
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel`).

**Parallel gauge functions.** Since `Φ_u^* A = Ad(u⁻¹) A + u^* θ` for the left Maurer–Cartan form
`θ`, a gauge function fixes a connection form `A` exactly when

`u^* θ + Ad(u⁻¹) A - A = 0`

(`mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`). For a matrix group the left side is
`u⁻¹ (du + [A, u])`, the covariant derivative of `u` read as a section of the group bundle
`P ×_conj G`: the stabilizer of `A` is the group of `A`-parallel gauge functions. Its Lie algebra
`H⁰_A(ad P)` is described in the module
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Lie.Algebra`.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeStabilizer`: the stabilizer of a form on the total space in the
  gauge group.

## Main results

* `TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`: stabilizers along a gauge
  orbit are conjugate.
* `mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: the stabilizer of a connection form `A` consists of
  the gauge functions with `u^* θ + Ad(u⁻¹) A - A = 0`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the stabilizer of
  a connection).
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

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Conjugating the automorphism of `u` by that of `v` gives the automorphism of `v u v⁻¹`,
`Φ_v ∘ Φ_u ∘ Φ_v⁻¹ = Φ_{v u v⁻¹}`. -/
theorem diffCongr_gaugeDiffeomorph (u v : gaugeGroup G P IB IG) :
    Diffeomorph.diffCongr (gaugeDiffeomorph v) (gaugeDiffeomorph u) =
      gaugeDiffeomorph (v * u * v⁻¹) := by
  simp only [Diffeomorph.diffCongr_apply, gaugeDiffeomorph_symm, gaugeDiffeomorph_mul,
    Diffeomorph.trans_assoc]

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The **stabilizer of a form in the gauge group**: the gauge functions `u` with `Φ_u^* φ = φ`,
for the pullback along `Φ_u(x) = x · u(x)`, the preimage of the stabilizer of `φ` in the
diffeomorphism group under `u ↦ Φ_u`. For a connection form `A` this is the isotropy group of the
gauge action on connections at `A`. -/
def gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    Subgroup (gaugeGroup G P IB IG) :=
  (SmoothForm.diffeomorphStabilizer φ).comap (gaugeDiffeomorphHom G P IB IG)

/-- A gauge function lies in the stabilizer of `φ` exactly when its automorphism `Φ_u` does. -/
theorem mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ gaugeDiffeomorph u ∈ SmoothForm.diffeomorphStabilizer φ := by
  rw [gaugeStabilizer, Subgroup.mem_comap, gaugeDiffeomorphHom_apply]

/-- A gauge function lies in the stabilizer of `φ` exactly when it fixes `φ`. -/
@[simp]
theorem mem_gaugeStabilizer_iff {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k}
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ = φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mpullback_congr _ (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property))
      (coe_gaugeDiffeomorph u)]

/-- **Stabilizers along a gauge orbit are conjugate**: `u` fixes `Φ_v^* φ` exactly when `v u v⁻¹`
fixes `φ`, since `Φ_v ∘ Φ_u = Φ_{v u v⁻¹} ∘ Φ_v`. -/
theorem mem_gaugeStabilizer_mpullback_gaugeMap_iff
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u v : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer (SmoothForm.mpullback (gaugeMap v)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) φ) ↔
      v * u * v⁻¹ ∈ gaugeStabilizer φ := by
  rw [mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem, mem_gaugeStabilizer_iff_gaugeDiffeomorph_mem,
    ← diffCongr_gaugeDiffeomorph]
  exact (Diffeomorph.diffCongr_mem_diffeomorphStabilizer_iff _
    (SmoothForm.mpullback_congr _ _ (coe_gaugeDiffeomorph v) φ)).symm

end Form

/-! ### Parallel gauge functions -/

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The stabilizer of a connection form consists of its parallel gauge functions**: a gauge
function `u` fixes `A` exactly when `u^* θ + Ad(u⁻¹) A - A = 0` at every tangent vector, where `θ`
is the left Maurer–Cartan form. For a matrix group the left side is `u⁻¹ (du + [A, u])`, the
covariant derivative of `u` as a section of the group bundle `P ×_conj G`. -/
theorem mem_gaugeStabilizer_iff_forall_add_sub_eq_zero (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer A ↔ ∀ (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      -- The values are read in the model space `EG` of the Lie algebra.
      (show EG from (SmoothForm.mpullback (u : ManifoldTotalSpace G P → G)
          (contMDiff_of_mem_gaugeGroup u.property) (leftMaurerCartanForm IG G)).val x ![v]) +
        (show EG from Lie.adjointContinuousLinearMap (I := IG)
          ((u : ManifoldTotalSpace G P → G) x)⁻¹ (A.val x ![v])) - A.val x ![v] = 0 := by
  rw [mem_gaugeStabilizer_iff, SmoothBundleForm.ext_eval₁_iff]
  refine forall₂_congr fun x v ↦ ?_
  -- `Φ_u^* A = Ad(u⁻¹) A + u^* θ`.
  rw [← hA.mpullback_gaugeMap_apply_sub_mpullback_apply (contMDiff_of_mem_gaugeGroup u.property),
    add_sub_cancel, sub_eq_zero]

end IsConnectionForm

end TauCeti.PrincipalBundle
