/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Extension

/-!
# The stabilizer of a connection is the centralizer of its holonomy

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, and fix a point `x₀` of the total space over `b₀`. The
stabilizer of `A` in the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer A`) embeds in `G`
by evaluation at `x₀` (`TauCeti.PrincipalBundle.evalGaugeStabilizer`,
`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`), and its values commute
with every holonomy `hol_(x₀)(γ)` of `A` along a `C²` loop `γ` at `b₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`). This file
proves the converse: every element of `G` commuting with all these holonomies is the value at `x₀`
of a gauge transformation fixing `A`. So the image of the stabilizer under evaluation at `x₀` is
exactly the centralizer of the set of holonomies based at `x₀`
(`TauCeti.PrincipalBundle.holonomySet`,
`TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`), and evaluation is an
isomorphism of the stabilizer onto that centralizer
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`).

**The gauge transformation.** Let `g` centralize the holonomies at `x₀`. For a point `y` of the
total space, transport `x₀` along a smooth path from `b₀` to the base point of `y` to a point `z`,
write `y = z · k` and put `u(y) = k⁻¹ g k`. This is the horizontal extension
(`TauCeti.PrincipalBundle.horizontalExtension`) of the map `k ↦ k⁻¹ g k`, which is invariant under
left multiplication by the holonomies at `x₀` because they commute with `g`. So `u` does not
depend on the path, is smooth, satisfies `u(y · h) = h⁻¹ u(y) h`, and has derivative zero on
horizontal vectors, hence fixes `A`
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero`).
The same construction with `k ↦ Ad(k⁻¹) v` gives the Lie algebra version, the identification of
the parallel sections of the adjoint bundle with the holonomy invariants of the Lie algebra, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`: the values at `x₀` of the
  gauge transformations fixing `A` are exactly the elements of `G` commuting with every holonomy of
  `A` based at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`: evaluation at `x₀`
  is an isomorphism of the stabilizer of `A` onto that centralizer.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the stabilizer of a
  connection as the centralizer of its holonomy).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §7 (parallel sections and the centralizer of the holonomy group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

/-! ### The stabilizer and the centralizer of the holonomy -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [PreconnectedSpace B] [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **Every element centralizing the holonomy at `x₀` is the value at `x₀` of a gauge
transformation fixing `A`**: the horizontal extension of the conjugates `k ↦ k⁻¹ g k`. -/
private theorem exists_mem_gaugeStabilizer_apply_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {g : G} (hg : ∀ h ∈ holonomySet A x₀, h * g = g * h) :
    ∃ u ∈ gaugeStabilizer A, (u : ManifoldTotalSpace G P → G) x₀ = g := by
  set c : G → G := fun k ↦ k⁻¹ * g * k with hcdef
  -- The conjugates `k⁻¹ g k` are invariant under left multiplication by the holonomies.
  have hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k := fun h hh k ↦
    calc (h * k)⁻¹ * g * (h * k) = k⁻¹ * (h⁻¹ * (h * g)) * k := by rw [hg h hh]; group
      _ = k⁻¹ * g * k := by rw [inv_mul_cancel_left]
  have hcs : ContMDiff IG IG ∞ c := (contMDiff_id.inv.mul contMDiff_const).mul contMDiff_id
  have hu : horizontalExtension A x₀ c ∈ gaugeGroup G P IB IG :=
    mem_gaugeGroup_iff.2 ⟨hA.contMDiff_horizontalExtension hc le_rfl hcs, fun h y ↦
      hA.horizontalExtension_op_smul hc (fun h u ↦ h⁻¹ * u * h)
        (fun k h ↦ by simp only [hcdef]; group) y h⟩
  refine ⟨⟨_, hu⟩, hA.mem_gaugeStabilizer_iff_forall_mfderiv_apply_eq_zero.2 fun x v hv ↦
    hA.mfderiv_horizontalExtension_apply_eq_zero hc (hcs.of_le (by norm_cast)) hv, ?_⟩
  exact (hA.horizontalExtension_self hc).trans (by simp only [hcdef, inv_one, one_mul, mul_one])

/-- **The stabilizer of a connection is the centralizer of its holonomy.** Over a connected
finite-dimensional base without boundary, the values at a point `x₀` of the total space of the
gauge transformations fixing a connection form `A` are exactly the elements of `G` commuting with
every holonomy of `A` along a `C²` loop based at the base point of `x₀`. -/
theorem range_evalGaugeStabilizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer A x₀).range = Subgroup.centralizer (holonomySet A x₀) := by
  ext g
  rw [MonoidHom.mem_range, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨u, rfl⟩ _ hh
    obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
    rw [evalGaugeStabilizer_apply]
    exact (hA.commute_holonomy_of_mem_gaugeStabilizer u.property hγ hs.symm hts).eq.symm
  · intro hg
    obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA hg
    exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- **Evaluation identifies the stabilizer of a connection with the centralizer of its
holonomy.** Over a connected finite-dimensional base without boundary, evaluation at a point `x₀`
of the total space is an isomorphism from the stabilizer of a connection form `A` in the gauge
group onto the centralizer in `G` of the holonomies of `A` along `C²` loops based at the base point
of `x₀`. -/
def gaugeStabilizerEquivCentralizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    gaugeStabilizer A ≃* Subgroup.centralizer (holonomySet A x₀) :=
  (MonoidHom.ofInjective (hA.evalGaugeStabilizer_injective x₀)).trans
    (MulEquiv.subgroupCongr (hA.range_evalGaugeStabilizer x₀))

/-- The isomorphism of the stabilizer with the centralizer of the holonomy is evaluation at
`x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (u : gaugeStabilizer A) :
    (hA.gaugeStabilizerEquivCentralizer x₀ u : G) =
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x₀ := by
  simp [gaugeStabilizerEquivCentralizer, MonoidHom.ofInjective_apply]

/-- The gauge transformation fixing `A` attached to an element `g` of the centralizer of the
holonomy takes the value `g` at `x₀`. -/
@[simp]
theorem gaugeStabilizerEquivCentralizer_symm_apply_apply (hA : IsConnectionForm A)
    (x₀ : ManifoldTotalSpace G P) (g : Subgroup.centralizer (holonomySet A x₀)) :
    (((hA.gaugeStabilizerEquivCentralizer x₀).symm g : gaugeGroup G P IB IG) :
      ManifoldTotalSpace G P → G) x₀ = g := by
  rw [← gaugeStabilizerEquivCentralizer_apply hA, MulEquiv.apply_symm_apply]

end IsConnectionForm

end PrincipalBundle

end TauCeti
