/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Holonomy

/-!
# The stabilizer of a connection is the centralizer of its holonomy

For the stabilizer identification we assume the group model is complete.

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected
Banach base without boundary, and fix a point `x₀` of the total space over `b₀`. The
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

**The gauge transformation.** Let `g` centralize the holonomies at `x₀`. Then conjugation by `g`
fixes every holonomy of `A` at `x₀`, so `A` and `A` itself have holonomies at `x₀` conjugate by
`g`, and the comparison of connections through their holonomies
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`) gives
a gauge function `u` with `u(x₀) = g` and `u⁻¹ • A = A`. The Lie algebra version, the
identification of the parallel sections of the adjoint bundle with the holonomy invariants of the
Lie algebra, is in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`: the values at `x₀` of the
  gauge transformations fixing `A` are exactly the elements of `G` commuting with every holonomy of
  `A` based at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`: evaluation at `x₀`
  is an isomorphism of the stabilizer of `A` onto that centralizer.
* `gaugeStabilizer_eq_of_le_of_range_evalGaugeStabilizer_eq_map_conj`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: for compact `G`, a stabilizer contained in the
  stabilizer of a connection form `A'` and conjugate to it in `G` at `x₀` is equal to it.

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
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

/-! ### The stabilizer and the centralizer of the holonomy -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [PreconnectedSpace B] [BoundarylessManifold IB B] [CompleteSpace EB]

/-- **Every element centralizing the holonomy at `x₀` is the value at `x₀` of a gauge
transformation fixing `A`**: conjugation by such an element fixes the holonomies of `A` at `x₀`. -/
private theorem exists_mem_gaugeStabilizer_apply_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {g : G} (hg : ∀ h ∈ holonomySet A x₀, h * g = g * h) :
    ∃ u ∈ gaugeStabilizer A, (u : ManifoldTotalSpace G P → G) x₀ = g := by
  obtain ⟨u, hux₀, hu⟩ := hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA fun γ s t hγ hs hts ↦
    by rw [mul_assoc, hg _ (mem_holonomySet.2 ⟨γ, s, t, hγ, hs, hts, rfl⟩), inv_mul_cancel_left]
  exact ⟨u, by rw [mem_gaugeStabilizer_iff, ← inv_smul_eq_mpullback, hu], hux₀⟩

/-- **The stabilizer of a connection is the centralizer of its holonomy.** Over a connected
Banach base without boundary, the values at a point `x₀` of the total space of the
gauge transformations fixing a connection form `A` are exactly the elements of `G` commuting with
every holonomy of `A` along a `C²` loop based at the base point of `x₀`. -/
theorem range_evalGaugeStabilizer (hA : IsConnectionForm A) (x₀ : ManifoldTotalSpace G P) :
    (evalGaugeStabilizer A x₀).range = Subgroup.centralizer (holonomySet A x₀) := by
  ext g
  rw [MonoidHom.mem_range, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨u, rfl⟩ _ hh
    obtain ⟨γ, s, t, -, -, -, rfl⟩ := mem_holonomySet.1 hh
    rw [evalGaugeStabilizer_apply]
    exact (hA.commute_holonomy_of_mem_gaugeStabilizer u.property).eq.symm
  · intro hg
    obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA hg
    exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- **Evaluation identifies the stabilizer of a connection with the centralizer of its
holonomy.** Over a connected Banach base without boundary, evaluation at a point `x₀`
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

/-- **A smaller stabilizer is not conjugate to a larger one.** Let `G` be a compact Lie group
modelled on a finite-dimensional space, `A'` a connection form, and `A` a one-form such that every
gauge transformation fixing `A` fixes `A'`. If the values at `x₀` of the gauge transformations
fixing `A` form a conjugate in `G` of those fixing `A'`, then the two stabilizers are equal: the
values of the stabilizer of `A'` form a closed, hence compact, subgroup of `G`, and a compact
subgroup of a Lie group is conjugate to no proper subgroup of itself. -/
theorem gaugeStabilizer_eq_of_le_of_range_evalGaugeStabilizer_eq_map_conj
    [FiniteDimensional ℝ EG] [CompactSpace G]
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA' : IsConnectionForm A') (h : gaugeStabilizer A ≤ gaugeStabilizer A')
    {x₀ : ManifoldTotalSpace G P} {g : G}
    (hg : (evalGaugeStabilizer A x₀).range =
      (evalGaugeStabilizer A' x₀).range.map (MulAut.conj g).toMonoidHom) :
    gaugeStabilizer A = gaugeStabilizer A' := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have hle : (evalGaugeStabilizer A x₀).range ≤ (evalGaugeStabilizer A' x₀).range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, h u.property⟩, by simp⟩
  have hK : IsCompact ((evalGaugeStabilizer A' x₀).range : Set G) := by
    rw [hA'.range_evalGaugeStabilizer]
    exact (Set.isClosed_centralizer _).isCompact
  have heq := Lie.eq_of_le_of_map_conj_eq_map_conj (I := IG) hK hle (g := 1) (g' := g)
    (by simpa [MulAut.one_def] using hg)
  refine le_antisymm h fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := heq.ge ⟨⟨u, hu⟩, rfl⟩
  have huv : (v : gaugeGroup G P IB IG) = u :=
    hA'.eq_of_mem_gaugeStabilizer_of_apply_eq (h v.property) hu (x₀ := x₀) (by simpa using hv)
  exact huv ▸ v.property

end IsConnectionForm

end PrincipalBundle

end TauCeti
