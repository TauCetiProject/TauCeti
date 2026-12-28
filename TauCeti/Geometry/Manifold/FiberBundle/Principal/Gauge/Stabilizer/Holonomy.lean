/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Evaluation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Holonomy

/-!
# The stabilizer of a connection is the centralizer of its holonomy

For the stabilizer identification we assume the group model is complete.

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected
Banach base without boundary, and fix a point `x₀` of the total space over `b₀`. The
stabilizer of `A` in the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer A`) embeds in `G`
by evaluation at `x₀` (`TauCeti.PrincipalBundle.evalGaugeStabilizer`,
`TauCeti.PrincipalBundle.IsConnectionForm.evalGaugeStabilizer_injective`), and its values commute
with every holonomy `hol_(x₀)(γ)` of `A` along a `C¹` loop `γ` at `b₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.commute_holonomy_of_mem_gaugeStabilizer`). This file
proves the converse: every element of `G` commuting with all these holonomies is the value at `x₀`
of a gauge transformation fixing `A`. So the image of the stabilizer under evaluation at `x₀` is
exactly the centralizer of the set of holonomies based at `x₀`
(`TauCeti.PrincipalBundle.holonomySet`,
`TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`), and evaluation is an
isomorphism of the stabilizer onto that centralizer
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`).

The converse only uses the smooth loops, so an element of `G` commuting with the holonomies along
smooth loops commutes with those along all `C¹` loops
(`TauCeti.PrincipalBundle.IsConnectionForm.mem_centralizer_holonomySet_iff`): the centralizer of
the holonomy does not depend on the regularity asked of the loops.

**The gauge transformation.** Let `g` commute with the holonomies of smooth loops at `x₀`. Then
conjugation by `g` fixes these holonomies, so `A` and `A` itself have holonomies at `x₀` conjugate
by `g`, and the comparison of connections through their holonomies
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`) gives
a gauge function `u` with `u(x₀) = g` and `u⁻¹ • A = A`. The Lie algebra version, the
identification of the parallel sections of the adjoint bundle with the holonomy invariants of the
Lie algebra, is in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.range_evalGaugeStabilizer`: the values at `x₀` of the
  gauge transformations fixing `A` are exactly the elements of `G` commuting with every holonomy of
  `A` based at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mem_centralizer_holonomySet_iff`: the holonomies along
  smooth loops and along `C¹` loops have the same centralizer.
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
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

namespace IsConnectionForm

/-! ### The stabilizer and the centralizer of the holonomy -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  [PreconnectedSpace B] [BoundarylessManifold IB B] [CompleteSpace EB]

/-- **Every element commuting with the holonomies of smooth loops at `x₀` is the value at `x₀` of a
gauge transformation fixing `A`**: conjugation by such an element fixes these holonomies. -/
private theorem exists_mem_gaugeStabilizer_apply_eq (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {g : G}
    (hg : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → γ s = proj G P x₀ → γ t = γ s →
      Commute g (holonomy A γ s t x₀)) :
    ∃ u ∈ gaugeStabilizer A, (u : ManifoldTotalSpace G P → G) x₀ = g := by
  obtain ⟨u, hux₀, hu⟩ := hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA fun γ s t hγ hs hts ↦
    by rw [mul_assoc, ← (hg γ s t hγ hs hts).eq, inv_mul_cancel_left]
  exact ⟨u, by rw [mem_gaugeStabilizer_iff, ← inv_smul_eq_mpullback, hu], hux₀⟩

/-- **The stabilizer of a connection is the centralizer of its holonomy.** Over a connected
Banach base without boundary, the values at a point `x₀` of the total space of the
gauge transformations fixing a connection form `A` are exactly the elements of `G` commuting with
every holonomy of `A` along a `C¹` loop based at the base point of `x₀`. -/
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
    obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA fun γ s t hγ hs hts ↦
      (commute_iff_eq g _).2
        (hg _ (mem_holonomySet.2 ⟨γ, s, t, hγ.of_le (by simp), hs, hts, rfl⟩)).symm
    exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- **The centralizer of the holonomy is determined by the smooth loops.** Over a connected
Banach base without boundary, an element of `G` commutes with every holonomy of `A` along a `C¹`
loop based at the base point of `x₀` exactly when it commutes with those along smooth loops. -/
theorem mem_centralizer_holonomySet_iff (hA : IsConnectionForm A) {x₀ : ManifoldTotalSpace G P}
    {g : G} :
    g ∈ Subgroup.centralizer (holonomySet A x₀) ↔
      ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → γ s = proj G P x₀ → γ t = γ s →
        Commute g (holonomy A γ s t x₀) := by
  refine ⟨fun hg γ s t hγ hs hts ↦ (commute_iff_eq g _).2 (Subgroup.mem_centralizer_iff.1 hg _
    (mem_holonomySet.2 ⟨γ, s, t, hγ.of_le (by simp), hs, hts, rfl⟩)).symm, fun hg ↦ ?_⟩
  obtain ⟨u, hu, hux₀⟩ := exists_mem_gaugeStabilizer_apply_eq hA hg
  rw [← hA.range_evalGaugeStabilizer x₀, MonoidHom.mem_range]
  exact ⟨⟨u, hu⟩, by rw [evalGaugeStabilizer_apply]; exact hux₀⟩

/-- **Evaluation identifies the stabilizer of a connection with the centralizer of its
holonomy.** Over a connected Banach base without boundary, evaluation at a point `x₀`
of the total space is an isomorphism from the stabilizer of a connection form `A` in the gauge
group onto the centralizer in `G` of the holonomies of `A` along `C¹` loops based at the base point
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
