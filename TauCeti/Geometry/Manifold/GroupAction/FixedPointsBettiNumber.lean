/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.EquivariantCohomology.BettiNumber
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Geometry.Manifold.GroupAction.Restrict
import TauCeti.Geometry.Manifold.ModelWithCorners.Small
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract

/-!
# The Betti numbers of the fixed locus of a smooth torus action

Let a torus `G`, that is a compact connected commutative Lie group, act smoothly on a compact
boundaryless manifold `M`, and let `k` be a field of characteristic zero. This file proves that the
total Betti number of the fixed locus is at most that of `M`,

`∑ b_q(M^G; k) ≤ ∑ b_q(M; k)`

(`TauCeti.sum_bettiNumber_fixedPoints_le`), and more precisely that the inequality holds separately
for the sums over the even and over the odd degrees
(`TauCeti.sum_bettiNumber_fixedPoints_filter_modEq_le`). So if `M` has no odd rational homology,
neither has `M^G` (`TauCeti.bettiNumber_fixedPoints_eq_zero_of_forall_modEq`).

A Morse–Bott function on `M` whose critical set is `M^G`, with orientable negative normal bundles,
gives the opposite inequality for the total Betti numbers. The two together make both of
them equalities, so that such a function is perfect.

The topological theorem (`TauCeti.sum_bettiNumber_filter_modEq_le_of_torus_homotopy`) asks for an
equivariant deformation retraction of an invariant neighbourhood onto the fixed locus, which the
normal exponential map of an invariant metric provides
(`TauCeti.exists_subMulAction_homotopy_fixedPoints_of_compactSpace`). It also asks for a space
homeomorphic to one in `Type`, as every compact manifold is.

## Main results

* `TauCeti.finite_singularHomology_fixedPoints`: the homology of the fixed locus is
  finite-dimensional.
* `TauCeti.sum_bettiNumber_fixedPoints_filter_modEq_le`: the inequality in the degrees of a given
  parity.
* `TauCeti.sum_bettiNumber_fixedPoints_le`: the inequality for the total Betti numbers.
* `TauCeti.bettiNumber_fixedPoints_eq_zero_of_forall_modEq`: the homology of the fixed locus
  vanishes in the degrees of a given parity if that of `M` does.

## References

* A. Borel et al., *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, 1960,
  Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
-/

public section

noncomputable section

universe u

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [IsMulCommutative G] [PreconnectedSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  (M : Type u) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  (k : Type u) [Field k] [CharZero k]

include I I'

/-- The finiteness and the inequalities, proved together from the topological theorems. -/
private theorem finite_and_sum_bettiNumber_fixedPoints_le :
    (∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of (MulAction.fixedPoints G M)))) ∧
    (∀ (s : Finset ℕ) (p : ℕ),
      ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k (MulAction.fixedPoints G M) q ≤
        ∑ q ∈ Finset.range (finrank ℝ E' + 1) with q ≡ p [MOD 2], bettiNumber k M q) ∧
    ∀ s : Finset ℕ, ∑ q ∈ s, bettiNumber k (MulAction.fixedPoints G M) q ≤
      ∑ q ∈ Finset.range (finrank ℝ E' + 1), bettiNumber k M q := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.t2Space_of_lieGroup ∞ (G := G)
  -- A compact manifold is homeomorphic to a space in `Type`.
  have : Small.{0} M := I'.small_of_lindelof M
  have := I'.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') (n := ∞)
  have := FiniteCWType.of_isManifold M I'
  -- Let the torus `(S¹)ʳ` act through an isomorphism with `G`.
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_pi_circle (I := I) (G := G)
  let T := Fin (finrank ℝ E) → Circle
  -- By `MulAction.compHom_smul_def`, `t • x` is definitionally `e.symm t • x`.
  let _ : MulAction T M := MulAction.compHom M (e.symm : T →* G)
  have : ContinuousSMul T M := MulAction.continuousSMul_compHom e.symm.continuous
  have hfixG : MulAction.fixedPoints T M = MulAction.fixedPoints G M :=
    Set.ext fun x ↦ ⟨fun h g ↦
      (congrArg (· • x) (e.symm_apply_apply g)).symm.trans (h (e g)), fun h t ↦ h (e.symm t)⟩
  obtain ⟨V, hFV, r, hr, hV, hri, D, hD⟩ :=
    exists_subMulAction_homotopy_fixedPoints_of_compactSpace I' I (N := M) (T := T) e.symm
      (fun _ _ ↦ rfl) hfixG.subset
  have hM (q : ℕ) := finite_singularHomology_of_finiteCWType M (ModuleCat.of k k) q
  have hD₀ (q : ℕ) (hq : q ∉ Finset.range (finrank ℝ E' + 1)) : bettiNumber k M q = 0 :=
    bettiNumber_eq_zero_of_finrank_lt (I := I') (M := M) k (by rw [Finset.mem_range] at hq; omega)
  have hi := SubMulAction.continuous_inclusionOfLE hFV
  have hfin := finite_singularHomology_of_torus_homotopy k hV hFV
    SubMulAction.fixedPoints.smul_eq_self _ r hi hr hri D hD hM
  have hsum := sum_bettiNumber_filter_modEq_le_of_torus_homotopy k hV hFV
    SubMulAction.fixedPoints.smul_eq_self _ r hi hr hri D hD hM hD₀
  have htotal := sum_bettiNumber_le_of_torus_homotopy k hV hFV
    SubMulAction.fixedPoints.smul_eq_self _ r hi hr hri D hD hM hD₀
  -- The fixed loci of the torus and of `G` agree.
  let h : SubMulAction.fixedPoints T M ≃ₜ MulAction.fixedPoints G M :=
    Homeomorph.setCongr ((Set.ext fun x ↦ SubMulAction.mem_fixedPoints).trans hfixG)
  have hb (q : ℕ) := h.toHomotopyEquiv.bettiNumber_eq k q
  refine ⟨fun q ↦ ?_, fun s p ↦ ?_, fun s ↦ ?_⟩
  · have := hfin q
    exact Module.Finite.equiv (h.toHomotopyEquiv.singularHomologyIso _ q).toLinearEquiv
  · simp only [← hb]
    exact hsum s p
  · simp only [← hb]
    exact htotal s

/-- **The homology of the fixed locus of a smooth torus action is finite-dimensional** in every
degree, for a compact connected commutative Lie group acting smoothly on a compact boundaryless
manifold and coefficients in a field of characteristic zero. -/
theorem finite_singularHomology_fixedPoints (q : ℕ) :
    Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of (MulAction.fixedPoints G M))) :=
  (finite_and_sum_bettiNumber_fixedPoints_le I G I' M k).1 q

/-- **The Betti numbers of the fixed locus of a smooth torus action, in degrees of one parity.** Let
a compact connected commutative Lie group `G` act smoothly on a compact boundaryless manifold `M`,
and let `k` be a field of characteristic zero. The sum of the Betti numbers of `M^G` in finitely
many degrees congruent to `p` modulo `2` is at most the sum of all Betti numbers of `M` in such
degrees. -/
theorem sum_bettiNumber_fixedPoints_filter_modEq_le (s : Finset ℕ) (p : ℕ) :
    ∑ q ∈ s with q ≡ p [MOD 2], bettiNumber k (MulAction.fixedPoints G M) q ≤
      ∑ q ∈ Finset.range (finrank ℝ E' + 1) with q ≡ p [MOD 2], bettiNumber k M q :=
  (finite_and_sum_bettiNumber_fixedPoints_le I G I' M k).2.1 s p

/-- **The total Betti number of the fixed locus of a smooth torus action is at most that of the
manifold.** Let a compact connected commutative Lie group `G` act smoothly on a compact boundaryless
manifold `M`, and let `k` be a field of characteristic zero. The sum of finitely many Betti numbers
of `M^G` is at most the sum of the Betti numbers of `M`. -/
theorem sum_bettiNumber_fixedPoints_le (s : Finset ℕ) :
    ∑ q ∈ s, bettiNumber k (MulAction.fixedPoints G M) q ≤
      ∑ q ∈ Finset.range (finrank ℝ E' + 1), bettiNumber k M q :=
  (finite_and_sum_bettiNumber_fixedPoints_le I G I' M k).2.2 s

/-- **The fixed locus has no homology in the degrees of one parity if the manifold has none.** Let a
compact connected commutative Lie group `G` act smoothly on a compact boundaryless manifold `M`, and
let `k` be a field of characteristic zero. If `b_q(M; k) = 0` for all `q` congruent to `p` modulo
`2`, then the same holds for the fixed locus `M^G`. -/
theorem bettiNumber_fixedPoints_eq_zero_of_forall_modEq {p : ℕ}
    (hM : ∀ q, q ≡ p [MOD 2] → bettiNumber k M q = 0) {q : ℕ} (hq : q ≡ p [MOD 2]) :
    bettiNumber k (MulAction.fixedPoints G M) q = 0 := by
  have h := sum_bettiNumber_fixedPoints_filter_modEq_le I G I' M k {q} p
  rw [Finset.sum_eq_zero fun j hj ↦ hM j (Finset.mem_filter.1 hj).2] at h
  simpa [Finset.filter_singleton, hq] using h

end TauCeti
