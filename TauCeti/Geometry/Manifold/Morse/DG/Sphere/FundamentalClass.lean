/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Cell
import TauCeti.Geometry.Manifold.Morse.Sphere.Sweep

/-!
# Chain systems of the fundamental classes on the sphere

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, with its maximum at the north pole `p = v` and its minimum at the south pole
`q = -v`. No trajectory of the height function breaks, so every trajectory space `L(x, y)` is a
closed manifold of dimension `ind x - ind y - 1`, and `L(p, q) ≅ Sⁿ⁻¹`. With coefficients in a
commutative ring `k` whose only unit is `1`, such as `ZMod 2`, each of them has its fundamental
class relative to the (empty) boundary, and some twisting chain system represents these classes
(`TauCeti.IsAdaptedPseudoGradient.exists_isRepresenting_of_subsingleton_units_sphereHeight`).

The theorems on the DG Morse complex of the sphere take a twisting chain system `S` together with a
class `μ` of `L(p, q)`, represented by the chain of `S` from the north to the south pole and
generating the local homology of `L(p, q)` at some trajectory `t`: the fibration theorem
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`), its form
with the cell chain system of the sphere, the computation of the DG Morse homology with
coefficients in the loop chains, the characterization of the classes living over the fundamental
class and the comparison of the index spectral sequence with the Serre spectral sequence. The
fundamental classes provide these data
(`TauCeti.IsAdaptedPseudoGradient.exists_isRepresentingChain_and_span_eq_top_sphereHeight`): the
trajectory space `L(p, q)` is not empty, since every point off the poles lies on a trajectory from
the north to the south pole (`TauCeti.IsAdaptedPseudoGradient.exists_sphereHeightSweep_eq`), and a
fundamental class generates the local homology at each of its points.

So, with these coefficients, the fibration theorem for the height function of the sphere holds for
a twisting chain system chosen on the trajectory spaces themselves, with no hypothesis on chains:
for every map `θ` homotopic to the identity sending the poles to the base point, some twisting
chain system makes the Morse fibration comparison `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` a
quasi-isomorphism for every map `p' : Z → Sⁿ` (`TauCeti.IsAdaptedPseudoGradient.`
`exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight`), the chain
system representing the fundamental classes. Such a map `θ` exists by
`Set.Finite.exists_homotopicRel_id_apply_eq`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_isRepresenting_of_subsingleton_units_sphereHeight`: the fundamental classes of the
  trajectory spaces of the height function are represented by a twisting chain system, in every
  dimension, when `1` is the only unit.
* `exists_isRepresentingChain_and_span_eq_top_sphereHeight`: the chain from the north to the south
  pole of such a chain system represents a class generating the local homology of `L(p, q)` at a
  trajectory, the hypothesis of the theorems on the DG Morse complex of the sphere.
* `exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight`: the
  fibration theorem for the height function of the sphere, with a twisting chain system on the
  trajectory spaces and no hypothesis on chains.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 7
  (Theorem 7.2.1).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* A. Hatcher, *Algebraic Topology*, Section 3.3, the mod `2` fundamental class.
-/

public section

noncomputable section

open Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Representing chain systems of the fundamental classes -/

section Representing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E] {v : sphere (0 : E) 1}
  {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type} [Countable ι] {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 n) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 n) (sphereHeight v))] (k : Type) [CommRing k] [Subsingleton kˣ]
include hdense

/-- **Representing chain systems of the fundamental classes on the sphere.** For every
pseudo-gradient adapted to the height function on `Sⁿ`, and coefficients in a commutative ring
`k` whose only unit is `1`, such as `ZMod 2`, every trajectory space `L(x, y)` with
`ind y < ind x` has its fundamental class `μ x y` relative to the boundary, and some twisting
chain system represents these classes, in every dimension. -/
theorem exists_isRepresenting_of_subsingleton_units_sphereHeight :
    ∃ μ : ∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ) -
            manifoldMorseIndex (𝓡 n) (sphereHeight v) y - 1).toNat,
      (∀ x y : criticalPoints (𝓡 n) (sphereHeight v),
        manifoldMorseIndex (𝓡 n) (sphereHeight v) y <
          manifoldMorseIndex (𝓡 n) (sphereHeight v) x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints (𝓡 n) (sphereHeight v) ↦
            (manifoldMorseIndex (𝓡 n) (sphereHeight v) x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints (𝓡 n) (sphereHeight v) ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  hX.isMorseSmale_sphereHeight.exists_isRepresenting_of_subsingleton_units_of_forall_eq_empty
    (isMorse_sphereHeight v) hc hdense k fun x y _ ↦
      hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 y.property)

end Representing

/-! ### The hypotheses of the theorems on the DG Morse complex of the sphere -/

/-- A representing chain of a fundamental class relative to `A` represents a fundamental class
relative to any set equal to `A`, in any degree equal to its own. -/
private theorem exists_isRepresentingChain_isFundamentalClassRel_of_eq {k : Type} [CommRing k]
    {Y : TopCat.{0}} {A A' : Set Y} (hA : A = A') {d d' : ℕ} (hd : d = d')
    {a : normalizedCubicalChainAlgebra Y k}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology d}
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) :
    ∃ μ' : ((TopPair.ofSubset A').cubicalChainComplex k).homology d',
      IsRepresentingChain a μ' ∧ IsFundamentalClassRel μ' := by
  subst hA hd
  exact ⟨μ, ha, hμ⟩

section Poles

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v) (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
include hp hq hdense

omit [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] in
/-- The space `L(p, q)` of trajectories from the north to the south pole is not empty: every point
of the equator lies on such a trajectory. -/
private theorem nonempty_morseBrokenTrajectorySpace_sphereHeight :
    Nonempty (hX.morseBrokenTrajectorySpace c p q) := by
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range (sphereHeight v) := by
    rw [range_sphereHeight (n := m + 2) (by omega)]
    exact ⟨by norm_num, by norm_num⟩
  have hdense' : Ioo (sphereHeight v (-v)) (sphereHeight v v) ⊆ closure (range c) := by
    simpa only [hp, hq] using hdense p q
  obtain ⟨⟨-, w⟩, -⟩ := hX.exists_sphereHeightSweep_eq hdense'
    (sphereHeight_mem_Ioo_iff.1 (by rw [hx]; exact ⟨by norm_num, by norm_num⟩))
  rw [hp, hq]
  exact ⟨w⟩

/-- **The data of a fundamental class of `L(p, q)`.** Let `S` be a twisting chain system on the
trajectory spaces of the height function on `Sⁿ`, `n = m + 2`, representing classes `μ` with
`μ p q` a fundamental class of `L(p, q)` relative to its (empty) boundary. Then the chain of `S`
from the north to the south pole represents a class of `H_{m+1}(L(p, q), L(p, q) ∖ L°(p, q))`, the
homology relative to the complement of the unbroken trajectories, which generates the local
homology of `L(p, q)` at some unbroken trajectory `t`. These are the hypotheses on `S` of the
theorems on the DG Morse complex of the sphere, such as the fibration theorem
(`TauCeti.IsAdaptedPseudoGradient.`
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`). -/
theorem exists_isRepresentingChain_and_span_eq_top_sphereHeight
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    {μ : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ) -
          manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) y - 1).toNat}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
        TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hμ : IsFundamentalClassRel (μ p q)) :
    ∃ μ' : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
          hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1),
      IsRepresentingChain (S.chain p q) μ' ∧
        ∃ t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ,
          (k ∙ localHomologyRestriction (ModuleCat.of k k)
            (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
              ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ')) = ⊤ := by
  have hind : manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q <
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p := by
    rw [hp, hq, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
    omega
  obtain ⟨μ', hμ'S, hμ'⟩ := exists_isRepresentingChain_isFundamentalClassRel_of_eq
    (A' := (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
      hX.morseBrokenTrajectorySpace c p q))ᶜ) (d' := m + 1)
    (by rw [Subtype.range_coe, compl_compl])
    (by rw [hp, hq, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
        omega)
    ((TwistingChainSystem.isRepresenting_iff S μ).1 hS p q (by exact_mod_cast hind)) hμ
  -- Every trajectory is unbroken, and some trajectory exists.
  obtain ⟨w⟩ := nonempty_morseBrokenTrajectorySpace_sphereHeight hp hq hX hdense
  have hw : w ∈ (hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ := by
    rw [hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property), compl_empty]
    exact mem_univ w
  exact ⟨μ', hμ'S, ⟨w, hw⟩, (isFundamentalClassRel_compl_range_iff μ').1 hμ' ⟨w, hw⟩⟩

/-- **The fibration theorem for the height function of the sphere, with no hypothesis on chains**
(Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, for `B = Sⁿ`, `n = m + 2`). Let `p` and `q`
be the north and south poles, as critical points, `θ` a map homotopic to the identity sending them
to the pole `b = spherePolePoint h` of the two-cell decomposition, and `k` a commutative ring whose
only unit is `1`, such as `ZMod 2`. Then some twisting chain system `S` on the trajectory spaces,
with the cell chain system `TauCeti.IsAdaptedPseudoGradient.sphereHeightCellChainSystem` over it,
makes the Morse fibration comparison `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` a quasi-isomorphism for every
map `p' : Z → Sⁿ` and every CW structure on the sphere: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_sphereHeight
    [Countable κ] [Subsingleton kˣ]
    {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
    (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
    (hθh : θ.Homotopic (ContinuousMap.id _)) (K : Type*) :
    ∃ S : TwistingChainSystem
        (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
          (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) k,
      ∀ {W : Set (sphere (0 : EuclideanSpace ℝ ι) 1)} [Topology.CWComplex W], W = univ →
      ∀ (_ : ∀ (n : ℕ) (j : Topology.RelCWComplex.cell W n),
          MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)
            (Topology.RelCWComplex.map n j 0))
        {Z : Type} [TopologicalSpace Z] {p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)}
        (u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
          cubicalChainModule (MooreReplacement.Fiber p' (spherePolePoint h))
            (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k)
        (w : cubicalChainModule (MooreReplacement p') K k),
        RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
              (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u = 0 →
        hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
            hdense hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u =
          cubicalChainModuleDifferential (MooreReplacement p') K k w →
        ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
            (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
              (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u' =
              u ∧
          hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
              hdense hθ K (hX.sphereHeightCellChainSystem hc hdense hq S) p' u' +
            cubicalChainModuleDifferential (MooreReplacement p') K k w' = w := by
  obtain ⟨μ, hμ, S, hS⟩ := exists_isRepresenting_of_subsingleton_units_sphereHeight hX hc hdense k
  have hind : manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q <
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p := by
    rw [hp, hq, manifoldMorseIndex_sphereHeight_self, manifoldMorseIndex_sphereHeight_neg]
    omega
  obtain ⟨μ', hμ'S, t, hμ'⟩ :=
    exists_isRepresentingChain_and_span_eq_top_sphereHeight hp hq hX hc hdense hS (hμ p q hind)
  refine ⟨S, fun hW τ ↦ ?_⟩
  intro Z _ p' u w hu hw
  exact
   exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeightCellChainSystem
    hp hq h hX hc hdense hθ S K hθh hμ'S t hμ' hW τ u w hu hw

end Poles

end IsAdaptedPseudoGradient

end TauCeti
