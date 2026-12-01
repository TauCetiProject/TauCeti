/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Augmentation
public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution.Homologous
public import TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Basic

/-!
# The path-loop fibration of the sphere in DG Morse homology

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, of a Euclidean space, with its maximum at the north pole `v` and its minimum at
the south pole `-v`, and let `S` be a twisting chain system on its trajectory spaces. Evaluate the
trajectories into the Moore loops of `Sⁿ` at the pole `b` of its CW structure through a map
`θ : Sⁿ → Sⁿ` sending both critical points to `b`, as in the construction of Barraud and Cornea
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`). With two critical points the
Barraud–Cornea cocycle has a single entry, the push-forward `x'` of the chain of `S` on the
trajectory space `L(v, -v) ≅ Sⁿ⁻¹`, an `(n - 1)`-cycle of the loops
(`TauCeti.IsAdaptedPseudoGradient.cubicalChainDifferential_chain_sphereHeight_eq_zero`).

Take as coefficients the chains `C_*(Ω_b Sⁿ; k)` on the Moore loops, a right DG module over
themselves: the DG local system of the path fibration `P_b Sⁿ → Sⁿ`, whose total space is
contractible. Its twisted complex is the free module of a cell attached along `x'`. Brown's cocycle
of the sphere attaches its top cell along the attaching cycle `x` of the CW structure
(`TauCeti.sphereAttachingChain`), and its module resolves `k`
(`TauCeti.exists_sphereCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`). The
resolution criterion only sees the class of the attaching cycle up to a unit
(`TauCeti.exists_cycleCellCocycle_differential_eq_of_eq_smul_add`). So as soon as `x'` is
homologous to `a x` for a unit `a` of `k`, every cycle of the DG Morse complex with coefficients
in `C_*(Ω_b Sⁿ; k)` whose coefficient of the south pole has augmentation zero is a boundary
(`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add`).
The entry `x'` has positive dimension, so its augmentation vanishes, and with it the augmentation
of the south-pole coefficient of every boundary; the unit `1 ⊗ (-v)` is a cycle on which it is
`1`. Hence the DG Morse homology `H_*(Sⁿ; C_*(Ω_b Sⁿ))` is `k` in degree `0`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight`) and
vanishes in every other degree
(`TauCeti.IsAdaptedPseudoGradient.isZero_dgMorseComplex_loopChain_homology_sphereHeight`): the
homology of the contractible total space of the path fibration
(`TauCeti.TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation` is the general
statement for a generator of minimal index). With the loops acting trivially, the twisted complex
of Brown's cocycle of the sphere computes `H_*(Sⁿ) ⊗ H_*(Ω_b Sⁿ)` instead
(`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv`), which is not the homology of a point.

The cycles of dimension `n - 1` of the loops are multiples of `x` up to boundaries
(`TauCeti.exists_smul_sphereAttachingChain_add_cubicalChainDifferential_eq`), so `x'` is always
homologous to `a x` for some scalar `a`
(`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
What the hypothesis asks is that `a` be a unit. This compares the evaluated fundamental cycle of the
trajectory space `L(v, -v) ≅ Sⁿ⁻¹` with the attaching cycle of the top cell: when `θ` is homotopic
to the identity and `S` represents a fundamental class, both represent, up to sign, the Hurewicz
image of the adjoint of a map `Sⁿ → Sⁿ` of degree one. That comparison is not made here.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`:
  the entry of the Barraud–Cornea cocycle is a multiple of the attaching cycle up to a boundary.
* `TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add`:
  when the entry of the Barraud–Cornea cocycle is homologous to a unit multiple of the attaching
  cycle, every cycle of the DG Morse complex of the sphere with coefficients in the chains on its
  Moore loops whose coefficient of the south pole has augmentation zero is a boundary (the
  vanishing half of the homology of a point).
* `TauCeti.IsAdaptedPseudoGradient.isZero_dgMorseComplex_loopChain_homology_sphereHeight`,
  `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight`: under the
  same hypothesis, the DG Morse homology of the sphere with coefficients in the chains on its Moore
  loops is `k` in degree `0` and vanishes in every other degree.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v)
include hp hq

/-- The two poles are the only critical points of the height function. -/
private theorem eq_or_eq_of_coe_eq (z : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    z = p ∨ z = q := by
  have hz : (z : sphere (0 : EuclideanSpace ℝ ι) 1) ∈ ({v, -v} : Set _) :=
    criticalPoints_sphereHeight (n := m + 2) v ▸ z.property
  rcases hz with hz | hz
  · exact Or.inl (Subtype.ext (hz.trans hp.symm))
  · exact Or.inr (Subtype.ext ((mem_singleton_iff.1 hz).trans hq.symm))

omit hq in
private theorem manifoldMorseIndex_eq_of_coe_eq_self :
    (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) p : ℤ) = m + 2 := by
  rw [hp, manifoldMorseIndex_sphereHeight_self]
  omega

omit hp in
private theorem manifoldMorseIndex_eq_of_coe_eq_neg :
    (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q : ℤ) = 0 := by
  rw [hq, manifoldMorseIndex_sphereHeight_neg, Nat.cast_zero]

omit hp in
/-- The south pole has the minimal index `0`. -/
private theorem manifoldMorseIndex_le_of_coe_eq_neg
    (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) q : ℤ) ≤
      manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x := by
  rw [manifoldMorseIndex_eq_of_coe_eq_neg hq]
  exact Int.natCast_nonneg _

variable (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)

/-- The entry of the Barraud–Cornea cocycle of the height function from the north to the south
pole is an `(m + 1)`-chain of the loops of `Sⁿ`, `n = m + 2`. -/
private theorem barraudCorneaCocycle_m_mem_sphereHeight :
    (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q ∈
      cubicalChainGrading (MooreLoopSpace _ (spherePolePoint h)) k (-((m + 1 : ℕ) : ℤ)) := by
  have hmem := (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).mem_graded p q
  rwa [manifoldMorseIndex_eq_of_coe_eq_self hp, manifoldMorseIndex_eq_of_coe_eq_neg hq,
    show (0 : ℤ) - (m + 2) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at hmem

/-- **The entry of the Barraud–Cornea cocycle of the sphere is a multiple of the attaching cycle up
to a boundary.** For the height function on `Sⁿ`, `n = m + 2`, with north pole `p` and south pole
`q`, the entry of the Barraud–Cornea cocycle at `(p, q)`, a cycle of dimension `n - 1` of the loops
at the pole, is `a x + d y` for a scalar `a` and the attaching cycle `x` of the top cell
(`TauCeti.sphereAttachingChain`). -/
theorem exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m :
    ∃ (a : k) (y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k),
      a • sphereAttachingChain h k +
          cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y =
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q :=
  exists_smul_sphereAttachingChain_add_cubicalChainDifferential_eq h k
    (barraudCorneaCocycle_m_mem_sphereHeight hp hq h hX hc hdense hθ S)
    (TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S) (eq_or_eq_of_coe_eq hp hq))

/-- **Cycles of the DG Morse complex of the sphere with coefficients in the chains on its Moore
loops whose south-pole coefficient has augmentation zero are boundaries**, once the entry of the
Barraud–Cornea cocycle is homologous to a unit multiple of the attaching cycle. Let `p` and `q` be
the north and south poles of the height function on `Sⁿ`, `n = m + 2`, as critical points, `θ` a
map sending them to the pole `b` of the CW structure, and suppose that the entry of the
Barraud–Cornea cocycle of `S` at `(p, q)` is `a x + d y` for a unit `a` of `k` and the attaching
cycle `x` of the top cell (`TauCeti.sphereAttachingChain`); some scalar `a` always works
(`TauCeti.IsAdaptedPseudoGradient.exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m`).
Then every cycle `u` of the DG Morse complex with coefficients in `C_*(Ω_b Sⁿ; k)`, the DG local
system of the path fibration of `Sⁿ`, whose coefficient of the south pole has augmentation zero is
a boundary. This is the vanishing half of `H_*(Sⁿ; C_*(Ω_b Sⁿ)) ≅ k`, the homology of the
contractible total space; the homology itself is computed in
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight`. -/
theorem exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add {a : k} (ha : IsUnit a)
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y)
    {u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →
      loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hu : twistedDifferential (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m
      (cubicalChainGrading (MooreLoopSpace _ (spherePolePoint h)) k)
      (cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k) u = 0)
    (hε : loopChainAugmentation _ (spherePolePoint h) k (u q) = 0) :
    ∃ w, twistedDifferential (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m
      (cubicalChainGrading (MooreLoopSpace _ (spherePolePoint h)) k)
      (cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k) w = u := by
  have hx := barraudCorneaCocycle_m_mem_sphereHeight hp hq h hX hc hdense hθ S
  exact exists_twistedDifferential_eq_of_cycleCellCocycle _ (eq_or_eq_of_coe_eq hp hq)
    (by rw [manifoldMorseIndex_eq_of_coe_eq_self hp, manifoldMorseIndex_eq_of_coe_eq_neg hq]; omega)
    hx
    (fun _ hu' hε' ↦ exists_cycleCellCocycle_differential_eq_of_eq_smul_add
      (loopChainAugmentation_sphereAttachingChain h k)
      (fun _ _ hβ hw ↦ exists_cubicalChainDifferential_eq_of_eq_mul_sphereAttachingChain h k hβ hw)
      (fun _ hα hεα ↦ exists_mul_sphereAttachingChain_add_cubicalChainDifferential_eq h k hα hεα)
      ha hx _ hS hu' hε')
    hu hε

/-! ### The homology of a point -/

/-- The DG local system of the path fibration of `Sⁿ` at the pole `b`: the chains `C_*(Ω_b Sⁿ; k)`
on the Moore loops, a right DG module over themselves by right multiplication. -/
local notation "𝓛" => DGRightModuleCat.of (IsDGAlgebra.isDGRightModule
  (loopChain_isDGAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k))

/-- The augmentation kills every entry of the Barraud–Cornea cocycle of the height function ending
at the south pole: the entry from the north pole is a chain of the loops of positive dimension,
and the diagonal entry vanishes. -/
private theorem loopChainAugmentation_barraudCorneaCocycle_m_sphereHeight
    (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)) :
    loopChainAugmentation _ (spherePolePoint h) k
      ((hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m x q) = 0 := by
  rcases eq_or_eq_of_coe_eq hp hq x with rfl | rfl
  · exact (loopChainAugmentation _ (spherePolePoint h) k).map_eq_zero_of_mem_ne_zero
      (barraudCorneaCocycle_m_mem_sphereHeight hp hq h hX hc hdense hθ S) (by omega)
  · rw [TwistingCocycle.m_self, map_zero]

/-- **The DG Morse homology of the sphere with coefficients in the chains on its Moore loops
vanishes outside degree `0`**, once the entry of the Barraud–Cornea cocycle is homologous to a unit
multiple of the attaching cycle. Let `p` and `q` be the north and south poles of the height
function on `Sⁿ`, `n = m + 2`, as critical points, `θ` a map sending them to the pole `b` of the CW
structure, and suppose that the entry of the Barraud–Cornea cocycle of `S` at `(p, q)` is
`a x + d y` for a unit `a` of `k` and the attaching cycle `x` of the top cell
(`TauCeti.sphereAttachingChain`). Then the DG Morse homology with coefficients in `C_*(Ω_b Sⁿ; k)`,
the DG local system of the path fibration of `Sⁿ`, vanishes in every degree `j ≠ 0`. With the
degree-`0` computation
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight`), it is the
homology of the contractible total space of the path fibration. -/
theorem isZero_dgMorseComplex_loopChain_homology_sphereHeight {a : k}
    (ha : IsUnit a)
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y)
    {j : ℤ} (hj : j ≠ 0) :
    IsZero ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homology j) := by
  rw [dgMorseComplex_def]
  exact TwistingCocycle.isZero_twistedCochainComplex_homology_of_augmentation
    (loopChainAugmentation _ _ k) _
    (fun _ hu hε ↦ exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add hp hq h hX hc hdense
      hθ S ha hS hu hε)
    (by rwa [manifoldMorseIndex_eq_of_coe_eq_neg hq, add_zero])

/-- **The DG Morse homology of the sphere with coefficients in the chains on its Moore loops is `k`
in degree `0`**, once the entry of the Barraud–Cornea cocycle is homologous to a unit multiple of
the attaching cycle, as in
`TauCeti.IsAdaptedPseudoGradient.isZero_dgMorseComplex_loopChain_homology_sphereHeight`.
The class of a cycle `u` goes to the augmentation of its coefficient of the south pole
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight_homologyπ`),
which is `1` on the cycle `1 ⊗ (-v)`. -/
def dgMorseComplexLoopChainHomologyZeroEquivSphereHeight {a : k} (ha : IsUnit a)
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y) :
    (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homology 0 ≃ₗ[k] k :=
  -- The DG Morse complex is the twisted complex of the Barraud–Cornea cocycle
  -- (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_def`, which holds by `rfl`).
  TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation (loopChainAugmentation _ _ k)
    (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S)
    (manifoldMorseIndex_le_of_coe_eq_neg hq)
    (loopChainAugmentation_barraudCorneaCocycle_m_sphereHeight hp hq h hX hc hdense hθ S)
    (fun _ hu hε ↦ exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add hp hq h hX hc hdense
      hθ S ha hS hu hε)
    (by rw [manifoldMorseIndex_eq_of_coe_eq_neg hq, add_zero])

/-- The equivalence
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexLoopChainHomologyZeroEquivSphereHeight` sends the
class of a cycle `z` to the augmentation of the coefficient of the south pole of its vector. The
vector of `z` is read through `TauCeti.twistedCochainComplexXEquiv`, since the DG Morse complex is
the twisted complex of the Barraud–Cornea cocycle by definition
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_def`, which holds by `rfl`). -/
@[simp]
theorem dgMorseComplexLoopChainHomologyZeroEquivSphereHeight_homologyπ {a : k} (ha : IsUnit a)
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y)
    (z : (hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).cycles 0) :
    dgMorseComplexLoopChainHomologyZeroEquivSphereHeight hp hq h hX hc hdense hθ S ha hS
        ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).homologyπ 0 z) =
      loopChainAugmentation _ (spherePolePoint h) k
        ((twistedCochainComplexXEquiv
          (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).mem_graded
          (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).twisting
          (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra _ (spherePolePoint h) k)) 0
          ((hX.dgMorseComplex (isMorse_sphereHeight v) hdense hθ hc S 𝓛).iCycles 0 z) :
            criticalPoints (𝓡 (m + 2)) (sphereHeight v) →
              loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k) q) :=
  -- As in `dgMorseComplexLoopChainHomologyZeroEquivSphereHeight`, the DG Morse complex unfolds to
  -- the twisted complex of the Barraud–Cornea cocycle
  -- (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex_def`, which holds by `rfl`).
  TwistingCocycle.twistedCochainComplexHomologyEquivOfAugmentation_homologyπ _ _ _ _ _ _ z

end IsAdaptedPseudoGradient

end TauCeti
