/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Aspherical.Prod
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.GroupAlgebra
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.Torus
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing

/-!
# The fibration comparison of the DG Morse complex over a product with a circle and over the torus

Over an aspherical base, the fibration theorem of Barraud, Damian, Humilière and Oancea for the
DG Morse complex reduces to one algebraic statement: the twisted complex over the group ring
`R[π₁]` of the degree-zero truncation of the Barraud–Cornea cocycle is *acyclic away from the
minimum*, every cycle whose coefficient at the minimum has augmentation zero being a boundary (in
the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`). That
statement passes to products (`IsMorseSmale.exists_twistedDifferential_barraudCorneaCocycle_prod_eq`
in the same namespace), and it holds for the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, for the integral representing chain systems, which give each trajectory its sign
(`exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_trajectorySign`).
This file puts the two together.

* **A product with a circle.** Let `f` be a Morse function on a compact boundaryless manifold `M`
  with a Morse–Smale adapted pseudo-gradient, `θ₁ : M → Y₁` a map sending its critical points to
  `y₁`, and `θ₂` a self-map of the circle homotopic to the identity relative to `0` sending the
  critical points of the cosine to `0`. For the separated sum `f ∘ Prod.fst + circleCos ∘ Prod.snd`
  on `M × S¹`, with chain systems giving each trajectory its sign for product orientations, the
  twisted complex over `R[π₁(Y₁ × S¹)]` is acyclic away from `(q₁, π)` as soon as that of `f` is
  acyclic away from `q₁`
  (`IsMorseSmale.exists_twistedDifferential_barraudCorneaCocycle_prod_circleCos_eq`). So when `Y₁`
  is aspherical and `q₁` is the unique minimum of `f`, the Morse fibration comparison of every map
  `p : Z → Y₁ × S¹` is a quasi-isomorphism
  (`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos`, in the
  same namespace). No chain system on the circle factor is assumed: one is chosen, on levels of its
  own.
* **The torus.** For the separated sum of two cosines on the torus `T² = S¹ × S¹`, with `θ₁` and
  `θ₂` homotopic to the identity relative to `0`, a twisting chain system giving each trajectory its
  sign and a cell chain system whose chain at the minimum `(π, π)` is a fundamental chain make the
  Morse fibration comparison of every map `p : Z → T²` a quasi-isomorphism, over every commutative
  ring:
  `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos_prod_circleCos`.
  Over every commutative ring, `ℤ` included, the critical points of the torus have Morse indices
  differing by at most two, so a twisting chain system with the signs that represents fundamental
  classes of the trajectory spaces exists; this is packaged with the quasi-isomorphism for every
  chain system with the signs in
  `exists_twistingChainSystem_and_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`.
  Over a commutative ring whose only unit is `1`, such as `ZMod 2`, such chain systems exist: the
  critical points of the torus have Morse index at most two, so its trajectory spaces carry
  representing chain systems with the signs, and its Latour cells carry representing cell chain
  systems (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`). This gives
  the fibration theorem over the torus with no hypothesis on chains
  (`exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`):
  the DG Morse homology of `T²` with coefficients in the chains on the fibre of the Moore-path
  replacement of `p` is the homology of its total space.

Over the integers the twisting chain systems with the signs exist on the torus as well
(`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign`), but integral
representing cell chain systems on its Latour cells are not constructed here, so over `ℤ` the
cell chain system remains a hypothesis. The levels `c` on which the torus theorems record the
trajectories exist for every Morse function on a compact manifold (`TauCeti.IsMorse.exists_levels`),
and the circle factors above take theirs from there.

The lemmas named without namespace above are in the namespace `TauCeti.IsAdaptedPseudoGradient`.
The finiteness of the critical points of the separated sum of two cosines is the instance
`TauCeti.fintypeCriticalPointsCircleCosCompFstAddCircleCosCompSnd`, in
`TauCeti.Geometry.Manifold.Morse.Examples.Circle.Torus`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_twistedDifferential_barraudCorneaCocycle_prod_circleCos_eq`: the twisted complex over
  the group ring of `M × S¹` is acyclic away from the minimum when that of `M` is.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos`: the
  fibration theorem over `Y₁ × S¹` for an aspherical `Y₁`.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos_prod_circleCos`:
  the fibration theorem over the torus, for chain systems with the signs and a fundamental chain at
  the minimum, over every commutative ring.
*
  `exists_twistingChainSystem_and_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`:
  a representing twisting chain system with the signs exists on the torus over every commutative
  ring, and every chain system with the signs gives the fibration theorem over the torus.
* `exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`:
  the fibration theorem over the torus with no hypothesis on chains, over a commutative ring whose
  only unit is `1`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold Real

namespace TauCeti

local instance morseDGAsphericalTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsMorseSmale

section GroupAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {hX : IsAdaptedPseudoGradient f X}
  (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX' : IsAdaptedPseudoGradient circleCos X') (𝔬' : MorseOrientation circleCos X')
  {Y₁ : Type} [TopologicalSpace Y₁] {θ₁ : C(M, Y₁)}
  {θ₂ : C(AddCircle (2 * π), AddCircle (2 * π))} {y₁ : Y₁} {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd))]
  {ι₁ ι : Type*} {c₁ : ι₁ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) y)
      ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₂ x = 0)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : M × AddCircle (2 * π)) = (y₁, 0))
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)),
    c i ≠ (f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x)
  {ind₁ : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {ind : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd) → ℤ}
  (hind₁ : ∀ x, ind₁ x = manifoldMorseIndex 𝓘(ℝ, E) f x)
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
    (x : M × AddCircle (2 * π)))
  (S₁ : TwistingChainSystem ind₁ (hX.morseBrokenTrajectorySpaceComp hc₁) R)
  (S : TwistingChainSystem ind ((hX.prod hX').morseBrokenTrajectorySpaceComp hc) R)

include hXs hθ₂ hind₁ hind in
/-- **The twisted complex over the group ring of a product with a circle is acyclic away from the
minimum when that of the first factor is.** Let `θ₂` be a self-map of the circle homotopic to the
identity relative to `0` and sending the critical points of the cosine to `0`. Let the chain
systems `S₁` and `S` of `f` and of the separated sum `f ∘ Prod.fst + circleCos ∘ Prod.snd` be
graded by the Morse index and give each trajectory of index difference one its sign, for
orientations `𝔬` and `𝔬'` of the unstable manifolds of `f` and of the cosine and the product
orientations `𝔬.prod 𝔬'`. If the twisted complex over `R[π₁(Y₁, y₁)]` of the truncated cocycle of
`f` is acyclic away from `q₁`, then every cycle of the twisted complex over
`R[π₁(Y₁ × S¹, (y₁, 0))]` of the truncated cocycle of the product whose coefficient at `(q₁, π)`
has augmentation zero is a boundary. -/
theorem exists_twistedDifferential_barraudCorneaCocycle_prod_circleCos_eq
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0})
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
          (x : M × AddCircle (2 * π)) =
        manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
          (y : M × AddCircle (2 * π)) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hX').trajectorySign
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).orientation y) hxy
          ((hXs.prod (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ))).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) (hdense x y) hxy w))
    {q₁ : criticalPoints 𝓘(ℝ, E) f}
    (hres₁ : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y₁ y₁),
      twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₁ y₁) (v q₁) = 0 →
        ∃ w, twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 w = v)
    (v : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd) →
      MonoidAlgebra R (FundamentalGroup (Y₁ × AddCircle (2 * π)) (y₁, 0)))
    (hv : twistedDifferential (((hX.prod hX').barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc S).map
          (loopChainToGroupAlgebraDGAlgHom (Y₁ × AddCircle (2 * π)) (y₁, 0) R)).m
        (trivialGrading R (MonoidAlgebra R (FundamentalGroup (Y₁ × AddCircle (2 * π)) (y₁, 0))))
        0 v = 0)
    (hvq : MonoidAlgebra.augmentation R (FundamentalGroup (Y₁ × AddCircle (2 * π)) (y₁, 0))
      (v ((criticalPointsCompFstAddCompSndEquiv f circleCos hX.mdifferentiable
        hX'.mdifferentiable).symm (q₁, circleCosMinCrit))) = 0) :
    ∃ w, twistedDifferential (((hX.prod hX').barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc S).map
          (loopChainToGroupAlgebraDGAlgHom (Y₁ × AddCircle (2 * π)) (y₁, 0) R)).m
        (trivialGrading R (MonoidAlgebra R (FundamentalGroup (Y₁ × AddCircle (2 * π)) (y₁, 0))))
        0 w = v := by
  -- A representing chain system of the circle, on levels of its own.
  obtain ⟨ι₂, -, c₂, hc₂, hdense₂⟩ := isMorse_circleCos.exists_levels
  have hYs := hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
  obtain ⟨S₂, hS₂⟩ := hX'.exists_twistingChainSystem_circleCos hdense₂ hc₂ (R := R) 𝔬'
  obtain ⟨r, hr₁, hr₂⟩ := hX'.exists_zeroEquiv_chain_circleCos_eq hdense₂ hc₂ 𝔬' S₂ hS₂
  exact hXs.exists_twistedDifferential_barraudCorneaCocycle_prod_eq hYs hf isMorse_circleCos 𝔬 𝔬'
    hdense₁ hdense₂ hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ (fun _ ↦ rfl) hind S₁ S₂ S hS₁
    (fun hxy w ↦ hS₂ _ _ hxy w) hS hres₁
    (fun y ↦ by
      rw [TwistingCocycle.m_eq_zero_of_le _ ((eq_circleCosMaxCrit_or_eq_circleCosMinCrit y).elim
        (fun h ↦ h ▸ by simp) fun h ↦ h ▸ le_rfl), map_zero])
    (fun x ↦ by
      rcases eq_circleCosMaxCrit_or_eq_circleCosMinCrit x with rfl | rfl
      · exact hX'.loopChainAugmentation_barraudCorneaCocycle_m_circleCos hdense₂ hθ₂ hc₂ S₂ hr₁ hr₂
      · rw [TwistingCocycle.m_self, map_zero])
    (fun _ ↦
      exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_trajectorySign
        hX' hdense₂ hθ₂ hc₂ hθ₂' 𝔬' S₂ fun hxy w ↦ hS₂ _ _ hxy w)
    v hv hvq

end GroupAlgebra

section Brown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {hX : IsAdaptedPseudoGradient f X}
  (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  {X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX' : IsAdaptedPseudoGradient circleCos X') (𝔬' : MorseOrientation circleCos X')
  {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] {θ₁ : C(M, Y₁)}
  {θ₂ : C(AddCircle (2 * π), AddCircle (2 * π))} {y₁ : Y₁} {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd))]
  {ι₁ : Type*} {ι : Type} [Countable ι] {c₁ : ι₁ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) y)
      ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₂ x = 0)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : M × AddCircle (2 * π)) = (y₁, 0))
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)),
    c i ≠ (f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x)
  {ind₁ : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {ind : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd) → ℤ}
  (hind₁ : ∀ x, ind₁ x = manifoldMorseIndex 𝓘(ℝ, E) f x)
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
    (x : M × AddCircle (2 * π)))
  (S₁ : TwistingChainSystem ind₁ (hX.morseBrokenTrajectorySpaceComp hc₁) R)
  (S : TwistingChainSystem ind ((hX.prod hX').morseBrokenTrajectorySpaceComp hc) R)
  (K : Type*) (Γ : CellChainSystem ((hX.prod hX').morseLatourCellComp hc) S)
  {W : Set (Y₁ × AddCircle (2 * π))} [CWComplex W]

include hXs hθ₂ hind₁ hind in
/-- **Brown's theorem for the Morse fibration comparison over the product of an aspherical space
with a circle.** Suppose that `Y₁` is aspherical at `y₁`, that `q₁` is the unique critical point
of index `0` of `f`, and that `θ₂` is a self-map of the circle homotopic to the identity relative
to `0` sending the critical points of the cosine to `0`. Let the chain systems `S₁` and `S` of `f`
and of the separated sum `f ∘ Prod.fst + circleCos ∘ Prod.snd` be graded by the Morse index and
give each trajectory of index difference one its sign, for orientations `𝔬` and `𝔬'` of the
unstable manifolds and the product orientations `𝔬.prod 𝔬'`, and let the chain of the Latour cell
of the minimum `(q₁, π)` of the product in `Γ` represent a fundamental class `μ` of the cell
relative to its boundary. If the twisted complex over `R[π₁(Y₁, y₁)]` of the truncated cocycle of
`f` is acyclic away from `q₁`, then for every map `p : Z → Y₁ × S¹` whose Moore-path replacement
has its end points in a CW complex `W ⊆ Y₁ × S¹` containing the path component of `(y₁, 0)`, the
Morse fibration comparison of `p` is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. This holds over every
commutative ring `R`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos
    (hY₁ : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y₁ y₁))
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0})
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
          (x : M × AddCircle (2 * π)) =
        manifoldMorseIndex 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd)
          (y : M × AddCircle (2 * π)) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hX').trajectorySign
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable).orientation y) hxy
          ((hXs.prod (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ))).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) (hdense x y) hxy w))
    {q₁ : criticalPoints 𝓘(ℝ, E) f} (hq₁ : ∀ x, x ≠ q₁ → ind₁ q₁ < ind₁ x)
    (hres₁ : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y₁ y₁),
      twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₁ y₁) (v q₁) = 0 →
        ∃ w, twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 w = v)
    {μ : ((TopPair.ofSubset (X := TopCat.of ((hX.prod hX').morseLatourCell c
        ((criticalPointsCompFstAddCompSndEquiv f circleCos hX.mdifferentiable
          hX'.mdifferentiable).symm (q₁, circleCosMinCrit))))
      ((hX.prod hX').morseLatourCellBoundary c
        ((criticalPointsCompFstAddCompSndEquiv f circleCos hX.mdifferentiable
          hX'.mdifferentiable).symm (q₁, circleCosMinCrit)))).cubicalChainComplex R).homology 0}
    (hμ : IsFundamentalClassRel μ)
    (hΓ : IsRepresentingChain (Γ.chain
      ((criticalPointsCompFstAddCompSndEquiv f circleCos hX.mdifferentiable
        hX'.mdifferentiable).symm (q₁, circleCosMinCrit))) μ)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween (Y₁ × AddCircle (2 * π)) (y₁, 0) (map n j 0))
    (hW : pathComponent (y₁, 0) ⊆ W) {Z : Type} [TopologicalSpace Z]
    {p : C(Z, Y₁ × AddCircle (2 * π))} (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd) →₀
      cubicalChainModule (MooreReplacement.Fiber p (y₁, 0))
        (MooreLoopSpace (Y₁ × AddCircle (2 * π)) (y₁, 0)) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : ((hX.prod hX').barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc
          S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (y₁, 0))
        (MooreLoopSpace (Y₁ × AddCircle (2 * π)) (y₁, 0)) R) u = 0)
    (hw : (hX.prod hX').morseFibrationComparison
        (hXs.prod (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
        (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', ((hX.prod hX').barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc
          S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (y₁, 0))
          (MooreLoopSpace (Y₁ × AddCircle (2 * π)) (y₁, 0)) R) u' = u ∧
      (hX.prod hX').morseFibrationComparison
          (hXs.prod (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
          (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  -- A representing chain system of the circle, on levels of its own.
  obtain ⟨ι₂, -, c₂, hc₂, hdense₂⟩ := isMorse_circleCos.exists_levels
  have hYs := hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
  obtain ⟨S₂, hS₂⟩ := hX'.exists_twistingChainSystem_circleCos hdense₂ hc₂ (R := R) 𝔬'
  exact hXs.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod hYs hf
    isMorse_circleCos 𝔬 𝔬' hdense₁ hdense₂ hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ (fun _ ↦ rfl) hind
    S₁ S₂ S K Γ hY₁ (fun _ ↦ inferInstance) hS₁ (fun hxy w ↦ hS₂ _ _ hxy w) hS hq₁ hres₁
    (fun x hx ↦ by
      rw [(eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx]
      simp)
    (fun _ ↦
      exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_trajectorySign
        hX' hdense₂ hθ₂ hc₂ hθ₂' 𝔬' S₂ fun hxy w ↦ hS₂ _ _ hxy w)
    hμ hΓ τ hW hpW u w hu hw

end Brown

end IsMorseSmale

section Torus

variable {X₁ X₂ : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX₁ : IsAdaptedPseudoGradient circleCos X₁) (hX₂ : IsAdaptedPseudoGradient circleCos X₂)
  (𝔬₁ : MorseOrientation circleCos X₁) (𝔬₂ : MorseOrientation circleCos X₂)
  {θ₁ θ₂ : C(AddCircle (2 * π), AddCircle (2 * π))} {R : Type} [CommRing R]
  {ι : Type} [Countable ι] {c : ι → ℝ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd),
    Ioo ((circleCos ∘ Prod.fst + circleCos ∘ Prod.snd :
        AddCircle (2 * π) × AddCircle (2 * π) → ℝ) y)
      ((circleCos ∘ Prod.fst + circleCos ∘ Prod.snd :
        AddCircle (2 * π) × AddCircle (2 * π) → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₁ x = 0)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ₂ x = 0)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : AddCircle (2 * π) × AddCircle (2 * π)) = (0, 0))
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)),
    c i ≠ (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd :
      AddCircle (2 * π) × AddCircle (2 * π) → ℝ) x)
  {ind : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) → ℤ}
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
    (x : AddCircle (2 * π) × AddCircle (2 * π)))
  (S : TwistingChainSystem ind ((hX₁.prod hX₂).morseBrokenTrajectorySpaceComp hc) R)
  (K : Type*) (Γ : CellChainSystem ((hX₁.prod hX₂).morseLatourCellComp hc) S)

include hθ₁ hθ₂ hind in
/-- **The fibration theorem for the torus** (Barraud, Damian, Humilière and Oancea,
Theorem 7.2.1, for `B = T²`). Let `θ₁` and `θ₂` be self-maps of the circle homotopic to the
identity relative to `0` and sending the critical points of the cosine to `0`. Let the twisting
chain system `S` of the separated sum `circleCos ∘ Prod.fst + circleCos ∘ Prod.snd` on the torus be
graded by the Morse index and give each trajectory of index difference one its sign, for
orientations `𝔬₁` and `𝔬₂` of the unstable manifolds of the two cosines and the product
orientations `𝔬₁.prod 𝔬₂`, and let the chain of the Latour cell of the minimum `(π, π)` in `Γ`
represent a fundamental class `μ` of the cell relative to its boundary. Then for every map
`p : Z → T²` whose Moore-path replacement has its end points in a CW complex `W ⊆ T²` containing
the path component of `(0, 0)`, the Morse fibration comparison
`C_*(F'_{(0, 0)}) ⊗ ⟨Crit⟩ → C_*(Z')` is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. This holds over every
commutative ring `R`. -/
theorem
  exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos_prod_circleCos
    (hθ₁' : θ₁.HomotopicRel (ContinuousMap.id _) {0})
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0})
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
          (x : AddCircle (2 * π) × AddCircle (2 * π)) =
        manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
          (y : AddCircle (2 * π) × AddCircle (2 * π)) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX₁.prod hX₂).trajectorySign
          ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart x)
          ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart y)
          ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation x)
          ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation y) hxy
          (((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
            (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos
              (Module.finrank_self ℝ))).morseBrokenTrajectorySpaceEquivSlice
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos)
            (hdense x y) hxy w))
    {μ : ((TopPair.ofSubset (X := TopCat.of ((hX₁.prod hX₂).morseLatourCell c
        ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
          hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit))))
      ((hX₁.prod hX₂).morseLatourCellBoundary c
        ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
          hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit)))).cubicalChainComplex
        R).homology 0}
    (hμ : IsFundamentalClassRel μ)
    (hΓ : IsRepresentingChain (Γ.chain
      ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
        hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit))) μ)
    {W : Set (AddCircle (2 * π) × AddCircle (2 * π))} [CWComplex W]
    (τ : ∀ (n : ℕ) (j : cell W n),
      MoorePathBetween (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0) (map n j 0))
    (hW : pathComponent (0, 0) ⊆ W) {Z : Type} [TopologicalSpace Z]
    {p : C(Z, AddCircle (2 * π) × AddCircle (2 * π))}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) →₀
      cubicalChainModule (MooreReplacement.Fiber p (0, 0))
        (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : ((hX₁.prod hX₂).barraudCorneaCocycle
        (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc
          S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
        (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R) u = 0)
    (hw : (hX₁.prod hX₂).morseFibrationComparison
        ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
          (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
        (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense hθ K
        Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', ((hX₁.prod hX₂).barraudCorneaCocycle
        (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ hc
          S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
          (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R) u' = u ∧
      (hX₁.prod hX₂).morseFibrationComparison
          ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
            (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
          (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense hθ
          K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  -- A representing chain system of the first factor, on levels of its own.
  obtain ⟨ι₁, -, c₁, hc₁, hdense₁⟩ := isMorse_circleCos.exists_levels
  obtain ⟨S₁, hS₁⟩ := hX₁.exists_twistingChainSystem_circleCos hdense₁ hc₁ (R := R) 𝔬₁
  have hXs₁ := hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
  exact hXs₁.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos
    isMorse_circleCos 𝔬₁ hX₂ 𝔬₂ hdense₁ hdense hθ₁ hθ₂ hθ hc₁ hc (fun _ ↦ rfl) hind S₁ S K Γ
    (fun _ ↦ inferInstance) hθ₂' (fun hxy w ↦ hS₁ _ _ hxy w) hS
    (fun x hx ↦ by
      rw [(eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx]
      simp)
    (fun _ ↦
      exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_trajectorySign
        hX₁ hdense₁ hθ₁ hc₁ hθ₁' 𝔬₁ S₁ fun hxy w ↦ hS₁ _ _ hxy w)
    hμ hΓ τ hW hpW u w hu hw

include hθ₁ hθ₂ in
/-- **Brown's theorem for the Morse fibration comparison over the torus** (Barraud, Damian,
Humilière and Oancea, Theorem 7.2.1, for `B = T²`). Let `θ₁` and `θ₂` be self-maps of the circle
homotopic to the identity relative to `0` and sending the critical points of the cosine to `0`.
Then the separated sum `circleCos ∘ Prod.fst + circleCos ∘ Prod.snd` on `T² = S¹ × S¹` has a
chain system `S`, graded by the Morse index, that represents fundamental classes of the trajectory
spaces relative to their boundaries and gives each trajectory of index difference one its sign for
the product `𝔬₁.prod 𝔬₂` of orientations of the unstable manifolds of the two factors
(`IsMorseSmale.exists_isRepresenting_of_morseOrientation`, as the Morse indices on the surface `T²`
differ by at most two). This is the input that the construction of cell chain systems over `S`
asks for, over a ring whose only unit is `1`
(`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`). Moreover, for every
chain system `S` graded by the Morse index that gives each trajectory of index difference one its
sign for `𝔬₁.prod 𝔬₂`, the one above or any other, every cell chain system `Γ` over `S` whose chain
on the Latour cell of the minimum `(π, π)` represents a fundamental class `μ` of the cell relative
to its boundary, and every map `p : Z → T²` whose Moore-path
replacement has its end points in a CW complex `W ⊆ T²` containing the path component of `(0, 0)`,
the Morse fibration comparison of `p` is a quasi-isomorphism: every relative cycle `(u, w)`, with
`D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. This holds over every
commutative ring `R`, `ℤ` included. -/
theorem
  exists_twistingChainSystem_and_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos
    (hθ₁' : θ₁.HomotopicRel (ContinuousMap.id _) {0})
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0}) :
    (∃ S : TwistingChainSystem
        (fun x : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) ↦
          (manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (x : AddCircle (2 * π) × AddCircle (2 * π)) : ℤ))
        ((hX₁.prod hX₂).morseBrokenTrajectorySpaceComp hc) R,
      (∃ μ, TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, ℝ × ℝ)
              (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) ↦
            TopCat.of ((hX₁.prod hX₂).morseBrokenTrajectorySpace c x y))
          (ι := (hX₁.prod hX₂).morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ (hX₁.prod hX₂).morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
        ∀ x y : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd),
          manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
              (y : AddCircle (2 * π) × AddCircle (2 * π)) <
            manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
              (x : AddCircle (2 * π) × AddCircle (2 * π)) →
            IsFundamentalClassRel (μ x y)) ∧
      (∀ (x y : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd))
        (hxy : manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (x : AddCircle (2 * π) × AddCircle (2 * π)) =
          manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (y : AddCircle (2 * π) × AddCircle (2 * π)) + 1) (w),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          (hX₁.prod hX₂).trajectorySign
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart x)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart y)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation x)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation y) hxy
            (((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
                (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos
                  (Module.finrank_self ℝ))).morseBrokenTrajectorySpaceEquivSlice
              (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos)
              (hdense x y) hxy w))) ∧
    ∀ S : TwistingChainSystem
        (fun x : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) ↦
          (manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (x : AddCircle (2 * π) × AddCircle (2 * π)) : ℤ))
        ((hX₁.prod hX₂).morseBrokenTrajectorySpaceComp hc) R,
      (∀ (x y : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd))
        (hxy : manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (x : AddCircle (2 * π) × AddCircle (2 * π)) =
          manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (y : AddCircle (2 * π) × AddCircle (2 * π)) + 1) (w),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          (hX₁.prod hX₂).trajectorySign
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart x)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).chart y)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation x)
            ((𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable).orientation y) hxy
            (((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
                (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos
                  (Module.finrank_self ℝ))).morseBrokenTrajectorySpaceEquivSlice
              (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos)
              (hdense x y) hxy w)) →
      ∀ (K : Type*) (Γ : CellChainSystem ((hX₁.prod hX₂).morseLatourCellComp hc) S)
        {μ : ((TopPair.ofSubset (X := TopCat.of ((hX₁.prod hX₂).morseLatourCell c
            ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
              hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit))))
          ((hX₁.prod hX₂).morseLatourCellBoundary c
            ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
              hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit)))).cubicalChainComplex
            R).homology 0},
        IsFundamentalClassRel μ →
        IsRepresentingChain (Γ.chain
          ((criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
            hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit))) μ →
        ∀ {W : Set (AddCircle (2 * π) × AddCircle (2 * π))} [CWComplex W]
          (_ : ∀ (n : ℕ) (j : cell W n),
            MoorePathBetween (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0) (map n j 0)),
        pathComponent (0, 0) ⊆ W → ∀ {Z : Type} [TopologicalSpace Z]
          {p : C(Z, AddCircle (2 * π) × AddCircle (2 * π))},
        range (MooreReplacement.endpoint p) ⊆ W →
        ∀ (u : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) →₀
            cubicalChainModule (MooreReplacement.Fiber p (0, 0))
              (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R)
          (w : cubicalChainModule (MooreReplacement p) K R),
        ((hX₁.prod hX₂).barraudCorneaCocycle
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ
            hc S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
            (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R) u = 0 →
        (hX₁.prod hX₂).morseFibrationComparison
            ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
              (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense
            hθ K Γ p u =
          cubicalChainModuleDifferential (MooreReplacement p) K R w →
        ∃ u' w', ((hX₁.prod hX₂).barraudCorneaCocycle
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense
            hθ hc S).toRowFinite.coefficientDifferential
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
              (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) R) u' = u ∧
          (hX₁.prod hX₂).morseFibrationComparison
              ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
                (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
              (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc
              hdense hθ K Γ p u' +
            cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  -- On the surface `T²` the Morse indices differ by at most two, so a representing chain system
  -- giving each trajectory its sign exists over every commutative ring.
  obtain ⟨ν, hν, S, hSν, hS⟩ := IsMorseSmale.exists_isRepresenting_of_morseOrientation
    ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
      (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
    (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense
    (𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable)
    (fun _ _ ↦ (manifoldMorseIndex_le_finrank.trans (by simp)).trans (Nat.le_add_left 2 _)) R
  refine ⟨⟨S, ⟨ν, hSν, hν⟩, hS⟩, fun S hS K Γ μ hμ hΓ W _ τ hW Z _ p hpW u w hu hw ↦ ?_⟩
  exact
    exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos_prod_circleCos
      hX₁ hX₂ 𝔬₁ 𝔬₂ hdense hθ₁ hθ₂ hθ hc (fun _ ↦ rfl) S K Γ hθ₁' hθ₂'
      (fun hxy w ↦ hS _ _ hxy w) hμ hΓ τ hW hpW u w hu hw

include hθ₁ hθ₂ in
/-- **The fibration theorem for the torus, with no hypothesis on chains** (Barraud, Damian,
Humilière and Oancea, Theorem 7.2.1, for `B = T²`). Let `θ₁` and `θ₂` be self-maps of the circle
homotopic to the identity relative to `0` and sending the critical points of the cosine to `0`,
and let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`. Then some twisting
chain system `S` on the trajectory spaces of the separated sum
`circleCos ∘ Prod.fst + circleCos ∘ Prod.snd` on the torus and some cell chain system `Γ` over it
on the Latour cells make the Morse fibration comparison `C_*(F'_{(0, 0)}) ⊗ ⟨Crit⟩ → C_*(Z')` a
quasi-isomorphism for every map `p : Z → T²` and every CW structure on the torus: every relative
cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_twistingChainSystem_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos
    (hθ₁' : θ₁.HomotopicRel (ContinuousMap.id _) {0})
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0}) (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) ↦
          (manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
            (x : AddCircle (2 * π) × AddCircle (2 * π)) : ℤ))
        ((hX₁.prod hX₂).morseBrokenTrajectorySpaceComp hc) k)
      (Γ : CellChainSystem ((hX₁.prod hX₂).morseLatourCellComp hc) S),
      ∀ {W : Set (AddCircle (2 * π) × AddCircle (2 * π))} [CWComplex W], W = univ →
      ∀ (_ : ∀ (n : ℕ) (j : cell W n),
          MoorePathBetween (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0) (map n j 0))
        {Z : Type} [TopologicalSpace Z] {p : C(Z, AddCircle (2 * π) × AddCircle (2 * π))}
        (u : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd) →₀
          cubicalChainModule (MooreReplacement.Fiber p (0, 0))
            (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) k)
        (w : cubicalChainModule (MooreReplacement p) K k),
        ((hX₁.prod hX₂).barraudCorneaCocycle
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ
              hc S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
            (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) k) u = 0 →
        (hX₁.prod hX₂).morseFibrationComparison
            ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
              (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense
            hθ K Γ p u =
          cubicalChainModuleDifferential (MooreReplacement p) K k w →
        ∃ u' w', ((hX₁.prod hX₂).barraudCorneaCocycle
            (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hdense hθ
              hc S).toRowFinite.coefficientDifferential
            (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (0, 0))
              (MooreLoopSpace (AddCircle (2 * π) × AddCircle (2 * π)) (0, 0)) k) u' = u ∧
          (hX₁.prod hX₂).morseFibrationComparison
              ((hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
                (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)))
              (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense
              hθ K Γ p u' +
            cubicalChainModuleDifferential (MooreReplacement p) K k w' = w := by
  have h := (hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)).prod
    (hX₂.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
  have hf := isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos
  -- The torus has dimension two, so no Morse index exceeds two.
  have hind (x : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)) :
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCos ∘ Prod.fst + circleCos ∘ Prod.snd)
        (x : AddCircle (2 * π) × AddCircle (2 * π)) ≤ 2 :=
    manifoldMorseIndex_le_finrank.trans (by simp)
  obtain ⟨𝔬₁⟩ := hX₁.nonempty_morseOrientation
  obtain ⟨𝔬₂⟩ := hX₂.nonempty_morseOrientation
  -- No two indices differ by more than two, so a representing chain system with the signs exists,
  -- and over `k` the Latour cells carry a representing cell chain system.
  obtain ⟨μ, hμ, S, hS, hsign⟩ := h.exists_isRepresenting_of_morseOrientation hf hc hdense
    (𝔬₁.prod 𝔬₂ hX₁.mdifferentiable hX₂.mdifferentiable) (fun x y ↦ by have := hind x; omega) k
  obtain ⟨ν, hν, Γ, hΓ⟩ :=
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hS
  refine ⟨S, Γ, fun hW τ Z _ p u w hu hw ↦ ?_⟩
  -- The class of the Latour cell of the minimum `(π, π)`, of index `0`, has degree `0`.
  obtain ⟨μ', hνq, hΓq⟩ := hΓ.exists_isFundamentalClassRel_isRepresentingChain_of_eq_zero
    (x := (criticalPointsCompFstAddCompSndEquiv circleCos circleCos hX₁.mdifferentiable
      hX₂.mdifferentiable).symm (circleCosMinCrit, circleCosMinCrit))
    (by
      rw [manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm contMDiff_circleCos
        contMDiff_circleCos]
      simp) (hν _)
  exact
    exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos_prod_circleCos
      hX₁ hX₂ 𝔬₁ 𝔬₂ hdense hθ₁ hθ₂ hθ hc (fun _ ↦ rfl) S K Γ hθ₁' hθ₂'
      (fun hxy w ↦ hsign _ _ hxy w) hνq hΓq τ (hW ▸ subset_univ _) (hW ▸ subset_univ _)
      u w hu hw

end Torus

end IsAdaptedPseudoGradient

end TauCeti
