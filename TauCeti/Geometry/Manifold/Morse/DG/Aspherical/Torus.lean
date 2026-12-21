/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Aspherical.Prod
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.GroupAlgebra
public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Signed
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.Torus
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Geometry.Manifold.Morse.DG.Circle.LoopChain

/-!
# The fibration comparison of the DG Morse complex over a product with a circle and the torus

Over an aspherical space, the fibration theorem of Barraud, Damian, Humilière and Oancea for the
DG Morse complex reduces to one algebraic statement: the twisted complex over the group ring
`R[π₁]` of the truncated Barraud–Cornea cocycle is *acyclic away from the minimum*, that is, every
cycle whose coefficient at the minimum has augmentation zero is a boundary (in the namespace
`TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`). This
statement passes to products (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`exists_twistedDifferential_barraudCorneaCocycle_prod_eq`), and it holds for the height function
`circleCos` of the circle `S¹ = ℝ ⧸ 2πℤ`, with integral chain systems and a map `θ` homotopic to
the identity relative to `0` (`TauCeti.IsAdaptedPseudoGradient`,
`exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_homotopicRel`).

This file puts the two together. Let `f` be a Morse function on a compact boundaryless manifold `M`
with a Morse–Smale adapted pseudo-gradient, and give the separated sum
`f ∘ Prod.fst + circleCos ∘ Prod.snd` on `M × S¹` the product pseudo-gradient. The chain systems
are those that give each trajectory of index difference one its sign, for orientations of the
unstable manifolds and their product orientations.

* **Acyclicity away from the minimum of a product with the circle**
  (`exists_twistedDifferential_barraudCorneaCocycle_prod_circleCos_eq`). If the twisted complex of
  `f` over `R[π₁(Y₁, y₁)]` is acyclic away from `q₁`, then that of the separated sum over
  `R[π₁(Y₁ × S¹, (y₁, 0))]` is acyclic away from `(q₁, π)`. No hypothesis on the circle factor
  remains: its chain system is chosen here. Applied repeatedly, with chain systems on the
  intermediate products that give each trajectory its sign, this gives the statement for the
  separated sums of cosines on the tori `Tⁿ`.
* **The fibration theorem over an aspherical space times the circle**
  (`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos`). If
  moreover `Y₁` is aspherical and `q₁` is the unique minimum of `f`, the Morse fibration
  comparison of every map `p : Z → Y₁ × S¹` whose Moore-path replacement ends in a CW complex
  containing the path component of `(y₁, 0)` is a quasi-isomorphism, over every commutative ring.
* **The fibration theorem over the torus**,
  `exists_twistingChainSystem_and_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`
  (in the namespace `TauCeti.IsAdaptedPseudoGradient`). For the separated sum
  `circleCos ∘ Prod.fst + circleCos ∘ Prod.snd` on `T² = S¹ × S¹` and maps `θ₁`, `θ₂` homotopic to
  the identity relative to `0`, the Morse fibration comparison of every map `p : Z → T²` as above
  is a quasi-isomorphism, over every commutative ring, with no hypothesis on the factors, for
  every chain system of the torus that gives each trajectory its sign. Such a chain system, which
  moreover represents fundamental classes of the trajectory spaces, is constructed here.
  This is Barraud–Damian–Humilière–Oancea's `H_*(B; C_*(F')) ≅ H_*(E)` for `B = T²`, for every cell
  chain system over it whose cell chain at the minimum is a fundamental chain.

The two fibration theorems are named, as in `TauCeti.Geometry.Manifold.Morse.DG.Aspherical.Prod`,
after E. H. Brown's theorem that the twisted tensor product with fibre-chain coefficients computes
the homology of the total space; K. S. Brown is cited for the resolutions over group rings behind
the acyclicity of the twisted complexes.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_twistedDifferential_barraudCorneaCocycle_prod_circleCos_eq`: the twisted complex over the
  group ring of the separated sum of `f` and the cosine is acyclic away from `(q₁, π)` as soon as
  that of `f` is acyclic away from `q₁`.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos`: the Morse
  fibration comparison over `Y₁ × S¹`, for `Y₁` aspherical, is a quasi-isomorphism as soon as the
  twisted complex of `f` over the group ring is acyclic away from its unique minimum.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_twistingChainSystem_and_forall_exists_coefficientDifferential_eq_circleCos_prod_circleCos`
  states that the Morse fibration comparison over the torus is a quasi-isomorphism.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982, §I.4 and
  §V.1 (the resolution of an infinite cyclic group, and tensor products of resolutions over group
  rings of products).
-/

public section

open Function Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold Real

namespace TauCeti

local instance morseDGAsphericalTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

/-- **The circle factor.** For a pseudo-gradient adapted to the cosine, orientations `𝔬` of its
unstable manifolds and a map `θ` homotopic to the identity relative to `0` sending the critical
points to `0`, some dense family of regular levels carries a twisting chain system, graded by the
Morse index, that gives each trajectory its sign for `𝔬`, and whose twisted complex over the group
ring `R[π₁(S¹, 0)]` is acyclic away from the minimum. -/
private theorem exists_twistingChainSystem_circleCos_and_exists_twistedDifferential_eq
    {X : (z : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) z} (hX : IsAdaptedPseudoGradient circleCos X)
    (𝔬 : MorseOrientation circleCos X) {θ : C(AddCircle (2 * π), AddCircle (2 * π))}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
    (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0}) (R : Type) [CommRing R] :
    ∃ (L : Set ℝ) (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
        Ioo (circleCos y) (circleCos x) ⊆ closure (range ((↑) : L → ℝ)))
      (hc : ∀ (i : L) (x : criticalPoints 𝓘(ℝ) circleCos), (i : ℝ) ≠ circleCos x)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ) circleCos ↦
        (manifoldMorseIndex 𝓘(ℝ) circleCos x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R),
      (∀ (x y : criticalPoints 𝓘(ℝ) circleCos)
        (hxy : manifoldMorseIndex 𝓘(ℝ) circleCos x = manifoldMorseIndex 𝓘(ℝ) circleCos y + 1)
        (w : hX.morseBrokenTrajectorySpace ((↑) : L → ℝ) x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            ((hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos
              (Module.finrank_self ℝ)).morseBrokenTrajectorySpaceEquivSlice isMorse_circleCos
              (hdense x y) hxy w)) ∧
      (loopChainAugmentation (AddCircle (2 * π)) 0 R
        ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).m circleCosMaxCrit
          circleCosMinCrit) = 0) ∧
      ∀ v : criticalPoints 𝓘(ℝ) circleCos →
          MonoidAlgebra R (FundamentalGroup (AddCircle (2 * π)) 0),
        twistedDifferential ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom (AddCircle (2 * π)) 0 R)).m
            (trivialGrading R (MonoidAlgebra R (FundamentalGroup (AddCircle (2 * π)) 0))) 0 v =
          0 →
        MonoidAlgebra.augmentation R (FundamentalGroup (AddCircle (2 * π)) 0)
            (v circleCosMinCrit) = 0 →
        ∃ w, twistedDifferential ((hX.barraudCorneaCocycle isMorse_circleCos hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom (AddCircle (2 * π)) 0 R)).m
            (trivialGrading R (MonoidAlgebra R (FundamentalGroup (AddCircle (2 * π)) 0))) 0 w =
          v := by
  obtain ⟨L, -, hL, hLc⟩ := isMorse_circleCos.exists_countable_dense_forall_apply_notMem
  have hdense (x y : criticalPoints 𝓘(ℝ) circleCos) :
      Ioo (circleCos y) (circleCos x) ⊆ closure (range ((↑) : L → ℝ)) := by
    rw [Subtype.range_coe, hL.closure_eq]
    exact subset_univ _
  have hc (i : L) (x : criticalPoints 𝓘(ℝ) circleCos) : (i : ℝ) ≠ circleCos x :=
    fun h ↦ hLc x x.property (h ▸ i.property)
  obtain ⟨S, hS⟩ := hX.exists_twistingChainSystem_circleCos hdense hc (R := R) 𝔬
  obtain ⟨r, hr₁, hr₂⟩ := hX.exists_zeroEquiv_chain_circleCos_eq hdense hc 𝔬 S hS
  exact ⟨L, hdense, hc, S, hS,
    hX.loopChainAugmentation_barraudCorneaCocycle_m_circleCos hdense hθ hc S hr₁ hr₂,
    fun _ ↦
      exists_twistedDifferential_map_loopChainToGroupAlgebraDGAlgHom_eq_circleCos_of_homotopicRel
        hX hdense hθ hc S hθ' (by simp) hr₁ hr₂ (r.isUnit.map (Int.castRingHom R))⟩

namespace IsMorseSmale

section GroupAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {X' : (z : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) z} {hX : IsAdaptedPseudoGradient f X}
  {hX' : IsAdaptedPseudoGradient circleCos X'} (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation circleCos X')
  {Y₁ : Type} [TopologicalSpace Y₁] {θ₁ : C(M, Y₁)}
  {θ₂ : C(AddCircle (2 * π), AddCircle (2 * π))} {y₁ : Y₁} {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd))]
  {ι₁ ι : Type*} {c₁ : ι₁ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) y)
      ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x) ⊆
        closure (range c))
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
/-- **The twisted complex over the group ring of a product with the circle is acyclic away from
`(q₁, π)` when that of the first factor is acyclic away from `q₁`.** Let `θ₂` be homotopic to the
identity relative to `0` and send the critical points of the cosine to `0`. Let the chain systems
`S₁` and `S` of `f` and of the separated sum `f ∘ Prod.fst + circleCos ∘ Prod.snd` be graded by the
Morse index and give each trajectory of index difference one its sign, for orientations `𝔬` and
`𝔬'` of the unstable manifolds of `f` and of the cosine and the product orientations `𝔬.prod 𝔬'`.
If the twisted complex over `R[π₁(Y₁, y₁)]` of the truncated cocycle of `f` is acyclic away from
`q₁`, then every cycle of the twisted complex over `R[π₁(Y₁ × S¹, (y₁, 0))]` of the truncated
cocycle of the separated sum whose coefficient at `(q₁, π)` has augmentation zero is a boundary. -/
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
  obtain ⟨L, hdense₂, hc₂, S₂, hS₂, hm₂, hres₂⟩ :=
    exists_twistingChainSystem_circleCos_and_exists_twistedDifferential_eq hX' 𝔬' hθ₂ hθ₂' R
  -- No trajectory leaves the minimum, and the only entry into it is from the maximum.
  exact hXs.exists_twistedDifferential_barraudCorneaCocycle_prod_eq
    (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)) hf
    isMorse_circleCos 𝔬 𝔬' hdense₁ hdense₂ hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ (fun _ ↦ rfl) hind
    S₁ S₂ S hS₁ (fun hxy w ↦ hS₂ _ _ hxy w) hS hres₁
    (fun _ ↦ by rw [TwistingCocycle.m_eq_zero_of_le _ (by simp), map_zero])
    (fun x ↦ (eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).elim (fun hx ↦ hx ▸ hm₂)
      fun hx ↦ by rw [hx, TwistingCocycle.m_eq_zero_of_le _ le_rfl, map_zero])
    hres₂ v hv hvq

end GroupAlgebra

section Brown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {X' : (z : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) z} {hX : IsAdaptedPseudoGradient f X}
  {hX' : IsAdaptedPseudoGradient circleCos X'} (hXs : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation circleCos X')
  {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] {θ₁ : C(M, Y₁)}
  {θ₂ : C(AddCircle (2 * π), AddCircle (2 * π))} {y₁ : Y₁} {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  [Fintype (criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd))]
  {ι₁ : Type*} {ι : Type} [Countable ι] {c₁ : ι₁ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × ℝ) (f ∘ Prod.fst + circleCos ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) y)
      ((f ∘ Prod.fst + circleCos ∘ Prod.snd : M × AddCircle (2 * π) → ℝ) x) ⊆
        closure (range c))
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
/-- **Brown's theorem for the Morse fibration comparison over an aspherical space times the
circle.** Let `Y₁` be aspherical at `y₁`, let `q₁` be the unique critical point of index `0` of `f`,
and let `θ₂` be homotopic to the identity relative to `0` and send the critical points of the cosine
to `0`. Let the chain systems `S₁` and `S` of `f` and of the separated sum
`f ∘ Prod.fst + circleCos ∘ Prod.snd` be graded by the Morse index and give each trajectory of index
difference one its sign, for orientations `𝔬` and `𝔬'` of the unstable manifolds and the product
orientations `𝔬.prod 𝔬'`, and let the chain of the Latour cell of the minimum `(q₁, π)` in `Γ`
represent a fundamental class `μ` of the cell relative to its boundary. If the twisted complex over
`R[π₁(Y₁, y₁)]` of the truncated cocycle of `f` is acyclic away from `q₁`, then for every map
`p : Z → Y₁ × S¹` whose Moore-path replacement has its end points in a CW complex `W ⊆ Y₁ × S¹`
containing the path component of `(y₁, 0)`, the Morse fibration comparison of `p` is a
quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. This holds over every commutative ring `R`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos
    (hθ₂' : θ₂.HomotopicRel (ContinuousMap.id _) {0})
    (hY₁ : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y₁ y₁))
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
          (hXs.prod (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos
            (Module.finrank_self ℝ)))
          (hf.comp_fst_add_comp_snd_chartedSpaceProd isMorse_circleCos) hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  obtain ⟨L, hdense₂, hc₂, S₂, hS₂, -, hres₂⟩ :=
    exists_twistingChainSystem_circleCos_and_exists_twistedDifferential_eq hX' 𝔬' hθ₂ hθ₂' R
  exact hXs.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod
    (hX'.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)) hf
    isMorse_circleCos 𝔬 𝔬' hdense₁ hdense₂ hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ (fun _ ↦ rfl) hind
    S₁ S₂ S K Γ hY₁ (fun _ ↦ inferInstance) hS₁ (fun hxy w ↦ hS₂ _ _ hxy w) hS hq₁ hres₁
    (fun x hx ↦ by simp [(eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx])
    hres₂ hμ hΓ τ hW hpW u w hu hw

end Brown

end IsMorseSmale

section Torus

variable {X₁ X₂ : (z : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) z}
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
  obtain ⟨L, hdense₁, hc₁, S₁, hS₁, -, hres₁⟩ :=
    exists_twistingChainSystem_circleCos_and_exists_twistedDifferential_eq hX₁ 𝔬₁ hθ₁ hθ₁' R
  exact (hX₁.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
    |>.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod_circleCos
    (hX' := hX₂) isMorse_circleCos 𝔬₁ 𝔬₂ hdense₁ hdense hθ₁ hθ₂ hθ hc₁ hc (fun _ ↦ rfl)
    (fun _ ↦ rfl) S₁ S K Γ hθ₂' (fun _ ↦ inferInstance) (fun hxy w ↦ hS₁ _ _ hxy w)
    (fun hxy w ↦ hS _ _ hxy w)
    (fun x hx ↦ by simp [(eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx])
    hres₁ hμ hΓ τ hW hpW u w hu hw

end Torus

end IsAdaptedPseudoGradient

end TauCeti
