/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Aspherical
public import TauCeti.Geometry.Manifold.Morse.DG.Prod
import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# The fibration comparison of the DG Morse complex over an aspherical product

Let `f` and `g` be Morse functions on compact boundaryless manifolds `M` and `N` with Morse–Smale
adapted pseudo-gradients, and let `θ₁ : M → Y₁` and `θ₂ : N → Y₂` send their critical points to
`y₁` and `y₂`. The separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on `M × N` is Morse–Smale for the
product field, and `θ₁ × θ₂` sends its critical points to `(y₁, y₂)`.

Over an aspherical space, the fibration theorem for the DG Morse complex reduces to one algebraic
statement (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`): the
twisted complex over the group ring `R[π₁]` of the truncated Barraud–Cornea cocycle is *acyclic
away from the minimum* `q`, that is, every cycle whose coefficient at `q` has augmentation zero is
a boundary. This file shows that this statement passes to products.

The results are in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`.

* **Acyclicity away from the minimum of a product**
  (`exists_twistedDifferential_barraudCorneaCocycle_prod_eq`). When the chain systems give each
  trajectory of index difference one its sign, for orientations of the unstable manifolds of `f`
  and `g` and their product orientations, the twisted complex of the product is acyclic away from
  `(q₁, q₂)` as soon as those of `f` and of `g` are acyclic away from `q₁` and `q₂`, where `q₂` is
  a cycle, as a critical point of minimal index is, and every entry of the cocycle of `g` into `q₂`
  has augmentation zero. Read through `R[π₁(Y₁ × Y₂)] ≅ R[π₁(Y₁) × π₁(Y₂)]` and the bijection of
  the critical points of the product with pairs, the truncated cocycle of the product is the
  Koszul tensor product of the truncated cocycles of the factors
  (`mapDomainRingEquiv_loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod`), and acyclicity away
  from a minimum passes to such tensor products
  (`TauCeti.exists_twistedDifferential_tensorGroupAlgebraMatrix_eq`).
* **The fibration theorem over an aspherical product**
  (`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod`). If `Y₁` and `Y₂`
  are aspherical, `q₁` and `q₂` are the unique minima of `f` and `g`, the chain systems carry the
  signs of the trajectories, and the twisted complexes of `f` and `g` over the group rings are
  acyclic away from `q₁` and `q₂`, then the Morse fibration comparison of every map
  `p : Z → Y₁ × Y₂` whose Moore-path replacement ends in a CW complex containing the path component
  of `(y₁, y₂)` is a quasi-isomorphism, over every commutative ring. This is
  Barraud–Damian–Humilière–Oancea's fibration theorem `H_*(B; C_*(F')) ≅ H_*(E)` over the product
  of the two bases, from the algebraic statement on each factor. Over a torus, a product of
  circles, it reduces the fibration theorem to that statement for the circle, which holds; the two
  are put together in `TauCeti.Geometry.Manifold.Morse.DG.Aspherical.Torus`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_twistedDifferential_barraudCorneaCocycle_prod_eq`: the twisted complex over the group
  ring of the truncated cocycle of a product is acyclic away from `(q₁, q₂)` as soon as those of
  the factors are acyclic away from `q₁` and `q₂`, where `q₂` is a cycle into which every entry
  of the cocycle of the second factor has augmentation zero.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod`: the Morse
  fibration comparison over an aspherical product is a quasi-isomorphism as soon as the twisted
  complexes of the factors over the group rings are acyclic away from their unique minima.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* K. S. Brown, *Cohomology of groups*, Graduate Texts in Mathematics 87, Springer, 1982, §V.1
  (tensor products of projective resolutions over group rings of products).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open Function Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section GroupAlgebra

universe u

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {θ₁ : C(M, Y₁)} {θ₂ : C(N, Y₂)}
  {y₁ : Y₁} {y₂ : Y₂} {R : Type u} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)]
  [Fintype (criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd))]
  {ι₁ ι₂ ι : Type*} {c₁ : ι₁ → ℝ} {c₂ : ι₂ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') g, Ioo (g y) (g x) ⊆ closure (range c₂))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) y)
      ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') g, θ₂ x = y₂)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : M × N) = (y₁, y₂))
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') g), c₂ i ≠ g x)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)),
    c i ≠ (f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x)
  {ind₁ : criticalPoints 𝓘(ℝ, E) f → ℤ} {ind₂ : criticalPoints 𝓘(ℝ, E') g → ℤ}
  {ind : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) → ℤ}
  (hind₁ : ∀ x, ind₁ x = manifoldMorseIndex 𝓘(ℝ, E) f x)
  (hind₂ : ∀ x, ind₂ x = manifoldMorseIndex 𝓘(ℝ, E') g x)
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N))
  (S₁ : TwistingChainSystem ind₁ (hX.morseBrokenTrajectorySpaceComp hc₁) R)
  (S₂ : TwistingChainSystem ind₂ (hY.morseBrokenTrajectorySpaceComp hc₂) R)
  (S : TwistingChainSystem ind ((hX.prod hY).morseBrokenTrajectorySpaceComp hc) R)

include hXs hYs hind₁ hind₂ hind in
/-- **The twisted complex over the group ring of a product is acyclic away from `(q₁, q₂)` when
those of the factors are acyclic away from `q₁` and `q₂`.** Let the chain systems `S₁`, `S₂` and `S`
of `f`, `g` and the separated sum be graded by the Morse index and give each trajectory of index
difference one its sign, for orientations `𝔬` and `𝔬'` of the unstable manifolds and the product
orientations `𝔬.prod 𝔬'`. Suppose that the twisted complex over `R[π₁(Y₁, y₁)]` of the truncated
cocycle of `f` is acyclic away from `q₁`, and that `q₂` is a cycle of the twisted complex over
`R[π₁(Y₂, y₂)]` of the truncated cocycle of `g`, as a critical point of minimal index is, into which
every entry of the cocycle of `g` has augmentation zero, and that this complex is acyclic away from
`q₂`.
Then every cycle of the twisted complex over `R[π₁(Y₁ × Y₂, (y₁, y₂))]` of the truncated cocycle of
the product whose coefficient at `(q₁, q₂)` has augmentation zero is a boundary. -/
theorem exists_twistedDifferential_barraudCorneaCocycle_prod_eq
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS₂ : ∀ {x y : criticalPoints 𝓘(ℝ, E') g}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E') g x = manifoldMorseIndex 𝓘(ℝ, E') g y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₂.chain x y 0) w =
        hY.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y) hxy
          (hYs.morseBrokenTrajectorySpaceEquivSlice hg (hdense₂ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y : M × N) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hY).trajectorySign ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation y) hxy
          ((hXs.prod hYs).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) (hdense x y) hxy w))
    {q₁ : criticalPoints 𝓘(ℝ, E) f}
    (hres₁ : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y₁ y₁),
      twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₁ y₁) (v q₁) = 0 →
        ∃ w, twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 w = v)
    {q₂ : criticalPoints 𝓘(ℝ, E') g}
    (hq₂ : ∀ y, loopChainToGroupAlgebra Y₂ y₂ R
      ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).m q₂ y) = 0)
    (hm₂ : ∀ x, loopChainAugmentation Y₂ y₂ R
      ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).m x q₂) = 0)
    (hres₂ : ∀ v : criticalPoints 𝓘(ℝ, E') g → MonoidAlgebra R (FundamentalGroup Y₂ y₂),
      twistedDifferential ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).map
          (loopChainToGroupAlgebraDGAlgHom Y₂ y₂ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₂ y₂))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₂ y₂) (v q₂) = 0 →
        ∃ w, twistedDifferential ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).map
          (loopChainToGroupAlgebraDGAlgHom Y₂ y₂ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₂ y₂))) 0 w = v)
    (v : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) →
      MonoidAlgebra R (FundamentalGroup (Y₁ × Y₂) (y₁, y₂)))
    (hv : twistedDifferential (((hX.prod hY).barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S).map
          (loopChainToGroupAlgebraDGAlgHom (Y₁ × Y₂) (y₁, y₂) R)).m
        (trivialGrading R (MonoidAlgebra R (FundamentalGroup (Y₁ × Y₂) (y₁, y₂)))) 0 v = 0)
    (hvq : MonoidAlgebra.augmentation R (FundamentalGroup (Y₁ × Y₂) (y₁, y₂))
      (v ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
        (q₁, q₂))) = 0) :
    ∃ w, twistedDifferential (((hX.prod hY).barraudCorneaCocycle
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S).map
          (loopChainToGroupAlgebraDGAlgHom (Y₁ × Y₂) (y₁, y₂) R)).m
        (trivialGrading R (MonoidAlgebra R (FundamentalGroup (Y₁ × Y₂) (y₁, y₂)))) 0 w = v := by
  classical
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  set Φ := MonoidAlgebra.mapDomainRingEquiv R (FundamentalGroup.prodMulEquiv y₁ y₂)
  set m₁ := (hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
    (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)
  set m₂ := (hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).map
    (loopChainToGroupAlgebraDGAlgHom Y₂ y₂ R)
  have h₁ : m₁.m = fun p p' ↦ loopChainToGroupAlgebra Y₁ y₁ R
      ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).m p p') :=
    funext₂ fun _ _ ↦ by
      simp only [m₁, TwistingCocycle.map_m, loopChainToGroupAlgebraDGAlgHom_apply]
  have h₂ : m₂.m = fun q q' ↦ loopChainToGroupAlgebra Y₂ y₂ R
      ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).m q q') :=
    funext₂ fun _ _ ↦ by
      simp only [m₂, TwistingCocycle.map_m, loopChainToGroupAlgebraDGAlgHom_apply]
  -- Read through `Φ` and `e`, the truncated cocycle of the product is the tensor product.
  have hmn : ∀ x y, Φ.toRingHom ((((hX.prod hY).barraudCorneaCocycle
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense hθ hc S).map
        (loopChainToGroupAlgebraDGAlgHom (Y₁ × Y₂) (y₁, y₂) R)).m x y) =
      tensorGroupAlgebraMatrix ind₁ m₁.m m₂.m (e x) (e y) := fun x y ↦ by
    rw [h₁, h₂, ← hXs.mapDomainRingEquiv_loopChainToGroupAlgebra_barraudCorneaCocycle_m_prod hYs hf
      hg 𝔬 𝔬' hdense₁ hdense₂ hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ hind₂ hind S₁ S₂ S hS₁ hS₂ hS,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, TwistingCocycle.map_m,
      loopChainToGroupAlgebraDGAlgHom_apply, RingEquiv.coe_toRingHom]
  have key := twistedDifferential_trivialGrading_zero_comp_comp_symm (R := R) Φ.toRingHom e hmn
  obtain ⟨w', hw'⟩ := exists_twistedDifferential_tensorGroupAlgebraMatrix_eq ind₁ m₁.m m₂.m
    (fun _ _ ↦ m₁.m_eq_zero_of_add_one_ne_of_trivialGrading) m₁.sum_m_mul_m_of_trivialGrading
    m₂.sum_m_mul_m_of_trivialGrading (by simpa [h₂] using hq₂)
    (fun q ↦ by
      simp only [m₂, TwistingCocycle.map_m, loopChainToGroupAlgebraDGAlgHom_apply,
        augmentation_loopChainToGroupAlgebra, hm₂]) hres₁ hres₂ (Φ.toRingHom ∘ v ∘ e.symm)
    (by rw [key, hv]; ext; simp)
    (by simpa [Φ, e] using hvq)
  -- Pulling a primitive of the image of `v` back along `Φ` and `e` gives a primitive of `v`.
  refine ⟨Φ.symm ∘ w' ∘ e, funext fun z ↦ Φ.injective ?_⟩
  have hw : Φ.toRingHom ∘ (Φ.symm ∘ w' ∘ e) ∘ e.symm = w' := funext fun _ ↦ by simp
  have h := congrFun (key (Φ.symm ∘ w' ∘ e)) (e z)
  rw [hw, hw'] at h
  simp only [Function.comp_apply, Equiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe] at h
  exact h.symm

end GroupAlgebra

section Brown

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ} {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
  {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {hX : IsAdaptedPseudoGradient f X}
  {hY : IsAdaptedPseudoGradient g Y} (hXs : hX.IsMorseSmale) (hYs : hY.IsMorseSmale)
  (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, E') g)
  (𝔬 : MorseOrientation f X) (𝔬' : MorseOrientation g Y)
  {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] [T2Space Y₁] [T2Space Y₂]
  {θ₁ : C(M, Y₁)} {θ₂ : C(N, Y₂)} {y₁ : Y₁} {y₂ : Y₂} {R : Type} [CommRing R]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] [Fintype (criticalPoints 𝓘(ℝ, E') g)]
  [Fintype (criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd))]
  {ι₁ ι₂ : Type*} {ι : Type} [Countable ι] {c₁ : ι₁ → ℝ} {c₂ : ι₂ → ℝ} {c : ι → ℝ}
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c₁))
  (hdense₂ : ∀ x y : criticalPoints 𝓘(ℝ, E') g, Ioo (g y) (g x) ⊆ closure (range c₂))
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    Ioo ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) y)
      ((f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x) ⊆ closure (range c))
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ₁ x = y₁)
  (hθ₂ : ∀ x : criticalPoints 𝓘(ℝ, E') g, θ₂ x = y₂)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd),
    θ₁.prodMap θ₂ (x : M × N) = (y₁, y₂))
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c₁ i ≠ f x)
  (hc₂ : ∀ i (x : criticalPoints 𝓘(ℝ, E') g), c₂ i ≠ g x)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)),
    c i ≠ (f ∘ Prod.fst + g ∘ Prod.snd : M × N → ℝ) x)
  {ind₁ : criticalPoints 𝓘(ℝ, E) f → ℤ} {ind₂ : criticalPoints 𝓘(ℝ, E') g → ℤ}
  {ind : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) → ℤ}
  (hind₁ : ∀ x, ind₁ x = manifoldMorseIndex 𝓘(ℝ, E) f x)
  (hind₂ : ∀ x, ind₂ x = manifoldMorseIndex 𝓘(ℝ, E') g x)
  (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N))
  (S₁ : TwistingChainSystem ind₁ (hX.morseBrokenTrajectorySpaceComp hc₁) R)
  (S₂ : TwistingChainSystem ind₂ (hY.morseBrokenTrajectorySpaceComp hc₂) R)
  (S : TwistingChainSystem ind ((hX.prod hY).morseBrokenTrajectorySpaceComp hc) R)
  (K : Type*) (Γ : CellChainSystem ((hX.prod hY).morseLatourCellComp hc) S)
  {W : Set (Y₁ × Y₂)} [CWComplex W]

include hXs hYs hind₁ hind₂ hind in
/-- **Brown's theorem for the Morse fibration comparison over an aspherical product.** Suppose
that `Y₁` and `Y₂` are aspherical at `y₁` and `y₂`, that `q₁` and `q₂` are the unique critical
points of index `0` of `f` and of `g`, and that the chain systems `S₁`, `S₂` and `S` of `f`, `g`
and the separated sum are graded by the Morse index and give each trajectory of index difference
one its sign, for orientations `𝔬` and `𝔬'` of the unstable manifolds and the product orientations
`𝔬.prod 𝔬'`. Let the chain of the Latour cell of the minimum `(q₁, q₂)` of the product in `Γ`
represent a fundamental class `μ` of the cell relative to its boundary. If the twisted complexes
over the group rings `R[π₁(Y₁, y₁)]` and `R[π₁(Y₂, y₂)]` of the truncated cocycles of `f` and of
`g` are acyclic away from `q₁` and `q₂`, then for every map `p : Z → Y₁ × Y₂` whose Moore-path
replacement has its end points in a CW complex `W ⊆ Y₁ × Y₂` containing the path component of
`(y₁, y₂)`, the Morse fibration comparison of `p` is a quasi-isomorphism: every relative cycle
`(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. This holds
over every commutative ring `R`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_prod
    (hY₁ : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y₁ y₁))
    (hY₂ : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y₂ y₂))
    (hS₁ : ∀ {x y : criticalPoints 𝓘(ℝ, E) f}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₁.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (hXs.morseBrokenTrajectorySpaceEquivSlice hf (hdense₁ x y) hxy w))
    (hS₂ : ∀ {x y : criticalPoints 𝓘(ℝ, E') g}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E') g x = manifoldMorseIndex 𝓘(ℝ, E') g y + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S₂.chain x y 0) w =
        hY.trajectorySign (𝔬'.chart x) (𝔬'.chart y) (𝔬'.orientation x) (𝔬'.orientation y) hxy
          (hYs.morseBrokenTrajectorySpaceEquivSlice hg (hdense₂ x y) hxy w))
    (hS : ∀ {x y : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd)}
      (hxy : manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x : M × N) =
        manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (y : M × N) + 1) (w),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
        (hX.prod hY).trajectorySign ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).chart y)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation x)
          ((𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable).orientation y) hxy
          ((hXs.prod hYs).morseBrokenTrajectorySpaceEquivSlice
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) (hdense x y) hxy w))
    {q₁ : criticalPoints 𝓘(ℝ, E) f} (hq₁ : ∀ x, x ≠ q₁ → ind₁ q₁ < ind₁ x)
    (hres₁ : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y₁ y₁),
      twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₁ y₁) (v q₁) = 0 →
        ∃ w, twistedDifferential ((hX.barraudCorneaCocycle hf hdense₁ hθ₁ hc₁ S₁).map
          (loopChainToGroupAlgebraDGAlgHom Y₁ y₁ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₁ y₁))) 0 w = v)
    {q₂ : criticalPoints 𝓘(ℝ, E') g} (hq₂ : ∀ x, x ≠ q₂ → ind₂ q₂ < ind₂ x)
    (hres₂ : ∀ v : criticalPoints 𝓘(ℝ, E') g → MonoidAlgebra R (FundamentalGroup Y₂ y₂),
      twistedDifferential ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).map
          (loopChainToGroupAlgebraDGAlgHom Y₂ y₂ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₂ y₂))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y₂ y₂) (v q₂) = 0 →
        ∃ w, twistedDifferential ((hY.barraudCorneaCocycle hg hdense₂ hθ₂ hc₂ S₂).map
          (loopChainToGroupAlgebraDGAlgHom Y₂ y₂ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y₂ y₂))) 0 w = v)
    {μ : ((TopPair.ofSubset (X := TopCat.of ((hX.prod hY).morseLatourCell c
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (q₁, q₂))))
      ((hX.prod hY).morseLatourCellBoundary c
        ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
          (q₁, q₂)))).cubicalChainComplex R).homology 0}
    (hμ : IsFundamentalClassRel μ)
    (hΓ : IsRepresentingChain (Γ.chain
      ((criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable).symm
        (q₁, q₂))) μ)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween (Y₁ × Y₂) (y₁, y₂) (map n j 0))
    (hW : pathComponent (y₁, y₂) ⊆ W) {Z : Type} [TopologicalSpace Z] {p : C(Z, Y₁ × Y₂)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E × E') (f ∘ Prod.fst + g ∘ Prod.snd) →₀
      cubicalChainModule (MooreReplacement.Fiber p (y₁, y₂)) (MooreLoopSpace (Y₁ × Y₂) (y₁, y₂)) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : ((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hdense
        hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (y₁, y₂))
        (MooreLoopSpace (Y₁ × Y₂) (y₁, y₂)) R) u = 0)
    (hw : (hX.prod hY).morseFibrationComparison (hXs.prod hYs)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', ((hX.prod hY).barraudCorneaCocycle (hf.comp_fst_add_comp_snd_chartedSpaceProd hg)
        hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p (y₁, y₂))
          (MooreLoopSpace (Y₁ × Y₂) (y₁, y₂)) R) u' = u ∧
      (hX.prod hY).morseFibrationComparison (hXs.prod hYs)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  set e := criticalPointsCompFstAddCompSndEquiv f g hX.mdifferentiable hY.mdifferentiable
  -- The index of a pair of critical points is the sum of their indices.
  have hind_e (p : criticalPoints 𝓘(ℝ, E) f) (q : criticalPoints 𝓘(ℝ, E') g) :
      ind (e.symm (p, q)) = ind₁ p + ind₂ q := by
    rw [hind, manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
      (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num)), hind₁, hind₂]
    exact Int.natCast_add _ _
  -- So the pair of minima is the unique critical point of least index of the product.
  have hq (x) (hx : x ≠ e.symm (q₁, q₂)) : ind (e.symm (q₁, q₂)) < ind x := by
    obtain ⟨⟨p, q⟩, rfl⟩ := e.symm.surjective x
    rw [hind_e, hind_e]
    by_cases hp : p = q₁
    · subst hp
      have hq : q ≠ q₂ := fun h ↦ hx (by rw [h])
      linarith [hq₂ q hq]
    · by_cases hq : q = q₂
      · subst hq
        linarith [hq₁ p hp]
      · linarith [hq₁ p hp, hq₂ q hq]
  have huniq₂ := eq_of_manifoldMorseIndex_eq_zero_of_forall_lt fun x hx ↦ by
    have := hq₂ x hx
    rw [hind₂, hind₂] at this
    exact_mod_cast this
  exact
    exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign
    (hX.prod hY) (hXs.prod hYs) (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) hc hdense hθ K Γ
    (fun n ↦ by
      have := hY₁ n
      have := hY₂ n
      exact (HomotopyGroup.prodEquiv y₁ y₂).subsingleton)
    hq hind (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable) (fun _ hxq w ↦ hS hxq w) hμ hΓ
    (hXs.exists_twistedDifferential_barraudCorneaCocycle_prod_eq hYs hf hg 𝔬 𝔬' hdense₁ hdense₂
      hdense hθ₁ hθ₂ hθ hc₁ hc₂ hc hind₁ hind₂ hind S₁ S₂ S hS₁ hS₂ hS hres₁
      (fun y ↦ by
        rw [TwistingCocycle.m_eq_zero_of_le _ ((eq_or_ne y q₂).elim (fun h ↦ h ▸ le_rfl)
          fun h ↦ (hq₂ y h).le), map_zero])
      (loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign
        (h := hYs) hg hdense₂ hθ₂ hc₂ hind₂ S₂ 𝔬' huniq₂ fun _ hxq w ↦ hS₂ hxq w) hres₂)
    τ hW hpW u w hu hw

end Brown

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
