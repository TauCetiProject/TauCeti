/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.CharacteristicCube
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Edge.Incidence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.TwistedBaseChain
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Relative.Representative
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Zero.Comparison
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# The twisted cellular boundary of Brown's model of a CW complex

Let `L` be a classical local system on a space `X`, `C ⊆ X` a CW complex containing the path
component of `b`, with Moore paths `τ n j` from `b` to the centres of the cells, and `L|_C` the
restriction of `L` to `C`. The cellular chains of `C` with coefficients in `L|_C`
(`TauCeti.twistedCellularChainComplex`) have one copy of the fibre of `L` over the centre of each
cell in each degree (`TauCeti.twistedCellularChainGroupIso`). This file computes their cellular
differential from the entries `m_{x,y}` of Brown's twisting cocycle (`TauCeti.brownModel`): for an
`(m + 2)`-cell `x` and a coefficient `a ∈ L_b`,

`d [x, T_x a] = (-1) ^ (m + 1) ∑_y [y, T_y (a · m_{x,y})]`

(`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`), the sum running over
the `(m + 1)`-cells `y` in the row of `x`. Here `[j, c]` is the coefficient `c` in the summand of
the cell `j`, `T_j` is the transport of the coefficient from `b` to the centre of `j`
(`TauCeti.cellCenterTransport`), and `m_{x,y}` acts on `L_b` through its degree-zero part, by
monodromy. So the entries of Brown's twisting cocycle, truncated to the group ring of
`π₁(X, b)`, are the incidence coefficients of the cellular chains with local coefficients. With
coefficients in the ground ring, where the entries act through their augmentations, this is
`TauCeti.cellCubeBasis_repr_homologyMap_cubicalHomologyδ`.

The proof reads the congruences of the twisted base chains `e_x^a` of Brown's model modulo the
skeleta (`TauCeti.brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn` and
`TauCeti.brownModel_boundary_twistedBaseChain_sub_mem_supportedIn`) in relative cubical homology
with local coefficients. The chain `e_x^a` lies over the `(m + 1)`-skeleton and represents the
class of the characteristic cube of `x` with the transported coefficient; its boundary lies over
the `m`-skeleton and is, modulo the `(m - 1)`-skeleton, the combination of the characteristic cubes
of the cells `y` with the coefficients `a · m_{x,y}`. The cubical connecting morphism of the
skeletal pairs is computed on these representatives
(`TopPair.twistedCubicalHomologyδ_homologyπ`), carried to singular homology through the
comparison isomorphisms, and the classes of the characteristic cubes are identified with the
summands of the cellular chain groups by
`TauCeti.twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube`, whose signs
`(-1) ^ (n choose 2)` in consecutive degrees combine to `(-1) ^ (m + 1)`.

The same formula holds out of the `1`-cells, with the sign `(-1) ^ 0 = 1`
(`TauCeti.twistedCellularDifferential_zero_twistedCellularChainGroupIso_inv_ι`). In degree `0`
the cellular chains `H₀(X⁰; L|_C)` are read through the classes `[y, c]` of coefficients over the
`0`-cells (`TauCeti.twistedZeroCellChain`), which exhibit them as the coproduct of the fibres over
the `0`-cells (`TauCeti.isColimitCofanιTwistedHomology₀ZeroCellCenter`), since the characteristic
cubes are compared with the summands of `TauCeti.twistedCellularChainGroupIso` in positive degrees
only. Here `C` has no `(-1)`-skeleton, so the boundary of the twisted base chain of a `1`-cell is
exactly the combination of the points `y` with the coefficients `a · m_{x,y}`, and its class in
`H₀(X⁰; L|_C)` is the sum of their classes.

So the cellular differential with local coefficients is given by the entries of Brown's twisting
cocycle in every degree.

## Main definitions

* `TauCeti.cellCenterTransport τ k j`: the transport from `b` to the centre of the cell `j`.

## Main results

* `TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`: the cellular
  differential with local coefficients out of the cells of dimension at least `2`, in the summands
  of the cells, is given by the entries of Brown's twisting cocycle.
* `TauCeti.twistedCellularDifferential_zero_twistedCellularChainGroupIso_inv_ι`: the same out of
  the `1`-cells, with values in the classes of the coefficients over the `0`-cells.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 (Theorem 3.3.5).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI (cellular
  chains with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex MulOpposite TopPair

namespace TauCeti

open LocalCoefficientSystem LocalCoefficientSystem.NormalizedTwistedCubicalChain

section Skeleton

variable {X : TopCat.{0}} [T2Space X] {C : Set X} [CWComplex C] {R : Type} [CommRing R]
  (L : LocalCoefficientSystem.{0, 0, 0} R X)

/-- The restriction of a local system on `X` to the CW complex `C`. -/
private abbrev restrictSystem : LocalCoefficientSystem.{0, 0, 0} R (TopCat.of C) :=
  (LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L

/-- The chains of the stage `skeletonLT C k` of the skeletal filtration of `C`, with coefficients in
the restriction of `L`, pushed forward to the chains of `X` with coefficients in `L`. -/
private def skeletonChainMap (k d : ℕ) :
    (skeletonSystem C (restrictSystem L) k).NormalizedTwistedCubicalChain d →ₗ[R]
      L.NormalizedTwistedCubicalChain d :=
  map (X := TopCat.of C) (ContinuousMap.subtypeVal C) L d ∘ₗ
    map (X := skeletonObj C k) (Y := TopCat.of C)
      (ContinuousMap.inclusion (skeletonLT C (k : ℕ∞)).subset_complex) (restrictSystem L) d

variable {L}

private theorem skeletonChainMap_ofCube {k d : ℕ} (c : SingularCube (skeletonObj C k) d)
    (a : (skeletonSystem C (restrictSystem L) k).obj (FundamentalGroupoid.mk (c 0))) :
    skeletonChainMap L k d (ofCube _ c a) =
      ofCube L ((ContinuousMap.subtypeVal C).comp
        ((ContinuousMap.inclusion (skeletonLT C (k : ℕ∞)).subset_complex).comp c)) a := by
  rw [skeletonChainMap, LinearMap.comp_apply, NormalizedTwistedCubicalChain.map_ofCube]
  exact NormalizedTwistedCubicalChain.map_ofCube _ _

private theorem skeletonChainMap_injective (k d : ℕ) :
    Function.Injective (skeletonChainMap (C := C) L k d) :=
  (map_injective (L := L) Subtype.val_injective d).comp
    (map_injective (L := restrictSystem L)
      (Set.inclusion_injective (skeletonLT C (k : ℕ∞)).subset_complex) d)

private theorem skeletonChainMap_boundary (k d : ℕ)
    (y : (skeletonSystem C (restrictSystem L) k).NormalizedTwistedCubicalChain (d + 1)) :
    skeletonChainMap L k d (boundary _ d y) = boundary L d (skeletonChainMap L k (d + 1) y) := by
  have h₁ := LinearMap.congr_fun (NormalizedTwistedCubicalChain.map_boundary (X := skeletonObj C k)
    (Y := TopCat.of C) (ContinuousMap.inclusion (skeletonLT C (k : ℕ∞)).subset_complex)
    (restrictSystem L) d) y
  have h₂ := LinearMap.congr_fun (NormalizedTwistedCubicalChain.map_boundary (X := TopCat.of C)
    (ContinuousMap.subtypeVal C) L d)
  simp only [LinearMap.comp_apply] at h₁ h₂
  simp only [skeletonChainMap, LinearMap.comp_apply, h₁, h₂]

private theorem supportedIn_le_range_skeletonChainMap (k d : ℕ) :
    supportedIn L (skeletonLT C (k : ℕ∞) : Set X) d ≤
      LinearMap.range (skeletonChainMap (C := C) L k d) := by
  refine supportedIn_le fun c hc a ↦ ?_
  have h : ∀ t, c t ∈ (skeletonLT C (k : ℕ∞) : Set X) := fun t ↦ hc ⟨t, rfl⟩
  let c' : SingularCube (skeletonObj C k) d := ⟨Set.codRestrict c _ h, c.continuous.codRestrict h⟩
  exact ⟨ofCube _ c' a, (skeletonChainMap_ofCube (L := L) c' a).trans
    (ofCube_congr (ContinuousMap.ext fun _ ↦ rfl) HEq.rfl)⟩

private theorem skeletonChainMap_map_skeletonPair (k d : ℕ)
    (y : ((skeletonPair C k).subspaceSystem
      (skeletonSystem C (restrictSystem L) (k + 1))).NormalizedTwistedCubicalChain d) :
    skeletonChainMap (C := C) L (k + 1) d
        (NormalizedTwistedCubicalChain.map (skeletonPair C k).map.hom _ d y) =
      skeletonChainMap (C := C) L k d
        (coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) k).hom d y) := by
  refine LinearMap.congr_fun (f := skeletonChainMap (C := C) L (k + 1) d ∘ₗ
      NormalizedTwistedCubicalChain.map (skeletonPair C k).map.hom _ d)
    (g := skeletonChainMap (C := C) L k d ∘ₗ
      coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) k).hom d)
    (hom_ext fun c ↦ LinearMap.ext fun a ↦ ?_) y
  simp only [LinearMap.comp_apply]
  refine (congrArg (skeletonChainMap L (k + 1) d)
    (NormalizedTwistedCubicalChain.map_ofCube c a)).trans (Eq.trans ?_
      (congrArg (skeletonChainMap L k d) (coefficientMap_ofCube _ c a)).symm)
  refine (skeletonChainMap_ofCube _ _).trans (Eq.trans ?_ (skeletonChainMap_ofCube _ _).symm)
  exact ofCube_congr (ContinuousMap.ext fun _ ↦ rfl)
    (heq_of_eq (ConcreteCategory.congr_hom
      (skeletonPairSubspaceSystemIso_hom_app C (restrictSystem L) k _) a).symm)

private theorem mem_range_map_of_skeletonChainMap_mem_supportedIn {k d : ℕ}
    {u : (skeletonSystem C (restrictSystem L) (k + 1)).NormalizedTwistedCubicalChain d}
    (hu : skeletonChainMap L (k + 1) d u ∈ supportedIn L (skeletonLT C (k : ℕ∞) : Set X) d) :
    u ∈ LinearMap.range (NormalizedTwistedCubicalChain.map (X := (skeletonPair C k).snd)
      (Y := (skeletonPair C k).fst) (skeletonPair C k).map.hom
      (skeletonSystem C (restrictSystem L) (k + 1)) d) := by
  obtain ⟨v, hv⟩ := supportedIn_le_range_skeletonChainMap k d hu
  refine ⟨coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) k).inv d v,
    skeletonChainMap_injective (k + 1) d ?_⟩
  exact (skeletonChainMap_map_skeletonPair (L := L) k d _).trans
    ((congrArg (skeletonChainMap L k d) (coefficientMap_inv_hom_apply _ v)).trans hv)

end Skeleton
section Brown

variable {X : TopCat.{0}} [T2Space X] {b : X} {C : Set X} [CWComplex C]
  (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween X b (map n j 0))
  {R : Type} [CommRing R] {L : LocalCoefficientSystem.{0, 0, 0} R X} {H : Type*}
  (hC : pathComponent b ⊆ C)

/-- A coefficient at `b`, transported to the origin of the characteristic cube of `j` along
`TauCeti.cellTransport`, as a coefficient of the characteristic cube in the skeleton. -/
private def cubeCoefficient (k : ℕ) (j : cell C k) (a : L.obj (FundamentalGroupoid.mk b)) :
    (skeletonSystem C (restrictSystem L) (k + 1)).obj
      (FundamentalGroupoid.mk (characteristicCube C k j 0)) :=
  L.map (cellTransport τ k j ≫ eqToHom (congrArg FundamentalGroupoid.mk
    (DFunLike.congr_fun (subtypeVal_comp_characteristicCube k j) 0).symm)) a

private theorem skeletonChainMap_ofCube_characteristicCube (k : ℕ) (j : cell C k)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    skeletonChainMap L (k + 1) k (ofCube _ (characteristicCube C k j) (cubeCoefficient τ k j a)) =
      ofCube L (cellCube C k j) (L.map (cellTransport τ k j) a) := by
  refine (skeletonChainMap_ofCube _ _).trans (ofCube_congr
    (ContinuousMap.ext fun d ↦ DFunLike.congr_fun (subtypeVal_comp_characteristicCube k j) d) ?_)
  rw [cubeCoefficient, Functor.map_comp, eqToHom_map, ConcreteCategory.comp_apply]
  exact eqToHom_apply_heq _ (L.map (cellTransport τ k j) a)

private theorem brownModel_boundary_twistedBaseChain_mem_supportedIn (n : ℕ)
    (x : cell C (n + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L n ((brownModel H R τ hC).twistedBaseChain L (n + 1) ⟨n + 1, x⟩ a) ∈
      supportedIn L (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) n := by
  have h := brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC n x a
  rw [← sub_add_cancel (boundary L n _)]
  refine add_mem (supportedIn_mono (skeletonLT_subset_skeletonLT_succ C n) _ h)
    (Submodule.sum_mem _ fun y _ ↦ ofCube_mem_supportedIn ?_ _)
  rintro _ ⟨d, rfl⟩
  exact cellCube_mem_skeletonLT_succ C n y d

/-- The twisted base chain `e_x^a` of an `(n + 1)`-cell `x` is the push-forward of a chain `c₁` of
the `(n + 1)`-skeleton, whose boundary is the image of a chain `w₀` of the `n`-skeleton. -/
private theorem exists_skeletonChainMap_eq_twistedBaseChain (n : ℕ) (x : cell C (n + 1))
    (a : L.obj (FundamentalGroupoid.mk b)) :
    ∃ (c₁ : (skeletonSystem C (restrictSystem L) (n + 1 + 1)).NormalizedTwistedCubicalChain
        (n + 1)) (w₀ : ((skeletonPair C (n + 1)).subspaceSystem
          (skeletonSystem C (restrictSystem L) (n + 1 + 1))).NormalizedTwistedCubicalChain n),
      skeletonChainMap L (n + 1 + 1) (n + 1) c₁ =
          (brownModel H R τ hC).twistedBaseChain L (n + 1) ⟨n + 1, x⟩ a ∧
        NormalizedTwistedCubicalChain.map (skeletonPair C (n + 1)).map.hom _ n w₀ =
          boundary _ n c₁ := by
  obtain ⟨c₁, hc₁⟩ := supportedIn_le_range_skeletonChainMap (C := C) (L := L) (n + 1 + 1)
    (n + 1) (brownModel_twistedBaseChain_mem_supportedIn (H := H) τ hC ⟨n + 1, x⟩ a)
  obtain ⟨w₀, hw₀⟩ := mem_range_map_of_skeletonChainMap_mem_supportedIn (k := n + 1)
    (u := boundary _ n c₁) (by
      rw [skeletonChainMap_boundary, hc₁]
      exact brownModel_boundary_twistedBaseChain_mem_supportedIn τ hC n x a)
  exact ⟨c₁, w₀, hc₁, hw₀⟩

/-- In the situation of `exists_skeletonChainMap_eq_twistedBaseChain`, the cubical connecting
morphism of the pair `(Xⁿ⁺¹, Xⁿ)` sends the class of the characteristic cube of `x`, with the
coefficient `a` transported to its origin, to the class of any cycle `z` of the `n`-skeleton whose
chain is `w₀`. -/
private theorem twistedCubicalHomologyδ_eq_homologyπ (n : ℕ) (x : cell C (n + 1))
    (a : L.obj (FundamentalGroupoid.mk b))
    (c₁ : (skeletonSystem C (restrictSystem L) (n + 1 + 1)).NormalizedTwistedCubicalChain (n + 1))
    (w₀ : ((skeletonPair C (n + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (n + 1 + 1))).NormalizedTwistedCubicalChain n)
    (hc₁ : skeletonChainMap L (n + 1 + 1) (n + 1) c₁ =
      (brownModel H R τ hC).twistedBaseChain L (n + 1) ⟨n + 1, x⟩ a)
    (hw₀ : NormalizedTwistedCubicalChain.map (skeletonPair C (n + 1)).map.hom _ n w₀ =
      boundary _ n c₁)
    (z : ((skeletonPair C (n + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
      (n + 1 + 1))).normalizedTwistedCubicalChainComplex.cycles n)
    (hz : ((skeletonPair C (n + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
      (n + 1 + 1))).normalizedTwistedCubicalChainComplex.iCycles n z = w₀) :
    (skeletonPair C (n + 1)).twistedCubicalHomologyδ _ (n + 1) n rfl
        (((skeletonPair C (n + 1)).twistedCubicalChainComplex _).homologyπ (n + 1)
          (twistedCubicalCycleOfCube (characteristicCube C (n + 1) x)
            (mapsTo_characteristicCube_boundary _ x) (cubeCoefficient τ (n + 1) x a))) =
      ((skeletonPair C (n + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
        (n + 1 + 1))).normalizedTwistedCubicalChainComplex.homologyπ n z := by
  refine twistedCubicalHomologyδ_homologyπ _ c₁ ?_ _ ((congrArg _ hz).trans hw₀)
  -- Modulo `Xⁿ`, the chain `c₁` is the characteristic cube of `x`.
  refine Eq.trans ?_ ((iCycles_twistedCubicalCycleOfCube _ _ _).trans
    (twistedCubicalChainOfCube_def _ _ _)).symm
  refine twistedCubicalChainComplexπ_f_eq_of_sub_mem_range
    (mem_range_map_of_skeletonChainMap_mem_supportedIn (k := n + 1) ?_)
  -- The subtraction in the goal lives in the chains of the ambient space of `skeletonPair`, which
  -- `rw [map_sub]` does not match up to reducible unfolding, so `map_sub` is applied by `refine`.
  convert brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn (H := H) τ hC ⟨n + 1, x⟩ a
    using 1
  refine (map_sub _ _ _).trans ?_
  rw [hc₁, skeletonChainMap_ofCube_characteristicCube]

/-- In the situation of `exists_skeletonChainMap_eq_twistedBaseChain` for an `(m + 2)`-cell, the
chain `w₀` of the `(m + 1)`-skeleton is a cycle, since its image is a boundary. -/
private theorem exists_iCycles_eq (m : ℕ)
    (c₁ : (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)).NormalizedTwistedCubicalChain
      (m + 1 + 1))
    (w₀ : ((skeletonPair C (m + 1 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1))).NormalizedTwistedCubicalChain (m + 1))
    (hw₀ : NormalizedTwistedCubicalChain.map (skeletonPair C (m + 1 + 1)).map.hom _ (m + 1) w₀ =
      boundary _ (m + 1) c₁) :
    ∃ z, ((skeletonPair C (m + 1 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
        (m + 1 + 1 + 1))).normalizedTwistedCubicalChainComplex.iCycles (m + 1) z = w₀ := by
  have hdw₀ : boundary _ m w₀ = 0 := by
    refine map_injective (L := skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1))
      (skeletonPair C (m + 1 + 1)).isEmbedding_map.injective m ?_
    have h₁ := LinearMap.congr_fun (map_boundary (skeletonPair C (m + 1 + 1)).map.hom
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)) m) w₀
    have h₂ := LinearMap.congr_fun
      (boundary_boundary (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)) m) c₁
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₁ h₂
    exact h₁.trans ((congrArg (boundary (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)) m)
      hw₀).trans (h₂.trans (map_zero _).symm))
  exact ⟨_, (((skeletonPair C (m + 1 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
    (m + 1 + 1 + 1))).normalizedTwistedCubicalChainComplex).iCycles_moduleCatCyclesMk (n := m + 1)
      w₀ m (by simp) (by rw [normalizedTwistedCubicalChainComplex_d_apply]; exact hdw₀)⟩

/-- In the situation of `exists_skeletonChainMap_eq_twistedBaseChain`, the chain `w₀` of the
`(m + 1)`-skeleton is, modulo the `m`-skeleton, the combination of the characteristic cubes of the
`(m + 1)`-cells `y` in the row of `x`, with the coefficients `a · m_{x,y}` transported to their
origins: their relative chains agree. -/
private theorem twistedCubicalChainComplexπ_f_coefficientMap_eq_sum (m : ℕ)
    (x : cell C (m + 1 + 1)) (a : L.obj (FundamentalGroupoid.mk b))
    (c₁ : (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)).NormalizedTwistedCubicalChain
      (m + 1 + 1))
    (w₀ : ((skeletonPair C (m + 1 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1))).NormalizedTwistedCubicalChain (m + 1))
    (hc₁ : skeletonChainMap L (m + 1 + 1 + 1) (m + 1 + 1) c₁ =
      (brownModel H R τ hC).twistedBaseChain L (m + 1 + 1) ⟨m + 1 + 1, x⟩ a)
    (hw₀ : NormalizedTwistedCubicalChain.map (skeletonPair C (m + 1 + 1)).map.hom _ (m + 1) w₀ =
      boundary _ (m + 1) c₁) :
    ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩).support.preimage (Sigma.mk (m + 1))
        sigma_mk_injective.injOn,
      ((skeletonPair C (m + 1)).twistedCubicalChainComplexπ
        (skeletonSystem C (restrictSystem L) (m + 1 + 1))).f (m + 1)
        (ofCube _ (characteristicCube C (m + 1) y) (cubeCoefficient τ (m + 1) y
          (op ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩ ⟨m + 1, y⟩) • a))) =
      ((skeletonPair C (m + 1)).twistedCubicalChainComplexπ
        (skeletonSystem C (restrictSystem L) (m + 1 + 1))).f (m + 1)
        (coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) (m + 1 + 1)).hom
          (m + 1) w₀) := by
  refine (map_sum _ _ _).symm.trans (twistedCubicalChainComplexπ_f_eq_of_sub_mem_range
    (mem_range_map_of_skeletonChainMap_mem_supportedIn (k := m + 1) ?_))
  -- Pushed to `X`, `w₀` is the boundary of the twisted base chain of `x`.
  have hψ := skeletonChainMap_map_skeletonPair (L := L) (m + 1 + 1) (m + 1) w₀
  rw [hw₀, skeletonChainMap_boundary, hc₁] at hψ
  -- As in `twistedCubicalHomologyδ_eq_homologyπ`, `map_sub` and `map_sum` are applied by
  -- unification.
  convert neg_mem
    (brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC (m + 1) x a) using 1
  refine (map_sub _ _ _).trans ?_
  rw [neg_sub, hψ]
  refine congrArg (· - _) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ ↦ ?_))
  exact skeletonChainMap_ofCube_characteristicCube τ _ y _

/-- **The twisted cellular boundary of Brown's model, on characteristic cubes.** The cellular
differential with coefficients in the restriction of `L` sends the class of the characteristic cube
of an `(m + 2)`-cell `x`, with a coefficient `a` at `b` transported to its origin, to the sum of the
classes of the characteristic cubes of the `(m + 1)`-cells `y` in the row of `x`, with the
coefficients `a · m_{x,y}` transported to their origins. -/
private theorem twistedCellularDifferential_twistedCubicalCycleOfCube (m : ℕ)
    (x : cell C (m + 1 + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C (restrictSystem L) (m + 1)
        (((skeletonPair C (m + 1 + 1)).twistedCubicalSingularHomologyIso
          (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)) (m + 1 + 1)).hom
          (((skeletonPair C (m + 1 + 1)).twistedCubicalChainComplex _).homologyπ (m + 1 + 1)
            (twistedCubicalCycleOfCube (characteristicCube C (m + 1 + 1) x)
              (mapsTo_characteristicCube_boundary _ x) (cubeCoefficient τ (m + 1 + 1) x a)))) =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩).support.preimage (Sigma.mk (m + 1))
          sigma_mk_injective.injOn,
        ((skeletonPair C (m + 1)).twistedCubicalSingularHomologyIso
          (skeletonSystem C (restrictSystem L) (m + 1 + 1)) (m + 1)).hom
          (((skeletonPair C (m + 1)).twistedCubicalChainComplex _).homologyπ (m + 1)
            (twistedCubicalCycleOfCube (characteristicCube C (m + 1) y)
              (mapsTo_characteristicCube_boundary _ y) (cubeCoefficient τ (m + 1) y
                (op ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩ ⟨m + 1, y⟩) • a)))) := by
  obtain ⟨c₁, w₀, hc₁, hw₀⟩ :=
    exists_skeletonChainMap_eq_twistedBaseChain (H := H) τ hC (m + 1) x a
  obtain ⟨z, hz⟩ := exists_iCycles_eq m c₁ w₀ hw₀
  have hδ := twistedCubicalHomologyδ_eq_homologyπ τ hC (m + 1) x a c₁ w₀ hc₁ hw₀ z hz
  -- Read the cellular differential as the cubical connecting morphism, the map to the pair of lower
  -- skeleta and the change of coefficients, through the comparison with singular homology.
  have h₁ := elementwise_of% ((skeletonPair C (m + 1 + 1))
    |>.twistedCubicalHomologyδ_comp_homologyMap_twistedCubicalToSingularMap
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)) (m + 1 + 1) (m + 1) rfl)
  have h₂ := elementwise_of% ((skeletonPair C (m + 1))
    |>.twistedCubicalHomologyπ_comp_twistedCubicalSingularHomologyIso_hom
      ((skeletonPair C (m + 1 + 1)).subspaceSystem
        (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1))) (m + 1))
  have h₃ := elementwise_of% ((skeletonPair C (m + 1))
    |>.twistedCubicalSingularHomologyIso_hom_naturality ((skeletonPair C (m + 1 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)))
    (skeletonPairSubspaceSystemIso C (restrictSystem L) (m + 1 + 1)).hom (m + 1))
  rw [twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ]
  -- The ambient spaces of the skeletal pairs are the skeleta only up to unfolding `skeletonPair`,
  -- so the composites are matched by `erw`.
  erw [ConcreteCategory.comp_apply, ← h₁, hδ, ConcreteCategory.comp_apply, ← h₂, ← h₃]
  rw [← map_sum]
  refine congrArg _ ?_
  rw [← map_sum]
  refine homologyMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalHomologyπ
    (P := skeletonPair C (m + 1)) (L := (skeletonPair C (m + 1 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (m + 1 + 1 + 1)))
    (K := skeletonSystem C (restrictSystem L) (m + 1 + 1))
    (skeletonPairSubspaceSystemIso C (restrictSystem L) (m + 1 + 1)).hom z _ ?_
  refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun y _ ↦
    (iCycles_twistedCubicalCycleOfCube _ _ _).trans (twistedCubicalChainOfCube_def _ _ _)).trans
      ((twistedCubicalChainComplexπ_f_coefficientMap_eq_sum τ hC m x a c₁ w₀ hc₁ hw₀).trans
        (congrArg _ (congrArg _ hz.symm))))

/-- The **transport from the base point to the centre of a cell**: the transport
`TauCeti.cellTransport` from `b` to the origin of the characteristic cube of the `k`-cell `j`,
followed by the image in `X` of the path class `TauCeti.characteristicCubeCenterPath` inside the
characteristic cube from its origin to the centre `map k j 0` of the cell. It moves a coefficient at
`b` to the fibre over the centre of `j`, where `TauCeti.twistedCellularChainGroupIso` reads the
cellular chains with local coefficients. -/
def cellCenterTransport (k : ℕ) (j : cell C k) :
    FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk (map k j 0 : X) :=
  cellTransport τ k j ≫ (eqToHom (congrArg FundamentalGroupoid.mk
      (DFunLike.congr_fun (subtypeVal_comp_characteristicCube k j) 0).symm) :
    FundamentalGroupoid.mk (cellCube C k j 0) ⟶
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal C)).obj
        ((FundamentalGroupoid.map (ContinuousMap.inclusion
          (skeletonLT C ((k + 1 : ℕ) : ℕ∞)).subset_complex)).obj
          (FundamentalGroupoid.mk (characteristicCube C k j 0)))) ≫
    (FundamentalGroupoid.map (ContinuousMap.subtypeVal C)).map (characteristicCubeCenterPath C k j)

/-- The transport `TauCeti.cellCenterTransport` is `TauCeti.cellTransport`, followed by the path
class inside the characteristic cube from its origin to the centre of the cell, read in `X`. -/
theorem cellCenterTransport_def (k : ℕ) (j : cell C k) :
    cellCenterTransport τ k j =
      cellTransport τ k j ≫ (eqToHom (congrArg FundamentalGroupoid.mk
          (DFunLike.congr_fun (subtypeVal_comp_characteristicCube k j) 0).symm) :
        FundamentalGroupoid.mk (cellCube C k j 0) ⟶
          (FundamentalGroupoid.map (ContinuousMap.subtypeVal C)).obj
            ((FundamentalGroupoid.map (ContinuousMap.inclusion
              (skeletonLT C ((k + 1 : ℕ) : ℕ∞)).subset_complex)).obj
              (FundamentalGroupoid.mk (characteristicCube C k j 0)))) ≫
        (FundamentalGroupoid.map (ContinuousMap.subtypeVal C)).map
          (characteristicCubeCenterPath C k j) :=
  (rfl)

private theorem restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient (k : ℕ)
    (j : cell C k) (a : L.obj (FundamentalGroupoid.mk b)) :
    (restrictSystem L).map (characteristicCubeCenterPath C k j) (cubeCoefficient τ k j a) =
      L.map (cellCenterTransport τ k j) a := by
  -- The left side is `L` transported along the composite path read in `X`, by definition of the
  -- pulled back system and of `cubeCoefficient`.
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
    ((L.map_comp _ _).symm.trans (congrArg L.map (Category.assoc _ _ _))) a)

/-- **The twisted cellular boundary of Brown's model.** Let `L` be a local system on `X` and `C` a
CW complex containing the path component of `b`. In the summands of the cellular chains of `C` with
coefficients in the restriction of `L` (`TauCeti.twistedCellularChainGroupIso`), the cellular
differential sends the coefficient `a ∈ L_b`, transported to the centre of an `(m + 2)`-cell `x`
by `TauCeti.cellCenterTransport`, to `(-1) ^ (m + 1)` times the sum, over the `(m + 1)`-cells `y`
in the row of `x` of Brown's twisting cocycle, of the coefficients `a · m_{x,y}` transported to the
centres of the cells `y`. The entry `m_{x,y}` acts on `L_b` through its degree-zero part, by
monodromy. -/
theorem twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι (m : ℕ)
    (x : cell C (m + 1 + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L)
        (m + 1)
        ((twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) (m + 1 + 1)).inv
          (Sigma.ι (fun j : cell C (m + 1 + 1) ↦ L.obj (FundamentalGroupoid.mk
            (map (m + 1 + 1) j 0 : X))) x (L.map (cellCenterTransport τ (m + 1 + 1) x) a))) =
      (-1 : R) ^ (m + 1) •
        ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩).support.preimage (Sigma.mk (m + 1))
            sigma_mk_injective.injOn,
          (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
            (ContinuousMap.subtypeVal C)).obj L) (m + 1)).inv
            (Sigma.ι (fun j : cell C (m + 1) ↦ L.obj (FundamentalGroupoid.mk
              (map (m + 1) j 0 : X))) y (L.map (cellCenterTransport τ (m + 1) y)
                (op ((brownModel H R τ hC).cocycle.m ⟨m + 1 + 1, x⟩ ⟨m + 1, y⟩) • a))) := by
  have key := twistedCellularDifferential_twistedCubicalCycleOfCube (H := H) τ hC m x a
  rw [twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube,
    restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient, map_smul] at key
  simp only [twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube,
    ← Finset.smul_sum] at key
  -- The signs combine since `(m + 2 choose 2) = (m + 1) + (m + 1 choose 2)`.
  have hs₁ : ((-1 : R) ^ (m + 1 + 1).choose 2) * (-1) ^ (m + 1).choose 2 = (-1) ^ (m + 1) := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, mul_one]
  have hs₂ : ((-1 : R) ^ (m + 1 + 1).choose 2) * (-1) ^ (m + 1 + 1).choose 2 = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have key' := congrArg (((-1 : R) ^ (m + 1 + 1).choose 2) • ·) key
  simp only [smul_smul, hs₂, one_smul, hs₁] at key'
  refine key'.trans (congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_))
  rw [restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient]
  -- The two sides differ only in how the fibres of the restriction of `L` are written.
  rfl

/-! ### The differential out of the `1`-cells -/

/-- Over the `0`-skeleton nothing is lost: since `C` has no `(-1)`-skeleton, the boundary of the
twisted base chain of a `1`-cell `x` is exactly the combination of the `0`-cubes of the `0`-cells
`y` in the row of `x`, with the coefficients `a · m_{x,y}` transported to them. -/
private theorem boundary_twistedBaseChain_one (x : cell C (0 + 1))
    (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L 0 ((brownModel H R τ hC).twistedBaseChain L (0 + 1) ⟨0 + 1, x⟩ a) =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩).support.preimage (Sigma.mk 0)
          sigma_mk_injective.injOn,
        ofCube L (cellCube C 0 y) (L.map (cellTransport τ 0 y)
          (op ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩ ⟨0, y⟩) • a)) := by
  have h := brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC 0 x a
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, supportedIn_empty,
    Submodule.mem_bot] at h
  exact sub_eq_zero.1 h

/-- In the situation of `exists_skeletonChainMap_eq_twistedBaseChain` for a `1`-cell `x`, the
chain `w₀` of the `0`-skeleton, after the coefficient identification, is the combination of the
characteristic cubes of the `0`-cells `y` in the row of `x`, with the coefficients `a · m_{x,y}`
transported to them. -/
private theorem coefficientMap_eq_sum_one (x : cell C (0 + 1))
    (a : L.obj (FundamentalGroupoid.mk b))
    (c₁ : (skeletonSystem C (restrictSystem L) (0 + 1 + 1)).NormalizedTwistedCubicalChain (0 + 1))
    (w₀ : ((skeletonPair C (0 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (0 + 1 + 1))).NormalizedTwistedCubicalChain 0)
    (hc₁ : skeletonChainMap L (0 + 1 + 1) (0 + 1) c₁ =
      (brownModel H R τ hC).twistedBaseChain L (0 + 1) ⟨0 + 1, x⟩ a)
    (hw₀ : NormalizedTwistedCubicalChain.map (skeletonPair C (0 + 1)).map.hom _ 0 w₀ =
      boundary _ 0 c₁) :
    coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).hom 0 w₀ =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩).support.preimage (Sigma.mk 0)
          sigma_mk_injective.injOn,
        ofCube _ (characteristicCube C 0 y) (cubeCoefficient τ 0 y
          (op ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩ ⟨0, y⟩) • a)) := by
  refine skeletonChainMap_injective (L := L) (0 + 1) 0 ?_
  -- Pushed to `X`, `w₀` is the boundary of the twisted base chain of `x`.
  have hψ := skeletonChainMap_map_skeletonPair (L := L) (0 + 1) 0 w₀
  rw [hw₀, skeletonChainMap_boundary, hc₁, boundary_twistedBaseChain_one τ hC x a] at hψ
  refine hψ.symm.trans (Eq.trans ?_ (map_sum _ _ _).symm)
  exact Finset.sum_congr rfl fun y _ ↦ (skeletonChainMap_ofCube_characteristicCube τ 0 y _).symm

/-- The class of a `0`-chain is the sum of the classes of its coefficients: if the chain of a
`0`-cycle `z` of the `0`-skeleton, after the coefficient identification, is the combination of the
characteristic cubes of the `0`-cells with coefficients `c y`, then its class in singular homology,
followed by the projection to `H₀(X⁰, X⁻¹)` and the coefficient identification, is the sum of the
classes `TauCeti.twistedZeroCellChain` of the `c y` at the points of these cubes. -/
private theorem twistedHomologyπ_homologyMap_homologyπ_zero (s : Finset (cell C 0))
    (c : ∀ y : cell C 0, (skeletonSystem C (restrictSystem L) (0 + 1)).obj
      (FundamentalGroupoid.mk (characteristicCube C 0 y 0)))
    (z : ((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
      (0 + 1 + 1))).normalizedTwistedCubicalChainComplex.cycles 0)
    (hz : coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).hom 0
        (((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
          (0 + 1 + 1))).normalizedTwistedCubicalChainComplex.iCycles 0 z) =
      ∑ y ∈ s, ofCube _ (characteristicCube C 0 y) (c y)) :
    (skeletonPair C 0).twistedHomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).hom 0
        ((skeletonPair C 0).twistedHomologyπ _ 0
          (HomologicalComplex.homologyMap (twistedCubicalToSingularMap _) 0
            ((((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
              (0 + 1 + 1))).normalizedTwistedCubicalChainComplex).homologyπ 0 z))) =
      ∑ y ∈ s, twistedZeroCellChain C (restrictSystem L) (characteristicCube C 0 y 0) (c y) := by
  -- The class of a `0`-cycle is read off its chain.
  have hπ : ∀ (M : ChainComplex (ModuleCat.{0} R) ℕ), M.homologyπ 0 =
      M.iCycles 0 ≫ M.pOpcycles 0 ≫ M.isoHomologyι₀.inv := fun M ↦ by
    rw [← Category.assoc, ← HomologicalComplex.homology_π_ι, Category.assoc,
      HomologicalComplex.isoHomologyι_hom_inv_id, Category.comp_id]
  -- The chain of `z` is the combination of the cubes with the coefficients `e.inv (c y)`.
  have hw := (coefficientMap_inv_hom_apply
    (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).symm _).symm.trans
      ((congrArg _ hz).trans (map_sum _ _ _))
  rw [ConcreteCategory.congr_hom (hπ _), ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hw]
  -- The chains of the complex are the normalized chains only up to unfolding the module
  -- structures, so the sums are pulled out by `erw`.
  erw [map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  -- The cube of `y` in the `0`-skeleton is a cube of the subspace of the pair `(X¹, X⁰)` only up to
  -- unfolding the pairs, so the steps are rewritten with `erw`.
  have h₀ : coefficientMap (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).symm.hom 0
      (ofCube _ (characteristicCube C 0 y) (c y)) =
      ofCube ((skeletonPair C (0 + 1)).subspaceSystem
          (skeletonSystem C (restrictSystem L) (0 + 1 + 1))) (characteristicCube C 0 y)
        ((skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).inv.app _ (c y)) :=
    coefficientMap_ofCube _ _ _
  have h₃ := (ConcreteCategory.comp_apply _ _ _).symm.trans
    (pOpcycles_comp_isoHomologyι₀_inv_ofCube ((skeletonPair C (0 + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (0 + 1 + 1))) (characteristicCube C 0 y)
      ((skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).inv.app _ (c y)))
  have h₁ := ConcreteCategory.congr_hom
    (ιNormalizedTwistedCubicalHomology₀_comp_homologyMap_twistedCubicalToSingularMap
      ((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L) (0 + 1 + 1)))
      (characteristicCube C 0 y 0))
    ((skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).inv.app _ (c y))
  have h₂ := ConcreteCategory.congr_hom
    (ιTwistedHomology₀_skeletonPair_subspaceSystem_comp_twistedHomologyπ C (restrictSystem L)
      (characteristicCube C 0 y 0))
    ((skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)).inv.app _ (c y))
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  erw [h₀, h₃, h₁]
  -- The coefficient identification is the identity on every fibre.
  exact h₂.trans (congrArg _ (ConcreteCategory.congr_hom
    (skeletonPairSubspaceSystemIso_inv_app C (restrictSystem L) (0 + 1) _) (c y)))

/-- The class of a coefficient at the point of the characteristic cube of a `0`-cell `y` is the
class of that coefficient transported to the centre of `y` along
`TauCeti.characteristicCubeCenterPath`. -/
private theorem twistedZeroCellChain_characteristicCube (y : cell C 0)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedZeroCellChain C (restrictSystem L) (characteristicCube C 0 y 0)
        (cubeCoefficient τ 0 y a) =
      twistedZeroCellChain C (restrictSystem L) (zeroCellCenter C y)
        (L.map (cellCenterTransport τ 0 y) a) := by
  -- The path class from the point of the cube to the centre, inside the `0`-skeleton.
  let q : FundamentalGroupoid.mk (characteristicCube C 0 y 0) ⟶
      FundamentalGroupoid.mk (zeroCellCenter C y) :=
    (characteristicCube C 0 y).pathClass 0 (diskHomeomorphCube 0 (diskCenter 0)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk
        (Subtype.ext (coe_characteristicCube_diskHomeomorphCube_diskCenter 0 y)))
  have hq : (FundamentalGroupoid.map (ContinuousMap.inclusion
      (skeletonLT C ((0 + 1 : ℕ) : ℕ∞)).subset_complex)).map q =
        characteristicCubeCenterPath C 0 y := by
    rw [characteristicCubeCenterPath_def]
    exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))
  -- Transport along `q` in the restriction to the `0`-skeleton is transport along its image.
  have hmap : (skeletonSystem C (restrictSystem L) 1).map q (cubeCoefficient τ 0 y a) =
      L.map (cellCenterTransport τ 0 y) a :=
    (congrArg (fun p ↦ (restrictSystem L).map p (cubeCoefficient τ 0 y a)) hq).trans
      (restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient τ 0 y a)
  have h := ConcreteCategory.congr_hom (map_ιTwistedHomology₀
    (skeletonSystem C (restrictSystem L) 1) q) (cubeCoefficient τ 0 y a)
  refine (ConcreteCategory.congr_hom (twistedZeroCellChain_def C (restrictSystem L) _) _).trans ?_
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (twistedZeroCellChain_def C (restrictSystem L) _) _).symm
  refine (ConcreteCategory.comp_apply _ _ _).trans
    (Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm)
  refine congrArg _ ?_
  rw [← hmap]
  exact h.symm.trans (ConcreteCategory.comp_apply _ _ _)

/-- **The twisted cellular boundary of Brown's model out of the `1`-cells.** Let `L` be a local
system on `X` and `C` a CW complex containing the path component of `b`. The cellular differential
with coefficients in the restriction of `L` sends the coefficient `a ∈ L_b`, transported to the
centre of a `1`-cell `x` by `TauCeti.cellCenterTransport`, to the sum, over the `0`-cells `y` in
the row of `x` of Brown's twisting cocycle, of the classes `TauCeti.twistedZeroCellChain` of the
coefficients `a · m_{x,y}` transported to the points `y`. The entry `m_{x,y}` acts on `L_b` through
its degree-zero part, by monodromy. This is the case `m = -1` of
`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`, with the classes
`TauCeti.twistedZeroCellChain`, which exhibit `H₀(X⁰; L)` as the coproduct of the fibres over the
`0`-cells (`TauCeti.isColimitCofanιTwistedHomology₀ZeroCellCenter`), in place of the summands of
`TauCeti.twistedCellularChainGroupIso`. -/
theorem twistedCellularDifferential_zero_twistedCellularChainGroupIso_inv_ι (x : cell C 1)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) 0
        ((twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) 1).inv
          (Sigma.ι (fun j : cell C 1 ↦ L.obj (FundamentalGroupoid.mk (map 1 j 0 : X))) x
            (L.map (cellCenterTransport τ 1 x) a))) =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨1, x⟩).support.preimage (Sigma.mk 0)
          sigma_mk_injective.injOn,
        twistedZeroCellChain C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) (zeroCellCenter C y)
          (L.map (cellCenterTransport τ 0 y)
            (op ((brownModel H R τ hC).cocycle.m ⟨1, x⟩ ⟨0, y⟩) • a)) := by
  obtain ⟨c₁, w₀, hc₁, hw₀⟩ := exists_skeletonChainMap_eq_twistedBaseChain (H := H) τ hC 0 x a
  -- In degree `0` every chain is a cycle.
  obtain ⟨z, hz⟩ : ∃ z, (((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C
      (restrictSystem L) (0 + 1 + 1))).normalizedTwistedCubicalChainComplex).iCycles 0 z = w₀ :=
    ⟨_, (((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
      (0 + 1 + 1))).normalizedTwistedCubicalChainComplex).iCycles_moduleCatCyclesMk (n := 0) w₀ 0
        ChainComplex.next_nat_zero (by rw [HomologicalComplex.shape _ 0 0 (by simp)]; rfl)⟩
  have hδ := twistedCubicalHomologyδ_eq_homologyπ τ hC 0 x a c₁ w₀ hc₁ hw₀ z hz
  -- The coefficient at the centre of `x` is that of its characteristic cube, transported.
  have key := twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube (m := 0)
    (restrictSystem L) x (cubeCoefficient τ (0 + 1) x a)
  rw [restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient,
    Nat.choose_eq_zero_of_lt (by norm_num : 0 + 1 < 2), pow_zero, one_smul] at key
  -- Read the cellular differential as the cubical connecting morphism, the map to the pair of lower
  -- skeleta and the change of coefficients, through the comparison with singular homology.
  have h₁ := elementwise_of% ((skeletonPair C (0 + 1))
    |>.twistedCubicalHomologyδ_comp_homologyMap_twistedCubicalToSingularMap
      (skeletonSystem C (restrictSystem L) (0 + 1 + 1)) (0 + 1) 0 rfl)
  erw [← key, twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ,
    ConcreteCategory.comp_apply, ← h₁, hδ, ConcreteCategory.comp_apply]
  refine (twistedHomologyπ_homologyMap_homologyπ_zero _ _ z ((congrArg _ hz).trans
    (coefficientMap_eq_sum_one τ hC x a c₁ w₀ hc₁ hw₀))).trans ?_
  exact Finset.sum_congr rfl fun y _ ↦ twistedZeroCellChain_characteristicCube τ y _

end Brown

end TauCeti
