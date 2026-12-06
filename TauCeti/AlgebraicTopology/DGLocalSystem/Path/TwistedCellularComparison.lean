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
`(m + 1)`-cell `x` and a coefficient `a ∈ L_b`,

`d [x, T_x a] = (-1) ^ m ∑_y [y, T_y (a · m_{x,y})]`

(`TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`), the sum running over
the `m`-cells `y` in the row of `x`. Here `[j, c]` is the coefficient `c` in the summand of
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
`(-1) ^ (n choose 2)` in consecutive degrees combine to `(-1) ^ m`.

For a `1`-cell `x` the target is the degree-zero group `H₀(X⁰, X⁻¹; L)`, where there are no
relative cycles of cubes to compare. There the `(-1)`-skeleton is empty, so the boundary of `e_x^a`
is exactly the combination of the points of the `0`-cells `y` with the transported coefficients
`a · m_{x,y}`. Its class is read through the comparison of cubical and singular homology in degree
zero, which sends the class of a coefficient at a point to the class of the same coefficient
(`ιNormalizedTwistedCubicalHomology₀_comp_homologyMap_twistedCubicalToSingularMap`), and the
classes of coefficients over the centres of the `0`-cells are the summands of the cellular
chains in degree zero (`TauCeti.ι_twistedCellularChainGroupIso_zero_inv`).

## Main definitions

* `TauCeti.cellCenterTransport τ k j`: the transport from `b` to the centre of the cell `j`.

## Main results

* `TauCeti.twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι`: the cellular
  differential with local coefficients, in the summands of the cells, is given by the entries of
  Brown's twisting cocycle.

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

private theorem brownModel_boundary_twistedBaseChain_mem_supportedIn (m : ℕ)
    (x : cell C (m + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    boundary L m ((brownModel H R τ hC).twistedBaseChain L (m + 1) ⟨m + 1, x⟩ a) ∈
      supportedIn L (skeletonLT C ((m + 1 : ℕ) : ℕ∞) : Set X) m := by
  have h := brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC m x a
  rw [← sub_add_cancel (boundary L m _)]
  refine add_mem (supportedIn_mono (skeletonLT_subset_skeletonLT_succ C m) _ h)
    (Submodule.sum_mem _ fun y _ ↦ ofCube_mem_supportedIn ?_ _)
  rintro _ ⟨d, rfl⟩
  exact cellCube_mem_skeletonLT_succ C m y d

/-- The twisted base chain `e_x^a` of an `(m + 1)`-cell `x` is the push-forward of a chain `c₁` of
the `(m + 1)`-skeleton, whose boundary is the image of a chain `w₀` of the `m`-skeleton. -/
private theorem exists_skeletonChainMap_eq_twistedBaseChain (m : ℕ) (x : cell C (m + 1))
    (a : L.obj (FundamentalGroupoid.mk b)) :
    ∃ (c₁ : (skeletonSystem C (restrictSystem L) (m + 1 + 1)).NormalizedTwistedCubicalChain
        (m + 1)) (w₀ : ((skeletonPair C (m + 1)).subspaceSystem
          (skeletonSystem C (restrictSystem L) (m + 1 + 1))).NormalizedTwistedCubicalChain m),
      skeletonChainMap L (m + 1 + 1) (m + 1) c₁ =
          (brownModel H R τ hC).twistedBaseChain L (m + 1) ⟨m + 1, x⟩ a ∧
        NormalizedTwistedCubicalChain.map (skeletonPair C (m + 1)).map.hom _ m w₀ =
          boundary _ m c₁ := by
  obtain ⟨c₁, hc₁⟩ := supportedIn_le_range_skeletonChainMap (C := C) (L := L) (m + 1 + 1)
    (m + 1) (brownModel_twistedBaseChain_mem_supportedIn (H := H) τ hC ⟨m + 1, x⟩ a)
  obtain ⟨w₀, hw₀⟩ := mem_range_map_of_skeletonChainMap_mem_supportedIn (k := m + 1)
    (u := boundary _ m c₁) (by
      rw [skeletonChainMap_boundary, hc₁]
      exact brownModel_boundary_twistedBaseChain_mem_supportedIn τ hC m x a)
  exact ⟨c₁, w₀, hc₁, hw₀⟩

/-- In the situation of `exists_skeletonChainMap_eq_twistedBaseChain`, `w₀` is a cycle `z` of the
`m`-skeleton, and the cubical connecting morphism of the pair `(Xᵐ⁺¹, Xᵐ)` sends the class of the
characteristic cube of `x`, with the coefficient `a` transported to its origin, to the class of
`z`. -/
private theorem exists_twistedCubicalHomologyδ_eq (m : ℕ) (x : cell C (m + 1))
    (a : L.obj (FundamentalGroupoid.mk b))
    (c₁ : (skeletonSystem C (restrictSystem L) (m + 1 + 1)).NormalizedTwistedCubicalChain (m + 1))
    (w₀ : ((skeletonPair C (m + 1)).subspaceSystem
      (skeletonSystem C (restrictSystem L) (m + 1 + 1))).NormalizedTwistedCubicalChain m)
    (hc₁ : skeletonChainMap L (m + 1 + 1) (m + 1) c₁ =
      (brownModel H R τ hC).twistedBaseChain L (m + 1) ⟨m + 1, x⟩ a)
    (hw₀ : NormalizedTwistedCubicalChain.map (skeletonPair C (m + 1)).map.hom _ m w₀ =
      boundary _ m c₁) :
    ∃ z, ((skeletonPair C (m + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
        (m + 1 + 1))).normalizedTwistedCubicalChainComplex.iCycles m z = w₀ ∧
      (skeletonPair C (m + 1)).twistedCubicalHomologyδ _ (m + 1) m rfl
          (((skeletonPair C (m + 1)).twistedCubicalChainComplex _).homologyπ (m + 1)
            (twistedCubicalCycleOfCube (characteristicCube C (m + 1) x)
              (mapsTo_characteristicCube_boundary _ x) (cubeCoefficient τ (m + 1) x a))) =
        ((skeletonPair C (m + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
          (m + 1 + 1))).normalizedTwistedCubicalChainComplex.homologyπ m z := by
  -- The chain `w₀` is a cycle, since its image in `Xᵐ⁺¹` is a boundary.
  have hdw₀ (j : ℕ) : ((skeletonPair C (m + 1)).subspaceSystem (skeletonSystem C
      (restrictSystem L) (m + 1 + 1))).normalizedTwistedCubicalChainComplex.d m j w₀ = 0 := by
    by_cases hj : (ComplexShape.down ℕ).Rel m j
    · obtain rfl : m = j + 1 := hj.symm
      rw [normalizedTwistedCubicalChainComplex_d_apply]
      refine map_injective (L := skeletonSystem C (restrictSystem L) (j + 1 + 1 + 1))
        (skeletonPair C (j + 1 + 1)).isEmbedding_map.injective j ?_
      have h₁ := LinearMap.congr_fun (map_boundary (skeletonPair C (j + 1 + 1)).map.hom
        (skeletonSystem C (restrictSystem L) (j + 1 + 1 + 1)) j) w₀
      have h₂ := LinearMap.congr_fun
        (boundary_boundary (skeletonSystem C (restrictSystem L) (j + 1 + 1 + 1)) j) c₁
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h₁ h₂
      exact h₁.trans ((congrArg (boundary (skeletonSystem C (restrictSystem L) (j + 1 + 1 + 1)) j)
        hw₀).trans (h₂.trans (map_zero _).symm))
    · rw [HomologicalComplex.shape _ _ _ hj]
      rfl
  refine ⟨_, (((skeletonPair C (m + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
    (m + 1 + 1))).normalizedTwistedCubicalChainComplex).iCycles_moduleCatCyclesMk (n := m) w₀ _ rfl
      (hdw₀ _), ?_⟩
  refine twistedCubicalHomologyδ_homologyπ _ c₁ ?_ _ ((congrArg _
    (HomologicalComplex.iCycles_moduleCatCyclesMk ..)).trans hw₀)
  -- Modulo `Xᵐ⁺¹`, the chain `c₁` is the characteristic cube of `x`.
  refine Eq.trans ?_ ((iCycles_twistedCubicalCycleOfCube _ _ _).trans
    (twistedCubicalChainOfCube_def _ _ _)).symm
  refine twistedCubicalChainComplexπ_f_eq_of_sub_mem_range
    (mem_range_map_of_skeletonChainMap_mem_supportedIn (k := m + 1) ?_)
  -- The subtraction in the goal lives in the chains of the ambient space of `skeletonPair`, which
  -- `rw [map_sub]` does not match up to reducible unfolding, so `map_sub` is applied by `refine`.
  convert brownModel_twistedBaseChain_sub_ofCube_mem_supportedIn (H := H) τ hC ⟨m + 1, x⟩ a
    using 1
  refine (map_sub _ _ _).trans ?_
  rw [hc₁, skeletonChainMap_ofCube_characteristicCube]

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
  -- As in `exists_twistedCubicalHomologyδ_eq`, `map_sub` and `map_sum` are applied by unification.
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
  obtain ⟨c₁, w₀, hc₁, hw₀⟩ := exists_skeletonChainMap_eq_twistedBaseChain (H := H) τ hC (m + 1) x a
  obtain ⟨z, hz, hδ⟩ := exists_twistedCubicalHomologyδ_eq τ hC (m + 1) x a c₁ w₀ hc₁ hw₀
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

/-- For a `1`-cell `x`, in the situation of `exists_skeletonChainMap_eq_twistedBaseChain`, the chain
`w₀` of the `0`-skeleton is the combination of the characteristic points of the `0`-cells `y` in
the row of `x`, with the coefficients `a · m_{x,y}` transported to them. There is nothing to work
modulo, since the `0`-skeleton has no lower skeleton. -/
private theorem coefficientMap_eq_sum_ofCube_characteristicCube_zero (x : cell C (0 + 1))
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
        ofCube _ (characteristicCube C 0 y)
          (cubeCoefficient τ 0 y (op ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩ ⟨0, y⟩) • a)) := by
  refine skeletonChainMap_injective (L := L) (0 + 1) 0 (sub_eq_zero.1 ?_)
  -- Pushed to `X`, `w₀` is the boundary of the twisted base chain of `x`.
  have hψ := skeletonChainMap_map_skeletonPair (L := L) (0 + 1) 0 w₀
  rw [hw₀, skeletonChainMap_boundary, hc₁] at hψ
  -- No chain is supported in the empty `(-1)`-skeleton.
  have h := brownModel_boundary_twistedBaseChain_sub_mem_supportedIn (H := H) τ hC 0 x a
  have h₀ : supportedIn L (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) 0 = ⊥ := by
    rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty]
    exact le_bot_iff.1 (supportedIn_le fun _ hc _ ↦ absurd (hc ⟨0, rfl⟩) (Set.notMem_empty _))
  rw [h₀, Submodule.mem_bot] at h
  rw [← hψ]
  -- The sum lives in the chains of the ambient space of `skeletonPair`, which `map_sum` does not
  -- match up to reducible unfolding, so it is applied by unification.
  exact (congrArg (_ - ·) ((map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ ↦
    skeletonChainMap_ofCube_characteristicCube τ 0 y _))).trans h

/-- **The twisted cellular boundary of Brown's model out of a `1`-cell, on characteristic cubes.**
The cellular differential with coefficients in the restriction of `L` sends the class of the
characteristic cube of a `1`-cell `x`, with a coefficient `a` at `b` transported to its origin, to
the sum of the classes of the characteristic points of the `0`-cells `y` in the row of `x`, with the
coefficients `a · m_{x,y}` transported to them. -/
private theorem twistedCellularDifferential_zero_twistedCubicalCycleOfCube (x : cell C (0 + 1))
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C (restrictSystem L) 0
        (((skeletonPair C (0 + 1)).twistedCubicalSingularHomologyIso
          (skeletonSystem C (restrictSystem L) (0 + 1 + 1)) (0 + 1)).hom
          (((skeletonPair C (0 + 1)).twistedCubicalChainComplex _).homologyπ (0 + 1)
            (twistedCubicalCycleOfCube (characteristicCube C (0 + 1) x)
              (mapsTo_characteristicCube_boundary _ x) (cubeCoefficient τ (0 + 1) x a)))) =
      ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩).support.preimage (Sigma.mk 0)
          sigma_mk_injective.injOn,
        twistedZeroCellChain C (restrictSystem L) (characteristicCube C 0 y 0)
          (cubeCoefficient τ 0 y (op ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩ ⟨0, y⟩) • a)) := by
  obtain ⟨c₁, w₀, hc₁, hw₀⟩ := exists_skeletonChainMap_eq_twistedBaseChain (H := H) τ hC 0 x a
  obtain ⟨z, hz, hδ⟩ := exists_twistedCubicalHomologyδ_eq τ hC 0 x a c₁ w₀ hc₁ hw₀
  have hw := coefficientMap_eq_sum_ofCube_characteristicCube_zero τ hC x a c₁ w₀ hc₁ hw₀
  have h₁ := elementwise_of% ((skeletonPair C (0 + 1))
    |>.twistedCubicalHomologyδ_comp_homologyMap_twistedCubicalToSingularMap
      (skeletonSystem C (restrictSystem L) (0 + 1 + 1)) (0 + 1) 0 rfl)
  rw [twistedCellularDifferential_eq_twistedHomologyδ_comp_twistedHomologyπ]
  -- The ambient spaces of the skeletal pairs are the skeleta only up to unfolding `skeletonPair`,
  -- so the composites are matched by `erw`.
  erw [ConcreteCategory.comp_apply, ← h₁, hδ, ConcreteCategory.comp_apply]
  -- In degree zero, the class of the cycle `z` is read off its underlying chain `w₀`.
  have hπ := ConcreteCategory.congr_hom (((Iso.eq_comp_inv (ChainComplex.isoHomologyι₀
    ((skeletonPair C (0 + 1)).subspaceSystem (skeletonSystem C (restrictSystem L)
      (0 + 1 + 1))).normalizedTwistedCubicalChainComplex)).2
        (HomologicalComplex.homology_π_ι 0)).trans (Category.assoc _ _ _)) z
  rw [ConcreteCategory.comp_apply, hz] at hπ
  rw [hπ, ← coefficientMap_hom_inv_apply
    (skeletonPairSubspaceSystemIso C (restrictSystem L) (0 + 1)) w₀, hw]
  -- Each of the five maps distributes over the sum. Their domains are the chains and homology of
  -- the skeleta only up to unfolding `skeletonPair` and `skeletonPairSubspaceSystemIso`, so
  -- `map_sum` is matched by `erw`, one named map at a time from the innermost out.
  erw [map_sum (coefficientMap _ 0),
    map_sum (ConcreteCategory.hom (C := ModuleCat R) (HomologicalComplex.pOpcycles _ 0 ≫ _)),
    map_sum (ConcreteCategory.hom (C := ModuleCat R) (HomologicalComplex.homologyMap _ 0)),
    map_sum (ConcreteCategory.hom ((skeletonPair C 0).twistedHomologyπ _ 0)),
    map_sum (ConcreteCategory.hom ((skeletonPair C 0).twistedHomologyCoefficientMap _ 0))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  -- For the same reason, the class of each characteristic point is computed by `erw`: undo the
  -- change of coefficients, which is the identity on the fibres, then read the degree-zero class of
  -- the point in cubical and then in singular homology.
  erw [coefficientMap_ofCube, skeletonPairSubspaceSystemIso_inv_app, ConcreteCategory.id_apply,
    pOpcycles_comp_isoHomologyι₀_inv_ofCube]
  erw [ConcreteCategory.congr_hom
    (ιNormalizedTwistedCubicalHomology₀_comp_homologyMap_twistedCubicalToSingularMap _ _)]
  exact ConcreteCategory.congr_hom
    (ιTwistedHomology₀_skeletonPair_subspaceSystem_comp_twistedHomologyπ C (restrictSystem L) _) _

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

/-- The twisted cellular boundary of Brown's model out of a cell of dimension at least `2`. -/
private theorem twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι_succ (m : ℕ)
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

/-- The coefficient of a `0`-cell `y` transported to its characteristic point has the same class in
`H₀(X⁰, X⁻¹; L)` as the coefficient transported to the centre of `y` by
`TauCeti.cellCenterTransport`. -/
private theorem twistedZeroCellChain_characteristicCube_zero (y : cell C 0)
    (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedZeroCellChain C (restrictSystem L) (characteristicCube C 0 y 0)
        (cubeCoefficient τ 0 y a) =
      (twistedCellularChainGroupIso C (restrictSystem L) 0).inv
        (Sigma.ι (fun j : cell C 0 ↦ L.obj (FundamentalGroupoid.mk (map 0 j 0 : X))) y
          (L.map (cellCenterTransport τ 0 y) a)) := by
  -- The path of the characteristic cube from its origin to the centre of `y`, in the `0`-skeleton.
  let q : FundamentalGroupoid.mk (characteristicCube C 0 y 0) ⟶
      FundamentalGroupoid.mk (zeroCellCenter C y) :=
    (characteristicCube C 0 y).pathClass 0 (diskHomeomorphCube 0 (diskCenter 0)) ≫
      eqToHom (congrArg FundamentalGroupoid.mk (Subtype.ext
        ((coe_characteristicCube_diskHomeomorphCube_diskCenter 0 y).trans
          (coe_zeroCellCenter y).symm)))
  have hq : (skeletonSystem C (restrictSystem L) 1).map q (cubeCoefficient τ 0 y a) =
      L.map (cellCenterTransport τ 0 y) a := by
    rw [← restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient,
      characteristicCubeCenterPath_def]
    -- The restricted system transports along the image of `q` in `C`.
    refine congrArg (fun p ↦ ((restrictSystem L).map p) (cubeCoefficient τ 0 y a)) ?_
    -- The fundamental groupoid of the `0`-skeleton is typed through `skeletonObj`, which blocks
    -- rewriting; the image of the composite is split by unification.
    exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))
  have h := ConcreteCategory.congr_hom
    (ι_twistedCellularChainGroupIso_zero_inv C (restrictSystem L) y)
    (L.map (cellCenterTransport τ 0 y) a)
  -- The fibres of the restricted systems agree only up to unfolding, so the composites are
  -- evaluated by unification.
  refine Eq.trans ?_ ((ConcreteCategory.comp_apply _ _ _).symm.trans h).symm
  exact (ConcreteCategory.congr_hom (twistedZeroCellChain_def C (restrictSystem L) _) _).trans
    ((ConcreteCategory.comp_apply _ _ _).trans ((congrArg _ ((map_ιTwistedHomology₀_apply _ q
      _).symm.trans (congrArg _ hq))).trans ((ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (twistedZeroCellChain_def C (restrictSystem L) _) _).symm)))

/-- The twisted cellular boundary of Brown's model out of a `1`-cell. -/
private theorem twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι_zero
    (x : cell C (0 + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) 0
        ((twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) (0 + 1)).inv
          (Sigma.ι (fun j : cell C (0 + 1) ↦ L.obj (FundamentalGroupoid.mk
            (map (0 + 1) j 0 : X))) x (L.map (cellCenterTransport τ (0 + 1) x) a))) =
      (-1 : R) ^ 0 •
        ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩).support.preimage (Sigma.mk 0)
            sigma_mk_injective.injOn,
          (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
            (ContinuousMap.subtypeVal C)).obj L) 0).inv
            (Sigma.ι (fun j : cell C 0 ↦ L.obj (FundamentalGroupoid.mk
              (map 0 j 0 : X))) y (L.map (cellCenterTransport τ 0 y)
                (op ((brownModel H R τ hC).cocycle.m ⟨0 + 1, x⟩ ⟨0, y⟩) • a))) := by
  have key := twistedCellularDifferential_zero_twistedCubicalCycleOfCube (H := H) τ hC x a
  rw [twistedCubicalSingularHomologyIso_hom_homologyπ_characteristicCube,
    restrictSystem_map_characteristicCubeCenterPath_cubeCoefficient] at key
  -- The sign `(-1) ^ (1 choose 2)` is `1`.
  rw [Nat.choose_eq_zero_of_lt (by norm_num), pow_zero, one_smul] at key
  rw [pow_zero, one_smul]
  exact key.trans (Finset.sum_congr rfl fun y _ ↦
    twistedZeroCellChain_characteristicCube_zero τ y _)

/-- **The twisted cellular boundary of Brown's model.** Let `L` be a local system on `X` and `C` a
CW complex containing the path component of `b`. In the summands of the cellular chains of `C` with
coefficients in the restriction of `L` (`TauCeti.twistedCellularChainGroupIso`), the cellular
differential sends the coefficient `a ∈ L_b`, transported to the centre of an `(m + 1)`-cell `x`
by `TauCeti.cellCenterTransport`, to `(-1) ^ m` times the sum, over the `m`-cells `y` in the row of
`x` of Brown's twisting cocycle, of the coefficients `a · m_{x,y}` transported to the centres of the
cells `y`. The entry `m_{x,y}` acts on `L_b` through its degree-zero part, by monodromy. -/
theorem twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι (m : ℕ)
    (x : cell C (m + 1)) (a : L.obj (FundamentalGroupoid.mk b)) :
    twistedCellularDifferential C
        ((LocalCoefficientSystem.pullback (X := TopCat.of C) (ContinuousMap.subtypeVal C)).obj L) m
        ((twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
          (ContinuousMap.subtypeVal C)).obj L) (m + 1)).inv
          (Sigma.ι (fun j : cell C (m + 1) ↦ L.obj (FundamentalGroupoid.mk
            (map (m + 1) j 0 : X))) x (L.map (cellCenterTransport τ (m + 1) x) a))) =
      (-1 : R) ^ m •
        ∑ y ∈ ((brownModel H R τ hC).cocycle.m ⟨m + 1, x⟩).support.preimage (Sigma.mk m)
            sigma_mk_injective.injOn,
          (twistedCellularChainGroupIso C ((LocalCoefficientSystem.pullback (X := TopCat.of C)
            (ContinuousMap.subtypeVal C)).obj L) m).inv
            (Sigma.ι (fun j : cell C m ↦ L.obj (FundamentalGroupoid.mk
              (map m j 0 : X))) y (L.map (cellCenterTransport τ m y)
                (op ((brownModel H R τ hC).cocycle.m ⟨m + 1, x⟩ ⟨m, y⟩) • a))) := by
  rcases m with _ | m
  · exact twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι_zero τ hC x a
  · exact twistedCellularDifferential_twistedCellularChainGroupIso_inv_ι_succ τ hC m x a

end Brown

end TauCeti
