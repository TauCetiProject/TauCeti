/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Cohomology
public import TauCeti.Topology.CWComplex.Classical.Sphere.Map

/-!
# Postcomposing the attaching map of a cell attached to a sphere

For `f : Sᵏ → Sⁿ⁺¹` and a self-map `g` of `Sⁿ⁺¹`, the map
`TauCeti.sphereMappingConeCompLeftMap f g : Sⁿ⁺¹ ∪_f Dᵏ⁺¹ → Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹`,
`(p, e) ↦ (C g p, e)`, is `g` on `Sⁿ⁺¹` and carries the attached disk identically onto the
attached disk. For `n + 1 < k`, its action on the two cell generators of the cohomology is:

* if `g` has degree `b`, it pulls the generator `u` of `Hⁿ⁺¹` back to `b • u'`
  (`TauCeti.singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeSphereClass`);
* if `g` fixes the pole of `Sⁿ⁺¹`, it pulls the generator `v` of `Hᵏ⁺¹` back to the generator `v'`
  (`TauCeti.singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCellClass`).

The first statement holds for every `g`: the inclusion of `Sⁿ⁺¹` into each of the two complexes is
cellular (`TauCeti.isCellular_sphereMappingConeIncl`) and carries the class of the `(n + 1)`-cell
of `Sⁿ⁺¹` to that of the complex, and `TauCeti.sphereMappingConeCompLeftMap f g` restricts to `g`
on `Sⁿ⁺¹`. For the second, a self-map of `Sⁿ⁺¹` fixing the pole is cellular
(`TauCeti.isCellular_sphereCWComplex_iff`), hence so is
`TauCeti.sphereMappingConeCompLeftMap f g` (`TauCeti.isCellular_sphereMappingConeCompLeftMap`),
and it carries the characteristic map of the `(k + 1)`-cell onto that of the `(k + 1)`-cell.

## Main declarations

* `TauCeti.isCellular_sphereMappingConeIncl`: the inclusion of `Sⁿ⁺¹` is cellular.
* `TauCeti.isCellular_sphereMappingConeCompLeftMap`: for `g` fixing the pole,
  `TauCeti.sphereMappingConeCompLeftMap f g` is cellular.
* `TauCeti.singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeSphereClass`,
  `TauCeti.singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCellClass`: the
  action on the cohomology generators.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (the two-cell complexes used for the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric Set Topology Topology.RelCWComplex

namespace TauCeti

section Cellular

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 ≤ k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- **The inclusion of `Sⁿ⁺¹` into `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` is cellular**: it carries the characteristic map
of each cell of `Sⁿ⁺¹` onto that of the corresponding cell of the complex. -/
theorem isCellular_sphereMappingConeIncl :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h hk f
    IsCellular (sphere (0 : EuclideanSpace ℝ ι) 1) (sphereMappingCone f)
      (TopCat.ofHom (sphereMappingConeIncl f)) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk f
  refine isCellular_of_map_eq _ _ (fun _ hx ↦ (notMem_empty _ hx).elim) fun m i ↦
    ⟨sphereMappingConeSphereCell h hk f i, fun y _ _ ↦ ?_⟩
  rw [TopCat.ofHom_apply, coe_sphereMappingConeIncl_apply, map_sphereMappingConeSphereCell_apply]

/-- On cellular chains, the inclusion of `Sⁿ⁺¹` into `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` sends the basis vector of a
cell of `Sⁿ⁺¹` to the basis vector of the corresponding cell of the complex. -/
theorem cellularChainGroupMap_sphereMappingConeIncl_cellularChainBasis (R : Type) [Ring R]
    {m : ℕ} (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    letI := sphereCWComplex h
    letI := sphereMappingConeCWComplex h hk f
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeIncl h hk f) (ModuleCat.of R R) m
        (cellularChainBasis _ R m i) =
      cellularChainBasis _ R m (sphereMappingConeSphereCell h hk f i) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk f
  refine cellularChainGroupMap_cellularChainBasis _ _ _ R fun y _ _ ↦ ?_
  rw [TopCat.ofHom_apply, coe_sphereMappingConeIncl_apply, map_sphereMappingConeSphereCell_apply]

variable (g : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- `TauCeti.sphereMappingConeCompLeftMap f g` carries the characteristic map of the `(k + 1)`-cell
of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` onto that of `Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹`. -/
theorem sphereMappingConeCompLeftMap_map_sphereMappingConeTopCell (y : Fin (k + 1) → ℝ)
    (hy : letI := sphereMappingConeCWComplex h hk f
      map (k + 1) (sphereMappingConeTopCell h hk f) y ∈ sphereMappingCone f) :
    letI := sphereMappingConeCWComplex h hk f
    letI := sphereMappingConeCWComplex h hk (g.comp f)
    (sphereMappingConeCompLeftMap f g ⟨_, hy⟩ :
        EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      map (k + 1) (sphereMappingConeTopCell h hk (g.comp f)) y := by
  rw [coe_sphereMappingConeCompLeftMap_apply]
  simp only [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_apply]
  exact sphereMappingConeDiskMap_comp_left f g _

/-- **`TauCeti.sphereMappingConeCompLeftMap f g` is cellular when `g` fixes the pole**: on
`Sⁿ⁺¹` it is `g`, cellular by `TauCeti.isCellular_sphereCWComplex_iff`, followed by the cellular
inclusion, and it maps the open `(k + 1)`-cell onto the open `(k + 1)`-cell. -/
theorem isCellular_sphereMappingConeCompLeftMap (hg : g (spherePolePoint h) = spherePolePoint h) :
    letI := sphereMappingConeCWComplex h hk f
    letI := sphereMappingConeCWComplex h hk (g.comp f)
    IsCellular (sphereMappingCone f) (sphereMappingCone (g.comp f))
      (TopCat.ofHom (sphereMappingConeCompLeftMap f g)) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk f
  let _ := sphereMappingConeCWComplex h hk (g.comp f)
  have hgc := (isCellular_sphereCWComplex_iff h n.succ_ne_zero).2 hg
  rintro m ⟨p, hpC⟩ hp
  obtain ⟨l, hl, j, y, hy, rfl⟩ := CWComplex.mem_skeletonLT_iff.1 hp
  rw [mem_ofPred_eq]
  by_cases hlk : l = k + 1
  · -- a point of the open `(k + 1)`-cell stays in the open `(k + 1)`-cell
    subst hlk
    obtain rfl := eq_sphereMappingConeTopCell h hk f j
    exact CWComplex.mem_skeletonLT_iff.2 ⟨k + 1, hl, sphereMappingConeTopCell h hk (g.comp f), y,
      hy, (sphereMappingConeCompLeftMap_map_sphereMappingConeTopCell h hk f g y hpC).symm⟩
  · -- a point `(a, 0)` of an open cell of `Sⁿ⁺¹` goes to `(g a, 0)`
    obtain ⟨i, rfl⟩ := exists_sphereMappingConeSphereCell_eq h hk f hlk j
    have ha : map l i y ∈ sphere (0 : EuclideanSpace ℝ ι) 1 :=
      closedCell_subset_complex l i ⟨y, ball_subset_closedBall hy, rfl⟩
    have hp' : (⟨_, hpC⟩ : sphereMappingCone f) = sphereMappingConeIncl f ⟨_, ha⟩ :=
      Subtype.ext ((map_sphereMappingConeSphereCell_apply h hk f i y).trans
        (coe_sphereMappingConeIncl_apply f ⟨_, ha⟩).symm)
    rw [TopCat.ofHom_apply, hp', ← ContinuousMap.comp_apply,
      sphereMappingConeCompLeftMap_comp_sphereMappingConeIncl, ContinuousMap.comp_apply]
    exact isCellular_sphereMappingConeIncl h hk (g.comp f) m
      (hgc m (CWComplex.mem_skeletonLT_iff.2 ⟨l, hl, i, y, hy, rfl⟩))

/-- On cellular chains, `TauCeti.sphereMappingConeCompLeftMap f g`, for `g` fixing the pole, sends
the basis vector of the `(k + 1)`-cell to the basis vector of the `(k + 1)`-cell. -/
theorem cellularChainGroupMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCell (R : Type)
    [Ring R] (hg : g (spherePolePoint h) = spherePolePoint h) :
    letI := sphereMappingConeCWComplex h hk f
    letI := sphereMappingConeCWComplex h hk (g.comp f)
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeCompLeftMap h hk f g hg)
        (ModuleCat.of R R) (k + 1)
        (cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk f)) =
      cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk (g.comp f)) := by
  let _ := sphereMappingConeCWComplex h hk f
  let _ := sphereMappingConeCWComplex h hk (g.comp f)
  refine cellularChainGroupMap_cellularChainBasis _ _ _ R fun y _ hy ↦ ?_
  rw [TopCat.ofHom_apply]
  exact sphereMappingConeCompLeftMap_map_sphereMappingConeTopCell h hk f g y hy

end Cellular

section Homology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (R : Type) [Ring R]

/-- The cellular differential of `Sⁿ⁺¹` out of degree `n + 1` vanishes. For `n ≥ 1` its target
carries no cell, and for `n = 0` both ends of the `1`-cell lie at the single `0`-cell. -/
private lemma cellularChainComplex_sphere_d_succ_eq_zero :
    letI := sphereCWComplex h
    (cellularChainComplex (sphere (0 : EuclideanSpace ℝ ι) 1) (ModuleCat.of R R)).d (n + 1) n =
      0 := by
  let _ := sphereCWComplex h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let _ := uniqueCellZeroSphereCWComplex h one_ne_zero
    rw [cellularChainComplex_d, (cellularDifferential_eq_zero_iff _ R 0).2 fun i j ↦
      cellularIncidence_zero_eq_zero_of_subsingleton R i j]
    simp
  · refine cellularChainComplex_d_eq_zero_of_isEmpty_or _ _ (.inr ?_)
    have := finite_sphereCWComplex h
    have : Finite (cell (sphere (0 : EuclideanSpace ℝ ι) 1) n) :=
      RelCWComplex.FiniteType.finite_cell n
    rw [← Finite.card_eq_zero_iff, nat_card_cell_sphereCWComplex h n]
    simp [hn.ne']

/-- The class of `r` times the `(n + 1)`-cell of `Sⁿ⁺¹` is carried, by the inclusion of `Sⁿ⁺¹` into
`Sⁿ⁺¹ ∪_f Dᵏ⁺¹`, to the class corresponding to `r` in `H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`, for every
`f`. -/
private lemma exists_map_sphereMappingConeIncl_eq (r : R) :
    ∃ x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)),
      ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1),
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
            (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeIncl f)) x =
          (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r := by
  let _ := sphereCWComplex h
  have := finite_sphereCWComplex h
  let _ := uniqueCellSphereCWComplex h n.succ_ne_zero
  let K := cellularChainComplex (sphere (0 : EuclideanSpace ℝ ι) 1) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1)
      (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)))) n (by simp)
    (by rw [cellularChainComplex_sphere_d_succ_eq_zero h R]; rfl)
  refine ⟨(cellularSingularHomologyIsoOfCWComplex _ (ModuleCat.of R R) (n + 1)).hom
    (K.homologyπ (n + 1) z), fun f ↦ ?_⟩
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le f
  let c := sphereMappingConeSphereCell h hk.le f
    (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1))
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c)) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  rw [sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk f r c z'
    (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeIncl h hk.le f) R (n + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk]
  congr 1
  rw [map_smul, cellularChainGroupMap_sphereMappingConeIncl_cellularChainBasis]

variable (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- **`TauCeti.sphereMappingConeCompLeftMap f g` multiplies the homology class of the `(n + 1)`-cell
by the degree of `g`**: it sends the class corresponding to `r` in
`H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R` to the class corresponding to `b • r` in
`H_{n+1}(Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹; R) ≅ R`, when `g` has degree `b`. -/
theorem map_sphereMappingConeCompLeftMap_sphereMappingConeSingularHomologySphereLinearEquiv_symm
    {b : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = b • 𝟙 _) (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompLeftMap f g))
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r) =
      (sphereMappingConeSingularHomologySphereLinearEquiv h R hk (g.comp f)).symm (b • r) := by
  obtain ⟨x, hx⟩ := exists_map_sphereMappingConeIncl_eq h hk R r
  have hgx : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) x = b • x := by
    rw [hg]
    exact LinearMap.congr_fun (ModuleCat.hom_zsmul b (𝟙 _)) x
  rw [← hx f, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← TopCat.ofHom_comp,
    sphereMappingConeCompLeftMap_comp_sphereMappingConeIncl, TopCat.ofHom_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, hgx, map_zsmul, map_zsmul, hx (g.comp f)]

/-- **`TauCeti.sphereMappingConeCompLeftMap f g` preserves the homology class of the
`(k + 1)`-cell when `g` fixes the pole**: it sends the class corresponding to `r` in
`H_{k+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R` to the class corresponding to `r` in
`H_{k+1}(Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹; R) ≅ R`. -/
theorem map_sphereMappingConeCompLeftMap_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm
    (hg : g (spherePolePoint h) = spherePolePoint h) (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompLeftMap f g))
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm r) =
      (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk (g.comp f)).symm r := by
  let _ := sphereMappingConeCWComplex h hk.le f
  let _ := sphereMappingConeCWComplex h hk.le (g.comp f)
  have := finite_sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le (g.comp f)
  let K := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let K' := cellularChainComplex (sphereMappingCone (g.comp f)) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le (g.comp f)))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  rw [sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk f r z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk (g.comp f) r z'
      (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeCompLeftMap h hk.le f g hg) R (k + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk]
  congr 1
  rw [map_smul,
    cellularChainGroupMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCell h hk.le f g R hg]

end Homology

section Cohomology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (R : Type) [CommRing R]

/-- `TauCeti.sphereMappingConeCompLeftMap f g` pulls the generator of
`Hⁿ⁺¹(Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹; R)` back to `b` times the generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)`, when
`g` has degree `b`. -/
theorem singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeSphereClass {b : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = b • 𝟙 _) :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompLeftMap f g)) (n + 1)
        (sphereMappingConeSphereClass h hk (g.comp f) R) =
      b • sphereMappingConeSphereClass h hk f R := by
  apply (sphereMappingConeSingularCohomologySphereLinearEquiv h hk f R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [map_zsmul,
    sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass,
    sphereMappingConeSingularCohomologySphereLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    map_sphereMappingConeCompLeftMap_sphereMappingConeSingularHomologySphereLinearEquiv_symm h hk
      R f g hg,
    map_zsmul, map_zsmul, singularKronecker_sphereMappingConeSphereClass]

/-- `TauCeti.sphereMappingConeCompLeftMap f g` pulls the generator of
`Hᵏ⁺¹(Sⁿ⁺¹ ∪_{g ∘ f} Dᵏ⁺¹; R)` back to the generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)`, when `g` fixes
the pole. -/
theorem singularCohomologyMap_sphereMappingConeCompLeftMap_sphereMappingConeTopCellClass
    (hg : g (spherePolePoint h) = spherePolePoint h) :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompLeftMap f g)) (k + 1)
        (sphereMappingConeTopCellClass h hk (g.comp f) R) =
      sphereMappingConeTopCellClass h hk f R := by
  apply (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk f R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    map_sphereMappingConeCompLeftMap_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm h hk
      R f g hg,
    singularKronecker_sphereMappingConeTopCellClass]

end Cohomology

end TauCeti
