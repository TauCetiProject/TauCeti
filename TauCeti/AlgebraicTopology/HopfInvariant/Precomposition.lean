/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.HopfInvariant.Basic
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.Topology.CWComplex.Classical.Map

/-!
# Precomposition and the Hopf invariant

For `f : Sᵏ → Sⁿ⁺¹` and a self-map `g` of `Sᵏ`, the map
`TauCeti.sphereMappingConeCompMap f g : Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹ → Sⁿ⁺¹ ∪_f Dᵏ⁺¹`, `(p, e) ↦ (p, C g e)`,
is the identity on `Sⁿ⁺¹` and the cone `C g` over `g` on the attached disk. It is cellular
(`TauCeti.isCellular_sphereMappingConeCompMap`), so its action on homology is read off cellular
chains: it fixes the cells of `Sⁿ⁺¹`, and on the top cell it acts by the degree of the cone over `g`
on `(Dᵏ⁺¹, Sᵏ)`, which is the degree `a` of `g`
(`TauCeti.singularHomologyMap_diskBoundaryPairSphereCone`). Dually, it pulls the generator `u` of
`Hⁿ⁺¹` back to the generator `u'`, and the generator `v` of `Hᵏ⁺¹` back to `a • v'`.

For the Hopf invariant (`k + 1 = 2(n + 1)`), naturality of the cup product then gives
`u' ⌣ u' = H(f) • a • v'`, that is, **`H(f ∘ g) = deg g * H(f)`**
(`TauCeti.hopfInvariant_comp`). Precomposing with a map of degree `-1`, such as a reflection,
therefore changes the sign of the Hopf invariant: this corrects the orientation of the source
sphere.

## Main declarations

* `TauCeti.sphereMappingConeCompMap`: the map `Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹ → Sⁿ⁺¹ ∪_f Dᵏ⁺¹`.
* `TauCeti.diskBoundaryPairSphereCone`: the cone over a self-map of `Sᵐ⁻¹`, as a self-map of the
  pair `(Dᵐ, Sᵐ⁻¹)`.
* `TauCeti.singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass`,
  `TauCeti.singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass`: the
  action on the cohomology generators.
* `TauCeti.hopfInvariant_comp`: `H(f ∘ g) = deg g * H(f)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (properties of the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

section ConeMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : C(sphere (0 : E) 1, sphere (0 : F) 1))
  (g : C(sphere (0 : E) 1, sphere (0 : E) 1))

/-- The cone over `g` carries the disk attached along `f ∘ g` to the disk attached along `f`. -/
theorem sphereMappingConeDiskMap_comp {x : E} (hx : ‖x‖ ≤ 1) :
    ((sphereMappingConeDiskMap (f.comp g) x).1,
        g.sphereCone (sphereMappingConeDiskMap (f.comp g) x).2) =
      sphereMappingConeDiskMap f (g.sphereCone x) := by
  refine Prod.ext ?_ ?_
  · rw [sphereMappingConeDiskMap_fst, sphereMappingConeDiskMap_fst, ContinuousMap.coe_sphereCone,
      sphereCone_sphereCone]
    rfl
  · rw [sphereMappingConeDiskMap_snd, sphereMappingConeDiskMap_snd,
      ContinuousMap.norm_sphereCone_apply, ContinuousMap.coe_sphereCone,
      sphereCone_smul (sub_nonneg.2 hx)]

/-- The map `Sⁿ ∪_{f ∘ g} Dᵏ⁺¹ → Sⁿ ∪_f Dᵏ⁺¹`, `(p, e) ↦ (p, C g e)`, which is the identity on `Sⁿ`
and the cone `C g` over `g` on the attached disk
(`TauCeti.sphereMappingConeCompMap_sphereMappingConeDiskMap`). -/
def sphereMappingConeCompMap : C(sphereMappingCone (f.comp g), sphereMappingCone f) where
  toFun p := ⟨((p : F × E).1, g.sphereCone (p : F × E).2), by
    obtain ⟨a, ha, hp⟩ | ⟨x, hx, hp⟩ := (mem_sphereMappingCone _).1 p.property <;> rw [← hp]
    -- a point `(a, 0)` of the sphere is fixed, and a point of the disk moves along `C g`
    · exact (mem_sphereMappingCone f).2 (Or.inl ⟨a, ha, by simp⟩)
    · rw [sphereMappingConeDiskMap_comp f g (mem_closedBall_zero_iff.1 hx)]
      exact (mem_sphereMappingCone f).2 (Or.inr ⟨_, by simpa using hx, rfl⟩)⟩
  continuous_toFun := by fun_prop

/-- `TauCeti.sphereMappingConeCompMap f g` keeps the first coordinate and applies the cone over `g`
to the second. -/
@[simp]
theorem coe_sphereMappingConeCompMap_apply (p : sphereMappingCone (f.comp g)) :
    (sphereMappingConeCompMap f g p : F × E) = ((p : F × E).1, g.sphereCone (p : F × E).2) :=
  (rfl)

/-- On the attached disk, `TauCeti.sphereMappingConeCompMap f g` is the cone over `g`. -/
theorem sphereMappingConeCompMap_sphereMappingConeDiskMap {x : E} (hx : ‖x‖ ≤ 1)
    (hxC : sphereMappingConeDiskMap (f.comp g) x ∈ sphereMappingCone (f.comp g)) :
    (sphereMappingConeCompMap f g ⟨_, hxC⟩ : F × E) =
      sphereMappingConeDiskMap f (g.sphereCone x) :=
  sphereMappingConeDiskMap_comp f g hx

/-- `TauCeti.coe_sphereMappingConeCompMap_apply` for the morphism of `TopCat` it defines. -/
theorem coe_ofHom_sphereMappingConeCompMap_apply (p : sphereMappingCone (f.comp g)) :
    ((TopCat.ofHom (sphereMappingConeCompMap f g) : TopCat.of (sphereMappingCone (f.comp g)) ⟶
        TopCat.of (sphereMappingCone f)) p : F × E) =
      ((p : F × E).1, g.sphereCone (p : F × E).2) :=
  (rfl)

end ConeMap

section DiskCone

variable {m : ℕ}
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin m)) 1, sphere (0 : EuclideanSpace ℝ (Fin m)) 1))

/-- The cone over a self-map `g` of the unit sphere `Sᵐ⁻¹`, as a self-map of the pair `(Dᵐ, Sᵐ⁻¹)`:
it is `C g` on the disk and `g` on its boundary sphere. -/
def diskBoundaryPairSphereCone : diskBoundaryPair.{u} m ⟶ diskBoundaryPair.{u} m :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ULift.up ⟨g.sphereCone x.down, by
      simpa using mem_closedBall_zero_iff.1 x.down.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun s ↦ ULift.up (g s.down), by fun_prop⟩)
    (TopCat.ext fun s ↦ ULift.ext (Subtype.ext
      (ContinuousMap.sphereCone_apply_coe g s.down).symm))

/-- On the disk, `TauCeti.diskBoundaryPairSphereCone g` is the cone over `g`. -/
theorem coe_diskBoundaryPairSphereCone_fst_apply_down (x : (diskBoundaryPair.{u} m).fst) :
    ((TopPair.Hom.fst (diskBoundaryPairSphereCone.{u} g) x).down : EuclideanSpace ℝ (Fin m)) =
      g.sphereCone x.down :=
  (rfl)

end DiskCone

section DiskConeDegree

variable {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (R : A) {m : ℕ}
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
  {a : ℤ} (hg : ((AlgebraicTopology.singularHomologyFunctor A (m + 1)).obj R).map
    (TopCat.ofHom g) = a • 𝟙 _)

include hg in
/-- On the boundary sphere, the cone over a self-map `g` of `Sᵐ⁺¹` of degree `a` acts on reduced
homology by `a`. -/
private theorem reducedSingularHomologyFunctor_map_diskBoundaryPairSphereCone_snd :
    (reducedSingularHomologyFunctor R (m + 1)).map
        (TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g)) = a • 𝟙 _ := by
  -- On the boundary, the cone is `g` conjugated by the homeomorphism `ULift.down`.
  let e : TopCat.diskBoundary.{0} (m + 1 + 1) ≅ TopCat.of (sphere (0 : EuclideanSpace ℝ
      (Fin (m + 1 + 1))) 1) :=
    TopCat.isoOfHomeo Homeomorph.ulift
  have hsnd : TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g) = e.hom ≫ TopCat.ofHom g ≫ e.inv :=
    rfl
  have hmap : ((AlgebraicTopology.singularHomologyFunctor A (m + 1)).obj R).map
      (TopPair.Hom.snd (diskBoundaryPairSphereCone.{0} g)) = a • 𝟙 _ := by
    rw [hsnd, Functor.map_comp, Functor.map_comp, hg, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul, ← Functor.map_comp, e.hom_inv_id]
    exact congrArg (a • ·) (CategoryTheory.Functor.map_id _ _)
  rw [← cancel_mono ((reducedSingularHomologySuccIso R m).hom.app _),
    (reducedSingularHomologySuccIso R m).hom.naturality, hmap, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

include hg in
/-- **The cone over a map of degree `a` has degree `a` on the disk pair.** If `g : Sᵐ⁺¹ → Sᵐ⁺¹`
acts on `Hₘ₊₁(Sᵐ⁺¹; R)` by `a`, then the cone over `g` acts on `Hₘ₊₂(Dᵐ⁺², Sᵐ⁺¹; R)` by `a`. -/
theorem singularHomologyMap_diskBoundaryPairSphereCone :
    TopPair.singularHomologyMap (diskBoundaryPairSphereCone.{0} g) R (m + 1 + 1) = a • 𝟙 _ := by
  -- the reduced connecting morphism of the disk pair is an isomorphism, natural in the pair
  have := TopPair.isIso_reducedSingularHomologyδ_of_contractibleSpace
    (diskBoundaryPair.{0} (m + 1 + 1)) R (m + 1)
  rw [← cancel_mono ((diskBoundaryPair.{0} (m + 1 + 1)).reducedSingularHomologyδ R (m + 1)),
    ← TopPair.reducedSingularHomologyδ_naturality,
    reducedSingularHomologyFunctor_map_diskBoundaryPairSphereCone_snd R g hg,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

end DiskConeDegree

section Cellular

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 ≤ k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))

/-- `TauCeti.sphereMappingConeCompMap f g` fixes the characteristic map of a cell of `Sⁿ⁺¹`. -/
theorem sphereMappingConeCompMap_map_sphereMappingConeSphereCell {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m)
    (y : Fin m → ℝ)
    (hy : letI := sphereMappingConeCWComplex h hk (f.comp g)
      map m (sphereMappingConeSphereCell h hk (f.comp g) i) y ∈ sphereMappingCone (f.comp g)) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    (sphereMappingConeCompMap f g ⟨_, hy⟩ : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      map m (sphereMappingConeSphereCell h hk f i) y := by
  rw [coe_sphereMappingConeCompMap_apply]
  simp only [map_sphereMappingConeSphereCell_apply, ContinuousMap.sphereCone_apply_zero]

/-- On the `(k + 1)`-cell, `TauCeti.sphereMappingConeCompMap f g` is the cone over `g`, read through
the radial homeomorphism of the characteristic maps. -/
theorem sphereMappingConeCompMap_map_sphereMappingConeTopCell
    (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ ≤ 1)
    (hxC : letI := sphereMappingConeCWComplex h hk (f.comp g)
      map (k + 1) (sphereMappingConeTopCell h hk (f.comp g))
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph x) ∈
          sphereMappingCone (f.comp g)) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    (sphereMappingConeCompMap f g ⟨_, hxC⟩ :
        EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      map (k + 1) (sphereMappingConeTopCell h hk f)
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph (g.sphereCone x)) := by
  simp only [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_unitBallHomeomorph]
  exact sphereMappingConeDiskMap_comp f g hx

/-- **`TauCeti.sphereMappingConeCompMap f g` is cellular**: it fixes the cells of `Sⁿ⁺¹` and maps
the open `(k + 1)`-cell into itself. -/
theorem isCellular_sphereMappingConeCompMap :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    IsCellular (sphereMappingCone (f.comp g)) (sphereMappingCone f)
      (TopCat.ofHom (sphereMappingConeCompMap f g)) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  rintro m ⟨p, hpC⟩ hp
  obtain ⟨l, hl, j, y, hy, rfl⟩ := CWComplex.mem_skeletonLT_iff.1 hp
  -- the point of the subtype is the ambient point
  change ((sphereMappingConeCompMap f g ⟨_, hpC⟩ : sphereMappingCone f) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) ∈ skeletonLT _ (m : ℕ∞)
  refine CWComplex.mem_skeletonLT_iff.2 ⟨l, hl, ?_⟩
  by_cases hlk : l = k + 1
  · subst hlk
    obtain rfl := eq_sphereMappingConeTopCell h hk (f.comp g) j
    obtain ⟨x, rfl⟩ := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.surjective y
    have hx : ‖x‖ < 1 := (EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_lt_one_iff.1
      (mem_ball_zero_iff.1 hy)
    refine ⟨sphereMappingConeTopCell h hk f, _, mem_ball_zero_iff.2
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_lt_one_iff.2 (by simpa using hx)),
      (sphereMappingConeCompMap_map_sphereMappingConeTopCell h hk f g x hx.le hpC).symm⟩
  · obtain ⟨i, rfl⟩ := exists_sphereMappingConeSphereCell_eq h hk (f.comp g) hlk j
    exact ⟨sphereMappingConeSphereCell h hk f i, y, hy,
      (sphereMappingConeCompMap_map_sphereMappingConeSphereCell h hk f g i y hpC).symm⟩

/-- On a cell of `Sⁿ⁺¹`, `TauCeti.sphereMappingConeCompMap f g` carries the characteristic pair
map of the cell in `Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹` to that of the same cell in `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`. -/
theorem characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    characteristicCellPairMap (sphereMappingCone (f.comp g))
        (sphereMappingConeSphereCell h hk (f.comp g) i) ≫
      skeletonPairMap _ _ (isCellular_sphereMappingConeCompMap h hk f g) m =
    characteristicCellPairMap (sphereMappingCone f) (sphereMappingConeSphereCell h hk f i) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
  rw [TopPair.Hom.fst_comp, skeletonPairMap_fst, TopCat.comp_app]
  -- the characteristic map is applied through `TopCat.Hom`, which `rw` does not see through
  erw [coe_characteristicCellPairMap_fst_apply]
  refine (congrArg Subtype.val (skeletonMap_apply (sphereMappingCone (f.comp g))
    (sphereMappingCone f) (isCellular_sphereMappingConeCompMap h hk f g) (m + 1) _)).trans ?_
  rw [coe_ofHom_sphereMappingConeCompMap_apply]
  dsimp only
  erw [coe_characteristicCellPairMap_fst_apply]
  simp only [map_sphereMappingConeSphereCell_apply, ContinuousMap.sphereCone_apply_zero]

/-- On the `(k + 1)`-cell, `TauCeti.sphereMappingConeCompMap f g` carries the characteristic pair
map of the cell in `Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹` to the cone over `g` followed by the characteristic pair
map of the cell in `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`. -/
theorem characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap_top :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    characteristicCellPairMap (sphereMappingCone (f.comp g))
        (sphereMappingConeTopCell h hk (f.comp g)) ≫
      skeletonPairMap _ _ (isCellular_sphereMappingConeCompMap h hk f g) (k + 1) =
    diskBoundaryPairSphereCone g ≫
      characteristicCellPairMap (sphereMappingCone f) (sphereMappingConeTopCell h hk f) := by
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, skeletonPairMap_fst, TopCat.comp_app,
    TopCat.comp_app]
  -- the characteristic map is applied through `TopCat.Hom`, which `rw` does not see through
  erw [coe_characteristicCellPairMap_fst_apply]
  refine (congrArg Subtype.val (skeletonMap_apply (sphereMappingCone (f.comp g))
    (sphereMappingCone f) (isCellular_sphereMappingConeCompMap h hk f g) (k + 1 + 1) _)).trans ?_
  rw [coe_ofHom_sphereMappingConeCompMap_apply]
  dsimp only
  erw [coe_characteristicCellPairMap_fst_apply, coe_diskBoundaryPairSphereCone_fst_apply_down]
  simp only [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_unitBallHomeomorph]
  exact sphereMappingConeDiskMap_comp f g (mem_closedBall_zero_iff.1 x.down.property)

end Cellular

section Homology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  (R : Type) [Ring R]

/-- On cellular chains, `TauCeti.sphereMappingConeCompMap f g` fixes the basis vector of a cell of
`Sⁿ⁺¹`. -/
theorem cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeSphereCell {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    letI := sphereMappingConeCWComplex h hk.le (f.comp g)
    letI := sphereMappingConeCWComplex h hk.le f
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeCompMap h hk.le f g) (ModuleCat.of R R) m
        (cellularChainBasis _ R m (sphereMappingConeSphereCell h hk.le (f.comp g) i)) =
      cellularChainBasis _ R m (sphereMappingConeSphereCell h hk.le f i) := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  simpa only [one_smul] using cellularChainGroupMap_cellularChainBasis_of_comp_eq _ _ _ R (𝟙 _)
    (c := 1) (by rw [TopPair.singularHomologyMap_id, one_smul])
    ((characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap h hk.le f g i).trans
      (Category.id_comp _).symm)

/-- On cellular chains, `TauCeti.sphereMappingConeCompMap f g` multiplies the basis vector of the
`(k + 1)`-cell by the degree of `g`. -/
theorem cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeTopCell {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) :
    letI := sphereMappingConeCWComplex h hk.le (f.comp g)
    letI := sphereMappingConeCWComplex h hk.le f
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeCompMap h hk.le f g) (ModuleCat.of R R)
        (k + 1) (cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le (f.comp g))) =
      a • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f) := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact cellularChainGroupMap_cellularChainBasis_of_comp_eq _ _ _ R _
    (singularHomologyMap_diskBoundaryPairSphereCone _ g hg)
    (characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap_top h hk.le f g)

/-- **`TauCeti.sphereMappingConeCompMap f g` preserves the homology class of the `(n + 1)`-cell**:
it sends the class corresponding to `r` in `H_{n+1}(Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹; R) ≅ R` to the class
corresponding to `r` in `H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`. -/
theorem singularHomologyMap_sphereMappingConeCompMap_sphereLinearEquiv_symm (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompMap f g))
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk (f.comp g)).symm r) =
      (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le (f.comp g)
  have := finite_sphereMappingConeCWComplex h hk.le f
  let c := sphereMappingConeSphereCell h hk.le (f.comp g)
    (letI := sphereCWComplex h; letI := uniqueCellSphereCWComplex h n.succ_ne_zero
      (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)))
  let c' := sphereMappingConeSphereCell h hk.le f
    (letI := sphereCWComplex h; letI := uniqueCellSphereCWComplex h n.succ_ne_zero
      (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)))
  let K := cellularChainComplex (sphereMappingCone (f.comp g)) (ModuleCat.of R R)
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c)) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c')) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  rw [sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk (f.comp g) r c z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk f r c' z'
      (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeCompMap h hk.le f g) R (n + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk,
    ← cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeSphereCell h hk f g R,
    ← map_smul]

/-- **`TauCeti.sphereMappingConeCompMap f g` multiplies the homology class of the `(k + 1)`-cell by
the degree of `g`**: it sends the class corresponding to `r` in
`H_{k+1}(Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹; R) ≅ R` to the class corresponding to `a • r` in
`H_{k+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`, when `g` has degree `a`. -/
theorem singularHomologyMap_sphereMappingConeCompMap_topCellLinearEquiv_symm {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompMap f g))
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk (f.comp g)).symm r) =
      (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm (a • r) := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le (f.comp g)
  have := finite_sphereMappingConeCWComplex h hk.le f
  let K := cellularChainComplex (sphereMappingCone (f.comp g)) (ModuleCat.of R R)
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le (f.comp g)))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    ((a • r) • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  rw [sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk (f.comp g) r z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk f (a • r) z'
      (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeCompMap h hk.le f g) R (k + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk]
  congr 1
  rw [map_smul,
    cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeTopCell h hk f g R hg,
    smul_assoc, smul_comm]

end Homology

section Cohomology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  (R : Type) [CommRing R]

/-- `TauCeti.sphereMappingConeCompMap f g` pulls the generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` back to
the generator of `Hⁿ⁺¹(Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹; R)`. -/
theorem singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompMap f g)) (n + 1)
        (sphereMappingConeSphereClass h hk f R) =
      sphereMappingConeSphereClass h hk (f.comp g) R := by
  apply (sphereMappingConeSingularCohomologySphereLinearEquiv h hk (f.comp g) R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass,
    sphereMappingConeSingularCohomologySphereLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    singularHomologyMap_sphereMappingConeCompMap_sphereLinearEquiv_symm,
    singularKronecker_sphereMappingConeSphereClass]

/-- `TauCeti.sphereMappingConeCompMap f g` pulls the generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R)` back to
`a` times the generator of `Hᵏ⁺¹(Sⁿ⁺¹ ∪_{f ∘ g} Dᵏ⁺¹; R)`, when `g` has degree `a`. -/
theorem singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompMap f g)) (k + 1)
        (sphereMappingConeTopCellClass h hk f R) =
      a • sphereMappingConeTopCellClass h hk (f.comp g) R := by
  apply (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk (f.comp g) R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [map_zsmul,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    singularHomologyMap_sphereMappingConeCompMap_topCellLinearEquiv_symm h hk f g R hg,
    map_zsmul, map_zsmul, singularKronecker_sphereMappingConeTopCellClass]

end Cohomology

section Hopf

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 3 + 1))) 1))

attribute [local instance 1100] ModuleCat.instLinear

/-- **Precomposition multiplies the Hopf invariant by the degree.** If `g : S²ⁿ⁺³ → S²ⁿ⁺³` has
degree `a`, that is, acts on `H₂ₙ₊₃(S²ⁿ⁺³; ℤ)` as multiplication by `a`, then
`H(f ∘ g) = a * H(f)` for every `f : S²ⁿ⁺³ → Sⁿ⁺²`. -/
theorem hopfInvariant_comp {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 3)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g) = a • 𝟙 _) :
    hopfInvariant h (f.comp g) = a * hopfInvariant h f := by
  have hk : n + 1 + 1 < 2 * n + 3 := by omega
  rw [hopfInvariant_eq_iff,
    ← singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass h hk f g,
    TopCat.singularCup_naturality, singularCup_sphereMappingConeSphereClass_self, map_zsmul,
    singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass h hk f g ℤ hg,
    smul_smul, mul_comm (hopfInvariant h f) a]

end Hopf


end TauCeti
