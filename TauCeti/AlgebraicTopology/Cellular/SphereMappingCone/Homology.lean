/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
public import TauCeti.AlgebraicTopology.Cellular.EdgeIncidence
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Singular
public import TauCeti.AlgebraicTopology.Cellular.Lacunary
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Coordinates
public import TauCeti.LinearAlgebra.LinearMap.Ker
public import TauCeti.LinearAlgebra.LinearMap.Range
public import Mathlib.Data.ZMod.QuotientRing

/-!
# The singular homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`, including Moore spaces

Attaching a `(k + 1)`-cell to the sphere `Sⁿ⁺¹` along a map `f : Sᵏ → Sⁿ⁺¹` with `n + 1 ≤ k` gives
a CW complex `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` with one cell in each of the dimensions `0`, `n + 1` and `k + 1`. For
every such `f`, `H₀(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`
(`TauCeti.sphereMappingConeSingularHomologyZeroLinearEquiv`) and the homology vanishes outside
these three degrees (`TauCeti.isZero_sphereMappingCone_singularHomology_of_ne`). The two remaining
degrees depend on whether the two positive cell dimensions are adjacent.

For `k = n + 1`, attaching an `(n + 2)`-cell to `Sⁿ⁺¹` along `f : Sⁿ⁺¹ → Sⁿ⁺¹` of degree `m` gives
the space `X = Sⁿ⁺¹ ∪_f Dⁿ⁺²` (`TauCeti.sphereMappingCone f`), a CW complex with one cell in each of
the dimensions `0`, `n + 1` and `n + 2` (`TauCeti.sphereMappingConeCWComplex`). With coefficients in
a ring `R`, its cellular chain complex is `R` in these three degrees and `0` elsewhere, and in the
oriented coordinates of `TauCeti.sphereMappingConeSphereCoord` the differential out of degree
`n + 2` is right multiplication by `m` (`TauCeti.sphereMappingConeSphereCoord_d`). The other
differentials vanish: the differential out of degree `n + 1` lands in the zero group when `n ≥ 1`,
and when `n = 0` both ends of the `1`-cell lie at the single `0`-cell, so its incidence number is
`1 - 1 = 0` (`TauCeti.cellularIncidence_zero_eq_zero_of_subsingleton`). Reading off the
homology of this complex and transporting it along the cellular–singular comparison
`TauCeti.cellularSingularHomologyIsoOfCWComplex` gives

* `H₀(X; R) ≅ R` (`TauCeti.sphereMappingConeSingularHomologyZeroLinearEquiv`);
* `H_{n+1}(X; R) ≅ R / R m` (`TauCeti.sphereMappingConeSingularHomologyLinearEquiv`);
* `H_{n+2}(X; R) ≅ {r : R | r * m = 0}`, the `m`-torsion of `R`
  (`TauCeti.sphereMappingConeSingularHomologyTopLinearEquiv`), which vanishes when right
  multiplication by `m` is injective (`TauCeti.isZero_sphereMappingCone_singularHomology_top`);
* `Hₖ(X; R) = 0` in every other degree
  (`TauCeti.isZero_sphereMappingCone_singularHomology_of_ne`).

Only the last two differentials depend on `f`, so `H₀` and the vanishing in the other degrees hold
for every `f`, and the degree enters only through `H_{n+1}` and `H_{n+2}`.

Integrally `H_{n+1}(X; ℤ) ≅ ℤ/m` for every `m`
(`TauCeti.sphereMappingConeSingularHomologyIntLinearEquiv`), and `H_{n+2}(X; ℤ) = 0` for `m ≠ 0`
(`TauCeti.isZero_sphereMappingCone_singularHomology_int_top`), so for `m ≠ 0` the space `X` is the
Moore space `M(ℤ/m, n + 1)`; for `m = 0` it has the homology of `Sⁿ⁺¹ ∨ Sⁿ⁺²`. If `m` is a unit
in `R`, all positive-degree homology with coefficients in `R` vanishes
(`TauCeti.isZero_sphereMappingCone_singularHomology_of_isUnit`). For every `m` the
positive-degree homology with coefficients in `R` is killed by `m`
(`TauCeti.zsmul_eq_zero_sphereMappingCone_singularHomology`). For instance the Moore space
`M(ℤ/3, 2) = S² ∪_f D³`, with `f` of degree `3`, has the mod-`2` homology of a point while its
integral homology is not that of a point.

When `n + 1 < k`, the `(k + 1)`-cell is not adjacent in dimension to the other two cells, so the
differentials into and out of degree `k + 1` vanish, as does the differential into degree `n + 1`.
The differential out of degree `n + 1` vanishes for every `f`, as above. Hence
`H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R` and `H_{k+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R` through the coordinates of the
two cells (`TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`,
`TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`), whatever `f` is. For `k = 2n + 1`
these are the two-cell complexes on which the Hopf invariant of `f` is defined. A cellular map into
`Sⁿ⁺¹ ∪_f Dᵏ⁺¹` sends the class of a cellular cycle to the class corresponding to the coefficient of
the image chain on the cell in question
(`TauCeti.singularHomologyMap_homologyπ_eq_sphereMappingConeSingularHomologySphereLinearEquiv_symm`,
`TauCeti.singularHomologyMap_homologyπ_eq_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm`).

## Main declarations

* `TauCeti.sphereMappingConeSingularHomologyZeroLinearEquiv`: `H₀(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`.
* `TauCeti.sphereMappingConeSingularHomologyLinearEquiv`: `H_{n+1}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R) ≅ R / R m`.
* `TauCeti.sphereMappingConeSingularHomologyTopLinearEquiv`: `H_{n+2}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R)` is the
  `m`-torsion of `R`.
* `TauCeti.isZero_sphereMappingCone_singularHomology_of_ne`: the homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`
  vanishes outside the degrees `0`, `n + 1` and `k + 1`.
* `TauCeti.isZero_sphereMappingCone_singularHomology_top`: `H_{n+2}` vanishes when right
  multiplication by `m` is injective.
* `TauCeti.isZero_sphereMappingCone_singularHomology_of_isUnit`: the space is `R`-acyclic when the
  degree is a unit of `R`.
* `TauCeti.zsmul_eq_zero_sphereMappingCone_singularHomology`: the positive-degree homology is
  killed by the degree `m`.
* `TauCeti.sphereMappingConeSingularHomologyIntLinearEquiv`,
  `TauCeti.isZero_sphereMappingCone_singularHomology_int_top`: the integral homology, that of the
  Moore space `M(ℤ/m, n + 1)` for `m ≠ 0`.
* `TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`,
  `TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`: for `n + 1 < k`,
  `H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R` and `H_{k+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Example 2.40 (the Moore spaces `Sⁿ ∪_f eⁿ⁺¹`), and Section 4.B (the complexes
  `Sⁿ ∪_f e²ⁿ` of the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

section Ring

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1) (R : Type u) [Ring R]

section General

/-! ### Attaching a cell of dimension at least `n + 2` -/

/-- The cellular differential of `Sⁿ⁺¹` out of degree `n + 1` vanishes. For `n ≥ 1` its target
carries no cell, and for `n = 0` both ends of the `1`-cell lie at the single `0`-cell. -/
theorem cellularChainComplex_sphereCWComplex_d_succ_eq_zero :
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

variable {k : ℕ} (hk : n + 1 ≤ k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- The cellular differential of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` out of degree `n + 1` vanishes. For `n ≥ 1` its
target carries no cell, and for `n = 0` both ends of the `1`-cell lie at the single `0`-cell. -/
theorem cellularChainComplex_sphereMappingCone_d_succ_eq_zero :
    letI := sphereMappingConeCWComplex h hk f
    (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d (n + 1) n = 0 := by
  let := sphereMappingConeCWComplex h hk f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let := uniqueCellZeroSphereMappingConeCWComplex h hk f one_ne_zero
    rw [cellularChainComplex_d, (cellularDifferential_eq_zero_iff _ R 0).2 fun i j ↦
      cellularIncidence_zero_eq_zero_of_subsingleton R i j]
    simp
  · exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ _
      (.inr (isEmpty_cell_sphereMappingConeCWComplex h hk f (by omega) (by omega) (by omega)))

/-- The cellular differential of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` out of degree `1` vanishes: for `n = 0` this is
`cellularChainComplex_sphereMappingCone_d_succ_eq_zero`, and for `n ≥ 1` there is no `1`-cell. -/
private lemma cellularChainComplex_d_one_eq_zero :
    letI := sphereMappingConeCWComplex h hk f
    (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d 1 0 = 0 := by
  let := sphereMappingConeCWComplex h hk f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact cellularChainComplex_sphereMappingCone_d_succ_eq_zero h R hk f
  · exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ _
      (.inl (isEmpty_cell_sphereMappingConeCWComplex h hk f (by omega) (by omega) (by omega)))

/-- The cellular differential of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` into degree `k + 1` vanishes: its source carries
no cell. -/
private lemma cellularChainComplex_d_into_top_eq_zero :
    letI := sphereMappingConeCWComplex h hk f
    (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d (k + 1 + 1) (k + 1) = 0 := by
  let := sphereMappingConeCWComplex h hk f
  exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ _
    (.inl (isEmpty_cell_sphereMappingConeCWComplex h hk f (by omega) (by omega) (by omega)))

/-- The singular homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` is the homology of its cellular chain complex. -/
private def singularHomologyIsoCellular (j : ℕ) :
    letI := sphereMappingConeCWComplex h hk f
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) j).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≅
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).homology j :=
  letI := sphereMappingConeCWComplex h hk f
  have := finite_sphereMappingConeCWComplex h hk f
  (cellularSingularHomologyIsoOfCWComplex (sphereMappingCone f) (ModuleCat.of R R) j).symm

/-- **The homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` in degree `0`.** For every `f : Sᵏ → Sⁿ⁺¹` with
`n + 1 ≤ k`, `H₀(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`. -/
def sphereMappingConeSingularHomologyZeroLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[R] R :=
  letI := sphereMappingConeCWComplex h hk f
  letI := uniqueCellZeroSphereMappingConeCWComplex h hk f n.succ_ne_zero
  (singularHomologyIsoCellular h R hk f 0).toLinearEquiv ≪≫ₗ
    HomologicalComplex.homologyEquivOfDEqZero
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)) (by simp) (by simp)
      (cellularChainCoord _ R default) (cellularChainComplex_d_one_eq_zero h R hk f)
      ((cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).shape 0 0 (by simp))

include h hk in
/-- **The homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` vanishes outside the dimensions of its cells.** For every
`f : Sᵏ → Sⁿ⁺¹` with `n + 1 ≤ k`, `Hⱼ(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) = 0` for `j` other than `0`, `n + 1` and
`k + 1`. -/
theorem isZero_sphereMappingCone_singularHomology_of_ne {j : ℕ} (h0 : j ≠ 0) (h1 : j ≠ n + 1)
    (h2 : j ≠ k + 1) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) j).obj
      (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f))) := by
  let := sphereMappingConeCWComplex h hk f
  have := finite_sphereMappingConeCWComplex h hk f
  have := isEmpty_cell_sphereMappingConeCWComplex h hk f h0 h1 h2
  exact (isZero_singularHomology_complexBasePair_of_isEmpty_cell _ _ j).of_iso
    (singularHomologyIsoCellular h R hk f j ≪≫ cellularSingularHomologyIso _ _ j)

end General

section Moore

/-! ### Moore spaces -/

variable
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

variable (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) (n + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of R R) (n + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of R R) b).inv)

include hf in
/-- In the oriented coordinates of its cells, the cellular differential of `Sⁿ⁺¹ ∪_f Dⁿ⁺²` out of
degree `n + 2` is right multiplication by `m`, as a commuting square of linear maps. -/
private lemma toSpanSingleton_comp_topCoord :
    letI := sphereMappingConeCWComplex h le_rfl f
    LinearMap.toSpanSingleton R R (m : R) ∘ₗ (sphereMappingConeTopCoord h R f : _ →ₗ[R] R) =
      (sphereMappingConeSphereCoord h R b (uniqueCellSphereCWComplex h n.succ_ne_zero).default f :
          _ →ₗ[R] R) ∘ₗ
        ((cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d (n + 1 + 1)
          (n + 1)).hom := by
  let := sphereMappingConeCWComplex h le_rfl f
  exact LinearMap.ext fun x ↦ (sphereMappingConeSphereCoord_d h R b
    (uniqueCellSphereCWComplex h n.succ_ne_zero).default f m hf x).symm

include hf in
/-- **The homology of a Moore space in the dimension of its sphere.** For `f : Sⁿ⁺¹ → Sⁿ⁺¹` of
degree `m`, in the sense that `f` sends the standard generator of `H_redₙ₊₁(Sⁿ⁺¹; R)` to `m` times
the generator determined by the orthonormal basis `b`, `H_{n+1}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R) ≅ R / R m`. -/
def sphereMappingConeSingularHomologyLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[R] R ⧸ R ∙ (m : R) :=
  letI := sphereMappingConeCWComplex h le_rfl f
  (singularHomologyIsoCellular h R le_rfl f (n + 1)).toLinearEquiv ≪≫ₗ
    HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)) (by simp) (by simp)
      (sphereMappingConeSphereCoord h R b (uniqueCellSphereCWComplex h n.succ_ne_zero).default f)
      (cellularChainComplex_sphereMappingCone_d_succ_eq_zero h R le_rfl f)
      ((LinearMap.map_range_eq_range_of_comp_eq _ (sphereMappingConeTopCoord h R f).surjective
        (toSpanSingleton_comp_topCoord h R f b hf)).trans (LinearMap.range_toSpanSingleton _))

include hf in
/-- **The top homology of a Moore space.** For `f : Sⁿ⁺¹ → Sⁿ⁺¹` of degree `m`,
`H_{n+2}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R)` is the `m`-torsion `{r : R | r * m = 0}` of `R`. -/
def sphereMappingConeSingularHomologyTopLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (n + 1 + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[R]
      LinearMap.ker (LinearMap.toSpanSingleton R R (m : R)) :=
  letI := sphereMappingConeCWComplex h le_rfl f
  (singularHomologyIsoCellular h R le_rfl f (n + 1 + 1)).toLinearEquiv ≪≫ₗ
    HomologicalComplex.homologyEquivOfIncomingDEqZero
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)) (by simp) (by simp)
      (sphereMappingConeTopCoord h R f) (cellularChainComplex_d_into_top_eq_zero h R le_rfl f)
      (LinearMap.map_ker_eq_ker_of_comp_eq _ (sphereMappingConeTopCoord h R f).surjective
        (sphereMappingConeSphereCoord h R b (uniqueCellSphereCWComplex h n.succ_ne_zero).default
          f).injective (toSpanSingleton_comp_topCoord h R f b hf))

include h hf in
/-- **The top homology of a Moore space vanishes without `m`-torsion.** If `f : Sⁿ⁺¹ → Sⁿ⁺¹` has
degree `m` and right multiplication by `m` is injective on `R`, then
`H_{n+2}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R) = 0`. -/
theorem isZero_sphereMappingCone_singularHomology_top (hm : IsRightRegular (m : R)) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (n + 1 + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f))) := by
  have : Subsingleton (LinearMap.ker (LinearMap.toSpanSingleton R R (m : R))) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx := x.property
      have hy := y.property
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hx hy
      exact hm (hx.trans hy.symm)⟩
  exact ModuleCat.isZero_iff_subsingleton.2
    (sphereMappingConeSingularHomologyTopLinearEquiv h R f b hf).toEquiv.subsingleton

include h hf in
/-- **A Moore space is acyclic over a ring in which its degree is a unit.** If `f : Sⁿ⁺¹ → Sⁿ⁺¹`
has degree `m` and `m` is a unit of `R`, then `Hₖ(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R) = 0` for every `k ≠ 0`. For
instance the Moore space `M(ℤ/3, 2) = S² ∪_f D³`, with `f` of degree `3`, has the homology of a
point with coefficients in `ZMod 2`. -/
theorem isZero_sphereMappingCone_singularHomology_of_isUnit (hm : IsUnit (m : R)) {k : ℕ}
    (hk : k ≠ 0) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f))) := by
  by_cases h1 : k = n + 1
  · subst h1
    have : Subsingleton (R ⧸ R ∙ (m : R)) :=
      Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun y _ ↦
        Submodule.mem_span_singleton.2 ⟨y * ↑hm.unit⁻¹, by simp [smul_eq_mul, mul_assoc]⟩
    exact ModuleCat.isZero_iff_subsingleton.2
      (sphereMappingConeSingularHomologyLinearEquiv h R f b hf).toEquiv.subsingleton
  by_cases h2 : k = n + 1 + 1
  · subst h2
    exact isZero_sphereMappingCone_singularHomology_top h R f b hf hm.isRegular.right
  exact isZero_sphereMappingCone_singularHomology_of_ne h R le_rfl f hk h1 h2

include h hf in
/-- **The positive-degree homology of a Moore space is killed by its degree.** For
`f : Sⁿ⁺¹ → Sⁿ⁺¹` of degree `m`, every class `z` of `Hₖ(Sⁿ⁺¹ ∪_f Dⁿ⁺²; R)`, `k ≠ 0`, satisfies
`m • z = 0`: the only such groups that need not vanish are `H_{n+1} ≅ R / R m` and
`H_{n+2} ≅ {r : R | r * m = 0}`. -/
theorem zsmul_eq_zero_sphereMappingCone_singularHomology {k : ℕ} (hk : k ≠ 0)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f))) :
    m • z = 0 := by
  by_cases h1 : k = n + 1
  · subst h1
    let e := sphereMappingConeSingularHomologyLinearEquiv h R f b hf
    apply e.injective
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (e z)
    rw [map_zsmul, map_zero, ← hr, ← Submodule.Quotient.mk_smul]
    simpa [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] using
      ⟨r, (Int.cast_commute m r).eq.symm⟩
  by_cases h2 : k = n + 1 + 1
  · subst h2
    let e := sphereMappingConeSingularHomologyTopLinearEquiv h R f b hf
    apply e.injective
    have hy : (e z : R) * m = 0 := by
      simpa only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] using
        (e z).property
    ext
    simp [zsmul_eq_mul, (Int.cast_commute m _).eq, hy]
  exact (ModuleCat.isZero_iff_subsingleton.1
    (isZero_sphereMappingCone_singularHomology_of_ne h R le_rfl f hk h1 h2)).elim _ _

end Moore

section Lacunary

/-! ### Attaching a cell of dimension at least `n + 3` -/

variable {k : ℕ} (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

/-- For `n + 1 < k`, the cellular differential of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` into degree `n + 1` vanishes: its
source, of dimension `n + 2`, carries no cell. -/
private lemma cellularChainComplex_d_into_sphere_eq_zero :
    letI := sphereMappingConeCWComplex h hk.le f
    (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d (n + 1 + 1) (n + 1) = 0 := by
  let := sphereMappingConeCWComplex h hk.le f
  exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ _
    (.inl (isEmpty_cell_sphereMappingConeCWComplex h hk.le f (by omega) (by omega) (by omega)))

/-- For `n + 1 < k`, the cellular differential of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` out of degree `k + 1` vanishes:
its target, of dimension `k`, carries no cell. -/
theorem cellularChainComplex_sphereMappingCone_d_top_eq_zero :
    letI := sphereMappingConeCWComplex h hk.le f
    (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).d (k + 1) k = 0 := by
  let := sphereMappingConeCWComplex h hk.le f
  exact cellularChainComplex_d_eq_zero_of_isEmpty_or _ _
    (.inr (isEmpty_cell_sphereMappingConeCWComplex h hk.le f (by omega) (by omega) (by omega)))

/-- **The homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` in the dimension of its sphere.** For `f : Sᵏ → Sⁿ⁺¹` with
`n + 1 < k`, every cellular differential at the `(n + 1)`-cell vanishes, so
`H_{n+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`, through the coordinate of that cell. -/
def sphereMappingConeSingularHomologySphereLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[R] R :=
  letI := sphereMappingConeCWComplex h hk.le f
  letI := uniqueCellSphereMappingConeCWComplex h hk.le f n.succ_ne_zero
  (singularHomologyIsoCellular h R hk.le f (n + 1)).toLinearEquiv ≪≫ₗ
    HomologicalComplex.homologyEquivOfDEqZero
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)) (by simp) (by simp)
      (cellularChainCoord _ R default) (cellularChainComplex_d_into_sphere_eq_zero h R hk f)
      (cellularChainComplex_sphereMappingCone_d_succ_eq_zero h R hk.le f)

/-- `TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv` identifies `r : R` with the
homology class of `r` times the basis chain of the `(n + 1)`-cell: `.symm r` is the image, under the
cellular–singular comparison `TauCeti.cellularSingularHomologyIsoOfCWComplex`, of the class of any
cellular cycle `z` whose chain is `r • TauCeti.cellularChainBasis _ R (n + 1) c`. -/
theorem sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply (r : R)
    (c : letI := sphereMappingConeCWComplex h hk.le f; cell (sphereMappingCone f) (n + 1))
    (z : letI := sphereMappingConeCWComplex h hk.le f
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).cycles (n + 1))
    (hz : letI := sphereMappingConeCWComplex h hk.le f
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).iCycles (n + 1) z =
        eqToHom (cellularChainComplex_X (sphereMappingCone f) (ModuleCat.of R R) _).symm
          (r • cellularChainBasis (sphereMappingCone f) R (n + 1) c)) :
    letI := sphereMappingConeCWComplex h hk.le f
    haveI := finite_sphereMappingConeCWComplex h hk.le f
    (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r =
      (cellularSingularHomologyIsoOfCWComplex (sphereMappingCone f) (ModuleCat.of R R)
        (n + 1)).hom ((cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).homologyπ
          (n + 1) z) := by
  let := sphereMappingConeCWComplex h hk.le f
  let := uniqueCellSphereMappingConeCWComplex h hk.le f n.succ_ne_zero
  rw [LinearEquiv.symm_apply_eq]
  rw [Subsingleton.elim c default, ← cellularChainCoord_symm_apply] at hz
  simp [sphereMappingConeSingularHomologySphereLinearEquiv, singularHomologyIsoCellular, hz]

/-- **The top homology of `Sⁿ⁺¹ ∪_f Dᵏ⁺¹`.** For `f : Sᵏ → Sⁿ⁺¹` with `n + 1 < k`, every cellular
differential at the `(k + 1)`-cell vanishes, so `H_{k+1}(Sⁿ⁺¹ ∪_f Dᵏ⁺¹; R) ≅ R`, through the
coordinate of that cell, oriented by its characteristic map
`TauCeti.sphereMappingConeTopCellMap f`. -/
def sphereMappingConeSingularHomologyTopCellLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[R] R :=
  letI := sphereMappingConeCWComplex h hk.le f
  letI := uniqueTopCellSphereMappingConeCWComplex h hk.le f
  (singularHomologyIsoCellular h R hk.le f (k + 1)).toLinearEquiv ≪≫ₗ
    HomologicalComplex.homologyEquivOfDEqZero
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)) (by simp) (by simp)
      (cellularChainCoord _ R default)
      (cellularChainComplex_d_into_top_eq_zero h R hk.le f)
      (cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk f)

/-- `TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv` identifies `r : R` with the
homology class of `r` times the basis chain of the `(k + 1)`-cell
`TauCeti.sphereMappingConeTopCell`, oriented by its characteristic map: `.symm r` is the image,
under the cellular–singular comparison `TauCeti.cellularSingularHomologyIsoOfCWComplex`, of the
class of any cellular cycle `z` whose chain is that multiple. -/
theorem sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply (r : R)
    (z : letI := sphereMappingConeCWComplex h hk.le f
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).cycles (k + 1))
    (hz : letI := sphereMappingConeCWComplex h hk.le f
      (cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).iCycles (k + 1) z =
        eqToHom (cellularChainComplex_X (sphereMappingCone f) (ModuleCat.of R R) _).symm
          (r • cellularChainBasis (sphereMappingCone f) R (k + 1)
            (sphereMappingConeTopCell h hk.le f))) :
    letI := sphereMappingConeCWComplex h hk.le f
    haveI := finite_sphereMappingConeCWComplex h hk.le f
    (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm r =
      (cellularSingularHomologyIsoOfCWComplex (sphereMappingCone f) (ModuleCat.of R R)
        (k + 1)).hom ((cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)).homologyπ
          (k + 1) z) := by
  let := sphereMappingConeCWComplex h hk.le f
  let := uniqueTopCellSphereMappingConeCWComplex h hk.le f
  rw [LinearEquiv.symm_apply_eq]
  rw [Subsingleton.elim (sphereMappingConeTopCell h hk.le f) default,
    ← cellularChainCoord_symm_apply] at hz
  simp [sphereMappingConeSingularHomologyTopCellLinearEquiv, singularHomologyIsoCellular, hz]

section Map

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  {φ : TopCat.of C ⟶ TopCat.of (sphereMappingCone f)}

/-- A cellular map `φ` into `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` sends the class of a cellular cycle `z` of `C`, whose
chain `x` it carries to `r` times the basis chain of an `(n + 1)`-cell, to the class corresponding
to `r` under `TauCeti.sphereMappingConeSingularHomologySphereLinearEquiv`. -/
theorem singularHomologyMap_homologyπ_eq_sphereMappingConeSingularHomologySphereLinearEquiv_symm
    (hφ : letI := sphereMappingConeCWComplex h hk.le f; IsCellular C (sphereMappingCone f) φ)
    (r : R)
    (c : letI := sphereMappingConeCWComplex h hk.le f; cell (sphereMappingCone f) (n + 1))
    {x : (cellularChainGroup C (ModuleCat.of R R) (n + 1) : ModuleCat.{u} R)}
    (z : (cellularChainComplex C (ModuleCat.of R R)).cycles (n + 1))
    (hz : (cellularChainComplex C (ModuleCat.of R R)).iCycles (n + 1) z =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (n + 1)).symm x)
    (hx : letI := sphereMappingConeCWComplex h hk.le f
      cellularChainGroupMap C (sphereMappingCone f) hφ (ModuleCat.of R R) (n + 1) x =
        r • cellularChainBasis (sphereMappingCone f) R (n + 1) c) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (n + 1)).obj
        (ModuleCat.of R R)).map φ
        ((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) (n + 1)).hom
          ((cellularChainComplex C (ModuleCat.of R R)).homologyπ (n + 1) z)) =
      (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r := by
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le f
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c)) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  rw [sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk f r c z'
    (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  exact singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _ hφ R (n + 1)
    z hz z' (by rw [K'.iCycles_moduleCatCyclesMk, hx])

/-- A cellular map `φ` into `Sⁿ⁺¹ ∪_f Dᵏ⁺¹` sends the class of a cellular cycle `z` of `C`, whose
chain `x` it carries to `r` times the basis chain of the `(k + 1)`-cell, to the class corresponding
to `r` under `TauCeti.sphereMappingConeSingularHomologyTopCellLinearEquiv`. -/
theorem singularHomologyMap_homologyπ_eq_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm
    (hφ : letI := sphereMappingConeCWComplex h hk.le f; IsCellular C (sphereMappingCone f) φ)
    (r : R) {x : (cellularChainGroup C (ModuleCat.of R R) (k + 1) : ModuleCat.{u} R)}
    (z : (cellularChainComplex C (ModuleCat.of R R)).cycles (k + 1))
    (hz : (cellularChainComplex C (ModuleCat.of R R)).iCycles (k + 1) z =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) (k + 1)).symm x)
    (hx : letI := sphereMappingConeCWComplex h hk.le f
      cellularChainGroupMap C (sphereMappingCone f) hφ (ModuleCat.of R R) (k + 1) x =
        r • cellularChainBasis (sphereMappingCone f) R (k + 1)
          (sphereMappingConeTopCell h hk.le f)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k + 1)).obj
        (ModuleCat.of R R)).map φ
        ((cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of R R) (k + 1)).hom
          ((cellularChainComplex C (ModuleCat.of R R)).homologyπ (k + 1) z)) =
      (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm r := by
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le f
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  rw [sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk f r z'
    (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  exact singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _ hφ R (k + 1)
    z hz z' (by rw [K'.iCycles_moduleCatCyclesMk, hx])

end Map

end Lacunary

end Ring

/-! ### Integral homology -/

section Int

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).inv)

include hf in
/-- **The integral homology in the dimension of the sphere.** For `f : Sⁿ⁺¹ → Sⁿ⁺¹` of degree
`m`, `H_{n+1}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; ℤ) ≅ ℤ/m`. For `m ≠ 0` this is the Moore space `M(ℤ/m, n + 1)`
(`TauCeti.isZero_sphereMappingCone_singularHomology_int_top`), and for `m = 0` it is `ℤ`. -/
def sphereMappingConeSingularHomologyIntLinearEquiv :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (sphereMappingCone f)) ≃ₗ[ℤ] ZMod m.natAbs :=
  sphereMappingConeSingularHomologyLinearEquiv h ℤ f b hf ≪≫ₗ
    Submodule.quotEquivOfEq _ _ Ideal.submodule_span_eq ≪≫ₗ
    (Int.quotientSpanEquivZMod m).toAddEquiv.toIntLinearEquiv

include h hf in
/-- **The top integral homology of a Moore space vanishes.** For `f : Sⁿ⁺¹ → Sⁿ⁺¹` of degree
`m ≠ 0`, `H_{n+2}(Sⁿ⁺¹ ∪_f Dⁿ⁺²; ℤ) = 0`. -/
theorem isZero_sphereMappingCone_singularHomology_int_top (hm : m ≠ 0) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1 + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (sphereMappingCone f))) :=
  isZero_sphereMappingCone_singularHomology_top h ℤ f b hf
    (by simpa using (IsRegular.of_ne_zero hm).right)

end Int

end TauCeti
