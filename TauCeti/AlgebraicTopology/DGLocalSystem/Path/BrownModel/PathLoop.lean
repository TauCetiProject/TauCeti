/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The path-loop fibration: coefficients in the chains on the loops

Let `M` be a Brown model of the chains `C_*(P_b B; R)` on the Moore paths from `b` over the chains
`C_*(Ω_b B; R)` on the Moore loops at `b` (`TauCeti.BrownModel`), with free module
`K_m = P →₀ C_*(Ω_b B; R)`. Take as coefficients the DG local system `C_*(Ω_b B; R)` itself, the
loop chains acting on themselves by right multiplication
(`TauCeti.IsDGAlgebra.isDGRightModule`). It is the DG local system of the path-loop fibration
`Ω_b B → P_b B → B`, whose total space is contractible, so the fibration theorem predicts that the
twisted complex `C_*(Ω_b B; R) ⊗ K_m` has the homology of a point. This file proves it: the
twisted homology is `R` in degree `0`
(`TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv`) and vanishes in every
other degree (`TauCeti.BrownModel.isZero_coefficientCochainComplex_loopChain_homology`).

With these coefficients the twisted complex is the free module `K_m` itself: the twisted
differential on `P →₀ C_*(Ω_b B; R)` is the differential of `K_m`
(`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule`). A Brown model
resolves the ground ring (`TauCeti.BrownModel.exists_differential_eq_and_augmentation_add_eq`):
the augmentation `u ↦ ε(g(u))`, the augmentation of the image of `u` in `C_*(P_b B; R)`, is a
quasi-isomorphism from `K_m` onto `R`. Since it vanishes outside total degree `0`, every cycle of
nonzero degree is a boundary, and in degree `0` the cycles of augmentation zero are the
boundaries, while some cycle has augmentation `1`.

The action matters: with the loops acting on their chains trivially, through the augmentation, the
twisted homology of a sphere is `H_*(Sⁿ) ⊗ H_*(Ω_b Sⁿ)`
(`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv`), which is not the homology of a point.

## Main definitions

* `TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv`: the twisted homology
  in degree `0` with coefficients in the loop chains is `R`, through the augmentation.

## Main results

* `TauCeti.BrownModel.isZero_coefficientCochainComplex_loopChain_homology`: the twisted homology
  with coefficients in the loop chains vanishes outside degree `0`.
* `TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv_homologyπ`: the
  equivalence sends the class of a cycle `u` to the augmentation `ε(g(u))`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration theorem).
-/

public noncomputable section

open CategoryTheory Limits Finsupp

namespace TauCeti

namespace BrownModel

variable {B : Type*} [TopologicalSpace B] {b : B} {H : Type*} {R : Type*} [CommRing R]
  {P : Type*} {ind : P → ℤ} (M : BrownModel B b H R P ind)

/-- The twisted complex of the Brown model `M` with coefficients in the loop chains. -/
local notation "𝒦" =>
  M.cocycle.coefficientCochainComplex (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra B b R))

/-- The identification of the terms of `𝒦` with vectors of the free module. -/
local notation "𝒦e" =>
  M.cocycle.coefficientCochainComplexXEquiv
    (IsDGAlgebra.isDGRightModule (loopChain_isDGAlgebra B b R))

/-- The total grading of the free module of `M`. -/
local notation "𝒢" => rowFiniteTotalGrading (cubicalChainGrading (MooreLoopSpace B b) R) ind

/-- The augmentation `u ↦ ε(g(u))` of the free module of `M`. -/
local notation "aug" u => cubicalChainModuleAugmentation (MoorePathFrom B b) H R
  (Finsupp.linearCombination (loopChainAlgebra B b R) M.comparison u)

/-- The twisted differential with coefficients in the loop chains is the differential of `K_m`. -/
private theorem coefficientDifferential_eq (u : P →₀ loopChainAlgebra B b R) :
    M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule u =
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u :=
  LinearMap.congr_fun M.cocycle.coefficientDifferential_isDGRightModule u

/-- The augmentation of a vector of nonzero total degree vanishes. -/
private theorem augmentation_eq_zero {q : ℤ} (hq : q ≠ 0) {u : P →₀ loopChainAlgebra B b R}
    (hu : u ∈ 𝒢 q) : (aug u) = 0 :=
  ((mem_trivialGrading_iff R R).1 (cubicalChainModuleAugmentation_mem
    (linearCombination_mem_of_mem_rowFiniteTotalGrading M.comparison_mem hu))).resolve_left hq

/-- The augmentation of the image of `u` in `C_*(P_b B; R)`, read in the bimodule `{}_ε R`. -/
private theorem linearCombination_pathFromChainAugmentationHom (u : P →₀ loopChainAlgebra B b R) :
    Finsupp.linearCombination (loopChainAlgebra B b R)
        (pathFromChainAugmentationHom B b H R ∘ M.comparison) u =
      Bimodule.of (loopChainAugmentation B b R).toGradedAlgHom.toAlgHom (aug u) := by
  rw [← Finsupp.apply_linearCombination, ← bimoduleOf_symm_pathFromChainAugmentationHom,
    LinearEquiv.apply_symm_apply]

/-- The augmentation vanishes on twisted boundaries. -/
private theorem augmentation_coefficientDifferential (u : P →₀ loopChainAlgebra B b R) :
    (aug (M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule u)) =
      0 := by
  rw [coefficientDifferential_eq, M.linearCombination_differential,
    ← bimoduleOf_symm_pathFromChainAugmentationHom, pathFromChainAugmentationHom_differential,
    (loopChainAugmentation B b R).bimoduleDifferential_eq_zero rfl, LinearMap.zero_apply,
    map_zero]

/-- **Brown's resolution**: a twisted cycle of augmentation zero is a twisted boundary. -/
private theorem exists_coefficientDifferential_eq {u : P →₀ loopChainAlgebra B b R}
    (hu : M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule u = 0)
    (hε : (aug u) = 0) :
    ∃ v, M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule v = u := by
  obtain ⟨v, -, hv, -⟩ := M.exists_differential_eq_and_augmentation_add_eq u 0
    ((coefficientDifferential_eq M u).symm.trans hu)
    (by rw [map_zero, linearCombination_pathFromChainAugmentationHom, hε, map_zero])
  exact ⟨v, (coefficientDifferential_eq M v).trans hv⟩

/-- The component of total degree `q + 1` of a twisted boundary `D v` is the twisted boundary of
the component of degree `q` of `v`. -/
private theorem coefficientDifferential_decompose (v : P →₀ loopChainAlgebra B b R) (q : ℤ) :
    M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule
        (DirectSum.decompose 𝒢 v q) =
      DirectSum.decompose 𝒢
        (M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule v)
        (q + 1) :=
  (M.cocycle.isHomogeneous_coefficientDifferential _).map_decompose q v

/-- **A twisted cycle of degree `0` with augmentation `1`**: the twisted homology in degree `0`
reaches every element of `R`. -/
private theorem exists_coefficientDifferential_eq_zero_and_augmentation_eq_one :
    ∃ u ∈ 𝒢 0, M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule u =
      0 ∧ (aug u) = 1 := by
  classical
  -- A cycle `u` of augmentation `1`, possibly not homogeneous.
  obtain ⟨u, w, hu, hw⟩ := M.exists_differential_eq_and_augmentation_add_eq 0
    (Bimodule.of (loopChainAugmentation B b R).toGradedAlgHom.toAlgHom 1) (map_zero _)
    (by rw [map_zero, (loopChainAugmentation B b R).bimoduleDifferential_eq_zero rfl,
      LinearMap.zero_apply])
  rw [(loopChainAugmentation B b R).bimoduleDifferential_eq_zero rfl, LinearMap.zero_apply,
    add_zero, linearCombination_pathFromChainAugmentationHom] at hw
  replace hu := (coefficientDifferential_eq M u).trans hu
  -- Its component of degree `0` has the same augmentation, since the others have augmentation
  -- zero.
  refine ⟨DirectSum.decompose 𝒢 u 0, SetLike.coe_mem _, ?_, ?_⟩
  · rw [coefficientDifferential_decompose, hu, DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]
  · have hsum := congrArg (fun v ↦ aug v) (DirectSum.sum_support_decompose 𝒢 u)
    simp only [map_sum] at hsum
    rw [Finset.sum_eq_single 0 (fun q _ hq ↦ augmentation_eq_zero M hq (SetLike.coe_mem _))
      (fun h ↦ by rw [DFinsupp.notMem_support_iff.1 h, ZeroMemClass.coe_zero, map_zero,
        map_zero])] at hsum
    exact hsum.trans ((Bimodule.of _).injective hw)

/-- A term of `𝒦` is a cycle exactly when its vector is a twisted cycle. -/
private theorem d_eq_zero_iff (q : ℤ) (x : (𝒦).X q) :
    ((𝒦).d q (q + 1)).hom x = 0 ↔
      M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule
        (𝒦e q x) = 0 := by
  rw [← M.cocycle.coefficientCochainComplexXEquiv_d, ← ZeroMemClass.coe_zero (𝒢 (q + 1)),
    ← (𝒦e (q + 1)).map_zero, Subtype.coe_inj, (𝒦e (q + 1)).injective.eq_iff]

/-- A term `x` of degree `q'` of `𝒦` is a boundary as soon as its vector is a twisted boundary
`D v` of any vector `v`. -/
private theorem mem_range_d_of_coefficientDifferential_eq {q q' : ℤ} (hq : q + 1 = q')
    (x : (𝒦).X q') {v : P →₀ loopChainAlgebra B b R}
    (hv : M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule v =
      𝒦e q' x) :
    x ∈ LinearMap.range ((𝒦).d q q').hom := by
  subst hq
  exact ⟨(𝒦e q).symm ⟨_, SetLike.coe_mem (DirectSum.decompose 𝒢 v q)⟩, (𝒦e (q + 1)).injective <|
    Subtype.ext <| by
      rw [M.cocycle.coefficientCochainComplexXEquiv_d, LinearEquiv.apply_symm_apply,
        coefficientDifferential_decompose, hv, DirectSum.decompose_of_mem_same _
          (SetLike.coe_mem _)]⟩

/-- **The twisted homology with coefficients in the loop chains vanishes outside degree `0`.** For
a Brown model `M` of the chains on the based path space of `B`, the twisted complex with
coefficients in the chains `C_*(Ω_b B; R)` on the loops, acted on by right multiplication, has
zero homology in every degree `q ≠ 0`: the homology of the contractible total space of the
path-loop fibration. -/
theorem isZero_coefficientCochainComplex_loopChain_homology {q : ℤ} (hq : q ≠ 0) :
    IsZero ((M.cocycle.coefficientCochainComplex
      (loopChain_isDGAlgebra B b R).isDGRightModule).homology q) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by ring⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (𝒦).exactAt_iff_range_eq_ker (i := p) (k := p + 1 + 1) (by simp) (by simp)]
  refine le_antisymm ((𝒦).range_d_le_ker_d _ _ _) fun x hx ↦ ?_
  have hx' := (d_eq_zero_iff M (p + 1) x).1 (LinearMap.mem_ker.1 hx)
  obtain ⟨v, hv⟩ := exists_coefficientDifferential_eq M hx'
    (augmentation_eq_zero M hq (SetLike.coe_mem _))
  exact mem_range_d_of_coefficientDifferential_eq M rfl x hv

/-- The augmentation of the vector of a degree-`0` cycle of `𝒦`. -/
private def kerAugmentation : LinearMap.ker ((𝒦).d 0 1).hom →ₗ[R] R :=
  (cubicalChainModuleAugmentation (MoorePathFrom B b) H R ∘ₗ
      (Finsupp.linearCombination (loopChainAlgebra B b R) M.comparison).restrictScalars R) ∘ₗ
    (𝒢 0).subtype ∘ₗ (𝒦e 0).toLinearMap ∘ₗ (LinearMap.ker ((𝒦).d 0 1).hom).subtype

private theorem kerAugmentation_apply (z : LinearMap.ker ((𝒦).d 0 1).hom) :
    kerAugmentation M z = aug (𝒦e 0 z) :=
  (rfl)

/-- Every element of `R` is the augmentation of a degree-`0` cycle. -/
private theorem kerAugmentation_surjective : Function.Surjective (kerAugmentation M) := by
  obtain ⟨u, hu, hdu, hεu⟩ := exists_coefficientDifferential_eq_zero_and_augmentation_eq_one M
  have hz : (𝒦e 0).symm ⟨u, hu⟩ ∈ LinearMap.ker ((𝒦).d 0 1).hom :=
    LinearMap.mem_ker.2 ((d_eq_zero_iff M 0 _).2 (by rwa [LinearEquiv.apply_symm_apply]))
  refine fun r ↦ ⟨r • ⟨_, hz⟩, ?_⟩
  rw [map_smul, kerAugmentation_apply, LinearEquiv.apply_symm_apply, hεu, smul_eq_mul, mul_one]

/-- The degree-`0` cycles of augmentation zero are the boundaries. -/
private theorem kerAugmentation_eq_zero_iff (z : LinearMap.ker ((𝒦).d 0 1).hom) :
    kerAugmentation M z = 0 ↔ (z : (𝒦).X 0) ∈ LinearMap.range ((𝒦).d (-1) 0).hom := by
  rw [kerAugmentation_apply]
  constructor
  · intro hε
    obtain ⟨v, hv⟩ := exists_coefficientDifferential_eq M
      ((d_eq_zero_iff M 0 z).1 (LinearMap.mem_ker.1 z.property)) hε
    exact mem_range_d_of_coefficientDifferential_eq M (by norm_num) (z : (𝒦).X 0) hv
  · rintro ⟨y, hy⟩
    rw [← hy]
    -- `coefficientCochainComplexXEquiv_d` is stated for the differential into degree `-1 + 1`,
    -- which is the numeral `0` by evaluation.
    have hd : (𝒦e 0 (((𝒦).d (-1) 0).hom y) : P →₀ loopChainAlgebra B b R) =
        M.cocycle.coefficientDifferential (loopChain_isDGAlgebra B b R).isDGRightModule
          (𝒦e (-1) y) :=
      M.cocycle.coefficientCochainComplexXEquiv_d _ (-1) y
    rw [hd, augmentation_coefficientDifferential]

/-- **The twisted homology with coefficients in the loop chains is `R` in degree `0`.** For a
Brown model `M` of the chains on the based path space of `B`, the twisted complex with
coefficients in the chains `C_*(Ω_b B; R)` on the loops, acted on by right multiplication, has
homology `R` in degree `0`, through the augmentation `u ↦ ε(g(u))` of the image of a cycle in the
chains on the based path space
(`TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv_homologyπ`). -/
def coefficientCochainComplexLoopChainHomologyZeroEquiv :
    (M.cocycle.coefficientCochainComplex
      (loopChain_isDGAlgebra B b R).isDGRightModule).homology 0 ≃ₗ[R] R :=
  (𝒦).homologyLinearEquivOfSurjective (m := 1) (by simp) (p := -1) (by simp)
    (kerAugmentation M) (kerAugmentation_surjective M) (kerAugmentation_eq_zero_iff M)

/-- The equivalence `TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv` sends
the class of a cycle `z` to the augmentation `ε(g(u))` of the image `g(u)` of its vector `u` in
the chains on the based path space. -/
@[simp]
theorem coefficientCochainComplexLoopChainHomologyZeroEquiv_homologyπ
    (z : (M.cocycle.coefficientCochainComplex
      (loopChain_isDGAlgebra B b R).isDGRightModule).cycles 0) :
    M.coefficientCochainComplexLoopChainHomologyZeroEquiv ((𝒦).homologyπ 0 z) =
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R
        (Finsupp.linearCombination (loopChainAlgebra B b R) M.comparison
          (M.cocycle.coefficientCochainComplexXEquiv (loopChain_isDGAlgebra B b R).isDGRightModule
            0 ((𝒦).iCycles 0 z))) := by
  rw [← (𝒦).moduleCatKerHomologyClass_moduleCatCyclesToKer (m := 1) (by simp),
    coefficientCochainComplexLoopChainHomologyZeroEquiv,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    kerAugmentation_apply, HomologicalComplex.coe_moduleCatCyclesToKer]

end BrownModel

end TauCeti
