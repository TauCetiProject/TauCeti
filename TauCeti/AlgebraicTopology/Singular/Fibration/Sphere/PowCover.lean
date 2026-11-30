/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.Circle.PowerCover

/-!
# The Serre spectral sequence of the power maps of the circle

Let `p : E ⟶ S¹` be a Serre fibration over the unit circle of a two-dimensional Euclidean space
whose fibres are totally disconnected, such as a covering map, and give `S¹` its CW structure with
one `0`-cell, the pole, and one `1`-cell. Its Serre spectral sequence
(`TauCeti.TopCat.sphereSerreSpectralSequence`) has the two columns `0` and `1`, and in each column
only the row `0` survives, the fibres having no homology in positive degrees. So the classical
second page `E²`, which is already the last one, has at most two nonzero objects, and they are the
homology of the total space (`TauCeti.TopCat.isZero_sphereSerreSpectralSequence_page_three_X`,
`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyZero`,
`TauCeti.TopCat.sphereSerreSpectralSequencePageXIsoHomologyTop`):

`E²_{0,0} ≅ H₀(E; R)`, `E²_{1,0} ≅ H₁(E; R)`, and `E²_{k,q} = 0` otherwise.

For the `m`-fold covering `z ↦ zᵐ` of the circle (`Circle.powCoverSphere`), the total space is the
circle again, so `E²_{0,0} ≅ R` and `E²_{1,0} ≅ R`
(`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
`TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`): the spectral sequence
converges to the homology of the circle. On the first page, by contrast, the column `0` is the
homology of the fibre over the pole, the free module on its `m` points
(`TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`,
`Circle.nat_card_preimage_powCoverSphere`). Classically `E²_{k,q} = H_k(S¹; H_q(F; R))` is the
homology of the circle with coefficients in the free module on the fibre, on which the generator of
`π₁(S¹)` acts by the cyclic permutation of the `m` roots, for the double cover by their swap, and
`E²_{0,0}` is the module of coinvariants of this action. With the trivial action the second page
would instead be `H_*(S¹; Rᵐ)`, of rank `m` in both columns: the homology of `m` disjoint circles.

In Mathlib's cohomological indexing, used by `TauCeti.filteredSpaceSpectralSequence`, the classical
`E²` is the page numbered `3` and the classical position `(k, q)` is `(1 - q - 2k, k - 1)`, so
`E²_{0,0}` and `E²_{1,0}` sit at `(1, -1)` and `(-1, 0)`.

## Main definitions

* `Circle.powCoverSphere m`: the power map `z ↦ zᵐ` from `Circle` to the unit circle of `ℝ²`.
* `TauCeti.TopCat.powCoverSerreSpectralSequence m R`: its Serre spectral sequence.

## Main results

* `TauCeti.TopCat.isZero_sphereSerreSpectralSequence_page_three_X`: over the circle, with totally
  disconnected fibres, `E²` vanishes outside the positions `(0, 0)` and `(1, 0)`.
* `TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoPole`,
  `TauCeti.TopCat.powCoverSerreSpectralSequenceSecondPageXIsoTopCell`: for the `m`-fold covering
  of the circle, `E²_{0,0} ≅ R` and `E²_{1,0} ≅ R`.
* `TauCeti.TopCat.powCoverSerreSpectralSequenceFirstPageXIsoPole`: for the `m`-fold covering,
  `E¹_{0,0}` is the free module on the fibre over the pole, which has `m` points.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Metric
open TauCeti.EuclideanSpace (sphereHomeomorphCircle)

universe u

namespace Circle

variable (m : ℕ)

/-- The power map `z ↦ zᵐ` of the circle, with values in the unit circle of `ℝ²`, the base of the
Serre spectral sequence of a fibration over a sphere. For `m ≠ 0` it is an `m`-fold covering
(`Circle.isCoveringMap_powCoverSphere`). -/
def powCoverSphere :
    _root_.TopCat.of Circle ⟶ _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  powCover m ≫ _root_.TopCat.ofHom (sphereHomeomorphCircle.symm : C(Circle, _))

@[simp]
theorem powCoverSphere_apply (z : Circle) :
    powCoverSphere m z = sphereHomeomorphCircle.symm (z ^ m) := by
  simp [powCoverSphere]

variable [NeZero m]

/-- For `m ≠ 0`, the power map `z ↦ zᵐ` to the unit circle of `ℝ²` is a covering map. -/
theorem isCoveringMap_powCoverSphere : IsCoveringMap (powCoverSphere m) := by
  convert (isQuotientCoveringMap_npow m).isCoveringMap.homeomorph_comp
    sphereHomeomorphCircle.symm using 1
  exact funext (powCoverSphere_apply m)

/-- For `m ≠ 0`, the power map `z ↦ zᵐ` to the unit circle of `ℝ²` is a Serre fibration. -/
theorem mem_serreFibrations_powCoverSphere :
    TauCeti.TopCat.serreFibrations (powCoverSphere m) :=
  IsCoveringMap.mem_serreFibrations (isCoveringMap_powCoverSphere m)

/-- **The fibres of the `m`-fold covering of the circle have `m` points.** Given an `m`-th root
`e` of a point of the circle, its `m`-th roots are the points `e · e^{2πij/m}`, `j ∈ ℤ/m`. -/
theorem nat_card_preimage_powCoverSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Nat.card (powCoverSphere m ⁻¹' {x}) = m := by
  obtain ⟨θ, hθ⟩ := exp_surjective (sphereHomeomorphCircle x)
  have he : exp (θ / m) ^ m = sphereHomeomorphCircle x := by
    rw [← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne m)), hθ]
  have hmem (z : Circle) :
      z ∈ powCoverSphere m ⁻¹' {x} ↔ z ^ m = sphereHomeomorphCircle x := by
    rw [mem_preimage, mem_singleton_iff, powCoverSphere_apply, Homeomorph.symm_apply_eq, eq_comm]
  refine (Nat.card_congr (Equiv.ofBijective (fun j : ZMod m ↦
    (⟨exp (θ / m) * ZMod.toCircle j, (hmem _).2 (by rw [mul_pow, he, ZMod.toCircle_pow_eq_one,
      mul_one])⟩ : powCoverSphere m ⁻¹' {x})) ⟨fun j k hjk ↦ ?_, fun z ↦ ?_⟩)).symm.trans
        (Nat.card_zmod m)
  · exact ZMod.injective_toCircle (mul_left_cancel (congrArg Subtype.val hjk))
  · obtain ⟨j, hj⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one (n := m) (ζ := (exp (θ / m))⁻¹ * z)
      (by rw [mul_pow, inv_pow, he, (hmem z).1 z.property, inv_mul_cancel])
    exact ⟨j, Subtype.ext (by simp [hj])⟩

end Circle

namespace TauCeti

namespace TopCat

section TotallyDisconnected

variable {ι : Type u} [Fintype ι] (h : Fintype.card ι = 1 + 1) {E : _root_.TopCat.{u}}
  {p : E ⟶ _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)} (R : Type u) [Ring R]

/-- **The second page of the Serre spectral sequence of a fibration over the circle with totally
disconnected fibres.** For a Serre fibration `p` over the unit circle of a two-dimensional
Euclidean space whose fibres over the two centres of cells, the pole and the centre of the `1`-cell,
are totally disconnected, such as a covering map, the classical second
page `E²` (the page numbered `3`) vanishes outside the classical positions `(0, 0)` and `(1, 0)`,
which are `(1, -1)` and `(-1, 0)` in Mathlib's indexing. -/
theorem isZero_sphereSerreSpectralSequence_page_three_X (hp : serreFibrations p)
    [TotallyDisconnectedSpace (p ⁻¹' {spherePolePoint h} : Set E)]
    [TotallyDisconnectedSpace (p ⁻¹' {sphereTopCellCenter h} : Set E)] (pq : ℤ × ℤ)
    (h₀ : pq ≠ (1, -1)) (h₁ : pq ≠ (-1, 0)) :
    IsZero (((sphereSerreSpectralSequence h p R).page 3).X pq) := by
  let _ := sphereRelCWComplex h
  refine (sphereSerreSpectralSequence h p R).isZero_page_X_of_le le_rfl ?_ 3 (by lia)
  obtain ⟨a, b⟩ := pq
  -- Below the row `0` the first page vanishes.
  by_cases hq : 0 ≤ a + 2 * b
  · exact isZero_serreSpectralSequence_page_two_X hp R univ (a, b) hq
  simp only [ne_eq, Prod.mk.injEq, not_and] at h₀ h₁ hq
  rcases eq_or_ne b (-1) with rfl | hb₀
  · -- The column `0` is the homology of the fibre over the pole, in degree `1 - a ≠ 0`.
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _
      (1 - a).toNat (ModuleCat.of R R) (_root_.TopCat.of (p ⁻¹' {spherePolePoint h} : Set E))
      (by lia)).of_iso
        (sphereSerreSpectralSequenceFirstPageXIsoPole h p R le_rfl _ (a, -1) rfl (by simp; lia))
  rcases eq_or_ne b 0 with rfl | hb₁
  · -- The column `1` is the homology of the fibre over the centre of the `1`-cell, in degree
    -- `-1 - a ≠ 0`.
    exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _
      (-1 - a).toNat (ModuleCat.of R R) (_root_.TopCat.of (p ⁻¹' {sphereTopCellCenter h} : Set E))
      (by lia)).of_iso
        (sphereSerreSpectralSequenceFirstPageXIsoTopCell h R hp le_rfl _ (a, 0) rfl (by simp; lia))
  -- The other columns of the first page are empty.
  exact isZero_sphereSerreSpectralSequence_page_two_X h p R (a, b) hb₀ (by simpa using hb₁)

end TotallyDisconnected

section PowCover

variable (m : ℕ) [NeZero m] (R : Type) [Ring R]

/-- **The Serre spectral sequence of the `m`-fold covering `z ↦ zᵐ` of the circle**, for the CW
structure on the circle with one `0`-cell and one `1`-cell. -/
abbrev powCoverSerreSpectralSequence :=
  sphereSerreSpectralSequence (rfl : Fintype.card (Fin 2) = 1 + 1) (Circle.powCoverSphere m) R

/-- The fibres of the `m`-fold covering of the circle are totally disconnected. -/
private lemma totallyDisconnectedSpace_preimage_powCoverSphere
    (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TotallyDisconnectedSpace (Circle.powCoverSphere m ⁻¹' {x} : Set Circle) :=
  have := ((Circle.isCoveringMap_powCoverSphere m) x).discreteTopology_fiber
  inferInstance

/-- **The second page of the Serre spectral sequence of the `m`-fold covering of the circle**
vanishes outside the classical positions `(0, 0)` and `(1, 0)`. -/
theorem isZero_powCoverSerreSpectralSequence_page_three_X (pq : ℤ × ℤ) (h₀ : pq ≠ (1, -1))
    (h₁ : pq ≠ (-1, 0)) : IsZero (((powCoverSerreSpectralSequence m R).page 3).X pq) :=
  have := totallyDisconnectedSpace_preimage_powCoverSphere m (spherePolePoint rfl)
  have := totallyDisconnectedSpace_preimage_powCoverSphere m (sphereTopCellCenter rfl)
  isZero_sphereSerreSpectralSequence_page_three_X rfl R
    (Circle.mem_serreFibrations_powCoverSphere m) pq h₀ h₁

/-- **The object `E²_{0,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₀(S¹; R) ≅ R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoPole :
    ((powCoverSerreSpectralSequence m R).page 3).X (1, -1) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyZero rfl R
      (Circle.mem_serreFibrations_powCoverSphere m) (1, -1) rfl rfl ≪≫
    asIso ((_root_.TopCat.of Circle).singularHomology₀ε (ModuleCat.of R R))

/-- **The object `E²_{1,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₁(S¹; R) ≅ R`. -/
def powCoverSerreSpectralSequenceSecondPageXIsoTopCell :
    ((powCoverSerreSpectralSequence m R).page 3).X (-1, 0) ≅ ModuleCat.of R R :=
  have := totallyDisconnectedSpace_preimage_powCoverSphere m (spherePolePoint rfl)
  sphereSerreSpectralSequencePageXIsoHomologyTop rfl _ R
      (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ 1 _ _
        one_ne_zero) (-1, 0) rfl rfl ≪≫
    Circle.homeomorphSphere.toHomotopyEquiv.singularHomologySphereIso (ModuleCat.of R R)
      Complex.finrank_real_complex le_rfl

/-- **The object `E¹_{0,0}` of the Serre spectral sequence of the `m`-fold covering of the circle**
is `H₀` of the fibre over the pole, the free module on its points. -/
def powCoverSerreSpectralSequenceFirstPageXIsoPole :
    ((powCoverSerreSpectralSequence m R).page 2).X (1, -1) ≅
      ModuleCat.of R (Circle.powCoverSphere m ⁻¹' {spherePolePoint rfl} →₀ R) :=
  have := totallyDisconnectedSpace_preimage_powCoverSphere m (spherePolePoint rfl)
  sphereSerreSpectralSequenceFirstPageXIsoPole rfl _ R le_rfl 0 (1, -1) rfl rfl ≪≫
    (singularHomologyZeroLinearEquivFinsuppOfTotallyDisconnectedSpace R _).toModuleIso

end PowCover

end TopCat

end TauCeti
