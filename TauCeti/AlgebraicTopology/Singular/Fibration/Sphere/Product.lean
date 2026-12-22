/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence
import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.Degeneration
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Category.TopCat.Trivialization

/-!
# The Serre spectral sequence of the product `Sⁿ × F → Sⁿ`

The projection `Sⁿ × F ⟶ Sⁿ` is a Serre fibration with fibre `F`
(`TauCeti.TopCat.mem_serreFibrations_fst`). Its Serre spectral sequence
(`TauCeti.TopCat.sphereProdSerreSpectralSequence`), over the CW structure of `Sⁿ` with one `0`-cell
and one `n`-cell, degenerates at the first page, for every `F` and coefficients in any ring
(`TauCeti.TopCat.sphereProdSerreSpectralSequence_degeneratesAt`), because the second projection
retracts `Sⁿ × F` onto the fibre over the pole. So for `n ≥ 1` its two columns are the homology of
`F` on every page: `E^r_{0,q} ≅ Hq(F; R)`
(`TauCeti.TopCat.sphereProdSerreSpectralSequencePageXIsoPole`) and `E^r_{n,q} ≅ Hq(F; R)`
(`TauCeti.TopCat.sphereProdSerreSpectralSequencePageXIsoTopCell`) for all `r ≥ 1`.
Over a field the Serre spectral sequence of a product over any CW complex degenerates at the second
page (`TauCeti.TopCat.serreSpectralSequence_fst_degeneratesAt`).

## The product `S² × S¹ → S²`

For `n = 2` and `F` the circle, every page is the homology of the circle in the columns `0` and `2`:
it is `R` at the classical positions `(0, 0)`, `(0, 1)`, `(2, 0)` and `(2, 1)`
(`TauCeti.TopCat.nonempty_sphere2ProdCircleSerreSpectralSequence_page_X_iso`) and zero elsewhere
(`TauCeti.TopCat.isZero_sphere2ProdCircleSerreSpectralSequence_page_X`). The second page has the
same entries as that of the Hopf fibration `S¹ → S³ → S²`
(`TauCeti.TopCat.hopfSerreSpectralSequence`), but the differentials differ. For the product
`d² : E²_{2,0} ⟶ E²_{0,1}` is zero
(`TauCeti.TopCat.sphere2ProdCircleSerreSpectralSequence_page_three_d_eq_zero`), like all the other
differentials; for the Hopf fibration `d²` is an isomorphism
(`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`). So the second page, even over a
simply connected base, does not determine the differentials.

In Mathlib's cohomological indexing the classical page `E^r` is the page numbered `r + 1`, and the
classical position `(k, q)` is `(1 - q - 2k, k - 1)`. So the four positions are `(1, -1)`,
`(0, -1)`, `(-3, 1)` and `(-4, 1)`, and `d²` goes from `(-3, 1)` to `(0, -1)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Metric CartesianMonoidalCategory

namespace TauCeti.TopCat

section Product

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1) (F : _root_.TopCat.{u})
  (R : Type u) [Ring R]

/-- **The Serre spectral sequence of the product** `Sⁿ × F ⟶ Sⁿ`, for the CW structure on `Sⁿ` with
one `0`-cell and one `n`-cell. -/
abbrev sphereProdSerreSpectralSequence :=
  sphereSerreSpectralSequence h (fst (_root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)) F) R

/-- **The Serre spectral sequence of `Sⁿ × F ⟶ Sⁿ` degenerates at the first page** (numbered `2`),
for every space `F` and coefficients in any ring: every differential of every page vanishes. The
second projection retracts `Sⁿ × F` onto the fibre over the pole, whose inclusion is therefore
injective on homology. -/
theorem sphereProdSerreSpectralSequence_degeneratesAt :
    (sphereProdSerreSpectralSequence h F R).DegeneratesAt 2 := by
  refine sphereSerreSpectralSequence_degeneratesAt_of_mono h _ R fun m ↦ ?_
  let S := _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)
  let e := _root_.TopCat.isoOfHomeo (fstFiberHomeomorph (B := S) F (spherePolePoint h))
  have hfac : (fst S F).fiberι (spherePolePoint h) ≫ snd S F = e.hom := by
    ext x
    exact (congrArg (snd S F) ((fst S F).fiberι_apply _ x)).trans
      (fstFiberHomeomorph_apply (B := S) (F := F) _ x).symm
  have : Mono (H.map ((fst S F).fiberι (spherePolePoint h)) ≫ H.map (snd S F)) := by
    rw [← H.map_comp, hfac]
    infer_instance
  exact mono_of_mono (H.map ((fst S F).fiberι (spherePolePoint h))) (H.map (snd S F))

/-- **The column `0` of the Serre spectral sequence of `Sⁿ × F ⟶ Sⁿ`** is the homology of `F` on
every page: `E_{0,q} ≅ Hq(F; R)`, through the fibre over the pole, identified with
`F` by the second projection. The hypothesis `1 ≤ n` cannot be dropped: for `n = 0`
the columns `0` and `n` are the same, and since `S⁰` has two points it is the sum of two copies of
`Hq(F; R)`. -/
def sphereProdSerreSpectralSequencePageXIsoPole (hn : 1 ≤ n) (r : ℤ) (hr : 2 ≤ r) (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -(q : ℕ)) :
    ((sphereProdSerreSpectralSequence h F R).page r).X pq ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj F :=
  ((sphereProdSerreSpectralSequence h F R).pageXIsoOfStabilises pq 2 le_rfl
      ((sphereProdSerreSpectralSequence_degeneratesAt h F R).stabilisesAt pq) r hr).symm ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoPole h _ R hn q pq hb ha ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).mapIso
        (_root_.TopCat.isoOfHomeo (fstFiberHomeomorph
          (B := _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)) F (spherePolePoint h)))

/-- **The column `n` of the Serre spectral sequence of `Sⁿ × F ⟶ Sⁿ`** is the homology of `F` on
every page: `E_{n,q} ≅ Hq(F; R)`, through the fibre over the centre of the `n`-cell,
identified with `F` by the second projection. The hypothesis `1 ≤ n` cannot be dropped: for `n = 0`
the columns `0` and `n` are the same, and since `S⁰` has two points it is the sum of two copies of
`Hq(F; R)`. -/
def sphereProdSerreSpectralSequencePageXIsoTopCell (hn : 1 ≤ n) (r : ℤ) (hr : 2 ≤ r) (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n : ℕ)) :
    ((sphereProdSerreSpectralSequence h F R).page r).X pq ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj F :=
  ((sphereProdSerreSpectralSequence h F R).pageXIsoOfStabilises pq 2 le_rfl
      ((sphereProdSerreSpectralSequence_degeneratesAt h F R).stabilisesAt pq) r hr).symm ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoTopCell h R mem_serreFibrations_fst hn q pq hb ha ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).mapIso
        (_root_.TopCat.isoOfHomeo (fstFiberHomeomorph
          (B := _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1)) F (sphereTopCellCenter h)))

end Product

/-! ### The product `S² × S¹ → S²` -/

section Circle

variable (R : Type) [Ring R]

/-- **The Serre spectral sequence of the product** `S² × S¹ ⟶ S²`, for the CW structure on `S²` with
one `0`-cell and one `2`-cell. The circle is the unit circle of `ℂ`, the fibre of the Hopf fibration
in `TauCeti.TopCat.hopfSerreSpectralSequence`. -/
abbrev sphere2ProdCircleSerreSpectralSequence :=
  sphereProdSerreSpectralSequence (rfl : Fintype.card (Fin 3) = 2 + 1)
    (_root_.TopCat.of (sphere (0 : ℂ) 1)) R

/-- The homology of the circle in the degrees `0` and `1` is the coefficient ring. -/
private lemma nonempty_singularHomology_circle_iso {q : ℕ} (hq : q ≤ 1) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : ℂ) 1)) ≅ ModuleCat.of R R) := by
  have : PathConnectedSpace (sphere (0 : ℂ) 1) :=
    pathConnectedSpace_sphere_of_finrank_eq (n := 0) Complex.finrank_real_complex 0 zero_le_one
  interval_cases q
  · exact ⟨asIso ((_root_.TopCat.of (sphere (0 : ℂ) 1)).singularHomology₀ε (ModuleCat.of R R))⟩
  · exact ⟨(ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso (ModuleCat.of R R)
      Complex.finrank_real_complex le_rfl⟩

/-- **The nonzero entries of the spectral sequence of `S² × S¹ ⟶ S²`.** At the classical positions
`(0, 0)`, `(0, 1)`, `(2, 0)` and `(2, 1)`, which are `(1, -1)`, `(0, -1)`, `(-3, 1)` and `(-4, 1)`
in Mathlib's indexing, every page is the coefficient ring. The second page is the case `r = 3`. -/
theorem nonempty_sphere2ProdCircleSerreSpectralSequence_page_X_iso (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hpq : pq ∈ ({(1, -1), (0, -1), (-3, 1), (-4, 1)} : Set (ℤ × ℤ))) :
    Nonempty (((sphere2ProdCircleSerreSpectralSequence R).page r).X pq ≅ ModuleCat.of R R) := by
  have h₀ := nonempty_singularHomology_circle_iso R zero_le_one
  have h₁ := nonempty_singularHomology_circle_iso R le_rfl
  simp only [mem_insert_iff, mem_singleton_iff] at hpq
  rcases hpq with rfl | rfl | rfl | rfl
  · exact h₀.map (sphereProdSerreSpectralSequencePageXIsoPole (n := 2) rfl _ R (by lia)
      r hr 0 _ rfl rfl ≪≫ ·)
  · exact h₁.map (sphereProdSerreSpectralSequencePageXIsoPole (n := 2) rfl _ R (by lia)
      r hr 1 _ rfl rfl ≪≫ ·)
  · exact h₀.map (sphereProdSerreSpectralSequencePageXIsoTopCell (n := 2) rfl _ R (by lia)
      r hr 0 _ rfl rfl ≪≫ ·)
  · exact h₁.map (sphereProdSerreSpectralSequencePageXIsoTopCell (n := 2) rfl _ R (by lia)
      r hr 1 _ rfl rfl ≪≫ ·)

/-- **The spectral sequence of `S² × S¹ ⟶ S²` has at most four nonzero entries on every page.** Away
from the classical positions `(0, 0)`, `(0, 1)`, `(2, 0)` and `(2, 1)`, which are `(1, -1)`,
`(0, -1)`, `(-3, 1)` and `(-4, 1)` in Mathlib's indexing, every page vanishes. The second page is
the case `r = 3`. -/
theorem isZero_sphere2ProdCircleSerreSpectralSequence_page_X (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (hpq : pq ∉ ({(1, -1), (0, -1), (-3, 1), (-4, 1)} : Set (ℤ × ℤ))) :
    IsZero (((sphere2ProdCircleSerreSpectralSequence R).page r).X pq) := by
  let _ := sphereRelCWComplex (rfl : Fintype.card (Fin 3) = 2 + 1)
  let S := sphere2ProdCircleSerreSpectralSequence R
  obtain ⟨a, b⟩ := pq
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hpq
  -- Below the row `0` the first page vanishes.
  by_cases hq : 0 ≤ a + 2 * b
  · exact S.isZero_page_X_of_le le_rfl (isZero_serreSpectralSequence_page_two_X
      (mem_serreFibrations_fst (B := _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
      R _ (a, b) hq) r hr
  -- Outside the columns `0` and `2` the first page vanishes.
  by_cases hb : b ≠ -1 ∧ b ≠ 1
  · exact S.isZero_page_X_of_le le_rfl (isZero_sphereSerreSpectralSequence_page_two_X
      (ι := Fin 3) (n := 2) rfl _ R (a, b) hb.1 hb.2) r hr
  -- In the two columns only the rows `q ≥ 2` are left, where the circle has no homology.
  obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le (by lia : 0 ≤ -(a + 2 * b) - 1)
  have hzero : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) q).obj
      (ModuleCat.of R R)).obj (_root_.TopCat.of (sphere (0 : ℂ) 1))) :=
    (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
      (ModuleCat.of R R) Complex.finrank_real_complex (by lia) (by lia)
  rcases (by lia : b = -1 ∨ b = 1) with rfl | rfl
  · exact hzero.of_iso
      (sphereProdSerreSpectralSequencePageXIsoPole (n := 2) rfl _ R (by lia) r hr q
        (a, -1) rfl (by dsimp only; lia))
  · exact hzero.of_iso
      (sphereProdSerreSpectralSequencePageXIsoTopCell (n := 2) rfl _ R (by lia) r hr q
        (a, 1) rfl (by dsimp only; lia))

/-- **The differential `d² : E²_{2,0} ⟶ E²_{0,1}` vanishes for the product** `S² × S¹ ⟶ S²`, at the
positions `(-3, 1)` and `(0, -1)` of the page `3`. For the Hopf fibration, whose second page has the
same entries, this differential is an isomorphism
(`TauCeti.TopCat.isIso_hopfSerreSpectralSequence_page_three_d`). -/
theorem sphere2ProdCircleSerreSpectralSequence_page_three_d_eq_zero :
    ((sphere2ProdCircleSerreSpectralSequence R).page 3).d (-3, 1) (0, -1) = 0 :=
  (sphereProdSerreSpectralSequence_degeneratesAt _ _ R).d_eq_zero (by lia) _ _

end Circle

end TauCeti.TopCat
