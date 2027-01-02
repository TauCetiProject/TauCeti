/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence

/-!
# The Serre spectral sequence of the path-loop fibration of a sphere

Let `Sⁿ` be the unit sphere of `EuclideanSpace ℝ ι` with `Fintype.card ι = n + 1`, and `x` a point
of it. The paths in `Sⁿ` ending at `x` form a contractible space `P`
(`TauCeti.MappingPathFiber`), and sending a path to its starting point is a Hurewicz fibration
`P → Sⁿ` (`TauCeti.MappingPathFiber.isHurewiczFibration_proj`) whose fibre over a point `b` is the
space of paths from `b` to `x`, homotopy equivalent to the loop space `ΩSⁿ` at `x`
(`TauCeti.MappingPathFiber.projFiberHomotopyEquivLoopSpace`). This is the path-loop fibration
`ΩSⁿ → P → Sⁿ`. Its Serre spectral sequence
(`TauCeti.TopCat.pathLoopSerreSpectralSequence`), over the CW structure of `Sⁿ` with one `0`-cell
and one `n`-cell, is read here from the general shape of the spectral sequence of a fibration over
a sphere (`TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.SpectralSequence`). In the classical
indexing `E^r_{k,q}`, for `n ≥ 1`:

* up to the page `Eⁿ`, the two columns `k = 0` and `k = n` are the homology of the loop space,
  `E^r_{0,q} ≅ Hq(ΩSⁿ; R)` and `E^r_{n,q} ≅ Hq(ΩSⁿ; R)`
  (`TauCeti.TopCat.pathLoopSerreSpectralSequencePageXIsoPole`,
  `TauCeti.TopCat.pathLoopSerreSpectralSequencePageXIsoTopCell`), and every other column vanishes
  (`TauCeti.TopCat.isZero_sphereSerreSpectralSequence_page_two_X`); for `n ≥ 2` this is the second
  page `E² = H_*(Sⁿ) ⊗ H_*(ΩSⁿ; R)`;
* the transgression `dⁿ : Eⁿ_{n,q} ⟶ Eⁿ_{0,q+n-1}` is an isomorphism whenever `q + n ≥ 2`, in
  particular for every `q` when `n ≥ 2`
  (`TauCeti.TopCat.isIso_pathLoopSerreSpectralSequence_page_d`): the total space is contractible,
  so the kernel and the cokernel of `dⁿ`, graded pieces of `Hq+n(P; R)` and `Hq+n-1(P; R)`,
  vanish;
* the spectral sequence converges to the homology of a point: the last page `Eⁿ⁺¹` vanishes
  outside the position `(0, 0)` (`TauCeti.TopCat.isZero_pathLoopSerreSpectralSequence_page_X`),
  where it is `R` (`TauCeti.TopCat.pathLoopSerreSpectralSequenceLastPageXIso`).

For `n ≥ 2`, the homology of `ΩSⁿ` is `R` in the degrees divisible by `n - 1` and zero in the others
(`TauCeti.singularHomologyLoopSpaceSphereIso`, `TauCeti.isZero_singularHomology_loopSpace_sphere`),
computed through the Wang sequence of the same fibration. So the page `E^r`, for
`1 ≤ r ≤ n`, is `R` at the positions `(0, j(n - 1))` and `(n, j(n - 1))` and zero elsewhere
(`TauCeti.TopCat.pathLoopSerreSpectralSequencePageXIsoPoleOfMul`,
`TauCeti.TopCat.pathLoopSerreSpectralSequencePageXIsoTopCellOfMul`,
`TauCeti.TopCat.isZero_pathLoopSerreSpectralSequence_page_X_of_not_dvd`). For `S²` every row is
`R`, and each transgression `d² : E²_{2,q} ⟶ E²_{0,q+1}` is an isomorphism `R ≅ R`. Classically
this is read the other way: since `H₀(ΩS²) ≅ ℤ` and every transgression is an isomorphism, induction
on `q` along the transgressions gives `Hq(ΩS²; ℤ) ≅ ℤ` for every `q`.

The hypothesis `q + n ≥ 2` is needed: for `n = 1` and a nonzero ring `R`, the transgression
`d¹ : E¹_{1,0} ⟶ E¹_{0,0}` has cokernel `H₀(P; R) ≅ R`, so it is not surjective
(`TauCeti.TopCat.not_epi_pathLoopSerreSpectralSequence_page_d_of_eq_one`).

In Mathlib's cohomological indexing, the classical page `E^r` is the page numbered `r + 1`, and the
classical position `(k, q)` is `(1 - q - 2k, k - 1)`, so the columns `0` and `n` are `b = -1` and
`b = n - 1`, the row `q` is `a + 2b = -q - 1`, and the transgression is the differential of the page
numbered `n + 1`, from `(a, n - 1)` to `(a + n + 1, -1)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505 (the homology of the loop space of a sphere).
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the homology of `ΩSⁿ` from the path-loop fibration over `Sⁿ`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Module AlgebraicTopology
open scoped Topology.Homotopy

namespace TauCeti

namespace TopCat

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)
  (x : sphere (0 : EuclideanSpace ℝ ι) 1) (R : Type u) [Ring R]

/-- **The path-loop fibration of a sphere** `ΩSⁿ → P → Sⁿ`, as a morphism of `TopCat`: `P` is the
space of paths in `Sⁿ` ending at `x`, and a path is sent to its starting point. -/
abbrev spherePathLoopFibration :
    _root_.TopCat.of (MappingPathFiber (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ ι) 1)) x) ⟶
      _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  _root_.TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id _) x)

/-- **The Serre spectral sequence of the path-loop fibration** `ΩSⁿ → P → Sⁿ`
(`TauCeti.TopCat.spherePathLoopFibration`), for the CW structure on `Sⁿ` with one `0`-cell and one
`n`-cell. -/
abbrev pathLoopSerreSpectralSequence :=
  sphereSerreSpectralSequence h (spherePathLoopFibration x) R

/-- The path-loop fibration of `Sⁿ` is a Serre fibration. -/
private lemma serreFibrations_spherePathLoopFibration :
    serreFibrations (spherePathLoopFibration x) :=
  (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id _) x).mem_serreFibrations

/-- The total space of the path-loop fibration has no homology in positive degrees. -/
private lemma isZero_singularHomology_pathLoop {m : ℕ} (hm : m ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj
      (_root_.TopCat.of
        (MappingPathFiber (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ ι) 1)) x))) :=
  isZero_singularHomologyFunctor_of_contractibleSpace _ _ hm

include h in
/-- The fibre of the path-loop fibration of `Sⁿ` over a point `b`, the space of paths from `b` to
`x`, is homotopy equivalent to the loop space of `Sⁿ` at `x`. -/
private def fiberHomotopyEquiv (hn : 1 ≤ n) (b : sphere (0 : EuclideanSpace ℝ ι) 1) :
    ContinuousMap.HomotopyEquiv
      (spherePathLoopFibration x ⁻¹' {b})
      (Ω (sphere (0 : EuclideanSpace ℝ ι) 1) x) :=
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace, h]; norm_cast; omega) 0 zero_le_one
  -- The preimage of `{b}` under `spherePathLoopFibration x` is the subtype
  -- `{p // MappingPathFiber.proj _ x p = b}` by definition, as for
  -- `TauCeti.TopCat.hopfSerreSpectralSequenceSecondPageXIsoPole`.
  MappingPathFiber.projFiberHomotopyEquivLoopSpace (ContinuousMap.id _) x b
    (PathConnectedSpace.somePath _ _)

/-- **The column `0` of the Serre spectral sequence of the path-loop fibration** is the homology of
the loop space up to the page `Eⁿ`: `E^r_{0,q} ≅ Hq(ΩSⁿ; R)` for `2 ≤ r ≤ n + 1` in Mathlib's
numbering of the pages, through the fibre over the pole. -/
def pathLoopSerreSpectralSequencePageXIsoPole (hn : 1 ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (hrn : r ≤ n + 1) (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -(q : ℕ)) :
    ((pathLoopSerreSpectralSequence h x R).page r).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (Ω (sphere (0 : EuclideanSpace ℝ ι) 1) x)) :=
  sphereSerreSpectralSequencePageXIsoFirstPageX h (spherePathLoopFibration x) R r hr hrn pq
      (Or.inl hb) ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoPole h (spherePathLoopFibration x) R hn q pq hb ha ≪≫
    (fiberHomotopyEquiv h x hn _).singularHomologyIso (ModuleCat.of R R) q

/-- **The column `n` of the Serre spectral sequence of the path-loop fibration** is the homology of
the loop space up to the page `Eⁿ`: `E^r_{n,q} ≅ Hq(ΩSⁿ; R)` for `2 ≤ r ≤ n + 1` in Mathlib's
numbering of the pages, through the fibre over the centre of the `n`-cell. -/
def pathLoopSerreSpectralSequencePageXIsoTopCell (hn : 1 ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (hrn : r ≤ n + 1) (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n : ℕ)) :
    ((pathLoopSerreSpectralSequence h x R).page r).X pq ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (Ω (sphere (0 : EuclideanSpace ℝ ι) 1) x)) :=
  sphereSerreSpectralSequencePageXIsoFirstPageX h (spherePathLoopFibration x) R r hr hrn pq
      (Or.inr hb) ≪≫
    sphereSerreSpectralSequenceFirstPageXIsoTopCell h R (serreFibrations_spherePathLoopFibration x)
      hn q pq hb ha ≪≫
    (fiberHomotopyEquiv h x hn _).singularHomologyIso (ModuleCat.of R R) q

/-- **The transgression of the path-loop fibration is an isomorphism.** In the Serre spectral
sequence of the path-loop fibration of `Sⁿ`, the differential `dⁿ : Eⁿ_{n,q} ⟶ Eⁿ_{0,q+n-1}` of the
page numbered `n + 1` is an isomorphism when `q + n ≥ 2`: its kernel and cokernel are graded pieces
of `Hq+n(P; R)` and `Hq+n-1(P; R)`, which vanish since the total space `P` is contractible. -/
theorem isIso_pathLoopSerreSpectralSequence_page_d (hn : 1 ≤ n) (r : ℤ) (hr : r = n + 1)
    (q : ℕ) (hq : 2 ≤ q + n) (pq pq' : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n : ℕ)) (hpq' : pq + ((n + 1 : ℤ), -(n : ℤ)) = pq') :
    IsIso (((pathLoopSerreSpectralSequence h x R).page r (by lia)).d pq pq') := by
  have := mono_sphereSerreSpectralSequence_page_d h (spherePathLoopFibration x) R hn r hr pq pq'
    hb hpq' ha (isZero_singularHomology_pathLoop x R (by lia))
  have := epi_sphereSerreSpectralSequence_page_d h (spherePathLoopFibration x) R hn r hr pq pq'
    hb hpq' (m := q + n - 1) (by rw [← hpq']; simp only [Prod.fst_add, Prod.snd_add]; lia)
    (isZero_singularHomology_pathLoop x R (by lia))
  exact isIso_of_mono_of_epi _

/-- **The Serre spectral sequence of the path-loop fibration converges to the homology of a
point.** For `n ≥ 1`, the page numbered `n + 2`, the last one (classically `Eⁿ⁺¹ = E^∞`), vanishes
outside the classical position `(0, 0)`, which is `(1, -1)` in Mathlib's indexing. -/
theorem isZero_pathLoopSerreSpectralSequence_page_X (hn : 1 ≤ n) (pq : ℤ × ℤ)
    (hpq : pq ≠ (1, -1)) :
    IsZero (((pathLoopSerreSpectralSequence h x R).page (n + 2)).X pq) := by
  let S := pathLoopSerreSpectralSequence h x R
  -- Below the row `0`, and outside the two columns, the first page already vanishes.
  by_cases hrow : 0 ≤ pq.1 + 2 * pq.2
  · let _ := sphereRelCWComplex h
    exact S.isZero_page_X_of_le le_rfl
      (isZero_serreSpectralSequence_page_two_X (serreFibrations_spherePathLoopFibration x)
          (ModuleCat.of R R) _ pq
        hrow) _ (by lia)
  by_cases hcol : pq.2 = -1 ∨ pq.2 = n - 1
  · -- In the two columns, the total degree `m` is positive, and `Hₘ(P; R) = 0`.
    obtain ⟨m, hm⟩ : ∃ m : ℕ, pq.1 + pq.2 = -(m : ℤ) ∧ m ≠ 0 := by
      refine ⟨(-(pq.1 + pq.2)).toNat, by lia, fun hm ↦ hpq ?_⟩
      ext <;> rcases hcol with hcol | hcol <;> simp only at hcol ⊢ <;> lia
    exact isZero_sphereSerreSpectralSequence_page_X_of_isZero h (spherePathLoopFibration x) R pq
      hcol hm.1 (isZero_singularHomology_pathLoop x R hm.2)
  · exact S.isZero_page_X_of_le le_rfl (isZero_sphereSerreSpectralSequence_page_two_X h
      (spherePathLoopFibration x) R pq (by tauto) (by tauto)) _ (by lia)

/-- **The last page of the Serre spectral sequence of the path-loop fibration at `(0, 0)`.** The
object at the classical position `(0, 0)`, which is `(1, -1)` in Mathlib's indexing, of the page
numbered `n + 2` (classically `Eⁿ⁺¹ = E^∞`) is `H₀(P; R) ≅ R`, through the augmentation of the
contractible, hence path-connected, total space `P`. -/
def pathLoopSerreSpectralSequenceLastPageXIso :
    ((pathLoopSerreSpectralSequence h x R).page (n + 2)).X (1, -1) ≅ ModuleCat.of R R :=
  sphereSerreSpectralSequencePageXIsoHomologyZero h R (serreFibrations_spherePathLoopFibration x)
      (1, -1) rfl (by norm_num) ≪≫
    asIso ((_root_.TopCat.of (MappingPathFiber
      (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ ι) 1)) x)).singularHomology₀ε
        (ModuleCat.of R R))

/-- **The hypothesis `q + n ≥ 2` of `TauCeti.TopCat.isIso_pathLoopSerreSpectralSequence_page_d` is
needed.** For the circle (`n = 1`) and a nonzero ring `R`, the transgression
`d¹ : E¹_{1,0} ⟶ E¹_{0,0}`, from `(-1, 0)` to `(1, -1)` on the page numbered `2`, is not an
epimorphism: its cokernel is the last page at `(0, 0)`, which is `H₀(P; R) ≅ R`. -/
theorem not_epi_pathLoopSerreSpectralSequence_page_d_of_eq_one [Nontrivial R] (hn : n = 1) :
    ¬ Epi (((pathLoopSerreSpectralSequence h x R).page 2).d (-1, 0) (1, -1)) := by
  subst hn
  intro
  let S := pathLoopSerreSpectralSequence h x R
  -- The differential out of `(1, -1)` lands in the row `-1`, which is empty.
  have hd : (S.page 2).d (1, -1) (3, -2) = 0 :=
    (isZero_sphereSerreSpectralSequence_page_two_X h (spherePathLoopFibration x) R (3, -2)
      (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hz := S.isZero_page_X_add_one_of_epi (r := 2) (pq₀ := (-1, 0)) le_rfl
    (ComplexShape.prev_eq' _ (by ext <;> norm_num)) (ComplexShape.next_eq' _ (by ext <;> norm_num))
    hd
  -- The page numbered `2 + 1` is the last page `1 + 2`, where `(1, -1)` carries `R`.
  have hR : IsZero (ModuleCat.of R R) :=
    (hz.of_iso (eqToIso (by congr 2))).of_iso (pathLoopSerreSpectralSequenceLastPageXIso h x R).symm
  exact not_subsingleton R (ModuleCat.isZero_iff_subsingleton.1 hR)

/-! ### The pages before the transgression for `n ≥ 2` -/

/-- **The rows of the Serre spectral sequence of the path-loop fibration not divisible by
`n - 1` vanish.** For `n ≥ 2`, every page, from the first one on, vanishes in the classical row `q`
(the positions with `a + 2b = -q - 1` in Mathlib's indexing) when `n - 1` does not divide `q`:
the first page there is the homology of `ΩSⁿ` in degree `q`, or zero. -/
theorem isZero_pathLoopSerreSpectralSequence_page_X_of_not_dvd (hn : 2 ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (q : ℕ) (hq : pq.1 + 2 * pq.2 = -(q : ℤ) - 1) (hdvd : ¬ (n - 1) ∣ q) :
    IsZero (((pathLoopSerreSpectralSequence h x R).page r).X pq) := by
  let S := pathLoopSerreSpectralSequence h x R
  refine S.isZero_page_X_of_le le_rfl ?_ r hr
  have hΩ := isZero_singularHomology_loopSpace_sphere
    (E := EuclideanSpace ℝ ι) (by rw [finrank_euclideanSpace, h]) hn x R hdvd
  by_cases hb₀ : pq.2 = -1
  · exact hΩ.of_iso (pathLoopSerreSpectralSequencePageXIsoPole h x R (by lia) 2 le_rfl
      (by lia) q pq hb₀ (by lia))
  by_cases hb₁ : pq.2 = n - 1
  · exact hΩ.of_iso (pathLoopSerreSpectralSequencePageXIsoTopCell h x R (by lia) 2 le_rfl
      (by lia) q pq hb₁ (by push_cast; lia))
  exact isZero_sphereSerreSpectralSequence_page_two_X h (spherePathLoopFibration x) R pq hb₀ hb₁

/-- **The column `0` of the Serre spectral sequence of the path-loop fibration in the rows
`j(n - 1)`.** For `n ≥ 2` and `2 ≤ r ≤ n + 1` in Mathlib's numbering of the pages,
`E^r_{0,j(n-1)} ≅ H_{j(n-1)}(ΩSⁿ; R) ≅ R`. -/
def pathLoopSerreSpectralSequencePageXIsoPoleOfMul (hn : 2 ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (hrn : r ≤ n + 1) (j : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1)
    (ha : pq.1 + pq.2 = -(j * (n - 1) : ℕ)) :
    ((pathLoopSerreSpectralSequence h x R).page r).X pq ≅ ModuleCat.of R R :=
  pathLoopSerreSpectralSequencePageXIsoPole h x R (by lia) r hr hrn _ pq hb ha ≪≫
    singularHomologyLoopSpaceSphereIso (E := EuclideanSpace ℝ ι)
      (by rw [finrank_euclideanSpace, h]) hn x R j

/-- **The column `n` of the Serre spectral sequence of the path-loop fibration in the rows
`j(n - 1)`.** For `n ≥ 2` and `2 ≤ r ≤ n + 1` in Mathlib's numbering of the pages,
`E^r_{n,j(n-1)} ≅ H_{j(n-1)}(ΩSⁿ; R) ≅ R`. -/
def pathLoopSerreSpectralSequencePageXIsoTopCellOfMul (hn : 2 ≤ n) (r : ℤ) (hr : 2 ≤ r)
    (hrn : r ≤ n + 1) (j : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(j * (n - 1) + n : ℕ)) :
    ((pathLoopSerreSpectralSequence h x R).page r).X pq ≅ ModuleCat.of R R :=
  pathLoopSerreSpectralSequencePageXIsoTopCell h x R (by lia) r hr hrn _ pq hb ha ≪≫
    singularHomologyLoopSpaceSphereIso (E := EuclideanSpace ℝ ι)
      (by rw [finrank_euclideanSpace, h]) hn x R j

end TopCat

end TauCeti
