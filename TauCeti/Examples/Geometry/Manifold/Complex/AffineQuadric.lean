/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Geometry.Manifold.Complex.CWModel
public import TauCeti.RingTheory.MvPolynomial.AffineQuadric
import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.AlgebraicTopology.FermatFiber.PhamSkeleton

/-!
# The affine quadric and its sphere model

The affine quadric `Q = {z ∈ ℂ^ι | ∑ i, z i ^ 2 = 1}`, cut out by
`TauCeti.affineQuadricEquation`, is a smooth hypersurface of complex dimension `n` when
`card ι = n + 1`. By the Andreotti–Frankel theorem it is homotopy equivalent to a CW complex
without cells above dimension `n`
(`TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`). This file shows
that the bound is attained, by computing the homotopy type of `Q`: it is the sphere `Sⁿ`.

Numbering the coordinates, `Q` is the Fermat fibre `TauCeti.fermatFiber` of the constant exponent
family `2`. Pham's retraction `TauCeti.phamRetraction` deforms the Fermat fibre onto its Pham
skeleton, the points all of whose squares `z i ^ 2` are real and nonnegative. A complex number has
a real nonnegative square exactly when it is real, so for the exponents `2` the skeleton is the set
of real points of `Q`, the unit sphere of `ℝ^ι`. So `Q` deformation retracts onto its real sphere
(`TauCeti.affineQuadricHomotopyEquiv`); the retraction moves each square `z i ^ 2` to its
normalised positive real part (`TauCeti.affineQuadricHomotopyEquiv_apply_sq`). Classically `Q` is
even diffeomorphic to the tangent bundle of `Sⁿ`, with the real sphere as zero section; only the
deformation retraction is used here.

Hence `Q` has the homology of `Sⁿ`
(`TauCeti.finrank_singularHomology_affineZeroLocus_affineQuadricEquation`): for `n ≥ 1` its Betti
numbers are `1` in degrees `0` and `n` and zero otherwise, and for `n = 0` the only nonzero one is
`2` in degree `0`. For `n ≥ 1` its top homology `Hₙ(Q; ℤ)` is `ℤ`
(`TauCeti.nonempty_singularHomology_affineZeroLocus_affineQuadricEquation_iso`). So every CW model
of `Q` has an `n`-cell
(`TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`), and the
dimension bound of the Andreotti–Frankel theorem is sharp
(`TauCeti.le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`).

For `n = 1` the quadric is the conic `z₀² + z₁² = 1`, isomorphic to `ℂ*` by
`(z₀, z₁) ↦ z₀ + i z₁`, with the homotopy type of the circle; for `n = 0` it is the two points
`±1` of `ℂ`.

## Main declarations

* `TauCeti.affineQuadricHomotopyEquiv`: the affine quadric in `ℂ^ι` is homotopy equivalent to the
  unit sphere of `ℝ^ι`.
* `TauCeti.finrank_singularHomology_affineZeroLocus_affineQuadricEquation`: its Betti numbers are
  those of `Sⁿ`.
* `TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`: every
  CW model has a cell of dimension `n`.
* `TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`: it has a CW model
  with no cells above dimension `n`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7.
* A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, Annals of
  Mathematics (2) 69 (1959), 713–717.
* F. Pham, *Formules de Picard–Lefschetz généralisées et ramification des intégrales*,
  Bull. Soc. Math. France 93 (1965), 333–367, Part I, Sections 1–2.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Function Limits Metric Module MvPolynomial Set Topology
open Topology.RelCWComplex
open scoped ContinuousMap unitInterval

universe u

namespace TauCeti

variable (ι : Type u) [Fintype ι]

/-- The affine quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is the Fermat fibre of the constant exponent
family `2`, after numbering the coordinates by `Fintype.equivFin ι`. -/
private def quadricHomeomorphFermatFiber :
    affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₜ
      fermatFiber (fun _ : Fin (Fintype.card ι) ↦ 2) :=
  (Homeomorph.piCongrLeft (Y := fun _ ↦ ℂ) (Fintype.equivFin ι).symm).symm.subtype fun z ↦ by
    rw [mem_affineZeroLocus_affineQuadricEquation, ← (Fintype.equivFin ι).symm.sum_comp,
      Homeomorph.piCongrLeft_symm_apply]

open scoped ComplexOrder in
/-- A complex number has a real nonnegative square exactly when it is real. -/
private theorem im_eq_zero_iff_sq {z : ℂ} : (z ^ 2).im = 0 ∧ 0 ≤ (z ^ 2).re ↔ z.im = 0 := by
  rw [← Complex.sq_nonneg_iff (z := z), Complex.nonneg_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1⟩⟩

/-- For the exponents `2`, the Pham skeleton of the Fermat fibre, the points with real nonnegative
squares, is the set of real points, so it is the unit sphere of `ℝ^ι`. -/
private def phamSkeletonHomeomorphSphere :
    phamSkeleton (fun _ : Fin (Fintype.card ι) ↦ 2) ≃ₜ sphere (0 : EuclideanSpace ℝ ι) 1 where
  toFun s := ⟨WithLp.toLp 2 fun i ↦ (s.val.val (Fintype.equivFin ι i)).re, by
    have h : ∑ j, (s.val.val j).re ^ 2 = 1 := by
      have hs := congrArg Complex.re s.val.property
      rw [Complex.re_sum, Complex.one_re] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have him := im_eq_zero_iff_sq.1 (s.property j)
      simp [sq, him]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa [(Fintype.equivFin ι).sum_comp (fun j ↦ (s.val.val j).re ^ 2)] using h⟩
  invFun x := ⟨⟨fun j ↦ ((x : EuclideanSpace ℝ ι) ((Fintype.equivFin ι).symm j) : ℂ), by
    have hx : ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere x]
    rw [EuclideanSpace.real_norm_sq_eq, ← (Fintype.equivFin ι).symm.sum_comp] at hx
    change ∑ j, ((x : EuclideanSpace ℝ ι) ((Fintype.equivFin ι).symm j) : ℂ) ^ 2 = 1
    exact_mod_cast hx⟩, fun j ↦ im_eq_zero_iff_sq.2 (Complex.ofReal_im _)⟩
  left_inv s := Subtype.ext <| Subtype.ext <| funext fun j ↦ Complex.ext (by simp)
    (by simp [im_eq_zero_iff_sq.1 (s.property j)])
  right_inv x := Subtype.ext <| by ext i; simp
  continuous_toFun := by
    refine .subtype_mk (.comp (g := fun v : Fin (Fintype.card ι) → ℂ ↦
      WithLp.toLp 2 fun i ↦ (v (Fintype.equivFin ι i)).re) ?_
        (continuous_subtypeVal.comp continuous_subtypeVal)) _
    fun_prop
  continuous_invFun := by
    refine .subtype_mk (.subtype_mk (.comp (g := fun x : EuclideanSpace ℝ ι ↦
      fun j ↦ (x ((Fintype.equivFin ι).symm j) : ℂ)) ?_ continuous_subtypeVal) _) _
    fun_prop

/-- **The sphere model of the affine quadric.** The affine quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is
homotopy equivalent to the unit sphere of `ℝ^ι`. It is the Fermat fibre of the exponents `2`, and
Pham's retraction `TauCeti.phamRetraction` deforms it onto its Pham skeleton, the points with real
nonnegative squares, which is the unit sphere of real points. The homotopy inverse includes the
sphere as the real points of the quadric. -/
def affineQuadricHomotopyEquiv :
    affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ sphere (0 : EuclideanSpace ℝ ι) 1 :=
  (quadricHomeomorphFermatFiber ι).toHomotopyEquiv.trans <|
    (fermatFiberHomotopyEquivPhamSkeleton _ fun _ ↦ two_ne_zero).trans
      (phamSkeletonHomeomorphSphere ι).toHomotopyEquiv

/-- The homotopy equivalence `TauCeti.affineQuadricHomotopyEquiv` is Pham's retraction, read
through the two homeomorphisms. -/
private theorem affineQuadricHomotopyEquiv_apply
    (z : affineZeroLocus (affineQuadricEquation ℂ ι)) :
    affineQuadricHomotopyEquiv ι z = phamSkeletonHomeomorphSphere ι
      (phamRetraction _ (fun _ ↦ two_ne_zero) (quadricHomeomorphFermatFiber ι z)) := by
  simp [affineQuadricHomotopyEquiv]

/-- The homotopy equivalence `TauCeti.affineQuadricHomotopyEquiv` sends a point `z` of the affine
quadric to the point `x` of the unit sphere with `x i ^ 2 = max (re (z i ^ 2)) 0 / m`, where
`m = ∑ j, max (re (z j ^ 2)) 0`: it moves each square `z i ^ 2` to its normalised positive real
part. This determines each coordinate of the image only up to sign; on the real sphere the map is
the identity (`TauCeti.affineQuadricHomotopyEquiv_apply_symm_apply`). -/
theorem affineQuadricHomotopyEquiv_apply_sq (z : affineZeroLocus (affineQuadricEquation ℂ ι))
    (i : ι) :
    (affineQuadricHomotopyEquiv ι z : EuclideanSpace ℝ ι) i ^ 2 =
      max (((z : ι → ℂ) i) ^ 2).re 0 / ∑ j, max (((z : ι → ℂ) j) ^ 2).re 0 := by
  set w := phamRetraction _ (fun _ ↦ two_ne_zero) (quadricHomeomorphFermatFiber ι z)
  have hw := congrArg Complex.re
    (phamRetraction_apply_pow _ (fun _ ↦ two_ne_zero) (quadricHomeomorphFermatFiber ι z)
      (Fintype.equivFin ι i))
  have him := im_eq_zero_iff_sq.1 (w.property (Fintype.equivFin ι i))
  rw [sq, Complex.mul_re, him, mul_zero, sub_zero, ← sq, Complex.ofReal_re] at hw
  rw [affineQuadricHomotopyEquiv_apply,
    ← (Fintype.equivFin ι).symm.sum_comp (fun j ↦ max (((z : ι → ℂ) j) ^ 2).re 0)]
  simpa [phamSkeletonHomeomorphSphere, quadricHomeomorphFermatFiber,
    Homeomorph.piCongrLeft_symm_apply] using hw

/-- The homotopy inverse of `TauCeti.affineQuadricHomotopyEquiv` includes the unit sphere of
`ℝ^ι` into the affine quadric as its real points. -/
@[simp]
theorem coe_affineQuadricHomotopyEquiv_symm_apply (x : sphere (0 : EuclideanSpace ℝ ι) 1)
    (i : ι) :
    ((affineQuadricHomotopyEquiv ι).symm x : ι → ℂ) i = ((x : EuclideanSpace ℝ ι) i : ℂ) := by
  simp [affineQuadricHomotopyEquiv, ← Homeomorph.symm_toHomotopyEquiv,
    phamSkeletonHomeomorphSphere, quadricHomeomorphFermatFiber, Homeomorph.piCongrLeft_apply]

/-- The homotopy equivalence `TauCeti.affineQuadricHomotopyEquiv` fixes the real sphere: it is a
retraction of the affine quadric onto the real points included by its homotopy inverse. -/
@[simp]
theorem affineQuadricHomotopyEquiv_apply_symm_apply (x : sphere (0 : EuclideanSpace ℝ ι) 1) :
    affineQuadricHomotopyEquiv ι ((affineQuadricHomotopyEquiv ι).symm x) = x := by
  have h := phamRetraction_coe _ (fun _ ↦ two_ne_zero) ((phamSkeletonHomeomorphSphere ι).symm x)
  simp only [affineQuadricHomotopyEquiv, ← Homeomorph.symm_toHomotopyEquiv,
    ContinuousMap.HomotopyEquiv.symm_trans, ContinuousMap.HomotopyEquiv.trans_apply,
    Homeomorph.coe_toHomotopyEquiv, fermatFiberHomotopyEquivPhamSkeleton_apply,
    fermatFiberHomotopyEquivPhamSkeleton_symm_apply, phamInclusion_apply,
    Homeomorph.apply_symm_apply, h]

/-- **The Betti numbers of the affine quadric.** If `card ι = n + 1`, then over a ring with the
strong rank condition, with coefficients in a free module `M` of finite rank, the affine quadric
`∑ i, z i ^ 2 = 1` in `ℂ^ι` has the homology of the sphere `Sⁿ`: `rank H_q(Q; M)` is `rank M` in
degree `n`, plus `rank M` in degree `0`, and zero in every other degree. -/
theorem finrank_singularHomology_affineZeroLocus_affineQuadricEquation (k : Type u) [Ring k]
    [StrongRankCondition k] (M : ModuleCat.{u} k) [Free k M] [Module.Finite k M] {n : ℕ}
    (hn : Fintype.card ι = n + 1) (q : ℕ) :
    finrank k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj M).obj
      (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ ι)))) =
      (if q = n then finrank k M else 0) + if q = 0 then finrank k M else 0 := by
  rw [((affineQuadricHomotopyEquiv ι).singularHomologyIso M q).toLinearEquiv.finrank_eq,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ M
      (by rw [finrank_euclideanSpace, hn]) q]

/-- **The top homology of the affine quadric.** If `card ι = n + 1` with `n ≥ 1`, then for any
coefficient object `R` of an abelian category, `Hₙ(Q; R) ≅ R` for the affine quadric
`Q = {∑ i, z i ^ 2 = 1}` in `ℂ^ι`; in particular `Hₙ(Q; ℤ) ≅ ℤ`. For `n = 0` the quadric is the
two points `±1` of `ℂ`, whose homology in degree `0` is `R ⊕ R`. -/
theorem nonempty_singularHomology_affineZeroLocus_affineQuadricEquation_iso {C : Type*}
    [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) {n : ℕ}
    (hn : Fintype.card ι = n + 1) (h1 : 1 ≤ n) :
    Nonempty (((singularHomologyFunctor C n).obj R).obj
      (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ ι))) ≅ R) :=
  ⟨(affineQuadricHomotopyEquiv ι).singularHomologySphereIso R
    (by rw [finrank_euclideanSpace, hn]) h1⟩

/-- If `card ι = n + 1`, the rational homology group `Hₙ` of the affine quadric
`∑ i, z i ^ 2 = 1` in `ℂ^ι` is nonzero. -/
private theorem not_isZero_singularHomology_affineZeroLocus_affineQuadricEquation {n : ℕ}
    (hn : Fintype.card ι = n + 1) :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) n).obj
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj
        (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ ι)))) := fun h ↦ by
  have h0 := ModuleCat.finrank_eq_zero_of_isZero h
  rw [finrank_singularHomology_affineZeroLocus_affineQuadricEquation ι _ _ hn] at h0
  simp at h0

/-- **Every CW model of the affine quadric has a top cell.** If `card ι = n + 1` and the affine
quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is homotopy equivalent to a CW complex, then that complex has
a cell of dimension `n`: the homology group `Hₙ` of the quadric does not vanish. -/
theorem nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation {n : ℕ}
    (hn : Fintype.card ι = n + 1) {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (e : affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) :
    Nonempty (cell (univ : Set X) n) :=
  ContinuousMap.HomotopyEquiv.nonempty_cell_of_not_isZero_singularHomology
    (e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv) _ n
    (not_isZero_singularHomology_affineZeroLocus_affineQuadricEquation ι hn)

/-- **The affine quadric has no CW model of dimension less than its complex dimension.** If
`card ι = n + 1` and the affine quadric `∑ i, z i ^ 2 = 1` in `ℂ^ι` is homotopy equivalent to a CW
complex without cells above dimension `d`, then `n ≤ d`. -/
theorem le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation {n : ℕ}
    (hn : Fintype.card ι = n + 1) {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] (e : affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) {d : ℕ}
    (hd : ∀ m, d < m → IsEmpty (cell (univ : Set X) m)) :
    n ≤ d :=
  (e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv).le_of_not_isZero_singularHomology _
    (not_isZero_singularHomology_affineZeroLocus_affineQuadricEquation ι hn) hd

/-- **The Andreotti–Frankel bound for the affine quadric.** The affine quadric
`∑ i, z i ^ 2 = 1` in `ℂ^ι`, a smooth hypersurface of complex dimension `card ι - 1`, is homotopy
equivalent to a finite-dimensional Hausdorff CW complex without cells above dimension
`card ι - 1`. The bound is sharp by
`TauCeti.le_of_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation`. -/
theorem exists_cwComplex_homotopyEquiv_affineZeroLocus_affineQuadricEquation :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
        Nonempty (affineZeroLocus (affineQuadricEquation ℂ ι) ≃ₕ X) ∧
        ∀ m, Fintype.card ι - 1 < m → IsEmpty (cell (univ : Set X) m) := by
  simpa using exists_cwComplex_homotopyEquiv_affineZeroLocus fun _ hz ↦
    mulVec_surjective_jacobiMatrixAt_affineQuadricEquation (by norm_num) hz

/- Check: the conic `z₀² + z₁² = 1` in `ℂ²` has rational Betti numbers `1, 1, 0`, those of the
circle, and the quadric `z² = 1` in `ℂ` is two points. -/
example : (List.range 3).map (fun q ↦ finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ (Fin 2)))))) =
      [1, 1, 0] := by
  simp [List.range_succ, finrank_singularHomology_affineZeroLocus_affineQuadricEquation (Fin 2) ℚ
    (ModuleCat.of ℚ ℚ) (n := 1) rfl]

example : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of (affineZeroLocus (affineQuadricEquation ℂ (Fin 1))))) = 2 := by
  simp [finrank_singularHomology_affineZeroLocus_affineQuadricEquation (Fin 1) ℚ
    (ModuleCat.of ℚ ℚ) (n := 0) rfl]

end TauCeti
