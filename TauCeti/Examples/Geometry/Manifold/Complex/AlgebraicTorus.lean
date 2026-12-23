/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior
public import TauCeti.Geometry.Manifold.Complex.CWModel
public import TauCeti.RingTheory.MvPolynomial.AlgebraicTorus
public import TauCeti.Topology.Homotopy.Punctured.StarConvex
import TauCeti.AlgebraicTopology.Cellular.Dimension

/-!
# The algebraic torus `(ℂ*)ⁿ` and its torus model

The algebraic torus `(ℂ*)ⁿ` is the smooth affine complete intersection
`{(x, y) ∈ ℂⁿ × ℂⁿ | xᵢ yᵢ = 1 for all i}` of complex dimension `2n - n = n`, cut out by the
equations `TauCeti.algebraicTorusEquations`. By the Andreotti–Frankel theorem it is homotopy
equivalent to a CW complex without cells above dimension `n`. This file shows that the bound is
attained, by computing the homotopy type: radial projection of each coordinate `xᵢ` onto the unit
circle is a homotopy equivalence of `(ℂ*)ⁿ` with the real torus `Tⁿ = (S¹)ⁿ`
(`TauCeti.algebraicTorusHomotopyEquiv`). Hence its singular homology is that of `Tⁿ`: over a
nontrivial commutative ring, with coefficients in a free module `M` of finite rank, it is free, of
rank `(n choose q) · rank M` in degree `q`
(`TauCeti.finrank_singularHomology_affineZeroLocus_algebraicTorusEquations`). Over any commutative
ring, with such coefficients, it is isomorphic to `M` in the top degree `n`
(`TauCeti.nonempty_singularHomology_affineZeroLocus_algebraicTorusEquations_linearEquiv`); in
particular `Hₙ((ℂ*)ⁿ; ℤ)` is `ℤ`
(`TauCeti.nonempty_singularHomology_affineZeroLocus_algebraicTorusEquations_linearEquiv_int`).
So every CW model of `(ℂ*)ⁿ` has an `n`-cell
(`TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`),
none has all its cells in dimensions less than `n`
(`TauCeti.card_le_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`), and the
dimension bound of the Andreotti–Frankel theorem
(`TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`) is sharp.

For `n = 1` this is the affine hyperbola `x y = 1`, homotopy equivalent to the circle, and for
`n = 0` it is a point.

## Main declarations

* `TauCeti.algebraicTorusHomeomorph`: over a topological commutative ring `R`, the zero locus of
  `xᵢ yᵢ - 1` is homeomorphic to `(Rˣ)^ι`.
* `TauCeti.algebraicTorusHomotopyEquiv`: the zero locus over `ℂ` is homotopy equivalent to the
  torus `ι → S¹`.
* `TauCeti.finrank_singularHomology_affineZeroLocus_algebraicTorusEquations`: its Betti numbers are
  binomial coefficients.
* `TauCeti.nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`:
  every CW model has a cell of dimension `card ι`.
* `TauCeti.exists_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`: it has a CW
  model with no cells above dimension `card ι`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7.
* A. Andreotti and T. Frankel, *The Lefschetz theorem on hyperplane sections*, Annals of
  Mathematics (2) 69 (1959), 713–717.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Function Limits Metric Module MvPolynomial Set Topology
open Topology.RelCWComplex
open scoped ContinuousMap

universe u

namespace TauCeti

section Units

variable (R : Type*) [CommRing R] [TopologicalSpace R] (ι : Type*)

/-- Over a topological commutative ring `R`, the zero locus of `xᵢ yᵢ - 1` in `R^(ι ⊕ ι)` is
homeomorphic to the algebraic torus `(Rˣ)^ι`, by sending a point to the units `xᵢ` with inverses
`yᵢ`. -/
def algebraicTorusHomeomorph :
    affineZeroLocus (algebraicTorusEquations R ι) ≃ₜ (ι → Rˣ) where
  toFun z i := ⟨(z : ι ⊕ ι → R) (Sum.inl i), (z : ι ⊕ ι → R) (Sum.inr i),
    mem_affineZeroLocus_algebraicTorusEquations.1 z.property i,
    (mul_comm _ _).trans (mem_affineZeroLocus_algebraicTorusEquations.1 z.property i)⟩
  invFun w := ⟨Sum.elim (fun i ↦ (w i : R)) fun i ↦ ↑(w i)⁻¹,
    mem_affineZeroLocus_algebraicTorusEquations.2 fun i ↦ (w i).mul_inv⟩
  left_inv z := by ext (i | i) <;> rfl
  right_inv w := rfl
  continuous_toFun := continuous_pi fun i ↦ Units.continuous_iff.2
    ⟨(continuous_apply (Sum.inl i)).comp continuous_subtypeVal,
      (continuous_apply (Sum.inr i)).comp continuous_subtypeVal⟩
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    rcases j with i | i
    · exact Units.continuous_val.comp (continuous_apply i)
    · exact Units.continuous_coe_inv.comp (continuous_apply i)

@[simp]
theorem coe_algebraicTorusHomeomorph_apply (z : affineZeroLocus (algebraicTorusEquations R ι))
    (i : ι) : (algebraicTorusHomeomorph R ι z i : R) = (z : ι ⊕ ι → R) (Sum.inl i) :=
  (rfl)

@[simp]
theorem coe_inv_algebraicTorusHomeomorph_apply
    (z : affineZeroLocus (algebraicTorusEquations R ι)) (i : ι) :
    (↑(algebraicTorusHomeomorph R ι z i)⁻¹ : R) = (z : ι ⊕ ι → R) (Sum.inr i) :=
  (rfl)

@[simp]
theorem coe_algebraicTorusHomeomorph_symm_apply_inl (w : ι → Rˣ) (i : ι) :
    ((algebraicTorusHomeomorph R ι).symm w : ι ⊕ ι → R) (Sum.inl i) = w i :=
  (rfl)

@[simp]
theorem coe_algebraicTorusHomeomorph_symm_apply_inr (w : ι → Rˣ) (i : ι) :
    ((algebraicTorusHomeomorph R ι).symm w : ι ⊕ ι → R) (Sum.inr i) = ↑(w i)⁻¹ :=
  (rfl)

end Units

section Complex

variable (ι : Type u)

/-- **The torus model of `(ℂ*)ⁿ`.** The zero locus of `xᵢ yᵢ - 1` in `ℂ^(ι ⊕ ι)` is homotopy
equivalent to the torus `ι → S¹`, by radial projection `xᵢ ↦ xᵢ / ‖xᵢ‖` of each coordinate `xᵢ`
onto the unit circle. -/
def algebraicTorusHomotopyEquiv :
    affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ (ι → ULift.{u} Circle) :=
  (algebraicTorusHomeomorph ℂ ι).toHomotopyEquiv.trans <|
    (ContinuousMap.HomotopyEquiv.piCongrRight fun _ ↦
      unitsHomeomorphNeZero.toHomotopyEquiv.trans (complSingletonHomotopyEquivSphere 0)).trans
      (Homeomorph.piCongrRight fun _ ↦
        Circle.homeomorphSphere.symm.trans Homeomorph.ulift.symm).toHomotopyEquiv

/-- The homotopy equivalence `TauCeti.algebraicTorusHomotopyEquiv` projects each coordinate `xᵢ`
radially onto the unit circle. -/
@[simp]
theorem coe_algebraicTorusHomotopyEquiv_apply
    (z : affineZeroLocus (algebraicTorusEquations ℂ ι)) (i : ι) :
    ((algebraicTorusHomotopyEquiv ι z i).down : ℂ) =
      ‖(z : ι ⊕ ι → ℂ) (Sum.inl i)‖⁻¹ • (z : ι ⊕ ι → ℂ) (Sum.inl i) := by
  -- The product homotopy equivalence acts coordinatewise; it has no evaluation lemma.
  have h : algebraicTorusHomotopyEquiv ι z i = ULift.up (Circle.homeomorphSphere.symm
      (complSingletonHomotopyEquivSphere (0 : ℂ)
        ⟨(z : ι ⊕ ι → ℂ) (Sum.inl i), (algebraicTorusHomeomorph ℂ ι z i).ne_zero⟩)) :=
    rfl
  simp [h]

/-- The homotopy inverse of `TauCeti.algebraicTorusHomotopyEquiv` includes the torus `ι → S¹`
into `(ℂ*)^ι`; its `xᵢ`-coordinate is the `i`-th point of the torus. -/
@[simp]
theorem coe_algebraicTorusHomotopyEquiv_symm_apply_inl (w : ι → ULift.{u} Circle) (i : ι) :
    ((algebraicTorusHomotopyEquiv ι).symm w : ι ⊕ ι → ℂ) (Sum.inl i) = ((w i).down : ℂ) := by
  -- The product homotopy equivalence acts coordinatewise; it has no evaluation lemma.
  have h : ((algebraicTorusHomotopyEquiv ι).symm w : ι ⊕ ι → ℂ) (Sum.inl i) =
      ((complSingletonHomotopyEquivSphere (0 : ℂ)).symm (Circle.homeomorphSphere (w i).down) :
        ℂ) :=
    congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply _)
  simp [h]

/-- The homotopy inverse of `TauCeti.algebraicTorusHomotopyEquiv` includes the torus `ι → S¹`
into `(ℂ*)^ι`; its `yᵢ`-coordinate is the inverse of the `i`-th point of the torus. -/
@[simp]
theorem coe_algebraicTorusHomotopyEquiv_symm_apply_inr (w : ι → ULift.{u} Circle) (i : ι) :
    ((algebraicTorusHomotopyEquiv ι).symm w : ι ⊕ ι → ℂ) (Sum.inr i) = ((w i).down : ℂ)⁻¹ := by
  rw [← coe_algebraicTorusHomotopyEquiv_symm_apply_inl]
  exact eq_inv_of_mul_eq_one_right (mem_affineZeroLocus_algebraicTorusEquations.1
    ((algebraicTorusHomotopyEquiv ι).symm w).property i)

variable (k : Type u) [CommRing k] (M : ModuleCat.{u} k)

/-- The singular homology of `(ℂ*)ⁿ` with coefficients in a free module is free. -/
instance free_singularHomology_affineZeroLocus_algebraicTorusEquations [Finite ι] [Free k M]
    (q : ℕ) :
    Free k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj M).obj
      (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) :=
  .of_equiv ((algebraicTorusHomotopyEquiv ι).singularHomologyIso M q).symm.toLinearEquiv

/-- The singular homology of `(ℂ*)ⁿ` with coefficients in a free module of finite rank has finite
rank. -/
instance finite_singularHomology_affineZeroLocus_algebraicTorusEquations [Finite ι] [Free k M]
    [Module.Finite k M] (q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj M).obj
      (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) :=
  .equiv ((algebraicTorusHomotopyEquiv ι).singularHomologyIso M q).symm.toLinearEquiv

/-- **The Betti numbers of `(ℂ*)ⁿ`.** Over a nontrivial commutative ring, with coefficients in a
free module `M` of finite rank, `rank H_q((ℂ*)^ι; M) = (card ι choose q) · rank M`. -/
@[simp]
theorem finrank_singularHomology_affineZeroLocus_algebraicTorusEquations [Finite ι] [Nontrivial k]
    [Free k M] [Module.Finite k M] (q : ℕ) :
    finrank k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj M).obj
      (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) =
      (Nat.card ι).choose q * finrank k M := by
  rw [((algebraicTorusHomotopyEquiv ι).singularHomologyIso M q).toLinearEquiv.finrank_eq,
    finrank_singularHomology_pi_circle]

/-- **The top homology of `(ℂ*)ⁿ`.** For a finite type `ι` and a free coefficient module `M` of
finite rank, the singular homology of `(ℂ*)^ι` with coefficients in `M` in degree `card ι` is
isomorphic to `M`. -/
theorem nonempty_singularHomology_affineZeroLocus_algebraicTorusEquations_linearEquiv [Finite ι]
    [Free k M] [Module.Finite k M] :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{u} k) (Nat.card ι)).obj M).obj
      (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) ≃ₗ[k] M) := by
  -- Over the zero ring every module is trivial; otherwise both sides have rank `rank M`.
  cases subsingleton_or_nontrivial k
  · have := Module.subsingleton k M
    have := Module.subsingleton k (((singularHomologyFunctor (ModuleCat.{u} k) (Nat.card ι)).obj
      M).obj (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι))))
    exact ⟨.ofSubsingleton _ _⟩
  · exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)

/-- **The top homology of `(ℂ*)ⁿ` is `ℤ`.** For a finite type `ι`, the integral singular homology
of `(ℂ*)^ι` in degree `card ι` is free of rank one. -/
theorem nonempty_singularHomology_affineZeroLocus_algebraicTorusEquations_linearEquiv_int
    (ι : Type) [Fintype ι] :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (Fintype.card ι)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) ≃ₗ[ℤ]
        ℤ) := by
  have h := nonempty_singularHomology_affineZeroLocus_algebraicTorusEquations_linearEquiv ι ℤ
    (ModuleCat.of ℤ ℤ)
  rwa [Nat.card_eq_fintype_card] at h

/-- **Every CW model of `(ℂ*)ⁿ` has an `n`-cell.** If the zero locus of `xᵢ yᵢ - 1` is homotopy
equivalent to a CW complex, then that complex has a cell of dimension `card ι`: the top homology
group `H_{card ι}` of the torus does not vanish. -/
theorem nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations
    [Fintype ι] {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (e : affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ X) :
    Nonempty (cell (univ : Set X) (Fintype.card ι)) := by
  -- As in `TauCeti.not_exists_cwComplex_homotopyEquiv_isEmpty_cell_gt_compl_zero_fin_two`, a
  -- missing cell in the top degree would kill the nonzero top homology.
  by_contra! h
  let K := ULift.{u} ℚ
  have h0 := ModuleCat.finrank_eq_zero_of_isZero
    ((e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv).isZero_singularHomology_of_isEmpty_cell
      (ModuleCat.of K K) (Fintype.card ι))
  simp [Nat.card_eq_fintype_card] at h0

/-- **`(ℂ*)ⁿ` has no CW model of dimension less than `n`.** If the zero locus of `xᵢ yᵢ - 1` is
homotopy equivalent to a CW complex without cells above dimension `d`, then `card ι ≤ d`. -/
theorem card_le_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations [Fintype ι]
    {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (e : affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ X) {d : ℕ}
    (hd : ∀ m, d < m → IsEmpty (cell (univ : Set X) m)) :
    Fintype.card ι ≤ d := by
  by_contra! hlt
  obtain ⟨c⟩ :=
    nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations ι e
  exact (hd _ hlt).false c

/-- **The Andreotti–Frankel bound for `(ℂ*)ⁿ`.** The zero locus of `xᵢ yᵢ - 1` in `ℂ^(ι ⊕ ι)`,
of complex dimension `card ι`, is homotopy equivalent to a finite-dimensional Hausdorff CW complex
without cells above dimension `card ι`. The bound is sharp by
`TauCeti.card_le_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations`. -/
theorem exists_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations [Fintype ι] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      RelCWComplex.FiniteDimensional (univ : Set X) ∧
        Nonempty (affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ X) ∧
        ∀ m, Fintype.card ι < m → IsEmpty (cell (univ : Set X) m) := by
  obtain ⟨X, _, _, _, hfin, he, hcell⟩ := exists_cwComplex_homotopyEquiv_affineZeroLocus
    fun _ hz ↦ mulVec_surjective_jacobiMatrixAt_algebraicTorusEquations (ι := ι) hz
  refine ⟨X, inferInstance, inferInstance, inferInstance, hfin, he, fun m hm ↦ hcell m ?_⟩
  rwa [Fintype.card_sum, Nat.add_sub_cancel]

/- Check: `(ℂ*)²` has rational Betti numbers `1, 2, 1, 0`, those of the real torus `T²`. -/
example : (List.range 4).map (fun q ↦ finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ (Fin 2)))))) =
      [1, 2, 1, 0] := by
  simp [List.range_succ]

end Complex

end TauCeti
