/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Exterior
public import TauCeti.Geometry.Manifold.Complex.CWModel
public import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicTorus
public import TauCeti.Topology.Homotopy.Punctured.StarConvex
import TauCeti.AlgebraicTopology.Cellular.Dimension
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Homeomorph.ULift
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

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

* `TauCeti.algebraicTorusHomotopyEquiv`: the zero locus over `ℂ` is homotopy equivalent to the
  torus `ι → S¹`, through the homeomorphism `TauCeti.algebraicTorusHomeomorph` with `(ℂˣ)^ι`.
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

section Complex

variable (ι : Type u)

/-- **The torus model of `(ℂ*)ⁿ`.** The zero locus of `xᵢ yᵢ - 1` in `ℂ^(ι ⊕ ι)` is homotopy
equivalent to the torus `ι → S¹`, by radial projection `xᵢ ↦ xᵢ / ‖xᵢ‖` of each coordinate `xᵢ`
onto the unit circle. -/
def algebraicTorusHomotopyEquiv :
    affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ (ι → ULift.{u} Circle) :=
  (algebraicTorusHomeomorph ℂ ι).toHomotopyEquiv.trans <|
    (ContinuousMap.HomotopyEquiv.piCongrRight fun _ ↦
      -- Recast the nonzero elements `{g // g ≠ 0}` as the complement `{0}ᶜ` explicitly, so that
      -- the composite is type-correct without unfolding `Set` membership.
      (unitsHomeomorphNeZero.trans <|
        (Homeomorph.refl ℂ).subtype fun _ ↦ by simp).toHomotopyEquiv.trans
          (complSingletonHomotopyEquivSphere 0)).trans
      (Homeomorph.piCongrRight fun _ ↦
        Circle.homeomorphSphere.symm.trans Homeomorph.ulift.symm).toHomotopyEquiv

/-- The homotopy equivalence `TauCeti.algebraicTorusHomotopyEquiv` projects each coordinate `xᵢ`
radially onto the unit circle. -/
@[simp]
theorem coe_algebraicTorusHomotopyEquiv_apply
    (z : affineZeroLocus (algebraicTorusEquations ℂ ι)) (i : ι) :
    ((algebraicTorusHomotopyEquiv ι z i).down : ℂ) =
      ‖(z : ι ⊕ ι → ℂ) (Sum.inl i)‖⁻¹ • (z : ι ⊕ ι → ℂ) (Sum.inl i) := by
  simp [algebraicTorusHomotopyEquiv]

/-- The homotopy inverse of `TauCeti.algebraicTorusHomotopyEquiv` includes the torus `ι → S¹`
into `(ℂ*)^ι`; its `xᵢ`-coordinate is the `i`-th point of the torus. -/
@[simp]
theorem coe_algebraicTorusHomotopyEquiv_symm_apply_inl (w : ι → ULift.{u} Circle) (i : ι) :
    ((algebraicTorusHomotopyEquiv ι).symm w : ι ⊕ ι → ℂ) (Sum.inl i) = ((w i).down : ℂ) := by
  simp [algebraicTorusHomotopyEquiv, ← Homeomorph.symm_toHomotopyEquiv]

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

/-- The rational homology group `H_{card ι}` of `(ℂ*)^ι` is nonzero. -/
private theorem not_isZero_singularHomology_affineZeroLocus_algebraicTorusEquations
    [Fintype ι] :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℚ)) (Fintype.card ι)).obj
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ))).obj
        (TopCat.of (affineZeroLocus (algebraicTorusEquations ℂ ι)))) := fun h ↦ by
  simpa [Nat.card_eq_fintype_card] using ModuleCat.finrank_eq_zero_of_isZero h

/-- **Every CW model of `(ℂ*)ⁿ` has an `n`-cell.** If the zero locus of `xᵢ yᵢ - 1` is homotopy
equivalent to a CW complex, then that complex has a cell of dimension `card ι`: the top homology
group `H_{card ι}` of the torus does not vanish. -/
theorem nonempty_cell_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations
    [Fintype ι] {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (e : affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ X) :
    Nonempty (cell (univ : Set X) (Fintype.card ι)) :=
  ContinuousMap.HomotopyEquiv.nonempty_cell_of_not_isZero_singularHomology
    (e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv) _ _
    (not_isZero_singularHomology_affineZeroLocus_algebraicTorusEquations ι)

/-- **`(ℂ*)ⁿ` has no CW model of dimension less than `n`.** If the zero locus of `xᵢ yᵢ - 1` is
homotopy equivalent to a CW complex without cells above dimension `d`, then `card ι ≤ d`. -/
theorem card_le_of_cwComplex_homotopyEquiv_affineZeroLocus_algebraicTorusEquations [Fintype ι]
    {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    (e : affineZeroLocus (algebraicTorusEquations ℂ ι) ≃ₕ X) {d : ℕ}
    (hd : ∀ m, d < m → IsEmpty (cell (univ : Set X) m)) :
    Fintype.card ι ≤ d :=
  (e.trans (Homeomorph.Set.univ X).symm.toHomotopyEquiv).le_of_not_isZero_singularHomology _
    (not_isZero_singularHomology_affineZeroLocus_algebraicTorusEquations ι) hd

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
