/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Transvection

/-!
# Affine root curves in the lattice functor of `GL_n`

Let `R` be a commutative ring. For `g ∈ GLₙ(R⸨X⸩)`, a root `eᵢ - eⱼ` of `GL_n` and an integer `m`,
the *root curve* `TauCeti.AffineGrassmannian.latticeRootCurve` is the morphism from the affine line
over `R` to the lattice functor which sends a parameter `a ∈ A` to the lattice
`g xᵢⱼ(X^(-m) a) A⟦X⟧ⁿ`, where `xᵢⱼ` is the root subgroup. The affine line is the forgetful functor
`A ↦ A` on commutative `R`-algebras. At `a = 0` the curve passes through `g R⟦X⟧ⁿ`.

Take `g = h diag(X^λ)` with `h ∈ GLₙ(R⟦X⟧)`, so that the point at `a = 0` lies in the Schubert cell
of `λ`. If `m > 0` and `m > λᵢ - λⱼ`, then the curve leaves this cell at once: its value at `a` lies
in the Schubert cell of `λ - m (eᵢ - eⱼ)` exactly when `a` is a unit, and in the cell of `λ` exactly
when `a` is nilpotent. So the inverse image of the new cell is the multiplicative group, which is
open and dense in the affine line.

For `λ` strictly below `μ` in the majorization order there is always such a curve with `m = 1` whose
new cell is still bounded by `μ`. This gives the main theorem: every point `Λ` of the Schubert cell
of `λ` over a field `k` lies on a curve defined over the *same* field `k`, which stays in the
bounded piece `Gr_{≤μ}` and meets a strictly larger cell in the complement of the origin. No
assumption on `k` is needed; in particular `k` may be finite, and then no extension of the residue
field is made.

## Main definitions

* `TauCeti.AffineGrassmannian.latticeRootCurve g hij m`: the curve `a ↦ g xᵢⱼ(X^(-m) a) A⟦X⟧ⁿ`.

## Main results

* `TauCeti.AffineGrassmannian.latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_robinHood_iff`
  and `TauCeti.AffineGrassmannian.latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_iff`: the
  inverse images of the two cells that the curve meets.
* `TauCeti.AffineGrassmannian.latticeRootCurve_app_mem_schubertLatticeSubfunctor`: the curve stays
  in the bounded pieces that contain the new cell.
* `TauCeti.AffineGrassmannian.exists_curve_of_mem_schubertCellLatticeSubfunctor`: a rational point
  of a cell of `Gr_{≤μ}` other than the largest one lies on a curve over the same field that enters
  a strictly larger cell.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, Proposition 5.2.3 and Lemma 5.2.5. Their result covers more general groups; this file
  follows the argument in the case of the split group `GL_n`.
-/

public section

open CategoryTheory Matrix TauCeti.ProjectiveLattice
open TauCeti.LaurentSeries (unitX)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {i j : Fin n}

/-- Base change of the values of the root curve `TauCeti.AffineGrassmannian.latticeRootCurve`. -/
private theorem latticeMap_mul_transvectionUnit_smul_standard (g : GL (Fin n) R⸨X⸩) (hij : i ≠ j)
    (m : ℤ) {A B : CommAlgCat.{u} R} (f : A ⟶ B) (a : A) :
    latticeMap n f ((GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g *
        transvectionUnit hij (HahnSeries.single (-m) a)) • standard A⟦X⟧ A⸨X⸩ (Fin n)) =
      (GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R B)) g *
        transvectionUnit hij (HahnSeries.single (-m) (f.hom a))) •
          standard B⟦X⟧ B⸨X⸩ (Fin n) := by
  simp

/-- **The root curve** through the lattice `g R⟦X⟧ⁿ` in the direction of the root `eᵢ - eⱼ`: the
morphism from the affine line over `R` to the lattice functor of `GL_n` which sends `a ∈ A` to the
lattice `g xᵢⱼ(X^(-m) a) A⟦X⟧ⁿ`, for the transvection `xᵢⱼ(c) = 1 + c Eᵢⱼ`. -/
noncomputable def latticeRootCurve (g : GL (Fin n) R⸨X⸩) (hij : i ≠ j) (m : ℤ) :
    forget (CommAlgCat.{u} R) ⟶ latticeFunctor R n where
  app A := ↾fun a ↦ (GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g *
    transvectionUnit hij (HahnSeries.single (-m) a)) • standard A⟦X⟧ A⸨X⸩ (Fin n)
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (latticeMap_mul_transvectionUnit_smul_standard g hij m f a).symm

/-- The value of the root curve at `a` is the translate of the standard lattice by
`g xᵢⱼ(X^(-m) a)`. -/
@[simp]
theorem latticeRootCurve_app_apply (g : GL (Fin n) R⸨X⸩) (hij : i ≠ j) (m : ℤ)
    (A : CommAlgCat.{u} R) (a : A) :
    dsimp% (latticeRootCurve g hij m).app A a =
      (GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g *
        transvectionUnit hij (HahnSeries.single (-m) a)) • standard A⟦X⟧ A⸨X⸩ (Fin n) :=
  (rfl)

/-- The root curve passes through the image of `g R⟦X⟧ⁿ` at the parameter `0`. -/
theorem latticeRootCurve_app_zero (g : GL (Fin n) R⸨X⸩) (hij : i ≠ j) (m : ℤ)
    (A : CommAlgCat.{u} R) : (latticeRootCurve g hij m).app A (0 : A) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g •
        standard A⟦X⟧ A⸨X⸩ (Fin n) := by
  rw [latticeRootCurve_app_apply, map_zero, transvectionUnit_zero, mul_one]

/-- The value at `a` of the root curve through `diag(X^λ) R⟦X⟧ⁿ` is the translate of
`diag(X^λ) A⟦X⟧ⁿ` by `xᵢⱼ(X^(λᵢ - λⱼ - m) a)`. -/
theorem latticeRootCurve_diagonal_app (lam : Fin n → ℤ) (hij : i ≠ j) (m : ℤ)
    (A : CommAlgCat.{u} R) (a : A) :
    (latticeRootCurve (GeneralLinearGroup.diagonal fun l ↦ (unitX : R⸨X⸩ˣ) ^ lam l) hij m).app A a =
      transvectionUnit hij (HahnSeries.single (lam i - lam j - m) a) •
        diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧)) := by
  rw [latticeRootCurve_app_apply, map_diagGL, ← diagGL_smul_standard, smul_smul,
    transvectionUnit_mul_diagGL]
  simp only [map_zpow, LaurentSeries.map_mapRingHom_unitX,
    LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX, ← _root_.zpow_neg,
    LaurentSeries.val_unitX_zpow, HahnSeries.single_mul_single, one_mul, mul_one]
  rw [show -lam i + (lam i - lam j - m) + lam j = -m by ring]

/-- The base change of the value of the root curve at `a` along `f` is its value at `f a`. -/
theorem latticeMap_latticeRootCurve_app (g : GL (Fin n) R⸨X⸩) (hij : i ≠ j) (m : ℤ)
    {A B : CommAlgCat.{u} R} (f : A ⟶ B) (a : A) :
    latticeMap n f ((latticeRootCurve g hij m).app A a) =
      (latticeRootCurve g hij m).app B (f.hom a) := by
  rw [latticeRootCurve_app_apply, latticeRootCurve_app_apply,
    latticeMap_mul_transvectionUnit_smul_standard]

section Diagonal

variable {lam μ : Fin n → ℤ} {A : CommAlgCat.{u} R}

open scoped Classical in
/-- The relative position to the standard lattice of the values over a field of the root curve
through `g diag(X^λ) R⟦X⟧ⁿ`: it is `λ` at the origin and `λ - m (eᵢ - eⱼ)` elsewhere. -/
private theorem hasRelativePosition_latticeRootCurve_app (g : GL (Fin n) R⟦X⟧) (hij : i ≠ j)
    {m : ℕ} (hm : lam i - lam j ≤ m) {K : Type u} [Field K] [Algebra R K] (c : K) :
    HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧))
      (if c = 0 then lam else robinHood lam i j m) (standard K⟦X⟧ K⸨X⸩ (Fin n))
      ((latticeRootCurve (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g *
        GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij m).app (.of R K) c) := by
  rw [latticeRootCurve_app_apply, map_mul, LaurentSeries.map_mapRingHom_map_algebraMap,
    mul_assoc, mul_smul, hasRelativePosition_standard_map_smul_iff, map_diagGL]
  simp only [map_zpow, LaurentSeries.map_mapRingHom_unitX]
  split_ifs with hc
  · rw [hc, map_zero, transvectionUnit_zero, mul_one,
      ← LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX, diagGL_smul_standard]
    exact hasRelativePosition_standard_diagonal _ _
  · have hπ : algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X = (unitX : K⸨X⸩ˣ) := by simp
    have hC : ((unitX ^ (-m : ℤ) : K⸨X⸩ˣ) : K⸨X⸩) * algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.C c) =
        HahnSeries.single (-m : ℤ) c := by
      simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    have hr : robinHood lam i j (m : ℤ) = lam - m • (Pi.single i 1 - Pi.single j 1) := by
      ext l
      simp only [robinHood_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    -- Write the standard lattice as its translate by `1` to apply the double coset form.
    suffices HasRelativePosition _ _ ((1 : GL (Fin n) K⸨X⸩) • standard K⟦X⟧ K⸨X⸩ (Fin n)) _ by
      simpa only [one_smul] using this
    rw [hasRelativePosition_smul_standard_iff, inv_one, one_mul, hr, ← hC]
    simp only [LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX]
    exact diagGL_zpow_mul_transvectionUnit_mem_doubleCoset_sub hπ hij hm
      (Units.map (PowerSeries.C : K →+* K⟦X⟧).toMonoidHom (Units.mk0 c hc))

open scoped Classical in
/-- The value at `a` of the root curve through `g diag(X^λ) R⟦X⟧ⁿ` lies in the Schubert cell of `ν`
exactly when, for every map `f` from `A` to a field, `ν` is a permutation of `λ` if `f a = 0`, and
of `λ - m (eᵢ - eⱼ)` if `f a ≠ 0`. -/
private theorem latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_iff_forall
    (g : GL (Fin n) R⟦X⟧) (hij : i ≠ j) {m : ℕ} (hm : lam i - lam j ≤ m) {ν : Fin n → ℤ} {a : A} :
    (latticeRootCurve (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g *
      GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij m).app A a ∈
        (schubertCellLatticeSubfunctor R n ν).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K), ∃ σ : Equiv.Perm (Fin n),
        (if f.hom a = 0 then lam else robinHood lam i j m) = ν ∘ σ :=
  mem_schubertCellLatticeSubfunctor.trans <| forall₄_congr fun _ _ _ f ↦ by
    rw [latticeMap_latticeRootCurve_app]
    exact (hasRelativePosition_latticeRootCurve_app g hij hm
      (f.hom a)).hasRelativePosition_iff_exists_perm PowerSeries.irreducible_X.not_isUnit

/-- **The root curve stays in a bounded piece.** If `λᵢ - λⱼ ≤ m` and `λ - m (eᵢ - eⱼ)` is majorized
by `μ`, then all values of the root curve through `g diag(X^λ) R⟦X⟧ⁿ` lie in `Gr_{≤μ}`. -/
theorem latticeRootCurve_app_mem_schubertLatticeSubfunctor (g : GL (Fin n) R⟦X⟧) (hij : i ≠ j)
    {m : ℕ} (hm : lam i - lam j ≤ m) (hμ : Majorizes (robinHood lam i j m) μ) (a : A) :
    (latticeRootCurve (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g *
      GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij m).app A a ∈
        (schubertLatticeSubfunctor R n μ).obj A := by
  refine mem_schubertLatticeSubfunctor.mpr fun K _ _ f ↦ ?_
  rw [latticeMap_latticeRootCurve_app]
  refine (hasRelativePosition_latticeRootCurve_app g hij hm (f.hom a)).hasRelativePositionLE.mono ?_
  split_ifs
  · exact (majorizes_robinHood_right (Int.natCast_nonneg m) hm).trans hμ
  · exact hμ

/-- **The root curve enters the new cell away from the origin.** For `m > 0` and `m > λᵢ - λⱼ`, the
value at `a` of the root curve through `g diag(X^λ) R⟦X⟧ⁿ` lies in the Schubert cell of
`λ - m (eᵢ - eⱼ)` exactly when `a` is a unit. -/
theorem latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_robinHood_iff
    (g : GL (Fin n) R⟦X⟧) (hij : i ≠ j) {m : ℕ} (hm : 0 < m) (hlt : lam i - lam j < m) {a : A} :
    (latticeRootCurve (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g *
      GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij m).app A a ∈
        (schubertCellLatticeSubfunctor R n (robinHood lam i j m)).obj A ↔ IsUnit a := by
  rw [latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_iff_forall g hij hlt.le]
  refine ⟨fun h ↦ ?_, fun ha K _ _ f ↦ ⟨1, by simp [(ha.map f.hom).ne_zero]⟩⟩
  by_contra ha
  -- The parameter vanishes in the residue field of a maximal ideal.
  obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits ha
  let := Ideal.Quotient.field M
  have hσ := h (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R M))
  rw [ite_eq_left (by simpa [Ideal.Quotient.eq_zero_iff_mem] using haM)] at hσ
  exact not_majorizes_robinHood_left hij (Nat.cast_pos.mpr hm) hlt
    (majorizes_both_iff_exists_perm.mpr hσ).2

/-- **The root curve leaves the old cell at the origin.** For `m > 0` and `m > λᵢ - λⱼ`, the value
at `a` of the root curve through `g diag(X^λ) R⟦X⟧ⁿ` lies in the Schubert cell of `λ` exactly when
`a` is nilpotent. -/
theorem latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_iff
    (g : GL (Fin n) R⟦X⟧) (hij : i ≠ j) {m : ℕ} (hm : 0 < m) (hlt : lam i - lam j < m) {a : A} :
    (latticeRootCurve (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g *
      GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij m).app A a ∈
        (schubertCellLatticeSubfunctor R n lam).obj A ↔ IsNilpotent a := by
  rw [latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_iff_forall g hij hlt.le]
  refine ⟨fun h ↦ nilpotent_iff_mem_prime.mpr fun P hP ↦ ?_,
    fun ha K _ _ f ↦ ⟨1, by simp [(ha.map f.hom).eq_zero]⟩⟩
  by_contra ha
  -- The parameter is nonzero in the residue field of `P`.
  have hσ := h (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A P.ResidueField))
  rw [ite_eq_right (by simpa using ha)] at hσ
  exact not_majorizes_robinHood_left hij (Nat.cast_pos.mpr hm) hlt
    (majorizes_both_iff_exists_perm.mpr hσ).1

end Diagonal

/-- **Curves over the same field into a larger Schubert cell.** Let `k` be a field, let `λ` be
strictly majorized by `μ`, and let `Λ` be a `k`-point of the Schubert cell of `λ`. Then there are a
vector `ν` that strictly majorizes `λ` and is majorized by `μ`, and a morphism `f` over `k` from the
affine line to the lattice functor such that `f 0 = Λ`, all values of `f` lie in `Gr_{≤μ}`, and
`f a` lies in the Schubert cell of `ν` exactly when `a` is a unit. So the inverse image of this cell
is the complement of the origin. -/
theorem exists_curve_of_mem_schubertCellLatticeSubfunctor {k : Type u} [Field k]
    {lam μ : Fin n → ℤ} (hle : Majorizes lam μ) (hlt : ¬ Majorizes μ lam)
    {Λ : (latticeFunctor k n).obj (.of k k)}
    (hΛ : Λ ∈ (schubertCellLatticeSubfunctor k n lam).obj (.of k k)) :
    ∃ (ν : Fin n → ℤ) (f : forget (CommAlgCat.{u} k) ⟶ latticeFunctor k n),
      Majorizes lam ν ∧ ¬ Majorizes ν lam ∧ Majorizes ν μ ∧
      f.app (.of k k) (0 : k) = Λ ∧
      (∀ (A : CommAlgCat.{u} k) (a : A), f.app A a ∈ (schubertLatticeSubfunctor k n μ).obj A) ∧
      ∀ (A : CommAlgCat.{u} k) (a : A),
        f.app A a ∈ (schubertCellLatticeSubfunctor k n ν).obj A ↔ IsUnit a := by
  obtain ⟨i, j, hij, hlam, hμ⟩ := hle.exists_majorizes_robinHood_one hlt
  obtain ⟨g, rfl⟩ := mem_schubertCellLatticeSubfunctor_iff_exists_smul_diagonal.mp hΛ
  have hm : lam i - lam j < (1 : ℕ) := by push_cast; omega
  refine ⟨robinHood lam i j 1, latticeRootCurve (GeneralLinearGroup.map (algebraMap k⟦X⟧ k⸨X⸩) g *
    GeneralLinearGroup.diagonal fun l ↦ unitX ^ lam l) hij (1 : ℕ),
    majorizes_robinHood_right zero_le_one hm.le,
    not_majorizes_robinHood_left hij zero_lt_one hm, hμ, ?_, fun A a ↦ ?_, fun A a ↦ ?_⟩
  · rw [latticeRootCurve_app_zero, ← diagGL_smul_standard, smul_smul]
    simp
  · exact latticeRootCurve_app_mem_schubertLatticeSubfunctor g hij hm.le hμ a
  · exact latticeRootCurve_app_mem_schubertCellLatticeSubfunctor_robinHood_iff g hij one_pos hm

end TauCeti.AffineGrassmannian
