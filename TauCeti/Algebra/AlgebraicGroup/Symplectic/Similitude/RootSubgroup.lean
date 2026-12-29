/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Surjective

/-!
# The root subgroups of `GSp₂ₘ`

The root subgroups of `GSp₂ₘ` are those of `Sp₂ₘ`, embedded as the kernel of the multiplier: the
root subgroup of `α` sends `a` to the similitude `(x_α(a), 1)`. They are closed subgroups over every
commutative ring, and the diagonal torus of `GSp₂ₘ` acts on them through the roots of `GSp₂ₘ`:

```text
t x_α(a) t⁻¹ = x_α(α(t) a).
```

The roots are the differences `letterWeight a - letterWeight b` of the weights of the entry `(a, b)`
at which `x_α` has its parameter. In the coordinates `e_t, e₁, …, eₘ` of the weight lattice they are
`±(2eᵢ - e_t)`, `eᵢ - eⱼ` and `±(eᵢ + eⱼ - e_t)`, and they agree with the roots of
`TauCeti.gspRootDatum` (`TauCeti.SymplecticSimilitude.toGspCharacterLattice_rootWeight`). On the
torus of `Sp₂ₘ`, where `e_t` is trivial, they restrict to the roots of `Sp₂ₘ`.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `rootWeight`: the root of `GSp₂ₘ` belonging to a root subgroup, in the weight lattice.
* `diagonal_diagonalTorusEntries_mul_rootSubgroup_mul_inv`: conjugation of a root matrix by a
  diagonal similitude.
* `rootSubgroupCoordinateMap`: the coordinate morphism `O(GSp₂ₘ) → O(𝔾ₐ)` of a root subgroup, with
  `rootSubgroupCoordinateMap_surjective`.
* `coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap`: the root subgroup on points.
* `hasConjugationWeight_rootSubgroupCoordinateMap`: the split maximal torus acts on a root subgroup
  through its root.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6, for the root subgroups of `Sp₂ₘ`.
* J. C. Jantzen, *Representations of Algebraic Groups* (2nd ed., 2003), II.1.2, for the action of
  the torus on the root subgroups.
-/

public section

open CategoryTheory Matrix WithConv
open scoped TensorProduct
open TauCeti.AdditiveGroup (gaPointsMulEquiv)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

namespace TauCeti.SymplecticSimilitude

universe u w

/-! ### The roots -/

section Root

variable {m : ℕ}

/-- **The root of `GSp₂ₘ`** belonging to a root subgroup of `Sp₂ₘ`, in the weight lattice of the
diagonal torus of `GSp₂ₘ`: the difference of the weights of the two basis vectors `a`, `b` such that
the root matrix has its parameter at the entry `(a, b)`. -/
def rootWeight : RootSubgroupIndex m → Weight m
  | .positiveLong i => letterWeight (.inl i) - letterWeight (.inr i)
  | .negativeLong i => letterWeight (.inr i) - letterWeight (.inl i)
  | .difference i j _ => letterWeight (.inl i) - letterWeight (.inl j)
  | .positiveSum i j _ => letterWeight (.inl i) - letterWeight (.inr j)
  | .negativeSum i j _ => letterWeight (.inr i) - letterWeight (.inl j)

/-- The root of the positive long root subgroup is `2eᵢ - e_t`. -/
theorem rootWeight_positiveLong (i : Fin m) :
    rootWeight (.positiveLong i) = 2 • standardWeight i - multiplierWeight m := by
  rw [← standardWeight_add_pairedWeight i, rootWeight, letterWeight_inl, letterWeight_inr]
  abel

/-- The root of the negative long root subgroup is `e_t - 2eᵢ`. -/
theorem rootWeight_negativeLong (i : Fin m) :
    rootWeight (.negativeLong i) = multiplierWeight m - 2 • standardWeight i := by
  rw [← standardWeight_add_pairedWeight i, rootWeight, letterWeight_inl, letterWeight_inr]
  abel

/-- The root of the difference root subgroup is `eᵢ - eⱼ`. -/
theorem rootWeight_difference {i j : Fin m} (hij : i ≠ j) :
    rootWeight (.difference i j hij) = standardWeight i - standardWeight j := by
  rw [rootWeight, letterWeight_inl, letterWeight_inl]

/-- The root of the positive sum root subgroup is `eᵢ + eⱼ - e_t`. -/
theorem rootWeight_positiveSum {i j : Fin m} (hij : i < j) :
    rootWeight (.positiveSum i j hij) =
      standardWeight i + standardWeight j - multiplierWeight m := by
  rw [← standardWeight_add_pairedWeight j, rootWeight, letterWeight_inl, letterWeight_inr]
  abel

/-- The root of the negative sum root subgroup is `e_t - eᵢ - eⱼ`. -/
theorem rootWeight_negativeSum {i j : Fin m} (hij : i < j) :
    rootWeight (.negativeSum i j hij) =
      multiplierWeight m - (standardWeight i + standardWeight j) := by
  rw [← standardWeight_add_pairedWeight i, rootWeight, letterWeight_inl, letterWeight_inr]
  abel

/-- **The roots of the root subgroups are the roots of `TauCeti.gspRootDatum`**, under the
identification of the weight lattice with the lattice of the root datum. -/
theorem toGspCharacterLattice_rootWeight (root : RootSubgroupIndex m) :
    toGspCharacterLattice m (rootWeight root) = (gspRootDatum.{0} m).root root := by
  rw [gspRootDatum_root]
  cases root with
  | positiveLong i =>
    rw [rootWeight_positiveLong, Symplectic.diagonalRootDatum_root_positiveLong]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | negativeLong i =>
    rw [rootWeight_negativeLong, Symplectic.diagonalRootDatum_root_negativeLong]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | difference i j hij =>
    rw [rootWeight_difference, Symplectic.diagonalRootDatum_root_difference]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | positiveSum i j hij =>
    rw [rootWeight_positiveSum, Symplectic.diagonalRootDatum_root_positiveSum]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]
  | negativeSum i j hij =>
    rw [rootWeight_negativeSum, Symplectic.diagonalRootDatum_root_negativeSum]
    ext <;> simp [Finsupp.single_apply, Pi.single_apply, ULift.ext_iff, eq_comm]

end Root

/-! ### Conjugation by a diagonal similitude -/

section Conjugation

variable {m : ℕ} {A : Type w} [CommRing A]

/-- Conjugation by a diagonal similitude multiplies the entry `(b, c)` of a matrix by the value of
`χ` at the difference of the two weights. -/
private theorem entries_conj (χ : Multiplicative (Weight m) →* Aˣ)
    (b c : Fin m ⊕ Fin m) {wt : Weight m} (h : letterWeight b - letterWeight c = wt) (x : A) :
    ((diagonalTorusEntries χ (finSumFinEquiv b) : Aˣ) : A) * x *
        ((diagonalTorusEntries χ (finSumFinEquiv c))⁻¹ : Aˣ) = (χ (.ofAdd wt) : A) * x := by
  have hχ : χ (.ofAdd wt) = diagonalTorusEntries χ (finSumFinEquiv b) *
      (diagonalTorusEntries χ (finSumFinEquiv c))⁻¹ := by
    rw [← h, diagonalTorusEntries_apply, diagonalTorusEntries_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, ofAdd_sub, map_div, div_eq_mul_inv]
  rw [hχ, Units.val_mul]
  ring

/-- **Conjugation of a root matrix by a diagonal similitude** multiplies its parameter by the value
of the root. Here `χ` is a character of the weight lattice of the torus of `GSp₂ₘ`, and the diagonal
matrix is that of the similitude of `χ`, with multiplier `χ(e_t)`. For a similitude with multiplier
`1` this is `TauCeti.GLSymplecticFin.diagonal_mul_rootSubgroup_mul_inv`. -/
theorem diagonal_diagonalTorusEntries_mul_rootSubgroup_mul_inv
    (χ : Multiplicative (Weight m) →* Aˣ) (root : RootSubgroupIndex m) (a : A) :
    GeneralLinearGroup.diagonal (diagonalTorusEntries χ) *
        ((root.hom (R := A) (.ofAdd a) : GLSymplecticFin m A) : GL (Fin (m + m)) A) *
        (GeneralLinearGroup.diagonal (diagonalTorusEntries χ))⁻¹ =
      ((root.hom (R := A) (.ofAdd ((χ (.ofAdd (rootWeight root)) : A) * a)) :
        GLSymplecticFin m A) : GL (Fin (m + m)) A) := by
  cases root with
  | positiveLong i =>
    rw [RootSubgroupIndex.hom_positiveLong, GLSymplecticFin.positiveLongRootTransvectionHom_apply,
      GLSymplecticFin.positiveLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      GLSymplecticFin.coe_positiveLongRootTransvectionUnit,
      GLSymplecticFin.coe_positiveLongRootTransvectionUnit, diagGL_mul_transvectionUnit_mul_inv,
      entries_conj χ (.inl i) (.inr i) (wt := rootWeight (.positiveLong i)) rfl]
  | negativeLong i =>
    rw [RootSubgroupIndex.hom_negativeLong, GLSymplecticFin.negativeLongRootTransvectionHom_apply,
      GLSymplecticFin.negativeLongRootTransvectionHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      GLSymplecticFin.coe_negativeLongRootTransvectionUnit,
      GLSymplecticFin.coe_negativeLongRootTransvectionUnit, diagGL_mul_transvectionUnit_mul_inv,
      entries_conj χ (.inr i) (.inl i) (wt := rootWeight (.negativeLong i)) rfl]
  | difference i j hij =>
    have h : letterWeight (.inr j) - letterWeight (.inr i) = rootWeight (.difference i j hij) := by
      rw [rootWeight_difference, letterWeight_inr, letterWeight_inr, sub_eq_sub_iff_add_eq_add,
        add_comm, standardWeight_add_pairedWeight, standardWeight_add_pairedWeight]
    rw [RootSubgroupIndex.hom_difference, GLSymplecticFin.differenceShortRootHom_apply,
      GLSymplecticFin.differenceShortRootHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      GLSymplecticFin.coe_differenceShortRootUnit, GLSymplecticFin.coe_differenceShortRootUnit,
      ← MulAut.conj_apply, map_mul, MulAut.conj_apply, MulAut.conj_apply,
      diagGL_mul_transvectionUnit_mul_inv, diagGL_mul_transvectionUnit_mul_inv,
      entries_conj χ (.inl i) (.inl j) (wt := rootWeight (.difference i j hij)) rfl,
      entries_conj χ (.inr j) (.inr i) h, mul_neg]
  | positiveSum i j hij =>
    have h : letterWeight (.inl j) - letterWeight (.inr i) = rootWeight (.positiveSum i j hij) := by
      rw [rootWeight_positiveSum, letterWeight_inl, letterWeight_inr,
        ← standardWeight_add_pairedWeight i]
      abel
    rw [RootSubgroupIndex.hom_positiveSum, GLSymplecticFin.positiveSumShortRootHom_apply,
      GLSymplecticFin.positiveSumShortRootHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      GLSymplecticFin.coe_positiveSumShortRootUnit, GLSymplecticFin.coe_positiveSumShortRootUnit,
      ← MulAut.conj_apply, map_mul, MulAut.conj_apply, MulAut.conj_apply,
      diagGL_mul_transvectionUnit_mul_inv, diagGL_mul_transvectionUnit_mul_inv,
      entries_conj χ (.inl i) (.inr j) (wt := rootWeight (.positiveSum i j hij)) rfl,
      entries_conj χ (.inl j) (.inr i) h]
  | negativeSum i j hij =>
    have h : letterWeight (.inr j) - letterWeight (.inl i) = rootWeight (.negativeSum i j hij) := by
      rw [rootWeight_negativeSum, letterWeight_inl, letterWeight_inr,
        ← standardWeight_add_pairedWeight j]
      abel
    rw [RootSubgroupIndex.hom_negativeSum, GLSymplecticFin.negativeSumShortRootHom_apply,
      GLSymplecticFin.negativeSumShortRootHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      GLSymplecticFin.coe_negativeSumShortRootUnit, GLSymplecticFin.coe_negativeSumShortRootUnit,
      ← MulAut.conj_apply, map_mul, MulAut.conj_apply, MulAut.conj_apply,
      diagGL_mul_transvectionUnit_mul_inv, diagGL_mul_transvectionUnit_mul_inv,
      entries_conj χ (.inr i) (.inl j) (wt := rootWeight (.negativeSum i j hij)) rfl,
      entries_conj χ (.inr j) (.inl i) h]

end Conjugation

/-! ### The root subgroups -/

section RootSubgroup

variable (R : Type u) [CommRing R] {m : ℕ} (root : RootSubgroupIndex m)

/-- **The coordinate morphism of a root subgroup of `GSp₂ₘ`**: restriction of functions to the
kernel `Sp₂ₘ` of the multiplier, and then to the root subgroup of `Sp₂ₘ`. -/
noncomputable def rootSubgroupCoordinateMap :
    coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  ConstantFormSimilitude.kernelInclusionCoordinateMap R (m + m) (JFin m R) ≫
    Symplectic.rootSubgroupCoordinateMap root

/-- The root subgroups of `GSp₂ₘ` factor through the inclusion of `Sp₂ₘ`. -/
theorem rootSubgroupCoordinateMap_def :
    rootSubgroupCoordinateMap R root =
      ConstantFormSimilitude.kernelInclusionCoordinateMap R (m + m) (JFin m R) ≫
        Symplectic.rootSubgroupCoordinateMap root :=
  (rfl)

/-- **Every root subgroup of `GSp₂ₘ` is a closed subgroup**, over every commutative ring. -/
theorem rootSubgroupCoordinateMap_surjective :
    Function.Surjective (rootSubgroupCoordinateMap R root).hom := by
  rw [rootSubgroupCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (Symplectic.rootSubgroupCoordinateMap_surjective R root).comp
    (ConstantFormSimilitude.kernelInclusionCoordinateMap_surjective R (m + m) (JFin m R))

variable {R} {A : Type u} [CommRing A] [Algebra R A]

/-- **A root subgroup of `GSp₂ₘ` on points**: the parameter `a` goes to the similitude
`(x_α(a), 1)`. -/
theorem coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R root).hom q) :
        GL (Fin (m + m)) A × Aˣ) =
      (((root.hom (R := A) (gaPointsMulEquiv (R := R) (A := A) q) : GLSymplecticFin m A) :
        GL (Fin (m + m)) A), 1) := by
  have hq : BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R root).hom q =
      (CommHopfAlgCat.Hom.mapPointsFunctor
        (ConstantFormSimilitude.kernelInclusionCoordinateMap R (m + m) (JFin m R))).app
          (CommAlgCat.of R A) (Symplectic.rootSubgroupPoints root q) := by
    rw [rootSubgroupCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply,
      ← Symplectic.mapPointsFunctor_rootSubgroupCoordinateMap_app root (CommAlgCat.of R A) q]
    -- The components of `mapPointsFunctor` are the maps `BialgHom.mapDomain` by definition.
    rfl
  rw [hq]
  refine (ConstantFormSimilitude.coe_pointsMulEquiv_mapPointsFunctor_kernelInclusionCoordinateMap
    R (m + m) (JFin m R) (CommAlgCat.of R A) (Symplectic.rootSubgroupPoints root q)).trans ?_
  refine congrArg₂ Prod.mk ?_ rfl
  rw [GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]
  refine (Symplectic.pointsMulEquiv_coe (R := R) (m := m)
    (Symplectic.rootSubgroupPoints root q)).trans ?_
  rw [Symplectic.pointsMulEquiv_rootSubgroupPoints]

/-- **The diagonal torus of `GSp₂ₘ` acts on a root subgroup through its root**, on points:
`t x_α(a) = x_α(α(t) a) t`. -/
theorem mapDomain_splitTorusCoordinateMap_mul_mapDomain_rootSubgroupCoordinateMap
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ)) →ₐ[R] A))
    (a : A) :
    BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t *
        BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R root).hom
          ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R root).hom
          ((gaPointsMulEquiv (R := R)).symm (.ofAdd
            (t.ofConv (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (rootWeight root))) 1) *
              a))) *
        BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t := by
  apply (pointsMulEquiv R m A).injective
  apply Subtype.ext
  rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    pointsMulEquiv_mapDomain_splitTorusCoordinateMap, coe_diagonalSimilitude,
    coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap,
    coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul,
    ← coe_pointsMulEquiv_mapDomain_weightCoordinateIso]
  exact congrArg₂ Prod.mk (mul_inv_eq_iff_eq_mul.mp
    (diagonal_diagonalTorusEntries_mul_rootSubgroup_mul_inv _ root a)) rfl

variable (R) in
/-- **The split maximal torus of `GSp₂ₘ` acts on every root subgroup through its root**, as a
relation between coordinate morphisms. The root is `rootWeight root`, read in the character lattice
of the split torus. -/
theorem hasConjugationWeight_rootSubgroupCoordinateMap :
    (rootSubgroupCoordinateMap R root).hom.HasConjugationWeight
      (splitMaximalTorus R m).coordinateMap.hom
      (.ofAdd (weightEquiv.{u} m (rootWeight root))) := by
  rw [splitMaximalTorus_coordinateMap]
  refine BialgHom.hasConjugationWeight_iff.mpr ?_
  -- The relation on points, for the universal points of the torus and of `𝔾ₐ`.
  have h := mapDomain_splitTorusCoordinateMap_mul_mapDomain_rootSubgroupCoordinateMap
    (A := MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ)) ⊗[R] SymmetricAlgebra R R)
    root (toConv Algebra.TensorProduct.includeLeft) (1 ⊗ₜ[R] SymmetricAlgebra.ι R R 1)
  have hga : (gaPointsMulEquiv (R := R)).symm (Multiplicative.ofAdd
      ((1 : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))) ⊗ₜ[R]
        SymmetricAlgebra.ι R R 1)) = toConv Algebra.TensorProduct.includeRight := by
    rw [MulEquiv.symm_apply_eq]
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, AdditiveGroup.toAdd_gaPointsMulEquiv, ofConv_toConv,
      Algebra.TensorProduct.includeRight_apply]
  rwa [hga, ofConv_toConv, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h

end RootSubgroup

end TauCeti.SymplecticSimilitude
