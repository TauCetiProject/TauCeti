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
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact

/-!
# The root subgroups of `GSp₂ₘ`

The root subgroups of `GSp₂ₘ` are those of `Sp₂ₘ`, embedded as the kernel of the multiplier: the
root subgroup of `α` sends `a` to the similitude `(x_α(a), 1)`. They are closed subgroups over every
commutative ring, and the diagonal torus of `GSp₂ₘ` acts on them through the roots of `GSp₂ₘ`:

```text
t x_α(a) t⁻¹ = x_α(α(t) a).
```

The roots are the weights `TauCeti.SymplecticSimilitude.rootWeight`, the differences
`letterWeight a - letterWeight b` of the weights of the entry `(a, b)`
at which `x_α` has its parameter. In the coordinates `e_t, e₁, …, eₘ` of the weight lattice they are
`±(2eᵢ - e_t)`, `eᵢ - eⱼ` and `±(eᵢ + eⱼ - e_t)`, and they agree with the roots of
`TauCeti.gspRootDatum` (`TauCeti.SymplecticSimilitude.toGspCharacterLattice_rootWeight`). On the
torus of `Sp₂ₘ`, where `e_t` is trivial, they restrict to the roots of `Sp₂ₘ`.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `diagonal_diagonalTorusEntries_mul_rootSubgroup_mul_inv`: conjugation of a root matrix by a
  diagonal similitude.
* `rootSubgroupCoordinateMap`: the coordinate morphism `O(GSp₂ₘ) → O(𝔾ₐ)` of a root subgroup, with
  `rootSubgroupCoordinateMap_surjective`.
* `coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap`: the root subgroup on points.
* `rootSubgroupCoordinateMap_matrixCoord` and `rootSubgroupCoordinateMap_multiplierCoord`: the
  values of the coordinate morphism on the matrix coordinates and on the multiplier, with
  `rootSubgroupCoordinateMap_matrixCoord_apply` for a single matrix coordinate.
* `hasConjugationWeight_rootSubgroupCoordinateMap`: the split maximal torus acts on a root subgroup
  through its root.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6, for the root subgroups of `Sp₂ₘ`.
* J. C. Jantzen, *Representations of Algebraic Groups* (2nd ed., 2003), II.1.2, for the action of
  the torus on the root subgroups.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.AdditiveGroup (gaPointsMulEquiv)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)

namespace TauCeti.SymplecticSimilitude

universe u w

/-! ### Conjugation by a diagonal similitude -/

section Conjugation

variable {m : ℕ} {A : Type w} [CommRing A]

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
  have hroot : root.coefficient (Matrix.of fun x y ↦ diagonalTorusEntries χ (finSumFinEquiv x) /
      diagonalTorusEntries χ (finSumFinEquiv y)) = χ (.ofAdd (rootWeight root)) := by
    rw [rootWeight_eq_coefficient]
    cases root <;> simp only [RootSubgroupIndex.coefficient_positiveLong,
      RootSubgroupIndex.coefficient_negativeLong, RootSubgroupIndex.coefficient_difference,
      RootSubgroupIndex.coefficient_positiveSum, RootSubgroupIndex.coefficient_negativeSum,
      Matrix.of_apply, diagonalTorusEntries_apply, Equiv.symm_apply_apply, ofAdd_sub, map_div]
  rw [GLSymplecticFin.diagGL_mul_rootSubgroup_mul_inv root
    (diagonalTorusEntries_castAdd_mul_addNat χ) a, hroot]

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

variable {R} {A : Type w} [CommRing A] [Algebra R A]

/-- **A root subgroup of `GSp₂ₘ` on points**: the parameter `a` goes to the similitude
`(x_α(a), 1)`. The attribute is `simp↓` so that `simp` applies it before `BialgHom.mapDomain_apply`
rewrites the left side. -/
@[simp↓]
theorem coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (rootSubgroupCoordinateMap R root).hom q) :
        GL (Fin (m + m)) A × Aˣ) =
      (((root.hom (R := A) (gaPointsMulEquiv (R := R) (A := A) q) : GLSymplecticFin m A) :
        GL (Fin (m + m)) A), 1) := by
  have hq : BialgHom.mapDomain (A := A) (Symplectic.rootSubgroupCoordinateMap root).hom q =
      Symplectic.rootSubgroupPoints root q :=
    -- A term, since `CommHopfAlgCat.pointsFunctor` on a morphism is `mapPointsFunctor` only by
    -- definition, and `rw` does not see through this.
    (CommHopfAlgCat.mapDomain_eq_pointsFunctor_map _ (CommAlgCat.of R A) q).trans
      (Symplectic.mapPointsFunctor_rootSubgroupCoordinateMap_app root (CommAlgCat.of R A) q)
  rw [rootSubgroupCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, hq, coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap,
    Symplectic.pointsMulEquiv_rootSubgroupPoints]

variable (R) in
/-- A root subgroup sends the matrix coordinates to the entries of the root matrix with the
coordinate of `𝔾ₐ` as parameter. -/
theorem rootSubgroupCoordinateMap_matrixCoord :
    (ConstantFormSimilitude.matrixCoord R (m + m)).map (fun x ↦
      (rootSubgroupCoordinateMap R root).hom
        ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom x)) =
      (((root.hom (R := AdditiveGroup.coordinateHopfAlgebra R)
        (.ofAdd (SymmetricAlgebra.ι R R 1)) : GLSymplecticFin m _) :
          GL (Fin (m + m)) (AdditiveGroup.coordinateHopfAlgebra R)) : Matrix _ _ _) := by
  have h := coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap (R := R) root
    (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R)))
  rw [AdditiveGroup.gaPointsMulEquiv_toConv_id] at h
  have h₁ := (ConstantFormSimilitude.pointsMulEquiv_fst R (m + m) (JFin m R) _).symm.trans
    (congrArg (fun p ↦ p.1.val) h)
  simpa only [BialgHom.mapDomain_apply_apply, AlgHom.id_apply] using h₁

variable (R) in
/-- A root subgroup sends each matrix coordinate to the entry of the identity plus the root matrix
of the coordinate of `𝔾ₐ`. Entries are indexed in the coordinates `Fin m ⊕ Fin m`. -/
@[simp↓]
theorem rootSubgroupCoordinateMap_matrixCoord_apply (a b : Fin m ⊕ Fin m) :
    (rootSubgroupCoordinateMap R root).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.matrixCoord R (m + m) (finSumFinEquiv a) (finSumFinEquiv b))) =
      (1 + root.tangentMatrix (SymmetricAlgebra.ι R R 1)) a b := by
  have h := congrFun (congrFun ((congrArg (fun M ↦ M.submatrix finSumFinEquiv finSumFinEquiv)
    (rootSubgroupCoordinateMap_matrixCoord R root)).trans (root.hom_apply_matrix _)) a) b
  rwa [Matrix.submatrix_apply, Matrix.map_apply, toAdd_ofAdd] at h

variable (R) in
/-- A root subgroup sends the multiplier to `1`. -/
@[simp]
theorem rootSubgroupCoordinateMap_multiplierCoord :
    (rootSubgroupCoordinateMap R root).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.multiplierCoord R (m + m))) = 1 := by
  have h := coe_pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap (R := R) root
    (toConv (AlgHom.id R (AdditiveGroup.coordinateHopfAlgebra R)))
  have h₂ := congrArg (fun p ↦ (p.2 : AdditiveGroup.coordinateHopfAlgebra R)) h
  have h₃ := (ConstantFormSimilitude.pointsMulEquiv_snd R (m + m) (JFin m R) _).symm.trans h₂
  rwa [ConstantFormSimilitude.multiplierCoordinateMap_def, BialgHom.mapDomain_apply_apply,
    ofConv_toConv, AlgHom.id_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    ← ConstantFormSimilitude.multiplierCoord_def, Units.val_one] at h₃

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
  refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  -- The criterion ranges over commutative semirings `A`. An algebra over the ring `R` is itself a
  -- ring, with the given semiring structure.
  let : CommRing A := (algebraMap R A).commSemiringToCommRing
  exact mapDomain_splitTorusCoordinateMap_mul_mapDomain_rootSubgroupCoordinateMap root t a

end RootSubgroup

end TauCeti.SymplecticSimilitude
