/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Polytabloid

/-!
# Sign change of integral Young polytabloid modules

The parameter change `q ↦ -q`, `T_i ↦ -T_i` identifies the Young permutation modules and
restricts to their cyclic polytabloid submodules. On row-standard basis vectors it is the
length sign of the row-reading conjugator; the generating polytabloid has the length sign
of the column-reading conjugator. All these scalars are units, over any commutative ring.

Composing the inverse comparison at parameter one with the classical specialization gives
a linear equivalence from the parameter-minus-one polytabloid module to the classical Specht
module. Under the direct specialization `T_i ↦ s_i`, its action is the sign twist of the
classical Specht action. No semisimplicity or division by quantum integers is used.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open YoungTableau

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The parameter sign change preserves the unnormalized row symmetrizer. -/
@[simp]
theorem negEquiv_youngRowSymmetrizer {n : ℕ} (ν : n.Partition) :
    negEquiv R q n (youngRowSymmetrizer q ν) = youngRowSymmetrizer (-q) ν := by
  simp only [youngRowSymmetrizer_def, negEquiv_parabolicEigenSum, Units.val_neg]

/-- The parameter sign change on Young permutation modules, linear over the coefficient ring
and intertwining the Hecke actions along `negEquiv`. -/
noncomputable def youngPermutationModuleNegEquiv {n : ℕ} (ν : n.Partition) :
    youngPermutationModule (R := R) q ν ≃ₗ[R] youngPermutationModule (-q) ν := by
  refine (negEquiv R q n).toLinearEquiv.ofSubmodules
    ((youngPermutationModule q ν).restrictScalars R)
    ((youngPermutationModule (-q) ν).restrictScalars R) ?_
  simpa only [youngPermutationModule_def] using
    map_permutationModule_neg (q := q) (permCoxeterSystem n) (youngParabolicSet ν)

/-- The permutation-module comparison is the ambient algebra sign change. -/
@[simp]
theorem coe_youngPermutationModuleNegEquiv {n : ℕ} (ν : n.Partition)
    (v : youngPermutationModule (R := R) q ν) :
    (youngPermutationModuleNegEquiv q ν v : TypeAHeckeAlgebra R (-q) n) =
      negEquiv R q n v :=
  LinearEquiv.ofSubmodules_apply _ _ _

/-- The inverse permutation-module comparison is the inverse ambient algebra sign change. -/
@[simp]
theorem coe_youngPermutationModuleNegEquiv_symm {n : ℕ} (ν : n.Partition)
    (v : youngPermutationModule (R := R) (-q) ν) :
    ((youngPermutationModuleNegEquiv q ν).symm v : TypeAHeckeAlgebra R q n) =
      (negEquiv R q n).symm v :=
  LinearEquiv.ofSubmodules_symm_apply _ _ _

/-- The permutation-module comparison intertwines the full Hecke actions. -/
theorem youngPermutationModuleNegEquiv_smul {n : ℕ} (ν : n.Partition)
    (a : TypeAHeckeAlgebra R q n) (v : youngPermutationModule q ν) :
    youngPermutationModuleNegEquiv q ν (a • v) =
      negEquiv R q n a • youngPermutationModuleNegEquiv q ν v := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleNegEquiv, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- Each row-standard tableau vector acquires the sign of its row-reading conjugator. -/
@[simp↓]
theorem youngPermutationModuleNegEquiv_basis (μ : YoungDiagram) (t : RowStandardTableau μ) :
    youngPermutationModuleNegEquiv q (shapePartition μ) (youngPermutationModuleBasis q μ t) =
      (-1 : R) ^ (permCoxeterSystem μ.card).length (rowYoungConjugator t.toTableau) •
        youngPermutationModuleBasis (-q) μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleNegEquiv, coe_youngPermutationModuleBasis,
    map_mul, negEquiv_Tw, negEquiv_youngRowSymmetrizer,
    Submodule.coe_smul_of_tower, smul_mul_assoc]

/-- The generating polytabloid acquires the length sign of the column-reading conjugator. -/
@[simp↓]
theorem youngPermutationModuleNegEquiv_youngPolytabloid (μ : YoungDiagram) :
    youngPermutationModuleNegEquiv q (shapePartition μ) (youngPolytabloid q μ) =
      (-1 : R) ^ (permCoxeterSystem μ.card).length
          (rowYoungConjugator (StandardYoungTableau.colSuperstandard μ).toTableau) •
        youngPolytabloid (-q) μ := by
  rw [youngPolytabloid_def, youngPermutationModuleNegEquiv_smul,
    negEquiv_parabolicEigenSum, youngPermutationModuleNegEquiv_basis]
  simp only [youngPolytabloid_def, inv_neg, Units.val_neg, neg_neg,
    StandardYoungTableau.toRowStandard_toTableau]
  exact smul_comm _ _ _

/-- The cyclic polytabloid submodule is carried exactly to the one at the negative parameter. -/
theorem map_youngPolytabloidSubmodule_neg (μ : YoungDiagram) :
    ((youngPolytabloidSubmodule (R := R) q μ).restrictScalars R).map
        (youngPermutationModuleNegEquiv q (shapePartition μ)).toLinearMap =
      (youngPolytabloidSubmodule (-q) μ).restrictScalars R := by
  let ε : R := (-1 : R) ^ (permCoxeterSystem μ.card).length
    (rowYoungConjugator (StandardYoungTableau.colSuperstandard μ).toTableau)
  have hε : ε * ε = 1 := by
    simp [ε, ← mul_pow]
  have hp : youngPermutationModuleNegEquiv q (shapePartition μ) (youngPolytabloid q μ) =
      ε • youngPolytabloid (-q) μ :=
    youngPermutationModuleNegEquiv_youngPolytabloid q μ
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_youngPolytabloidSubmodule_iff q μ x).1 hx
    simp only [LinearEquiv.coe_toLinearMap, youngPermutationModuleNegEquiv_smul, hp]
    rw [smul_comm]
    exact (youngPolytabloidSubmodule (-q) μ).restrictScalars R |>.smul_mem ε
      (Submodule.smul_mem _ _ (youngPolytabloid_mem_youngPolytabloidSubmodule (-q) μ))
  · intro hv
    obtain ⟨a, rfl⟩ := (mem_youngPolytabloidSubmodule_iff (-q) μ v).1 hv
    obtain ⟨b, rfl⟩ := (negEquiv R q μ.card).surjective a
    refine ⟨ε • (b • youngPolytabloid q μ),
      Submodule.smul_mem _ ε (Submodule.smul_mem _ b
        (youngPolytabloid_mem_youngPolytabloidSubmodule q μ)), ?_⟩
    simp only [LinearEquiv.coe_toLinearMap, map_smul,
      youngPermutationModuleNegEquiv_smul, hp, smul_comm (negEquiv R q μ.card b) ε,
      smul_smul, hε, one_smul]

/-- The sign change restricts to a coefficient-linear equivalence of the actual cyclic
polytabloid modules. Its Hecke semilinearity is along `negEquiv`. -/
noncomputable def youngPolytabloidNegEquiv (μ : YoungDiagram) :
    youngPolytabloidSubmodule (R := R) q μ ≃ₗ[R] youngPolytabloidSubmodule (-q) μ :=
  (youngPermutationModuleNegEquiv q (shapePartition μ)).ofSubmodules _ _
    (map_youngPolytabloidSubmodule_neg q μ)

/-- On ambient permutation vectors the polytabloid comparison is the permutation comparison. -/
@[simp↓]
theorem coe_youngPolytabloidNegEquiv (μ : YoungDiagram)
    (v : youngPolytabloidSubmodule (R := R) q μ) :
    (youngPolytabloidNegEquiv q μ v : youngPermutationModule (-q) (shapePartition μ)) =
      youngPermutationModuleNegEquiv q (shapePartition μ) v :=
  LinearEquiv.ofSubmodules_apply _ _ _

/-- The inverse polytabloid comparison is the inverse permutation comparison. -/
@[simp↓]
theorem coe_youngPolytabloidNegEquiv_symm (μ : YoungDiagram)
    (v : youngPolytabloidSubmodule (R := R) (-q) μ) :
    ((youngPolytabloidNegEquiv q μ).symm v : youngPermutationModule q (shapePartition μ)) =
      (youngPermutationModuleNegEquiv q (shapePartition μ)).symm v :=
  LinearEquiv.ofSubmodules_symm_apply _ _ _

/-- The cyclic-module equivalence intertwines the full Hecke actions with their sign change. -/
theorem youngPolytabloidNegEquiv_smul (μ : YoungDiagram)
    (a : TypeAHeckeAlgebra R q μ.card) (v : youngPolytabloidSubmodule q μ) :
    youngPolytabloidNegEquiv q μ (a • v) =
      negEquiv R q μ.card a • youngPolytabloidNegEquiv q μ v := by
  apply Subtype.ext
  simp only [coe_youngPolytabloidNegEquiv, Submodule.coe_smul,
    youngPermutationModuleNegEquiv_smul]

/-- The inverse cyclic-module equivalence intertwines the inverse sign change of the actions. -/
theorem youngPolytabloidNegEquiv_symm_smul (μ : YoungDiagram)
    (a : TypeAHeckeAlgebra R (-q) μ.card) (v : youngPolytabloidSubmodule (-q) μ) :
    (youngPolytabloidNegEquiv q μ).symm (a • v) =
      (negEquiv R q μ.card).symm a • (youngPolytabloidNegEquiv q μ).symm v := by
  apply (youngPolytabloidNegEquiv q μ).injective
  simp only [LinearEquiv.apply_symm_apply, youngPolytabloidNegEquiv_smul,
    AlgEquiv.apply_symm_apply]

/-- The parameter-minus-one polytabloid module is linearly the classical Specht module.
The direct group-algebra specialization gives its sign-twisted action. -/
noncomputable def youngPolytabloidNegOneEquiv (μ : YoungDiagram) :
    youngPolytabloidSubmodule (R := R) (-1 : Rˣ) μ ≃ₗ[R]
      (spechtSubrepresentation (R := R) μ).toSubmodule :=
  (youngPolytabloidNegEquiv (1 : Rˣ) μ).symm.trans (youngPolytabloidSubmoduleEquiv μ)

/-- The minus-one comparison is the inverse parameter sign change followed by the
classical parameter-one comparison. -/
@[simp]
theorem youngPolytabloidNegOneEquiv_apply (μ : YoungDiagram)
    (v : youngPolytabloidSubmodule (R := R) (-1 : Rˣ) μ) :
    youngPolytabloidNegOneEquiv μ v =
      youngPolytabloidSubmoduleEquiv μ ((youngPolytabloidNegEquiv (1 : Rˣ) μ).symm v) :=
  (rfl)

/-- The inverse minus-one comparison is the inverse classical comparison followed by
parameter sign change. -/
@[simp]
theorem youngPolytabloidNegOneEquiv_symm_apply (μ : YoungDiagram)
    (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (youngPolytabloidNegOneEquiv μ).symm v =
      youngPolytabloidNegEquiv (1 : Rˣ) μ ((youngPolytabloidSubmoduleEquiv μ).symm v) :=
  (rfl)

/-- Through the direct specialization `T_i ↦ s_i`, the minus-one module has the
sign-twisted classical Specht action. -/
theorem youngPolytabloidNegOneEquiv_smul (μ : YoungDiagram)
    (a : TypeAHeckeAlgebra R (-1 : Rˣ) μ.card)
    (v : youngPolytabloidSubmodule (R := R) (-1 : Rˣ) μ) :
    (youngPolytabloidNegOneEquiv μ (a • v) :
      (TauCeti.permutationModule (R := R) (shapePartition μ)).V) =
        (TauCeti.permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
          (signTwist R (Fin μ.card)
            (groupAlgebraEquiv (permCoxeterSystem μ.card) (by simp) a))
          (youngPolytabloidNegOneEquiv μ v) := by
  have h := groupAlgebraEquiv_negEquiv (q := (1 : Rˣ)) (n := μ.card) inv_one.symm
    ((negEquiv R (1 : Rˣ) μ.card).symm a)
  have ha : groupAlgebraEquiv (permCoxeterSystem μ.card) inv_one.symm
      ((negEquiv R (1 : Rˣ) μ.card).symm a) =
        signTwist R (Fin μ.card)
          (groupAlgebraEquiv (permCoxeterSystem μ.card) (by simp) a) := by
    simpa only [AlgEquiv.apply_symm_apply, signTwist_signTwist] using
      (congrArg (signTwist R (Fin μ.card)) h).symm
  rw [youngPolytabloidNegOneEquiv_apply, youngPolytabloidNegEquiv_symm_smul,
    youngPolytabloidSubmoduleEquiv_smul, ha, youngPolytabloidNegOneEquiv_apply]

/-- Each permutation acts on the minus-one specialization by its length sign times
its classical Specht action. -/
theorem youngPolytabloidNegOneEquiv_Tw_smul (μ : YoungDiagram)
    (w : Equiv.Perm (Fin μ.card))
    (v : youngPolytabloidSubmodule (R := R) (-1 : Rˣ) μ) :
    (youngPolytabloidNegOneEquiv μ
        (Tw (-1 : Rˣ) (permCoxeterSystem μ.card) w • v) :
      (TauCeti.permutationModule (R := R) (shapePartition μ)).V) =
        (-1 : R) ^ (permCoxeterSystem μ.card).length w •
          (TauCeti.permutationModule (R := R) (shapePartition μ)).ρ w
            (youngPolytabloidNegOneEquiv μ v) := by
  have h : (negEquiv R (1 : Rˣ) μ.card).symm
      (Tw (-1 : Rˣ) (permCoxeterSystem μ.card) w) =
        (-1 : R) ^ (permCoxeterSystem μ.card).length w •
          Tw (1 : Rˣ) (permCoxeterSystem μ.card) w := by
    apply (negEquiv R (1 : Rˣ) μ.card).injective
    simp [negEquiv_Tw, smul_smul, ← mul_pow]
  rw [youngPolytabloidNegOneEquiv_apply, youngPolytabloidNegEquiv_symm_smul, h,
    smul_assoc, map_smul, Submodule.coe_smul_of_tower,
    youngPolytabloidSubmoduleEquiv_Tw_smul, youngPolytabloidNegOneEquiv_apply]

end TauCeti.TypeAHeckeAlgebra
