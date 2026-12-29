/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.DiagonalTorus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# The split maximal torus of `GSp₂ₘ`

The diagonal torus of `GSp₂ₘ` consists of the similitudes `diag(z₁, …, zₘ, t/z₁, …, t/zₘ)` with
multiplier `t`. It is the diagonalizable group `D(Xₘ)` of the weight lattice `Xₘ = ℤ × ℤᵐ`
(`TauCeti.SymplecticSimilitude.Weight`). This file writes it as the standard split torus of rank
`m + 1`, with coordinate `0` the multiplier `t` and coordinate `i + 1` the entry `zᵢ`, and shows
that it is a split maximal torus of `GSp₂ₘ` over every commutative ring
(`TauCeti.SymplecticSimilitude.splitMaximalTorus`).

A similitude whose matrix is diagonal lies in the torus, over every commutative ring
(`TauCeti.SymplecticSimilitude.mem_range_mapDomain_splitTorusCoordinateMap_iff_isDiag`). The `2m`
diagonal entries have pairwise distinct weights, so maximality on geometric fibers follows from
`TauCeti.SplitMaximalTorus.ofDiagonalPoints`. For `m = 0` the group is `𝔾ₘ`, embedded by the
multiplier, and the torus is the whole group.

## Main declarations

In the namespace `TauCeti.SymplecticSimilitude`:

* `weightEquiv`: the identification of `Xₘ` with the character lattice of the split torus of rank
  `m + 1`.
* `weightCoordinateIso`: the corresponding isomorphism of coordinate Hopf algebras.
* `splitTorusCoordinateMap`: the coordinate morphism `O(GSp₂ₘ) → O(𝔾ₘ^{m+1})` of the diagonal
  torus, with `splitTorusCoordinateMap_surjective` and its values
  `splitTorusCoordinateMap_matrixCoord` and `splitTorusCoordinateMap_multiplierCoord` on the matrix
  coordinates and on the multiplier. The values on single matrix coordinates are
  `splitTorusCoordinateMap_matrixCoord_castAdd`, `splitTorusCoordinateMap_matrixCoord_addNat` and
  `splitTorusCoordinateMap_matrixCoord_of_ne`.
* `coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap`: the torus on points.
* `splitMaximalTorus`: the diagonal torus as a `TauCeti.SplitMaximalTorus` of `GSp₂ₘ`.

## References

* H. Yu, *Number of irreducible ℓ-adic local systems on a curve*, arXiv:1807.04659v5, §7.1,
  equation (7.1.1) and Remark 7.1.1, for the torus coordinates of `GSp₂ₘ`.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.SymplecticSimilitude

universe u w

/-! ### The character lattice -/

section Lattice

variable (m : ℕ)

/-- **The weight lattice of `GSp₂ₘ` as the character lattice of a split torus of rank `m + 1`**: the
coordinate `0` is the exponent of the multiplier `t`, and the coordinate `i + 1` that of `zᵢ`. -/
noncomputable def weightEquiv : Weight m ≃+ (ULift.{u} (Fin (m + 1)) →₀ ℤ) :=
  (Fin.consLinearEquiv ℤ fun _ : Fin (m + 1) ↦ ℤ).toAddEquiv.trans
    ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (m + 1))).symm.toAddEquiv.trans
      (Finsupp.domCongr Equiv.ulift.symm))

variable {m}

/-- The coordinate `0` of a weight is its multiplier exponent. -/
@[simp]
theorem weightEquiv_apply_zero (wt : Weight m) : weightEquiv.{u} m wt (ULift.up 0) = wt.1 :=
  (rfl)

/-- The coordinate `i + 1` of a weight is its exponent at `zᵢ`. -/
@[simp]
theorem weightEquiv_apply_succ (wt : Weight m) (i : Fin m) :
    weightEquiv.{u} m wt (ULift.up i.succ) = wt.2 i :=
  (rfl)

/-- The weight with a given exponent vector. -/
@[simp]
theorem weightEquiv_symm_apply (x : ULift.{u} (Fin (m + 1)) →₀ ℤ) :
    (weightEquiv.{u} m).symm x = (x (ULift.up 0), fun i ↦ x (ULift.up i.succ)) := by
  rw [AddEquiv.symm_apply_eq]
  ext ⟨k⟩
  induction k using Fin.cases with
  | zero => rw [weightEquiv_apply_zero]
  | succ i => rw [weightEquiv_apply_succ]

/-- The multiplier weight is the coordinate vector `ε₀`. -/
theorem weightEquiv_multiplierWeight :
    weightEquiv.{u} m (multiplierWeight m) = Finsupp.single (ULift.up 0) 1 := by
  ext ⟨k⟩
  induction k using Fin.cases with
  | zero => simp
  | succ i => simp

/-- The standard weight `eᵢ` is the coordinate vector `ε_{i+1}`. -/
theorem weightEquiv_standardWeight (i : Fin m) :
    weightEquiv.{u} m (standardWeight i) = Finsupp.single (ULift.up i.succ) 1 := by
  ext ⟨k⟩
  induction k using Fin.cases with
  | zero => simp
  | succ j => simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The paired weight `e_t - eᵢ` is `ε₀ - ε_{i+1}`. -/
theorem weightEquiv_pairedWeight (i : Fin m) :
    weightEquiv.{u} m (pairedWeight i) =
      Finsupp.single (ULift.up 0) 1 - Finsupp.single (ULift.up i.succ) 1 := by
  rw [← weightEquiv_multiplierWeight, ← weightEquiv_standardWeight, ← map_sub,
    ← standardWeight_add_pairedWeight i, add_sub_cancel_left]

variable {A : Type w} [CommRing A] (s : ULift.{u} (Fin (m + 1)) → Aˣ)

/-- The multiplier weight takes the value `s₀` at the torus point `s`. -/
@[simp]
theorem torusCharacter_weightEquiv_multiplierWeight :
    torusCharacter s (weightEquiv.{u} m (multiplierWeight m)) = s (ULift.up 0) := by
  rw [weightEquiv_multiplierWeight, Finsupp.coe_single, torusCharacter_single, zpow_one]

/-- The standard weight `eᵢ` takes the value `s_{i+1}` at the torus point `s`. -/
@[simp]
theorem torusCharacter_weightEquiv_standardWeight (i : Fin m) :
    torusCharacter s (weightEquiv.{u} m (standardWeight i)) = s (ULift.up i.succ) := by
  rw [weightEquiv_standardWeight, Finsupp.coe_single, torusCharacter_single, zpow_one]

/-- The paired weight `e_t - eᵢ` takes the value `s₀ / s_{i+1}` at the torus point `s`. -/
@[simp]
theorem torusCharacter_weightEquiv_pairedWeight (i : Fin m) :
    torusCharacter s (weightEquiv.{u} m (pairedWeight i)) =
      s (ULift.up 0) / s (ULift.up i.succ) := by
  rw [weightEquiv_pairedWeight, FunLike.coe_sub, Finsupp.coe_single, Finsupp.coe_single,
    torusCharacter_sub, torusCharacter_single, torusCharacter_single, zpow_one, zpow_one]

/-- The exponent vectors of the `2m` diagonal entries are pairwise distinct. -/
theorem coe_weightEquiv_letterWeight_injective :
    Function.Injective fun k : Fin (m + m) ↦
      ⇑(weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k))) :=
  DFunLike.coe_injective.comp <| (weightEquiv.{u} m).injective.comp <|
    letterWeight_injective.comp finSumFinEquiv.symm.injective

end Lattice

/-! ### The coordinate morphism -/

section Coordinate

variable (R : Type u) [CommRing R] (m : ℕ)

/-- The isomorphism of coordinate Hopf algebras `R[Xₘ] ≅ R[ℤ^{m+1}]` given by `weightEquiv`. -/
noncomputable def weightCoordinateIso :
    _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (Weight m))) ≅
      (DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin (m + 1))))).obj :=
  -- The unbundled character types keep instance search away from the bundled character groups.
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R
    (show Multiplicative (Weight m) ≃* Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ) from
      AddEquiv.toMultiplicative (weightEquiv m)))

/-- The coordinate isomorphism sends the monomial of a weight to the monomial of its exponent
vector. -/
theorem weightCoordinateIso_hom_single (wt : Weight m) (a : R) :
    (weightCoordinateIso R m).hom.hom (MonoidAlgebra.single (.ofAdd wt) a) =
      MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt)) a :=
  -- `isoMk` and `domCongrBialgEquiv` are built on `MonoidAlgebra.domCongr` by definition.
  MonoidAlgebra.domCongr_single (R := R) (AddEquiv.toMultiplicative (weightEquiv.{u} m)) _ a

/-- **The coordinate morphism of the diagonal torus of `GSp₂ₘ`** in the coordinates of the split
torus of rank `m + 1`: the coordinate morphism `diagonalTorusCoordinateMap` followed by the
identification of the character lattices. -/
noncomputable def splitTorusCoordinateMap :
    coordinateHopfAlgebra R m ⟶
      (DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin (m + 1))))).obj :=
  diagonalTorusCoordinateMap R m ≫ (weightCoordinateIso R m).hom

/-- The coordinate morphism is `diagonalTorusCoordinateMap` in split-torus coordinates. -/
theorem splitTorusCoordinateMap_def :
    splitTorusCoordinateMap R m =
      diagonalTorusCoordinateMap R m ≫ (weightCoordinateIso R m).hom :=
  (rfl)

/-- The diagonal torus is a closed subgroup of `GSp₂ₘ` over every commutative ring. -/
theorem splitTorusCoordinateMap_surjective :
    Function.Surjective (splitTorusCoordinateMap R m).hom :=
  CommHopfAlgCat.comp_iso_hom_surjective diagonalTorusCoordinateMap_surjective _

variable {R m}

/-- The diagonal torus sends the matrix coordinates to the entries of the diagonal matrix of the
characters `letterWeight`. -/
theorem splitTorusCoordinateMap_matrixCoord :
    (ConstantFormSimilitude.matrixCoord R (m + m)).map (fun x ↦
      (splitTorusCoordinateMap R m).hom
        ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom x)) =
      Matrix.diagonal fun k ↦ (MonoidAlgebra.single
        (.ofAdd (weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k)))) 1 :
          MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))) := by
  refine Matrix.ext fun i j ↦ ?_
  have h := congrArg (weightCoordinateIso R m).hom.hom
    (congrFun (congrFun (diagonalTorusCoordinateMap_matrixCoord (R := R) (g := m)) i) j)
  rw [Matrix.map_apply] at h
  rw [Matrix.map_apply, splitTorusCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.coe_comp, Function.comp_apply, h]
  obtain rfl | hij := eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    -- `exact`, since the two sides differ in the instances on the character group.
    exact weightCoordinateIso_hom_single R m _ 1
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]

/-- The diagonal torus sends the `i`-th diagonal matrix coordinate to the character `eᵢ`. -/
@[simp]
theorem splitTorusCoordinateMap_matrixCoord_castAdd (i : Fin m) :
    (splitTorusCoordinateMap R m).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.matrixCoord R (m + m) (Fin.castAdd m i) (Fin.castAdd m i))) =
      (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (standardWeight i))) 1 :
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))) := by
  have h := congrFun (congrFun (splitTorusCoordinateMap_matrixCoord (R := R) (m := m))
    (Fin.castAdd m i)) (Fin.castAdd m i)
  rwa [Matrix.map_apply, Matrix.diagonal_apply_eq, finSumFinEquiv_symm_apply_castAdd,
    letterWeight_inl] at h

/-- The diagonal torus sends the `(m + i)`-th diagonal matrix coordinate to the character
`e_t - eᵢ`. -/
@[simp]
theorem splitTorusCoordinateMap_matrixCoord_addNat (i : Fin m) :
    (splitTorusCoordinateMap R m).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.matrixCoord R (m + m) (i.addNat m) (i.addNat m))) =
      (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (pairedWeight i))) 1 :
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))) := by
  have h := congrFun (congrFun (splitTorusCoordinateMap_matrixCoord (R := R) (m := m))
    (i.addNat m)) (i.addNat m)
  rwa [Matrix.map_apply, Matrix.diagonal_apply_eq, ← Fin.natAdd_eq_addNat,
    finSumFinEquiv_symm_apply_natAdd, letterWeight_inr, Fin.natAdd_eq_addNat] at h

/-- The diagonal torus sends the matrix coordinates off the diagonal to `0`. -/
@[simp]
theorem splitTorusCoordinateMap_matrixCoord_of_ne {i j : Fin (m + m)} (hij : i ≠ j) :
    (splitTorusCoordinateMap R m).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.matrixCoord R (m + m) i j)) = 0 := by
  have h := congrFun (congrFun (splitTorusCoordinateMap_matrixCoord (R := R) (m := m)) i) j
  rwa [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij] at h

/-- The diagonal torus sends the multiplier to the character `e_t`. -/
@[simp]
theorem splitTorusCoordinateMap_multiplierCoord :
    (splitTorusCoordinateMap R m).hom
      ((ConstantFormSimilitude.coordinateMap R (m + m) (JFin m R)).hom
        (ConstantFormSimilitude.multiplierCoord R (m + m))) =
      (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m (multiplierWeight m))) 1 :
        MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ))) := by
  have h := diagonalTorusCoordinateMap_multiplier (R := R) (g := m)
  rw [ConstantFormSimilitude.multiplierCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.coe_comp, Function.comp_apply, ← ConstantFormSimilitude.multiplierCoord_def] at h
  rw [splitTorusCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp,
    Function.comp_apply, h]
  -- `exact`, since the two sides differ in the instances on the character group.
  exact weightCoordinateIso_hom_single R m _ 1

end Coordinate

/-! ### Points -/

section Points

variable {R : Type u} [CommRing R] {m : ℕ} {A : Type w} [CommRing A] [Algebra R A]
  (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ)) →ₐ[R] A))

/-- The character of `Xₘ` given by a point of the split torus takes at a weight the value of the
point at its exponent vector. -/
theorem coe_pointsMulEquiv_mapDomain_weightCoordinateIso (wt : Weight m) :
    (DiagonalizableGroup.pointsMulEquiv
      (BialgHom.mapDomain (A := A) (weightCoordinateIso R m).hom.hom t) (.ofAdd wt) : A) =
      t.ofConv (MonoidAlgebra.single (.ofAdd (weightEquiv.{u} m wt)) 1) := by
  rw [DiagonalizableGroup.pointsMulEquiv_apply, DiagonalizableGroup.charOfPoint_apply_coe,
    BialgHom.mapDomain_apply_apply, weightCoordinateIso_hom_single]
  -- The two sides differ in the instances on the character group.
  rfl

/-- The character of `Xₘ` given by a point of the split torus, as a monomial in the coordinates of
the point. -/
theorem pointsMulEquiv_mapDomain_weightCoordinateIso (wt : Weight m) :
    DiagonalizableGroup.pointsMulEquiv
      (BialgHom.mapDomain (A := A) (weightCoordinateIso R m).hom.hom t) (.ofAdd wt) =
      torusCharacter (SplitTorus.pointsMulEquiv t) (weightEquiv.{u} m wt) := by
  apply Units.ext
  rw [coe_pointsMulEquiv_mapDomain_weightCoordinateIso, ← SplitTorus.charOfPoint_weightCharacter,
    SplitTorus.weightCharacter_coe, DiagonalizableGroup.charOfPoint_apply_coe]

/-- **The diagonal torus on points**, as the diagonal similitude of a character of `Xₘ`. -/
theorem pointsMulEquiv_mapDomain_splitTorusCoordinateMap :
    pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t) =
      diagonalSimilitude R (DiagonalizableGroup.pointsMulEquiv
        (BialgHom.mapDomain (A := A) (weightCoordinateIso R m).hom.hom t)) := by
  have h : BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t =
      diagonalTorusPoints (BialgHom.mapDomain (A := A) (weightCoordinateIso R m).hom.hom t) := by
    rw [splitTorusCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]
    -- `exact`, since `CommHopfAlgCat.pointsFunctor` on a morphism is `mapPointsFunctor` only by
    -- definition, and `rw` does not see through this.
    exact (CommHopfAlgCat.mapDomain_eq_pointsFunctor_map _ (CommAlgCat.of R A) _).trans
      (mapPointsFunctor_diagonalTorusCoordinateMap_app (CommAlgCat.of R A) _)
  rw [h, pointsMulEquiv_diagonalTorusPoints]

/-- **The diagonal torus on points.** The point with coordinates `(s₀, s₁, …, sₘ)` goes to the
similitude `diag(s₁, …, sₘ, s₀/s₁, …, s₀/sₘ)` with multiplier `s₀`; the entries are the values of
the characters `letterWeight` and `multiplierWeight`. The attribute is `simp↓` so that `simp`
applies it before `BialgHom.mapDomain_apply` rewrites the left side. -/
@[simp↓]
theorem coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap :
    (pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t) :
        GL (Fin (m + m)) A × Aˣ) =
      (GeneralLinearGroup.diagonal fun k ↦ torusCharacter (SplitTorus.pointsMulEquiv t)
          (weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k))),
        SplitTorus.pointsMulEquiv t (ULift.up 0)) := by
  rw [pointsMulEquiv_mapDomain_splitTorusCoordinateMap, coe_diagonalSimilitude]
  refine congrArg₂ Prod.mk (congrArg _ (funext fun k ↦ ?_)) ?_
  · rw [diagonalTorusEntries_apply, pointsMulEquiv_mapDomain_weightCoordinateIso]
  · rw [pointsMulEquiv_mapDomain_weightCoordinateIso, torusCharacter_weightEquiv_multiplierWeight]

/-- The matrix of a point of the diagonal torus is the diagonal matrix with entries the values of
the characters `letterWeight`. -/
theorem fst_pointsMulEquiv_mapDomain_splitTorusCoordinateMap :
    (pointsMulEquiv R m A (BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom t) :
        GL (Fin (m + m)) A × Aˣ).1 =
      GeneralLinearGroup.diagonal fun k ↦ torusCharacter (SplitTorus.pointsMulEquiv t)
        (weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k))) :=
  congrArg Prod.fst (coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap t)

/-- **The points of the diagonal torus of `GSp₂ₘ`** are the similitudes with a diagonal matrix, over
every commutative ring. -/
theorem mem_range_mapDomain_splitTorusCoordinateMap_iff_isDiag
    (p : WithConv (coordinateHopfAlgebra R m →ₐ[R] A)) :
    p ∈ (BialgHom.mapDomain (A := A) (splitTorusCoordinateMap R m).hom).range ↔
      ((pointsMulEquiv R m A p : GL (Fin (m + m)) A × Aˣ).1 :
        Matrix (Fin (m + m)) (Fin (m + m)) A).IsDiag := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [fst_pointsMulEquiv_mapDomain_splitTorusCoordinateMap,
      GeneralLinearGroup.coe_diagonal_apply]
    exact isDiag_diagonal _
  · intro hp
    obtain ⟨x, hx⟩ := mem_range_diagGL_iff.mpr hp
    let c : Aˣ := (pointsMulEquiv R m A p : GL (Fin (m + m)) A × Aˣ).2
    have hpair (i : Fin m) : x (Fin.castAdd m i) * x (i.addNat m) = c := by
      refine (mk_diagonal_mem_pointsSubgroup_iff (R := R)).mp ?_ i
      rw [hx]
      exact (pointsMulEquiv R m A p).property
    -- The torus point with coordinates `(c, x₁, …, xₘ)`.
    let s : ULift.{u} (Fin (m + 1)) → Aˣ := fun k ↦
      (Fin.cons c (fun i ↦ x (Fin.castAdd m i)) : Fin (m + 1) → Aˣ) k.down
    have hs0 : s (ULift.up 0) = c := rfl
    have hs (i : Fin m) : s (ULift.up i.succ) = x (Fin.castAdd m i) := rfl
    refine ⟨(SplitTorus.pointsMulEquiv (R := R) (A := A)).symm s,
      (pointsMulEquiv R m A).injective (Subtype.ext ?_)⟩
    rw [coe_pointsMulEquiv_mapDomain_splitTorusCoordinateMap, MulEquiv.apply_symm_apply]
    refine Prod.ext ?_ hs0
    refine Eq.trans (b := GeneralLinearGroup.diagonal x) ?_ hx
    refine congrArg (GeneralLinearGroup.diagonal : (Fin (m + m) → Aˣ) →* _) (funext fun k ↦ ?_)
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
    · rw [Equiv.symm_apply_apply, letterWeight_inl, torusCharacter_weightEquiv_standardWeight, hs,
        finSumFinEquiv_apply_left]
    · rw [Equiv.symm_apply_apply, letterWeight_inr, torusCharacter_weightEquiv_pairedWeight, hs,
        hs0, ← hpair i, mul_div_cancel_left, finSumFinEquiv_apply_right, Fin.natAdd_eq_addNat]

end Points

/-! ### The split maximal torus -/

section Maximal

variable (R : Type u) [CommRing R] (m : ℕ)

/-- **The diagonal torus is a split maximal torus of `GSp₂ₘ`**, of rank `m + 1`, over every
commutative ring. -/
noncomputable def splitMaximalTorus : SplitMaximalTorus R (coordinateHopfAlgebra R m) (m + 1) :=
  SplitMaximalTorus.ofDiagonalPoints (splitTorusCoordinateMap R m)
    (splitTorusCoordinateMap_surjective R m)
    (fun k _ _ ↦ (MonoidHom.fst (GL (Fin (m + m)) k) kˣ).comp
      ((pointsSubgroup R m k).subtype.comp (pointsMulEquiv R m k).toMonoidHom))
    (fun k ↦ ⇑(weightEquiv.{u} m (letterWeight (finSumFinEquiv.symm k))))
    coe_weightEquiv_letterWeight_injective
    (fun _ _ _ t ↦ fst_pointsMulEquiv_mapDomain_splitTorusCoordinateMap t)
    (fun _ _ _ _ p hp ↦ (mem_range_mapDomain_splitTorusCoordinateMap_iff_isDiag p).mpr hp)

/-- The coordinate map of the chosen torus of `GSp₂ₘ` is restriction of functions to the diagonal
torus. -/
@[simp]
theorem splitMaximalTorus_coordinateMap :
    (splitMaximalTorus R m).coordinateMap = splitTorusCoordinateMap R m :=
  SplitMaximalTorus.ofDiagonalPoints_coordinateMap _ _ _ _ _ _ _

end Maximal

end TauCeti.SymplecticSimilitude
