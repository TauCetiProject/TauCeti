/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Basic
public import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# Coordinate roots for the diagonal torus in the general linear group

This file specializes `SplitTorus.coordinateRootDatum` to the coordinate lattice
`ULift (Fin n)`. Its roots and coroots are the vectors `e_i - e_j`, and reflections transpose the
two coordinates indexed by the reflecting root.

The construction supplies the expected coordinate root datum and proves that each of its roots,
viewed as a multiplicative character, occurs among the nontrivial adjoint weights of `GL_n`.
Only this inclusion into `Derivation.nontrivialAdjointWeights` is proved here; the converse
identification with the packaged root set is proved in `GeneralLinear.Root.Adjoint`.

The character and cocharacter lattices are the established split-torus coordinate models

```text
X*(T) = ULift (Fin n) →₀ ℤ,    X_*(T) = ULift (Fin n) → ℤ.
```

## Main declarations

* `TauCeti.GeneralLinear.DiagonalRootIndex`: ordered off-diagonal coordinate pairs.
* `TauCeti.GeneralLinear.diagonalRoot` and `diagonalCoroot`: the vectors `e_i - e_j`, defined for
  arbitrary pairs of matrix indices.
* `TauCeti.GeneralLinear.diagonalRootDatum`: the coordinate-difference root datum specialized to
  the diagonal torus lattice of `GL_n`.
* `TauCeti.GeneralLinear.diagonalRootDatum_pairing_apply`: the closed Cartan-integer formula.
* `TauCeti.GeneralLinear.diagonalRootDatum_coroot'_apply`: the coroot of `e_i - e_j` evaluates a
  character on the difference of its `i`-th and `j`-th coordinates.
* `TauCeti.GeneralLinear.diagonalRootDatum_root'_apply`: the root `e_i - e_j` evaluates a
  cocharacter on the difference of its `i`-th and `j`-th coordinates.
* `TauCeti.GeneralLinear.mem_corootSpan_diagonalRootDatum_iff`: the coroot lattice consists of the
  cocharacters with coordinate sum `0`.
* `TauCeti.GeneralLinear.isTorsionFree_quotient_rootSpan_flip_diagonalRootDatum`: the cocharacter
  lattice has no torsion modulo the coroot lattice.
* `TauCeti.GeneralLinear.mem_corootKer_diagonalRootDatum_iff`: the characters killed by every
  coroot are the constant ones, the powers of the determinant.
* `TauCeti.GeneralLinear.mem_corootKer_flip_diagonalRootDatum_iff`: the cocharacters killed by
  every root are the constant ones, the cocharacters of the centre.
* `TauCeti.GeneralLinear.diagonalRootDatum_toLinearMap_apply_one`: the pairing of a character with
  `(1, …, 1)` is the sum of its coordinates, its central character.
* `TauCeti.GeneralLinear.diagonalRootDatum_reflection_apply` and
  `diagonalRootDatum_coreflection_apply`: reflections transpose arbitrary character and
  cocharacter coordinates.
* `TauCeti.GeneralLinear.diagonalRootDatum_reflectionPerm`: reflections act by simultaneous
  coordinate transposition on the two indices.
* `TauCeti.GeneralLinear.ofAdd_root_mem_nontrivialAdjointWeights`: every packaged root occurs as
  a nontrivial adjoint weight.
* `TauCeti.GeneralLinear.diagonalCorootCocharacter`: the genuine split-torus cocharacter with a
  prescribed coordinate coroot.
* `TauCeti.GeneralLinear.pairing_matrixUnitWeight_diagonalCorootCocharacter`: evaluation of a
  matrix-unit weight on such a cocharacter agrees with the root-datum pairing.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and Section 21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 16.1 and 26.3.
-/

public section

open Set Function

namespace TauCeti.GeneralLinear

universe u

noncomputable section

/-- Ordered pairs of distinct lifted matrix coordinates indexing the packaged roots. -/
abbrev DiagonalRootIndex (n : ℕ) :=
  SplitTorus.CoordinateRootIndex (ULift.{u} (Fin n))

/-- The character-lattice vector `e_i - e_j`, defined for arbitrary matrix indices. -/
noncomputable def diagonalRoot {n : ℕ} (i j : Fin n) : ULift.{u} (Fin n) →₀ ℤ :=
  Multiplicative.toAdd (matrixUnitWeight i j)

/-- The cocharacter-lattice vector `e_i - e_j`, defined for arbitrary matrix indices. -/
noncomputable def diagonalCoroot {n : ℕ} (i j : Fin n) : ULift.{u} (Fin n) → ℤ :=
  ⇑(diagonalRoot i j)

/-- Evaluation of a diagonal root at a torus coordinate. -/
@[simp]
theorem diagonalRoot_apply {n : ℕ} (i j : Fin n) (a : ULift.{u} (Fin n)) :
    diagonalRoot i j a =
      (if a = ULift.up i then 1 else 0) - (if a = ULift.up j then 1 else 0) :=
  toAdd_matrixUnitWeight_apply i j a

/-- Evaluation of a diagonal coroot at a torus coordinate. -/
@[simp]
theorem diagonalCoroot_apply {n : ℕ} (i j : Fin n) (a : ULift.{u} (Fin n)) :
    diagonalCoroot i j a =
      (if a = ULift.up i then 1 else 0) - (if a = ULift.up j then 1 else 0) := by
  rw [diagonalCoroot, diagonalRoot_apply]

/-- A diagonal coroot is the function underlying the corresponding diagonal root. -/
theorem coe_diagonalRoot {n : ℕ} (i j : Fin n) :
    ⇑(diagonalRoot i j : ULift.{u} (Fin n) →₀ ℤ) = diagonalCoroot i j :=
  by rw [diagonalCoroot]

/-- A diagonal root is the corresponding root of the coordinate root datum. -/
theorem diagonalRoot_eq_coordinateRoot {n : ℕ} (i j : Fin n) :
    diagonalRoot i j = SplitTorus.coordinateRoot (ULift.up i) (ULift.up j) := by
  ext x
  rw [diagonalRoot_apply, SplitTorus.coordinateRoot_apply]
  split_ifs <;> rfl

/-- A diagonal coroot is the corresponding coroot of the coordinate root datum. -/
theorem diagonalCoroot_eq_coordinateCoroot {n : ℕ} (i j : Fin n) :
    diagonalCoroot i j = SplitTorus.coordinateCoroot (ULift.up i) (ULift.up j) := by
  ext x
  rw [diagonalCoroot_apply, SplitTorus.coordinateCoroot_apply]
  split_ifs <;> rfl

/-- The coordinate root datum on the diagonal split-torus lattices of `GL_n`.

This package is constructed directly from the coordinate differences. The theorem
`ofAdd_root_mem_nontrivialAdjointWeights` proves that its roots are adjoint weights; the converse
classification is `mem_nontrivialAdjointWeights_iff_exists_diagonalRoot` in
`GeneralLinear.Root.Adjoint`. -/
noncomputable def diagonalRootDatum (n : ℕ) :
    RootDatum (DiagonalRootIndex n) (ULift.{u} (Fin n) →₀ ℤ) (ULift.{u} (Fin n) → ℤ) :=
  SplitTorus.coordinateRootDatum (ULift.{u} (Fin n))

/-- The diagonal root datum is the coordinate root datum on the universe-lifted indices. -/
theorem diagonalRootDatum_eq_coordinateRootDatum (n : ℕ) :
    diagonalRootDatum.{u} n = SplitTorus.coordinateRootDatum (ULift.{u} (Fin n)) :=
  -- `(rfl)` opts out of exporting the definitional equality, so the definition can remain opaque
  -- while this theorem provides the downstream rewriting interface.
  (rfl)

/-- The underlying bilinear map is the split-torus character--cocharacter dot pairing. -/
@[simp]
theorem diagonalRootDatum_toLinearMap (n : ℕ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).toLinearMap =
      SplitTorus.dotPairing := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_toLinearMap]

/-- The roots of `diagonalRootDatum` are the matrix-coordinate differences `e_i - e_j`. -/
@[simp]
theorem diagonalRootDatum_root {n : ℕ} (p : DiagonalRootIndex n) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).root p =
      diagonalRoot p.val.1.down p.val.2.down := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_root]
  ext a
  rw [SplitTorus.coordinateRoot_apply, diagonalRoot_apply]
  rw [ULift.up_down, ULift.up_down]
  split_ifs <;> rfl

/-- The coroots of `diagonalRootDatum` are the matrix-coordinate differences `e_i - e_j`. -/
@[simp]
theorem diagonalRootDatum_coroot {n : ℕ} (p : DiagonalRootIndex n) :
    (diagonalRootDatum n : RootDatum _ _ (ULift.{u} (Fin n) → ℤ)).coroot p =
      diagonalCoroot p.val.1.down p.val.2.down := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_coroot]
  ext a
  rw [SplitTorus.coordinateCoroot_apply, diagonalCoroot_apply]
  rw [ULift.up_down, ULift.up_down]
  split_ifs <;> rfl

/-- The root-datum pairing is the split-torus dot product on diagonal root and coroot vectors.
This bridge is not a simp lemma; `diagonalRootDatum_pairing_apply` is the normal form. -/
theorem diagonalRootDatum_pairing {n : ℕ} (p q : DiagonalRootIndex n) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).pairing p q =
      SplitTorus.dotPairing (σ := ULift.{u} (Fin n))
        (diagonalRoot p.val.1.down p.val.2.down)
        (diagonalCoroot q.val.1.down q.val.2.down) := by
  rw [← RootPairing.root_coroot_eq_pairing, diagonalRootDatum_root,
    diagonalRootDatum_coroot, diagonalRootDatum_toLinearMap]

open Classical in
/-- Closed formula for the Cartan integers of the diagonal coordinate root datum. -/
@[simp]
theorem diagonalRootDatum_pairing_apply {n : ℕ} (p q : DiagonalRootIndex n) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).pairing p q =
      (if p.val.1 = q.val.1 then 1 else 0) - (if p.val.1 = q.val.2 then 1 else 0) -
        ((if p.val.2 = q.val.1 then 1 else 0) - (if p.val.2 = q.val.2 then 1 else 0)) := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_pairing_apply]
  split_ifs <;> rfl

/-- The coroot of the diagonal root indexed by `p = (i, j)` evaluates a character `x` to the
difference `x i - x j` of two of its coordinates.

Not `@[simp]`: `RootPairing.coroot'` is an `abbrev`, so `simp` would unfold the left-hand side
before this lemma could fire. -/
theorem diagonalRootDatum_coroot'_apply {n : ℕ} (p : DiagonalRootIndex.{u} n)
    (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).coroot' p x =
      x p.val.1 - x p.val.2 := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_coroot'_apply]

/-- The root `e_i - e_j` indexed by `p = (i, j)` evaluates a cocharacter `y` to the difference
`y i - y j` of two of its coordinates. -/
@[simp]
theorem diagonalRootDatum_root'_apply {n : ℕ} (p : DiagonalRootIndex.{u} n)
    (y : ULift.{u} (Fin n) → ℤ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).root' p y =
      y p.val.1 - y p.val.2 := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_root'_apply]

/-- **The coroot lattice of `GL_n`** consists of the cocharacters with coordinate sum `0`. -/
theorem mem_corootSpan_diagonalRootDatum_iff {n : ℕ} {x : ULift.{u} (Fin n) → ℤ} :
    x ∈ (diagonalRootDatum n).corootSpan ℤ ↔ ∑ i, x i = 0 := by
  rw [diagonalRootDatum_eq_coordinateRootDatum, SplitTorus.mem_corootSpan_coordinateRootDatum_iff]

/-- The cocharacter lattice of `GL_n` has no torsion modulo the coroot lattice. -/
instance isTorsionFree_quotient_rootSpan_flip_diagonalRootDatum (n : ℕ) :
    Module.IsTorsionFree ℤ
      ((ULift.{u} (Fin n) → ℤ) ⧸ (diagonalRootDatum.{u} n).flip.rootSpan ℤ) := by
  rw [RootPairing.rootSpan_flip]
  refine Submodule.isTorsionFree_quotient_iff.mpr fun m x hm hx ↦ ?_
  rw [mem_corootSpan_diagonalRootDatum_iff] at hx ⊢
  simpa [← Finset.mul_sum, hm.ne_zero] using hx

/-- **The characters of `GL_n` killed by every coroot are the constant ones**, the powers of the
determinant. -/
theorem mem_corootKer_diagonalRootDatum_iff {n : ℕ} {x : ULift.{u} (Fin n) →₀ ℤ} :
    x ∈ (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).corootKer ↔
      ∀ i j, x i = x j := by
  simp only [RootPairing.mem_corootKer, diagonalRootDatum_coroot'_apply, sub_eq_zero]
  refine ⟨fun h i j ↦ ?_, fun h p ↦ h _ _⟩
  rcases eq_or_ne i j with rfl | hij
  exacts [rfl, h ⟨(i, j), hij⟩]

/-- **The cocharacters of `GL_n` killed by every root are the constant ones**, the cocharacters of
the centre. -/
theorem mem_corootKer_flip_diagonalRootDatum_iff {n : ℕ} {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).flip.corootKer ↔
      ∀ i j, y i = y j := by
  simp only [RootPairing.mem_corootKer, RootPairing.coroot', RootPairing.flip_toLinearMap,
    LinearMap.flip_flip, RootPairing.flip_coroot]
  refine ⟨fun h i j ↦ ?_, fun h p ↦ ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact sub_eq_zero.mp ((diagonalRootDatum_root'_apply ⟨(i, j), hij⟩ y).symm.trans (h _))
  · rw [← RootPairing.root', diagonalRootDatum_root'_apply, h p.val.1 p.val.2, sub_self]

/-- **The central character of a weight of `GL_n` is the sum of its coordinates**: the pairing of
`x` with the cocharacter `(1, …, 1)`. -/
theorem diagonalRootDatum_toLinearMap_apply_one {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).toLinearMap x 1 = ∑ i, x i := by
  simp [SplitTorus.dotPairing_apply, Finsupp.sum_fintype]

/-- The index of the root obtained by applying the reflection in the root indexed by `p` to the
root indexed by `q`: both entries of `q` are transposed by `Equiv.swap p.1.1 p.1.2`. -/
noncomputable def diagonalReflectionIndex {n : ℕ} (p q : DiagonalRootIndex n) :
    DiagonalRootIndex n :=
  SplitTorus.coordinatePermRootIndex (Equiv.swap p.val.1 p.val.2) q

open Classical in
/-- The two entries of `diagonalReflectionIndex p q` are the corresponding coordinate swaps. -/
@[simp]
theorem diagonalReflectionIndex_coe {n : ℕ} (p q : DiagonalRootIndex n) :
    (diagonalReflectionIndex p q).val =
      ((Equiv.swap p.val.1 p.val.2) q.val.1, (Equiv.swap p.val.1 p.val.2) q.val.2) := by
  rw [diagonalReflectionIndex, SplitTorus.coordinatePermRootIndex_coe]

/-- The reflection associated to a root acts on indices by transposing both coordinates. -/
@[simp]
theorem diagonalRootDatum_reflectionPerm {n : ℕ} (p q : DiagonalRootIndex n) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).reflectionPerm p q =
      diagonalReflectionIndex p q := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_reflectionPerm,
    diagonalReflectionIndex]

/-- Reflection in the diagonal root indexed by `p` precomposes an arbitrary character with the
corresponding coordinate transposition. -/
@[simp]
theorem diagonalRootDatum_reflection_apply {n : ℕ} (p : DiagonalRootIndex n)
    (x : ULift.{u} (Fin n) →₀ ℤ) (a : ULift.{u} (Fin n)) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).reflection p x a =
      x ((Equiv.swap p.val.1 p.val.2) a) := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_reflection_apply]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Coreflection in the diagonal root indexed by `p` precomposes an arbitrary cocharacter with the
corresponding coordinate transposition. -/
@[simp]
theorem diagonalRootDatum_coreflection_apply {n : ℕ} (p : DiagonalRootIndex n)
    (x : ULift.{u} (Fin n) → ℤ) (a : ULift.{u} (Fin n)) :
    (diagonalRootDatum n : RootDatum _ _ (ULift.{u} (Fin n) → ℤ)).coreflection p x a =
      x ((Equiv.swap p.val.1 p.val.2) a) := by
  rw [diagonalRootDatum, SplitTorus.coordinateRootDatum_coreflection_apply]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- The diagonal coordinate root datum is reduced. -/
instance isReduced_diagonalRootDatum (n : ℕ) :
    (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).IsReduced := by
  rw [diagonalRootDatum]
  infer_instance

/-- A diagonal root, viewed multiplicatively, is the corresponding matrix-unit weight. -/
@[simp]
theorem ofAdd_diagonalRoot {n : ℕ} (i j : Fin n) :
    Multiplicative.ofAdd (diagonalRoot i j : ULift.{u} (Fin n) →₀ ℤ) =
      matrixUnitWeight i j :=
  ofAdd_toAdd _

/-- Every root in the diagonal coordinate root datum occurs as a nontrivial adjoint weight of
`GL_n`. This is the proved inclusion from the packaged root set into the adjoint weight set. -/
theorem ofAdd_root_mem_nontrivialAdjointWeights {k : Type u} [CommRing k] [Nontrivial k] {n : ℕ}
    (p : DiagonalRootIndex n) :
    Multiplicative.ofAdd
        ((diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).root p) ∈
      Derivation.nontrivialAdjointWeights
        (diagonalTorusCoordinateMap (R := k) (N := n)).hom := by
  rw [diagonalRootDatum_root, ofAdd_diagonalRoot]
  rcases p with ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩
  exact matrixUnitWeight_mem_nontrivialAdjointWeights (k := k)
    (fun h ↦ hij (congrArg ULift.up h))

/-- The genuine cocharacter whose coordinate vector is the coroot `e_i - e_j`. -/
noncomputable def diagonalCorootCocharacter {n : ℕ} (i j : Fin n) :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ :=
  SplitTorus.cocharEquiv.symm (diagonalCoroot i j)

/-- The coordinates of `diagonalCorootCocharacter i j` are the coroot `e_i - e_j`. -/
@[simp]
theorem cocharEquiv_diagonalCorootCocharacter {n : ℕ} (i j : Fin n) :
    SplitTorus.cocharEquiv (diagonalCorootCocharacter i j :
      Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ) = diagonalCoroot i j :=
  Equiv.apply_symm_apply _ _

/-- Evaluation of a matrix-unit weight on a diagonal coroot cocharacter is the pairing of the
diagonal coordinate root datum. -/
theorem pairing_matrixUnitWeight_diagonalCorootCocharacter {n : ℕ}
    (p q : DiagonalRootIndex n) :
    DiagonalizableGroup.pairing (matrixUnitWeight p.val.1.down p.val.2.down)
        (diagonalCorootCocharacter q.val.1.down q.val.2.down :
          Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative ℤ) =
      (diagonalRootDatum n : RootDatum _ (ULift.{u} (Fin n) →₀ ℤ) _).pairing p q := by
  rw [← ofAdd_diagonalRoot, SplitTorus.pairing_eq_dotPairing,
    cocharEquiv_diagonalCorootCocharacter, diagonalRootDatum_pairing]

end


end TauCeti.GeneralLinear
