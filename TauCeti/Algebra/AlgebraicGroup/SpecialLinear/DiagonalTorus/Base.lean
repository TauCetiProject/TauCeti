/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.RootDatum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive

/-!
# The simple roots of the special linear group

The roots `ε_i - ε_(i+1)` form the Bourbaki-numbered base of the diagonal root datum of
`SL_{r+1}`. Its Cartan matrix is `CartanMatrix.A r`, and its positive roots are precisely
`ε_a - ε_b` with `a < b`. This fixes the choice of positive roots corresponding to upper
triangular matrices, for use in the standard Borel and Weyl-group descriptions.

Under `diagonalRootDatumEquiv`, this base corresponds to `DynkinType.typeASimplyConnectedBase`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate I.
* J. S. Milne, *Algebraic Groups* (2017), §21, Example 21.2.
-/

public section

namespace TauCeti.SpecialLinear

open DynkinType

universe u

/-- The root index of the `i`-th simple root `ε_i - ε_(i+1)` of `SL_{r+1}`. -/
def diagonalSimpleRootIndex (r : ℕ) (i : Fin r) :
    SplitTorus.CoordinateRootIndex (Fin (r + 1)) :=
  ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ.ne⟩

@[simp] theorem diagonalSimpleRootIndex_fst (r : ℕ) (i : Fin r) :
    (diagonalSimpleRootIndex r i).val.1 = i.castSucc := (rfl)

@[simp] theorem diagonalSimpleRootIndex_snd (r : ℕ) (i : Fin r) :
    (diagonalSimpleRootIndex r i).val.2 = i.succ := (rfl)

/-- The consecutive-root indexing is injective. -/
theorem diagonalSimpleRootIndex_injective (r : ℕ) :
    Function.Injective (diagonalSimpleRootIndex r) := by
  intro i j h
  exact Fin.castSucc_injective r (congrArg (fun p => p.val.1) h)

/-- The Bourbaki base of the diagonal root datum of `SL_{r+1}`. -/
noncomputable def diagonalRootBase (r : ℕ) : (diagonalRootDatum.{u} r).Base :=
  (typeASimplyConnectedBase r).map (diagonalRootDatumEquiv r)

/-- The base consists exactly of the consecutive coordinate differences. -/
@[simp] theorem mem_diagonalRootBase_support (r : ℕ)
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    p ∈ (diagonalRootBase.{u} r).support ↔ ∃ i : Fin r, diagonalSimpleRootIndex r i = p := by
  classical
  simp only [diagonalRootBase, RootPairing.Base.support_map_eq, Finset.mem_image,
    mem_typeASimplyConnectedBase_support, diagonalRootDatumEquiv_indexEquiv]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    have he : k = typeASimpleIndex r ⟨k, hk⟩ := Fin.ext (by simp)
    calc
      _ = (typeAIndexEquiv r).symm (typeASimpleIndex r ⟨k, hk⟩) := by
        rw [typeAIndexEquiv_symm_typeASimpleIndex]
        exact Subtype.ext (by simp [diagonalSimpleRootIndex])
      _ = (typeAIndexEquiv r).symm k := congrArg _ he.symm
  · rintro ⟨i, rfl⟩
    exact ⟨typeASimpleIndex r i, by simp, by
      rw [typeAIndexEquiv_symm_typeASimpleIndex]
      exact Subtype.ext (by simp [diagonalSimpleRootIndex])⟩

/-- The support is the image of the Bourbaki simple-root indexing. -/
theorem diagonalRootBase_support (r : ℕ) :
    (diagonalRootBase.{u} r).support = simpleSupport (diagonalSimpleRootIndex_injective r) := by
  ext p
  rw [mem_diagonalRootBase_support, mem_simpleSupport]

/-- The simple-root pairings are the entries of the type-`A_r` Cartan matrix. -/
theorem diagonalRootDatum_pairing_diagonalSimpleRootIndex (r : ℕ) (i j : Fin r) :
    (diagonalRootDatum.{u} r).pairing (diagonalSimpleRootIndex r i)
      (diagonalSimpleRootIndex r j) = CartanMatrix.A r i j := by
  simp only [diagonalRootDatum_pairing_apply, diagonalSimpleRootIndex_fst,
    diagonalSimpleRootIndex_snd, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- The diagonal root datum of `SL_{r+1}` with its consecutive-root base has Cartan type `A_r`. -/
theorem hasCartanType_diagonalRootDatum (r : ℕ) :
    HasCartanType (diagonalRootDatum.{u} r) (diagonalRootBase r) (.A r) :=
  hasCartanType_of_pairing_eq (diagonalSimpleRootIndex_injective r)
    (diagonalRootBase_support r) fun i j => by
      simpa using diagonalRootDatum_pairing_diagonalSimpleRootIndex.{u} r i j

/-- A root of the diagonal torus of `SL_{r+1}` is positive exactly when its row index is
smaller than its column index. -/
@[simp] theorem diagonalRootBase_isPos_iff (r : ℕ)
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    (diagonalRootBase.{u} r).IsPos p ↔ p.val.1 < p.val.2 := by
  have h := (typeASimplyConnectedBase r).isPos_map_iff (diagonalRootDatumEquiv.{u} r)
    (typeAIndexEquiv r p)
  rw [diagonalRootDatumEquiv_indexEquiv, Equiv.symm_apply_apply] at h
  exact h.trans (isPos_typeAIndexEquiv_iff p)

end TauCeti.SpecialLinear
