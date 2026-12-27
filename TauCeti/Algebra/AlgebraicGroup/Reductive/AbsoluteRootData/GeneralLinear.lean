/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint

/-!
# The absolute root datum of the general linear group

Let `k` be a field. The absolute root datum of `GL_{n+1}` for its diagonal torus has weight lattice
`ℤ^{n+1}`, the characters of the diagonal torus, and roots `e_i - e_j` for `i ≠ j`; its base
consists of the roots `e_i - e_{i+1}`. The absolute Galois group acts trivially.

The dual root datum is isomorphic to the root datum itself, compatibly with the bases, by
`TauCeti.GeneralLinear.diagonalRootDatumEquivFlip`. The group `GL_0` is trivial, and is covered by
`TauCeti.AbsoluteRootData.ofTorus`.

## Main definitions

* `TauCeti.GeneralLinear.absoluteRootData`: the absolute root datum of `GL_{n+1}`.

## Main results

* `TauCeti.GeneralLinear.galoisAction_absoluteRootData`: the Galois action is trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Example 21.2.
-/

public section

open CategoryTheory

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k]

/-- `GL_n` is reductive, with its coordinate Hopf algebra bundled by
`FiniteTypeCommHopfAlgCat.of`. -/
private theorem reductiveCommHopfAlgProperty_of (n : ℕ) : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k n)) := by
  have h : finiteTypeCoordinateHopfAlgebra k n =
      FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k n) :=
    ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj k n)
  exact h ▸ reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n

/-- The reflection in a diagonal root of `GL_n` is induced by a rational point normalizing the
diagonal torus, the permutation matrix of a transposition. -/
private theorem exists_mem_weylGroup_reflection {n : ℕ} (p : DiagonalRootIndex.{u} n) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)),
      w ∈ BialgHom.weylGroup (splitMaximalTorus k n).coordinateMap.hom
        (splitMaximalTorus k n).surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd ((diagonalRootDatum.{u} n).reflection p x) := by
  have hw := characterRelabel_mem_weylGroup_diagonalTorusCoordinateMap.{u} (R := k)
    (Equiv.swap p.val.1.down p.val.2.down)
  simp only [← splitMaximalTorus_coordinateMap] at hw
  refine ⟨_, hw, fun x ↦ ?_⟩
  rw [SplitTorus.characterRelabel_apply]
  refine congrArg Multiplicative.ofAdd (Finsupp.ext fun a ↦ ?_)
  -- The transposition of the lifted coordinates is the lift of the transposition.
  have hswap : (Equiv.ulift.{u}.symm.permCongr (Equiv.swap p.val.1.down p.val.2.down)).symm =
      Equiv.swap p.val.1 p.val.2 := by
    rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans, Equiv.symm_swap]
    -- Both sides are the transposition of `ULift.up i` and `ULift.up j`, by eta for `ULift`.
    rfl
  rw [diagonalRootDatum_reflection_apply, Finsupp.equivMapDomain_apply, toAdd_ofAdd, hswap]

/-- **The absolute root datum of `GL_{n+1}`** over a field, for the diagonal torus, with the
standard base. -/
@[expose]
noncomputable def absoluteRootData (n : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (DiagonalRootIndex.{u} (n + 1)) (ULift.{u} (Fin (n + 1)) →₀ ℤ)
      (ULift.{u} (Fin (n + 1)) → ℤ) :=
  .ofSplit (by exact reductiveCommHopfAlgProperty_of k (n + 1)) (splitMaximalTorus k (n + 1))
    (diagonalRootDatum (n + 1)) (diagonalRootBase n)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ exists_mem_weylGroup_reflection k p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torus = (splitMaximalTorus k (n + 1)).definingIdeal := (rfl)

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).rootDatum = diagonalRootDatum (n + 1) := (rfl)

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).base = diagonalRootBase n := (rfl)

/-- **The absolute Galois group acts trivially on the based root datum of `GL_{n+1}`.** -/
@[simp]
theorem galoisAction_absoluteRootData (n : ℕ) : (absoluteRootData k n).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

end TauCeti.GeneralLinear
