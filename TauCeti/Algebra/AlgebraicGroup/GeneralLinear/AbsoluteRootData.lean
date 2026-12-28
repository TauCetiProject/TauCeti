/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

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

/-- The reflection in a diagonal root of `GL_n` is induced by a rational point normalizing the
diagonal torus, the permutation matrix of a transposition. -/
private theorem exists_mem_weylGroup_reflection {n : ℕ} (p : DiagonalRootIndex.{u} n) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)),
      w ∈ BialgHom.weylGroup (splitMaximalTorus k n).coordinateMap.hom
        (splitMaximalTorus k n).surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd ((diagonalRootDatum.{u} n).reflection p x) := by
  let w := (diagonalTorusWeylGroupMulEquivWeylGroup.{u} (R := k)).symm
    (RootPairing.weylGroup.ofIdx _ p)
  have hw := w.property
  simp only [← splitMaximalTorus_coordinateMap] at hw
  refine ⟨_, hw, fun x ↦ ?_⟩
  rw [← RootPairing.Equiv.reflection_smul, ← RootPairing.weylGroup.ofIdx_smul,
    ← MulEquiv.apply_symm_apply (diagonalTorusWeylGroupMulEquivWeylGroup.{u} (R := k))
      (RootPairing.weylGroup.ofIdx _ p), diagonalTorusWeylGroupMulEquivWeylGroup_smul, ofAdd_toAdd]

/-- **The absolute root datum of `GL_{n+1}`** over a field, for the diagonal torus, with the
standard base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData (n : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
      (DiagonalRootIndex.{u} (n + 1)) (ULift.{u} (Fin (n + 1)) →₀ ℤ)
      (ULift.{u} (Fin (n + 1)) → ℤ) :=
  .ofSplit (by
      rw [← finiteTypeCoordinateHopfAlgebra_eq_of]
      exact reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k (n + 1))
    (splitMaximalTorus k (n + 1)) (diagonalRootDatum (n + 1)) (diagonalRootBase n)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ exists_mem_weylGroup_reflection k p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torus = (splitMaximalTorus k (n + 1)).definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).rootDatum = diagonalRootDatum (n + 1) :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).base = diagonalRootBase n :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the diagonal torus over the algebraic closure are identified with the weight
lattice by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).characterEquiv =
      (splitMaximalTorus k (n + 1)).characterEquiv
        (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- **The absolute Galois group acts trivially on the based root datum of `GL_{n+1}`.** -/
@[simp]
theorem galoisAction_absoluteRootData (n : ℕ) : (absoluteRootData k n).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (n : ℕ) :
    (absoluteRootData k n).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData (n : ℕ) : (absoluteRootData k n).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

end TauCeti.GeneralLinear
