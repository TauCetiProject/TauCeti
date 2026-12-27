/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.WeylGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint

/-!
# The absolute root datum of the special linear group

Let `k` be a field. The absolute root datum of `SL_{r+1}` for its diagonal torus is the diagonal
root datum of type `A_r`, whose weight lattice `ℤʳ` has the fundamental weights as coordinates,
with its standard base. The absolute Galois group acts trivially.

## Main definitions

* `TauCeti.SpecialLinear.absoluteRootData`: the absolute root datum of `SL_{r+1}`.

## Main results

* `TauCeti.SpecialLinear.galoisAction_absoluteRootData`: the Galois action is trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Example 21.2.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

/-- The reflection in a diagonal root of `SL_{r+1}` is induced by a rational point normalizing the
diagonal torus. -/
private theorem exists_mem_weylGroup_reflection {r : ℕ}
    (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      w ∈ BialgHom.weylGroup (splitMaximalTorus k r).coordinateMap.hom
        (splitMaximalTorus k r).surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd ((diagonalRootDatum.{u} r).reflection p x) := by
  have hw := diagonalPermCharacterAut_mem_weylGroup.{u} (R := k)
    ((diagonalPermMulEquivWeylGroup.{u} r).symm (RootPairing.weylGroup.ofIdx _ p))
  simp only [← splitMaximalTorus_coordinateMap] at hw
  refine ⟨_, hw, fun x ↦ ?_⟩
  rw [diagonalPermCharacterAut_ofAdd, MulEquiv.apply_symm_apply, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul]

/-- **The absolute root datum of `SL_{r+1}`** over a field, for the diagonal torus, with the
standard base. -/
@[expose]
noncomputable def absoluteRootData (r : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (r + 1)))
      (SplitTorus.CoordinateRootIndex (Fin (r + 1))) (ULift.{u} (Fin r) →₀ ℤ)
      (ULift.{u} (Fin r) → ℤ) :=
  .ofSplit (by
      rw [← finiteTypeCoordinateHopfAlgebra_eq_of]
      exact reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k (r + 1))
    (splitMaximalTorus k r) (diagonalRootDatum r) (diagonalRootBase r)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ exists_mem_weylGroup_reflection k p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).torus = (splitMaximalTorus k r).definingIdeal := (rfl)

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).rootDatum = diagonalRootDatum r := (rfl)

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).base = diagonalRootBase r := (rfl)

/-- **The absolute Galois group acts trivially on the based root datum of `SL_{r+1}`.** -/
@[simp]
theorem galoisAction_absoluteRootData (r : ℕ) : (absoluteRootData k r).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (r : ℕ) :
    (absoluteRootData k r).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

end TauCeti.SpecialLinear
