/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Over
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.Root
import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.WeylGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Reductive.Basic

/-!
# The absolute root datum of the symplectic group

Let `k` be a field, of any characteristic. The absolute root datum of `Sp₂ₘ` for its diagonal torus
is the root datum of type `Cₘ` with weight lattice `ℤᵐ` and roots `± 2eᵢ` and `± eᵢ ± eⱼ`; its base
consists of the roots `eᵢ - eᵢ₊₁` and the last long root. The absolute Galois group acts trivially.

## Main definitions

* `TauCeti.Symplectic.absoluteRootData`: the absolute root datum of `Sp₂ₘ`.

## Main results

* `TauCeti.Symplectic.galoisAction_absoluteRootData`: the Galois action is trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.Symplectic

universe u

variable (k : Type u) [Field k]

/-- `Sp₂ₘ` is reductive, with its coordinate Hopf algebra bundled by
`FiniteTypeCommHopfAlgCat.of`. -/
private theorem reductiveCommHopfAlgProperty_of (m : ℕ) : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) := by
  have h : finiteTypeCoordinateHopfAlgebra k m =
      FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m) :=
    ObjectProperty.FullSubcategory.ext (finiteTypeCoordinateHopfAlgebra_obj k m)
  exact h ▸ reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k m

/-- The reflection in a simple root of `Sp₂ₘ` is induced by a rational point normalizing the
diagonal torus. -/
private theorem exists_mem_weylGroup_reflection {m : ℕ} {p : GLSymplecticFin.RootSubgroupIndex m}
    (hp : p ∈ (diagonalRootBase.{u} m).support) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)),
      w ∈ BialgHom.weylGroup (splitMaximalTorus k m).coordinateMap.hom
        (splitMaximalTorus k m).surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd ((diagonalRootDatum.{u} m).reflection p x) := by
  refine ⟨AddEquiv.toMultiplicative ((diagonalRootDatum.{u} m).reflection p).toAddEquiv, ?_,
    fun x ↦ rfl⟩
  simp only [splitMaximalTorus_coordinateMap]
  obtain ⟨i, rfl⟩ := (mem_diagonalRootBase_support p).mp hp
  -- A simple root is a difference root, except the last one, which is long.
  by_cases h : (i : ℕ) + 1 < m
  · rw [diagonalSimpleRootIndex_of_lt i h]
    exact reflection_difference_mem_weylGroup _
  · rw [diagonalSimpleRootIndex_of_not_lt i h]
    exact reflection_positiveLong_mem_weylGroup i

/-- **The absolute root datum of `Sp₂ₘ`** over a field, for the diagonal torus, with the standard
base. -/
@[expose]
noncomputable def absoluteRootData (m : ℕ) :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
      (GLSymplecticFin.RootSubgroupIndex m) (ULift.{u} (Fin m) →₀ ℤ) (ULift.{u} (Fin m) → ℤ) :=
  .ofSplit (by exact reductiveCommHopfAlgProperty_of k m) (splitMaximalTorus k m)
    (diagonalRootDatum m) (diagonalRootBase m)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p hp ↦ exists_mem_weylGroup_reflection k hp)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData (m : ℕ) :
    (absoluteRootData k m).torus = (splitMaximalTorus k m).definingIdeal := (rfl)

/-- The root datum of the absolute root datum is the diagonal root datum. -/
@[simp]
theorem rootDatum_absoluteRootData (m : ℕ) :
    (absoluteRootData k m).rootDatum = diagonalRootDatum m := (rfl)

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData (m : ℕ) :
    (absoluteRootData k m).base = diagonalRootBase m := (rfl)

/-- **The absolute Galois group acts trivially on the based root datum of `Sp₂ₘ`.** -/
@[simp]
theorem galoisAction_absoluteRootData (m : ℕ) : (absoluteRootData k m).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData (m : ℕ) :
    (absoluteRootData k m).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

end TauCeti.Symplectic
