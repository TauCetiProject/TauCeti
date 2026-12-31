/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Reductive

/-!
# The absolute root datum of `GSp₂ₘ`

Let `k` be a field, of any characteristic. The absolute root datum of `GSp₂ₘ` for its diagonal torus
is `TauCeti.SymplecticSimilitude.splitRootDatum`, the root datum `TauCeti.gspRootDatum` with its
weights written as the characters `ℤ^{m+1}` of the diagonal torus, with the base
`TauCeti.SymplecticSimilitude.splitBase`. The absolute Galois group acts trivially.

## Main definitions

* `TauCeti.SymplecticSimilitude.absoluteRootData`: the absolute root datum of `GSp₂ₘ`.

## Main results

* `TauCeti.SymplecticSimilitude.galoisAction_absoluteRootData`: the Galois action is trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.SymplecticSimilitude

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- The reflection in a root of `GSp₂ₘ` is induced by a rational point normalizing the diagonal
torus. -/
private theorem exists_mem_weylGroup_reflection (p : GLSymplecticFin.RootSubgroupIndex m) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin (m + 1)) →₀ ℤ)),
      w ∈ BialgHom.weylGroup (splitMaximalTorus k m).coordinateMap.hom
        (splitMaximalTorus k m).surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd ((splitRootDatum.{u} m).reflection p x) :=
  ⟨_, (rootGroups k m).reflection_mem_weylGroup p, fun x ↦ by
    rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
      ← Multiplicative.ofAdd_smul, RootPairing.Equiv.reflection_smul]⟩

/-- **The absolute root datum of `GSp₂ₘ`** over a field, for the diagonal torus, with the standard
base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
      (GLSymplecticFin.RootSubgroupIndex m) (ULift.{u} (Fin (m + 1)) →₀ ℤ)
      ((ULift.{u} (Fin m) → ℤ) × ℤ) :=
  .ofSplit (by
      rw [← finiteTypeCoordinateHopfAlgebra_eq_of]
      exact (reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra k
        m).reductiveCommHopfAlgProperty)
    (splitMaximalTorus k m) (splitRootDatum m) (splitBase m)
    (by exact (rootGroups k m).nontrivialAdjointWeights_eq_range_root.symm)
    (by exact fun p _ ↦ exists_mem_weylGroup_reflection k m p)

/-- The torus of the absolute root datum is the diagonal torus. -/
@[simp]
theorem torus_absoluteRootData :
    (absoluteRootData k m).torus = (splitMaximalTorus k m).definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is that of `GSp₂ₘ` on the characters of the diagonal
torus. -/
@[simp]
theorem rootDatum_absoluteRootData : (absoluteRootData k m).rootDatum = splitRootDatum m :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_absoluteRootData : (absoluteRootData k m).base = splitBase m :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the diagonal torus over the algebraic closure are identified with the weight
lattice by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData :
    (absoluteRootData k m).characterEquiv =
      (splitMaximalTorus k m).characterEquiv
        (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData : (absoluteRootData k m).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- **The absolute Galois group acts trivially on the based root datum of `GSp₂ₘ`.** -/
@[simp]
theorem galoisAction_absoluteRootData : (absoluteRootData k m).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the diagonal torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData : (absoluteRootData k m).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData : (absoluteRootData k m).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

end TauCeti.SymplecticSimilitude
