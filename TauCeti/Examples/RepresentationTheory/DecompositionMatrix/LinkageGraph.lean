/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.ComponentUnion
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Osima
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import Mathlib.Algebra.CharP.Two
import TauCeti.RepresentationTheory.AsModule

/-!
# Examples: linked characters and Osima's formula

Checks for the Brauer graph (`TauCeti.brauerLinkageGraph`) and for the hypothesis of Osima's
formula that the set of characters is a union of connected components.

* A linear character `G →* Oˣ` with trivial reduction to the residue field has decomposition
  number `1` at the trivial module (`decompositionMatrix_linear`). In residue characteristic `2`
  this applies to the trivial and the sign character of `S₃`, so these are linked, and the set `{1}`
  is not a union of components.
* For `S₃` at `p = 2` the decomposition matrix, with rows the characters `1, sgn, std` and columns
  the Brauer characters of the trivial and the two-dimensional simple module, is
  `!![1, 0; 1, 0; 0, 1]`. This matrix is entered here as data; it is not computed from the
  modules. Its linkage graph has the single edge joining `1` and `sgn`. With the character values
  at `g = 1` and at the `3`-cycles, Osima's formula holds for the component `{1, sgn}` and fails for
  `{1}`.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti.Examples.BrauerLinkageGraph

/-! ### Linear characters with the same reduction -/

section Linear

variable {O : Type*} [CommRing O] [IsLocalRing O] {G : Type*} [Group G]

/-- The reduction of a linear character `χ : G →* Oˣ` with trivial reduction is the trivial
representation. -/
theorem nonempty_equiv_trivial (χ : G →* Oˣ) (hχ : ∀ g, IsLocalRing.residue O (χ g) = 1) :
    Nonempty ((Representation.baseChange (IsLocalRing.ResidueField O)
      (Representation.ofLinearCharacter χ)).Equiv
      (Representation.trivial (IsLocalRing.ResidueField O) G (IsLocalRing.ResidueField O))) :=
  ⟨.mk (TensorProduct.AlgebraTensorModule.rid O (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)) fun g ↦ by
    ext
    simp [Representation.baseChange_apply, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
      hχ]⟩

/-- Every decomposition number at the trivial module of a linear character with trivial reduction
is `1`. -/
theorem decompositionMatrix_linear {κ : Type*} (χ : κ → G →* Oˣ)
    (hχ : ∀ c g, IsLocalRing.residue O (χ c g) = 1) (c : κ) (i : Unit) :
    decompositionMatrix (fun c ↦ Representation.ofLinearCharacter (χ c))
      (fun _ : Unit ↦ (Representation.trivial (IsLocalRing.ResidueField O) G
        (IsLocalRing.ResidueField O)).asModule) c i = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_trivial (χ c) (hχ c)
  have : IsSimpleModule (IsLocalRing.ResidueField O)[G]
      (Representation.baseChange (IsLocalRing.ResidueField O)
        (Representation.ofLinearCharacter (χ c))).asModule :=
    IsSimpleModule.congr (Representation.asModuleLinearEquivOfEquiv e)
  rw [decompositionMatrix_apply, jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
    (Representation.asModuleLinearEquivOfEquiv e), Nat.cast_one]

-- In residue characteristic `2` the trivial and the sign characters of `S₃` are linked by the
-- trivial module.
example [CharP (IsLocalRing.ResidueField O) 2] :
    (brauerLinkageGraph (fun b : Bool ↦ Representation.ofLinearCharacter
        (bif b then signLinearCharacter O (Fin 3) else 1))
      (fun _ : Unit ↦ (Representation.trivial (IsLocalRing.ResidueField O) (Equiv.Perm (Fin 3))
        (IsLocalRing.ResidueField O)).asModule)).Adj false true := by
  have h (b : Bool) (g : Equiv.Perm (Fin 3)) : IsLocalRing.residue O
      ((bif b then signLinearCharacter O (Fin 3) else 1 : Equiv.Perm (Fin 3) →* Oˣ) g) = 1 := by
    cases b
    · simp
    · rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
        simp [hg, CharTwo.neg_eq]
  rw [brauerLinkageGraph_adj]
  exact ⟨Bool.false_ne_true, (), by simp only [decompositionMatrix_linear _ h, ne_eq, one_ne_zero,
    not_false_eq_true, and_self]⟩

end Linear

/-! ### The numbers for `S₃` at `p = 2` -/

/-- The decomposition matrix of `S₃` at `p = 2`, rows `1, sgn, std`. -/
def decomp : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; 1, 0; 0, 1]

/-- The values of `1, sgn, std` at `1`, at the `3`-cycles and at the transpositions. -/
def ordinary : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, 1, -1; 2, -1, 0]

/-- The Brauer characters of `S₃` at `p = 2` on the `2`-regular classes, of `1` and of the
`3`-cycles. -/
def brauer : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 2, -1]

/-- The trivial and sign characters are linked, and the standard character is isolated. -/
theorem rowLinkageGraph_decomp_adj (c d : Fin 3) :
    decomp.rowLinkageGraph.Adj c d ↔ (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) := by
  rw [Matrix.rowLinkageGraph_adj, Fin.exists_fin_two]
  revert c d
  decide

-- `{1, sgn}` is a union of connected components.
example : ∃ 𝒞 : Set decomp.rowLinkageGraph.ConnectedComponent, ⋃ C ∈ 𝒞, C.supp = {0, 1} := by
  simp only [SimpleGraph.exists_biUnion_supp_eq_iff, rowLinkageGraph_decomp_adj,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

-- `{1}` is not a union of connected components.
example : ¬ ∃ 𝒞 : Set decomp.rowLinkageGraph.ConnectedComponent, ⋃ C ∈ 𝒞, C.supp = {0} := by
  simp only [SimpleGraph.exists_biUnion_supp_eq_iff, rowLinkageGraph_decomp_adj,
    Set.mem_singleton_iff]
  decide

-- On the `2`-regular classes the ordinary characters are given by the decomposition matrix.
example (c : Fin 3) (g : Fin 2) :
    ordinary c g.castSucc = ∑ i, decomp c i * brauer i g := by
  revert c g
  decide

/-- The projective characters `Φ i = ∑ c, decomp c i * χ c`: `1 + sgn` and `std`. -/
def projective (i : Fin 2) (x : Fin 3) : ℤ := ∑ c, decomp c i * ordinary c x

-- **Osima's formula for the component `{1, sgn}`**, whose only Brauer character is the trivial one.
example (g : Fin 2) (x : Fin 3) :
    ordinary 0 g.castSucc * ordinary 0 x + ordinary 1 g.castSucc * ordinary 1 x =
      brauer 0 g * projective 0 x := by
  revert g x
  decide

-- For the set `{1}`, which is not a union of components, the formula fails already at `g = x = 1`:
-- the left side is `1` and the right side is `2`.
example : ordinary 0 0 * ordinary 0 0 = 1 ∧ brauer 0 0 * projective 0 0 = 2 := by
  decide

end TauCeti.Examples.BrauerLinkageGraph
