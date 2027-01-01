/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Reciprocity
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharThree.Simple
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharTwo.Simple
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Module.Equiv.Finrank
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharThree
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
import TauCeti.RepresentationTheory.Symmetric.Standard.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Standard.Endomorphism
import TauCeti.RepresentationTheory.Symmetric.Three.Irreducible

/-!
# The decomposition and Cartan matrices of `S₃` at `p = 3` and `p = 2`

Let `O` be a complete discrete valuation ring with residue field `k`, contained in a field `K` of
characteristic zero; for instance `ℤ_[p]` in `ℚ_[p]`. The irreducible representations of `S₃` over
`K` are the scalar extensions of three lattices over `O`: the trivial one, the sign and the standard
one. This file computes, by Brauer reciprocity `C = Dᵀ D`:

* for `k` of characteristic `3`, with simple modules the trivial and the sign module, in this order:
  `D = [[1,0],[0,1],[1,1]]` and `C = [[2,1],[1,2]]`, with `det C = 3`. The characters of the two
  indecomposable projective modules are `Φ₁ = 1 + χ` and `Φ_sgn = sgn + χ`, for `χ` the standard
  character. They have degree `3` and vanish at the `3`-cycles;
* for `k` of characteristic `2`, with simple modules the trivial and the standard module, in this
  order: `D = [[1,0],[1,0],[0,1]]` and `C = diagonal (2, 1)`, with `det C = 2`. The characters of
  the two indecomposable projective modules are `Φ₁ = 1 + sgn` and `χ`.

No root of unity is needed: `ℚ₂` and `𝔽₂` contain no primitive cube root of unity, and
`K = ℚ₂`, `O = ℤ₂` satisfy the hypotheses.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Matrix
open IsLocalRing (ResidueField)

namespace TauCeti.Examples.CartanSymmetricThree

/-- The symmetric group `S₃`. -/
local notation "S₃" => Equiv.Perm (Fin 3)

/-! ### The three lattices -/

-- The proofs in the sections `Lattice`, `Field` and `CharZero` use that `(lattice A c).ρ` is by
-- definition the representation listed here, for `c` each of `0`, `1` and `2`: they match it with
-- statements about that representation without rewriting by `lattice_zero`, `lattice_one`,
-- `lattice_two` and `Rep.of_ρ`.
/-- The trivial, the sign and the standard representation of `S₃` over a commutative ring `A`. -/
noncomputable def lattice (A : Type) [CommRing A] : Fin 3 → Rep.{0} A S₃ :=
  ![.of (.trivial A S₃ A), .of (.ofLinearCharacter (signLinearCharacter A (Fin 3))),
    .of (standardRepresentation A (Fin 3))]

section Lattice

variable (A : Type) [CommRing A]

theorem lattice_zero : lattice A 0 = .of (.trivial A S₃ A) := (rfl)

theorem lattice_one :
    lattice A 1 = .of (.ofLinearCharacter (signLinearCharacter A (Fin 3))) := (rfl)

theorem lattice_two : lattice A 2 = .of (standardRepresentation A (Fin 3)) := (rfl)

instance finite_lattice (c : Fin 3) : Module.Finite A (lattice A c).V := by
  fin_cases c
  exacts [inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Finite A A),
    inferInstanceAs (Module.Finite A (augmentationSubrepresentation A S₃ (Fin 3)).toSubmodule)]

instance free_lattice (c : Fin 3) : Module.Free A (lattice A c).V := by
  fin_cases c
  exacts [inferInstanceAs (Module.Free A A), inferInstanceAs (Module.Free A A),
    inferInstanceAs (Module.Free A (augmentationSubrepresentation A S₃ (Fin 3)).toSubmodule)]

/-- The characters of the three lattices: `1`, `sgn` and the number of fixed points less `1`. -/
theorem character_lattice (g : S₃) (c : Fin 3) :
    (lattice A c).ρ.character g =
      ![1, ((Equiv.Perm.sign g : ℤ) : A),
        if g = 1 then 2 else if Equiv.Perm.sign g = -1 then 0 else -1] c := by
  fin_cases c
  · have h : (Representation.trivial A S₃ A).character g = 1 := by
      nontriviality A
      simp
    exact h
  · exact (Representation.char_ofLinearCharacter _ g).trans (coe_signLinearCharacter_apply g)
  · exact char_standardRepresentation_fin_three g

/-- The lattices over `A` extend to the lattices over every `A`-algebra `B`. -/
theorem nonempty_baseChange_lattice_equiv (B : Type) [CommRing B] [Algebra A B] (c : Fin 3) :
    Nonempty ((Representation.baseChange B (lattice A c).ρ).Equiv (lattice B c).ρ) := by
  fin_cases c
  · exact ⟨Representation.baseChangeTrivialEquiv S₃ A B⟩
  · have := Representation.nonempty_equiv_baseChange_ofLinearCharacter (A := B)
      (signLinearCharacter A (Fin 3))
    rwa [unitsMap_comp_signLinearCharacter] at this
  · exact ⟨baseChangeStandardRepresentationEquiv A B (Fin 3)⟩

end Lattice

section Field

variable (k : Type) [Field k]

/-- The endomorphisms of each of the three representations over a field are the scalars. -/
theorem finrank_intertwiningMap_lattice_self (c : Fin 3) :
    Module.finrank k (Representation.IntertwiningMap (lattice k c).ρ (lattice k c).ρ) = 1 := by
  have hline (χ : S₃ →* kˣ) : Module.finrank k (Representation.IntertwiningMap
      (Representation.ofLinearCharacter χ) (Representation.ofLinearCharacter χ)) = 1 :=
    ((Representation.intertwiningMapOfLinearCharacterEquiv χ _).trans
      (LinearEquiv.ofTop _ (Representation.weightSpace_ofLinearCharacter_self χ))).finrank_eq.trans
        (Module.finrank_self k)
  fin_cases c
  · have h := hline 1
    rw [Representation.ofLinearCharacter_one] at h
    exact h
  · exact hline _
  · exact finrank_intertwiningMap_standardRepresentation

/-- The trivial representation is irreducible over every field. -/
theorem isIrreducible_lattice_zero : (lattice k 0).ρ.IsIrreducible :=
  inferInstanceAs (Representation.trivial k S₃ k).IsIrreducible

/-- The sign representation is irreducible over every field. -/
theorem isIrreducible_lattice_one : (lattice k 1).ρ.IsIrreducible :=
  inferInstanceAs (Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).IsIrreducible

/-- The standard representation is irreducible in characteristic other than `3`. -/
theorem isIrreducible_lattice_two (h : (3 : k) ≠ 0) : (lattice k 2).ρ.IsIrreducible :=
  isIrreducible_standardRepresentation_fin_three h

end Field

/-! ### The irreducible representations in characteristic zero -/

section CharZero

variable (K : Type) [Field K] [CharZero K]

theorem isIrreducible_lattice (c : Fin 3) : (lattice K c).ρ.IsIrreducible := by
  fin_cases c
  exacts [isIrreducible_lattice_zero K, isIrreducible_lattice_one K,
    isIrreducible_lattice_two K (by norm_num)]

theorem pairwise_isEmpty_lattice_equiv :
    Pairwise fun c d ↦ IsEmpty ((lattice K c).ρ.Equiv (lattice K d).ρ) := by
  refine fun c d hcd ↦ ⟨fun e ↦ hcd ?_⟩
  -- The three characters take the distinct values `1`, `-1` and `0` at a transposition.
  have h := congrFun (Representation.char_iso e) (Equiv.swap 0 1)
  have h1 : (Equiv.swap 0 1 : S₃) ≠ 1 := by decide
  rw [character_lattice, character_lattice] at h
  fin_cases c <;> fin_cases d <;> first | rfl | (exfalso; norm_num [h1] at h)

theorem exists_nonempty_equiv_lattice {V : Type} [AddCommGroup V] [Module K V]
    (σ : Representation K S₃ V) (hσ : σ.IsIrreducible) :
    ∃ c, Nonempty (σ.Equiv (lattice K c).ρ) := by
  rcases hσ.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three (by norm_num) with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

end CharZero

/-! ### The simple modules in characteristics `3` and `2` -/

section Simple

variable (k : Type) [Field k]

instance isArtinianRing_monoidAlgebra : IsArtinianRing k[S₃] := .of_finite k _

instance finite_asModule_lattice (c : Fin 3) : Module.Finite k[S₃] (lattice k c).ρ.asModule :=
  .of_restrictScalars_finite k _ _

open scoped ModuleCat.Algebra in
/-- The endomorphisms of the bundled module of each of the three representations over a field are
the scalars. -/
private theorem finrank_end_eq_one_of_eq_lattice {c : Fin 3} {N : FGModuleCat.{0} k[S₃]}
    (h : N = .of k[S₃] (lattice k c).ρ.asModule) :
    Module.finrank k (Module.End k[S₃] N) = 1 := by
  -- The two sides of `e` carry the `k`-module structures of `ModuleCat` and of `asModule`.
  obtain ⟨e⟩ : Nonempty ((N : Type) ≃ₗ[k[S₃]] (lattice k c).ρ.asModule) := by
    rw [h]
    exact ⟨.refl _ _⟩
  exact (LinearEquiv.finrank_linearMap_congr k e e).trans <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq.symm.trans
      (finrank_intertwiningMap_lattice_self k c)

/-- The simple modules of `S₃` in characteristic `3`: the trivial module at `0` and the sign module
at `1`. This is `TauCeti.symmetricThreeCharThreeSimpleModule`, indexed by `Fin 2`. -/
noncomputable def simpleThree (i : Fin 2) : FGModuleCat.{0} k[S₃] :=
  symmetricThreeCharThreeSimpleModule k (finTwoEquiv i)

/-- The simple modules of `S₃` in characteristic `2`: the trivial module at `0` and the standard
module at `1`. This is `TauCeti.symmetricThreeCharTwoSimpleModule`, indexed by `Fin 2`. -/
noncomputable def simpleTwo (i : Fin 2) : FGModuleCat.{0} k[S₃] :=
  symmetricThreeCharTwoSimpleModule k (finTwoEquiv i)

-- In the next four lemmas the values of `finTwoEquiv` at `0` and `1` and those of `lattice` hold by
-- definition.

/-- The module `simpleThree k 0` is the trivial one. -/
theorem simpleThree_zero : simpleThree k 0 = .of k[S₃] (lattice k 0).ρ.asModule :=
  symmetricThreeCharThreeSimpleModule_false k

/-- The module `simpleThree k 1` is the sign module. -/
theorem simpleThree_one : simpleThree k 1 = .of k[S₃] (lattice k 1).ρ.asModule :=
  symmetricThreeCharThreeSimpleModule_true k

/-- The module `simpleTwo k 0` is the trivial one. -/
theorem simpleTwo_zero : simpleTwo k 0 = .of k[S₃] (lattice k 0).ρ.asModule :=
  symmetricThreeCharTwoSimpleModule_false k

/-- The module `simpleTwo k 1` is the standard one. -/
theorem simpleTwo_one : simpleTwo k 1 = .of k[S₃] (lattice k 2).ρ.asModule :=
  symmetricThreeCharTwoSimpleModule_true k

instance isSimpleModule_simpleThree (i : Fin 2) : IsSimpleModule k[S₃] (simpleThree k i) :=
  isSimpleModule_symmetricThreeCharThreeSimpleModule k (finTwoEquiv i)

open scoped ModuleCat.Algebra in
theorem finrank_end_simpleThree (i : Fin 2) :
    Module.finrank k (Module.End k[S₃] (simpleThree k i)) = 1 := by
  fin_cases i
  exacts [finrank_end_eq_one_of_eq_lattice k (simpleThree_zero k),
    finrank_end_eq_one_of_eq_lattice k (simpleThree_one k)]

open scoped ModuleCat.Algebra in
theorem finrank_end_simpleTwo (i : Fin 2) :
    Module.finrank k (Module.End k[S₃] (simpleTwo k i)) = 1 := by
  fin_cases i
  exacts [finrank_end_eq_one_of_eq_lattice k (simpleTwo_zero k),
    finrank_end_eq_one_of_eq_lattice k (simpleTwo_one k)]

theorem pairwise_isEmpty_simpleTwo :
    Pairwise fun i j ↦ IsEmpty ((simpleTwo k i : Type) ≃ₗ[k[S₃]] simpleTwo k j) :=
  (pairwise_isEmpty_symmetricThreeCharTwoSimpleModule k).comp_of_injective finTwoEquiv.injective

variable {k} in
/-- The composition multiplicities of a member `S i`, given as one of the three modules, in a family
of pairwise nonisomorphic simple modules. -/
private theorem jordanHolderMultiplicity_lattice_eq_ite {S : Fin 2 → FGModuleCat.{0} k[S₃]}
    [∀ i, IsSimpleModule k[S₃] (S i)]
    (hS : Pairwise fun i j ↦ IsEmpty ((S i : Type) ≃ₗ[k[S₃]] S j)) {i : Fin 2} {c : Fin 3}
    (h : S i = .of k[S₃] (lattice k c).ρ.asModule) (j : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k c).ρ.asModule (S j) = if i = j then 1 else 0 := by
  obtain ⟨e⟩ : Nonempty ((S i : Type) ≃ₗ[k[S₃]] (lattice k c).ρ.asModule) := by
    rw [h]
    exact ⟨.refl _ _⟩
  rw [← jordanHolderMultiplicity_eq_of_linearEquiv e]
  split_ifs with hij
  · subst hij
    exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl _ _)
  · exact jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ (hS hij)

end Simple

section CharThree

variable (k : Type) [Field k] [CharP k 3]

theorem pairwise_isEmpty_simpleThree :
    Pairwise fun i j ↦ IsEmpty ((simpleThree k i : Type) ≃ₗ[k[S₃]] simpleThree k j) :=
  (pairwise_isEmpty_symmetricThreeCharThreeSimpleModule k).comp_of_injective finTwoEquiv.injective

theorem isExhaustiveSimpleFamily_simpleThree : IsExhaustiveSimpleFamily (simpleThree k) := by
  refine (isExhaustiveSimpleFamily_iff _).mpr fun M hM ↦ ?_
  obtain ⟨b, hb⟩ := (isExhaustiveSimpleFamily_iff _).mp
    (isExhaustiveSimpleFamily_symmetricThreeCharThreeSimpleModule k) M hM
  obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
  exact ⟨i, hb⟩

/-- The composition multiplicities of the trivial module in characteristic `3`. -/
theorem jordanHolderMultiplicity_lattice_zero_simpleThree (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 0).ρ.asModule (simpleThree k i) =
      if 0 = i then 1 else 0 :=
  jordanHolderMultiplicity_lattice_eq_ite (pairwise_isEmpty_simpleThree k) (simpleThree_zero k) i

/-- The composition multiplicities of the sign module in characteristic `3`. -/
theorem jordanHolderMultiplicity_lattice_one_simpleThree (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 1).ρ.asModule (simpleThree k i) =
      if 1 = i then 1 else 0 :=
  jordanHolderMultiplicity_lattice_eq_ite (pairwise_isEmpty_simpleThree k) (simpleThree_one k) i

/-- The composition factors of the standard module in characteristic `3` are the trivial and the
sign module, each once. -/
theorem jordanHolderMultiplicity_lattice_two_simpleThree (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 2).ρ.asModule (simpleThree k i) = 1 := by
  have h : (ExactK0.of (FGModuleCat.of k[S₃] (lattice k 2).ρ.asModule) :
      ExactK0 (finiteModulesExactStructure k[S₃])) =
        ExactK0.of (FGModuleCat.of k[S₃] (lattice k 0).ρ.asModule) +
          ExactK0.of (FGModuleCat.of k[S₃] (lattice k 1).ρ.asModule) := by
    have h := fdRepK0RingEquiv_of_standard_perm_fin_three_char_three k
    rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of, fdRepK0RingEquiv_of,
      exactK0_one_eq_of_trivial] at h
    -- Both `FDRep.of` and `Rep.of`, which defines `lattice`, keep the underlying representation.
    exact h
  have h' := congrArg (jordanHolderCoordinate k[S₃] (simpleThree k i)) h
  simp only [map_add, jordanHolderCoordinate_of] at h'
  zify
  refine h'.trans ?_
  rw [jordanHolderMultiplicity_lattice_zero_simpleThree,
    jordanHolderMultiplicity_lattice_one_simpleThree]
  fin_cases i <;> simp

end CharThree

section CharTwo

variable (k : Type) [Field k] [CharP k 2]

instance isSimpleModule_simpleTwo (i : Fin 2) : IsSimpleModule k[S₃] (simpleTwo k i) :=
  isSimpleModule_symmetricThreeCharTwoSimpleModule k (finTwoEquiv i)

theorem isExhaustiveSimpleFamily_simpleTwo : IsExhaustiveSimpleFamily (simpleTwo k) := by
  refine (isExhaustiveSimpleFamily_iff _).mpr fun M hM ↦ ?_
  obtain ⟨b, hb⟩ := (isExhaustiveSimpleFamily_iff _).mp
    (isExhaustiveSimpleFamily_symmetricThreeCharTwoSimpleModule k) M hM
  obtain ⟨i, rfl⟩ := finTwoEquiv.surjective b
  exact ⟨i, hb⟩

/-- In characteristic `2` the sign is the trivial character. -/
theorem nonempty_lattice_one_equiv_zero :
    Nonempty ((lattice k 1).ρ.asModule ≃ₗ[k[S₃]] (lattice k 0).ρ.asModule) := by
  refine Representation.nonempty_equiv_iff.mp ?_
  rw [lattice_one, lattice_zero, signLinearCharacter_eq_one, Representation.ofLinearCharacter_one]
  exact ⟨.refl _⟩

/-- The composition multiplicities of the trivial module in characteristic `2`. -/
theorem jordanHolderMultiplicity_lattice_zero_simpleTwo (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 0).ρ.asModule (simpleTwo k i) =
      if 0 = i then 1 else 0 :=
  jordanHolderMultiplicity_lattice_eq_ite (pairwise_isEmpty_simpleTwo k) (simpleTwo_zero k) i

/-- The composition multiplicities of the sign module in characteristic `2`, where it is trivial. -/
theorem jordanHolderMultiplicity_lattice_one_simpleTwo (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 1).ρ.asModule (simpleTwo k i) =
      if 0 = i then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_lattice_one_equiv_zero k
  rw [jordanHolderMultiplicity_eq_of_linearEquiv e,
    jordanHolderMultiplicity_lattice_zero_simpleTwo]

/-- The composition multiplicities of the standard module in characteristic `2`. -/
theorem jordanHolderMultiplicity_lattice_two_simpleTwo (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 2).ρ.asModule (simpleTwo k i) =
      if 1 = i then 1 else 0 :=
  jordanHolderMultiplicity_lattice_eq_ite (pairwise_isEmpty_simpleTwo k) (simpleTwo_one k) i

end CharTwo

/-! ### The decomposition matrices -/

section Decomposition

variable (O : Type) [CommRing O] [IsLocalRing O]

/-- The decomposition number at the lattice `c` is a composition multiplicity of the module `c` over
the residue field. -/
theorem decompositionMatrix_lattice_apply (S : Fin 2 → FGModuleCat.{0} (ResidueField O)[S₃])
    (c : Fin 3) (i : Fin 2) :
    decompositionMatrix (fun c ↦ (lattice O c).ρ) (fun i ↦ S i) c i =
      jordanHolderMultiplicity (ResidueField O)[S₃] (lattice (ResidueField O) c).ρ.asModule
        (S i) := by
  obtain ⟨e⟩ := nonempty_baseChange_lattice_equiv O (ResidueField O) c
  rw [decompositionMatrix_apply, jordanHolderMultiplicity_eq_of_linearEquiv
    (Representation.asModuleLinearEquivOfEquiv e)]

/-- **The decomposition matrix of `S₃` at `p = 3`.** -/
theorem decompositionMatrix_three [CharP (ResidueField O) 3] :
    decompositionMatrix (fun c ↦ (lattice O c).ρ) (fun i ↦ simpleThree (ResidueField O) i) =
      !![1, 0; 0, 1; 1, 1] := by
  ext c i
  rw [decompositionMatrix_lattice_apply]
  fin_cases c <;> fin_cases i <;>
    simp [jordanHolderMultiplicity_lattice_zero_simpleThree,
      jordanHolderMultiplicity_lattice_one_simpleThree,
      jordanHolderMultiplicity_lattice_two_simpleThree]

/-- **The decomposition matrix of `S₃` at `p = 2`.** -/
theorem decompositionMatrix_two [CharP (ResidueField O) 2] :
    decompositionMatrix (fun c ↦ (lattice O c).ρ) (fun i ↦ simpleTwo (ResidueField O) i) =
      !![1, 0; 1, 0; 0, 1] := by
  ext c i
  rw [decompositionMatrix_lattice_apply]
  fin_cases c <;> fin_cases i <;>
    simp [jordanHolderMultiplicity_lattice_zero_simpleTwo,
      jordanHolderMultiplicity_lattice_one_simpleTwo,
      jordanHolderMultiplicity_lattice_two_simpleTwo]

end Decomposition

/-! ### The Cartan matrices and the projective characters -/

section Cartan

variable (O : Type) [CommRing O] (K : Type) [Field K] [Algebra O K]

theorem finrank_end_baseChange_lattice (c : Fin 3) :
    Module.finrank K
      (Module.End K[S₃] (Representation.baseChange K (lattice O c).ρ).asModule) = 1 := by
  obtain ⟨e⟩ := nonempty_baseChange_lattice_equiv O K c
  exact (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq.symm.trans <|
    (e.intertwiningMapCongr e).finrank_eq.trans (finrank_intertwiningMap_lattice_self K c)

variable [CharZero K]

instance isIrreducible_baseChange_lattice (c : Fin 3) :
    (Representation.baseChange K (lattice O c).ρ).IsIrreducible := by
  obtain ⟨e⟩ := nonempty_baseChange_lattice_equiv O K c
  exact e.symm.isIrreducible (isIrreducible_lattice K c)

theorem pairwise_isEmpty_baseChange_lattice_equiv :
    Pairwise fun c d ↦ IsEmpty ((Representation.baseChange K (lattice O c).ρ).Equiv
      (Representation.baseChange K (lattice O d).ρ)) := by
  refine fun c d hcd ↦ ⟨fun e ↦ (pairwise_isEmpty_lattice_equiv K hcd).false ?_⟩
  exact ((nonempty_baseChange_lattice_equiv O K c).some.symm.trans e).trans
    (nonempty_baseChange_lattice_equiv O K d).some

theorem exists_nonempty_equiv_baseChange_lattice (V : Type) [AddCommGroup V] [Module K V]
    (σ : Representation K S₃ V) (hσ : σ.IsIrreducible) :
    ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (lattice O c).ρ)) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_nonempty_equiv_lattice K σ hσ
  exact ⟨c, ⟨e.trans (nonempty_baseChange_lattice_equiv O K c).some.symm⟩⟩

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

include K in
open scoped ModuleCat.Algebra in
/-- **Brauer reciprocity for the three lattices**: the Cartan matrix is `Dᵀ D`, for any family of
two simple modules with scalar endomorphisms. -/
private theorem cartanMatrix_eq_transpose_mul_decompositionMatrix_lattice
    (P : Fin 2 → (finiteProjectiveModules (ResidueField O)[S₃]).FullSubcategory)
    (S : Fin 2 → FGModuleCat.{0} (ResidueField O)[S₃])
    [∀ i, IsSimpleModule (ResidueField O)[S₃] (S i)]
    (hS : Pairwise fun i j ↦ IsEmpty ((S i : Type) ≃ₗ[(ResidueField O)[S₃]] S j))
    (hS' : IsExhaustiveSimpleFamily S)
    (hend : ∀ i, Module.finrank (ResidueField O) (Module.End (ResidueField O)[S₃] (S i)) = 1)
    {f : ∀ i, (P i).obj →ₗ[(ResidueField O)[S₃]] (S i : Type)} (hf : ∀ i, IsProjectiveCover (f i)) :
    cartanMatrix P S (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover hS hS' hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hS hS' hf) hS hS' =
      (decompositionMatrix (fun c ↦ (lattice O c).ρ) fun i ↦ S i)ᵀ *
        decompositionMatrix (fun c ↦ (lattice O c).ρ) fun i ↦ S i :=
  cartanMatrix_eq_transpose_mul_decompositionMatrix K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (fun V _ _ _ ↦ exists_nonempty_equiv_baseChange_lattice O K V)
    (finrank_end_baseChange_lattice O K)
    P S _ _ _ _ _ (fun i ↦ ⟨f i, hf i⟩) hend

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
open scoped ModuleCat.Algebra in
/-- **Projective characters in terms of the three lattices**: if `ξ` lifts a projective cover of the
simple module `S i`, then its character is the sum of the characters of the lattices, weighted by
the decomposition numbers. -/
private theorem character_baseChange_eq_sum_lattice
    (S : Fin 2 → FGModuleCat.{0} (ResidueField O)[S₃]) {i : Fin 2}
    [IsSimpleModule (ResidueField O)[S₃] (S i)]
    (hend : Module.finrank (ResidueField O) (Module.End (ResidueField O)[S₃] (S i)) = 1)
    {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O S₃ X) [Module.Projective O[S₃] ξ.asModule]
    {Y : Type} [AddCommGroup Y] [Module (ResidueField O)[S₃] Y]
    (e : (Representation.baseChange (ResidueField O) ξ).asModule ≃ₗ[(ResidueField O)[S₃]] Y)
    {q : Y →ₗ[(ResidueField O)[S₃]] (S i : Type)} (hq : IsProjectiveCover q) (g : S₃) :
    (Representation.baseChange K ξ).character g =
      ∑ c, decompositionMatrix (fun c ↦ (lattice O c).ρ) (fun i ↦ S i) c i •
        ![1, ((Equiv.Perm.sign g : ℤ) : K),
          if g = 1 then 2 else if Equiv.Perm.sign g = -1 then 0 else -1] c := by
  rw [character_baseChange_eq_sum_decompositionMatrix_smul K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (fun V _ _ _ ↦ exists_nonempty_equiv_baseChange_lattice O K V)
    (finrank_end_baseChange_lattice O K)
    (S := fun i ↦ S i) hend ξ e hq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Pi.smul_apply, Representation.char_iso (nonempty_baseChange_lattice_equiv O K c).some,
    character_lattice]

section Three

variable [CharP (ResidueField O) 3]
  (P : Fin 2 → (finiteProjectiveModules (ResidueField O)[S₃]).FullSubcategory)
  {f : ∀ i, (P i).obj →ₗ[(ResidueField O)[S₃]] (simpleThree (ResidueField O) i : Type)}
  (hf : ∀ i, IsProjectiveCover (f i))

include K in
/-- **The Cartan matrix of `S₃` at `p = 3`** is `[[2,1],[1,2]]`, for the projective covers of the
trivial and the sign module. -/
theorem cartanMatrix_three :
    cartanMatrix P (simpleThree (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _)
        (isExhaustiveSimpleFamily_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) hf)
      (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) =
      !![2, 1; 1, 2] := by
  rw [cartanMatrix_eq_transpose_mul_decompositionMatrix_lattice O K P _ _ _
    (finrank_end_simpleThree (ResidueField O)) hf, decompositionMatrix_three]
  decide

include K in
/-- The Cartan determinant of `S₃` at `p = 3` is `3`. -/
theorem det_cartanMatrix_three :
    (cartanMatrix P (simpleThree (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _)
        (isExhaustiveSimpleFamily_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) hf)
      (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _)).det = 3 := by
  rw [cartanMatrix_three O K P hf]
  decide

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
open scoped ModuleCat.Algebra in
/-- **The projective characters of `S₃` at `p = 3`.** If `ξ` lifts a projective cover of the trivial
module (`i = 0`) or of the sign module (`i = 1`), then its character is `1 + χ` or `sgn + χ`, for
`χ` the standard character: it is `3` at the identity, vanishes at the `3`-cycles, and is `1` or
`-1` at the transpositions. -/
theorem character_projective_three {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O S₃ X) [Module.Projective O[S₃] ξ.asModule] {i : Fin 2}
    {Y : Type} [AddCommGroup Y] [Module (ResidueField O)[S₃] Y]
    (e : (Representation.baseChange (ResidueField O) ξ).asModule ≃ₗ[(ResidueField O)[S₃]] Y)
    {q : Y →ₗ[(ResidueField O)[S₃]] (simpleThree (ResidueField O) i : Type)}
    (hq : IsProjectiveCover q) (g : S₃) :
    (Representation.baseChange K ξ).character g =
      if g = 1 then 3 else if Equiv.Perm.sign g = -1 then ![1, -1] i else 0 := by
  rw [character_baseChange_eq_sum_lattice O K (simpleThree (ResidueField O))
    (finrank_end_simpleThree _ i) ξ e hq, decompositionMatrix_three, Fin.sum_univ_three]
  rcases eq_or_ne g 1 with rfl | hg
  · fin_cases i <;> norm_num
  · rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> fin_cases i <;> simp [hg, h]

end Three

section Two

variable [CharP (ResidueField O) 2]
  (P : Fin 2 → (finiteProjectiveModules (ResidueField O)[S₃]).FullSubcategory)
  {f : ∀ i, (P i).obj →ₗ[(ResidueField O)[S₃]] (simpleTwo (ResidueField O) i : Type)}
  (hf : ∀ i, IsProjectiveCover (f i))

include K in
/-- **The Cartan matrix of `S₃` at `p = 2`** is `diagonal (2, 1)`, for the projective covers of the
trivial and the standard module. -/
theorem cartanMatrix_two :
    cartanMatrix P (simpleTwo (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _)
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) =
      !![2, 0; 0, 1] := by
  rw [cartanMatrix_eq_transpose_mul_decompositionMatrix_lattice O K P _ _ _
    (finrank_end_simpleTwo (ResidueField O)) hf, decompositionMatrix_two]
  decide

include K in
/-- The Cartan determinant of `S₃` at `p = 2` is `2`. -/
theorem det_cartanMatrix_two :
    (cartanMatrix P (simpleTwo (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _)
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _)).det = 2 := by
  rw [cartanMatrix_two O K P hf]
  decide

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
open scoped ModuleCat.Algebra in
/-- **The projective characters of `S₃` at `p = 2`.** If `ξ` lifts a projective cover of the trivial
module (`i = 0`), then its character is `1 + sgn`, and if it lifts a projective cover of the
standard module (`i = 1`), then its character is the standard one. Both vanish at the
transpositions. -/
theorem character_projective_two {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O S₃ X) [Module.Projective O[S₃] ξ.asModule] {i : Fin 2}
    {Y : Type} [AddCommGroup Y] [Module (ResidueField O)[S₃] Y]
    (e : (Representation.baseChange (ResidueField O) ξ).asModule ≃ₗ[(ResidueField O)[S₃]] Y)
    {q : Y →ₗ[(ResidueField O)[S₃]] (simpleTwo (ResidueField O) i : Type)}
    (hq : IsProjectiveCover q) (g : S₃) :
    (Representation.baseChange K ξ).character g =
      if g = 1 then 2 else if Equiv.Perm.sign g = -1 then 0 else ![2, -1] i := by
  rw [character_baseChange_eq_sum_lattice O K (simpleTwo (ResidueField O))
    (finrank_end_simpleTwo _ i) ξ e hq, decompositionMatrix_two, Fin.sum_univ_three]
  rcases eq_or_ne g 1 with rfl | hg
  · fin_cases i <;> norm_num
  · rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> fin_cases i <;>
      norm_num [hg, h]

end Two

end Cartan

/-! ### The `p`-adic integers -/

section Padic

/-- The hypotheses hold for `ℤ_[3]` in `ℚ_[3]`. -/
example (P : Fin 2 → (finiteProjectiveModules (ResidueField ℤ_[3])[S₃]).FullSubcategory)
    {f : ∀ i, (P i).obj →ₗ[(ResidueField ℤ_[3])[S₃]] (simpleThree (ResidueField ℤ_[3]) i : Type)}
    (hf : ∀ i, IsProjectiveCover (f i)) :
    cartanMatrix P (simpleThree (ResidueField ℤ_[3])) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _)
        (isExhaustiveSimpleFamily_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) hf)
      (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) =
      !![2, 1; 1, 2] :=
  cartanMatrix_three ℤ_[3] ℚ_[3] P hf

/-- The hypotheses hold for `ℤ_[2]` in `ℚ_[2]`, which contain no primitive cube root of unity. -/
example (P : Fin 2 → (finiteProjectiveModules (ResidueField ℤ_[2])[S₃]).FullSubcategory)
    {f : ∀ i, (P i).obj →ₗ[(ResidueField ℤ_[2])[S₃]] (simpleTwo (ResidueField ℤ_[2]) i : Type)}
    (hf : ∀ i, IsProjectiveCover (f i)) :
    cartanMatrix P (simpleTwo (ResidueField ℤ_[2])) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _)
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) =
      !![2, 0; 0, 1] :=
  cartanMatrix_two ℤ_[2] ℚ_[2] P hf

end Padic

end TauCeti.Examples.CartanSymmetricThree
