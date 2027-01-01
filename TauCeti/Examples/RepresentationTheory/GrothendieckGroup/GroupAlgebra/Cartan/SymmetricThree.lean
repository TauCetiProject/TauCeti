/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Reciprocity
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RepresentationTheory.Augmentation.BaseChange
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
import TauCeti.RepresentationTheory.LinearCharacter.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Modular.Three
import TauCeti.RepresentationTheory.Symmetric.Modular.Three.CharTwo
import TauCeti.RepresentationTheory.Symmetric.Modular.Three.Irreducible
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
  · have h := Representation.char_ofLinearCharacter (1 : S₃ →* Aˣ) g
    rw [Representation.ofLinearCharacter_one] at h
    exact h
  · exact (Representation.char_ofLinearCharacter _ g).trans (coe_signLinearCharacter_apply g)
  · exact char_standardRepresentation_fin_three g

/-- The lattices over `A` extend to the lattices over every `A`-algebra `B`. -/
theorem nonempty_baseChange_lattice_equiv (B : Type) [CommRing B] [Algebra A B] (c : Fin 3) :
    Nonempty ((Representation.baseChange B (lattice A c).ρ).Equiv (lattice B c).ρ) := by
  fin_cases c
  · exact ⟨Representation.baseChangeTrivialEquiv S₃ A B⟩
  · have h : (Units.map (algebraMap A B : A →* B)).comp (signLinearCharacter A (Fin 3)) =
        signLinearCharacter B (Fin 3) := by
      ext g
      simp
    have := Representation.nonempty_equiv_baseChange_ofLinearCharacter (A := B)
      (signLinearCharacter A (Fin 3))
    rwa [h] at this
  · have e := baseChangeAugmentationEquiv A B S₃ (Fin 3)
    rw [toRepresentation_augmentationSubrepresentation,
      toRepresentation_augmentationSubrepresentation] at e
    exact ⟨e⟩

end Lattice

section Field

variable (k : Type) [Field k]

/-- The endomorphisms of each of the three representations over a field are the scalars. -/
theorem finrank_intertwiningMap_lattice_self (c : Fin 3) :
    Module.finrank k (Representation.IntertwiningMap (lattice k c).ρ (lattice k c).ρ) = 1 := by
  have hline (χ : S₃ →* kˣ) : Module.finrank k (Representation.IntertwiningMap
      (Representation.ofLinearCharacter χ) (Representation.ofLinearCharacter χ)) = 1 :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq.trans <|
      (FDRep.finrank_end_eq_finrank_moduleEnd
        (FDRep.of (Representation.ofLinearCharacter χ))).symm.trans <|
          FDRep.finrank_end_eq_one_of_finrank_eq_one _ (Module.finrank_self k)
  fin_cases c
  · have h := hline 1
    rw [Representation.ofLinearCharacter_one] at h
    exact h
  · exact hline _
  · exact finrank_intertwiningMap_standardRepresentation

open scoped ModuleCat.Algebra in
/-- The endomorphisms of a bundled module isomorphic to that of one of the three representations
over a field are the scalars. -/
theorem finrank_end_eq_one_of_linearEquiv_lattice {c : Fin 3} (N : FGModuleCat.{0} k[S₃])
    (e : (N : Type) ≃ₗ[k[S₃]] (lattice k c).ρ.asModule) :
    Module.finrank k (Module.End k[S₃] N) = 1 :=
  (e.congrLeft _ k).finrank_eq.trans <| (LinearEquiv.homCongrRight k e).finrank_eq.trans <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq.symm.trans
      (finrank_intertwiningMap_lattice_self k c)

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
    [FiniteDimensional K V] (σ : Representation K S₃ V) (hσ : σ.IsIrreducible) :
    ∃ c, Nonempty (σ.Equiv (lattice K c).ρ) := by
  rcases hσ.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

end CharZero

/-! ### The simple modules in characteristics `3` and `2` -/

section Simple

variable (k : Type) [Field k]

instance isArtinianRing_monoidAlgebra : IsArtinianRing k[S₃] := .of_finite k _

instance finite_asModule_lattice (c : Fin 3) : Module.Finite k[S₃] (lattice k c).ρ.asModule :=
  .of_restrictScalars_finite k _ _

/-- The trivial and the sign module of `S₃`, the simple modules in characteristic `3`. -/
noncomputable def simpleThree (i : Fin 2) : FGModuleCat.{0} k[S₃] :=
  .of k[S₃] (lattice k (![0, 1] i)).ρ.asModule

/-- The trivial and the standard module of `S₃`, the simple modules in characteristic `2`. -/
noncomputable def simpleTwo (i : Fin 2) : FGModuleCat.{0} k[S₃] :=
  .of k[S₃] (lattice k (![0, 2] i)).ρ.asModule

instance isSimpleModule_simpleThree (i : Fin 2) : IsSimpleModule k[S₃] (simpleThree k i) := by
  fin_cases i
  exacts [(Representation.irreducible_iff_isSimpleModule_asModule (lattice k 0).ρ).mp
      (isIrreducible_lattice_zero k),
    (Representation.irreducible_iff_isSimpleModule_asModule (lattice k 1).ρ).mp
      (isIrreducible_lattice_one k)]

open scoped ModuleCat.Algebra in
theorem finrank_end_simpleThree (i : Fin 2) :
    Module.finrank k (Module.End k[S₃] (simpleThree k i)) = 1 :=
  finrank_end_eq_one_of_linearEquiv_lattice k _ (.refl k[S₃] (lattice k (![0, 1] i)).ρ.asModule)

open scoped ModuleCat.Algebra in
theorem finrank_end_simpleTwo (i : Fin 2) :
    Module.finrank k (Module.End k[S₃] (simpleTwo k i)) = 1 :=
  finrank_end_eq_one_of_linearEquiv_lattice k _ (.refl k[S₃] (lattice k (![0, 2] i)).ρ.asModule)

theorem pairwise_isEmpty_simpleTwo :
    Pairwise fun i j ↦ IsEmpty ((simpleTwo k i : Type) ≃ₗ[k[S₃]] simpleTwo k j) := by
  have h : IsEmpty ((lattice k 0).ρ.asModule ≃ₗ[k[S₃]] (lattice k 2).ρ.asModule) :=
    Representation.isEmpty_equiv_iff.mp <| not_nonempty_iff.mp <|
      nonempty_equiv_trivial_standardRepresentation_iff.not.mpr (by simp)
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [(hij rfl).elim, h, ⟨fun e ↦ h.false e.symm⟩, (hij rfl).elim]

end Simple

section CharThree

variable (k : Type) [Field k] [CharP k 3]

theorem isEmpty_lattice_zero_equiv_one :
    IsEmpty ((lattice k 0).ρ.asModule ≃ₗ[k[S₃]] (lattice k 1).ρ.asModule) := by
  have : NeZero (2 : k) :=
    ⟨CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two (by decide : 3 ≠ 2)⟩
  exact Representation.isEmpty_equiv_iff.mp
    (not_nonempty_iff.mp (not_nonempty_equiv_trivial_sign k (Fin 3)))

theorem pairwise_isEmpty_simpleThree :
    Pairwise fun i j ↦ IsEmpty ((simpleThree k i : Type) ≃ₗ[k[S₃]] simpleThree k j) := by
  have h := isEmpty_lattice_zero_equiv_one k
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [(hij rfl).elim, h, ⟨fun e ↦ h.false e.symm⟩, (hij rfl).elim]

theorem isExhaustiveSimpleFamily_simpleThree : IsExhaustiveSimpleFamily (simpleThree k) := by
  apply isExhaustiveSimpleFamily_of_forall_isIrreducible
  intro V _ _ ρ hρ
  rcases hρ.nonempty_equiv_trivial_or_sign_perm_fin_three with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have e' := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨0, ⟨e'⟩⟩
  · have e' := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨1, ⟨e'⟩⟩

/-- The composition factors of the standard module in characteristic `3` are the trivial and the
sign module, each once. -/
theorem jordanHolderMultiplicity_standard (i : Fin 2) :
    jordanHolderMultiplicity k[S₃] (lattice k 2).ρ.asModule (simpleThree k i) = 1 := by
  let f : (lattice k 0).ρ.asModule →ₗ[k[S₃]] (lattice k 2).ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule _ _ (standardThreeTrivialInclusion k)
  let g : (lattice k 2).ρ.asModule →ₗ[k[S₃]] (lattice k 1).ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule _ _ (standardThreeSignQuotient k)
  have : IsSimpleModule k[S₃] (lattice k 0).ρ.asModule := isSimpleModule_simpleThree k 0
  have : IsSimpleModule k[S₃] (lattice k 1).ρ.asModule := isSimpleModule_simpleThree k 1
  rw [jordanHolderMultiplicity_eq_add_of_exact f g (standardThreeTrivialInclusion_injective k)
    (standardThreeSignQuotient_surjective k)
    (exact_standardThreeTrivialInclusion_standardThreeSignQuotient k)]
  have h := pairwise_isEmpty_simpleThree k
  fin_cases i
  · exact congrArg₂ (· + ·)
      (jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl _ _))
      (jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (h (show (1 : Fin 2) ≠ 0 by decide)))
  · exact congrArg₂ (· + ·)
      (jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (h (show (0 : Fin 2) ≠ 1 by decide)))
      (jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl _ _))

end CharThree

section CharTwo

variable (k : Type) [Field k] [CharP k 2]

instance isSimpleModule_simpleTwo (i : Fin 2) : IsSimpleModule k[S₃] (simpleTwo k i) := by
  fin_cases i
  exacts [(Representation.irreducible_iff_isSimpleModule_asModule (lattice k 0).ρ).mp
      (isIrreducible_lattice_zero k),
    (Representation.irreducible_iff_isSimpleModule_asModule (lattice k 2).ρ).mp
      (isIrreducible_lattice_two k
      (CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_three (by decide : 2 ≠ 3)))]

theorem isExhaustiveSimpleFamily_simpleTwo : IsExhaustiveSimpleFamily (simpleTwo k) := by
  apply isExhaustiveSimpleFamily_of_forall_isIrreducible
  intro V _ _ ρ hρ
  rcases hρ.nonempty_equiv_trivial_or_standard_perm_fin_three with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have e' := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨0, ⟨e'⟩⟩
  · have e' := Representation.asModuleLinearEquivOfEquiv e
    exact ⟨1, ⟨e'⟩⟩

/-- In characteristic `2` the sign is the trivial character. -/
theorem nonempty_lattice_one_equiv_zero :
    Nonempty ((lattice k 1).ρ.asModule ≃ₗ[k[S₃]] (lattice k 0).ρ.asModule) := by
  have h : signLinearCharacter k (Fin 3) = 1 := by
    ext g
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg <;>
      simp [hg, CharTwo.neg_eq]
  refine Representation.nonempty_equiv_iff.mp ?_
  rw [lattice_one, lattice_zero, h, Representation.ofLinearCharacter_one]
  exact ⟨.refl _⟩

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
  let k := ResidueField O
  have hone (i : Fin 2) : jordanHolderMultiplicity k[S₃] (simpleThree k i) (simpleThree k i) = 1 :=
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl _ _)
  have hzero (i j : Fin 2) (h : i ≠ j) :
      jordanHolderMultiplicity k[S₃] (simpleThree k i) (simpleThree k j) = 0 :=
    jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (pairwise_isEmpty_simpleThree k h)
  ext c i
  rw [decompositionMatrix_lattice_apply]
  fin_cases c <;> fin_cases i
  exacts [congrArg _ (hone 0), congrArg _ (hzero 0 1 (by decide)),
    congrArg _ (hzero 1 0 (by decide)), congrArg _ (hone 1),
    congrArg _ (jordanHolderMultiplicity_standard k 0),
    congrArg _ (jordanHolderMultiplicity_standard k 1)]

/-- **The decomposition matrix of `S₃` at `p = 2`.** -/
theorem decompositionMatrix_two [CharP (ResidueField O) 2] :
    decompositionMatrix (fun c ↦ (lattice O c).ρ) (fun i ↦ simpleTwo (ResidueField O) i) =
      !![1, 0; 1, 0; 0, 1] := by
  let k := ResidueField O
  have hone (i : Fin 2) : jordanHolderMultiplicity k[S₃] (simpleTwo k i) (simpleTwo k i) = 1 :=
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl _ _)
  have hzero (i j : Fin 2) (h : i ≠ j) :
      jordanHolderMultiplicity k[S₃] (simpleTwo k i) (simpleTwo k j) = 0 :=
    jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (pairwise_isEmpty_simpleTwo k h)
  obtain ⟨e⟩ := nonempty_lattice_one_equiv_zero k
  have hsign (i : Fin 2) : jordanHolderMultiplicity k[S₃] (lattice k 1).ρ.asModule (simpleTwo k i) =
      jordanHolderMultiplicity k[S₃] (simpleTwo k 0) (simpleTwo k i) :=
    jordanHolderMultiplicity_eq_of_linearEquiv e _
  ext c i
  rw [decompositionMatrix_lattice_apply]
  fin_cases c <;> fin_cases i
  exacts [congrArg _ (hone 0), congrArg _ (hzero 0 1 (by decide)),
    congrArg _ ((hsign 0).trans (hone 0)), congrArg _ ((hsign 1).trans (hzero 0 1 (by decide))),
    congrArg _ (hzero 1 0 (by decide)), congrArg _ (hone 1)]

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
    [FiniteDimensional K V] (σ : Representation K S₃ V) (hσ : σ.IsIrreducible) :
    ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (lattice O c).ρ)) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_nonempty_equiv_lattice K σ hσ
  exact ⟨c, ⟨e.trans (nonempty_baseChange_lattice_equiv O K c).some.symm⟩⟩

variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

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
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleThree _) hf)
      (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) =
      !![2, 1; 1, 2] := by
  refine (cartanMatrix_eq_transpose_mul_decompositionMatrix K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (exists_nonempty_equiv_baseChange_lattice O K) (finrank_end_baseChange_lattice O K)
    P (simpleThree (ResidueField O)) _ _ _ _ _ (fun i ↦ ⟨f i, hf i⟩)
    (finrank_end_simpleThree (ResidueField O))).trans ?_
  rw [decompositionMatrix_three]
  decide

include K in
/-- The Cartan determinant of `S₃` at `p = 3` is `3`. -/
theorem det_cartanMatrix_three :
    (cartanMatrix P (simpleThree (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleThree _) hf)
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
  rw [character_baseChange_eq_sum_decompositionMatrix_smul K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (exists_nonempty_equiv_baseChange_lattice O K) (finrank_end_baseChange_lattice O K)
    (S := fun i ↦ simpleThree (ResidueField O) i) (finrank_end_simpleThree _ i) ξ e hq,
    decompositionMatrix_three]
  have hχ (c : Fin 3) := Representation.char_iso (nonempty_baseChange_lattice_equiv O K c).some
  simp only [hχ, Finset.sum_apply, Pi.smul_apply, character_lattice, Fin.sum_univ_three]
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
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) =
      !![2, 0; 0, 1] := by
  refine (cartanMatrix_eq_transpose_mul_decompositionMatrix K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (exists_nonempty_equiv_baseChange_lattice O K) (finrank_end_baseChange_lattice O K)
    P (simpleTwo (ResidueField O)) _ _ _ _ _ (fun i ↦ ⟨f i, hf i⟩)
    (finrank_end_simpleTwo (ResidueField O))).trans ?_
  rw [decompositionMatrix_two]
  decide

include K in
/-- The Cartan determinant of `S₃` at `p = 2` is `2`. -/
theorem det_cartanMatrix_two :
    (cartanMatrix P (simpleTwo (ResidueField O)) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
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
  rw [character_baseChange_eq_sum_decompositionMatrix_smul K (fun c ↦ (lattice O c).ρ)
    (pairwise_isEmpty_baseChange_lattice_equiv O K)
    (exists_nonempty_equiv_baseChange_lattice O K) (finrank_end_baseChange_lattice O K)
    (S := fun i ↦ simpleTwo (ResidueField O) i) (finrank_end_simpleTwo _ i) ξ e hq,
    decompositionMatrix_two]
  have hχ (c : Fin 3) := Representation.char_iso (nonempty_baseChange_lattice_equiv O K c).some
  simp only [hχ, Finset.sum_apply, Pi.smul_apply, character_lattice, Fin.sum_univ_three]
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
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleThree _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleThree _) hf)
      (pairwise_isEmpty_simpleThree _) (isExhaustiveSimpleFamily_simpleThree _) =
      !![2, 1; 1, 2] :=
  cartanMatrix_three ℤ_[3] ℚ_[3] P hf

/-- The hypotheses hold for `ℤ_[2]` in `ℚ_[2]`, which contain no primitive cube root of unity. -/
example (P : Fin 2 → (finiteProjectiveModules (ResidueField ℤ_[2])[S₃]).FullSubcategory)
    {f : ∀ i, (P i).obj →ₗ[(ResidueField ℤ_[2])[S₃]] (simpleTwo (ResidueField ℤ_[2]) i : Type)}
    (hf : ∀ i, IsProjectiveCover (f i)) :
    cartanMatrix P (simpleTwo (ResidueField ℤ_[2])) (fun i ↦ (hf i).isIndecomposableModule)
      (pairwise_isEmpty_linearEquiv_of_isProjectiveCover (pairwise_isEmpty_simpleTwo _) hf)
      (isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover
        (isExhaustiveSimpleFamily_simpleTwo _) hf)
      (pairwise_isEmpty_simpleTwo _) (isExhaustiveSimpleFamily_simpleTwo _) =
      !![2, 0; 0, 1] :=
  cartanMatrix_two ℤ_[2] ℚ_[2] P hf

end Padic

end TauCeti.Examples.CartanSymmetricThree
