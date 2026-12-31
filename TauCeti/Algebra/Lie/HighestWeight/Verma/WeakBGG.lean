/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cohomology.Relative.StandardComplex.Tensor
public import TauCeti.Algebra.Lie.ExteriorPower.LieModule
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Flag
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Decomposition
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.MultiplicityOne
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.TensorIdentity
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# The weak Bernstein–Gelfand–Gelfand resolution

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, a base `b` of its root system and the
corresponding Borel subalgebra `𝔟`. Let `M` be a finite-dimensional `L`-module.

The relative standard complex `U(L) ⊗_{U(𝔟)} ⋀ⁿ(L/𝔟)` of the pair `(L, 𝔟)`, tensored with `M`, is a
resolution of `M` (`TauCeti.LieAlgebra.relativeStandardComplex.exact_tensorD` and
`TauCeti.LieAlgebra.relativeStandardComplex.exact_tensorD_zero_tensorε`). By the tensor
identity `LieSubalgebra.balancedExtensionTensorEquiv`, its term of degree `n` is the module
`U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))` induced from the diagonal action of `𝔟`, which has a Verma flag. So
it is the sum of its generalized eigenspaces for the centre of `U(L)`, and for every character `χ`
of the centre the generalized `χ`-eigenspaces of the terms form a resolution of the generalized
`χ`-eigenspace of `M`. When `M` is irreducible with a highest weight vector of weight `lam`, and `χ`
is the central character `chi_lam` of `lam`, this is a resolution of `M` itself: the **weak
Bernstein–Gelfand–Gelfand resolution** of `M`. This file computes its terms:

* **The generalized `chi_lam`-eigenspace of `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))` has a filtration whose
  factors are the Verma modules `M(w·lam)`, one for each element `w` of length `n` of the Weyl
  group**, where `w·lam = w(lam + ρ) - ρ` is the dot action.

These factors are the summands of the term of degree `n` of the strong resolution
`TauCeti.IsDominantIntegral.bggComplex`; here they are only the factors of a filtration.

## The argument

The quotient `L/𝔟` has a basis of weight vectors, the classes of the root vectors of the negative
nilradical, of weights `-α` for the positive roots `α` (`TauCeti.borelQuotientBasis`); so
`⋀ⁿ(L/𝔟)` has a basis of weight vectors of weights `-∑_{α ∈ S} α`, for the sets `S` of `n`
positive roots (`Module.Basis.lieMap_exteriorPower_of_apply`). With a basis of weight vectors of
`M`, of weights `μ j`, the tensor product `M ⊗ ⋀ⁿ(L/𝔟)` has a basis of weight vectors of weights
`μ j - ∑_{α ∈ S} α`. The induced module then has a Verma flag with one factor `M(μ j - ∑_{α ∈ S} α)`
for each pair `(j, S)` (`Module.Basis.hasVermaFlag_balancedExtension`), and its generalized
`chi_lam`-eigenspace has a filtration by the factors with the central character of `lam`
(`TauCeti.HasVermaFlag.hasFiltrationFactors_generalizedCharacter`). These are the
`M(w·lam)` with `w` of length `n`, each once
(`TauCeti.IsHighestWeightVector.filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction`).

A module with a Verma flag is killed by the product of the kernels of the central characters of its
factors, so it is the sum of its generalized eigenspaces for the centre
(`TauCeti.HasVermaFlag.iSup_generalizedCharacter_eq_top`). On such modules, passing to the
generalized `χ`-eigenspace preserves exactness (`LieModuleHom.generalizedCharacterMap_exact`), which
cuts the resolution of `M` into its central-character blocks.

## Main results

* `TauCeti.IsHighestWeightVector.hasFiltrationFactors_generalizedCharacter_tensor_exteriorPower`:
  the Verma factors of the generalized `chi_lam`-eigenspace of `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))`.
* `TauCeti.exact_generalizedCharacterMap_tensorD`,
  `TauCeti.exact_generalizedCharacterMap_tensorD_zero_tensorε`,
  `TauCeti.generalizedCharacterMap_tensorε_surjective`: the generalized `χ`-eigenspaces of the
  terms of the standard resolution of `M` form a resolution of the generalized `χ`-eigenspace of
  `M`.
* `TauCeti.IsHighestWeightVector.generalizedCharacter_eq_top`: an irreducible module with a highest
  weight vector of weight `lam` is its own generalized `chi_lam`-eigenspace.
* `TauCeti.IsHighestWeightVector.tensorε_comp_incl_surjective`: for `M` irreducible of highest
  weight `lam` and `χ = chi_lam`, this is a resolution of `M`.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  §6.1.
* J. Bernstein, I. M. Gelfand and S. I. Gelfand, *Differential operators on the base affine space
  and a study of 𝔤-modules*, in *Lie Groups and their Representations* (Budapest, 1971), Halsted
  (1975), 21–64, §9.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open _root_.LieAlgebra _root_.LieModule Module TauCeti.UniversalEnvelopingAlgebra TensorProduct

open scoped exteriorPower.LieAction BalancedExtension.LieAction

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base}

local notation "𝔟" => borelSubalgebra H b
local notation "Φ" =>
  RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map K (LieSubalgebra.incl 𝔟))
local notation "Q" => L ⧸ LieSubalgebra.toLieSubmodule (borelSubalgebra H b)

/-- The wedge of the basis vectors of `L/𝔟` indexed by a set `S` of positive roots is a weight
vector of `⋀ⁿ(L/𝔟)` for the Cartan subalgebra, of weight `-∑_{α ∈ S} α`. -/
private theorem lie_exteriorPower_borelQuotientBasis
    [LinearOrder (posRoots (IsKilling.rootSystem H) b)] {n : ℕ} (y : 𝔟) (hy : (y : L) ∈ H)
    (S : Set.powersetCard (posRoots (IsKilling.rootSystem H) b) n) :
    ⁅y, (borelQuotientBasis H b).exteriorPower n S⁆ =
      (-∑ i ∈ S.val, (IsKilling.rootSystem H).root i ⟨y, hy⟩) •
        (borelQuotientBasis H b).exteriorPower n S := by
  rw [exteriorPower.LieAction.lie_def, (borelQuotientBasis H b).lieMap_exteriorPower_of_apply
    (toEnd K 𝔟 Q y) (fun i ↦ -(IsKilling.rootSystem H).root i ⟨y, hy⟩)
    (fun i ↦ by rw [toEnd_apply_apply, lie_borelQuotientBasis y hy]), Finset.sum_neg_distrib]

open Classical in
/-- The sets of `n` positive roots, as finsets of roots, are the sets of `n` elements of the type of
positive roots. -/
private theorem map_univ_powersetCard {J : Type*} [Fintype J] {γ : Type*} (n : ℕ)
    (f : J → Finset H.root → γ) :
    (Finset.univ : Finset (J × Set.powersetCard (posRoots (IsKilling.rootSystem H) b) n)).val.map
        (fun p ↦ f p.1 (p.2.val.map (Function.Embedding.subtype _))) =
      (((posRootsFinset (IsKilling.rootSystem H) b).powersetCard n ×ˢ Finset.univ).val.map
        fun q ↦ f q.2 q.1) := by
  classical
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
    (fun p _ ↦ (p.2.val.map (Function.Embedding.subtype _), p.1)) (fun p _ ↦ ?_)
    (fun p _ q _ h ↦ ?_) (fun q hq ↦ ?_) fun _ _ ↦ rfl
  · simp only [Finset.mem_val, Finset.mem_product, Finset.mem_powersetCard, Finset.card_map,
      Set.powersetCard.card_eq, Finset.mem_univ, and_true]
    refine fun i hi ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
    exact (mem_posRootsFinset _ _ _).mpr j.property
  · simp only [Prod.mk.injEq, Finset.map_inj] at h
    exact Prod.ext h.2 (Subtype.ext h.1)
  · simp only [Finset.mem_val, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_univ,
      and_true] at hq
    obtain ⟨hS, hn⟩ := hq
    let S : Finset (posRoots (IsKilling.rootSystem H) b) :=
      q.1.subtype (· ∈ posRoots (IsKilling.rootSystem H) b)
    have hS' : S.map (Function.Embedding.subtype _) = q.1 := by
      refine Finset.subtype_map_of_mem fun i hi ↦ ?_
      exact (mem_posRootsFinset _ _ _).mp (hS hi)
    refine ⟨(q.2, ⟨S, ?_⟩), Finset.mem_univ_val _, ?_⟩
    · rw [Set.powersetCard.mem_iff, ← Finset.card_map (Function.Embedding.subtype _), hS', hn]
    · exact Prod.ext hS' rfl

open Classical in
/-- **The Verma flag of `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))`.** With a basis of weight vectors of `M`, of
weights `μ j`, the induced module has a Verma flag with one factor `M(μ j - ∑_{α ∈ S} α)` for each
pair `(j, S)` of an index and a set `S` of `n` positive roots. -/
private theorem hasVermaFlag_balancedExtension_tensor_exteriorPower
    [LinearOrder (posRoots (IsKilling.rootSystem H) b)] {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {ι : Type*} [Fintype ι] (eM : Basis ι K M)
    {μ : ι → Dual K H} (heM : ∀ j (h : H), ⁅(h : L), eM j⁆ = μ j h • eM j) (n : ℕ)
    [Module (_root_.UniversalEnvelopingAlgebra K 𝔟) (M ⊗[K] ⋀[K]^n Q)]
    [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K 𝔟) (M ⊗[K] ⋀[K]^n Q)]
    (hE : ∀ (y : 𝔟) (t : M ⊗[K] ⋀[K]^n Q),
      _root_.UniversalEnvelopingAlgebra.ι K y • t = ⁅y, t⁆) :
    HasVermaFlag b (BalancedExtension Φ (M ⊗[K] ⋀[K]^n Q))
      ((Finset.univ : Finset (ι × Set.powersetCard (posRoots (IsKilling.rootSystem H) b) n)).val.map
        fun p ↦ μ p.1 - ∑ i ∈ p.2.val.map (Function.Embedding.subtype _),
          (IsKilling.rootSystem H).root i) := by
  -- The basis of `M ⊗ ⋀ⁿ(L/𝔟)` of the tensors of weight vectors.
  refine Basis.hasVermaFlag_balancedExtension
    (eM.tensorProduct ((borelQuotientBasis H b).exteriorPower n)) fun p x hx ↦ ?_
  have hM : ⁅(x : L), eM p.1⁆ = _ := heM p.1 ⟨x, hx⟩
  rw [hE, Basis.tensorProduct_apply', LieModule.lie_tmul_right,
    LieSubalgebra.coe_bracket_of_module (M := M), hM, lie_exteriorPower_borelQuotientBasis x hx,
    ← smul_tmul', tmul_smul, ← add_smul]
  simp [Finset.sum_map, sub_eq_add_neg]

namespace IsHighestWeightVector

variable [Fintype (IsKilling.rootSystem H).weylGroup] {M : Type w} [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M] [FiniteDimensional K M]
  {lam : Dual K H} {v : M}

/-- **The terms of the weak Bernstein–Gelfand–Gelfand resolution.** Let `M` be a
finite-dimensional irreducible `L`-module with a highest weight vector of weight `lam`, and let `𝔟`
act diagonally on `M ⊗ ⋀ⁿ(L/𝔟)`. Then the generalized eigenspace of the centre of `U(L)` for the
central character of `lam` in the induced module `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))` has a filtration by
`U(L)`-submodules whose factors are the Verma modules `M(w·lam)`, one for each element `w` of length
`n` of the Weyl group. The `U(𝔟)`-module structure of `M ⊗ ⋀ⁿ(L/𝔟)` is any one extending the
diagonal action of `𝔟`, for instance `TauCeti.UniversalEnvelopingAlgebra.asModule`. -/
theorem hasFiltrationFactors_generalizedCharacter_tensor_exteriorPower
    (hv : IsHighestWeightVector b lam v) (n : ℕ)
    [Module (_root_.UniversalEnvelopingAlgebra K 𝔟) (M ⊗[K] ⋀[K]^n Q)]
    [IsScalarTower K (_root_.UniversalEnvelopingAlgebra K 𝔟) (M ⊗[K] ⋀[K]^n Q)]
    (hE : ∀ (y : 𝔟) (t : M ⊗[K] ⋀[K]^n Q),
      _root_.UniversalEnvelopingAlgebra.ι K y • t = ⁅y, t⁆) :
    (lieSubmoduleOrderIso BalancedExtension.LieAction.ι_smul
      (generalizedCharacter K L (BalancedExtension Φ (M ⊗[K] ⋀[K]^n Q))
        (vermaCentralCharacter b lam))).HasFiltrationFactors (VermaModule b)
      ((Finset.univ.filter fun w ↦
          (weylCoxeterSystem (IsKilling.rootSystem H) b).length w = n).val.map
        fun w ↦ dotAction (IsKilling.rootSystem H) b w lam) := by
  classical
  let P := IsKilling.rootSystem H
  let : LinearOrder (posRoots P b) := linearOrderOfSTO WellOrderingRel
  -- A basis of weight vectors of `M`, of weights `μ j`.
  let eM := (isInternal_weightSpace K H M).collectedBasis fun χ ↦ finBasis K (weightSpace M χ)
  let μ : (Σ χ : Weight K H M, Fin (finrank K (weightSpace M χ))) → Dual K H :=
    fun j ↦ (j.1 : H →ₗ[K] K)
  have heM (j) (h : H) : ⁅(h : L), eM j⁆ = μ j h • eM j :=
    (mem_weightSpace _ _).mp ((isInternal_weightSpace K H M).collectedBasis_mem _ j) h
  have hflag := (hasVermaFlag_balancedExtension_tensor_exteriorPower eM heM n hE
    ).hasFiltrationFactors_generalizedCharacter BalancedExtension.LieAction.ι_smul
      (vermaCentralCharacter b lam)
  convert hflag using 1
  -- The factors are the `M(μ j - ∑_{α ∈ S} α)` with the central character of `lam`.
  rw [map_univ_powersetCard (f := fun j S ↦ μ j - ∑ i ∈ S, P.root i),
    hv.filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction eM heM n]
  simp only [length_weylCoxeterSystem_eq]

end IsHighestWeightVector

/-! ### The weak Bernstein–Gelfand–Gelfand resolution -/

section Resolution

open TauCeti.LieAlgebra.relativeStandardComplex

open scoped TauCeti.LieAlgebra.relativeStandardComplex

variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

variable (b) in
/-- The terms `M ⊗ (U(L) ⊗_{U(𝔟)} ⋀ⁿ(L/𝔟))` of the standard resolution of `M` are the sums of their
generalized eigenspaces for the centre: by the tensor identity they are the modules induced from
`M ⊗ ⋀ⁿ(L/𝔟)`, which have Verma flags. -/
private theorem iSup_generalizedCharacter_tensor_eq_top (n : ℕ) :
    ⨆ χ, generalizedCharacter K L (M ⊗[K] BalancedExtension Φ (⋀[K]^n Q)) χ = ⊤ := by
  classical
  let : LinearOrder (posRoots (IsKilling.rootSystem H) b) := linearOrderOfSTO WellOrderingRel
  -- A basis of weight vectors of `M`.
  let eM := (isInternal_weightSpace K H M).collectedBasis fun χ ↦ finBasis K (weightSpace M χ)
  have heM (j) (h : H) : ⁅(h : L), eM j⁆ = (j.1 : H →ₗ[K] K) h • eM j :=
    (mem_weightSpace _ _).mp ((isInternal_weightSpace K H M).collectedBasis_mem _ j) h
  let := asModule K 𝔟 (M ⊗[K] ⋀[K]^n Q)
  have := isScalarTower_asModule K 𝔟 (M ⊗[K] ⋀[K]^n Q)
  exact iSup_generalizedCharacter_eq_top_of_surjective
    (f := ((borelSubalgebra H b).balancedExtensionTensorEquiv M (asModule_ι_smul K 𝔟 _)
      (asModule_ι_smul K 𝔟 _)).toLieModuleHom) (LieModuleEquiv.surjective _)
    ((hasVermaFlag_balancedExtension_tensor_exteriorPower eM heM n
      (asModule_ι_smul K 𝔟 _)).iSup_generalizedCharacter_eq_top BalancedExtension.LieAction.ι_smul)

variable (b M) in
/-- **The central-character blocks of the standard resolution are exact in positive degrees.** For a
finite-dimensional `L`-module `M` and a character `χ` of the centre of `U(L)`, the generalized
`χ`-eigenspaces of the terms `M ⊗ (U(L) ⊗_{U(𝔟)} ⋀ⁿ(L/𝔟))` of the relative standard complex of
`(L, 𝔟)` tensored with `M` form an exact complex. -/
theorem exact_generalizedCharacterMap_tensorD
    (χ : Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L) →ₐ[K] K) (n : ℕ) :
    Function.Exact ((tensorD 𝔟 M (n + 1)).generalizedCharacterMap χ)
      ((tensorD 𝔟 M n).generalizedCharacterMap χ) :=
  LieModuleHom.generalizedCharacterMap_exact
    (exact_tensorD M (isCompl_negativeNilradical_borelSubalgebra H b) n)
    (iSup_generalizedCharacter_tensor_eq_top b (n + 2)) χ

variable (b M) in
/-- **The central-character blocks of the standard resolution are exact in degree zero.** For a
finite-dimensional `L`-module `M` and a character `χ` of the centre of `U(L)`, the generalized
`χ`-eigenspaces of `M ⊗ (U(L) ⊗_{U(𝔟)} (L/𝔟)) → M ⊗ (U(L) ⊗_{U(𝔟)} ⋀⁰(L/𝔟)) → M` form an exact
sequence. -/
theorem exact_generalizedCharacterMap_tensorD_zero_tensorε
    (χ : Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    Function.Exact ((tensorD 𝔟 M 0).generalizedCharacterMap χ)
      ((tensorε 𝔟 M).generalizedCharacterMap χ) :=
  LieModuleHom.generalizedCharacterMap_exact
    (exact_tensorD_zero_tensorε 𝔟 M)
    (iSup_generalizedCharacter_tensor_eq_top b 1) χ

variable (b M) in
/-- **The augmentation of a central-character block of the standard resolution is surjective.**
For a finite-dimensional `L`-module `M` and a character `χ` of the centre of `U(L)`, the
augmentation maps the generalized `χ`-eigenspace of `M ⊗ (U(L) ⊗_{U(𝔟)} ⋀⁰(L/𝔟))` onto the
generalized `χ`-eigenspace of `M`. -/
theorem generalizedCharacterMap_tensorε_surjective
    (χ : Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    Function.Surjective ((tensorε 𝔟 M).generalizedCharacterMap χ) :=
  LieModuleHom.generalizedCharacterMap_surjective (tensorε_surjective 𝔟 M)
    (iSup_generalizedCharacter_tensor_eq_top b 0) χ

namespace IsHighestWeightVector

variable [LieModule.IsIrreducible K L M] {lam : Dual K H} {v : M}

omit [FiniteDimensional K M] in
/-- An irreducible module with a highest weight vector of weight `lam` is its own generalized
eigenspace for the central character of `lam`. -/
theorem generalizedCharacter_eq_top (hv : IsHighestWeightVector b lam v) :
    generalizedCharacter K L M (vermaCentralCharacter b lam) = ⊤ :=
  isGeneralizedCharacterFinite_iff_generalizedCharacter_eq_top.mp
    (hv.hasInfinitesimalCharacter
      (lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero)).isGeneralizedCharacterFinite

/-- **The weak Bernstein–Gelfand–Gelfand resolution is augmented onto `M`.** Let `M` be a
finite-dimensional irreducible `L`-module with a highest weight vector of weight `lam`, and let
`D n` be the generalized eigenspace for the central character of `lam` of
`M ⊗ (U(L) ⊗_{U(𝔟)} ⋀ⁿ(L/𝔟))`. Then the augmentation maps `D 0` onto `M`. Together with
`TauCeti.exact_generalizedCharacterMap_tensorD` and
`TauCeti.exact_generalizedCharacterMap_tensorD_zero_tensorε`, this makes the `D n` a resolution
`⋯ → D 1 → D 0 → M → 0` of `M`. The tensor identity `LieSubalgebra.balancedExtensionTensorEquiv`,
restricted by `LieModuleEquiv.generalizedCharacterEquiv`, identifies `D n` with the module of
`TauCeti.IsHighestWeightVector.hasFiltrationFactors_generalizedCharacter_tensor_exteriorPower`,
which has a filtration by the Verma modules `M(w·lam)`, `w` of length `n`. -/
theorem tensorε_comp_incl_surjective (hv : IsHighestWeightVector b lam v) :
    Function.Surjective ((tensorε 𝔟 M).comp
      (generalizedCharacter K L (M ⊗[K] BalancedExtension Φ (⋀[K]^0 Q))
        (vermaCentralCharacter b lam)).incl) := fun m ↦ by
  obtain ⟨z, hz⟩ := generalizedCharacterMap_tensorε_surjective b M (vermaCentralCharacter b lam)
    ⟨m, hv.generalizedCharacter_eq_top ▸ LieSubmodule.mem_top m⟩
  exact ⟨z, by simpa using congrArg Subtype.val hz⟩

end IsHighestWeightVector

end Resolution

end TauCeti
