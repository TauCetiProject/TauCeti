/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.ExteriorPower.LieModule
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Flag
public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.MultiplicityOne
import TauCeti.Algebra.Lie.Quotient
import TauCeti.Algebra.Lie.Weights.Diagonalizable

/-!
# The terms of the weak Bernstein–Gelfand–Gelfand resolution

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, a base `b` of its root system and the
corresponding Borel subalgebra `𝔟`. Let `M` be a finite-dimensional irreducible `L`-module with a
highest weight vector of weight `lam`.

The relative standard complex `U(L) ⊗_{U(𝔟)} ⋀ⁿ(L/𝔟)` of the pair `(L, 𝔟)` is exact in positive
degrees (`TauCeti.LieAlgebra.relativeStandardComplex_exactAt`), and so is its tensor product with
`M`. By the tensor identity `LieSubalgebra.balancedExtensionTensorEquiv`, the term of degree `n` of
that tensor product is the module `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))` induced from the diagonal action of
`𝔟`. The weak Bernstein–Gelfand–Gelfand resolution of `M` is cut out of this complex by the
generalized eigenspaces of the centre of `U(L)` for the central character `chi_lam` of `lam`. This
file computes those eigenspaces:

* **The generalized `chi_lam`-eigenspace of `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))` has a filtration whose
  factors are the Verma modules `M(w·lam)`, one for each element `w` of length `n` of the Weyl
  group**, where `w·lam = w(lam + ρ) - ρ` is the dot action.

These factors are the summands of the term of degree `n` of the strong resolution
`TauCeti.IsDominantIntegral.bggComplex`; here they are only the factors of a filtration.

## The argument

The quotient `L/𝔟` has a basis of weight vectors, the classes of the root vectors of the negative
nilradical, of weights `-α` for the positive roots `α`; so `⋀ⁿ(L/𝔟)` has a basis of weight vectors
of weights `-∑_{α ∈ S} α`, for the sets `S` of `n` positive roots
(`Module.Basis.lieMap_exteriorPower_of_apply`). With a basis of weight vectors of `M`, of weights
`μ j`, the tensor product `M ⊗ ⋀ⁿ(L/𝔟)` has a basis of weight vectors of weights
`μ j - ∑_{α ∈ S} α`. The induced module then has a Verma flag with one factor `M(μ j - ∑_{α ∈ S} α)`
for each pair `(j, S)` (`Module.Basis.hasVermaFlag_balancedExtension`), and its generalized
`chi_lam`-eigenspace has a filtration by the factors with the central character of `lam`
(`TauCeti.HasVermaFlag.hasFiltrationFactors_generalizedCharacter`). These are the
`M(w·lam)` with `w` of length `n`, each once
(`TauCeti.IsHighestWeightVector.filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction`).

## Main results

* `TauCeti.IsHighestWeightVector.hasFiltrationFactors_generalizedCharacter_tensor_exteriorPower`:
  the Verma factors of the generalized `chi_lam`-eigenspace of `U(L) ⊗_{U(𝔟)} (M ⊗ ⋀ⁿ(L/𝔟))`.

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

open LieAlgebra LieModule Module TauCeti.UniversalEnvelopingAlgebra TensorProduct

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

variable (b) in
/-- The classes of the root vectors of the negative nilradical form a basis of `L/𝔟`, indexed by
the positive roots. -/
private noncomputable def quotientBasis :
    Basis (posRoots (IsKilling.rootSystem H) b) K Q :=
  (negativeNilradicalBasis H b).map
    ((𝔟).toLieSubmodule.quotientEquivOfIsCompl (negativeNilradical H b : Submodule K L)
      (isCompl_negativeNilradical_borelSubalgebra H b).symm).symm

/-- The basis vector of `L/𝔟` of index `α` is the class of the root vector of `-α`. -/
private theorem quotientBasis_apply (i : posRoots (IsKilling.rootSystem H) b) :
    quotientBasis b i = LieSubmodule.Quotient.mk (negativeNilradicalBasis H b i : L) := by
  rw [quotientBasis, Basis.map_apply]
  exact LieSubmodule.quotientEquivOfIsCompl_symm_apply _ (negativeNilradical H b : Submodule K L)
    _ (negativeNilradicalBasis H b i)

/-- An element `h` of the Cartan subalgebra, seen in `𝔟`, acts on the basis vector of `L/𝔟` of
index `α` by `-α h`. -/
private theorem lie_quotientBasis (y : 𝔟) (hy : (y : L) ∈ H)
    (i : posRoots (IsKilling.rootSystem H) b) :
    ⁅y, quotientBasis b i⁆ = -(IsKilling.rootSystem H).root i ⟨y, hy⟩ • quotientBasis b i := by
  have h : ⁅(y : L), (negativeNilradicalBasis H b i : L)⁆ = _ :=
    lie_negativeNilradicalBasis b i ⟨y, hy⟩
  rw [quotientBasis_apply, ← LieSubmodule.Quotient.mk'_apply, ← LieModuleHom.map_lie,
    LieSubmodule.Quotient.mk'_apply, LieSubalgebra.coe_bracket_of_module, h,
    ← LieSubmodule.Quotient.mk'_apply, map_smul]

/-- The wedge of the basis vectors of `L/𝔟` indexed by a set `S` of positive roots is a weight
vector of `⋀ⁿ(L/𝔟)` for the Cartan subalgebra, of weight `-∑_{α ∈ S} α`. -/
private theorem lie_exteriorPower_quotientBasis
    [LinearOrder (posRoots (IsKilling.rootSystem H) b)] {n : ℕ} (y : 𝔟) (hy : (y : L) ∈ H)
    (S : Set.powersetCard (posRoots (IsKilling.rootSystem H) b) n) :
    ⁅y, (quotientBasis b).exteriorPower n S⁆ =
      (-∑ i ∈ S.val, (IsKilling.rootSystem H).root i ⟨y, hy⟩) •
        (quotientBasis b).exteriorPower n S := by
  rw [exteriorPower.LieAction.lie_def, (quotientBasis b).lieMap_exteriorPower_of_apply
    (toEnd K 𝔟 Q y) (fun i ↦ -(IsKilling.rootSystem H).root i ⟨y, hy⟩)
    (fun i ↦ by rw [toEnd_apply_apply, lie_quotientBasis y hy]), Finset.sum_neg_distrib]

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
  -- The basis of `M ⊗ ⋀ⁿ(L/𝔟)` of the tensors of weight vectors.
  let eE := eM.tensorProduct ((quotientBasis b).exteriorPower n)
  let ν (p : (Σ χ : Weight K H M, Fin (finrank K (weightSpace M χ))) ×
      Set.powersetCard (posRoots P b) n) : Dual K H :=
    μ p.1 - ∑ i ∈ p.2.val.map (Function.Embedding.subtype _), P.root i
  have heE (p) (x : 𝔟) (hx : (x : L) ∈ H) :
      _root_.UniversalEnvelopingAlgebra.ι K x • eE p = ν p ⟨x, hx⟩ • eE p := by
    have hM : ⁅(x : L), eM p.1⁆ = _ := heM p.1 ⟨x, hx⟩
    rw [hE, Basis.tensorProduct_apply', LieModule.lie_tmul_right,
      LieSubalgebra.coe_bracket_of_module (M := M), hM, lie_exteriorPower_quotientBasis x hx,
      ← smul_tmul', tmul_smul, ← add_smul]
    simp [ν, P, Finset.sum_map, sub_eq_add_neg]
  have hflag := (eE.hasVermaFlag_balancedExtension heE).hasFiltrationFactors_generalizedCharacter
    BalancedExtension.LieAction.ι_smul (vermaCentralCharacter b lam)
  convert hflag using 1
  -- The factors are the `M(μ j - ∑_{α ∈ S} α)` with the central character of `lam`.
  rw [map_univ_powersetCard (f := fun j S ↦ μ j - ∑ i ∈ S, P.root i),
    hv.filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction eM heM n]
  simp only [length_weylCoxeterSystem_eq]

end IsHighestWeightVector

end TauCeti
