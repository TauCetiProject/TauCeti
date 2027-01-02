/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Submodule
public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Lattice
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.RepresentationTheory.Crystal.Basis.Content

import TauCeti.FieldTheory.RatFunc.RegularAlgebra
import TauCeti.QuantumGroups.HalfAlgebra.BosonSystem
import TauCeti.QuantumGroups.TwoSidedBoson.System.CrystalBasis

/-!
# The crystal basis of the half algebra

Let `f` be Lusztig's half algebra of a Cartan datum at `q`, over a field `K`, such that the quantum
factorials `[n]!` are nonzero at every `qᵢ = q^(dᵢ)`, and let `𝐟ᵢ`, `𝐞ᵢ` be Kashiwara's operators
`halfKashiwaraF`, `halfKashiwaraE`. Let `A` be a local ring with fraction field `K` whose maximal
ideal `𝔪` contains every `qᵢ⁻¹`. This file proves that the lattice `L(∞)`
(`TauCeti.halfCrystalLattice`) and the set `B(∞)` (`TauCeti.halfCrystalClasses`) form a crystal
basis of `f`.

In Kashiwara's conventions `q = v⁻¹`, so that `qᵢ⁻¹ = v^(dᵢ)`, and `A` is the ring of rational
functions in `v` that are regular at `v = 0`. Here the characteristic and the residue field are
arbitrary, and `A` need not be a valuation ring.

The set of a crystal basis in the sense of `TauCeti.IsCrystalBasis` consists of vectors, not of
classes. Here it consists of one vector `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` chosen in every class
(`TauCeti.contentWordClassRep`), and `B(∞)` is the set of the classes of these vectors. Kashiwara
proves the theorem together with the corresponding one for the modules `V(λ)`, by his grand loop.
Here it follows from `TauCeti.BosonSystem.isCrystalBasis` for the operators on the two sides of `f`,
and the `V(λ)` are not used.

## Main results

* `TauCeti.isCrystalBasis_half`: `L(∞)`, with the chosen vectors, is a crystal basis of `f`.
* `TauCeti.halfCrystalClasses_eq_range_residueBasis`, `TauCeti.linearIndepOn_halfCrystalClasses`:
  `B(∞)` is the basis of `L(∞) / 𝔪 L(∞)` that belongs to this crystal basis, and so it is linearly
  independent.
* `TauCeti.list_prod_halfKashiwaraF_notMem_smul_halfCrystalLattice`: the vectors
  `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` are not in `𝔪 L(∞)`, so that their classes are in `B(∞)`.
* `TauCeti.list_prod_halfKashiwaraF_eq_one_iff`: `1` is the only one of these vectors that every
  `𝐞ᵢ` maps into `𝔪 L(∞)`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), Theorem 4 and §4.
-/

public section

noncomputable section

namespace TauCeti

open _root_.IsLocalRing

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i n, quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
/-- Kashiwara's lowering operators. -/
local notation "𝐟" => fun i => halfKashiwaraF χ hχ i (cartanBraiding_self D q i) (hgen i)
/-- Kashiwara's raising operators. -/
local notation "𝐞" => fun i => halfKashiwaraE χ hχ i (cartanBraiding_self D q i) (hgen i)
/-- The lattice `L(∞)`. -/
local notation "L∞[" A "]" => halfCrystalLattice χ hχ (cartanBraiding_self D q) hgen A

private theorem halfBosonSystem_F_eq : (halfBosonSystem D q hgen).F = 𝐟 :=
  funext (halfBosonSystem_F D q hgen)

private theorem halfBosonSystem_E_eq : (halfBosonSystem D q hgen).E = 𝐞 :=
  funext (halfBosonSystem_E D q hgen)

/-- The lattice of all words of the system `halfBosonSystem` is `L(∞)`. -/
private theorem wordLattice_halfBosonSystem (A : Type*) [CommSemiring A] [Algebra A K] :
    wordLattice A (halfBosonSystem D q hgen).F (halfBosonSystem D q hgen).u = L∞[A] := by
  rw [halfCrystalLattice_def, halfBosonSystem_F_eq, halfBosonSystem_u]

private theorem halfBosonSystem_u_ne_zero : (halfBosonSystem D q hgen).u ≠ 0 := by simp

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]
  (hA : ∀ i, (q ^ D.symmetrizer i)⁻¹ ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
include hA

private theorem halfBosonSystem_param_mem (i : ι) :
    (halfBosonSystem D q hgen).param i ∈ IsLocalization.coeSubmodule K (maximalIdeal A) := by
  rw [halfBosonSystem_param]
  exact hA i

/-- **The crystal basis of the half algebra** of a Cartan datum at `q`. Let the quantum factorials
be nonzero at every `qᵢ = q^(dᵢ)`, and let `A` be a local ring with fraction field `K` whose maximal
ideal `𝔪` contains every `qᵢ⁻¹`. Then Kashiwara's lattice `L(∞)` over `A`, with one of the vectors
`𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` chosen in every class modulo `𝔪`, is a crystal basis for the operators
`𝐟ᵢ = halfKashiwaraF` and `𝐞ᵢ = halfKashiwaraE`. -/
theorem isCrystalBasis_half [IsFractionRing A K] : IsCrystalBasis 𝐟 𝐞 (halfGradedPiece χ hχ) L∞[A]
    (Set.range (contentWordClassRep A 𝐟 1)) := by
  have hspan : Submodule.span K (Set.range fun w : List ι =>
      (w.map (halfBosonSystem D q hgen).F).prod (halfBosonSystem D q hgen).u) = ⊤ := by
    rw [← wordLattice_def, wordLattice_halfBosonSystem,
      ← span_halfCrystalLattice_eq_top (O := K) (cartanBraiding_self D q) hgen, Submodule.span_eq]
  have h : IsCrystalBasis _ _ _ _ (Set.range (contentWordClassRep A (halfBosonSystem D q hgen).F
      (halfBosonSystem D q hgen).u)) :=
    BosonSystem.isCrystalBasis (halfBosonSystem_param_mem hgen hA) (halfBosonSystem_u_ne_zero hgen)
      hspan
  rw [wordLattice_halfBosonSystem, halfBosonSystem_F_eq, halfBosonSystem_E_eq,
    halfBosonSystem_piece, halfBosonSystem_u] at h
  exact h

/-- **`B(∞)` is the basis of `L(∞) / 𝔪 L(∞)` given by the crystal basis of the half algebra**, for a
Cartan datum at `q` such that the quantum factorials are nonzero at every `qᵢ = q^(dᵢ)`, and a local
ring `A` with fraction field `K` whose maximal ideal `𝔪` contains every `qᵢ⁻¹`. -/
theorem halfCrystalClasses_eq_range_residueBasis [IsFractionRing A K] :
    halfCrystalClasses χ hχ (cartanBraiding_self D q) hgen A =
      Set.range (isCrystalBasis_half hgen hA).residueBasis := by
  rw [halfCrystalClasses_def]
  exact (isCrystalBasis_half hgen hA).wordResidueClasses_eq_range_residueBasis
    mem_range_contentWordClassRep_self (halfCrystalLattice_def ..)

/-- **`B(∞)` is linearly independent** over the residue field `A / 𝔪`, for a Cartan datum at `q`
such that the quantum factorials are nonzero at every `qᵢ = q^(dᵢ)`, and a local ring `A` with
fraction field `K` whose maximal ideal `𝔪` contains every `qᵢ⁻¹`. As it spans `L(∞) / 𝔪 L(∞)`
(`TauCeti.span_halfCrystalClasses`), it is a basis. -/
theorem linearIndepOn_halfCrystalClasses [IsFractionRing A K] :
    LinearIndepOn (A ⧸ maximalIdeal A) id
      (halfCrystalClasses χ hχ (cartanBraiding_self D q) hgen A) := by
  rw [halfCrystalClasses_eq_range_residueBasis hgen hA]
  exact (isCrystalBasis_half hgen hA).residueBasis.linearIndependent.linearIndepOn_id

/-- **No vector `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` is in `𝔪 L(∞)`**, for a Cartan datum at `q` such that the
quantum factorials are nonzero at every `qᵢ = q^(dᵢ)`, and a local ring `A` with a map to `K` whose
maximal ideal `𝔪` contains elements that are mapped to the `qᵢ⁻¹`. So the operators `𝐟ᵢ` map `B(∞)`
to itself and send no member to zero. -/
theorem list_prod_halfKashiwaraF_notMem_smul_halfCrystalLattice (w : List ι) :
    (w.map 𝐟).prod 1 ∉ maximalIdeal A • L∞[A] := by
  have h := BosonSystem.notMem_smul_wordLattice_of_mem_classes (halfBosonSystem_param_mem hgen hA)
    (halfBosonSystem_u_ne_zero hgen)
    (isOperatorWord_iff_exists_list.2 ⟨w, rfl, rfl⟩).mem_contentWordClasses
  rwa [wordLattice_halfBosonSystem, halfBosonSystem_F_eq, halfBosonSystem_u] at h

/-- **The vector `1` is the only vector `𝐟_(i₁) ⋯ 𝐟_(iₗ) 1` that every `𝐞ᵢ` maps into `𝔪 L(∞)`**,
for a Cartan datum at `q` such that the quantum factorials are nonzero at every `qᵢ = q^(dᵢ)`, and a
local ring `A` with a map to `K` whose maximal ideal `𝔪` contains elements that are mapped to the
`qᵢ⁻¹`. -/
theorem list_prod_halfKashiwaraF_eq_one_iff (w : List ι) :
    (w.map 𝐟).prod 1 = 1 ↔ ∀ i, 𝐞 i ((w.map 𝐟).prod 1) ∈ maximalIdeal A • L∞[A] := by
  have h := BosonSystem.IsWord.eq_u_iff (halfBosonSystem_param_mem hgen hA)
    (isOperatorWord_iff_exists_list.2 ⟨w, rfl, rfl⟩)
  rwa [wordLattice_halfBosonSystem, halfBosonSystem_F_eq, halfBosonSystem_E_eq,
    halfBosonSystem_u] at h

omit hA in
open RationalSpecialization in
/-- Kashiwara's case. Over the field `k(T)` of rational functions let `f` be the half algebra of a
Cartan datum at `T⁻¹`. Then `B(∞)` is linearly independent for the ring of the functions regular at
`T = 0`. -/
example (k : Type*) [Field k] (D : CartanDatum ι X Y)
    (hgen : ∀ i n, quantumFactorial ((RatFunc.X : RatFunc k)⁻¹ ^ D.symmetrizer i) n ≠ 0) :
    LinearIndepOn (regularSubring (0 : k) ⧸ maximalIdeal (regularSubring (0 : k))) id
      (halfCrystalClasses (cartanBraiding D (RatFunc.X : RatFunc k)⁻¹) (cartanBraiding_symm D _)
        (cartanBraiding_self D _) hgen (regularSubring (0 : k))) := by
  refine linearIndepOn_halfCrystalClasses hgen fun i => ?_
  rw [inv_pow, inv_inv]
  refine (IsLocalization.mem_coeSubmodule _ _).2 ⟨zeroUniformizer k ^ D.symmetrizer i,
    Ideal.pow_mem_of_mem _ ?_ _ (D.symmetrizer_pos i), by simp [Algebra.algebraMap_ofSubring]⟩
  rw [maximalIdeal_regularSubring, RingHom.mem_ker]
  simp

end TauCeti
