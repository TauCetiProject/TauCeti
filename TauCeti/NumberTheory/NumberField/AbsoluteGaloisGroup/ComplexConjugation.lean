/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Complex conjugations in the absolute Galois group

Let `F` be a field and `v` an infinite place of `F`. An element `c` of the absolute Galois group
`G_F = Gal(F^alg/F)` is a *complex conjugation at `v`* if `ι ∘ c = conj ∘ ι` for some embedding
`ι : F^alg →+* ℂ` lying above `v`, that is, Mathlib's `NumberField.ComplexEmbedding.IsConj ι c`
for an `ι` whose restriction to `F` defines `v`. This is a predicate rather than a chosen element,
so that no statement depends on a choice of `ι`; the elements it describes are the images of the
nontrivial element of `Gal(ℂ/ℝ)` under the embeddings of decomposition groups at `v`.

Complex conjugations exist exactly at the real places. Each has order two, and at a real place
they form a single conjugacy class of `G_F`: changing `ι` to `ι ∘ σ` replaces `c` by `σ⁻¹ c σ`,
and any two embeddings above a real place differ in this way. Every complex conjugation acts on
the roots of unity by inversion, so the `ℓ`-adic cyclotomic character takes the value `-1` on it.
These are the inputs to the oddness of two-dimensional Galois representations.

## Main definitions

* `TauCeti.GaloisRep.IsComplexConjugation v c`: `c ∈ G_F` is a complex conjugation at the
  infinite place `v`.

## Main results

* `TauCeti.GaloisRep.IsComplexConjugation.isReal`: complex conjugations live at real places.
* `TauCeti.GaloisRep.exists_isComplexConjugation`: every real place has a complex conjugation.
* `TauCeti.GaloisRep.IsComplexConjugation.mul_self`,
  `TauCeti.GaloisRep.IsComplexConjugation.map_mul_self`,
  `TauCeti.GaloisRep.IsComplexConjugation.ne_one`,
  `TauCeti.GaloisRep.IsComplexConjugation.orderOf_eq_two`: a complex conjugation is an involution
  of order exactly two.
* `TauCeti.GaloisRep.IsComplexConjugation.inv_mul_mul`: the conjugate `σ⁻¹ c σ` of a complex
  conjugation at `v` is again a complex conjugation at `v`.
* `TauCeti.GaloisRep.IsComplexConjugation.isComplexConjugation_iff_isConj`: the complex
  conjugations at `v` are exactly the conjugates of any one of them.
* `TauCeti.GaloisRep.IsComplexConjugation.localCyclotomicCharacter_eq_neg_one`,
  `TauCeti.GaloisRep.IsComplexConjugation.localModularCyclotomicCharacter_eq_neg_one`:
  `χ_ℓ(c) = -1`, and `χ_N(c) = -1` mod `N`.
* `TauCeti.GaloisRep.isComplexConjugation_iff_mem_complexConjugations`: over `ℚ`, these are the
  complex conjugations `TauCeti.NumberField.complexConjugations` of `ℚ^alg`.
* `NumberField.InfinitePlace.IsReal.isComplexConjugation_mapOfAlgebra`: at a real place `v`, every
  nontrivial element of `G_{F_v}` maps to a complex conjugation at `v` in `G_F`.
* `AlgEquiv.not_forall_apply_eq_conj_of_isTotallyComplex`: over a totally complex field no
  automorphism acts as complex conjugation.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, (1.3.8).
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- `c ∈ G_F` is a **complex conjugation at the infinite place `v`**: there is an embedding
`ι : F^alg →+* ℂ` above `v` with `ι ∘ c = conj ∘ ι`. -/
def IsComplexConjugation (v : InfinitePlace F) (c : Field.absoluteGaloisGroup F) : Prop :=
  ∃ ι : AlgebraicClosure F →+* ℂ,
    InfinitePlace.mk (ι.comp (algebraMap F (AlgebraicClosure F))) = v ∧ ComplexEmbedding.IsConj ι c

variable {v : InfinitePlace F} {c c' : Field.absoluteGaloisGroup F}

/-- Unfolding lemma for `IsComplexConjugation`. -/
theorem isComplexConjugation_iff :
    IsComplexConjugation v c ↔ ∃ ι : AlgebraicClosure F →+* ℂ,
      InfinitePlace.mk (ι.comp (algebraMap F (AlgebraicClosure F))) = v ∧
        ComplexEmbedding.IsConj ι c :=
  Iff.rfl

/-- **Complex conjugations live at real places**: the embedding of `F` under an embedding `ι` of
`F^alg` conjugated by an element fixing `F` is real. -/
theorem IsComplexConjugation.isReal (h : IsComplexConjugation v c) : v.IsReal := by
  obtain ⟨ι, rfl, hι⟩ := h
  exact isReal_mk_iff.mpr hι.isReal_comp

/-- There are no complex conjugations at a complex place. -/
theorem not_isComplexConjugation_of_isComplex (hv : v.IsComplex) : ¬IsComplexConjugation v c :=
  fun h ↦ not_isReal_iff_isComplex.mpr hv h.isReal

/-- A complex conjugation is an involution. -/
theorem IsComplexConjugation.mul_self (h : IsComplexConjugation v c) : c * c = 1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hι)

/-- A complex conjugation acts by an involution under every monoid homomorphism, for instance
under a representation of `G_F`. -/
theorem IsComplexConjugation.map_mul_self {N H : Type*} [MulOneClass N] [FunLike H
    (Field.absoluteGaloisGroup F) N] [MonoidHomClass H (Field.absoluteGaloisGroup F) N] (f : H)
    (h : IsComplexConjugation v c) : f c * f c = 1 := by
  rw [← map_mul, h.mul_self, map_one]

/-- A complex conjugation is its own inverse. -/
theorem IsComplexConjugation.inv_eq (h : IsComplexConjugation v c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_left h.mul_self

/-- A complex conjugation is not the identity: `F^alg` is algebraically closed, so it has no real
embedding. -/
theorem IsComplexConjugation.ne_one (h : IsComplexConjugation v c) : c ≠ 1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact (ComplexEmbedding.isConj_ne_one_iff hι).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal ι)

/-- **A complex conjugation has order two.** -/
theorem IsComplexConjugation.orderOf_eq_two (h : IsComplexConjugation v c) : orderOf c = 2 := by
  obtain ⟨ι, -, hι⟩ := id h
  exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hι h.ne_one

/-- **Changing the embedding conjugates the complex conjugation**: if `c` is the conjugation of
`ι`, then `σ⁻¹ c σ` is the conjugation of `ι ∘ σ`, which lies above the same place. -/
theorem IsComplexConjugation.inv_mul_mul (h : IsComplexConjugation v c)
    (σ : Field.absoluteGaloisGroup F) : IsComplexConjugation v (σ⁻¹ * c * σ) := by
  obtain ⟨ι, rfl, hι⟩ := h
  refine ⟨_, ?_, hι.comp σ⟩
  congr 1
  ext x
  exact congrArg ι (AlgEquiv.commutes (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) x)

/-- **Every real place has a complex conjugation**: extend the real embedding of `F` attached to
`v` to `F^alg`; the resulting place of `F^alg` is complex above a real place, hence ramified, and
Mathlib's `NumberField.InfinitePlace.exists_isConj_of_isRamified` supplies its conjugation. -/
theorem exists_isComplexConjugation (hv : v.IsReal) : ∃ c, IsComplexConjugation v c := by
  have : CharZero F := v.embedding.charZero
  let := v.embedding.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hι : InfinitePlace.mk ((ι : AlgebraicClosure F →+* ℂ).comp (algebraMap F _)) = v := by
    have : (ι : AlgebraicClosure F →+* ℂ).comp (algebraMap F _) = v.embedding :=
      RingHom.ext fun x ↦ ι.commutes x
    rw [this, mk_embedding]
  obtain ⟨c, hc⟩ := exists_isConj_of_isRamified (k := F) (φ := (ι : AlgebraicClosure F →+* ℂ))
    (isRamified_iff.mpr ⟨IsTotallyComplex.isComplex _, by rw [comap_mk, hι]; exact hv⟩)
  exact ⟨c, ι, hι, hc⟩

/-- **Complex conjugations at a place are conjugate.** Two embeddings of `F^alg` above the real
place `v` agree on `F`, so they differ by an element `σ ∈ G_F`, which conjugates one complex
conjugation into the other. -/
theorem IsComplexConjugation.isConj (h : IsComplexConjugation v c)
    (h' : IsComplexConjugation v c') : IsConj c c' := by
  have : CharZero F := v.embedding.charZero
  obtain ⟨ι, hιv, hι⟩ := h
  obtain ⟨ι', hι'v, hι'⟩ := h'
  -- The restrictions of `ι` and `ι'` to `F` define the same real place, so they are equal.
  have heq : ι.comp (algebraMap F _) = ι'.comp (algebraMap F _) := by
    rcases mk_eq_iff.mp (hιv.trans hι'v.symm) with h | h
    · exact h
    · rwa [ComplexEmbedding.isReal_iff.mp hι.isReal_comp] at h
  obtain ⟨σ, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) ι ι' heq
  exact isConj_iff.mpr ⟨σ, (hι.comp σ.symm).ext hι'⟩

/-- **The complex conjugations at `v` form one conjugacy class**: given one complex conjugation
`c` at `v`, the others are exactly the conjugates of `c`. -/
theorem IsComplexConjugation.isComplexConjugation_iff_isConj (h : IsComplexConjugation v c) :
    IsComplexConjugation v c' ↔ IsConj c c' := by
  refine ⟨h.isConj, fun hc ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := isConj_iff.mp hc
  simpa using h.inv_mul_mul σ⁻¹

/-- **Complex conjugation has cyclotomic character `-1`**: `χ_ℓ(c) = -1`, since `c` inverts every
root of unity. -/
theorem IsComplexConjugation.localCyclotomicCharacter_eq_neg_one (ℓ : ℕ) [Fact ℓ.Prime]
    (h : IsComplexConjugation v c) : localCyclotomicCharacter ℓ F c = -1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact localCyclotomicCharacter_eq_neg_one_of_isConj ℓ hι

/-- **Complex conjugation has cyclotomic character `-1` mod `N`**: `χ_N(c) = -1`, since `c`
inverts every root of unity. -/
theorem IsComplexConjugation.localModularCyclotomicCharacter_eq_neg_one (N : ℕ) [NeZero (N : F)]
    (h : IsComplexConjugation v c) : localModularCyclotomicCharacter F N c = -1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact localModularCyclotomicCharacter_eq_neg_one_of_isConj N hι

/-- Over `ℚ`, the complex conjugations at the infinite place are the complex conjugations
`TauCeti.NumberField.complexConjugations` of `ℚ^alg`: every embedding of `ℚ^alg` lies above the
unique infinite place of `ℚ`. -/
theorem isComplexConjugation_iff_mem_complexConjugations {v : InfinitePlace ℚ}
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} :
    IsComplexConjugation v c ↔
      c ∈ TauCeti.NumberField.complexConjugations (AlgebraicClosure ℚ) := by
  rw [TauCeti.NumberField.mem_complexConjugations_iff]
  exact ⟨fun ⟨ι, _, hι⟩ ↦ ⟨ι, hι⟩, fun ⟨ι, hι⟩ ↦ ⟨ι, Subsingleton.elim _ _, hι⟩⟩

/-- **The absolute Galois group of a real completion consists of complex conjugations.** At a real
place `v` of `F`, every nontrivial `τ ∈ G_{F_v}` acts on `F^alg`, through `G_{F_v} → G_F`, as a
complex conjugation at `v`. -/
theorem _root_.NumberField.InfinitePlace.IsReal.isComplexConjugation_mapOfAlgebra (hv : v.IsReal)
    [Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    [IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion)]
    {τ : Field.absoluteGaloisGroup v.Completion} (hτ : τ ≠ 1) :
    IsComplexConjugation v (Field.absoluteGaloisGroup.mapOfAlgebra F v.Completion τ) := by
  -- `G_{F_v}` has order two, so `τ` is the complex conjugation of `F_v` at its real embedding
  have hv' : (InfinitePlace.mk (Completion.extensionEmbedding v)).IsReal :=
    isReal_mk_iff.mpr <| ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
      rw [ComplexEmbedding.conjugate_coe_eq, ← Completion.extensionEmbeddingOfIsReal_apply hv,
        Complex.conj_ofReal]
  obtain ⟨c, hc⟩ := exists_isComplexConjugation hv'
  obtain rfl : τ = c := ((Nat.card_eq_two_iff' 1).mp
    (TauCeti.ClassFieldTheory.natCard_fieldAbsoluteGaloisGroup_of_isReal v hv)).unique hτ hc.ne_one
  obtain ⟨ι, hιv, hι⟩ := hc
  have hemb : (Completion.extensionEmbedding v).comp (algebraMap F v.Completion) = v.embedding :=
    RingHom.ext fun x ↦ by
      simp [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply]
  refine ⟨ι.comp (algebraMap _ _), ?_, RingHom.ext fun x ↦ ?_⟩
  · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq F v.Completion, ← RingHom.comp_assoc, ← comap_mk, hιv, comap_mk,
      hemb, mk_embedding]
  · exact (hι.eq _).symm.trans
      (congrArg ι (absoluteGaloisGroup_mapOfAlgebra_commutes F v.Completion τ x).symm)

open scoped ComplexConjugate in
/-- Over a totally complex field `L`, no `L`-automorphism `g` of an extension `Ω` acts as complex
conjugation for an embedding `Ω → ℂ`: it would make the embedding of `L` real. -/
theorem _root_.AlgEquiv.not_forall_apply_eq_conj_of_isTotallyComplex {L Ω : Type*} [Field L]
    [IsTotallyComplex L] [Field Ω] [Algebra L Ω] (g : Ω ≃ₐ[L] Ω) (σ : Ω →+* ℂ) :
    ¬∀ x, σ (g x) = conj (σ x) := fun h ↦
  IsTotallyComplex.complexEmbedding_not_isReal _
    (ComplexEmbedding.IsConj.isReal_comp (σ := g) (RingHom.ext fun x ↦ (h x).symm))

end TauCeti.GaloisRep
