/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# The CM type of the cyclotomic prime-sum host

The inclusion of the imaginary quadratic base in `ℂ` selects one embedding of the host
above each infinite place. This is the CM type used to orient the archimedean Weil data.
Its members are exactly the already chosen cyclotomic label embeddings, so weights on
cyclotomic labels can also be read as weights on this CM type.

The labeling convention follows `New.Parameters.placeMulEquiv` in
`New/Reduction/Data/FieldsAndPlaces.lean` of lsernau/grh-lean at `72fead1`.
We use `CMType.ofPair`, `CMType.induced` and
`CMType.equivInfinitePlace` for the type and its representatives.
-/

public noncomputable section

open NumberField

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- The CM type comprising the embeddings of the host that extend the fixed complex inclusion
of its imaginary quadratic base. -/
def hostCMType : CMType (P.hostField s) := by
  let φ : P.baseField →+* ℂ := algebraMap P.baseField ℂ
  have hφ : star φ ≠ φ := fun h ↦
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.mpr h)
  have hall (ψ : P.baseField →+* ℂ) : ψ = φ ∨ ψ = star φ := by
    rcases InfinitePlace.mk_eq_iff.mp
        (Subsingleton.elim (InfinitePlace.mk ψ) (InfinitePlace.mk φ)) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa only [ComplexEmbedding.conjugate, star_star] using congrArg star h)
  exact (CMType.ofPair φ hφ hall).induced (algebraMap P.baseField (P.hostField s))

/-- Membership in the host CM type is the condition of restricting to the chosen inclusion. -/
@[simp]
theorem mem_hostCMType {φ : P.hostField s →+* ℂ} :
    φ ∈ P.hostCMType s ↔ φ.comp (algebraMap P.baseField (P.hostField s)) =
      algebraMap P.baseField ℂ := by
  simp [hostCMType]

/-- The host CM type selects the embeddings sending the quadratic generator to the upper
half-plane. -/
theorem mem_hostCMType_iff_im_baseRoot_pos {φ : P.hostField s →+* ℂ} :
    φ ∈ P.hostCMType s ↔ 0 < (φ (algebraMap P.baseField (P.hostField s) P.baseRoot)).im := by
  have hpos (ψ : P.hostField s →+* ℂ) (hψ : ψ ∈ P.hostCMType s) :
      0 < (ψ (algebraMap P.baseField (P.hostField s) P.baseRoot)).im := by
    have h := RingHom.congr_fun ((P.mem_hostCMType s).mp hψ) P.baseRoot
    rw [RingHom.comp_apply, IntermediateField.algebraMap_apply, P.coe_baseRoot] at h
    rw [h, QuadraticAlgebra.sqrtRadicand_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg P.d))]
    have hd : (0 : ℝ) < P.d := by exact_mod_cast P.prime_d.pos
    simpa using Real.sqrt_pos.2 hd
  refine ⟨hpos φ, fun h ↦ ?_⟩
  by_contra hφ
  have hstar := hpos (star φ) (((P.hostCMType s).star_mem_iff φ).mpr hφ)
  simp only [RingHom.star_apply, RCLike.star_def, Complex.conj_im] at hstar
  linarith

/-- Above any infinite place the host CM type chooses the embedding of the associated label. -/
@[simp]
theorem embedding_hostCMType (w : InfinitePlace (P.hostField s)) :
    (P.hostCMType s).embedding w = (P.hostEmbedding s (P.hostPlaceEquiv s w)).toRingHom := by
  exact (P.hostCMType s).embedding_eq_iff.mpr ⟨by simp, by simp⟩

/-- Index the embeddings of the host CM type by the cyclotomic labels of their places. -/
def hostCMTypeEquiv : P.hostCMType s ≃ (ZMod (P.q₁ s))ˣ :=
  (P.hostCMType s).equivInfinitePlace.trans (P.hostPlaceEquiv s)

/-- Read a CM type member's label from the infinite place it induces. -/
@[simp]
theorem hostCMTypeEquiv_apply (φ : P.hostCMType s) :
    P.hostCMTypeEquiv s φ = P.hostPlaceEquiv s (InfinitePlace.mk φ.val) := by
  simp [hostCMTypeEquiv]

/-- Recover the chosen embedding as a ring homomorphism from its label. -/
@[simp]
theorem hostCMTypeEquiv_symm_apply_val (u : (ZMod (P.q₁ s))ˣ) :
    ((P.hostCMTypeEquiv s).symm u).val = (P.hostEmbedding s u).toRingHom := by
  simp [hostCMTypeEquiv]

end TauCeti.OneSidedBound.Parameters
