/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# The link of an isometry of a split form

Let `h` be the split form with Gram matrix `splitGram ϱ T`: `ϱ` hyperbolic pairs `(e_a, e*_a)` and
a middle block `T` on `μ`. Let `A` be the span of `e_0, …, e_{ϱ-1}`. A vector orthogonal to `A`
has vanishing coordinates at the `e*_a`, and its middle coordinates are its class in `A^⊥ / A`.

* `TauCeti.splitIsotropicPerp T γ`: the vectors orthogonal to `A` and to `γ A`, for a matrix `γ`.
* `TauCeti.splitLink T γ`: the *link* of an isometry `γ` of `h`, the module of the pairs
  (class of `t`, class of `γ⁻¹ t`) for `t` orthogonal to `A` and `γ A`, written as one function on
  `μ ⊕ μ`.

For an isometry `γ`, `t` is orthogonal to `A` and `γ A` if and only if the coordinates of `t` and
of `γ⁻¹ t` at the `e*_a` vanish (`TauCeti.mem_splitIsotropicPerp_iff`). Hence a pair `(y, y')`
is in the link if and only if `γ` maps some vector with blocks `(x, y', 0)` to a vector with last
two blocks `(y, 0)` (`TauCeti.mem_splitLink_iff`).

For the sesquilinear form `Matrix.toLinearMapₛₗ₂'` of `splitGram ϱ T`:

* `TauCeti.splitIsotropicFrameSpan R ϱ μ`: the span `A`, as a submodule.
* `TauCeti.mem_orthogonalBilin_splitIsotropicFrameSpan_iff`: a vector is orthogonal to `A` exactly
  when its last block vanishes.
* `TauCeti.splitClass T`: the class in `A^⊥ / A` of a vector orthogonal to `A`, its block of middle
  coordinates; it is onto with kernel `A` (`TauCeti.splitClass_surjective`,
  `TauCeti.ker_splitClass`); on `A^⊥` the split form is the form of `T` on the classes
  (`TauCeti.toLinearMapₛₗ₂'_splitGram_eq_splitClass`).
* `TauCeti.separatingLeft_toLinearMapₛₗ₂'_splitGram`: the split form of an invertible `T` is
  separating.

## References

* Adapted from `New.isotropicFramePair`, `New.linkMatrix` and `New.link` in
  `grh/src/New/Spanning/Bessel/Basic.lean`, and `New.linkMatrix_mulVec`,
  `New.orthogonal_isotropicFramePair_iff` and `New.mem_link` in
  `grh/src/New/Spanning/Unfolding/Link.lean`, in `grh-lean` (revision `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic PBC). There the middle block is that of the Bessel shape; here it is
  any square matrix.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- The matrix with columns `e_0, …, e_{ϱ-1}`, the first vectors of the hyperbolic pairs. -/
private def splitIsotropicFrameMatrix : Matrix (SplitIndex ϱ μ) (Fin ϱ) R :=
  (1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R).submatrix id Sum.inl

/-- The matrix of `t ↦ ([t], [γ' t])`, for `γ'` standing for `γ⁻¹`, where `[·]` takes the middle
coordinates. -/
def splitLinkMatrix (γ' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) :
    Matrix (μ ⊕ μ) (SplitIndex ϱ μ) R :=
  fromRows ((1 : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R).submatrix
    (fun i ↦ Sum.inr (Sum.inl i)) id) (γ'.submatrix (fun i ↦ Sum.inr (Sum.inl i)) id)

/-- `splitLinkMatrix γ'` sends `t` to the pair of the middle blocks of `t` and of `γ' t`. -/
@[simp]
theorem splitLinkMatrix_mulVec (γ' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)
    (t : SplitIndex ϱ μ → R) :
    splitLinkMatrix γ' *ᵥ t =
      Sum.elim (fun i ↦ t (Sum.inr (Sum.inl i))) (fun i ↦ (γ' *ᵥ t) (Sum.inr (Sum.inl i))) := by
  ext (i | i) <;> simp [splitLinkMatrix, mulVec, dotProduct, Matrix.one_apply]

variable [StarRing R]

/-- The vectors orthogonal, for the split form of `T`, to `A = ⟨e_0, …, e_{ϱ-1}⟩` and to `γ A`. -/
def splitIsotropicPerp (T : Matrix μ μ R) (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) :
    Submodule R (SplitIndex ϱ μ → R) :=
  LinearMap.ker ((fromCols (splitIsotropicFrameMatrix (ϱ := ϱ) (μ := μ))
    (γ * splitIsotropicFrameMatrix (ϱ := ϱ) (μ := μ) (R := R)))ᴴ * splitGram ϱ T).mulVecLin

/-- The *link* of an isometry `γ` of the split form of `T`: the pairs (class of `t`, class of
`γ⁻¹ t`) in `(A^⊥ / A)²`, for `t` orthogonal to `A = ⟨e_0, …, e_{ϱ-1}⟩` and to `γ A`. The class of
a vector orthogonal to `A` is its block of middle coordinates, and a pair is written as one
function on `μ ⊕ μ`. The definition makes sense for every invertible `γ`; the statements about
it assume that `γ` is an isometry. -/
def splitLink (T : Matrix μ μ R) (γ : GL (SplitIndex ϱ μ) R) : Submodule R (μ ⊕ μ → R) :=
  (splitIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).map
    (splitLinkMatrix (↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).mulVecLin

theorem splitLink_def (T : Matrix μ μ R) (γ : GL (SplitIndex ϱ μ) R) :
    splitLink T γ = (splitIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).map
      (splitLinkMatrix (↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R)).mulVecLin :=
  (rfl)

/-- The products of `t` with the `e_a` and the `γ e_a`: for an isometry `γ`, the vector `t` is
orthogonal to `A` and to `γ A` if and only if the coordinates of `t` and of `γ⁻¹ t` at the `e*_a`
vanish. -/
theorem mem_splitIsotropicPerp_iff {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {t : SplitIndex ϱ μ → R} :
    t ∈ splitIsotropicPerp T (γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) ↔
      (∀ a : Fin ϱ, t (Sum.inr (Sum.inr a)) = 0) ∧
        ∀ a : Fin ϱ,
          ((↑γ⁻¹ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ t) (Sum.inr (Sum.inr a)) = 0 := by
  set g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ
  set g' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ⁻¹
  -- `γᴴ J = J γ⁻¹`
  have hγ' : gᴴ * splitGram ϱ T = splitGram ϱ T * g' :=
    (mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hγ).symm
  have hE (v : SplitIndex ϱ μ → R) (a : Fin ϱ) :
      ((splitIsotropicFrameMatrix (ϱ := ϱ) (μ := μ) (R := R))ᴴ *ᵥ v) a = v (Sum.inl a) := by
    simp [splitIsotropicFrameMatrix, mulVec, dotProduct, Matrix.one_apply]
  have h : ((fromCols (splitIsotropicFrameMatrix (ϱ := ϱ) (μ := μ))
      (g * splitIsotropicFrameMatrix))ᴴ * splitGram ϱ T) *ᵥ t =
      Sum.elim (fun a ↦ t (Sum.inr (Sum.inr a))) (fun a ↦ (g' *ᵥ t) (Sum.inr (Sum.inr a))) := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mulVec,
      conjTranspose_mul, Matrix.mul_assoc, hγ', ← Matrix.mul_assoc]
    ext (a | a)
    · simp only [Sum.elim_inl, ← mulVec_mulVec, hE, splitGram_mulVec_apply_inl]
    · simp only [Sum.elim_inr, ← mulVec_mulVec, hE, splitGram_mulVec_apply_inl]
  rw [splitIsotropicPerp, LinearMap.mem_ker, mulVecLin_apply, h, ← Sum.elim_zero_zero,
    Sum.elim_eq_iff, funext_iff, funext_iff]
  simp only [Pi.zero_apply]

/-- The link in coordinates: a pair `p = (y, y')` of middle vectors is in the link of `γ` if and
only if `γ` maps some vector with blocks `(x, y', 0)` to a vector with last two blocks `(y, 0)`. -/
theorem mem_splitLink_iff {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}
    (hγ : γ ∈ unitaryGroupOf (splitGram ϱ T)) {p : μ ⊕ μ → R} :
    p ∈ splitLink T γ ↔ ∃ x : Fin ϱ → R,
      ((γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ
        Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)) ∘ Sum.inr = Sum.elim (p ∘ Sum.inl) 0 := by
  set g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ
  set g' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ⁻¹
  have hgg' : g' * g = 1 := by simp [g, g']
  have hg'g : g * g' = 1 := by simp [g, g']
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ht, hγt⟩ := (mem_splitIsotropicPerp_iff hγ).1 ht
    refine ⟨fun a ↦ (g' *ᵥ t) (Sum.inl a), ?_⟩
    -- the blocks of `γ⁻¹ t` are a free one, the middle block of `γ⁻¹ t` and `0`
    have h_blocks : Sum.elim (fun a ↦ (g' *ᵥ t) (Sum.inl a))
        (Sum.elim ((splitLinkMatrix g' *ᵥ t) ∘ Sum.inr) 0) = g' *ᵥ t := by
      ext (a | i | a)
      · rfl
      · simp
      · exact (hγt a).symm
    rw [mulVecLin_apply, h_blocks, mulVec_mulVec, hg'g, one_mulVec]
    ext (i | a)
    · simp
    · exact ht a
  · rintro ⟨x, hx⟩
    have hback : g' *ᵥ (g *ᵥ Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)) =
        Sum.elim x (Sum.elim (p ∘ Sum.inr) 0) := by
      rw [mulVec_mulVec, hgg', one_mulVec]
    refine ⟨g *ᵥ Sum.elim x (Sum.elim (p ∘ Sum.inr) 0),
      (mem_splitIsotropicPerp_iff hγ).2 ⟨fun a ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · simpa using congrFun hx (Sum.inr a)
    · rw [hback]
      rfl
    · rw [mulVecLin_apply, splitLinkMatrix_mulVec, hback]
      ext (i | i)
      · simpa using congrFun hx (Sum.inl i)
      · rfl

section Reduction

variable (R ϱ μ) in
/-- The span `A` of `e_0, …, e_{ϱ-1}`: the vectors whose middle and last blocks vanish. -/
def splitIsotropicFrameSpan : Submodule R (SplitIndex ϱ μ → R) :=
  LinearMap.ker (LinearMap.funLeft R R Sum.inr)

omit [Fintype μ] [DecidableEq μ] [StarRing R] in
theorem mem_splitIsotropicFrameSpan_iff {t : SplitIndex ϱ μ → R} :
    t ∈ splitIsotropicFrameSpan R ϱ μ ↔ ∀ i, t (.inr i) = 0 := by
  simp [splitIsotropicFrameSpan, funext_iff, LinearMap.funLeft_apply]

/-- A vector is orthogonal to `A` for the split form if and only if its last block vanishes. -/
theorem mem_orthogonalBilin_splitIsotropicFrameSpan_iff {T : Matrix μ μ R}
    {t : SplitIndex ϱ μ → R} :
    t ∈ (splitIsotropicFrameSpan R ϱ μ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) ↔
      ∀ a, t (.inr (.inr a)) = 0 := by
  simp only [Submodule.mem_orthogonalBilin, toLinearMapₛₗ₂'_apply', starRingEnd_comp_eq_star,
    mem_splitIsotropicFrameSpan_iff]
  constructor
  · intro h a
    have := h (Pi.single (.inl a) 1) (fun i ↦ by simp)
    simpa [Pi.star_single, single_dotProduct] using this
  · intro h s hs
    simp [dotProduct, Fintype.sum_sum_type, hs, h]

theorem splitIsotropicFrameSpan_le_orthogonalBilin (T : Matrix μ μ R) :
    splitIsotropicFrameSpan R ϱ μ ≤
      (splitIsotropicFrameSpan R ϱ μ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) :=
  fun _ ht ↦ mem_orthogonalBilin_splitIsotropicFrameSpan_iff.2 fun a ↦
    mem_splitIsotropicFrameSpan_iff.1 ht (.inr a)

/-- The class in `A^⊥ / A` of a vector orthogonal to `A`: its block of middle coordinates. -/
def splitClass (T : Matrix μ μ R) :
    (splitIsotropicFrameSpan R ϱ μ).orthogonalBilin
        (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)) →ₗ[R] μ → R :=
  (LinearMap.funLeft R R fun i ↦ (.inr (.inl i) : SplitIndex ϱ μ)).comp (Submodule.subtype _)

@[simp]
theorem splitClass_apply (T : Matrix μ μ R)
    (t : (splitIsotropicFrameSpan R ϱ μ).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T))) :
    splitClass T t = fun i ↦ (t : SplitIndex ϱ μ → R) (.inr (.inl i)) :=
  (rfl)

theorem splitClass_surjective (T : Matrix μ μ R) :
    Function.Surjective (splitClass (ϱ := ϱ) T) := fun y ↦
  ⟨⟨Sum.elim 0 (Sum.elim y 0), mem_orthogonalBilin_splitIsotropicFrameSpan_iff.2 fun _ ↦ rfl⟩,
    rfl⟩

theorem ker_splitClass (T : Matrix μ μ R) :
    LinearMap.ker (splitClass (ϱ := ϱ) T) =
      (splitIsotropicFrameSpan R ϱ μ).comap (Submodule.subtype _) := by
  ext ⟨t, ht⟩
  have ht' := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 ht
  simp only [LinearMap.mem_ker, splitClass_apply, Submodule.mem_comap, Submodule.coe_subtype,
    mem_splitIsotropicFrameSpan_iff, funext_iff, Pi.zero_apply]
  constructor
  · rintro h (i | a)
    exacts [h i, ht' a]
  · exact fun h i ↦ h _

/-- On `A^⊥`, the split form is the form of the middle block `T` on the classes. -/
theorem toLinearMapₛₗ₂'_splitGram_eq_splitClass (T : Matrix μ μ R)
    (x y : (splitIsotropicFrameSpan R ϱ μ).orthogonalBilin
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T))) :
    toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T) (x : SplitIndex ϱ μ → R) y =
      toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) T (splitClass T x) (splitClass T y) := by
  have hx := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 x.property
  have hy := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 y.property
  simp only [toLinearMapₛₗ₂'_apply', dotProduct, Function.comp_apply, mulVec,
    Fintype.sum_sum_type, hx, hy, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    hyperbolicGram_inl_inl, hyperbolicGram_inl_middle, hyperbolicGram_middle_inl,
    hyperbolicGram_middle_middle, hyperbolicGram_eStar_inl, hyperbolicGram_eStar_middle,
    star_zero, splitClass_apply, starRingEnd_apply]

/-- For an invertible middle block `T`, the split form of `T` is separating on the left. -/
theorem separatingLeft_toLinearMapₛₗ₂'_splitGram {T : Matrix μ μ R} (hT : IsUnit T) :
    (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)).SeparatingLeft :=
  LinearMap.separatingLeft_of_isUnit_toMatrix₂ star_injective (Pi.basisFun R _)
    (by simpa using isUnit_splitGram ϱ hT)

end Reduction

end TauCeti
