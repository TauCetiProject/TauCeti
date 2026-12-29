/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.SesquilinearForm.Link
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Pi.Sum
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# The link of an isometry of a split form

Let `h` be the split form with Gram matrix `splitGram ϱ T`: `ϱ` hyperbolic pairs `(e_a, e*_a)` and
a middle block `T` on `μ`, with its sesquilinear form `Matrix.toLinearMapₛₗ₂'`. Let `A` be the span
of `e_0, …, e_{ϱ-1}`.

* `TauCeti.splitIsotropicFrameSpan R ϱ μ`: the span `A`, as a submodule.
* `TauCeti.mem_orthogonalBilin_splitIsotropicFrameSpan_iff`: a vector is orthogonal to `A` exactly
  when its last block vanishes.
* `TauCeti.splitClass T`: the class in `A^⊥ / A` of a vector orthogonal to `A`, its block of middle
  coordinates; it is onto with kernel `A` (`TauCeti.splitClass_surjective`,
  `TauCeti.ker_splitClass`); on `A^⊥` the split form is the form of `T` on the classes
  (`TauCeti.toLinearMapₛₗ₂'_splitGram_eq_splitClass`).
* `TauCeti.separatingLeft_toLinearMapₛₗ₂'_splitGram`: the split form of an invertible `T` is
  separating.
* `TauCeti.splitLink T γ`: the *link* of an invertible `γ`, the module of the pairs
  (class of `t`, class of `γ⁻¹ t`) for `t` and `γ⁻¹ t` orthogonal to `A`, written as one function on
  `μ ⊕ μ`: the reduced relation `LinearMap.isometryLink` of `γ⁻¹` for `TauCeti.splitClass T`
  (`TauCeti.mem_splitLink_iff_mem_isometryLink`).

In coordinates, a pair `(y, y')` is in the link if and only if `γ` maps some vector with blocks
`(x, y', 0)` to a vector with last two blocks `(y, 0)` (`TauCeti.mem_splitLink_iff`). For the
middle index type `κ ⊕ Unit` of the Bessel frames and `γ` in the unitary group of the split form,
the link consists of the pairs of middle blocks of `t` and `γ⁻¹ t` for `t` orthogonal to the
isotropic frame vectors `e_a` and their images `γ e_a`, that is, in
`TauCeti.besselIsotropicFramePerp`
(`TauCeti.mem_splitLink_iff_exists_mem_besselIsotropicFramePerp`).

## References

* Adapted from `New.isotropicFramePair` and `New.link` in
  `grh/src/New/Spanning/Bessel/Basic.lean`, and `New.orthogonal_isotropicFramePair_iff` and
  `New.mem_link` in
  `grh/src/New/Spanning/Unfolding/Link.lean`, in `grh-lean` (revision `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic PBC). There the middle block is that of the Bessel shape; here it is
  any square matrix.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ]

section Reduction

variable (R ϱ μ) in
/-- The span `A` of `e_0, …, e_{ϱ-1}`: the vectors whose middle and last blocks vanish. For the
middle index type `κ ⊕ Unit` it is the space `TauCeti.besselIsotropicSpan 1` of the Bessel flags
(`TauCeti.besselIsotropicSpan_one_eq_splitIsotropicFrameSpan`). -/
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

/-- The *link* of an invertible `γ` for the split form of `T`: the pairs (class of `t`, class of
`γ⁻¹ t`) in `(A^⊥ / A)²`, for `t` orthogonal to `A = ⟨e_0, …, e_{ϱ-1}⟩` with `γ⁻¹ t` orthogonal to
`A`. It is the reduced relation `LinearMap.isometryLink` of `γ⁻¹` for the classes `splitClass T`,
with a pair written as one function on `μ ⊕ μ`. The membership criteria hold for any invertible `γ`;
the isotropy, dimension and link isometry statements assume that `γ` is an isometry. -/
noncomputable def splitLink (T : Matrix μ μ R) (γ : GL (SplitIndex ϱ μ) R) :
    Submodule R (μ ⊕ μ → R) :=
  ((toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)).isometryLink
      (splitIsotropicFrameSpan R ϱ μ) (splitClass T) (matrixLinearEquiv γ⁻¹)).comap
    (LinearEquiv.sumArrowLequivProdArrow μ μ R R).toLinearMap

/-- A pair `p` is in the link exactly when its two halves are in the reduced relation of `γ⁻¹`. -/
theorem mem_splitLink_iff_mem_isometryLink {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R}
    {p : μ ⊕ μ → R} :
    p ∈ splitLink T γ ↔ (p ∘ Sum.inl, p ∘ Sum.inr) ∈
      (toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (splitGram ϱ T)).isometryLink
        (splitIsotropicFrameSpan R ϱ μ) (splitClass T) (matrixLinearEquiv γ⁻¹) := by
  rw [splitLink, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.sumArrowLequivProdArrow_apply]

/-- The link in coordinates: a pair `p = (y, y')` of middle vectors is in the link of `γ` if and
only if `γ` maps some vector with blocks `(x, y', 0)` to a vector with last two blocks `(y, 0)`. -/
theorem mem_splitLink_iff {T : Matrix μ μ R} {γ : GL (SplitIndex ϱ μ) R} {p : μ ⊕ μ → R} :
    p ∈ splitLink T γ ↔ ∃ x : Fin ϱ → R,
      ((γ : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R) *ᵥ
        Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)) ∘ Sum.inr = Sum.elim (p ∘ Sum.inl) 0 := by
  set g : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ
  set g' : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) R := ↑γ⁻¹
  have hgg' : g' * g = 1 := by simp [g, g']
  have hg'g : g * g' = 1 := by simp [g, g']
  have he (v : SplitIndex ϱ μ → R) : matrixLinearEquiv γ⁻¹ v = g' *ᵥ v :=
    matrixGeneralLinearEquiv_apply _ v
  rw [mem_splitLink_iff_mem_isometryLink, LinearMap.mem_isometryLink_iff]
  constructor
  · rintro ⟨x, y, hxy, hp⟩
    simp only [splitClass_apply, Prod.mk.injEq] at hp
    obtain ⟨h₁, h₂⟩ := hp
    have hx := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 x.property
    have hy := mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 y.property
    refine ⟨fun a ↦ (y : SplitIndex ϱ μ → R) (.inl a), ?_⟩
    -- the blocks of `y = γ⁻¹ x` are a free one, its class `p ∘ Sum.inr` and `0`
    have hy' : Sum.elim (fun a ↦ (y : SplitIndex ϱ μ → R) (.inl a))
        (Sum.elim (p ∘ Sum.inr) 0) = (y : SplitIndex ϱ μ → R) := by
      ext (a | m | a)
      · rfl
      · exact (congrFun h₂ m).symm
      · exact (hy a).symm
    rw [hy', ← hxy, he, mulVec_mulVec, hg'g, one_mulVec]
    ext (m | a)
    · exact congrFun h₁ m
    · exact hx a
  · rintro ⟨x, hx⟩
    set v : SplitIndex ϱ μ → R := Sum.elim x (Sum.elim (p ∘ Sum.inr) 0)
    have hv := mem_orthogonalBilin_splitIsotropicFrameSpan_iff (T := T).2 fun _ ↦ (rfl : v _ = 0)
    have hw := mem_orthogonalBilin_splitIsotropicFrameSpan_iff (T := T).2 fun a ↦
      (congrFun hx (.inr a) : (g *ᵥ v) (.inr (.inr a)) = 0)
    refine ⟨⟨g *ᵥ v, hw⟩, ⟨v, hv⟩, by rw [he, mulVec_mulVec, hgg', one_mulVec], ?_⟩
    simp only [splitClass_apply, Prod.mk.injEq]
    exact ⟨funext fun m ↦ congrFun hx (.inl m), rfl⟩

/-- For a Bessel translate `g` in the unitary group of the split form, a pair is in the link of `g`
if and only if its halves are the middle blocks of `t` and of `g⁻¹ t` for some `t` orthogonal to the
isotropic frame vectors `e_a` and their images `g e_a`. -/
theorem mem_splitLink_iff_exists_mem_besselIsotropicFramePerp {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {g : GL (BesselIndex ϱ κ) R}
    (hg : g ∈ unitaryGroupOf (splitGram ϱ T)) {p : (κ ⊕ Unit) ⊕ (κ ⊕ Unit) → R} :
    p ∈ splitLink T g ↔
      ∃ t ∈ besselIsotropicFramePerp T (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R),
        Sum.elim (fun c ↦ t (.inr (.inl c)))
          (fun c ↦ ((↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ t)
            (.inr (.inl c))) = p := by
  have he (t : BesselIndex ϱ κ → R) : matrixLinearEquiv g⁻¹ t =
      (↑g⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ t :=
    matrixGeneralLinearEquiv_apply _ t
  simp only [mem_splitLink_iff_mem_isometryLink, LinearMap.mem_isometryLink_iff,
    mem_besselIsotropicFramePerp_iff_apply_eStar hg, splitClass_apply, Prod.mk.injEq, he]
  constructor
  · rintro ⟨x, y, hxy, h₁, h₂⟩
    refine ⟨x, ⟨mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 x.property, ?_⟩, ?_⟩
    · exact hxy ▸ mem_orthogonalBilin_splitIsotropicFrameSpan_iff.1 y.property
    · rw [hxy, h₁, h₂, Sum.elim_comp_inl_inr]
  · rintro ⟨t, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨t, mem_orthogonalBilin_splitIsotropicFrameSpan_iff.2 h₁⟩,
      ⟨_, mem_orthogonalBilin_splitIsotropicFrameSpan_iff.2 h₂⟩, rfl, rfl, rfl⟩

end TauCeti
