/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.GroupTheory.SpecificGroups.KleinFour
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroTrace
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Involutions of `PGL(2, K)` and Klein four projective images

An invertible `2 × 2` matrix `g` over a field `K` maps to an involution of `PGL(2, K)` exactly
when it is traceless, provided `2 ≠ 0` in `K`: by Cayley–Hamilton `g ^ 2 = trace g • g - det g • 1`,
so `g ^ 2` is scalar for traceless `g`, while if `g ^ 2` is scalar and `trace g ≠ 0` then `g` itself
is scalar. Lifts `a`, `b` of two distinct nontrivial commuting involutions of `PGL(2, K)` therefore
have `a`, `b` and `a * b` traceless, and the polarized Cayley–Hamilton identity makes them
anticommute: `a * b = -(b * a)`.

Consequently a two-dimensional representation whose projective image is a Klein four group has no
invariant line when `2 ≠ 0`. This is the exceptional branch of the reducibility criterion for
determinant kernels of residual representations (Caraiani–Newton, Lemma 5.6.5): under that
lemma's trace hypothesis `(tr ρ g)² = (1 + det ρ g)²` whenever `det ρ g ≠ 1`, when the projective
image is `A₄` and the determinant has order three, the determinant kernel has projective image
`(ℤ/2)²`. This file handles that Klein four case, showing that such a determinant kernel fixes no
line. In characteristic `2` the statement fails: the
upper unitriangular matrices over `𝔽₄` have Klein four projective image and fix a line.

Conversely, over an algebraically closed field with `2 ≠ 0`, a representation without invariant
line whose classes in `PGL(2, K)` all have order at most two has Klein four projective image: two
distinct nontrivial classes `a`, `b` exist, and a lift of any class outside `{1, a, b, a * b}`
would anticommute with lifts of `a`, `b` and `a * b`, which is impossible. This identifies the
projective image of the determinant kernel in that same exceptional branch.

## Main results

* `Matrix.ProjGenLinGroup.trace_eq_zero_of_mk_sq_eq_one`: a lift of a nontrivial involution of
  `PGL(2, K)` is traceless.
* `Matrix.ProjGenLinGroup.mk_sq_eq_one_of_trace_eq_zero`,
  `Matrix.ProjGenLinGroup.mk_ne_one_of_trace_eq_zero`,
  `Matrix.ProjGenLinGroup.orderOf_mk_eq_two_iff_trace_eq_zero`: conversely a traceless matrix maps
  to an involution, nontrivial when `2 ≠ 0`.
* `Matrix.ProjGenLinGroup.mul_eq_neg_mul_of_mk_sq_eq_one`: lifts of the nontrivial elements of a
  Klein four subgroup of `PGL(2, K)` anticommute.
* `MonoidHom.not_hasInvariantLine_of_mk_sq_eq_one`,
  `MonoidHom.not_hasInvariantLine_of_isKleinFour`,
  `MonoidHom.not_hasInvariantLine_of_mulEquiv`: a representation whose projective image
  contains, or is, a Klein four group has no invariant line when `2 ≠ 0`.
* `MonoidHom.isKleinFour_projectiveImage_of_forall_mk_sq_eq_one`: over an algebraically closed
  field with `2 ≠ 0`, a representation without invariant line whose projective image has exponent
  dividing two has Klein four projective image.

## References

* A. Caraiani, J. Newton, *On the modularity of elliptic curves over imaginary quadratic fields*,
  Lemma 5.6.5, pp. 85–86.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

section CommRing

variable {R : Type*} [CommRing R] {g : GL (Fin 2) R}

/-- A traceless invertible `2 × 2` matrix squares to the scalar `-det g`, so its class in
`PGL(2, R)` squares to the identity. -/
theorem mk_sq_eq_one_of_trace_eq_zero (h : (g : Matrix (Fin 2) (Fin 2) R).trace = 0) :
    mk g ^ 2 = 1 := by
  rw [← map_pow, sq, mk_eq_one]
  exact GeneralLinearGroup.mul_self_mem_center_of_trace_eq_zero h

/-- A traceless invertible `2 × 2` matrix is not scalar when `2 ≠ 0`, since a scalar `u` has
trace `2 u`. -/
theorem mk_ne_one_of_trace_eq_zero (h2 : (2 : R) ≠ 0)
    (h : (g : Matrix (Fin 2) (Fin 2) R).trace = 0) : mk g ≠ 1 := by
  rw [Ne, mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  rintro ⟨u, rfl⟩
  -- The trace of the scalar `u` is `2 * u`, so `2 = 0` since `u` is a unit.
  exact h2 (by simpa using h)

end CommRing

variable {K : Type*} [Field K] {g : GL (Fin 2) K}

/-- **A lift of a nontrivial involution of `PGL(2, K)` is traceless.** If `g ^ 2 = c • 1` and
`trace g ≠ 0`, Cayley–Hamilton exhibits `g` as the scalar `(c + det g) / trace g`. -/
theorem trace_eq_zero_of_mk_sq_eq_one (hsq : mk g ^ 2 = 1) (hne : mk g ≠ 1) :
    (g : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
  rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
    Units.val_pow_eq_pow_val] at hsq
  by_contra htr
  exact hne (mk_eq_one.2 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
    (mem_range_scalar_of_sq_mem_range_scalar_of_trace_ne_zero_fin_two htr hsq)))

/-- When `2 ≠ 0`, the class of an invertible `2 × 2` matrix in `PGL(2, K)` has order two exactly
when the matrix is traceless. -/
theorem orderOf_mk_eq_two_iff_trace_eq_zero (h2 : (2 : K) ≠ 0) :
    orderOf (mk g) = 2 ↔ (g : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
  rw [orderOf_eq_prime_iff]
  exact ⟨fun h ↦ trace_eq_zero_of_mk_sq_eq_one h.1 h.2,
    fun h ↦ ⟨mk_sq_eq_one_of_trace_eq_zero h, mk_ne_one_of_trace_eq_zero h2 h⟩⟩

/-- **Lifts of a Klein four subgroup of `PGL(2, K)` anticommute.** If the classes of `a`, `b` and
`a * b` are nontrivial involutions, then `a`, `b` and `a * b` are traceless, hence
`a * b = -(b * a)`. -/
theorem mul_eq_neg_mul_of_mk_sq_eq_one {a b : GL (Fin 2) K} (ha : mk a ^ 2 = 1) (hb : mk b ^ 2 = 1)
    (hab : mk (a * b) ^ 2 = 1) (ha₁ : mk a ≠ 1) (hb₁ : mk b ≠ 1) (hab₁ : mk (a * b) ≠ 1) :
    (a : Matrix (Fin 2) (Fin 2) K) * b = -((b : Matrix (Fin 2) (Fin 2) K) * a) := by
  refine mul_eq_neg_mul_of_trace_eq_zero_fin_two (trace_eq_zero_of_mk_sq_eq_one ha ha₁)
    (trace_eq_zero_of_mk_sq_eq_one hb hb₁) ?_
  rw [← Units.val_mul]
  exact trace_eq_zero_of_mk_sq_eq_one hab hab₁

end Matrix.ProjGenLinGroup

namespace MonoidHom

section Monoid

variable {G : Type*} [Monoid G] {K : Type*} [Field K] {ρ : G →* GL (Fin 2) K}

/-- If the classes of `ρ g`, `ρ h` and `ρ (g * h)` are nontrivial involutions of `PGL(2, K)`, that
is, the projective image of `ρ` contains a Klein four group, then `ρ` has no invariant line when
`2 ≠ 0`. -/
theorem not_hasInvariantLine_of_mk_sq_eq_one (h2 : (2 : K) ≠ 0) {g h : G}
    (hg : ProjGenLinGroup.mk (ρ g) ^ 2 = 1) (hh : ProjGenLinGroup.mk (ρ h) ^ 2 = 1)
    (hgh : ProjGenLinGroup.mk (ρ (g * h)) ^ 2 = 1) (hg₁ : ProjGenLinGroup.mk (ρ g) ≠ 1)
    (hh₁ : ProjGenLinGroup.mk (ρ h) ≠ 1) (hgh₁ : ProjGenLinGroup.mk (ρ (g * h)) ≠ 1) :
    ¬ ρ.HasInvariantLine := by
  rw [map_mul] at hgh hgh₁
  exact not_hasInvariantLine_of_mul_eq_neg_mul h2
    (ProjGenLinGroup.mul_eq_neg_mul_of_mk_sq_eq_one hg hh hgh hg₁ hh₁ hgh₁)

end Monoid

variable {G : Type*} [Group G] {K : Type*} [Field K] {ρ : G →* GL (Fin 2) K}

/-- **A representation with Klein four projective image has no invariant line** when `2 ≠ 0`. -/
theorem not_hasInvariantLine_of_isKleinFour (h2 : (2 : K) ≠ 0) [IsKleinFour ρ.projectiveImage] :
    ¬ ρ.HasInvariantLine := by
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := ρ.projectiveImage)
    (G₂ := Multiplicative (ZMod 2 × ZMod 2))
  -- Two generators `x`, `y` of the Klein four group, with `x`, `y` and `x * y` nontrivial.
  set x := e.symm (Multiplicative.ofAdd (1, 0))
  set y := e.symm (Multiplicative.ofAdd (0, 1))
  have hsq (z : ρ.projectiveImage) : (z : PGL(2, K)) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, sq, IsKleinFour.mul_self, Subgroup.coe_one]
  have hne {z : ρ.projectiveImage} (hz : e z ≠ 1) : (z : PGL(2, K)) ≠ 1 := by
    rw [Ne, OneMemClass.coe_eq_one, ← e.map_eq_one_iff]
    exact hz
  obtain ⟨g, hg⟩ := ρ.mem_projectiveImage.1 x.property
  obtain ⟨h, hh⟩ := ρ.mem_projectiveImage.1 y.property
  have hgh : ProjGenLinGroup.mk (ρ (g * h)) = ((x * y : ρ.projectiveImage) : PGL(2, K)) := by
    rw [map_mul, map_mul, Subgroup.coe_mul, hg, hh]
  refine not_hasInvariantLine_of_mk_sq_eq_one h2 (g := g) (h := h) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hg, hsq]
  · rw [hh, hsq]
  · rw [hgh, hsq]
  · rw [hg]
    exact hne (by simp [x])
  · rw [hh]
    exact hne (by simp [y])
  · rw [hgh]
    exact hne (by simp only [x, y, map_mul, MulEquiv.apply_symm_apply]; decide)

/-- A representation whose projective image is isomorphic to `(ℤ/2)²` has no invariant line when
`2 ≠ 0`. This is the form of `not_hasInvariantLine_of_isKleinFour` for a projective image given
with an explicit isomorphism, as in the exceptional branch of Caraiani–Newton, Lemma 5.6.5. -/
theorem not_hasInvariantLine_of_mulEquiv (h2 : (2 : K) ≠ 0)
    (e : ρ.projectiveImage ≃* Multiplicative (ZMod 2 × ZMod 2)) : ¬ ρ.HasInvariantLine :=
  have := e.isKleinFour_congr.mpr inferInstance
  not_hasInvariantLine_of_isKleinFour h2

/-- If two invertible matrices have the same class in `PGL(2, K)`, an eigenvector of the first is
an eigenvector of the second. -/
private theorem exists_mulVec_eq_smul_of_mk_eq_mk {A B : GL (Fin 2) K}
    (h : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B) {c : K} {w : Fin 2 → K}
    (hw : (A : Matrix (Fin 2) (Fin 2) K) *ᵥ w = c • w) :
    ∃ d : K, (B : Matrix (Fin 2) (Fin 2) K) *ᵥ w = d • w := by
  obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h
  refine ⟨u * c, ?_⟩
  have hu : Matrix.scalar (Fin 2) (u : K) *ᵥ w = (u : K) • w := by
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, ← mulVec_mulVec, hu, mulVec_smul, hw,
    smul_smul]

/-- A representation with no invariant line has two distinct nontrivial classes in `PGL(2, K)`:
a representation by scalars fixes every line, and if every class is `1` or the class of `ρ g₁`, an
eigenvector of `ρ g₁` spans an invariant line. -/
private theorem exists_mk_ne_one_of_not_hasInvariantLine [IsAlgClosed K]
    (hρ : ¬ ρ.HasInvariantLine) :
    ∃ g₁ g₂ : G, ProjGenLinGroup.mk (ρ g₁) ≠ 1 ∧ ProjGenLinGroup.mk (ρ g₂) ≠ 1 ∧
      ProjGenLinGroup.mk (ρ g₂) ≠ ProjGenLinGroup.mk (ρ g₁) := by
  -- If every class is `1` or the class of `A`, an eigenvector of `A` spans an invariant line.
  have hline {w : Fin 2 → K} (hw : w ≠ 0) (A : GL (Fin 2) K) {c : K}
      (hA : (A : Matrix (Fin 2) (Fin 2) K) *ᵥ w = c • w)
      (hall : ∀ g, ProjGenLinGroup.mk (ρ g) = 1 ∨ ProjGenLinGroup.mk (ρ g) = ProjGenLinGroup.mk A) :
      False := by
    refine hρ (hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨w, hw, fun g ↦ ?_⟩)
    rcases hall g with h | h
    · exact exists_mulVec_eq_smul_of_mk_eq_mk (A := 1) (c := 1) (by rw [h, map_one])
        (by rw [Units.val_one, one_mulVec, one_smul])
    · exact exists_mulVec_eq_smul_of_mk_eq_mk h.symm hA
  obtain ⟨g₁, hg₁⟩ : ∃ g, ProjGenLinGroup.mk (ρ g) ≠ 1 := by
    by_contra! h
    exact hline (w := Pi.single 0 1) (by simp) 1 (c := 1)
      (by rw [Units.val_one, one_mulVec, one_smul]) fun g ↦ Or.inl (h g)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toLin' (ρ g₁ : Matrix (Fin 2) (Fin 2) K))
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hw' : (ρ g₁ : Matrix (Fin 2) (Fin 2) K) *ᵥ w = c • w := by
    simpa using hw.apply_eq_smul
  obtain ⟨g₂, hg₂, hg₂₁⟩ : ∃ g, ProjGenLinGroup.mk (ρ g) ≠ 1 ∧
      ProjGenLinGroup.mk (ρ g) ≠ ProjGenLinGroup.mk (ρ g₁) := by
    by_contra! h
    exact hline hw.2 (ρ g₁) hw' fun g ↦ or_iff_not_imp_left.2 (h g)
  exact ⟨g₁, g₂, hg₁, hg₂, hg₂₁⟩

/-- If every class of `ρ` in `PGL(2, K)` squares to the identity and `2 ≠ 0`, the classes `a`, `b`
of `ρ g₁`, `ρ g₂` are distinct and nontrivial, then every class is `1`, `a`, `b` or `a * b`: a lift
of any other class would anticommute with lifts of `a`, `b` and `a * b`, but anticommuting with the
first two makes it commute with their product. -/
private theorem mk_mem_of_forall_mk_sq_eq_one (h2 : (2 : K) ≠ 0)
    (hsq : ∀ g, ProjGenLinGroup.mk (ρ g) ^ 2 = 1) {g₁ g₂ : G}
    (hg₁ : ProjGenLinGroup.mk (ρ g₁) ≠ 1) (hg₂ : ProjGenLinGroup.mk (ρ g₂) ≠ 1)
    (hg₂₁ : ProjGenLinGroup.mk (ρ g₂) ≠ ProjGenLinGroup.mk (ρ g₁)) (g : G) :
    ProjGenLinGroup.mk (ρ g) ∈ ({1, ProjGenLinGroup.mk (ρ g₁), ProjGenLinGroup.mk (ρ g₂),
      ProjGenLinGroup.mk (ρ g₁) * ProjGenLinGroup.mk (ρ g₂)} : Set PGL(2, K)) := by
  have hinv (g : G) : (ProjGenLinGroup.mk (ρ g))⁻¹ = ProjGenLinGroup.mk (ρ g) :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, hsq])
  -- Lifts of two distinct nontrivial classes anticommute.
  have hanti {g h : G} (hg : ProjGenLinGroup.mk (ρ g) ≠ 1) (hh : ProjGenLinGroup.mk (ρ h) ≠ 1)
      (hgh : ProjGenLinGroup.mk (ρ g) ≠ ProjGenLinGroup.mk (ρ h)) :
      (ρ g : Matrix (Fin 2) (Fin 2) K) * ρ h = -((ρ h : Matrix (Fin 2) (Fin 2) K) * ρ g) := by
    refine ProjGenLinGroup.mul_eq_neg_mul_of_mk_sq_eq_one (hsq g) (hsq h)
      (by rw [← map_mul]; exact hsq (g * h)) hg hh ?_
    rw [map_mul]
    intro h1
    exact hgh (by rw [eq_inv_of_mul_eq_one_right h1, hinv])
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  obtain ⟨h1, hga, hgb, hgab⟩ := h
  have e₁ := hanti hg₁ h1 (Ne.symm hga)
  have e₂ := hanti hg₂ h1 (Ne.symm hgb)
  have e₃ := hanti (g := g₁ * g₂)
    (fun h1 ↦ hg₂₁ (by rw [map_mul, map_mul] at h1; rw [eq_inv_of_mul_eq_one_right h1, hinv]))
    h1 (by rw [map_mul, map_mul]; exact Ne.symm hgab)
  rw [map_mul, Units.val_mul] at e₃
  -- The lift `C` of the class of `g` anticommutes with `A`, `B` and `A * B`.
  set A := (ρ g₁ : Matrix (Fin 2) (Fin 2) K)
  set B := (ρ g₂ : Matrix (Fin 2) (Fin 2) K)
  set C := (ρ g : Matrix (Fin 2) (Fin 2) K)
  have hM : C * A * B = -(C * A * B) := by
    calc C * A * B = -(A * B * C) := by rw [mul_assoc, e₃, neg_neg]
      _ = A * (C * B) := by rw [mul_assoc A, e₂, mul_neg, neg_neg]
      _ = -(C * A * B) := by rw [← mul_assoc, e₁, neg_mul]
  have hM0 : ((ρ (g * g₁ * g₂) : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 0 := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    have h2M : (2 : K) • (C * A * B) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hM]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2M).resolve_left h2
  exact (ρ (g * g₁ * g₂)).ne_zero hM0

/-- **Projective images of exponent two.** Let `K` be algebraically closed with `2 ≠ 0`. If the
class of every `ρ g` in `PGL(2, K)` squares to the identity and `ρ` has no invariant line, then
the projective image of `ρ` is a Klein four group: it has two distinct nontrivial classes `a`, `b`
and consists of `1`, `a`, `b` and `a * b`. -/
theorem isKleinFour_projectiveImage_of_forall_mk_sq_eq_one [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hsq : ∀ g, ProjGenLinGroup.mk (ρ g) ^ 2 = 1) (hρ : ¬ ρ.HasInvariantLine) :
    IsKleinFour ρ.projectiveImage := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₂₁⟩ := exists_mk_ne_one_of_not_hasInvariantLine hρ
  set a := ProjGenLinGroup.mk (ρ g₁)
  set b := ProjGenLinGroup.mk (ρ g₂)
  have hsub : (ρ.projectiveImage : Set PGL(2, K)) ⊆ {1, a, b, a * b} := by
    intro x hx
    obtain ⟨g, rfl⟩ := ρ.mem_projectiveImage.1 hx
    exact mk_mem_of_forall_mk_sq_eq_one h2 hsq hg₁ hg₂ hg₂₁ g
  have hfin : (ρ.projectiveImage : Set PGL(2, K)).Finite := (Set.toFinite _).subset hsub
  have : Finite ρ.projectiveImage := hfin.to_subtype
  set a' : ρ.projectiveImage := ⟨a, ρ.mk_mem_projectiveImage g₁⟩
  have ha' : a' ≠ 1 := fun h ↦ hg₁ (congrArg Subtype.val h)
  have horder (y : ρ.projectiveImage) (hy : y ≠ 1) : orderOf y = 2 := by
    obtain ⟨x, hx⟩ := y
    obtain ⟨g, rfl⟩ := ρ.mem_projectiveImage.1 hx
    exact orderOf_eq_prime (Subtype.ext (hsq g)) hy
  have : Nontrivial ρ.projectiveImage := ⟨⟨a', 1, ha'⟩⟩
  refine ⟨?_, (Monoid.exponent_eq_prime_iff Nat.prime_two).2 horder⟩
  -- The projective image has between three and four elements, and even order.
  have hle : Nat.card ρ.projectiveImage ≤ 4 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    calc (ρ.projectiveImage : Set PGL(2, K)).ncard ≤ ({1, a, b, a * b} : Set PGL(2, K)).ncard :=
          Set.ncard_le_ncard hsub
      _ ≤ 4 := by
          grw [Set.ncard_insert_le, Set.ncard_insert_le, Set.ncard_insert_le, Set.ncard_singleton]
  have hge : 3 ≤ Nat.card ρ.projectiveImage := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    calc 3 = ({1, a, b} : Set PGL(2, K)).ncard :=
          (Set.ncard_eq_three.2 ⟨1, a, b, Ne.symm hg₁, Ne.symm hg₂, Ne.symm hg₂₁, rfl⟩).symm
      _ ≤ (ρ.projectiveImage : Set PGL(2, K)).ncard := by
          refine Set.ncard_le_ncard ?_ hfin
          rintro _ (rfl | rfl | rfl)
          exacts [one_mem _, ρ.mk_mem_projectiveImage g₁, ρ.mk_mem_projectiveImage g₂]
  obtain ⟨k, hk⟩ := (horder a' ha') ▸ orderOf_dvd_natCard a'
  omega

end MonoidHom
