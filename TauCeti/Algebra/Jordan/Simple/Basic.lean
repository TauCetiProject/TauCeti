/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Ideal
public import TauCeti.Algebra.Jordan.TraceForm
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Simple Jordan algebras

A Jordan algebra is simple (`TauCeti.Jordan.IsSimpleJordan`) when it is nontrivial and its only
Jordan ideals are `⊥` and `⊤`, equivalently when the whole algebra is a minimal nonzero ideal.
A field is simple over itself. Isomorphisms preserve simplicity
(`TauCeti.Jordan.IsSimpleJordan.of_linearEquiv`). The range of a nonzero multiplicative linear
map out of a simple algebra is a minimal nonzero ideal whenever it is an ideal
(`TauCeti.Jordan.IsSimpleJordan.isMinimalNonzeroIdeal_range`).

A Jordan ideal with a complementary Jordan ideal annihilates that complement, so its Jordan
ideals as an algebra are Jordan ideals of the whole algebra
(`Submodule.IsJordanIdeal.isJordanIdeal_of_isCompl`). Hence a subalgebra whose underlying
submodule is a complemented minimal nonzero ideal is simple as an algebra in its own right
(`NonUnitalSubalgebra.isSimpleJordan_of_isMinimalNonzeroIdeal`). Conversely, a subalgebra that is
a Jordan ideal and simple as an algebra is a minimal nonzero ideal.

In a finite-dimensional formally real Jordan algebra over a real closed field every submodule is
complemented by its orthogonal complement for the trace form
(`Submodule.isCompl_orthogonal_traceForm`), which is a Jordan ideal when the submodule is one
(`Submodule.IsJordanIdeal.exists_isCompl`). So a subalgebra that is a Jordan ideal is simple
exactly when it is a minimal nonzero ideal
(`NonUnitalSubalgebra.isSimpleJordan_iff_isMinimalNonzeroIdeal`). In particular each summand of
`TauCeti.Jordan.simpleDecomposition` is a simple algebra
(`Submodule.IsMinimalNonzeroIdeal.isSimpleJordan`), with its own unit by
`Submodule.existsUnique_forall_mul_eq_self_of_mul_mem`.

On a unital simple such algebra, any two associative bilinear forms, the first nondegenerate, are
proportional (`TauCeti.Jordan.IsSimpleJordan.exists_eq_smul`). The proof represents the second
form as `b (a * x) y`. Associativity of both forms makes the eigenspaces of left multiplication by
`a` into Jordan ideals, and the spectral theorem supplies a nonzero one. In particular every
associative form `b` is `b 1 1 / dim J` times the trace form
(`TauCeti.Jordan.IsSimpleJordan.eq_smul_traceForm`).

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition III.4.4.
-/

public section

namespace TauCeti.Jordan

/-- A Jordan algebra is simple when it is nontrivial and its only Jordan ideals are the zero
submodule and the whole algebra. -/
structure IsSimpleJordan (R J : Type*) [Semiring R] [AddCommMonoid J] [Module R J]
    [CommMagma J] : Prop where
  /-- A simple algebra is nontrivial. -/
  nontrivial : Nontrivial J
  /-- Every Jordan ideal is zero or the whole algebra. -/
  eq_bot_or_eq_top {I : Submodule R J} : I.IsJordanIdeal → I = ⊥ ∨ I = ⊤

section Basic

variable {R J : Type*} [Semiring R] [AddCommMonoid J] [Module R J] [CommMagma J]

/-- An algebra is simple exactly when the whole algebra is a minimal nonzero Jordan ideal. -/
theorem isSimpleJordan_iff_isMinimalNonzeroIdeal_top :
    IsSimpleJordan R J ↔ (⊤ : Submodule R J).IsMinimalNonzeroIdeal := by
  refine ⟨fun h ↦ ⟨Submodule.isJordanIdeal_top, ?_, fun hL _ ↦ h.eq_bot_or_eq_top hL⟩,
    fun h ↦ ⟨?_, fun hI ↦ h.eq_bot_or_eq hI le_top⟩⟩
  · have := h.nontrivial
    exact bot_ne_top.symm
  · obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.ne_bot
    exact ⟨x, 0, hx⟩

/-- Simplicity is invariant under isomorphisms. -/
theorem IsSimpleJordan.of_linearEquiv {J' : Type*} [AddCommMonoid J'] [Module R J'] [CommMagma J']
    (hs : IsSimpleJordan R J) (e : J ≃ₗ[R] J') (he : ∀ x y, e (x * y) = e x * e y) :
    IsSimpleJordan R J' := by
  rw [isSimpleJordan_iff_isMinimalNonzeroIdeal_top] at hs ⊢
  simpa only [Submodule.comap_top] using
    hs.comap_equiv e.symm (MulEquiv.mk e.toEquiv he).symm_map_mul

/-- If the range of a nonzero multiplicative linear map from a simple algebra is a Jordan ideal,
then it is a minimal nonzero Jordan ideal. -/
theorem IsSimpleJordan.isMinimalNonzeroIdeal_range {J' : Type*} [AddCommMonoid J'] [Module R J']
    [CommMagma J'] (hs : IsSimpleJordan R J) {f : J →ₗ[R] J'} (hf : ∀ x y, f (x * y) = f x * f y)
    (hf0 : f ≠ 0) (hI : (LinearMap.range f).IsJordanIdeal) :
    (LinearMap.range f).IsMinimalNonzeroIdeal where
  isJordanIdeal := hI
  ne_bot := mt LinearMap.range_eq_bot.1 hf0
  eq_bot_or_eq {L} hL hLf := by
    rw [← Submodule.map_comap_eq_of_le hLf]
    refine (hs.eq_bot_or_eq_top (hL.comap f hf)).imp (fun h ↦ ?_) fun h ↦ ?_
    · rw [h, Submodule.map_bot]
    · rw [h, Submodule.map_top]

end Basic

/-- A field is a simple Jordan algebra over itself. -/
theorem isSimpleJordan_self (K : Type*) [Semifield K] : IsSimpleJordan K K where
  nontrivial := inferInstance
  eq_bot_or_eq_top {I} _ := Ideal.eq_bot_or_top I

end TauCeti.Jordan

open TauCeti.Jordan

namespace NonUnitalSubalgebra

variable {R J : Type*} [CommSemiring R] [NonUnitalNonAssocCommSemiring J] [Module R J]

/-- A subalgebra whose underlying submodule is a Jordan ideal, and which is simple as an algebra
in its own right, is a minimal nonzero Jordan ideal. -/
theorem isMinimalNonzeroIdeal_of_isSimpleJordan {S : NonUnitalSubalgebra R J}
    (hS : S.toSubmodule.IsJordanIdeal) (h : IsSimpleJordan R S) :
    S.toSubmodule.IsMinimalNonzeroIdeal := by
  have := h.nontrivial
  have hr : LinearMap.range S.toSubmodule.subtype = S.toSubmodule := S.toSubmodule.range_subtype
  rw [← hr] at hS ⊢
  refine h.isMinimalNonzeroIdeal_range (f := S.toSubmodule.subtype) ?_
    (LinearMap.ne_zero_of_injective S.toSubmodule.subtype_injective) hS
  intro x y
  simp only [S.toSubmodule.subtype_apply]
  exact S.coe_mul x y

/-- A subalgebra whose underlying submodule is a minimal nonzero Jordan ideal with a
complementary Jordan ideal is simple as an algebra in its own right. -/
theorem isSimpleJordan_of_isMinimalNonzeroIdeal {S : NonUnitalSubalgebra R J}
    (hS : S.toSubmodule.IsMinimalNonzeroIdeal) {T : Submodule R J} (hT : T.IsJordanIdeal)
    (hST : IsCompl S.toSubmodule T) : IsSimpleJordan R S where
  nontrivial := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.ne_bot
    exact ⟨⟨x, S.mem_toSubmodule.mp hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩
  eq_bot_or_eq_top {L} hL := by
    -- Push `L` forward to a submodule of `J`; it is a Jordan ideal of `J` contained in `S`.
    let f := (NonUnitalSubalgebraClass.subtype S).toLinearMap
    have hf : Function.Injective f := NonUnitalSubalgebraClass.subtype_injective S
    have hLS : L.map f ≤ S.toSubmodule := by
      rintro _ ⟨y, -, rfl⟩
      exact S.mem_toSubmodule.mpr y.property
    have hmul : ∀ x ∈ S.toSubmodule, ∀ y ∈ L.map f, x * y ∈ L.map f := by
      rintro x hx _ ⟨y, hy, rfl⟩
      exact ⟨⟨x, S.mem_toSubmodule.mp hx⟩ * y, hL.mul_mem_left _ hy, by simp [f]⟩
    refine (hS.eq_bot_or_eq (hS.isJordanIdeal.isJordanIdeal_of_isCompl hT hST hLS hmul)
      hLS).imp (fun h0 ↦ ?_) (fun h1 ↦ ?_)
    · exact Submodule.map_injective_of_injective hf (h0.trans (Submodule.map_bot f).symm)
    · refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨z, hz, hzy⟩ := h1.ge (S.mem_toSubmodule.mpr y.property)
      rwa [hf hzy] at hz

end NonUnitalSubalgebra

section FormallyReal

attribute [local instance] IsScalarTower.of_commMagma

/-- In a finite-dimensional formally real Jordan algebra over a real closed field, every submodule
is complementary to its orthogonal complement for the trace form. -/
theorem Submodule.isCompl_orthogonal_traceForm {K : Type*} [Field K] [IsRealClosed K]
    {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] (I : Submodule K J) :
    IsCompl I (LinearMap.BilinForm.orthogonal (traceForm K) I) := by
  -- Trace positivity uses an order on `K` compatible with its operations.
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  exact LinearMap.BilinForm.isCompl_orthogonal_of_anisotropic
    (fun x y h ↦ (traceForm_comm K x y).symm.trans h) (posDef_traceForm K).anisotropic I

variable {K : Type*} [Field K] [IsRealClosed K] {J : Type*}
  [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- In a finite-dimensional formally real Jordan algebra over a real closed field, every Jordan
ideal has a complementary Jordan ideal: its orthogonal complement for the trace form
(`Submodule.isCompl_orthogonal_traceForm`). -/
theorem Submodule.IsJordanIdeal.exists_isCompl {I : Submodule K J} (hI : I.IsJordanIdeal) :
    ∃ T : Submodule K J, T.IsJordanIdeal ∧ IsCompl I T := by
  -- The trace form is defined using additive inverses.
  let : NonUnitalNonAssocCommRing J :=
    { ‹NonUnitalNonAssocCommSemiring J›,
      Module.addCommMonoidToAddCommGroup K (M := J) with }
  exact ⟨_, hI.orthogonal (traceForm_assoc K), I.isCompl_orthogonal_traceForm⟩

/-- In a finite-dimensional formally real Jordan algebra over a real closed field, a subalgebra
that is a Jordan ideal is simple as an algebra exactly when it is a minimal nonzero ideal. -/
theorem NonUnitalSubalgebra.isSimpleJordan_iff_isMinimalNonzeroIdeal
    {S : NonUnitalSubalgebra K J} (hS : S.toSubmodule.IsJordanIdeal) :
    IsSimpleJordan K S ↔ S.toSubmodule.IsMinimalNonzeroIdeal := by
  refine ⟨isMinimalNonzeroIdeal_of_isSimpleJordan hS, fun h ↦ ?_⟩
  obtain ⟨_, hT, hST⟩ := hS.exists_isCompl
  exact isSimpleJordan_of_isMinimalNonzeroIdeal h hT hST

/-- In a finite-dimensional formally real Jordan algebra over a real closed field, every minimal
nonzero ideal is simple as an algebra in its own right. This applies to each summand of
`TauCeti.Jordan.simpleDecomposition`. -/
theorem Submodule.IsMinimalNonzeroIdeal.isSimpleJordan {I : Submodule K J}
    (hI : I.IsMinimalNonzeroIdeal) :
    IsSimpleJordan K (I.toNonUnitalSubalgebra fun _ _ _ hy ↦
      hI.isJordanIdeal.mul_mem_left _ hy) :=
  (NonUnitalSubalgebra.isSimpleJordan_iff_isMinimalNonzeroIdeal hI.isJordanIdeal).mpr hI

end FormallyReal

namespace TauCeti.Jordan.IsSimpleJordan

attribute [local instance] IsScalarTower.of_commMagma

variable {K : Type*} [Field K] [IsRealClosed K] {J : Type*} [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- On a finite-dimensional formally real simple Jordan algebra over a real closed field, every
associative bilinear form is a scalar multiple of any nondegenerate associative bilinear form. -/
theorem exists_eq_smul (hs : IsSimpleJordan K J) {b b' : LinearMap.BilinForm K J}
    (hb : b.Nondegenerate) (hb_assoc : ∀ x y z, b (x * y) z = b y (x * z))
    (hb'_assoc : ∀ x y z, b' (x * y) z = b' y (x * z)) : ∃ c : K, b' = c • b := by
  have := hs.nontrivial
  -- Represent `b'` as `b (a * x) y`, with `a` representing `b' 1` against `b`.
  set a := (b.toDual hb).symm (b' 1)
  have hab (x y : J) : b' x y = b (a * x) y :=
    calc b' x y = b' (x * 1) y := by rw [mul_one]
      _ = b' 1 (x * y) := hb'_assoc x 1 y
      _ = b a (x * y) := (b.apply_toDual_symm_apply (hB := hb) (b' 1) (x * y)).symm
      _ = b (a * x) y := by rw [mul_comm a, hb_assoc]
  -- Left multiplication by `a` commutes with every left multiplication.
  have hcomm (x y : J) : a * (x * y) = x * (a * y) := by
    refine (b.toDual hb).injective (LinearMap.ext fun z ↦ ?_)
    simp only [LinearMap.BilinForm.toDual_def]
    calc b (a * (x * y)) z = b' (x * y) z := (hab _ _).symm
      _ = b' y (x * z) := hb'_assoc x y z
      _ = b (x * (a * y)) z := by rw [hab]; exact (hb_assoc x (a * y) z).symm
  -- So the eigenspaces of left multiplication by `a` are Jordan ideals.
  have hideal (μ : K) : (Module.End.eigenspace (LinearMap.mulLeft K a) μ).IsJordanIdeal := by
    refine ⟨fun x y hy ↦ ?_⟩
    rw [Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply] at hy ⊢
    rw [hcomm, hy, mul_smul_comm]
  -- The spectral theorem supplies a nonzero eigenspace, which must be everything.
  obtain ⟨n, p, μ, hp, -, hap⟩ := spectralResolution K a
  obtain ⟨i, -⟩ := Finset.nonempty_of_sum_ne_zero (hp.sum_eq_one ▸ one_ne_zero : ∑ i, p i ≠ 0)
  have hv := hp.hasEigenvector_mulLeft_sum_smul μ i
  rw [← hap, Module.End.hasEigenvector_iff] at hv
  have htop := (hs.eq_bot_or_eq_top (hideal (μ i))).resolve_left
    fun h ↦ hv.2 ((Submodule.eq_bot_iff _).mp h _ hv.1)
  refine ⟨μ i, LinearMap.ext₂ fun x y ↦ ?_⟩
  have hx := htop ▸ Submodule.mem_top (x := x)
  rw [Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply] at hx
  rw [hab, hx, LinearMap.map_smul₂, LinearMap.smul_apply, LinearMap.smul_apply]

/-- On a finite-dimensional formally real simple Jordan algebra over a real closed field, every
associative bilinear form `b` is `b 1 1 / dim J` times the trace form. -/
theorem eq_smul_traceForm (hs : IsSimpleJordan K J) {b : LinearMap.BilinForm K J}
    (hb : ∀ x y z, b (x * y) z = b y (x * z)) :
    b = (b 1 1 / Module.finrank K J) • traceForm K := by
  have := hs.nontrivial
  -- Nondegeneracy of the trace form uses an order on `K` compatible with its operations.
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨c, rfl⟩ := hs.exists_eq_smul
    (LinearMap.BilinForm.nondegenerate_of_anisotropic _ (posDef_traceForm K).anisotropic)
    (traceForm_assoc K) hb
  have h1 : traceForm K (1 : J) 1 = Module.finrank K J := by
    simp [LinearMap.mulLeft_one]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h1, smul_eq_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

end TauCeti.Jordan.IsSimpleJordan
