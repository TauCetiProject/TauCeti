/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness

/-!
# Euclidean duals of linear codes

A linear code on a finite coordinate type is a submodule of the corresponding function space.
Its Euclidean dual consists of the words whose dot product with every codeword vanishes. This
file gives that construction its order-theoretic API: Euclidean duality is a Galois connection
with the order dual (`Submodule.euclideanDual_gc`), and over a field it is an inclusion-reversing
involution (`Submodule.euclideanDualOrderIso`). The dimensions of a code and its dual add to the
number of coordinates, and over a finite field their cardinalities multiply to the cardinality of
the whole word space; in particular, the Euclidean dual of a hyperplane is spanned by any nonzero
orthogonal vector (`Submodule.euclideanDual_eq_span_singleton`), which cuts out the hyperplane by a
single dot-product equation (`Submodule.mem_iff_dotProduct_eq_zero_of_finrank_add_one`).

A code is self-orthogonal when it lies in its Euclidean dual and self-dual when it equals it.
These are predicates on the code itself rather than a new bundled type, so the full `Submodule`
API stays available. Over a field, a self-orthogonal code has at most half the ambient dimension,
with equality exactly for self-dual codes.

The dot-product convention and the resulting Euclidean dual follow Huffman and Pless,
*Fundamentals of Error-Correcting Codes*, §§1.2–1.4.
-/

public section

namespace Submodule

open Matrix Module
open LinearMap (BilinForm)
open TauCeti

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The Euclidean dual of a linear code: its orthogonal complement for the standard dot product. -/
def euclideanDual (C : _root_.Submodule R (ι → R)) : _root_.Submodule R (ι → R) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin R R) C

/-- Membership in the Euclidean dual means having zero dot product with every codeword. -/
@[simp]
theorem mem_euclideanDual {C : _root_.Submodule R (ι → R)} {y : ι → R} :
    y ∈ euclideanDual C ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := by
  simp only [euclideanDual, LinearMap.BilinForm.mem_orthogonal_iff,
    dotProductBilin_apply_apply]

/-- The Euclidean dual is the orthogonal complement `orthogonalBilin` for the dot-product
bilinear form. -/
theorem euclideanDual_eq_orthogonalBilin (C : _root_.Submodule R (ι → R)) :
    euclideanDual C = C.orthogonalBilin (dotProductBilin R R) := by
  ext
  simp

/-- Membership in the Euclidean dual can equivalently put the codeword on the right. -/
theorem mem_euclideanDual' {C : _root_.Submodule R (ι → R)} {y : ι → R} :
    y ∈ euclideanDual C ↔ ∀ x ∈ C, y ⬝ᵥ x = 0 := by
  rw [mem_euclideanDual]
  constructor <;> intro h x hx <;> simpa only [dotProduct_comm] using h x hx

/-- A word is dual to a generated code exactly when it is orthogonal to every generator. -/
@[simp high]
theorem mem_euclideanDual_span {s : Set (ι → R)} {y : ι → R} :
    y ∈ euclideanDual (Submodule.span R s) ↔ ∀ ⦃x⦄, x ∈ s → x ⬝ᵥ y = 0 := by
  simp only [euclideanDual, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    dotProductBilin_apply_apply]

/-- Orthogonality of two codes is symmetric. -/
theorem le_euclideanDual_comm {C D : Submodule R (ι → R)} :
    C ≤ euclideanDual D ↔ D ≤ euclideanDual C := by
  have hflip :
      (dotProductBilin R R : BilinForm R (ι → R)).flip = dotProductBilin R R :=
    LinearMap.BilinForm.isSymm_iff_flip.mp
      (isSymm_dotProductBilin (R := R) (ι := ι))
  simpa only [euclideanDual, LinearMap.BilinForm.orthogonal, hflip] using
    (Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin
      (B := dotProductBilin R R) (S := C) (T := D))

variable (R ι) in
/-- Euclidean duality is a Galois connection between codes and codes ordered by reverse
inclusion. -/
theorem euclideanDual_gc :
    @GaloisConnection (Submodule R (ι → R)) (Submodule R (ι → R))ᵒᵈ _ _
      euclideanDual euclideanDual :=
  fun _ _ ↦ le_euclideanDual_comm

/-- The dual of the zero code is the whole word space. -/
@[simp]
theorem euclideanDual_bot_eq_top :
    euclideanDual (⊥ : Submodule R (ι → R)) = ⊤ :=
  (euclideanDual_gc R ι).l_bot

/-- The dual of the whole word space is the zero code. -/
@[simp]
theorem euclideanDual_top_eq_bot :
    euclideanDual (⊤ : Submodule R (ι → R)) = ⊥ :=
  by simpa only [euclideanDual] using
    LinearMap.BilinForm.orthogonal_top_eq_bot
      (B := dotProductBilin R R) (dotProductBilin_isPerfPair R ι).nondegenerate

/-- Euclidean duality reverses inclusion. -/
theorem euclideanDual_antitone : Antitone (euclideanDual (R := R) (ι := ι)) :=
  (euclideanDual_gc R ι).monotone_l

/-- The Euclidean dual of a sum is the intersection of the Euclidean duals. -/
@[simp]
theorem euclideanDual_sup (C D : Submodule R (ι → R)) :
    euclideanDual (C ⊔ D) = euclideanDual C ⊓ euclideanDual D :=
  (euclideanDual_gc R ι).l_sup

/-! ### Self-orthogonal and self-dual codes -/

/-- A linear code is *self-orthogonal* when it is contained in its Euclidean dual, that is, when
any two of its codewords have zero dot product. -/
def IsSelfOrthogonal (C : Submodule R (ι → R)) : Prop :=
  C ≤ euclideanDual C

/-- A linear code is *self-dual* when it equals its Euclidean dual. -/
def IsSelfDual (C : Submodule R (ι → R)) : Prop :=
  C = euclideanDual C

variable {C D : Submodule R (ι → R)}

/-- Self-orthogonality is containment in the Euclidean dual. -/
theorem isSelfOrthogonal_iff_le : IsSelfOrthogonal C ↔ C ≤ euclideanDual C :=
  Iff.rfl

/-- A code is self-orthogonal exactly when any two of its words have zero dot product. -/
theorem isSelfOrthogonal_iff : IsSelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 := by
  rw [isSelfOrthogonal_iff_le]
  constructor
  · intro h x hx y hy
    exact mem_euclideanDual.mp (h hy) x hx
  · intro h y hy
    rw [mem_euclideanDual]
    exact fun x hx ↦ h x hx y hy

/-- Self-duality is equality with the Euclidean dual. -/
theorem isSelfDual_iff : IsSelfDual C ↔ C = euclideanDual C :=
  Iff.rfl

/-- A self-orthogonal code is contained in its Euclidean dual. -/
theorem IsSelfOrthogonal.le_euclideanDual (hC : IsSelfOrthogonal C) : C ≤ euclideanDual C :=
  hC

/-- The Euclidean dual of a self-dual code is the code itself. -/
theorem IsSelfDual.euclideanDual_eq (hC : IsSelfDual C) : euclideanDual C = C :=
  (isSelfDual_iff.mp hC).symm

/-- Every self-dual code is self-orthogonal. -/
theorem IsSelfDual.isSelfOrthogonal (hC : IsSelfDual C) : IsSelfOrthogonal C :=
  (isSelfDual_iff.mp hC).le

/-- Self-orthogonality passes to subcodes. -/
theorem IsSelfOrthogonal.mono (hD : IsSelfOrthogonal D) (hCD : C ≤ D) : IsSelfOrthogonal C :=
  hCD.trans (hD.le_euclideanDual.trans (euclideanDual_antitone hCD))

/-- The zero code is self-orthogonal. -/
@[simp]
theorem isSelfOrthogonal_bot : IsSelfOrthogonal (⊥ : Submodule R (ι → R)) :=
  isSelfOrthogonal_iff_le.mpr bot_le

section Field

variable {K : Type*} [Field K]

/-- Taking the Euclidean dual twice recovers the original code. -/
@[simp]
theorem euclideanDual_euclideanDual (C : Submodule K (ι → K)) :
    euclideanDual (euclideanDual C) = C := by
  simpa only [euclideanDual] using
    LinearMap.BilinForm.orthogonal_orthogonal
      (B := dotProductBilin K K) (dotProductBilin_isPerfPair K ι).nondegenerate
        (isSymm_dotProductBilin (R := K) (ι := ι)).isRefl C

variable (ι K) in
open OrderDual in
/-- Over a field, Euclidean duality is an inclusion-reversing involution of the lattice of
codes. -/
def euclideanDualOrderIso : Submodule K (ι → K) ≃o (Submodule K (ι → K))ᵒᵈ where
  toFun C := toDual (euclideanDual C)
  invFun C := euclideanDual (ofDual C)
  left_inv C := by simp only [ofDual_toDual, euclideanDual_euclideanDual]
  right_inv C := by simp only [euclideanDual_euclideanDual, toDual_ofDual]
  map_rel_iff' {C D} := by
    simp only [Equiv.coe_fn_mk, toDual_le_toDual]
    rw [le_euclideanDual_comm, euclideanDual_euclideanDual]

/-- The order isomorphism sends a code to its Euclidean dual. -/
@[simp]
theorem euclideanDualOrderIso_apply (C : Submodule K (ι → K)) :
    euclideanDualOrderIso ι K C = OrderDual.toDual (euclideanDual C) := by
  rfl

/-- The inverse of the order isomorphism is again Euclidean duality. -/
@[simp]
theorem euclideanDualOrderIso_symm_apply (C : (Submodule K (ι → K))ᵒᵈ) :
    (euclideanDualOrderIso ι K).symm C = euclideanDual (OrderDual.ofDual C) := by
  rfl

/-- Dual inclusion is equivalent to inclusion in the opposite direction. -/
theorem euclideanDual_le_euclideanDual_iff {C D : Submodule K (ι → K)} :
    euclideanDual C ≤ euclideanDual D ↔ D ≤ C := by
  simpa using (euclideanDualOrderIso ι K).le_iff_le (x := D) (y := C)

/-- Two codes have the same Euclidean dual exactly when they are equal. -/
theorem euclideanDual_injective :
    Function.Injective (euclideanDual (R := K) (ι := ι)) :=
  fun _ _ h ↦ (euclideanDualOrderIso ι K).injective (by simpa using h)

/-- The Euclidean dual of an intersection is the sum of the Euclidean duals. -/
@[simp]
theorem euclideanDual_inf (C D : Submodule K (ι → K)) :
    euclideanDual (C ⊓ D) = euclideanDual C ⊔ euclideanDual D := by
  simpa only [euclideanDualOrderIso_apply, ← toDual_sup, OrderDual.toDual_inj] using
    (euclideanDualOrderIso ι K).map_inf C D

/-- The dimensions of a code and its Euclidean dual add to the number of coordinates. -/
theorem finrank_add_finrank_euclideanDual (C : Submodule K (ι → K)) :
    finrank K C + finrank K (euclideanDual C) = Fintype.card ι := by
  have hdual := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := dotProductBilin K K) C
  have hnondeg : (dotProductBilin K K : BilinForm K (ι → K)).Nondegenerate :=
    (dotProductBilin_isPerfPair K ι).nondegenerate
  rw [LinearMap.BilinForm.Nondegenerate.ker_eq_bot hnondeg,
    inf_bot_eq, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hdual
  rw [euclideanDual]
  exact hdual

/-- A self-dual code has twice its dimension equal to its length. -/
theorem IsSelfDual.two_mul_finrank_eq_card {C : Submodule K (ι → K)} (hC : IsSelfDual C) :
    2 * finrank K C = Fintype.card ι := by
  have h := finrank_add_finrank_euclideanDual C
  rw [hC.euclideanDual_eq] at h
  simpa only [two_mul] using h

/-- A self-orthogonal code has dimension at most half the length. -/
theorem IsSelfOrthogonal.two_mul_finrank_le_card {C : Submodule K (ι → K)}
    (hC : IsSelfOrthogonal C) : 2 * finrank K C ≤ Fintype.card ι := by
  rw [two_mul, ← finrank_add_finrank_euclideanDual C]
  exact Nat.add_le_add_left (Submodule.finrank_mono hC.le_euclideanDual) _

/-- A self-orthogonal code of half the ambient dimension is self-dual. -/
theorem IsSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank {C : Submodule K (ι → K)}
    (hC : IsSelfOrthogonal C) (hdim : Fintype.card ι ≤ 2 * finrank K C) : IsSelfDual C := by
  apply Submodule.eq_of_le_of_finrank_le hC.le_euclideanDual
  rw [← Nat.add_le_add_iff_left (n := finrank K C), finrank_add_finrank_euclideanDual C]
  simpa only [two_mul] using hdim

/-- A code is self-dual exactly when it is self-orthogonal and has half the ambient dimension. -/
theorem isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq {C : Submodule K (ι → K)} :
    IsSelfDual C ↔ IsSelfOrthogonal C ∧ 2 * finrank K C = Fintype.card ι := by
  constructor
  · intro hC
    exact ⟨hC.isSelfOrthogonal, hC.two_mul_finrank_eq_card⟩
  · rintro ⟨hC, hdim⟩
    exact hC.isSelfDual_of_card_le_two_mul_finrank hdim.symm.le

/-- Over a finite field, the cardinalities of a code and its Euclidean dual multiply to the
cardinality of the whole word space. -/
theorem natCard_mul_natCard_euclideanDual (C : Submodule K (ι → K)) :
    Nat.card C * Nat.card (euclideanDual C) = Nat.card K ^ Fintype.card ι := by
  calc
    Nat.card C * Nat.card (euclideanDual C) =
        Nat.card K ^ finrank K C * Nat.card K ^ finrank K (euclideanDual C) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := C),
        Module.natCard_eq_pow_finrank (K := K) (V := euclideanDual C)]
    _ = Nat.card K ^ Fintype.card ι := by
      rw [← pow_add, finrank_add_finrank_euclideanDual]

/-- A self-dual code over a field with `q` elements has `q^(n/2)` words, where `n` is its
length. -/
theorem IsSelfDual.natCard_eq {C : Submodule K (ι → K)} (hC : IsSelfDual C) :
    Nat.card C = Nat.card K ^ (Fintype.card ι / 2) := by
  rw [Module.natCard_eq_pow_finrank (K := K), ← hC.two_mul_finrank_eq_card,
    Nat.mul_div_cancel_left _ two_pos]

/-- The Euclidean dual of a hyperplane in `ι → K` is spanned by any nonzero vector orthogonal to
every vector in the hyperplane. -/
theorem euclideanDual_eq_span_singleton {C : Submodule K (ι → K)}
    (hC : finrank K C + 1 = Fintype.card ι) {a : ι → K} (ha : a ≠ 0)
    (hCa : ∀ x ∈ C, x ⬝ᵥ a = 0) : euclideanDual C = K ∙ a := by
  have hdim : finrank K (euclideanDual C) = 1 := by
    have := finrank_add_finrank_euclideanDual C
    omega
  exact eq_span_singleton_of_mem_of_finrank_eq_one hdim (mem_euclideanDual.mpr hCa) ha

/-- A hyperplane in `ι → K` consists of the vectors having dot product zero with any fixed nonzero
vector orthogonal to it. -/
theorem mem_iff_dotProduct_eq_zero_of_finrank_add_one {C : Submodule K (ι → K)}
    (hC : finrank K C + 1 = Fintype.card ι) {a : ι → K} (ha : a ≠ 0)
    (hCa : ∀ x ∈ C, x ⬝ᵥ a = 0) {x : ι → K} :
    x ∈ C ↔ x ⬝ᵥ a = 0 := by
  conv_lhs => rw [← euclideanDual_euclideanDual C, euclideanDual_eq_span_singleton hC ha hCa]
  simp [dotProduct_comm]

/-- Any vector orthogonal to a hyperplane in `ι → K` is a scalar multiple of any fixed nonzero
vector orthogonal to it. -/
theorem exists_smul_eq_of_forall_dotProduct_eq_zero {C : Submodule K (ι → K)}
    (hC : finrank K C + 1 = Fintype.card ι) {a b : ι → K} (ha : a ≠ 0)
    (hCa : ∀ x ∈ C, x ⬝ᵥ a = 0) (hCb : ∀ x ∈ C, x ⬝ᵥ b = 0) :
    ∃ c : K, c • a = b := by
  have hb : b ∈ K ∙ a := by
    rw [← euclideanDual_eq_span_singleton hC ha hCa, mem_euclideanDual]
    exact hCb
  exact mem_span_singleton.mp hb

end Field

end Submodule
