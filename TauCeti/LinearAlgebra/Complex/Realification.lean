/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AlgebraTower

/-!
# Interleaved realification of complex families

The index equivalences order pairs of coordinates as consecutive real and imaginary parts.
The real family underlying a complex family places each vector immediately before its multiple
by `I`. These pairs span the restriction of scalars of the original complex span.
-/

public section

namespace TauCeti

/-- The index equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, k)` to `2 * i + k`. It orders
the real basis `b.complexToReal` as `(b₀, I • b₀, b₁, I • b₁, …)`. -/
def complexRealIndexEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- The interleaved index is the product index cast along commutativity of multiplication. -/
theorem complexRealIndexEquiv_apply (n : ℕ) (i : Fin n) (k : Fin 2) :
    complexRealIndexEquiv n (i, k) = Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (i, k)) := (rfl)

/-- The position of `(i, k)` under `complexRealIndexEquiv` is `2 * i + k`. -/
@[simp]
theorem complexRealIndexEquiv_apply_val (n : ℕ) (i : Fin n) (k : Fin 2) :
    (complexRealIndexEquiv n (i, k) : ℕ) = 2 * i + k := by
  simp [complexRealIndexEquiv, Nat.add_comm]

/-- Casting along an equality of real dimensions commutes with `complexRealIndexEquiv`. -/
@[simp]
theorem cast_complexRealIndexEquiv {m n : ℕ} (h : 2 * m = 2 * n) (i : Fin m) (k : Fin 2) :
    Fin.cast h (complexRealIndexEquiv m (i, k)) =
      complexRealIndexEquiv n (Fin.cast (by omega) i, k) :=
  Fin.ext (by simp)

/-- Interleaving an index in the first block agrees with including it after interleaving. -/
@[simp] theorem cast_castAdd_complexRealIndexEquiv {m n : ℕ}
    (h : 2 * m + 2 * n = 2 * (m + n)) (i : Fin m) (k : Fin 2) :
    Fin.cast h (Fin.castAdd (2 * n) (complexRealIndexEquiv m (i, k))) =
      complexRealIndexEquiv (m + n) (Fin.castAdd n i, k) :=
  Fin.ext (by simp)

/-- Interleaving an index in the second block agrees with including it after interleaving. -/
@[simp] theorem cast_natAdd_complexRealIndexEquiv {m n : ℕ}
    (h : 2 * m + 2 * n = 2 * (m + n)) (i : Fin n) (k : Fin 2) :
    Fin.cast h (Fin.natAdd (2 * m) (complexRealIndexEquiv n (i, k))) =
      complexRealIndexEquiv (m + n) (Fin.natAdd m i, k) :=
  Fin.ext (by simp; omega)

/-- Reindex real and imaginary blocks into adjacent real and imaginary coordinates. -/
def complexRealSumIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  (Equiv.boolProdEquivSum (Fin n)).symm.trans
    ((Equiv.prodComm Bool (Fin n)).trans
      ((Equiv.prodCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans (complexRealIndexEquiv n)))

/-- The first block gives the even positions in the interleaved order. -/
@[simp] theorem complexRealSumIndexEquiv_inl (n : ℕ) (i : Fin n) :
    complexRealSumIndexEquiv n (.inl i) = complexRealIndexEquiv n (i, 0) := (rfl)

/-- The second block gives the odd positions in the interleaved order. -/
@[simp] theorem complexRealSumIndexEquiv_inr (n : ℕ) (i : Fin n) :
    complexRealSumIndexEquiv n (.inr i) = complexRealIndexEquiv n (i, 1) := (rfl)

section Family

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {m n : ℕ}

/-- The real family `(v₀, I • v₀, v₁, I • v₁, …)` underlying a family `v` of `n` vectors of a
complex vector space, in the order of `TauCeti.complexRealIndexEquiv`. -/
noncomputable def complexToRealFamily (v : Fin n → E) : Fin (2 * n) → E := fun j ↦
  Complex.basisOneI ((complexRealIndexEquiv n).symm j).2 • v ((complexRealIndexEquiv n).symm j).1

/-- The entry of `TauCeti.complexToRealFamily v` at position `2 * i + k` is `v i` for `k = 0` and
`I • v i` for `k = 1`. -/
@[simp]
theorem complexToRealFamily_complexRealIndexEquiv (v : Fin n → E) (i : Fin n) (k : Fin 2) :
    complexToRealFamily v (complexRealIndexEquiv n (i, k)) = Complex.basisOneI k • v i := by
  simp [complexToRealFamily]

open scoped Pointwise in
/-- The paired family spans the restriction of scalars of the complex span, even when the
original family is linearly dependent. -/
theorem span_range_complexToRealFamily [Module ℝ E] [IsScalarTower ℝ ℂ E] (v : Fin n → E) :
    Submodule.span ℝ (Set.range (complexToRealFamily v)) =
      (Submodule.span ℂ (Set.range v)).restrictScalars ℝ := by
  rw [← Submodule.span_smul_of_span_eq_top Complex.basisOneI.span_eq, Set.range_smul_range]
  let e := (complexRealIndexEquiv n).symm.trans (Equiv.prodComm (Fin n) (Fin 2))
  have hv : complexToRealFamily v = (fun p ↦ Complex.basisOneI p.1 • v p.2) ∘ e := by
    funext j
    simp [complexToRealFamily, e]
  rw [hv, e.surjective.range_comp]

/-- Taking the underlying real family commutes with complex-linear maps. -/
theorem complexToRealFamily_comp (f : E →ₗ[ℂ] F) (v : Fin n → E) :
    complexToRealFamily (f ∘ v) = f ∘ complexToRealFamily v := by
  funext j
  simp [complexToRealFamily]

/-- The real family underlying an appended family is the appended real families, up to the
identification `2 * m + 2 * n = 2 * (m + n)` of index types. -/
theorem append_complexToRealFamily (u : Fin m → E) (v : Fin n → E) :
    Fin.append (complexToRealFamily u) (complexToRealFamily v) =
      complexToRealFamily (Fin.append u v) ∘ Fin.cast (by ring) := by
  funext j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv m).surjective j
    simp
  · obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv n).surjective j
    simp

end Family

end TauCeti
