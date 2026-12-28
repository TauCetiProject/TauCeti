/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Realization.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
import TauCeti.LinearAlgebra.SymmetricAlgebra.NonZeroDivisors

/-!
# Demazure surjectivity and Demazure operators of a realization

Let `P` be a realization of a Coxeter matrix over a commutative ring `k` on a module `X`, and let
`R = Sym_k(X)` be its polynomial ring, on which each reflection `s` acts by an algebra
automorphism. The *Demazure operator* `∂_s` of `R` is the divided difference
`∂_s(f) = (f - s(f)) / α_s`. It is defined as soon as the root `α_s` is a nonzerodivisor of `R`,
which is the case under *Demazure surjectivity*: for every `s`, some linear form takes the value
`1` on `α_s`, and `α_s^∨` takes the value `1` somewhere. This condition holds when `2` is a unit
in `k`, but not for every realization over `ℤ`.

The Demazure operator `∂_s` is `k`-linear, it lowers degrees by one, its kernel is the subalgebra
`R^s` of `s`-invariants, it takes values in `R^s` and it is `R^s`-linear. For `δ ∈ X` with
`α_s^∨(δ) = 1` and `α_s` regular, every `f ∈ R` is uniquely `f = g δ + h` with `g, h ∈ R^s`,
namely `g = ∂_s(f)` and `h = f - ∂_s(f) δ`. So `R` is a free `R^s`-module with basis `{1, δ}`.
These are the facts from which the Bott–Samelson bimodule `R ⊗_{R^s} R` is shown to be free of
rank two over `R` on each side.

## Main definitions

* `CoxeterMatrix.Realization.DemazureSurjective`: Demazure surjectivity of a realization.
* `CoxeterMatrix.Realization.invariants`: the subalgebra `R^s` of `Sym_k(X)` fixed by `s`.
* `CoxeterMatrix.Realization.demazureOperator`: the Demazure operator `∂_s`.
* `CoxeterMatrix.Realization.invariantsBasis`: the basis `{1, δ}` of `R` over `R^s`.

## Main results

* `CoxeterMatrix.Realization.demazureSurjective_of_isUnit_two`: Demazure surjectivity holds when
  `2` is a unit; `CoxeterMatrix.Realization.DemazureSurjective.baseChange` and
  `CoxeterMatrix.Realization.DemazureSurjective.dual`: it passes to base changes and to the dual
  realization.
* `CoxeterMatrix.Realization.DemazureSurjective.isRegular_ι_root`: under Demazure surjectivity
  the roots are nonzerodivisors of `Sym_k(X)`.
* `CoxeterMatrix.Realization.ker_demazureOperator`: `R^s` is the kernel of `∂_s`.
* `CoxeterMatrix.Realization.demazureOperator_mem_homogeneousSubmodule`: `∂_s` lowers degrees by
  one.
* `CoxeterMatrix.Realization.demazureOperator_map_reflection`: `∂_s(s f) = -∂_s(f)`.
* `CoxeterMatrix.Realization.existsUnique_decomposition`: every `f` is uniquely `g δ + h` with
  `g, h ∈ R^s`.
* `CoxeterMatrix.Realization.free_invariants`,
  `CoxeterMatrix.Realization.finrank_invariants`: `R` is free of rank two over `R^s`.
* `CoxeterMatrix.Realization.DemazureSurjective.existsUnique_decomposition`,
  `CoxeterMatrix.Realization.DemazureSurjective.free_invariants`,
  `CoxeterMatrix.Realization.DemazureSurjective.finrank_invariants`: the same results under
  Demazure surjectivity alone.

## References

* B. Elias and G. Williamson, *Soergel calculus*, Represent. Theory 20 (2016),
  arXiv:1309.0865, cited in the numbering of arXiv v1, which the published version does not
  share: §3.1, Assumption 3.7 and Claim 3.9.
* M. Demazure, *Invariants symétriques entiers des groupes de Weyl et torsion*, Invent. Math. 21
  (1973).
-/

public section

noncomputable section

open Module SymmetricAlgebra TensorProduct

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k X : Type*} [CommRing k] [AddCommGroup X]
  [Module k X] (P : M.Realization k X)

/-! ### Demazure surjectivity -/

/-- A realization is **Demazure surjective** if for every `s`, some linear form takes the value
`1` on the root `α_s`, and the coroot `α_s^∨` takes the value `1` on some vector. Equivalently,
the maps `X* → k`, `f ↦ f(α_s)`, and `α_s^∨ : X → k` are surjective
(`CoxeterMatrix.Realization.demazureSurjective_iff_surjective`). -/
def DemazureSurjective : Prop :=
  ∀ s, (∃ f : Dual k X, f (P.root s) = 1) ∧ ∃ x, P.coroot s x = 1

/-- A realization is Demazure surjective exactly when for every `s`, some linear form takes the
value `1` on `α_s` and `α_s^∨` takes the value `1` on some vector. -/
theorem demazureSurjective_def :
    P.DemazureSurjective ↔ ∀ s, (∃ f : Dual k X, f (P.root s) = 1) ∧ ∃ x, P.coroot s x = 1 :=
  Iff.rfl

/-- Demazure surjectivity says that the maps `X* → k`, `f ↦ f(α_s)`, and `α_s^∨ : X → k` are
surjective for every `s`. -/
theorem demazureSurjective_iff_surjective :
    P.DemazureSurjective ↔
      ∀ s, Function.Surjective (Dual.eval k X (P.root s)) ∧ Function.Surjective (P.coroot s) := by
  -- A linear form is surjective exactly when its range, an ideal of `k`, contains `1`.
  simp only [DemazureSurjective, ← LinearMap.range_eq_top, Ideal.eq_top_iff_one,
    LinearMap.mem_range, Dual.eval_apply]

variable {P}

/-- Under Demazure surjectivity, some linear form takes the value `1` on each root. -/
theorem DemazureSurjective.exists_apply_root_eq_one (h : P.DemazureSurjective) (s : B) :
    ∃ f : Dual k X, f (P.root s) = 1 :=
  (h s).1

/-- Under Demazure surjectivity, each coroot takes the value `1` on some vector. -/
theorem DemazureSurjective.exists_coroot_apply_eq_one (h : P.DemazureSurjective) (s : B) :
    ∃ x, P.coroot s x = 1 :=
  (h s).2

variable (P) in
/-- A realization over a ring in which `2` is a unit is Demazure surjective: `α_s^∨ / 2` takes
the value `1` on `α_s`, and `α_s^∨` takes the value `1` on `α_s / 2`. -/
theorem demazureSurjective_of_isUnit_two (h : IsUnit (2 : k)) : P.DemazureSurjective :=
  fun s ↦ ⟨⟨h.unit⁻¹ • P.coroot s, by simp [Units.smul_def]⟩,
    ⟨h.unit⁻¹ • P.root s, by simp [Units.smul_def]⟩⟩

/-- The dual of a Demazure surjective realization is Demazure surjective. -/
theorem DemazureSurjective.dual (h : P.DemazureSurjective) : P.dual.DemazureSurjective := by
  intro s
  obtain ⟨f, hf⟩ := h.exists_apply_root_eq_one s
  obtain ⟨x, hx⟩ := h.exists_coroot_apply_eq_one s
  exact ⟨⟨Dual.eval k X x, by rwa [root_dual, Dual.eval_apply]⟩,
    ⟨f, by rwa [coroot_dual, Dual.eval_apply]⟩⟩

/-- Base change preserves Demazure surjectivity. -/
theorem DemazureSurjective.baseChange (A : Type*) [CommRing A] [Algebra k A]
    (h : P.DemazureSurjective) : (P.baseChange A).DemazureSurjective := by
  intro s
  obtain ⟨f, hf⟩ := h.exists_apply_root_eq_one s
  obtain ⟨x, hx⟩ := h.exists_coroot_apply_eq_one s
  exact ⟨⟨f.baseChange A, by rw [root_baseChange, Dual.baseChange_apply_tmul, hf, one_smul]⟩,
    ⟨1 ⊗ₜ x, by rw [coroot_baseChange, Dual.baseChange_apply_tmul, hx, one_smul]⟩⟩

/-- Under Demazure surjectivity, the roots are nonzerodivisors in the polynomial ring
`Sym_k(X)`. -/
theorem DemazureSurjective.isRegular_ι_root (h : P.DemazureSurjective) (s : B) :
    IsRegular (ι k X (P.root s)) :=
  let ⟨_, hf⟩ := h.exists_apply_root_eq_one s
  isRegular_ι_of_apply_eq_one hf

variable (P)

/-! ### Invariants of a reflection -/

/-- The subalgebra `R^s` of the polynomial ring `R = Sym_k(X)` of elements fixed by the reflection
`s`. -/
def invariants (s : B) : Subalgebra k (SymmetricAlgebra k X) :=
  AlgHom.equalizer (map k (P.reflection s)) (AlgHom.id k _)

/-- An element of `Sym_k(X)` is in `R^s` exactly when `s` fixes it. -/
@[simp]
theorem mem_invariants {s : B} {p : SymmetricAlgebra k X} :
    p ∈ P.invariants s ↔ map k (P.reflection s) p = p :=
  AlgHom.mem_equalizer ..

/-! ### Demazure operators -/

/-- The **Demazure operator** `∂_s(f) = (f - s(f)) / α_s` on `Sym_k(X)`, for a root `α_s` which
is a nonzerodivisor of `Sym_k(X)` (for instance under Demazure surjectivity,
`CoxeterMatrix.Realization.DemazureSurjective.isRegular_ι_root`). It is characterized by
`α_s ∂_s(f) = f - s(f)` (`CoxeterMatrix.Realization.demazureOperator_eq_iff`). -/
def demazureOperator (s : B) (hs : IsLeftRegular (ι k X (P.root s))) :
    Module.End k (SymmetricAlgebra k X) :=
  dividedDifference (P.reflection s) (P.root s)
    (fun x ↦ Submodule.mem_span_singleton.2 ⟨_, (P.sub_reflection_apply s x).symm⟩) hs

variable {P} {s : B} {hs : IsLeftRegular (ι k X (P.root s))}

/-- The Demazure operator is the divided difference for the reflection `s` and the root `α_s`, so
that the API of `SymmetricAlgebra.dividedDifference` applies to it. -/
theorem demazureOperator_eq_dividedDifference
    (hσ : ∀ x, x - P.reflection s x ∈ k ∙ P.root s) :
    P.demazureOperator s hs = dividedDifference (P.reflection s) (P.root s) hσ hs :=
  (rfl)

/-- The defining identity `α_s ∂_s(f) = f - s(f)` of the Demazure operator. -/
@[simp]
theorem ι_root_mul_demazureOperator (p : SymmetricAlgebra k X) :
    ι k X (P.root s) * P.demazureOperator s hs p = p - map k (P.reflection s) p :=
  ι_mul_dividedDifference p

/-- `∂_s(f)` is the unique `g` with `α_s g = f - s(f)`. -/
theorem demazureOperator_eq_iff {p q : SymmetricAlgebra k X} :
    P.demazureOperator s hs p = q ↔ ι k X (P.root s) * q = p - map k (P.reflection s) p :=
  dividedDifference_eq_iff

/-- On a vector `x`, the Demazure operator is the scalar `α_s^∨(x)`. -/
@[simp]
theorem demazureOperator_ι (x : X) :
    P.demazureOperator s hs (ι k X x) = algebraMap k _ (P.coroot s x) :=
  dividedDifference_ι (P.sub_reflection_apply s x)

/-- The Demazure operator vanishes on constants. -/
@[simp]
theorem demazureOperator_algebraMap (r : k) :
    P.demazureOperator s hs (algebraMap k (SymmetricAlgebra k X) r) = 0 :=
  dividedDifference_algebraMap r

/-- The Demazure operator vanishes on `1`. -/
@[simp]
theorem demazureOperator_one : P.demazureOperator s hs 1 = 0 := by
  simpa using demazureOperator_algebraMap (hs := hs) (1 : k)

/-- `∂_s(f)` vanishes exactly when `f` is `s`-invariant. -/
@[simp]
theorem demazureOperator_eq_zero_iff {p : SymmetricAlgebra k X} :
    P.demazureOperator s hs p = 0 ↔ p ∈ P.invariants s := by
  rw [mem_invariants]
  exact dividedDifference_eq_zero_iff

/-- The kernel of the Demazure operator `∂_s` is the invariant subalgebra `R^s`. -/
theorem ker_demazureOperator :
    LinearMap.ker (P.demazureOperator s hs) = Subalgebra.toSubmodule (P.invariants s) := by
  ext p
  rw [LinearMap.mem_ker, demazureOperator_eq_zero_iff, Subalgebra.mem_toSubmodule]

/-- The Demazure operator takes values in the invariants `R^s`. -/
theorem demazureOperator_mem_invariants (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs p ∈ P.invariants s :=
  P.mem_invariants.2 (map_dividedDifference_eq (P.involutive_reflection s) p)

/-- The Demazure operator squares to zero. -/
@[simp]
theorem demazureOperator_demazureOperator (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs (P.demazureOperator s hs p) = 0 :=
  demazureOperator_eq_zero_iff.2 (demazureOperator_mem_invariants p)

/-- **The twisted Leibniz rule** `∂_s(fg) = ∂_s(f) g + s(f) ∂_s(g)`. -/
theorem demazureOperator_mul (p q : SymmetricAlgebra k X) :
    P.demazureOperator s hs (p * q) =
      P.demazureOperator s hs p * q + map k (P.reflection s) p * P.demazureOperator s hs q :=
  dividedDifference_mul p q

/-- The Demazure operator is `R^s`-linear. -/
theorem demazureOperator_mul_of_mem_invariants {a : SymmetricAlgebra k X} (ha : a ∈ P.invariants s)
    (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs (a * p) = a * P.demazureOperator s hs p :=
  dividedDifference_mul_of_map_eq (P.mem_invariants.1 ha) p

/-- The Demazure operator lowers degrees by one: it maps the degree-`n + 1` part of `Sym_k(X)` to
the degree-`n` part. -/
theorem demazureOperator_mem_homogeneousSubmodule {n : ℕ} {p : SymmetricAlgebra k X}
    (hp : p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k X (n + 1)) :
    P.demazureOperator s hs p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k X n :=
  dividedDifference_mem_homogeneousSubmodule hp

/-- The Demazure operator anticommutes with the reflection: `∂_s(s f) = -∂_s(f)`. -/
@[simp]
theorem demazureOperator_map_reflection (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs (map k (P.reflection s) p) = -P.demazureOperator s hs p :=
  dividedDifference_map (P.involutive_reflection s) p

/-! ### The basis `{1, δ}` of `R` over `R^s` -/

variable {δ : X}

/-- For `α_s^∨(δ) = 1`, the Demazure operator sends `g δ` to `g` for `g ∈ R^s`. -/
theorem demazureOperator_mul_ι_of_mem_invariants (hδ : P.coroot s δ = 1)
    {g : SymmetricAlgebra k X} (hg : g ∈ P.invariants s) :
    P.demazureOperator s hs (g * ι k X δ) = g := by
  rw [demazureOperator_mul_of_mem_invariants hg, demazureOperator_ι, hδ, map_one, mul_one]

/-- For `α_s^∨(δ) = 1`, the invariant part `f - ∂_s(f) δ` of `f` lies in `R^s`. -/
theorem sub_demazureOperator_mul_ι_mem_invariants (hδ : P.coroot s δ = 1)
    (p : SymmetricAlgebra k X) :
    p - P.demazureOperator s hs p * ι k X δ ∈ P.invariants s := by
  rw [← demazureOperator_eq_zero_iff (hs := hs), map_sub,
    demazureOperator_mul_ι_of_mem_invariants hδ (demazureOperator_mem_invariants p), sub_self]

/-- For `α_s^∨(δ) = 1`, the product `δ (α_s - δ) = -δ s(δ)` is `s`-invariant. -/
theorem ι_mul_ι_root_sub_mem_invariants (hδ : P.coroot s δ = 1) :
    ι k X δ * ι k X (P.root s - δ) ∈ P.invariants s := by
  rw [mem_invariants, map_mul, map_apply_ι, map_apply_ι, map_sub,
    P.reflection_apply_of_coroot_eq_one hδ, P.reflection_root_self]
  simp only [map_sub, map_neg]
  ring

/-- For `α_s^∨(δ) = 1`, the Demazure operator takes the value `1` on `α_s - δ`. -/
theorem demazureOperator_ι_root_sub (hδ : P.coroot s δ = 1) :
    P.demazureOperator s hs (ι k X (P.root s - δ)) = 1 := by
  rw [demazureOperator_ι, map_sub, P.coroot_root, hδ]
  norm_num

/-- For `α_s^∨(δ) = 1`, every `f` is `∂_s(f) (α_s - δ) + ∂_s(f δ)`. This is the expansion of `f`
over `R^s` in terms of `α_s - δ` and `1`. -/
theorem demazureOperator_mul_ι_root_sub_add (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    P.demazureOperator s hs p * ι k X (P.root s - δ) + P.demazureOperator s hs (p * ι k X δ) =
      p := by
  rw [mul_comm p, demazureOperator_mul, demazureOperator_ι, hδ, map_apply_ι,
    P.reflection_apply_of_coroot_eq_one hδ, map_one, one_mul]
  simp only [map_sub]
  ring

/-- For `α_s^∨(δ) = 1`, the Demazure operator `∂_s` maps onto the invariants `R^s`. -/
theorem range_demazureOperator (hδ : P.coroot s δ = 1) :
    LinearMap.range (P.demazureOperator s hs) = Subalgebra.toSubmodule (P.invariants s) := by
  refine le_antisymm ?_ fun g hg ↦ ⟨g * ι k X δ, demazureOperator_mul_ι_of_mem_invariants hδ hg⟩
  rintro _ ⟨p, rfl⟩
  exact demazureOperator_mem_invariants p

variable (P) in
/-- **Elias–Williamson, Claim 3.9** (arXiv v1 numbering). For a root `α_s` that is a
nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`, every `f ∈ Sym_k(X)` is uniquely `g δ + h` with
`g, h ∈ R^s`. -/
theorem existsUnique_decomposition (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    ∃! gh : P.invariants s × P.invariants s,
      p = (gh.1 : SymmetricAlgebra k X) * ι k X δ + gh.2 := by
  refine ⟨(⟨_, demazureOperator_mem_invariants (hs := hs) p⟩,
    ⟨_, sub_demazureOperator_mul_ι_mem_invariants (hs := hs) hδ p⟩), by simp, ?_⟩
  rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩ rfl
  have hg' : P.demazureOperator s hs (g * ι k X δ + h) = g := by
    rw [map_add, demazureOperator_mul_ι_of_mem_invariants hδ hg,
      demazureOperator_eq_zero_iff.2 hh, add_zero]
  ext <;> simp [hg']

variable (P hs) in
/-- The basis `{1, δ}` of the polynomial ring `R = Sym_k(X)` over the invariants `R^s`, for a
root `α_s` that is a nonzerodivisor and `δ ∈ X` with `α_s^∨(δ) = 1`. The coordinates of `f` are
`f - ∂_s(f) δ` and `∂_s(f)`. -/
def invariantsBasis (hδ : P.coroot s δ = 1) :
    Basis (Fin 2) (P.invariants s) (SymmetricAlgebra k X) :=
  .ofEquivFun
    { toFun p := ![⟨_, sub_demazureOperator_mul_ι_mem_invariants (hs := hs) hδ p⟩,
        ⟨_, demazureOperator_mem_invariants (hs := hs) p⟩]
      invFun c := (c 0 : SymmetricAlgebra k X) + c 1 * ι k X δ
      map_add' p q := by
        ext i : 1
        fin_cases i <;> ext <;> simp [add_mul, sub_add_sub_comm]
      map_smul' a p := by
        ext i : 1
        fin_cases i <;> ext <;>
          simp [Subalgebra.smul_def, demazureOperator_mul_of_mem_invariants a.property, mul_sub,
            mul_assoc]
      left_inv p := by simp
      right_inv c := by
        have hc : P.demazureOperator s hs ((c 0 : SymmetricAlgebra k X) + c 1 * ι k X δ) = c 1 := by
          rw [map_add, demazureOperator_eq_zero_iff.2 (c 0).property,
            demazureOperator_mul_ι_of_mem_invariants hδ (c 1).property, zero_add]
        ext i : 1
        fin_cases i <;> ext <;> simp [hc] }

/-- The first vector of the basis `{1, δ}` is `1`. -/
@[simp]
theorem invariantsBasis_zero (hδ : P.coroot s δ = 1) : P.invariantsBasis hs hδ 0 = 1 := by
  simp [invariantsBasis]

/-- The second vector of the basis `{1, δ}` is `δ`. -/
@[simp]
theorem invariantsBasis_one (hδ : P.coroot s δ = 1) : P.invariantsBasis hs hδ 1 = ι k X δ := by
  simp [invariantsBasis]

/-- The coordinate of `f` on the basis vector `1` is `f - ∂_s(f) δ`. -/
@[simp]
theorem coe_invariantsBasis_repr_zero (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    ((P.invariantsBasis hs hδ).repr p 0 : SymmetricAlgebra k X) =
      p - P.demazureOperator s hs p * ι k X δ := by
  simp [invariantsBasis]

/-- The coordinate of `f` on the basis vector `δ` is `∂_s(f)`. -/
@[simp]
theorem coe_invariantsBasis_repr_one (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    ((P.invariantsBasis hs hδ).repr p 1 : SymmetricAlgebra k X) = P.demazureOperator s hs p := by
  simp [invariantsBasis]

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and a vector on which `α_s^∨` is `1`, the polynomial
ring `Sym_k(X)` is a free module over the invariants `R^s`. -/
theorem free_invariants (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) :
    Module.Free (P.invariants s) (SymmetricAlgebra k X) :=
  .of_basis (P.invariantsBasis hs hδ)

variable (P) in
/-- For a root `α_s` that is a nonzerodivisor and a vector on which `α_s^∨` is `1`, the polynomial
ring `Sym_k(X)` has rank two over the invariants `R^s`; it is free with basis `{1, δ}`
(`CoxeterMatrix.Realization.free_invariants`). -/
theorem finrank_invariants [Nontrivial k] (hs : IsLeftRegular (ι k X (P.root s)))
    (hδ : P.coroot s δ = 1) :
    finrank (P.invariants s) (SymmetricAlgebra k X) = 2 := by
  rw [finrank_eq_card_basis (P.invariantsBasis hs hδ), Fintype.card_fin]

/-! ### The decomposition and the basis under Demazure surjectivity -/

/-- **Elias–Williamson, Claim 3.9** (arXiv v1 numbering), under Demazure surjectivity: for
`δ ∈ X` with `α_s^∨(δ) = 1`, every `f ∈ Sym_k(X)` is uniquely `g δ + h` with `g, h ∈ R^s`. -/
theorem DemazureSurjective.existsUnique_decomposition (h : P.DemazureSurjective) (s : B)
    (hδ : P.coroot s δ = 1) (p : SymmetricAlgebra k X) :
    ∃! gh : P.invariants s × P.invariants s,
      p = (gh.1 : SymmetricAlgebra k X) * ι k X δ + gh.2 :=
  P.existsUnique_decomposition (h.isRegular_ι_root s).left hδ p

/-- Under Demazure surjectivity, the polynomial ring `Sym_k(X)` is a free module over the
invariants `R^s`. -/
theorem DemazureSurjective.free_invariants (h : P.DemazureSurjective) (s : B) :
    Module.Free (P.invariants s) (SymmetricAlgebra k X) :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.free_invariants (h.isRegular_ι_root s).left hδ

/-- Under Demazure surjectivity, the polynomial ring `Sym_k(X)` has rank two over the invariants
`R^s`; it is free (`CoxeterMatrix.Realization.DemazureSurjective.free_invariants`). -/
theorem DemazureSurjective.finrank_invariants [Nontrivial k] (h : P.DemazureSurjective) (s : B) :
    finrank (P.invariants s) (SymmetricAlgebra k X) = 2 :=
  let ⟨_, hδ⟩ := h.exists_coroot_apply_eq_one s
  P.finrank_invariants (h.isRegular_ι_root s).left hδ

end CoxeterMatrix.Realization
