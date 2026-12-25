/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Binomial
import Mathlib.Tactic.FastInstance
import Mathlib.Tactic.Module

/-!
# Intertwining operators between modules of a vertex operator algebra

Let `M`, `N` and `P` be weak modules of a vertex operator algebra `V` over a field `K` of
characteristic zero. An *intertwining operator* of type `(P; M N)` is a formal series
`Y(x,z) y = ∑ᵣ x₍ᵣ₎ y z^(-r-1)`, bilinear in `x : M` and `y : N` with coefficients in `P`,
whose exponents `r` range over the whole scalar field `K`, subject to:

* truncation: for fixed `x`, `y` and `r`, the modes `x₍ᵣ₊ᵢ₎ y` vanish for large natural `i`;
* the derivative law `Y(L(-1)x,z) = ∂_z Y(x,z)`;
* the full Jacobi identity against every state of `V`.

For `K = ℂ` these are the intertwining operators of Frenkel, Huang and Lepowsky, without
logarithms. The exponents of a given operator are not required to lie in one coset of `ℤ`, and
truncation is not required to be uniform over cosets. Modules enter only through their weak
module structures, so the definition applies in particular to ordinary modules.

The definition, the commutator formula and the `L(0)` degree identity are adapted from
`FusionImpliesPivotal/ComplexIntertwiner.lean` in the Lean project `fusion-implies-pivotal`,
developed with Codex GPT-6.

The vacuum-coefficient section—mode vanishing, the morphism `vacuumModeHom`, and its
injectivity—follows Fedor K. Popov's Lean_VOA
[`VOA/Maintained/Intertwining/Huang/FusionUnit.lean`](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Intertwining/Huang/FusionUnit.lean#L246-L310)
at revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1 (Apache 2.0), with the vacuum Jacobi
specialization replacing the source's annihilator-closure step.

The coefficient convention is that of `TauCeti.FormalVertexAxioms.WeakModule`: the mode indexed by
`r` is the coefficient of `z^(-r-1)`.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator`: intertwining operators, with
  their `K`-vector space structure.

## Main results

* `VertexOperator.hasFiniteSupport_intertwining_jacobi_lhs` and
  `VertexOperator.hasFiniteSupport_intertwining_jacobi_rhs`: both sums in the Jacobi identity are
  finite, for any family of modes with the needed truncation.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.ncoeff_field_mode_sub_eq_finsum`:
  the commutator formula.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.L_neg_one_mode` and
  `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.L_zero_mode`: the brackets with
  `L(-1)` and `L(0)`.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.mode_mem_weightSpace`: if `x` and
  `y` have weights `α` and `β`, then `x₍ᵣ₎ y` has weight `α + β - r - 1`.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.vacuumModeHom`:
  extraction of the vacuum coefficient as a module morphism, which determines an
  adjoint-input intertwining operator.

## References

* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras
  and modules*, Section 5.4.
* F. K. Popov, `FusionUnit.lean` in Lean_VOA, revision
  72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-/

public section

noncomputable section

open scoped VertexOperator

/-! ### Finiteness of the Jacobi sums -/

namespace VertexOperator

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- For a field `F` on `M` and any family `Y` of bilinear modes, the sum over iterated modes in the
Jacobi identity is finite. -/
theorem hasFiniteSupport_intertwining_jacobi_lhs (F : VertexOperator R M)
    (Y : R → M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) (m n : ℤ) (r : R) :
    Function.HasFiniteSupport (fun i : ℕ ↦
      Ring.choose m i • Y (m + r - i) ((F[[n + i]]) x) y) := by
  obtain ⟨d, hd⟩ := F.exists_forall_ncoeff_add_apply_eq_zero x n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero d fun i hi ↦ by simp [hd i hi]

/-- For fields `F` on `N` and `G` on `P`, and a family `Y` of bilinear modes that is truncated at
the inputs `x`, `y` along the natural translates of `r`, the sum over composed modes in the Jacobi
identity is finite. -/
theorem hasFiniteSupport_intertwining_jacobi_rhs (F : VertexOperator R N) (G : VertexOperator R P)
    (Y : R → M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) (m n : ℤ) (r : R)
    (hY : ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y (r + i) x y = 0) :
    Function.HasFiniteSupport (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
      ((G[[m + n - i]]) (Y (r + i) x y) -
        (n.negOnePow : ℤ) • Y (n + r - i) x ((F[[m + i]]) y))) := by
  obtain ⟨d, hd⟩ := hY
  obtain ⟨e, he⟩ := F.exists_forall_ncoeff_add_apply_eq_zero y m
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero (max d e) fun i hi ↦ by
    simp [hd i (le_of_max_le_left hi), he i (le_of_max_le_right hi)]

end VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N P : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
  {A : VertexOperatorAlgebraAxioms K V}

/-- An intertwining operator of type `(P; M N)` between weak modules of a vertex operator
algebra: a family of bilinear modes `x₍ᵣ₎ y`, the coefficients of `z^(-r-1)`, indexed by the
scalar field and satisfying truncation along integer translates, the `L(-1)`-derivative law and
the full Jacobi identity. -/
@[ext]
structure IntertwiningOperator (B : A.WeakModule M) (C : A.WeakModule N)
    (D : A.WeakModule P) where
  /-- The mode `x₍ᵣ₎ y`, the coefficient of `z^(-r-1)`. -/
  mode : K → M →ₗ[K] N →ₗ[K] P
  /-- For fixed inputs, the modes vanish far enough along the natural translates of an index. -/
  exists_forall_mode_add_eq_zero : ∀ (x : M) (y : N) (r : K),
    ∃ d : ℕ, ∀ i : ℕ, d ≤ i → mode (r + i) x y = 0
  /-- The derivative law `(L(-1)x)₍ᵣ₎ = -r x₍ᵣ₋₁₎`. -/
  mode_L_neg_one : ∀ (r : K) (x : M) (y : N),
    mode r (B.L (-1) x) y = (-r) • mode (r - 1) x y
  /-- The full Jacobi identity, in the normalization of `WeakModule.jacobi`. -/
  jacobi : ∀ (a : V) (x : M) (y : N) (m n : ℤ) (r : K),
    (∑ᶠ i : ℕ, Ring.choose m i • mode (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) (mode (r + i) x y) -
          (n.negOnePow : ℤ) • mode (n + r - i) x (((C.field a)[[m + i]]) y))

namespace IntertwiningOperator

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- An intertwining operator is determined by its modes. -/
theorem mode_injective :
    Function.Injective (mode : IntertwiningOperator B C D → K → M →ₗ[K] N →ₗ[K] P) :=
  fun _ _ ↦ IntertwiningOperator.ext

/-! ### The vector space of intertwining operators -/

/-- The Jacobi identity is preserved by sums. -/
private theorem jacobi_add (I J : IntertwiningOperator B C D) (a : V) (x : M) (y : N)
    (m n : ℤ) (r : K) :
    (∑ᶠ i : ℕ, Ring.choose m i • (I.mode + J.mode) (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) ((I.mode + J.mode) (r + i) x y) -
          (n.negOnePow : ℤ) • (I.mode + J.mode) (n + r - i) x (((C.field a)[[m + i]]) y)) := by
  have h := congrArg₂ (· + ·) (I.jacobi a x y m n r) (J.jacobi a x y m n r)
  rw [← finsum_add_distrib ((B.field a).hasFiniteSupport_intertwining_jacobi_lhs I.mode x y m n r)
      ((B.field a).hasFiniteSupport_intertwining_jacobi_lhs J.mode x y m n r),
    ← finsum_add_distrib
      ((C.field a).hasFiniteSupport_intertwining_jacobi_rhs (D.field a) I.mode x y m n r
        (I.exists_forall_mode_add_eq_zero x y r))
      ((C.field a).hasFiniteSupport_intertwining_jacobi_rhs (D.field a) J.mode x y m n r
        (J.exists_forall_mode_add_eq_zero x y r))] at h
  convert h using 3 with i i
  · simp
  · simp only [Pi.add_apply, LinearMap.add_apply, map_add, ← smul_add]
    congr 1
    rw [smul_add]
    abel

/-- The Jacobi identity is preserved by scalar multiples. -/
private theorem jacobi_smul (c : K) (I : IntertwiningOperator B C D) (a : V) (x : M) (y : N)
    (m n : ℤ) (r : K) :
    (∑ᶠ i : ℕ, Ring.choose m i • (c • I.mode) (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) ((c • I.mode) (r + i) x y) -
          (n.negOnePow : ℤ) • (c • I.mode) (n + r - i) x (((C.field a)[[m + i]]) y)) := by
  have h := congrArg (c • ·) (I.jacobi a x y m n r)
  simp only [smul_finsum] at h
  convert h using 3 with i i
  · simp [smul_comm c]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul]
    rw [smul_comm (n.negOnePow : ℤ) c, ← smul_sub, smul_comm c]

variable (B C D) in
/-- The mode families of intertwining operators form a subspace of all families of bilinear
maps. -/
def modeSubmodule : Submodule K (K → M →ₗ[K] N →ₗ[K] P) where
  carrier := Set.range (mode : IntertwiningOperator B C D → _)
  zero_mem' := ⟨{ mode := 0
                  exists_forall_mode_add_eq_zero := by simp
                  mode_L_neg_one := by simp
                  jacobi := by simp }, rfl⟩
  add_mem' := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    refine ⟨{ mode := I.mode + J.mode
              exists_forall_mode_add_eq_zero := fun x y r ↦ ?_
              mode_L_neg_one := fun r x y ↦ ?_
              jacobi := jacobi_add I J }, rfl⟩
    · obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero x y r
      obtain ⟨e, he⟩ := J.exists_forall_mode_add_eq_zero x y r
      exact ⟨max d e, fun i hi ↦ by
        simp [hd i (le_of_max_le_left hi), he i (le_of_max_le_right hi)]⟩
    · simp [I.mode_L_neg_one, J.mode_L_neg_one]
  smul_mem' := by
    rintro c _ ⟨I, rfl⟩
    refine ⟨{ mode := c • I.mode
              exists_forall_mode_add_eq_zero := fun x y r ↦ ?_
              mode_L_neg_one := fun r x y ↦ ?_
              jacobi := jacobi_smul c I }, rfl⟩
    · obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero x y r
      exact ⟨d, fun i hi ↦ by simp [hd i hi]⟩
    · simp [I.mode_L_neg_one, smul_comm c]

/-- A family of bilinear maps lies in `modeSubmodule` exactly when it is the mode family of an
intertwining operator. -/
@[simp]
theorem mem_modeSubmodule_iff {Y : K → M →ₗ[K] N →ₗ[K] P} :
    Y ∈ modeSubmodule B C D ↔ ∃ I : IntertwiningOperator B C D, I.mode = Y := Iff.rfl

variable (B C D) in
/-- Intertwining operators are the elements of the subspace of their mode families. -/
def equivModeSubmodule : IntertwiningOperator B C D ≃ modeSubmodule B C D :=
  Equiv.ofInjective mode mode_injective

/-- The element of `modeSubmodule` given by an intertwining operator is its mode family. -/
@[simp]
theorem coe_equivModeSubmodule_apply (I : IntertwiningOperator B C D) :
    (equivModeSubmodule B C D I : K → M →ₗ[K] N →ₗ[K] P) = I.mode := (rfl)

/-- The intertwining operator given by an element of `modeSubmodule` has that element as its mode
family. -/
@[simp]
theorem mode_equivModeSubmodule_symm_apply (Y : modeSubmodule B C D) :
    ((equivModeSubmodule B C D).symm Y).mode = Y :=
  congrArg Subtype.val ((equivModeSubmodule B C D).apply_symm_apply Y)

/-- Intertwining operators are added mode by mode. -/
instance : AddCommGroup (IntertwiningOperator B C D) :=
  fast_instance% (equivModeSubmodule B C D).addCommGroup

/-- Scalars act on intertwining operators mode by mode. -/
instance : Module K (IntertwiningOperator B C D) :=
  fast_instance% (equivModeSubmodule B C D).addEquiv.module K

variable (B C D) in
/-- The mode family of an intertwining operator, as a linear map. -/
def modeLinearMap : IntertwiningOperator B C D →ₗ[K] K → M →ₗ[K] N →ₗ[K] P :=
  (modeSubmodule B C D).subtype ∘ₗ ((equivModeSubmodule B C D).addEquiv.linearEquiv K).toLinearMap

/-- `modeLinearMap` is the mode family. -/
@[simp]
theorem modeLinearMap_apply (I : IntertwiningOperator B C D) :
    modeLinearMap B C D I = I.mode := (rfl)

/-- The modes of the zero operator vanish. -/
@[simp]
theorem mode_zero : (0 : IntertwiningOperator B C D).mode = 0 := map_zero (modeLinearMap B C D)

/-- The modes of a sum are the sums of the modes. -/
@[simp]
theorem mode_add (I J : IntertwiningOperator B C D) : (I + J).mode = I.mode + J.mode :=
  map_add (modeLinearMap B C D) I J

/-- The modes of a negative are the negatives of the modes. -/
@[simp]
theorem mode_neg (I : IntertwiningOperator B C D) : (-I).mode = -I.mode :=
  map_neg (modeLinearMap B C D) I

/-- The modes of a difference are the differences of the modes. -/
@[simp]
theorem mode_sub (I J : IntertwiningOperator B C D) : (I - J).mode = I.mode - J.mode :=
  map_sub (modeLinearMap B C D) I J

/-- The modes of a scalar multiple are the scalar multiples of the modes. -/
@[simp]
theorem mode_smul (c : K) (I : IntertwiningOperator B C D) : (c • I).mode = c • I.mode :=
  map_smul (modeLinearMap B C D) c I

/-! ### The commutator formula and the conformal brackets -/

variable (I : IntertwiningOperator B C D)

private theorem finsum_choose_zero_smul (f : ℕ → P) :
    ∑ᶠ i : ℕ, Ring.choose (0 : ℤ) i • f i = f 0 := by
  simpa only [one_mul, one_smul] using
    TauCeti.Ring.finsum_choose_zero_mul_smul (fun _ ↦ (1 : ℤ)) f

/-- The commutator formula: `a₍ₘ₎ (x₍ᵣ₎ y) - x₍ᵣ₎ (a₍ₘ₎ y) = ∑ᵢ (m choose i) (a₍ᵢ₎ x)₍ₘ₊ᵣ₋ᵢ₎ y`. -/
theorem ncoeff_field_mode_sub_eq_finsum (a : V) (x : M) (y : N) (m : ℤ) (r : K) :
    ((D.field a)[[m]]) (I.mode r x y) - I.mode r x (((C.field a)[[m]]) y) =
      ∑ᶠ i : ℕ, Ring.choose m i • I.mode (m + r - i) (((B.field a)[[(i : ℤ)]]) x) y := by
  have h := I.jacobi a x y m 0 r
  conv_rhs at h =>
    rw [TauCeti.Ring.finsum_choose_zero_mul_smul]
  simpa using h.symm

/-- The iterate formula obtained by specializing the first Jacobi index to zero. -/
theorem mode_ncoeff_field_eq_finsum (a : V) (x : M) (y : N) (n : ℤ) (r : K) :
    I.mode r (((B.field a)[[n]]) x) y =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[n - i]]) (I.mode (r + i) x y) -
          (n.negOnePow : ℤ) • I.mode (n + r - i) x (((C.field a)[[(i : ℤ)]]) y)) := by
  have h := I.jacobi a x y 0 n r
  rw [finsum_choose_zero_smul] at h
  simpa using h

/-- The bracket of `L(-1)` with a mode: `L(-1) (x₍ᵣ₎ y) = x₍ᵣ₎ (L(-1) y) - r x₍ᵣ₋₁₎ y`. -/
theorem L_neg_one_mode (r : K) (x : M) (y : N) :
    D.L (-1) (I.mode r x y) = I.mode r x (C.L (-1) y) - r • I.mode (r - 1) x y := by
  have h := I.ncoeff_field_mode_sub_eq_finsum A.conformalVector x y 0 r
  rw [finsum_choose_zero_smul] at h
  have hx := I.mode_L_neg_one r x y
  simp only [L_def, neg_add_cancel] at hx ⊢
  simp only [Int.cast_zero, zero_add, Nat.cast_zero, sub_zero, hx] at h
  rw [sub_eq_iff_eq_add.mp h, neg_smul]
  abel

/-- The bracket of `L(0)` with a mode:
`L(0) (x₍ᵣ₎ y) = (L(0) x)₍ᵣ₎ y + x₍ᵣ₎ (L(0) y) - (r + 1) x₍ᵣ₎ y`. -/
theorem L_zero_mode (r : K) (x : M) (y : N) :
    D.L 0 (I.mode r x y) =
      I.mode r (B.L 0 x) y + I.mode r x (C.L 0 y) - (r + 1) • I.mode r x y := by
  have h := I.ncoeff_field_mode_sub_eq_finsum A.conformalVector x y 1 r
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 2) (fun i hi ↦ by
    simp [TauCeti.Ring.choose_one_of_two_le ℤ hi])] at h
  have hx := I.mode_L_neg_one (1 + r) x y
  simp only [L_def, neg_add_cancel, zero_add, add_sub_cancel_left] at hx ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
    Ring.choose_one_right, one_smul, zero_add, Int.cast_one, Nat.cast_zero, Nat.cast_one,
    sub_zero, add_sub_cancel_left, hx] at h
  rw [sub_eq_iff_eq_add.mp h, neg_smul, add_comm 1 r]
  abel

/-- Modes are homogeneous: if `x` has weight `α` and `y` has weight `β`, then `x₍ᵣ₎ y` has weight
`α + β - r - 1`. -/
theorem mode_mem_weightSpace {α β : K} {x : M} {y : N} (hx : x ∈ B.weightSpace α)
    (hy : y ∈ C.weightSpace β) (r : K) : I.mode r x y ∈ D.weightSpace (α + β - r - 1) := by
  rw [mem_weightSpace_iff] at hx hy ⊢
  rw [L_zero_mode, hx, hy]
  simp only [map_smul, LinearMap.smul_apply]
  module

/-! ### The vacuum coefficient of an adjoint-input intertwining operator -/

section Vacuum

variable [HasUniqueDiv V]
variable (Y : IntertwiningOperator A.adjointWeakModule C D)

/-- For an adjoint-input intertwining operator, every mode of the vacuum with index other than −1
vanishes. -/
@[simp]
theorem mode_vacuum_eq_zero_of_ne {r : K} (hr : r ≠ -1) : Y.mode r A.vacuum = 0 := by
  ext y
  have h := Y.mode_L_neg_one (r + 1) A.vacuum y
  simp only [A.L_adjointWeakModule, A.L_neg_one_eq_translation, A.translation_vacuum,
    map_zero, LinearMap.zero_apply, add_sub_cancel_right] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (neg_ne_zero.mpr (fun e ↦ hr (eq_neg_of_add_eq_zero_left e)))

/-- The vacuum coefficient at index −1 of an adjoint-input intertwining operator is a
weak-module morphism. -/
def vacuumModeHom : Hom C D where
  toLinearMap := Y.mode (-1) A.vacuum
  map_ncoeff_field_apply' a m y := by
    have h := Y.ncoeff_field_mode_sub_eq_finsum a A.vacuum y m (-1)
    have hz (i : ℕ) :
        ((A.adjointWeakModule.field a)[[(i : ℤ)]]) A.vacuum = 0 := by
      rw [FormalVertexAxioms.adjointWeakModule_field]
      exact A.ncoeff_field_apply_vacuum_of_nonneg a i (Int.natCast_nonneg i)
    simp only [hz, map_zero, LinearMap.zero_apply, smul_zero, finsum_zero] at h
    exact (sub_eq_zero.mp h).symm

/-- The vacuum-mode morphism evaluates the −1 coefficient on the vacuum. -/
@[simp]
theorem vacuumModeHom_apply (y : N) : Y.vacuumModeHom y = Y.mode (-1) A.vacuum y := (rfl)

/-- The underlying linear map of the vacuum-mode morphism is the −1 mode at the vacuum. -/
@[simp]
theorem toLinearMap_vacuumModeHom : Y.vacuumModeHom.toLinearMap = Y.mode (-1) A.vacuum := (rfl)

/-- An adjoint-input intertwining operator is determined by its vacuum-mode morphism. -/
theorem vacuumModeHom_injective :
    Function.Injective
      (vacuumModeHom : IntertwiningOperator A.adjointWeakModule C D → Hom C D) := by
  intro Y Z h
  apply sub_eq_zero.mp
  have hv (r : K) (y : N) : (Y - Z).mode r A.vacuum y = 0 := by
    by_cases hr : r = -1
    · subst r
      simpa only [mode_sub, Pi.sub_apply, LinearMap.sub_apply, vacuumModeHom_apply] using
        sub_eq_zero.mpr (congrArg (fun f : Hom C D ↦ f y) h)
    · rw [(Y - Z).mode_vacuum_eq_zero_of_ne hr, LinearMap.zero_apply]
  apply mode_injective
  funext r
  refine LinearMap.ext fun a ↦ LinearMap.ext fun y ↦ ?_
  have hj := (Y - Z).mode_ncoeff_field_eq_finsum a A.vacuum y (-1) r
  simpa only [hv, map_zero, smul_zero, sub_zero, finsum_zero,
    FormalVertexAxioms.adjointWeakModule_field, A.ncoeff_neg_one_field_apply_vacuum,
    mode_zero, Pi.zero_apply, LinearMap.zero_apply] using hj

end Vacuum

end IntertwiningOperator

end TauCeti.FormalVertexAxioms.WeakModule
