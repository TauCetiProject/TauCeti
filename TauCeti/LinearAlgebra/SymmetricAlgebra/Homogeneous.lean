/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Algebra.Operations
public import TauCeti.Algebra.WordFiltration.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Homogeneous submodules of a symmetric algebra

For a module `M` over a commutative semiring `R`, this file defines the degree-`n` piece of
`SymmetricAlgebra R M` to be the `n`-th power of the range of the canonical generator map,
identifies it with the span of the products of exactly `n` generators, and records that degrees add
under multiplication and that scaling linear evaluation scales degree-`n` values by the `n`-th
power. The pieces span the whole symmetric algebra, but no internal direct-sum
decomposition is proven here. A derivation of the symmetric algebra that sends every generator to
degree one preserves every homogeneous submodule.

## Main definitions and results

* `TauCeti.SymmetricAlgebra.homogeneousSubmodule`: the degree-`n` homogeneous submodule.
* `TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span`: it is spanned by the products of
  exactly `n` generators.
* `TauCeti.SymmetricAlgebra.iSup_homogeneousSubmodule_eq_top`: the homogeneous pieces span the
  whole symmetric algebra.
* `TauCeti.SymmetricAlgebra.homogeneousSubmodule_add`: the degree-`m + n` piece is the product of
  the degree-`m` and degree-`n` pieces.
* `TauCeti.SymmetricAlgebra.instGradedMonoid`: the homogeneous submodules form a graded monoid.
* `TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv`,
  `TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv`: the homogeneous pieces of degree zero
  and one are the scalars and the module itself.
* `AlgHom.apply_eq_pow_mul_of_forall_ι_eq`: rescaling generator values in the target
  algebra rescales homogeneous values by the corresponding power.
* `LinearMap.apply_eq_mul_of_mem_homogeneousSubmodule`: generalized Euler identity for a linear
  map satisfying the Leibniz rule relative to an algebra homomorphism.
* `TauCeti.SymmetricAlgebra.derivation_mem_homogeneousSubmodule`: a derivation sending generators
  to degree one preserves every homogeneous submodule.
* `SymmetricAlgebra.exists_mem_homogeneousSubmodule_lift_eq_pow_mul`: a homogeneous companion
  of an element of the symmetric algebra, whose values in a fixed semifield are those of the
  element at a generator-normalized point, scaled by a power of the generator's value.

These pieces are the domains of the degreewise PBW comparison maps in
`TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Homogeneous`.
-/

public section

namespace TauCeti.SymmetricAlgebra

universe u v

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The degree-`n` homogeneous part of `SymmetricAlgebra R M`: the `n`-th power of the range of
the canonical generator map. -/
abbrev homogeneousSubmodule (n : ℕ) : Submodule R (SymmetricAlgebra R M) :=
  LinearMap.range (SymmetricAlgebra.ι R M) ^ n

/-- A symmetric-algebra generator is homogeneous of degree one. -/
theorem ι_mem_homogeneousSubmodule (x : M) :
    SymmetricAlgebra.ι R M x ∈ homogeneousSubmodule R M 1 := by
  simpa only [pow_one] using LinearMap.mem_range_self (SymmetricAlgebra.ι R M) x

/-- A symmetric-algebra generator is homogeneous of degree `1 • 1`, the degree in which
`HomogeneousLocalization.Away.mk` takes numerators over a degree-one denominator. -/
theorem ι_mem_homogeneousSubmodule_one_smul (x : M) :
    SymmetricAlgebra.ι R M x ∈ homogeneousSubmodule R M (1 • 1) := by
  simp

variable {R M} in
/-- Algebra maps whose values on generators differ by a scalar in the target algebra
have degree-`n` values differing by its `n`th power. -/
theorem _root_.AlgHom.apply_eq_pow_mul_of_forall_ι_eq {A : Type*}
    [CommSemiring A] [Algebra R A] (f g : SymmetricAlgebra R M →ₐ[R] A)
    (c : A) (h : ∀ m, g (SymmetricAlgebra.ι R M m) = c * f (SymmetricAlgebra.ι R M m))
    {n : ℕ} {s : SymmetricAlgebra R M} (hs : s ∈ homogeneousSubmodule R M n) :
    g s = c ^ n * f s := by
  induction hs using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y _ _ _ ihx ihy => simp [ihx, ihy, mul_add]
  | mem_mul m hm _ _ _ ih =>
    obtain ⟨y, rfl⟩ := hm
    simp only [map_mul, h, ih, pow_succ]
    ring

variable {R M} in
/-- **Generalized Euler identity on homogeneous elements.** If `φ : SymmetricAlgebra R M →ₐ[R] A`
is an algebra homomorphism into a commutative semiring and `D : SymmetricAlgebra R M →ₗ[R] A` is
a linear map annihilating `1` and satisfying the `φ`-Leibniz rule
`D (a * b) = φ a * D b + φ b * D a` and `D (ι R M x) = c * φ (ι R M x)` on generators, then
`D p = n * c * φ p` for every homogeneous element `p` of degree `n`. -/
theorem _root_.LinearMap.apply_eq_mul_of_mem_homogeneousSubmodule {A : Type*}
    [CommSemiring A] [Algebra R A] (D : SymmetricAlgebra R M →ₗ[R] A)
    (φ : SymmetricAlgebra R M →ₐ[R] A) (hD_one : D 1 = 0)
    (hD_mul : ∀ a b, D (a * b) = φ a * D b + φ b * D a)
    {c : A} (hD_ι : ∀ x, D (SymmetricAlgebra.ι R M x) = c * φ (SymmetricAlgebra.ι R M x))
    {n : ℕ} {p : SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M n) :
    D p = n * c * φ p := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hD_one, smul_zero, Nat.cast_zero, zero_mul,
      zero_mul]
  | add x y _ _ _ ihx ihy => simp [ihx, ihy, mul_add]
  | mem_mul m hm i x _ ih =>
    obtain ⟨y, rfl⟩ := hm
    simp only [hD_mul, hD_ι, map_mul, ih, Nat.cast_succ]
    ring

/-- Scaling a linear evaluation by `r` scales the value of a homogeneous polynomial of
degree `n` by `rⁿ`. -/
theorem lift_smul_of_mem_homogeneousSubmodule {A : Type*} [CommSemiring A] [Algebra R A]
    (f : M →ₗ[R] A) (r : R) {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M n) :
    SymmetricAlgebra.lift (r • f) p = r ^ n • SymmetricAlgebra.lift f p := by
  simpa only [Algebra.smul_def, map_pow] using
    AlgHom.apply_eq_pow_mul_of_forall_ι_eq (SymmetricAlgebra.lift f)
      (SymmetricAlgebra.lift (r • f)) (algebraMap R A r)
      (fun m ↦ by simp [Algebra.smul_def]) hp

/-- A product of `n` symmetric-algebra generators is homogeneous of degree `n`. -/
theorem prod_map_ι_mem_homogeneousSubmodule (l : List M) :
    (l.map (SymmetricAlgebra.ι R M)).prod ∈ homogeneousSubmodule R M l.length :=
  TauCeti.Algebra.prod_map_mem_range_pow _ l

/-- Products of exactly `n` elements from a spanning family span the degree-`n` homogeneous
submodule. -/
theorem homogeneousSubmodule_eq_span_of_span {ι : Type*} (e : ι → M)
    (he : Submodule.span R (Set.range e) = ⊤) (n : ℕ) :
    homogeneousSubmodule R M n =
      Submodule.span R {p | ∃ l : List ι, l.length = n ∧
        (l.map fun i ↦ SymmetricAlgebra.ι R M (e i)).prod = p} :=
  (TauCeti.Algebra.span_prod_map_eq_range_pow_of_span _ e he n).symm

/-- The degree-`n` homogeneous submodule is spanned by the products of exactly `n` generators. -/
theorem homogeneousSubmodule_eq_span (n : ℕ) :
    homogeneousSubmodule R M n =
      Submodule.span R {p | ∃ l : List M, l.length = n ∧
        (l.map (SymmetricAlgebra.ι R M)).prod = p} := by
  have hid : Submodule.span R (Set.range (id : M → M)) = ⊤ := by
    rw [Set.range_id, Submodule.span_univ]
  simpa only [id_eq] using homogeneousSubmodule_eq_span_of_span R M id hid n

/-- The homogeneous submodules span the whole symmetric algebra. This is the spanning half of an
internal grading; directness is not asserted here. -/
theorem iSup_homogeneousSubmodule_eq_top :
    (⨆ n, homogeneousSubmodule R M n) = ⊤ := by
  calc
    (⨆ n, homogeneousSubmodule R M n) =
        ⨆ k, TauCeti.Algebra.wordFiltration (SymmetricAlgebra.ι R M) k := by
      apply le_antisymm
      · exact iSup_le fun n ↦ le_iSup_of_le n
          (TauCeti.Algebra.range_pow_le_wordFiltration (SymmetricAlgebra.ι R M) n)
      · refine iSup_le fun k ↦ ?_
        rw [TauCeti.Algebra.wordFiltration_eq_iSup_pow]
        exact iSup_le fun i ↦ le_iSup (homogeneousSubmodule R M) i
    _ = (_root_.Algebra.adjoin R
        (Set.range (SymmetricAlgebra.ι R M))).toSubmodule :=
      TauCeti.Algebra.iSup_wordFiltration_eq_adjoin (SymmetricAlgebra.ι R M)
    _ = ⊤ := by rw [SymmetricAlgebra.adjoin_range_ι]; rfl

/-- The degree-zero homogeneous submodule of a symmetric algebra is the image of the scalars,
which embed injectively. -/
noncomputable def homogeneousSubmoduleZeroEquiv : homogeneousSubmodule R M 0 ≃ₗ[R] R :=
  LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule, pow_zero]) ≪≫ₗ
    Submodule.oneEquivOfInjective (SymmetricAlgebra.algebraMap_leftInverse M).injective

/-- The inverse of `homogeneousSubmoduleZeroEquiv` sends a scalar to its image in the symmetric
algebra. -/
@[simp]
theorem coe_homogeneousSubmoduleZeroEquiv_symm_apply (r : R) :
    ((homogeneousSubmoduleZeroEquiv R M).symm r : SymmetricAlgebra R M) =
      algebraMap R (SymmetricAlgebra R M) r :=
  Submodule.coe_oneEquivOfInjective_symm_apply _ r

/-- A degree-zero element of a symmetric algebra is the image of the scalar
`homogeneousSubmoduleZeroEquiv` assigns to it. -/
@[simp]
theorem algebraMap_homogeneousSubmoduleZeroEquiv_apply (x : homogeneousSubmodule R M 0) :
    algebraMap R (SymmetricAlgebra R M) (homogeneousSubmoduleZeroEquiv R M x) = x := by
  conv_rhs => rw [← (homogeneousSubmoduleZeroEquiv R M).symm_apply_apply x]
  exact (coe_homogeneousSubmoduleZeroEquiv_symm_apply R M _).symm

/-- The degree-one homogeneous submodule of a symmetric algebra is the image of the module, which
embeds injectively. -/
noncomputable def homogeneousSubmoduleOneEquiv : homogeneousSubmodule R M 1 ≃ₗ[R] M :=
  ((LinearEquiv.ofInjective (SymmetricAlgebra.ι R M) (SymmetricAlgebra.ι_injective R M)).trans
    (LinearEquiv.ofEq _ _ (pow_one _).symm)).symm

/-- The inverse of `homogeneousSubmoduleOneEquiv` sends an element of the module to its
generator. -/
@[simp]
theorem coe_homogeneousSubmoduleOneEquiv_symm_apply (m : M) :
    ((homogeneousSubmoduleOneEquiv R M).symm m : SymmetricAlgebra R M) =
      SymmetricAlgebra.ι R M m :=
  (rfl)

/-- A degree-one element of a symmetric algebra is the generator of the element of the module
`homogeneousSubmoduleOneEquiv` assigns to it. -/
@[simp]
theorem ι_homogeneousSubmoduleOneEquiv_apply (x : homogeneousSubmodule R M 1) :
    SymmetricAlgebra.ι R M (homogeneousSubmoduleOneEquiv R M x) = x := by
  conv_rhs => rw [← (homogeneousSubmoduleOneEquiv R M).symm_apply_apply x]
  exact (coe_homogeneousSubmoduleOneEquiv_symm_apply R M _).symm

/-- `homogeneousSubmoduleOneEquiv` sends the generator of an element of the module back to that
element. -/
@[simp]
theorem homogeneousSubmoduleOneEquiv_mk_ι (m : M)
    (h : SymmetricAlgebra.ι R M m ∈ homogeneousSubmodule R M 1) :
    homogeneousSubmoduleOneEquiv R M ⟨SymmetricAlgebra.ι R M m, h⟩ = m :=
  (homogeneousSubmoduleOneEquiv R M).eq_symm_apply.mp
    (Subtype.ext (coe_homogeneousSubmoduleOneEquiv_symm_apply R M m).symm)

/-- The homogeneous part of degree `m + n` is the product of those of degrees `m` and `n`. -/
theorem homogeneousSubmodule_add (m n : ℕ) :
    homogeneousSubmodule R M (m + n) = homogeneousSubmodule R M m * homogeneousSubmodule R M n :=
  pow_add _ m n

/-- The homogeneous submodules form a graded monoid: the unit is homogeneous of degree zero, and
multiplication adds degrees. -/
instance instGradedMonoid : SetLike.GradedMonoid (homogeneousSubmodule R M) :=
  Submodule.nat_power_gradedMonoid (LinearMap.range (SymmetricAlgebra.ι R M))

/-- A derivation of the symmetric algebra sending every generator into degree one preserves every
homogeneous submodule. -/
theorem derivation_mem_homogeneousSubmodule
    (D : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M))
    (hD : ∀ x, D (SymmetricAlgebra.ι R M x) ∈ homogeneousSubmodule R M 1) {n : ℕ}
    {p : SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M n) :
    D p ∈ homogeneousSubmodule R M n := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
      obtain ⟨y, rfl⟩ := hm
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Submodule.add_mem _ ?_ (SetLike.mul_mem_graded hx (hD y))
      rw [Nat.succ_eq_add_one, Nat.add_comm]
      exact SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule R M y) ih

end TauCeti.SymmetricAlgebra

namespace SymmetricAlgebra

open TauCeti.SymmetricAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Homogenization at a generator, as an evaluation identity.** Fix a semifield `K` that is an
`R`-algebra and `t : M`. Every element `x` of `Sym M` has a homogeneous companion `y` of some
degree `d` such that, for every linear map `w : M → K` with `w t ≠ 0`, the value of `y` at `w` is
`w(t)ᵈ` times the value of `x` at `w / w(t)`. The theorem only asserts this identity of values in
`K`; it does not claim that `y` is a homogenization of `x` in the polynomial sense. -/
theorem exists_mem_homogeneousSubmodule_lift_eq_pow_mul {K : Type*} [Semifield K] [Algebra R K]
    (t : M) (x : SymmetricAlgebra R M) :
    ∃ d : ℕ, ∃ y ∈ homogeneousSubmodule R M d, ∀ w : M →ₗ[R] K, w t ≠ 0 →
      SymmetricAlgebra.lift w y = w t ^ d * SymmetricAlgebra.lift ((w t)⁻¹ • w) x := by
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, algebraMap R _ r, ?_, fun w _ ↦ by simp⟩
    rw [homogeneousSubmodule, pow_zero]
    exact Submodule.algebraMap_mem r
  | ι s =>
    refine ⟨1, _, ι_mem_homogeneousSubmodule R M s, fun w hw ↦ ?_⟩
    simp [mul_inv_cancel_left₀ hw]
  | mul a b iha ihb =>
    obtain ⟨d, y, hy, hyw⟩ := iha
    obtain ⟨e, z, hz, hzw⟩ := ihb
    refine ⟨d + e, y * z, SetLike.mul_mem_graded hy hz, fun w hw ↦ ?_⟩
    rw [map_mul, hyw w hw, hzw w hw, map_mul]
    ring
  | add a b iha ihb =>
    obtain ⟨d, y, hy, hyw⟩ := iha
    obtain ⟨e, z, hz, hzw⟩ := ihb
    -- raise both companions to the common degree `d + e` with powers of `t`
    have ht := ι_mem_homogeneousSubmodule R M t
    refine ⟨d + e, y * SymmetricAlgebra.ι R M t ^ e + z * SymmetricAlgebra.ι R M t ^ d,
      add_mem (by simpa using SetLike.mul_mem_graded hy (SetLike.pow_mem_graded e ht))
        (by simpa [add_comm] using SetLike.mul_mem_graded hz (SetLike.pow_mem_graded d ht)),
      fun w hw ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, SymmetricAlgebra.lift_ι_apply, hyw w hw, hzw w hw]
    ring

end SymmetricAlgebra
