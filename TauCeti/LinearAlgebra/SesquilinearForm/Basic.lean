/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Symmetry, alternating properties, and diagonal vanishing of sesquilinear maps

Mathlib's `LinearMap.IsAlt.neg` says that an alternating sesquilinear map `ω` is skew-symmetric:
`-ω x y = ω y x`. Conversely, skew symmetry at `y = x` gives `ω x x + ω x x = 0`, so a
skew-symmetric map is alternating as soon as doubling is injective on its values. Nothing else is
asked of the scalars or of the values, so this holds over commutative semirings and for values in
any module that is an additive group. It is a module-valued, semiring form of the reverse
direction of `LinearMap.isAlt_iff_eq_neg_flip`, which is stated for scalar-valued forms over a
`CharZero` integral domain. Without a condition on doubling, a map with `ω x y + ω y x = 0` for all
`x` and `y` is alternating as soon as `ω x x = 0` for the `x` in a spanning set. An alternating map
is determined by its values on the pairs `(b i, b j)` with `i < j` of vectors of an ordered basis,
and it vanishes on a cyclic module, so a nonzero cyclic module carries no alternating map with
zero left radical.

For a star-sesquilinear form `a : V →ₗ⋆[R] V →ₗ[R] R` over a commutative star semiring, Mathlib's
`LinearMap.IsSymm` (`∀ u v, starRingEnd R (a u v) = a v u`) is equivalent to the Hermitian
identity `∀ u v, a u v = star (a v u)` (`LinearMap.isSymm_iff_eq_star`). Multiplying a Hermitian
form by a trace-zero scalar `i` (`star i = -i`) makes it skew-Hermitian.

A sesquilinear form `B` with `B x x = 0` for every `x` is skew-symmetric. If moreover the
involution `σ` moves some `z` with `z - σ z` cancellable, then `B` is zero: the skew symmetry for
`x` and `z • y` gives `(z - σ z) B x y = 0`. This needs no hypothesis on `2`, so in characteristic
two it replaces polarization.

A nonzero `σ`-Hermitian form over a commutative semiring without zero divisors forces `σ` to be
involutive: `σ (σ (B x y)) = B x y` for all `x` and `y`, and scaling `y` by `a` cancels a nonzero
value `B x y`.

Symmetry, nonnegativity and positive semidefiniteness pass to the pullback
`(x, y) ↦ B (f x) (f y)` of a sesquilinear form along any linear map `f`. For the inclusion of a
submodule this is the restriction of the form, and for the inverse of a linear equivalence it is
the form written in new coordinates. A pullback `(x, y) ↦ B (f x) (g y)` along two linear maps is
zero once it vanishes on spanning sets of their domains.

## Main results

* `LinearMap.isSymm_iff_eq_star`: `a.IsSymm` holds if and only if `∀ u v, a u v = star (a v u)`.
* `LinearMap.IsSymm.smul_apply_eq_neg_star`: a Hermitian form times a trace-zero scalar is
  skew-Hermitian.
* `LinearMap.IsAlt.of_neg_eq_flip`: a skew-symmetric sesquilinear map is alternating when doubling
  is injective on its values.
* `LinearMap.IsAlt.of_add_eq_zero_of_span_eq_top`: a sesquilinear map with `ω x y + ω y x = 0` for
  all `x` and `y` is alternating when `ω x x = 0` for the `x` in a spanning set.
* `LinearMap.IsAlt.ext_basis`: two alternating sesquilinear maps are equal when they agree on the
  pairs `(b i, b j)` with `i < j` of vectors of a basis.
* `LinearMap.IsAlt.eq_zero_of_span_singleton_eq_top`: an alternating sesquilinear map on a cyclic
  module is zero.
* `LinearMap.IsAlt.subsingleton_of_span_singleton_eq_top`: a cyclic module carrying an alternating
  map with zero left radical is trivial.
* `LinearMap.IsSymm.involutive_of_ne_zero`: a nonzero `σ`-Hermitian form forces `σ` to be
  involutive.
* `LinearMap.eq_zero_of_forall_apply_self_eq_zero`: over a commutative ring with an involution
  moving some `z` with `z - σ z` cancellable, a sesquilinear form vanishing on the diagonal is
  zero.
* `LinearMap.bijective_flip_iff_of_apply_swap`: a module-valued star-sesquilinear pairing with
  `b y x = ι (b x y)`, for a star-semilinear automorphism `ι` of the values, is perfect in one
  argument if and only if it is perfect in the other.
* `LinearMap.IsSymm.comp_compl₂`, `LinearMap.IsNonneg.comp_compl₂`,
  `LinearMap.IsPosSemidef.comp_compl₂`: the pullback `(x, y) ↦ B (f x) (f y)` along a linear map
  `f` keeps symmetry, nonnegativity and positive semidefiniteness.
* `LinearMap.apply_eq_zero_of_span_eq_top`: a sesquilinear map vanishes on the pairs
  `(f x, g y)` once it vanishes on those with `x` and `y` in spanning sets.
* `TauCeti.scalarSesqForm R a`: the sesquilinear form `(x, y) ↦ star x * a * y` on `R`, for any
  `a` in a commutative star semiring.
-/

public section

namespace LinearMap

/-- A sesquilinear form `a : V →ₗ⋆[R] V →ₗ[R] R` is symmetric in Mathlib's `LinearMap.IsSymm`
sense precisely when `a u v = star (a v u)` for all `u` and `v`. -/
theorem isSymm_iff_eq_star {R V : Type*} [CommSemiring R] [StarRing R] [AddCommMonoid V]
    [Module R V] {a : V →ₗ⋆[R] V →ₗ[R] R} :
    a.IsSymm ↔ ∀ u v, a u v = star (a v u) := by
  rw [isSymm_def]
  refine forall₂_congr fun u v ↦ ?_
  rw [starRingEnd_apply, star_eq_iff_star_eq, eq_comm]

/-- **A Hermitian form twisted by a trace-zero scalar is skew-Hermitian**: if `a` is Hermitian and
`star i = -i`, then `(i • a) v u = -star ((i • a) u v)`. -/
theorem IsSymm.smul_apply_eq_neg_star {R V : Type*} [CommRing R] [StarRing R] [AddCommMonoid V]
    [Module R V] {a : V →ₗ⋆[R] V →ₗ[R] R} (ha : a.IsSymm) {i : R} (hi : star i = -i) (u v : V) :
    (i • a) v u = -star ((i • a) u v) := by
  simp only [LinearMap.smul_apply, smul_eq_mul, star_mul, hi, ← ha.eq u v, starRingEnd_apply]
  ring

namespace IsAlt

/-- A skew-symmetric sesquilinear map is alternating when doubling is injective on its values.
This is the converse of `LinearMap.IsAlt.neg`, and a module-valued, semiring form of the reverse
direction of `LinearMap.isAlt_iff_eq_neg_flip`. -/
theorem of_neg_eq_flip {R R₁ M N : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M]
    [Module R₁ M] [AddCommGroup N] [Module R N] {I₁ I₂ : R₁ →+* R}
    {ω : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (h2 : IsSMulRegular N (2 : ℕ))
    (h : ∀ x y, -ω x y = ω y x) : ω.IsAlt := fun x ↦ by
  apply h2
  simpa only [two_nsmul, smul_zero, h x x] using neg_add_cancel (ω x x)

/-- A sesquilinear map `ω` with `ω x y + ω y x = 0` for all `x` and `y` is alternating when
`ω x x = 0` for all `x` in a set that spans the module. Doubling need not be injective on the
values, as it must be for `LinearMap.IsAlt.of_neg_eq_flip`. -/
theorem of_add_eq_zero_of_span_eq_top {R R₁ M N : Type*} [CommSemiring R] [CommSemiring R₁]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R N] {I₁ I₂ : R₁ →+* R}
    {ω : M →ₛₗ[I₁] M →ₛₗ[I₂] N} {s : Set M} (hs : Submodule.span R₁ s = ⊤)
    (h : ∀ x y, ω x y + ω y x = 0) (h0 : ∀ x ∈ s, ω x x = 0) : ω.IsAlt := fun x ↦ by
  induction hs ▸ Submodule.mem_top (x := x) using Submodule.span_induction with
  | mem x hx => exact h0 x hx
  | zero => rw [map_zero]
  | add x y _ _ hx hy => simp [hx, hy, h]
  | smul c x _ hx => simp [hx]

/-- **Extensionality for alternating maps on a basis**: two alternating sesquilinear maps are equal
when they agree on the pairs `(b i, b j)` with `i < j`, for a basis `b` indexed by a linearly
ordered type. -/
theorem ext_basis {R R₁ M N ι : Type*} [CommSemiring R] [CommSemiring R₁] [AddCommMonoid M]
    [Module R₁ M] [AddCommMonoid N] [Module R N] {I₁ I₂ : R₁ →+* R} [LinearOrder ι]
    {B B' : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (hB : B.IsAlt) (hB' : B'.IsAlt) (b : Module.Basis ι R₁ M)
    (h : ∀ i j, i < j → B (b i) (b j) = B' (b i) (b j)) : B = B' := by
  have hswap {C : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (hC : C.IsAlt) (x y : M) : C x y + C y x = 0 := by
    simpa [hC x, hC y, add_comm] using hC (x + y)
  refine LinearMap.ext_basis b b fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij
  · rw [hB, hB']
  · exact left_neg_eq_right_neg (hswap hB _ _) (h j i hij ▸ hswap hB' _ _)

/-- **An alternating map on a cyclic module vanishes**: if `g` spans `M`, then
`B (r • g) (s • g)` is a multiple of `B g g = 0`. -/
theorem eq_zero_of_span_singleton_eq_top {R R₁ M N : Type*} [CommSemiring R] [CommSemiring R₁]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R N] {I₁ I₂ : R₁ →+* R}
    {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (hB : B.IsAlt) {g : M} (hg : R₁ ∙ g = ⊤) : B = 0 :=
  ext_on hg fun x hx ↦ ext_on hg fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, hB.self_eq_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]

/-- **A cyclic module with a nondegenerate alternating map is zero**: if `g` spans `M` and the
alternating map `B` has zero left radical, then `M` is trivial, since `B` vanishes
(`LinearMap.IsAlt.eq_zero_of_span_singleton_eq_top`). -/
theorem subsingleton_of_span_singleton_eq_top {R R₁ M N : Type*} [CommSemiring R]
    [CommSemiring R₁] [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R N]
    {I₁ I₂ : R₁ →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N} (hB : B.IsAlt) (hsep : B.SeparatingLeft)
    {g : M} (hg : R₁ ∙ g = ⊤) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun x ↦ hsep x fun y ↦ ?_
  rw [hB.eq_zero_of_span_singleton_eq_top hg, LinearMap.zero_apply, LinearMap.zero_apply]

end IsAlt

/-- **A nonzero Hermitian form forces an involution**: if `B` is `σ`-Hermitian and nonzero over a
commutative semiring without zero divisors, then `σ` is involutive. Indeed `σ (σ (B x y)) = B x y`
for all `x` and `y`, and for `B u v ≠ 0` the case `y = a • v` gives `σ (σ a) * B u v = a * B u v`.
-/
theorem IsSymm.involutive_of_ne_zero {R M : Type*} [CommSemiring R] [IsCancelMulZero R]
    [AddCommMonoid M] [Module R M] {σ : R →+* R} {B : M →ₛₗ[σ] M →ₗ[R] R} (hB : B.IsSymm)
    (h0 : B ≠ 0) : Function.Involutive σ := by
  obtain ⟨u, v, huv⟩ : ∃ u v, B u v ≠ 0 := by
    by_contra! h
    exact h0 (ext₂ h)
  have h2 (y z : M) : σ (σ (B y z)) = B y z := by rw [hB.eq, hB.eq]
  intro a
  have h := h2 u (a • v)
  rw [map_smul, smul_eq_mul, map_mul, map_mul, h2] at h
  exact mul_right_cancel₀ huv h

/-- **A sesquilinear form vanishing on the diagonal is zero** when the involution moves some `z`
with `z - σ z` cancellable. Indeed `B y x = -B x y` by `LinearMap.IsAlt.neg`, and the
same identity for `z • y` gives `(z - σ z) B x y = 0`. This needs no hypothesis on `2`. -/
theorem eq_zero_of_forall_apply_self_eq_zero {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {σ : K →+* K} {B : V →ₛₗ[σ] V →ₗ[K] K} {z : K}
    (hz : z - σ z ∈ nonZeroDivisors K) (hB : ∀ x, B x x = 0) : B = 0 := by
  -- `B.IsAlt` is by definition `∀ x, B x x = 0`, so `hB` is that hypothesis.
  have hswap (x y : V) : B y x = -B x y := ((show B.IsAlt from hB).neg x y).symm
  ext x y
  have h := hswap x (z • y)
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hswap x y, RingHom.id_apply] at h
  have h' : (z - σ z) * B x y = 0 := by linear_combination h
  simpa using (mul_right_mem_nonZeroDivisors_eq_zero_iff hz).1 (by rwa [mul_comm] at h')

/-- Let `ι` be a star-semilinear automorphism of `ω` and `b` a pairing with values in `ω`, linear in
the first argument and star-semilinear in the second, such that `b y x = ι (b x y)`. Every linear
map to `ω` is `b · y` for a unique `y` if and only if every star-semilinear map to `ω` is `b x` for
a unique `x`. -/
theorem bijective_flip_iff_of_apply_swap {R M ω : Type*} [CommSemiring R] [StarRing R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid ω] [Module R ω]
    (ι : ω ≃ₗ⋆[R] ω) {b : M →ₗ[R] M →ₗ⋆[R] ω} (hb : ∀ x y, b y x = ι (b x y)) :
    Function.Bijective b.flip ↔ Function.Bijective b := by
  let e : (M →ₗ⋆[R] ω) ≃ (M →ₗ[R] ω) :=
    { toFun f := ι.toLinearMap.comp f
      invFun f := ι.symm.toLinearMap.comp f
      left_inv f := LinearMap.ext fun x ↦ ι.symm_apply_apply (f x)
      right_inv f := LinearMap.ext fun x ↦ ι.apply_symm_apply (f x) }
  have h : (b.flip : M → M →ₗ[R] ω) = e ∘ b := funext fun x ↦ LinearMap.ext fun y ↦ hb x y
  rw [h, e.bijective.of_comp_iff']

/-! ### Pullback along a linear map -/

section Pullback

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The pullback `(x, y) ↦ B (f x) (f y)` of a symmetric sesquilinear form along a linear map is
symmetric. -/
theorem IsSymm.comp_compl₂ {I : R →+* R} {B : M →ₛₗ[I] M →ₗ[R] R} (hB : B.IsSymm)
    (f : N →ₗ[R] M) : ((B.comp f).compl₂ f).IsSymm :=
  ⟨fun x y ↦ hB.eq (f x) (f y)⟩

/-- The pullback `(x, y) ↦ B (f x) (f y)` of a nonnegative sesquilinear form along a linear map is
nonnegative. -/
theorem IsNonneg.comp_compl₂ [LE R] {I₁ I₂ : R →+* R} {B : M →ₛₗ[I₁] M →ₛₗ[I₂] R}
    (hB : B.IsNonneg) (f : N →ₗ[R] M) : ((B.comp f).compl₂ f).IsNonneg :=
  ⟨fun x ↦ hB.nonneg (f x)⟩

/-- The pullback `(x, y) ↦ B (f x) (f y)` of a positive semidefinite sesquilinear form along a
linear map is positive semidefinite. -/
theorem IsPosSemidef.comp_compl₂ [LE R] {I : R →+* R} {B : M →ₛₗ[I] M →ₗ[R] R}
    (hB : B.IsPosSemidef) (f : N →ₗ[R] M) : ((B.comp f).compl₂ f).IsPosSemidef :=
  ⟨hB.isSymm.comp_compl₂ f, hB.isNonneg.comp_compl₂ f⟩

/-- A sesquilinear map vanishes on all pairs `(f x, g y)` once it vanishes on the pairs with `x`
and `y` in spanning sets. -/
theorem apply_eq_zero_of_span_eq_top {P V₁ V₂ : Type*} [AddCommMonoid P] [Module R P]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂] {I : R →+* R}
    (B : M →ₛₗ[I] N →ₗ[R] P) (f : V₁ →ₗ[R] M) (g : V₂ →ₗ[R] N) {S₁ : Set V₁} {S₂ : Set V₂}
    (hS₁ : Submodule.span R S₁ = ⊤) (hS₂ : Submodule.span R S₂ = ⊤)
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, B (f x) (g y) = 0) (x : V₁) (y : V₂) : B (f x) (g y) = 0 := by
  have : (B.comp f).compl₂ g = 0 :=
    ext_on hS₁ fun x hx ↦ ext_on hS₂ fun y hy ↦ h x hx y hy
  exact congr_fun₂ this x y

end Pullback

end LinearMap

namespace TauCeti

section ScalarSesqForm

variable (R : Type*) [CommSemiring R] [StarRing R]

/-- The sesquilinear form `(x, y) ↦ star x * a * y` on the ring `R`. -/
def scalarSesqForm (a : R) : R →ₛₗ[starRingEnd R] R →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R) (fun x y => star x * a * y)
    (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp only [smul_eq_mul, star_mul', starRingEnd_apply]; ring)
    (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp only [smul_eq_mul, RingHom.id_apply]; ring)

@[simp]
theorem scalarSesqForm_apply (a x y : R) : scalarSesqForm R a x y = star x * a * y :=
  (rfl)

end ScalarSesqForm

end TauCeti
