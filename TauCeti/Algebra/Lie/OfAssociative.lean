/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Eigenspace.IntCast
import TauCeti.LinearAlgebra.Transvection

/-!
# The left-regular representation of a Lie map into an associative algebra

Let `q : L →ₗ⁅R⁆ A` be a Lie algebra map from `L` into an associative `R`-algebra `A`, the latter
bracketed by its ring commutator. Left multiplication by the image of `q` makes `A` itself a
representation of `L`:

`x • a = q x * a`.

This is the *left-regular* action along `q`, and it is a different `L`-module from the inner
derivation action `x • a = ⁅q x, a⁆` that `LieAlgebra.ad` supplies; the two differ by right
multiplication (`LieHom.ad_apply_eq_leftRegularRep_sub_mulRight`), and only the left-regular one
has the left ideals of `A` among its submodules. Kostant's isotypy theorem is a statement about
the left-regular action of a semisimple Lie algebra on the Clifford algebra of its Killing form,
so this file supplies the general construction that specialization needs.

Because the module structure it defines competes with the self-module structure of `A` as a Lie
ring, the action is packaged as a homomorphism `L →ₗ⁅R⁆ Module.End R A` rather than as an
instance: a consumer installs the associated `LieRingModule` where it wants it, with
`LieRingModule.compLieHom`.

Since `ad x = mulLeft x - mulRight x`, a composite of two adjoint operators of `A` is a
combination of products of left and right multiplications (`LieAlgebra.ad_comp_ad`). Traces of
such products are often computable, which is how the Killing form of the commutator Lie algebra
of an associative algebra, such as `gl n`, is evaluated.

If `x * x = c • 1` is a scalar, then `ad x` satisfies the cubic `(ad x)³ = 4 c • ad x`
(`LieAlgebra.ad_pow_three_eq_smul_ad`), also inside any Lie subalgebra containing `x`
(`LieSubalgebra.ad_pow_three_eq_smul_ad`).

## Main definitions

* `LieHom.leftRegularRep`: the left-regular representation `L →ₗ⁅R⁆ Module.End R A` along `q`.

## Main results

* `LieHom.leftRegularRep_apply`: it acts by left multiplication.
* `LieHom.leftRegularRep_eq_zero_iff`: an element acts by zero exactly when its image is zero.
* `LieHom.leftRegularRep_injective_iff`: it is faithful exactly when `q` is injective, because
  left multiplication determines the multiplier.
* `LieHom.leftRegularRep_comp_mulRight`: right multiplications are intertwiners of the
  left-regular representation; this is the commutant that makes the isotypy arguments run.
* `LieHom.leftRegularRep_mem_of_mem`: every left ideal of `A` is invariant.
* `LieHom.ad_apply_eq_leftRegularRep_sub_mulRight`: the inner derivation action is the difference
  of the left-regular action and right multiplication.
* `LieAlgebra.ker_ad_eq_centralizer`: the kernel of `ad x` is the centralizer of `x`.
* `LieAlgebra.ad_comp_ad`: `ad x ∘ ad y` expanded into left and right multiplications.
* `LieAlgebra.mul_mem_eigenspace_ad_add`, `LieAlgebra.eigenspace_ad_mul_le`: `ad a` is a
  derivation of the product, so the eigenvalues of `ad a` add on products.
* `AlgHom.apply_eq_self_of_lie_eq_zero`: if `A` has no additive torsion, an endomorphism whose
  values on generators commute with `a`, and which is the identity on them modulo negative
  eigenvalues of `ad a`, fixes the elements commuting with `a`.
* `LieAlgebra.ad_pow_three_eq_smul_ad`: `(ad x)³ = 4 c • ad x` when `x * x = c • 1`.
* `LieSubalgebra.ad_pow_three_eq_smul_ad`: the same cubic for `ad x` on a Lie subalgebra.
* `LieSubalgebra.commute_coe_iff`: two elements of a Lie subalgebra of `A` commute in `A` exactly
  when their bracket vanishes.
* `Module.End.commutator_apply`: the bracket of two endomorphisms, applied to a vector.
* `LinearMap.lie_mulLeft_apply`, `LinearMap.lie_mulLeft_map_apply`: the commutator of an
  endomorphism with a left multiplication, and its compatibility with homomorphisms of algebras.
* `TauCeti.map_lie_eq_zero`: a ring homomorphism into a commutative ring kills commutators.

## References

This is the general construction behind Kostant's Clifford-algebra setting; see
`TauCeti/LinearAlgebra/CliffordAlgebra/Quadratic/Lie/LeftRegular.lean` for that specialization.

* B. Kostant, *Clifford algebra analogue of the Hopf--Koszul--Samelson theorem*, Adv. Math. 125
  (1997), 275--350.
-/

public section

universe u v w

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {L : Type v} {A : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A] [Algebra R A]

/-- **The left-regular representation along a Lie map into an associative algebra.** The Lie
algebra `L` acts on `A` by left multiplication by the image of `q`, which is a Lie action because
`q` turns the bracket of `L` into the ring commutator of `A`. -/
def leftRegularRep (q : L →ₗ⁅R⁆ A) : L →ₗ⁅R⁆ Module.End R A :=
  ((Algebra.lmul R A : A →ₐ[R] Module.End R A) : A →ₗ⁅R⁆ Module.End R A).comp q

/-- **The action formula.** `x` acts on `a` by left multiplication by `q x`. -/
@[simp, grind =]
theorem leftRegularRep_apply (q : L →ₗ⁅R⁆ A) (x : L) (a : A) :
    leftRegularRep q x a = q x * a :=
  (rfl)

/-- The endomorphism by which `x` acts is `LinearMap.mulLeft R (q x)`, which is how the
left-multiplication API of an associative algebra reaches the left-regular representation. -/
theorem leftRegularRep_eq_mulLeft (q : L →ₗ⁅R⁆ A) (x : L) :
    leftRegularRep q x = LinearMap.mulLeft R (q x) :=
  (rfl)

/-- An element acts nilpotently in its left-regular representation exactly when its image
in the associative target is nilpotent. -/
@[simp]
theorem isNilpotent_leftRegularRep_iff (q : L →ₗ⁅R⁆ A) (x : L) :
    IsNilpotent (leftRegularRep q x) ↔ IsNilpotent (q x) := by
  rw [leftRegularRep_eq_mulLeft, LinearMap.isNilpotent_mulLeft_iff]

/-- An element acts by zero in its left-regular representation exactly when its image in the
associative target is zero: the kernel of the representation is the kernel of `q`. -/
@[simp]
theorem leftRegularRep_eq_zero_iff (q : L →ₗ⁅R⁆ A) (x : L) :
    leftRegularRep q x = 0 ↔ q x = 0 := by
  rw [leftRegularRep_eq_mulLeft, LinearMap.mulLeft_eq_zero_iff]

/-- **The left-regular representation is faithful exactly when `q` is injective.** It is the
composite of `q` with `Algebra.lmul`, and left multiplication determines the multiplier
(`Algebra.lmul_injective`), so no information is lost in passing to left multiplications. -/
theorem leftRegularRep_injective_iff (q : L →ₗ⁅R⁆ A) :
    Function.Injective (leftRegularRep q) ↔ Function.Injective q :=
  Algebra.lmul_injective.of_comp_iff q

/-- **Right multiplication intertwines the left-regular representation with itself.** This is
associativity of `A`, read as the statement that the right multiplications lie in the commutant of
the image of `leftRegularRep q`. -/
theorem leftRegularRep_comp_mulRight (q : L →ₗ⁅R⁆ A) (x : L) (b : A) :
    (leftRegularRep q x).comp (LinearMap.mulRight R b) =
      (LinearMap.mulRight R b).comp (leftRegularRep q x) := by
  rw [leftRegularRep_eq_mulLeft, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  exact LinearMap.commute_mulLeft_right (R := R) (q x) b

/-- **Left ideals are invariant** under the left-regular representation: the action is by left
multiplication, which is exactly what a left ideal absorbs. -/
theorem leftRegularRep_mem_of_mem (q : L →ₗ⁅R⁆ A) (I : Ideal A) (x : L) {a : A}
    (ha : a ∈ I) : leftRegularRep q x a ∈ I := by
  rw [leftRegularRep_apply]
  exact I.mul_mem_left (q x) ha

/-- **The inner derivation action is the left-regular action minus right multiplication.** The two
`L`-module structures on `A` that `q` produces are therefore genuinely different; only the
left-regular one is built here. -/
theorem ad_apply_eq_leftRegularRep_sub_mulRight (q : L →ₗ⁅R⁆ A) (x : L) :
    LieAlgebra.ad R A (q x) = leftRegularRep q x - LinearMap.mulRight R (q x) := by
  rw [leftRegularRep_eq_mulLeft, LieAlgebra.ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply]

end LieHom

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]

/-- **The kernel of an adjoint operator of an associative algebra is a centralizer**: `⁅x, y⁆`
vanishes exactly when `y` commutes with `x`. -/
theorem ker_ad_eq_centralizer (x : A) :
    LinearMap.ker (ad R A x) = Subalgebra.toSubmodule (Subalgebra.centralizer R {x}) := by
  ext y
  simp [Subalgebra.mem_centralizer_iff, Ring.lie_def, sub_eq_zero, eq_comm]

/-- **The composite of two adjoint operators of an associative algebra**, expanded into left and
right multiplications: `⁅x, ⁅y, z⁆⁆ = x y z - x z y - y z x + z y x`. -/
theorem ad_comp_ad (x y : A) :
    ad R A x ∘ₗ ad R A y =
      LinearMap.mulLeft R (x * y) - LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R y -
        LinearMap.mulLeft R y ∘ₗ LinearMap.mulRight R x + LinearMap.mulRight R (y * x) := by
  ext1 z
  simp only [LinearMap.comp_apply, ad_apply, Ring.lie_def, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  noncomm_ring

/-- **The adjoint operators of an associative algebra are derivations of the product**, so their
eigenvalues add on products: if `x` and `y` are eigenvectors of `ad a` of eigenvalues `μ` and `ν`,
then `x * y` is one of eigenvalue `μ + ν`. -/
theorem mul_mem_eigenspace_ad_add {a x y : A} {μ ν : R} (hx : x ∈ (ad R A a).eigenspace μ)
    (hy : y ∈ (ad R A a).eigenspace ν) : x * y ∈ (ad R A a).eigenspace (μ + ν) := by
  rw [Module.End.mem_eigenspace_iff, ad_apply, Ring.lie_def] at hx hy ⊢
  calc a * (x * y) - x * y * a = (a * x - x * a) * y + x * (a * y - y * a) := by noncomm_ring
    _ = (μ + ν) • (x * y) := by rw [hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

/-- The eigenspaces of an adjoint operator of an associative algebra multiply like the pieces of a
grading: `E_μ * E_ν ≤ E_(μ + ν)`. -/
theorem eigenspace_ad_mul_le (a : A) (μ ν : R) :
    (ad R A a).eigenspace μ * (ad R A a).eigenspace ν ≤ (ad R A a).eigenspace (μ + ν) :=
  Submodule.mul_le.mpr fun _ hx _ hy ↦ mul_mem_eigenspace_ad_add hx hy

/-- Let `A` be an algebra without additive torsion, for example over a field of characteristic zero,
and `s` an endomorphism of `A` whose values on a set of generators commute with `a`. If `x - s x` is
a sum of eigenvectors of `ad a` with negative integer eigenvalues for every generator `x`, then `s`
fixes every element commuting with `a`. -/
theorem _root_.AlgHom.apply_eq_self_of_lie_eq_zero [HasUniqueDiv A] {a : A}
    (s : A →ₐ[R] A) {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    (h0 : ∀ x ∈ S, ⁅a, s x⁆ = 0)
    (hneg : ∀ x ∈ S, x - s x ∈ ⨆ (n : ℤ) (_ : n < 0), (ad R A a).eigenspace (n : R))
    {u : A} (hu : ⁅a, u⁆ = 0) : s u = u := by
  let E (n : ℤ) := (ad R A a).eigenspace (n : R)
  let N := ⨆ (n : ℤ) (_ : n < 0), E n
  have hE0 {x : A} : x ∈ E 0 ↔ ⁅a, x⁆ = 0 := by
    rw [Module.End.mem_eigenspace_iff, Int.cast_zero, zero_smul, ad_apply]
  have hle (n : ℤ) (hn : n < 0) : E n ≤ N := le_iSup₂_of_le n hn le_rfl
  have hmul (m n : ℤ) : E m * E n ≤ E (m + n) := by
    simpa only [E, Int.cast_add] using eigenspace_ad_mul_le a (m : R) n
  have hNN : N * N ≤ N := by
    simp only [N, Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun m hm ↦ iSup₂_le fun n hn ↦ (hmul _ _).trans (hle _ (by omega))
  have hN0 : N * E 0 ≤ N := by
    simp only [N, Submodule.iSup_mul]
    exact iSup₂_le fun n hn ↦ (hmul _ _).trans (hle _ (by omega))
  have h0N : E 0 * N ≤ N := by
    simp only [N, Submodule.mul_iSup]
    exact iSup₂_le fun n hn ↦ (hmul _ _).trans (hle _ (by omega))
  have key (v : A) : s v ∈ E 0 ∧ v - s v ∈ N := by
    induction (hS ▸ Algebra.mem_top : v ∈ Algebra.adjoin R S) using Algebra.adjoin_induction with
    | mem x hx => exact ⟨hE0.2 (h0 x hx), hneg x hx⟩
    | algebraMap r =>
      rw [AlgHom.commutes, sub_self, hE0, Ring.lie_def, Algebra.commutes, sub_self]
      exact ⟨rfl, zero_mem _⟩
    | add x y _ _ hx hy =>
      rw [map_add, add_sub_add_comm]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      have hxy : x * y - s (x * y) = (x - s x) * (y - s y) + (x - s x) * s y + s x * (y - s y) := by
        rw [map_mul]
        noncomm_ring
      rw [hxy, map_mul]
      exact ⟨hmul 0 0 (Submodule.mul_mem_mul hx.1 hy.1), add_mem (add_mem
        (hNN (Submodule.mul_mem_mul hx.2 hy.2)) (hN0 (Submodule.mul_mem_mul hx.2 hy.1)))
          (h0N (Submodule.mul_mem_mul hx.1 hy.2))⟩
  have hd : Disjoint (E 0) N :=
    ((ad R A a).iSupIndep_eigenspace_intCast 0).mono_right
      (iSup₂_le fun n hn ↦ le_iSup₂_of_le n hn.ne le_rfl)
  exact (sub_eq_zero.1 (Submodule.disjoint_def.1 hd _ (sub_mem (hE0.2 hu) (key u).1)
    (key u).2)).symm

/-- **The adjoint action of a square root of a scalar.** If `x * x = c • 1`, then
`(ad x)³ = 4 c • ad x`, that is `⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 4 c • ⁅x, y⁆`. -/
theorem ad_pow_three_eq_smul_ad {x : A} {c : R} (hx : x * x = c • 1) :
    ad R A x ^ 3 = (4 * c) • ad R A x := by
  ext1 y
  have key : (ad R A x ^ 3) y =
      (x * x) * (x * y) - 3 • ((x * x) * (y * x)) + 3 • (x * y * (x * x)) - y * x * (x * x) := by
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, ad_apply, Ring.lie_def]
    noncomm_ring
  rw [key, hx, LinearMap.smul_apply, ad_apply, Ring.lie_def]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  module

end LieAlgebra

namespace LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {A : Type w} [CommRing R] [Ring A] [Algebra R A]

/-- Two elements of a Lie subalgebra of an associative algebra commute in the algebra exactly when
their bracket vanishes. -/
theorem commute_coe_iff {K : LieSubalgebra R A} {x y : K} : Commute (x : A) y ↔ ⁅x, y⁆ = 0 := by
  rw [commute_iff_lie_eq, ← coe_bracket, ZeroMemClass.coe_eq_zero]

/-- **The adjoint action of a square root of a scalar in a Lie subalgebra.** If `u` lies in a Lie
subalgebra `K` of `A` with `u * u = c • 1`, then `(ad u)³ = 4 c • ad u` on `K`. -/
theorem ad_pow_three_eq_smul_ad {K : LieSubalgebra R A} {u : K} {c : R}
    (hu : (u : A) * u = c • 1) :
    LieAlgebra.ad R K u ^ 3 = (4 * c) • LieAlgebra.ad R K u := by
  ext1 v
  apply Subtype.ext
  rw [coe_ad_pow, LinearMap.smul_apply, SetLike.val_smul, coe_ad,
    LieAlgebra.ad_pow_three_eq_smul_ad hu, LinearMap.smul_apply]

end LieSubalgebra

namespace LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For `N : x ↦ f x • u` with `f u = 0`, the bracket `⁅N, ⁅N, X⁆⁆` equals
`(-2 * f (X u)) • N`. -/
theorem lie_smulRight_lie_smulRight (f : M →ₗ[R] R) (u : M)
    (hu : f u = 0) (X : Module.End R M) :
    ⁅f.smulRight u, ⁅f.smulRight u, X⁆⁆ = (-(2 : R) * f (X u)) • f.smulRight u := by
  let N := f.smulRight u
  have hs : N * N = 0 := f.smulRight_mul_self_of_apply_eq_zero u hu
  have he : ⁅N, ⁅N, X⁆⁆ = -(N * X * N + N * X * N) := by
    calc
      ⁅N, ⁅N, X⁆⁆ = (N * N) * X - (N * X * N + N * X * N) + X * (N * N) := by
        simp only [LieRing.of_associative_ring_bracket]
        noncomm_ring
      _ = _ := by simp [hs]
  rw [he]
  ext x
  simp only [N, LinearMap.neg_apply, LinearMap.add_apply, mul_apply_eq_comp, smulRight_apply,
    map_smul, LinearMap.smul_apply]
  module

end LinearMap

namespace Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} {M : Type v} [Semiring R] [AddCommGroup M] [Module R M]

/-- The bracket of two endomorphisms, applied to a vector. -/
@[simp]
theorem commutator_apply (X Y : Module.End R M) (m : M) : ⁅X, Y⁆ m = X (Y m) - Y (X m) := by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]

end Module.End

namespace LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Commuting with left multiplication measures the failure of linearity over the algebra, which
need not be commutative. -/
theorem lie_mulLeft_apply (D : Module.End R A) (a b : A) :
    ⁅D, mulLeft R a⁆ b = D (a * b) - a * D b := by
  rw [Module.End.commutator_apply, mulLeft_apply, mulLeft_apply]

/-- If an endomorphism `D` of `A` descends to an endomorphism `D'` of `B` along a homomorphism of
algebras, then so does its commutator with a left multiplication. -/
theorem lie_mulLeft_map_apply {f : A →ₐ[R] B} {D : Module.End R A} {D' : Module.End R B}
    (h : ∀ x, D' (f x) = f (D x)) (a x : A) :
    ⁅D', mulLeft R (f a)⁆ (f x) = f (⁅D, mulLeft R a⁆ x) := by
  simp only [lie_mulLeft_apply, map_sub, map_mul, ← h]

end LinearMap

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A ring homomorphism into a commutative ring kills commutators. -/
theorem map_lie_eq_zero {B C F : Type*} [Ring B] [CommRing C] [FunLike F B C]
    [RingHomClass F B C] (ε : F) (a b : B) : ε ⁅a, b⁆ = 0 := by
  rw [Ring.lie_def, map_sub, map_mul, map_mul, mul_comm, sub_self]

end TauCeti
