/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Nilpotent.Exp
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.Weights.Span
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Perfect
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Invariant bilinear forms on Lie modules

A bilinear form `Φ` on a Lie module `M` is invariant when `Φ ⁅x, y⁆ z = -Φ y ⁅x, z⁆`
(`LinearMap.BilinForm.lieInvariant`). On a Lie algebra, every invariant form satisfies the
cyclic identity `Φ ⁅b, c⁆ a = Φ ⁅a, b⁆ c`, and for commuting `p` and `X` it makes
`(A, C) ↦ Φ ⁅A, p⁆ ⁅C, X⁆` symmetric. This file collects the invariant symmetric forms into the
submodule `TauCeti.LieModule.invariantForms R L M` and shows that on a finite-dimensional
irreducible module over an algebraically closed field there is at most one invariant form up to
scalars.

For a right-separating invariant form on a Lie algebra, the orthogonal complement of its
derived ideal is its centre. This criterion needs no positivity or finite-dimensionality. For every
invariant form, commuting ideals `I`, `J` have `⁅I, I⁆` orthogonal to `J`, since
`B Z ⁅X, Y⁆ = -B ⁅X, Z⁆ Y`; a non-abelian atom of the ideals is its own bracket `⁅I, I⁆`, so it is
orthogonal to every ideal meeting it trivially, and distinct simple ideals of a semisimple Lie
algebra are orthogonal.

The irreducible-module uniqueness result follows from Schur's lemma. Invariance of `Φ` says
exactly that `Φ`, read as a linear map
`M → M*`, is a morphism of Lie modules (`LinearMap.BilinForm.lieInvariant_iff` together with
`LieModule.maxTrivLinearMapEquivLieModuleHom`), and the morphism space between the irreducible
modules `M` and `M*` is at most a line (`TauCeti.LieModule.finrank_lieModuleHom_le_one`, with
`TauCeti.LieModule.isIrreducible_dual`). No nondegeneracy or symmetry of the forms is needed.

For the adjoint module of a simple Lie algebra this makes every invariant form a multiple of the
Killing form; that consequence is `TauCeti/Algebra/Lie/Killing/InvariantForm.lean`.

Elements `x` commuting with `f ∈ L` are skew-adjoint for each pairing `(u, v) ↦ B(u, fⁿ v)` given
by an invariant form `B` on a module. So, over a field, two eigenvectors of `x` are orthogonal for
it unless their eigenvalues add up to zero. Over a commutative ring, they are orthogonal if the sum
of their eigenvalues is a regular element.

## Main definitions

* `TauCeti.LieModule.invariantForms`: the submodule of invariant symmetric bilinear forms on a Lie
  module.

## Main results

* `LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant`: moving an action power across an
  invariant form gives `B(xᵏ u, v) = (-1)ᵏ B(u, xᵏ v)`.
* `LinearMap.BilinForm.apply_lie_toEnd_pow_apply_of_lie_eq_zero`: elements commuting with `f` are
  skew-adjoint for the pairing `B(u, fⁿ v)`.
* `LinearMap.BilinForm.apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul`: eigenvectors `u` and `v` of
  an element commuting with `f` satisfy `B(u, fⁿ v) = 0` if the sum of their eigenvalues is regular.
* `LinearMap.BilinForm.lieInvariant.apply_ad_pow_apply`: for an invariant form on the Lie algebra,
  `B((ad x)ᵏ u, v) = B(u, (ad (-x))ᵏ v)`.
* `LinearMap.BilinForm.lieInvariant.isSkewAdjoint_toEnd`: every element of the Lie algebra acts by
  a skew-adjoint endomorphism for an invariant form.
* `LinearMap.BilinForm.lieInvariant.apply_nilpotentExp_toEnd_apply_nilpotentExp_toEnd`: the
  exponential of an element acting nilpotently preserves an invariant form.
* `LinearMap.BilinForm.center_le_orthogonal_derivedSeries_one`: for any invariant form over a
  commutative ring, the centre is contained in the orthogonal complement of the derived ideal.
* `LinearMap.BilinForm.orthogonal_derivedSeries_one_eq_center`: for a right-separating invariant
  form, the orthogonal complement of the derived ideal is the centre.
* `LinearMap.BilinForm.lie_le_orthogonal_of_lie_eq_bot`: if `⁅I, J⁆ = 0` then `⁅I, I⁆ ⊥ J`.
* `LinearMap.BilinForm.le_orthogonal_of_isAtom`: a non-abelian atom of the ideals is orthogonal to
  every ideal meeting it trivially.
* `LinearMap.BilinForm.le_orthogonal_of_isAtom_of_ne`: distinct atoms of the ideals of a semisimple
  Lie algebra are orthogonal.
* `LinearMap.BilinForm.lieInvariant.compl₁₂`: pullback along a Lie homomorphism preserves
  invariance.
* `LinearMap.BilinMap.compl₁₂_lieInvariant`: the same for bilinear maps with values in a module.
* `LinearMap.BilinForm.lieInvariant.baseChange`: extension of scalars preserves invariance.
* `LinearMap.BilinForm.lieInvariant_of_isTrivial`: every form on a trivial Lie module is
  invariant.
* `LinearMap.BilinForm.lieInvariant.isSymm_of_derivedSeries_one_eq_top`: an invariant form on a
  perfect Lie algebra is symmetric.
* `LinearMap.BilinForm.lieInvariant.apply_lie_assoc`: an invariant form on a Lie algebra satisfies
  `Φ ⁅a, b⁆ c = Φ a ⁅b, c⁆`.
* `LinearMap.BilinForm.lieInvariant.apply_lie_cyclic`: an invariant form on a Lie algebra satisfies
  `Φ ⁅b, c⁆ a = Φ ⁅a, b⁆ c`.
* `LinearMap.BilinForm.lieInvariant.lie_apply_eq`: an invariant form intertwines a Lie module with
  its dual, `⁅x, Φ y⁆ = Φ ⁅x, y⁆`.
* `LinearMap.BilinForm.lieInvariant.mem_lieAnnihilator_iff`: `x` stabilizes `Φ y` exactly when
  `Φ ⁅x, y⁆ = 0`.
* `LinearMap.BilinForm.lieInvariant.isAdjointPair_toEnd_neg`: for an invariant form the action of
  `-x` is a left adjoint of the action of `x`.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_genWeightSpace_of_add_ne_zero`: an
  invariant form pairs the generalized weight spaces of `χ` and `ψ` to zero unless `χ + ψ = 0`.
  `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_genWeightSpaceSpan_of_add_ne_zero` is the
  version for the spans of two sets of weight spaces.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_posFittingComp`: an invariant form pairs a
  nilpotent subalgebra and its Fitting complement to zero.
* `LinearMap.BilinForm.lieInvariant.bijective_compl₁₂_incl`: if `L` is Noetherian and Artinian as a
  module, an invariant form which identifies `L` with its dual identifies every Cartan subalgebra
  with its dual.
* `LinearMap.BilinForm.lieInvariant.orthogonal_flip_ker_ad_pow` and
  `LinearMap.BilinForm.lieInvariant.orthogonal_flip_ker_ad`: over a field, if `y ↦ κ (·) y` is
  bijective onto the dual, the orthogonal complement of the kernel of `(ad x) ^ n` is its range, and
  in particular that of the centralizer of `x` is `⁅x, L⁆`;
  `LinearMap.BilinForm.lieInvariant.mem_baseChange_range_ad_iff` is the same criterion after
  extension of scalars, for a family which spans the centralizer.
* `LinearMap.BilinForm.lieInvariant.baseChange_apply_eq_zero_of_mem_ker_ad_of_mem_range_ad`: the
  centralizer of `x` is orthogonal to the range of `ad x`, after extension of scalars and for every
  invariant form.
* `TauCeti.LieModule.traceForm_mem_invariantForms`: the trace form of a Lie module, in particular
  the Killing form, is an invariant symmetric form on the Lie algebra.
* `TauCeti.LieModule.invariantForms_le_maxTrivSubmodule`: invariant symmetric forms lie in the
  maximal trivial submodule of the space of bilinear forms.
* `TauCeti.LieModule.finrank_maxTrivSubmodule_bilinForm_le_one`: the invariant bilinear forms on a
  finite-dimensional irreducible module over an algebraically closed field form a space of
  dimension at most one.
* `TauCeti.LieModule.finrank_invariantForms_le_one`: so do the invariant symmetric forms.
* `TauCeti.LieModule.exists_eq_smul_of_lieInvariant`: on such a module, every invariant form is a
  scalar multiple of any nonzero invariant form.
* `TauCeti.LieModule.invariantForms_eq_span_singleton`: the invariant symmetric forms are the line
  spanned by any nonzero one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.1 for
  Schur's lemma.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer (2012),
  Lemma 12.1.2, for the centre/derived orthogonality criterion.
-/

public section

namespace LinearMap.BilinForm

open LieModule Module

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] {B : LinearMap.BilinForm R M}

/-- Every element acts by a skew-adjoint endomorphism for an invariant form. In particular
`LinearMap.IsSkewAdjoint.apply_eq_zero_of_mem_genEigenspace` applies to its eigenspaces. -/
theorem lieInvariant.isSkewAdjoint_toEnd (hB : B.lieInvariant L) (x : L) :
    B.IsSkewAdjoint (toEnd R L M x) := fun u v ↦ by simpa using hB x u v

/-- **Exponentials preserve invariant forms**: `B(exp(x) u, exp(x) v) = B(u, v)` for an invariant
bilinear form `B` on a Lie module and an element `x` acting nilpotently. For the adjoint module this
says that the inner automorphism `exp(ad x)` preserves `B`. -/
theorem lieInvariant.apply_nilpotentExp_toEnd_apply_nilpotentExp_toEnd [Module ℚ M]
    (hB : B.lieInvariant L) {x : L} (hx : IsNilpotent (toEnd R L M x)) (u v : M) :
    B (IsNilpotent.exp (toEnd R L M x) u) (IsNilpotent.exp (toEnd R L M x) v) = B u v :=
  (hB.isSkewAdjoint_toEnd x).apply_nilpotentExp_apply_nilpotentExp hx u v

/-- **Moving a power across an invariant form.** For an invariant bilinear form `B` on a Lie
module, `B(xᵏ u, v) = (-1)ᵏ B(u, xᵏ v)`. -/
theorem apply_toEnd_pow_apply_of_lieInvariant (hB : B.lieInvariant L) (x : L) (k : ℕ)
    (u v : M) :
    B ((toEnd R L M x ^ k) u) v = (-1) ^ k * B u ((toEnd R L M x ^ k) v) := by
  -- Invariance says that `x` and `-x` act as an adjoint pair for `B`.
  rw [LinearMap.IsAdjointPair.pow (g := -toEnd R L M x) (hB.isSkewAdjoint_toEnd x) k u v,
    ← neg_one_smul R (toEnd R L M x), smul_pow]
  simp

/-- **Elements commuting with `f` are skew-adjoint for the pairing `B(u, fⁿ v)`.** For an invariant
form `B` and `x` commuting with `f`, `B(x u, fⁿ v) = -B(u, fⁿ (x v))`. -/
theorem apply_lie_toEnd_pow_apply_of_lie_eq_zero (hB : B.lieInvariant L) {f x : L}
    (hfx : ⁅f, x⁆ = 0) (n : ℕ) (u v : M) :
    B ⁅x, u⁆ ((toEnd R L M f ^ n) v) = -B u ((toEnd R L M f ^ n) ⁅x, v⁆) := by
  rw [hB, TauCeti.lie_pow_toEnd_of_lie_eq_zero (by rw [← lie_skew, hfx, neg_zero])]

/-- **Orthogonality of eigenvectors for the pairing `B(u, fⁿ v)`.** For an invariant form `B` and
`x` commuting with `f`, eigenvectors `u` and `v` of `x` satisfy `B(u, fⁿ v) = 0` if the sum of their
eigenvalues is regular, for instance if it is a nonzero element of a field. -/
theorem apply_toEnd_pow_apply_eq_zero_of_lie_eq_smul (hB : B.lieInvariant L) {f x : L}
    (hfx : ⁅f, x⁆ = 0) {a b : R} (hab : IsSMulRegular R (a + b)) {u v : M} (hu : ⁅x, u⁆ = a • u)
    (hv : ⁅x, v⁆ = b • v) (n : ℕ) : B u ((toEnd R L M f ^ n) v) = 0 := by
  refine (hB.isSkewAdjoint_toEnd x).apply_eq_zero_of_mem_genEigenspace hab
    (End.mem_eigenspace_iff.mpr hu) (End.mem_eigenspace_iff.mpr ?_)
  rw [toEnd_apply_apply, TauCeti.lie_pow_toEnd_of_lie_eq_zero (by rw [← lie_skew, hfx, neg_zero]),
    hv, map_smul]

end LinearMap.BilinForm

/-- The pullback `B(φ ·, φ ·)` of a bilinear map `B` invariant under the adjoint action along a
Lie algebra morphism `φ` is again invariant. This is the version of
`LinearMap.BilinForm.lieInvariant.compl₁₂` for bilinear maps with values in a module `M`. -/
theorem LinearMap.BilinMap.compl₁₂_lieInvariant {R L L' M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinMap R L M} (hB : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆)
    (φ : L' →ₗ⁅R⁆ L) (x y z : L') :
    B.compl₁₂ φ.toLinearMap φ.toLinearMap ⁅x, y⁆ z =
      -B.compl₁₂ φ.toLinearMap φ.toLinearMap y ⁅x, z⁆ := by
  simp [hB]

/-- Pullback along a Lie homomorphism preserves invariance of a bilinear form. -/
theorem LinearMap.BilinForm.lieInvariant.compl₁₂ {R L L' : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (f : L' →ₗ⁅R⁆ L) :
    LinearMap.BilinForm.lieInvariant L' (B.compl₁₂ f.toLinearMap f.toLinearMap) :=
  LinearMap.BilinMap.compl₁₂_lieInvariant hB f

/-- Every bilinear form on a trivial Lie module, for instance on an abelian Lie algebra, is
invariant: both brackets in the invariance identity vanish. -/
theorem LinearMap.BilinForm.lieInvariant_of_isTrivial {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule.IsTrivial L M]
    (Φ : LinearMap.BilinForm R M) : Φ.lieInvariant L := fun x y z ↦ by
  rw [trivial_lie_zero, trivial_lie_zero, map_zero, LinearMap.zero_apply, map_zero, neg_zero]

/-- The negative of an invariant bilinear form is invariant. -/
protected theorem LinearMap.BilinForm.lieInvariant.neg {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] {B : LinearMap.BilinForm R M}
    (hB : B.lieInvariant L) : (-B).lieInvariant L := fun x y z ↦ by
  simp only [LinearMap.neg_apply, hB x y z]

open scoped TensorProduct in
/-- Extension of scalars preserves invariance of a bilinear form. -/
theorem LinearMap.BilinForm.lieInvariant.baseChange {R L M : Type*} (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] {B : LinearMap.BilinForm R M}
    (hB : B.lieInvariant L) :
    (LinearMap.BilinForm.baseChange S B).lieInvariant (S ⊗[R] L) := fun x y z ↦ by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_lie, map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul s x =>
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [lie_add, map_add, LinearMap.add_apply, hy, hy', neg_add]
  | tmul t y =>
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [lie_add, map_add, hz, hz', neg_add]
  | tmul u z =>
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinForm.baseChange_tmul, hB x y z,
    neg_smul, mul_left_comm t s u, mul_assoc]

open Module (Dual finrank)

/-! ### The cyclic identity -/

namespace LinearMap.BilinForm.lieInvariant

variable {R L : Type*} [CommRing R] [LieRing L] [Module R L] {Φ : LinearMap.BilinForm R L}

/-- **Associativity of an invariant form** on a Lie algebra: `Φ ⁅a, b⁆ c = Φ a ⁅b, c⁆`. -/
theorem apply_lie_assoc (hΦ : Φ.lieInvariant L) (a b c : L) : Φ ⁅a, b⁆ c = Φ a ⁅b, c⁆ := by
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hΦ, neg_neg]

/-- An invariant form on a Lie algebra is invariant under cyclic permutation of a bracket and a
third argument: `Φ ⁅b, c⁆ a = Φ ⁅a, b⁆ c`. No symmetry of `Φ` is needed. -/
theorem apply_lie_cyclic (hΦ : Φ.lieInvariant L) (a b c : L) : Φ ⁅b, c⁆ a = Φ ⁅a, b⁆ c := by
  rw [hΦ.apply_lie_assoc, ← lie_skew, map_neg, hΦ a b c]

/-- An invariant form on a Lie algebra is symmetric when one of the arguments is a bracket. -/
theorem apply_lie_comm (hΦ : Φ.lieInvariant L) (a b c : L) : Φ ⁅a, b⁆ c = Φ c ⁅a, b⁆ := by
  rw [hΦ.apply_lie_cyclic c a b, hΦ.apply_lie_assoc]

/-- **An invariant form on a perfect Lie algebra is symmetric.** -/
theorem isSymm_of_derivedSeries_one_eq_top {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L)
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) : Φ.IsSymm :=
  ⟨fun x y ↦ LinearMap.congr_fun (LinearMap.ext_on (f := Φ.flip y) (g := Φ y)
    (TauCeti.derivedSeries_one_eq_top_iff_span_eq_top.mp hL)
    (by rintro _ ⟨a, b, rfl⟩; exact hΦ.apply_lie_comm a b y)) x⟩

/-- For an invariant form `Φ`, if `⁅h, x⁆ = c • v` then `Φ h ⁅x, y⁆ = c * Φ v y` for every
`y`. -/
theorem apply_lie_of_lie_eq_smul (hΦ : Φ.lieInvariant L) {h x v : L} {c : R}
    (hx : ⁅h, x⁆ = c • v) (y : L) : Φ h ⁅x, y⁆ = c * Φ v y := by
  rw [← hΦ.apply_lie_assoc, hx, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- For an invariant form on a Lie algebra and commuting `p` and `X`, the form
`(A, C) ↦ Φ ⁅A, p⁆ ⁅C, X⁆` is symmetric. No symmetry of `Φ` is needed. -/
theorem apply_lie_lie_comm (hΦ : Φ.lieInvariant L) {p X : L} (hXp : ⁅X, p⁆ = 0) (A C : L) :
    Φ ⁅A, p⁆ ⁅C, X⁆ = Φ ⁅C, p⁆ ⁅A, X⁆ := by
  -- By invariance and the Jacobi identity the difference is `Φ ⁅⁅C, A⁆, p⁆ X = -Φ ⁅X, p⁆ ⁅C, A⁆`.
  have h₁ := hΦ C ⁅A, p⁆ X
  have h₂ := hΦ A ⁅C, p⁆ X
  have h₃ := hΦ ⁅C, A⁆ p X
  have h₄ := hΦ X p ⁅C, A⁆
  rw [leibniz_lie, map_add, LinearMap.add_apply] at h₁
  rw [← lie_skew ⁅C, A⁆ X, map_neg] at h₃
  rw [hXp, map_zero, LinearMap.zero_apply] at h₄
  linear_combination h₁ - h₂ - h₃ - h₄

end LinearMap.BilinForm.lieInvariant

/-! ### Invariant forms intertwine a module with its dual -/

namespace LinearMap.BilinForm.lieInvariant

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {Φ : LinearMap.BilinForm R M}

/-- An invariant bilinear form intertwines the action on `M` with the dual action on `M*`:
`⁅x, Φ y⁆ = Φ ⁅x, y⁆`. On the adjoint module, the orbit derivative `⁅x, Φ p⁆` of `Φ p` is thus
`Φ ⁅x, p⁆`. No nondegeneracy is needed;
for a nondegenerate form on a finite-dimensional module this is the bracket compatibility of
`LinearMap.BilinForm.lieModuleEquivDual`. -/
theorem lie_apply_eq (hΦ : Φ.lieInvariant L) (x : L) (y : M) : ⁅x, Φ y⁆ = Φ ⁅x, y⁆ := by
  ext z
  rw [Module.Dual.lie_apply, hΦ]

/-- For an invariant form, `x` stabilizes `Φ y` under the dual action exactly when
`Φ ⁅x, y⁆ = 0`. -/
theorem mem_lieAnnihilator_iff (hΦ : Φ.lieInvariant L) {x : L} {y : M} :
    x ∈ TauCeti.lieAnnihilator R L (Φ y) ↔ Φ ⁅x, y⁆ = 0 := by
  rw [TauCeti.mem_lieAnnihilator, hΦ.lie_apply_eq]

/-- For an invariant form the action of `-x` is a left adjoint of the action of `x`:
`Φ ⁅-x, y⁆ z = Φ y ⁅x, z⁆`. This is the adjoint hypothesis of
`LieSubmodule.orthogonalOfAdjointClosed`. -/
theorem isAdjointPair_toEnd_neg (hΦ : Φ.lieInvariant L) (x : L) :
    LinearMap.IsAdjointPair Φ Φ (LieModule.toEnd R L M (-x)) (LieModule.toEnd R L M x) :=
  fun y z ↦ by simpa using hΦ.isSkewAdjoint_toEnd (-x) y z

/-- **Moving iterated brackets across an invariant form.** For an invariant form `B` on a Lie
algebra, `B((ad x)ᵏ u, v) = B(u, (ad (-x))ᵏ v)`. The version with a sign, for forms on Lie modules,
is `LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant`. -/
theorem apply_ad_pow_apply {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L) (x : L) (k : ℕ)
    (u v : L) :
    B ((LieAlgebra.ad R L x ^ k) u) v = B u ((LieAlgebra.ad R L (-x) ^ k) v) := by
  have h := (hB.isAdjointPair_toEnd_neg (-x)).pow k u v
  rwa [neg_neg, ← LieAlgebra.ad_eq_toEnd] at h

omit [LieModule R L M] in
/-- A form which is invariant under `L` is invariant under every Lie subalgebra of `L`. -/
theorem lieSubalgebra (hΦ : Φ.lieInvariant L) (H : LieSubalgebra R L) : Φ.lieInvariant H :=
  fun x y z ↦ by simpa only [LieSubalgebra.coe_bracket_of_module] using hΦ x y z

/-- **An invariant form pairs the generalized weight spaces of `χ` and `ψ` to zero** unless
`χ + ψ = 0`. -/
theorem apply_eq_zero_of_mem_genWeightSpace_of_add_ne_zero [LieRing.IsNilpotent L]
    [NoZeroDivisors R] (hΦ : Φ.lieInvariant L) {χ ψ : L → R} {m n : M}
    (hm : m ∈ LieModule.genWeightSpace M χ) (hn : n ∈ LieModule.genWeightSpace M ψ)
    (h : χ + ψ ≠ 0) : Φ m n = 0 := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := (LieModule.mem_genWeightSpace M χ m).1 hm t
  obtain ⟨j, hj⟩ := (LieModule.mem_genWeightSpace M ψ n).1 hn t
  exact (hΦ.isSkewAdjoint_toEnd t).apply_eq_zero_of_mem_genEigenspace (.of_ne_zero ht)
    ((Module.End.mem_genEigenspace_nat).2 hi) ((Module.End.mem_genEigenspace_nat).2 hj)

/-- An invariant form pairs the span of the generalized weight spaces of `S` and that of `T` to zero
if no element of `T` is the negative of an element of `S`. -/
theorem apply_eq_zero_of_mem_genWeightSpaceSpan_of_add_ne_zero [LieRing.IsNilpotent L]
    [NoZeroDivisors R] (hΦ : Φ.lieInvariant L) {S T : Set (L → R)} {m n : M}
    (hm : m ∈ TauCeti.genWeightSpaceSpan L M S) (hn : n ∈ TauCeti.genWeightSpaceSpan L M T)
    (h : ∀ χ ∈ S, ∀ ψ ∈ T, χ + ψ ≠ 0) : Φ m n = 0 := by
  rw [TauCeti.genWeightSpaceSpan_eq_iSup] at hm hn
  refine LieSubmodule.iSup_induction _ (motive := fun m ↦ Φ m n = 0) hm (fun χ m hm ↦ ?_)
    (by simp) fun m m' h h' ↦ by simp [h, h']
  refine LieSubmodule.iSup_induction _ (motive := fun n ↦ Φ m n = 0) hn (fun ψ n hn ↦ ?_)
    (by simp) fun n n' h h' ↦ by simp [h, h']
  exact hΦ.apply_eq_zero_of_mem_genWeightSpace_of_add_ne_zero hm hn
    (h χ χ.property ψ ψ.property)

/-- An invariant form pairs a nilpotent subalgebra `H`, for example a Cartan subalgebra, and the
Fitting complement of `H` to zero. -/
theorem apply_eq_zero_of_mem_posFittingComp {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L)
    {H : LieSubalgebra R L} [LieRing.IsNilpotent H] (h : H) {x : L}
    (hx : x ∈ LieModule.posFittingComp R H L) : Φ h x = 0 :=
  LieModule.eq_zero_of_mem_genWeightSpace_mem_posFitting R H L (hΦ.lieSubalgebra H)
    (LieAlgebra.toLieSubmodule_le_rootSpace_zero R L H (by simp)) hx

/-- **Nondegenerate invariant forms are nondegenerate on a Cartan subalgebra**: if an invariant
form identifies `L` with its dual, then its restriction identifies `H` with its dual. Here `L` is
Noetherian and Artinian as a module, for example a finite-dimensional Lie algebra over a field, and
its Killing form may be degenerate. -/
theorem bijective_compl₁₂_incl [IsNoetherian R L] [IsArtinian R L] {H : LieSubalgebra R L}
    [H.IsCartanSubalgebra] {Φ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L)
    (hb : Function.Bijective Φ) :
    Function.Bijective (Φ.compl₁₂ H.incl.toLinearMap H.incl.toLinearMap) := by
  have hc := H.isCompl_toSubmodule_posFittingComp
  refine ⟨?_, fun φ ↦ ?_⟩
  · have hker := LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hc.codisjoint fun x hx m hm ↦
      hΦ.apply_eq_zero_of_mem_posFittingComp ⟨x, hx⟩ hm
    rw [LinearMap.ker_eq_bot.2 hb.injective, Submodule.comap_bot, Submodule.ker_subtype] at hker
    -- The restriction of `Φ` to `H.toSubmodule` is by definition its composite with the inclusion.
    exact LinearMap.ker_eq_bot.1 hker
  · -- Extend `φ` by zero to `L`. The extension is `Φ (h + m)` with `h ∈ H` and `m` in the Fitting
    -- complement, and `Φ m` vanishes on `H`.
    have hr : IsCompl (LinearMap.range H.incl.toLinearMap)
        (LieModule.posFittingComp R H L).toSubmodule := by
      convert hc
      ext
      simp
    have hi : Function.Injective H.incl.toLinearMap := fun y z h ↦ Subtype.ext (by simpa using h)
    obtain ⟨x, hx⟩ := hb.surjective (φ ∘ₗ LinearMap.linearProjOfIsCompl _ H.incl.toLinearMap hi hr)
    obtain ⟨h, m, hh, hm, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 hc.codisjoint x
    refine ⟨⟨h, hh⟩, LinearMap.ext fun y ↦ ?_⟩
    have hm' : Φ m y = 0 :=
      (LinearMap.BilinForm.lieInvariant_flip hΦ).apply_eq_zero_of_mem_posFittingComp y hm
    have hy := LinearMap.congr_fun hx (H.incl.toLinearMap y)
    rw [LinearMap.comp_apply, LinearMap.linearProjOfIsCompl_apply_left] at hy
    simpa [hm'] using hy

/-- **The orthogonal complement of the kernel of `(ad x) ^ n` is its range**, for an invariant form
`κ` on a Lie algebra over a field such that `y ↦ κ (·) y` is bijective onto the dual. The form need
not be symmetric. For the Killing form this is `TauCeti.range_ad_pow_eq_orthogonal_ker_ad_pow`. -/
theorem orthogonal_flip_ker_ad_pow {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {κ : LinearMap.BilinForm K L} (hκ : κ.lieInvariant L) (hκb : Function.Bijective κ.flip)
    (x : L) (n : ℕ) :
    κ.flip.orthogonal (LieAlgebra.ad K L x ^ n).ker = (LieAlgebra.ad K L x ^ n).range := by
  rw [LieAlgebra.ad_eq_toEnd]
  -- A skew-adjoint endomorphism `f` is by definition adjoint to `-f`.
  have h : LinearMap.IsAdjointPair κ κ (LieModule.toEnd K L L x)
      (-LieModule.toEnd K L L x : Module.End K L) := hκ.isSkewAdjoint_toEnd x
  rw [← (h.pow n).orthogonal_flip_ker hκb.injective hκb.surjective, neg_pow]
  obtain hn | hn := neg_one_pow_eq_or (Module.End K L) n <;> simp [hn, LinearMap.ker_neg]

/-- **The orthogonal complement of a centralizer is the range of the adjoint action**: for an
invariant form `κ` on a Lie algebra over a field such that `y ↦ κ (·) y` is bijective onto the dual,
`κ z y = 0` for all `y` commuting with `x` exactly when `z` is of the form `⁅x, u⁆`. This is the
case `n = 1` of `LinearMap.BilinForm.lieInvariant.orthogonal_flip_ker_ad_pow`. -/
theorem orthogonal_flip_ker_ad {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {κ : LinearMap.BilinForm K L} (hκ : κ.lieInvariant L) (hκb : Function.Bijective κ.flip)
    (x : L) :
    κ.flip.orthogonal (LieAlgebra.ad K L x).ker = (LieAlgebra.ad K L x).range := by
  simpa only [pow_one] using hκ.orthogonal_flip_ker_ad_pow hκb x 1

open scoped TensorProduct in
/-- **The range of the adjoint action after extension of scalars**: let `κ` be an invariant form on
a Lie algebra `L` over a field such that `y ↦ κ (·) y` is bijective onto the dual, and let `p` be a
family which spans the centralizer of `x`. For the extension of `κ` to `A ⊗ L`, an element `z` of
`A ⊗ L` lies in `A ⊗ ⁅x, L⁆` exactly when `κ z (1 ⊗ p j) = 0` for all `j`. -/
theorem mem_baseChange_range_ad_iff {K L A ν : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [CommRing A] [Algebra K A] {κ : LinearMap.BilinForm K L} (hκ : κ.lieInvariant L)
    (hκb : Function.Bijective κ.flip) {x : L} {p : ν → L}
    (hp : Submodule.span K (Set.range p) = (LieAlgebra.ad K L x).ker)
    {z : A ⊗[K] L} :
    z ∈ (LieAlgebra.ad K L x).range.baseChange A ↔
      ∀ j, κ.baseChange A z (1 ⊗ₜ p j) = 0 := by
  rw [← hκ.orthogonal_flip_ker_ad hκb, κ.mem_baseChange_orthogonal_flip_iff hp]

open scoped TensorProduct in
/-- **Centralizers are orthogonal to ranges of the adjoint action after extension of scalars**: for
an invariant form `κ` on a Lie algebra `L` over a commutative ring, `A ⊗ ker (ad x)` is orthogonal
to `A ⊗ ⁅x, L⁆` for the extension of `κ` to `A ⊗ L`. The form need not be symmetric or
nondegenerate. -/
theorem baseChange_apply_eq_zero_of_mem_ker_ad_of_mem_range_ad {R L A : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A] {κ : LinearMap.BilinForm R L}
    (hκ : κ.lieInvariant L) {x : L} {y z : A ⊗[R] L}
    (hy : y ∈ (LieAlgebra.ad R L x).ker.baseChange A)
    (hz : z ∈ (LieAlgebra.ad R L x).range.baseChange A) : κ.baseChange A y z = 0 := by
  rw [Submodule.baseChange_eq_span] at hy hz
  refine apply_eq_zero_of_mem_span ?_ hy hz
  rintro _ ⟨u, hu, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply] at hu
  simp [baseChange_tmul, ← neg_eq_iff_eq_neg.2 (hκ x u v), hu]

end LinearMap.BilinForm.lieInvariant

namespace LinearMap.BilinForm

open LieAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- For any invariant bilinear form over a commutative ring, the centre is contained in the
orthogonal complement of the derived ideal. -/
theorem center_le_orthogonal_derivedSeries_one (B : LinearMap.BilinForm K L)
    (hinv : B.lieInvariant L) :
    center K L ≤ LieAlgebra.InvariantForm.orthogonal B hinv (derivedSeries K L 1) := by
  intro z hz
  rw [LieAlgebra.InvariantForm.mem_orthogonal]
  intro d hd
  rw [LieModule.mem_maxTrivSubmodule] at hz
  refine derivedSeries_one_le_ker (B.flip z) (fun x y ↦ ?_) hd
  rw [LinearMap.BilinForm.flip_apply, hinv, hz x, map_zero, neg_zero]

/-- The orthogonal complement of the derived ideal for a right-separating invariant form
is the centre. -/
theorem orthogonal_derivedSeries_one_eq_center (B : LinearMap.BilinForm K L)
    (hB : B.SeparatingRight) (hinv : B.lieInvariant L) :
    LieAlgebra.InvariantForm.orthogonal B hinv (derivedSeries K L 1) = center K L := by
  refine le_antisymm ?_ (center_le_orthogonal_derivedSeries_one B hinv)
  intro z hz
  rw [LieAlgebra.InvariantForm.mem_orthogonal] at hz
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  apply hB
  intro y
  have hxy : ⁅x, y⁆ ∈ derivedSeries K L 1 :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact neg_eq_zero.mp ((hinv x y z).symm.trans (hz _ hxy))

/-- If the ideals `I` and `J` commute, `⁅I, J⁆ = 0`, then `⁅I, I⁆` is orthogonal to `J` for every
invariant form: `B Z ⁅X, Y⁆ = -B ⁅X, Z⁆ Y = 0` for `X, Y ∈ I` and `Z ∈ J`. -/
theorem lie_le_orthogonal_of_lie_eq_bot (B : LinearMap.BilinForm K L) (hinv : B.lieInvariant L)
    {I J : LieIdeal K L} (hIJ : ⁅I, J⁆ = ⊥) :
    ⁅I, I⁆ ≤ LieAlgebra.InvariantForm.orthogonal B hinv J := by
  rw [LieSubmodule.lie_le_iff]
  intro x hx y _
  rw [LieAlgebra.InvariantForm.mem_orthogonal]
  intro z hz
  rw [← neg_eq_zero, ← hinv x z y, (LieSubmodule.lie_eq_bot_iff _ _).mp hIJ x hx z hz,
    map_zero, LinearMap.zero_apply]

/-- A non-abelian atom `I` of the ideals is orthogonal, for every invariant form, to each ideal
`J` meeting it trivially. In particular distinct simple ideals of a Lie algebra are orthogonal for
every invariant form. -/
theorem le_orthogonal_of_isAtom (B : LinearMap.BilinForm K L) (hinv : B.lieInvariant L)
    {I J : LieIdeal K L} (hI : IsAtom I) (hIab : ¬IsLieAbelian I) (hIJ : Disjoint I J) :
    I ≤ LieAlgebra.InvariantForm.orthogonal B hinv J := by
  rw [← lie_eq_self_of_isAtom_of_nonabelian I hI hIab]
  exact lie_le_orthogonal_of_lie_eq_bot B hinv
    (le_bot_iff.mp ((LieSubmodule.lie_le_inf I J).trans hIJ.le_bot))

/-- In a semisimple Lie algebra distinct atoms of the ideals, the simple ideals, are orthogonal
for every invariant form. -/
theorem le_orthogonal_of_isAtom_of_ne [LieAlgebra.IsSemisimple K L] (B : LinearMap.BilinForm K L)
    (hinv : B.lieInvariant L) {I J : LieIdeal K L} (hI : IsAtom I) (hJ : IsAtom J) (hIJ : I ≠ J) :
    I ≤ LieAlgebra.InvariantForm.orthogonal B hinv J :=
  le_orthogonal_of_isAtom B hinv hI (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)
    (hI.disjoint_of_ne hJ hIJ)

end LinearMap.BilinForm

namespace TauCeti.LieModule

/-! ### The submodule of invariant symmetric forms -/

section CommRing

variable (R L M : Type*) [CommRing R] [LieRing L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- The invariant symmetric bilinear forms on a Lie module `M`: the forms `Φ` with
`Φ ⁅x, y⁆ z = -Φ y ⁅x, z⁆` and `Φ y z = Φ z y`. -/
def invariantForms : Submodule R (LinearMap.BilinForm R M) where
  carrier := {Φ | Φ.lieInvariant L ∧ Φ.IsSymm}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, LinearMap.BilinForm.isSymm_zero⟩
  add_mem' {Φ Ψ} hΦ hΨ :=
    ⟨fun x y z ↦ by simp only [LinearMap.add_apply, hΦ.1 x y z, hΨ.1 x y z, neg_add],
      hΦ.2.add hΨ.2⟩
  smul_mem' c Φ hΦ := ⟨fun x y z ↦ by simp [hΦ.1 x y z], hΦ.2.smul c⟩

variable {R L M} in
@[simp]
theorem mem_invariantForms_iff {Φ : LinearMap.BilinForm R M} :
    Φ ∈ invariantForms R L M ↔ Φ.lieInvariant L ∧ Φ.IsSymm :=
  Iff.rfl

variable [LieAlgebra R L] [_root_.LieModule R L M]

/-- The trace form of a Lie module `M` is an invariant symmetric form on the Lie algebra `L`. For
`M = L` this is the Killing form `killingForm R L`. -/
theorem traceForm_mem_invariantForms :
    _root_.LieModule.traceForm R L M ∈ invariantForms R L L :=
  ⟨_root_.LieModule.traceForm_lieInvariant R L M,
    LinearMap.BilinForm.isSymm_iff.mpr (_root_.LieModule.traceForm_isSymm R L M)⟩

/-- Invariant symmetric forms lie in the maximal trivial submodule of the space of bilinear forms,
which consists of the invariant forms by `LinearMap.BilinForm.lieInvariant_iff`. -/
theorem invariantForms_le_maxTrivSubmodule :
    invariantForms R L M ≤
      (_root_.LieModule.maxTrivSubmodule R L (LinearMap.BilinForm R M)).toSubmodule :=
  fun Φ hΦ ↦ Φ.lieInvariant_iff.mp hΦ.1

end CommRing

/-! ### Invariant forms on an irreducible module -/

section IsAlgClosed

variable {K L M : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [_root_.LieModule K L M]
variable [FiniteDimensional K M] [_root_.LieModule.IsIrreducible K L M]

variable (K L M) in
/-- **The invariant bilinear forms on a finite-dimensional irreducible Lie module over an
algebraically closed field form a space of dimension at most one.** Here the invariant forms are
described as the maximal trivial submodule of the space of bilinear forms, as in
`LinearMap.BilinForm.lieInvariant_iff`. -/
theorem finrank_maxTrivSubmodule_bilinForm_le_one :
    finrank K (_root_.LieModule.maxTrivSubmodule K L (LinearMap.BilinForm K M)) ≤ 1 := by
  have _i := isIrreducible_dual (K := K) (L := L) (M := M)
  rw [(_root_.LieModule.maxTrivLinearMapEquivLieModuleHom (R := K) (L := L) (M := M)
    (N := Dual K M)).finrank_eq]
  exact finrank_lieModuleHom_le_one K L

/-- **Invariant bilinear forms on a finite-dimensional irreducible Lie module over an algebraically
closed field are proportional**: every invariant form is a scalar multiple of any nonzero one. -/
theorem exists_eq_smul_of_lieInvariant {Φ Ψ : LinearMap.BilinForm K M} (hΦ : Φ.lieInvariant L)
    (hΨ : Ψ.lieInvariant L) (hΨ0 : Ψ ≠ 0) : ∃ c : K, Φ = c • Ψ := by
  apply LinearMap.BilinForm.exists_eq_smul_of_lieInvariant_of_isIrreducible
    (hB := hΨ0) (hBL := hΨ) (hΨ := hΦ)
  intro f
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_apply_eq_smul K L M f
  exact ⟨c, by ext m; simpa using (hc m)⟩

variable (K L M) in
/-- The invariant symmetric bilinear forms on a finite-dimensional irreducible Lie module over an
algebraically closed field form a space of dimension at most one. -/
theorem finrank_invariantForms_le_one : finrank K (invariantForms K L M) ≤ 1 :=
  (Submodule.finrank_mono (R := K) (M := LinearMap.BilinForm K M)
    (invariantForms_le_maxTrivSubmodule K L M)).trans
    (finrank_maxTrivSubmodule_bilinForm_le_one K L M)

/-- On a finite-dimensional irreducible Lie module over an algebraically closed field, the
invariant symmetric bilinear forms are the line spanned by any nonzero one. -/
theorem invariantForms_eq_span_singleton {Ψ : LinearMap.BilinForm K M}
    (hΨ : Ψ ∈ invariantForms K L M) (hΨ0 : Ψ ≠ 0) : invariantForms K L M = K ∙ Ψ := by
  refine le_antisymm (fun Φ hΦ ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ)
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_lieInvariant hΦ.1 hΨ.1 hΨ0
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self Ψ)

end IsAlgClosed

end TauCeti.LieModule
