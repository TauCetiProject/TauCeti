/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
-- Mathlib does not expose the finite-set definition needed for scalar invariance.
import all Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.Submodule.Prod.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.SesquilinearForm.Rank

/-!
# Definiteness and the signature of a quadratic form

This file characterizes positive and negative semidefiniteness by the vanishing of the
opposite index of inertia. It also characterizes positive-definiteness by the negative
index and the radical. These are convenient consequences of Sylvester's law of inertia which
complement Mathlib's definitions of `QuadraticMap.PosDef`, `sigPos`, and `sigNeg`.

It also proves that restriction to a subspace cannot increase either index of inertia, that an
orthogonal family of vectors of positive (or negative) square bounds the corresponding index, that
quotienting a quadratic form by its radical preserves both indices, and that multiplication by a
positive scalar preserves both indices while multiplication by a negative scalar exchanges them; a
form which a linear automorphism negates has equal indices.
Finally, both indices are additive under orthogonal products and over complementary
polar-orthogonal subspaces (in particular over `W` and `W^⊥` when a reflexive bilinear form is
nondegenerate on `W`), restriction to a subspace of codimension `c` lowers each index by at most
`c`, and an orthogonal family of vectors of positive (negative) square has at most as many members
as the positive (negative) index.

## Main results

* `QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero`: on a finite module over a linearly ordered
  commutative ring whose order is compatible with addition and multiplication
  (`IsStrictOrderedRing`), nonnegativity is characterized by vanishing negative index of inertia.
* `QuadraticForm.forall_nonpos_iff_sigPos_eq_zero`: on a finite module over a linearly ordered
  commutative ring whose order is compatible with addition and multiplication
  (`IsStrictOrderedRing`), nonpositivity is characterized by vanishing positive index of inertia.
* `QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef` and
  `QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef`: a definite subspace of dimension
  the corresponding index of inertia exists, without finite-dimensionality.
* `QuadraticForm.finrank_le_sigPos_of_posDef` and `QuadraticForm.finrank_le_sigNeg_of_negDef`: the
  `finrank` of a positive (negative) definite submodule is at most the positive (negative) index of
  inertia, as soon as it is at most the `finrank` of the module, which need not be finite.
* `QuadraticForm.sigPos_eq_zero_of_not_finite` and `QuadraticForm.sigNeg_eq_zero_of_not_finite`:
  both indices of inertia vanish when the space is not finite.
* `QuadraticForm.sigPos_restrict_le`: restriction to a subspace cannot increase the
  positive index of inertia.
* `QuadraticForm.sigNeg_restrict_le`: restriction to a subspace cannot increase the
  negative index of inertia.
* `QuadraticForm.card_le_sigPos_of_isOrthoᵢ` and `QuadraticForm.card_le_sigNeg_of_isOrthoᵢ`: a
  family of pairwise orthogonal vectors of positive (resp. negative) square bounds the positive
  (resp. negative) index of inertia from below.
* `QuadraticForm.sigPos_smul_of_pos` and `QuadraticForm.sigNeg_smul_of_pos`: positive scaling
  preserves both indices.
* `QuadraticForm.sigPos_smul_of_neg` and `QuadraticForm.sigNeg_smul_of_neg`: negative scaling
  exchanges the two indices.
* `QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg`: a form negated by a linear automorphism has
  equal indices of inertia.
* `QuadraticForm.sigNeg_eq_sigPos_of_isCompl`: a form vanishing on two complementary submodules
  has equal indices of inertia.
* `QuadraticForm.sigPos_lift_radical`: quotienting by the radical preserves the positive
  index of inertia.
* `QuadraticForm.sigNeg_lift_radical`: quotienting by the radical preserves the negative
  index of inertia.
* `QuadraticForm.sigPos_lift` and `QuadraticForm.sigNeg_lift`: more generally, quotienting by any
  subspace of the radical preserves both indices of inertia.
* `QuadraticForm.sigPos_comp_of_surjective` and `QuadraticForm.sigNeg_comp_of_surjective`: pulling
  a form back along a surjective linear map preserves both indices of inertia.
* `QuadraticForm.sigPos_prod` and `QuadraticForm.sigNeg_prod`: the indices of
  inertia are additive under orthogonal products.
* `QuadraticForm.posDef_of_sigPos_eq_finrank`: in finite dimension, a positive index equal
  to the dimension implies positive-definiteness.
* `QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot`: positive-definiteness
  is characterized by vanishing negative index and trivial radical.
* `QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank`: in finite dimension, the positive
  index minus the negative index equals the dimension exactly for positive-definite forms.
* `QuadraticForm.sigPos_add_sigNeg_of_nondegenerate`: the two indices of inertia of a
  nondegenerate quadratic form add up to the dimension.
* `Matrix.sigPos_add_sigNeg_toQuadraticForm'`: the two indices of inertia of the quadratic form
  of a symmetric matrix add up to its rank.
* `QuadraticForm.sigPos_eq_finrank_of_posDef`: over a linearly ordered commutative ring, a
  positive-definite form has positive index of inertia the `finrank` of the module.
* `QuadraticForm.sigPos_eq_zero_of_nonpos`: over a nontrivial linearly ordered commutative ring, a
  nonpositive form has positive index of inertia `0`.
* `QuadraticForm.sigNeg_eq_zero_of_nonneg` and `QuadraticForm.sigNeg_eq_zero_of_posDef`: over a
  nontrivial linearly ordered commutative ring whose order is compatible with addition, a
  nonnegative (in particular a positive-definite) form has negative index of inertia `0`.
* `QuadraticForm.sigPos_eq_finrank_of_codisjoint` and
  `QuadraticForm.sigNeg_eq_finrank_of_codisjoint`:
  a nondegenerate form vanishing on two subspaces `A` and `B` spanning the space has both indices of
  inertia equal to `dim A`. If the space is not finite, both sides are `0` by convention.
* `QuadraticForm.sigPos_eq_finrank_of_codisjoint_of_posDef` and
  `QuadraticForm.sigNeg_eq_finrank_of_codisjoint_of_negDef`: on a finite module over a linearly
  ordered commutative ring (with order-compatible addition in the negative case), a form which is
  positive (negative) definite on `A` and nonpositive (nonnegative) on a submodule `B` which
  together with `A` spans the module has positive (negative) index of inertia the `finrank` of `A`.
* `QuadraticForm.sigPos_eq_finrank_of_le_range` and `QuadraticForm.sigNeg_eq_finrank_of_le_range`:
  the same over a linearly ordered commutative domain (with order-compatible addition in the
  negative case), for a form which is positive (negative) definite and nonpositive (nonnegative) on
  the preimages, under a linear map, of two submodules of its range whose `finrank`s add up to that
  of `M`. If `M` has infinite rank, both sides are `0` by convention.
* `QuadraticForm.sigPos_le_sigPos_restrict_add` and `QuadraticForm.sigNeg_le_sigNeg_restrict_add`:
  over a linearly ordered commutative domain, restriction to a submodule `W` lowers each index of
  inertia by at most `finrank M - finrank W`, the codimension of `W` in a finite-dimensional space.
* `QuadraticForm.sigPos_eq_add_of_isCompl` and `QuadraticForm.sigNeg_eq_add_of_isCompl`: the
  indices of inertia are additive over two complementary polar-orthogonal subspaces.
* `QuadraticForm.sigPos_eq_sigPos_restrict_add_of_orthogonal_le`,
  `QuadraticForm.sigNeg_eq_sigNeg_restrict_add_of_orthogonal_le` and
  `QuadraticForm.sigPos_sub_sigNeg_restrict_of_orthogonal_le`: restriction to a subspace containing
  its own polar-orthogonal lowers both indices of inertia by the difference of the two
  dimensions (`finrank`), which is its codimension when the space is finite-dimensional, and keeps
  the signature (the algebraic form of Novikov additivity). Otherwise both indices are `0` by
  convention.
* `LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal` and
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_eq_add_restrict_orthogonal`: for a reflexive form
  nondegenerate on `W`, the indices of inertia of `W` and `W^⊥` add up.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_neg` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_pos`: the indices of inertia of a line
  spanned by a vector of negative or positive square.
* `LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho` and
  `LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho`: an orthogonal family of
  vectors of positive (negative) square has at most `sigPos` (`sigNeg`) members.
* `LinearMap.BilinForm.sigPos_eq_ncard_of_toMatrix_eq_diagonal` and
  `LinearMap.BilinForm.sigNeg_eq_ncard_of_toMatrix_eq_diagonal`: a form whose Gram matrix in some
  basis is `diagonal w` has as many positive (negative) squares as `w` has positive (negative)
  entries.
* `QuadraticForm.sigNeg_weightedSumSquares_ite_lt`: the Morse normal form
  `-x₀² - ⋯ - x_{r-1}² + x_r² + ⋯ + x_{r+q-1}²` has negative index of inertia `r`.
* `LinearMap.BilinForm.sign_det_toMatrix_eq_neg_one_pow_sigNeg`: over a linearly ordered field,
  the Gram determinant of a symmetric nondegenerate form has sign `(-1) ^ sigNeg` in every basis.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Finset QuadraticMap

namespace QuadraticForm

section CommRing

variable {R M : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]

/-- If a linear automorphism `e` negates a quadratic form, `Q (e v) = -Q v`, then `Q` and `-Q` are
equivalent, so the two indices of inertia of `Q` agree. For example, the real part of a complex
quadratic form is negated by multiplication by `I`. -/
theorem sigNeg_eq_sigPos_of_comp_eq_neg (Q : _root_.QuadraticForm R M) (e : M ≃ₗ[R] M)
    (he : ∀ v, Q (e v) = -Q v) : sigNeg Q = sigPos Q := by
  rw [← sigPos_neg]
  exact (QuadraticMap.Equivalent.sigPos_eq ⟨⟨e, fun v ↦ by simp [he]⟩⟩).symm

/-- A quadratic form vanishing on two complementary submodules `A` and `B` has equal indices of
inertia: the automorphism `a + b ↦ a - b` negates it, since `Q (a + b)` is the polar pairing of
`a` and `b`. -/
theorem sigNeg_eq_sigPos_of_isCompl (Q : _root_.QuadraticForm R M) {A B : Submodule R M}
    (hAB : IsCompl A B) (hA : Q.IsTotallyIsotropic A) (hB : Q.IsTotallyIsotropic B) :
    sigNeg Q = sigPos Q := by
  let e : M ≃ₗ[R] M := (Submodule.prodEquivOfIsCompl A B hAB).symm ≪≫ₗ
    (LinearEquiv.refl R A).prodCongr (LinearEquiv.neg R) ≪≫ₗ Submodule.prodEquivOfIsCompl A B hAB
  refine sigNeg_eq_sigPos_of_comp_eq_neg Q e fun v ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl A B hAB).surjective v
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearEquiv.neg_apply, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_neg]
  rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_neg, polar_neg_right]
  simp [hA.apply_eq_zero a.property, hB.apply_eq_zero b.property]

/-- **A positive-definite subspace of dimension the positive index of inertia exists.** This is
Mathlib's `exists_finrank_eq_sigPos_and_posDef` without the finite-dimensionality assumption. -/
theorem exists_submodule_finrank_eq_sigPos_and_posDef (Q : _root_.QuadraticForm R M) :
    ∃ V : Submodule R M, Module.finrank R V = sigPos Q ∧ (Q.restrict V).PosDef := by
  classical
  unfold sigPos
  generalize_proofs h
  exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2

/-- **A negative-definite subspace of dimension the negative index of inertia exists.** -/
theorem exists_submodule_finrank_eq_sigNeg_and_negDef (Q : _root_.QuadraticForm R M) :
    ∃ V : Submodule R M, Module.finrank R V = sigNeg Q ∧ ((-Q).restrict V).PosDef :=
  exists_submodule_finrank_eq_sigPos_and_posDef (-Q)

/-- On a zero-dimensional space the positive index of inertia is `0`. -/
theorem sigPos_eq_zero_of_finrank_eq_zero (Q : _root_.QuadraticForm R M)
    (h : Module.finrank R M = 0) : sigPos Q = 0 :=
  Nat.le_zero.mp ((sigPos_le_finrank Q).trans_eq h)

/-- On a zero-dimensional space the negative index of inertia is `0`. -/
theorem sigNeg_eq_zero_of_finrank_eq_zero (Q : _root_.QuadraticForm R M)
    (h : Module.finrank R M = 0) : sigNeg Q = 0 :=
  sigPos_eq_zero_of_finrank_eq_zero (-Q) h

/-- The `finrank` of a positive-definite submodule is at most the positive index of inertia, as soon
as it is at most the `finrank` of the module. Mathlib's `le_sigPos_of_posDef` derives that bound
from finiteness of the module. -/
theorem finrank_le_sigPos_of_posDef {Q : _root_.QuadraticForm R M} {V : Submodule R M}
    (hV : (Q.restrict V).PosDef) (hVM : Module.finrank R V ≤ Module.finrank R M) :
    Module.finrank R V ≤ sigPos Q := by
  classical
  unfold sigPos
  exact Finset.le_max' _ _ <| Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hVM, V, rfl, hV⟩

/-- The `finrank` of a negative-definite submodule is at most the negative index of inertia, as soon
as it is at most the `finrank` of the module. Mathlib's `le_sigNeg_of_negDef` derives that bound
from finiteness of the module. -/
theorem finrank_le_sigNeg_of_negDef {Q : _root_.QuadraticForm R M} {V : Submodule R M}
    (hV : ((-Q).restrict V).PosDef) (hVM : Module.finrank R V ≤ Module.finrank R M) :
    Module.finrank R V ≤ sigNeg Q := by
  rw [← sigPos_neg]
  exact finrank_le_sigPos_of_posDef hV hVM

/-- A positive-definite quadratic form has positive index of inertia the `finrank` of the
module. -/
theorem sigPos_eq_finrank_of_posDef {Q : _root_.QuadraticForm R M} (hQ : Q.PosDef) :
    sigPos Q = Module.finrank R M := by
  refine le_antisymm (sigPos_le_finrank Q) ?_
  have h := finrank_le_sigPos_of_posDef (hQ.restrict ⊤) (finrank_top R M).le
  rwa [finrank_top] at h

/-- Over a nontrivial linearly ordered commutative ring, a nonpositive quadratic form has vanishing
positive index of inertia. -/
theorem sigPos_eq_zero_of_nonpos [Nontrivial R] {Q : _root_.QuadraticForm R M}
    (hQ : ∀ x, Q x ≤ 0) : sigPos Q = 0 := by
  obtain ⟨V, hV, hpos⟩ := exists_submodule_finrank_eq_sigPos_and_posDef Q
  have hbot : V = ⊥ := (Submodule.eq_bot_iff V).2 fun x hx ↦
    (Submodule.mk_eq_zero V hx).1 <| (hpos.le_zero_iff (x := ⟨x, hx⟩)).1 <| by
      simpa only [QuadraticMap.restrict_apply] using hQ x
  rw [← hV, hbot, finrank_bot]

/-- The zero quadratic form over a nontrivial ring has positive index of inertia zero. -/
@[simp]
theorem sigPos_zero [Nontrivial R] : sigPos (0 : _root_.QuadraticForm R M) = 0 :=
  sigPos_eq_zero_of_nonpos fun _ ↦ le_rfl

/-- The zero quadratic form over a nontrivial ring has negative index of inertia zero. -/
@[simp]
theorem sigNeg_zero [Nontrivial R] : sigNeg (0 : _root_.QuadraticForm R M) = 0 := by
  rw [← sigPos_neg, neg_zero, sigPos_zero]

/-- Over a nontrivial linearly ordered commutative ring whose order is compatible with addition, a
nonnegative quadratic form has vanishing negative index of inertia. -/
theorem sigNeg_eq_zero_of_nonneg [Nontrivial R] [IsOrderedAddMonoid R]
    {Q : _root_.QuadraticForm R M} (hQ : ∀ x, 0 ≤ Q x) : sigNeg Q = 0 := by
  rw [← sigPos_neg]
  exact sigPos_eq_zero_of_nonpos fun x ↦ by simpa only [neg_apply, neg_nonpos] using hQ x

/-- Over a nontrivial linearly ordered commutative ring whose order is compatible with addition, a
positive-definite quadratic form has vanishing negative index of inertia. -/
theorem sigNeg_eq_zero_of_posDef [Nontrivial R] [IsOrderedAddMonoid R]
    {Q : _root_.QuadraticForm R M} (hQ : Q.PosDef) : sigNeg Q = 0 :=
  sigNeg_eq_zero_of_nonneg hQ.nonneg

/-- **Sylvester's law of inertia for a definite splitting.** If a quadratic form on a finite module
is positive definite on a submodule `A` and nonpositive on a submodule `B` which together with `A`
spans the module, its positive index of inertia is the `finrank` of `A`. -/
theorem sigPos_eq_finrank_of_codisjoint_of_posDef [Module.Finite R M]
    (Q : _root_.QuadraticForm R M) {A B : Submodule R M} (hAB : Codisjoint A B)
    (hA : (Q.restrict A).PosDef) (hB : ∀ x ∈ B, Q x ≤ 0) :
    sigPos Q = Module.finrank R A := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R M
    rw [Subsingleton.elim A ⊤, finrank_top]
    exact sigPos_eq_finrank_of_posDef fun x hx ↦ (hx (Subsingleton.elim x 0)).elim
  have hdisj : Disjoint A B := Submodule.disjoint_def.2 fun x hxA hxB ↦
    (Submodule.mk_eq_zero A hxA).1 <| (hA.le_zero_iff (x := ⟨x, hxA⟩)).1 <| by
      simpa only [QuadraticMap.restrict_apply] using hB x hxB
  have hcompl : IsCompl A B := ⟨hdisj, hAB⟩
  have := Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective hcompl)
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  refine le_antisymm ?_ (le_sigPos_of_posDef Q hA)
  rw [← hV]
  -- The projection onto `A` along `B` is injective on a positive-definite submodule.
  refine LinearMap.finrank_le_finrank_of_injective
    (f := A.projectionOnto B hcompl ∘ₗ V.subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hpos.le_zero_iff.mp ?_
  rw [QuadraticMap.restrict_apply]
  exact hB v ((Submodule.projectionOnto_apply_eq_zero_iff hcompl).1 hv)

/-- **Sylvester's law of inertia for a definite splitting.** If a quadratic form on a finite module
is negative definite on a submodule `A` and nonnegative on a submodule `B` which together with `A`
spans the module, its negative index of inertia is the `finrank` of `A`. -/
theorem sigNeg_eq_finrank_of_codisjoint_of_negDef [Module.Finite R M] [IsOrderedAddMonoid R]
    (Q : _root_.QuadraticForm R M) {A B : Submodule R M} (hAB : Codisjoint A B)
    (hA : ((-Q).restrict A).PosDef) (hB : ∀ x ∈ B, 0 ≤ Q x) :
    sigNeg Q = Module.finrank R A := by
  rw [← sigPos_neg]
  exact sigPos_eq_finrank_of_codisjoint_of_posDef (-Q) hAB hA fun x hx ↦ by
    simpa only [neg_apply, neg_nonpos] using hB x hx

section IsDomain

variable [IsDomain R]

/-- Restricting a quadratic form over a linearly ordered commutative domain to a submodule `W`
lowers its positive index by at most the difference `finrank R M - finrank R W`. On a
finite-dimensional vector space this is the codimension of `W`. If `M` has infinite rank, its
positive index is `0` by convention. -/
theorem sigPos_le_sigPos_restrict_add (Q : _root_.QuadraticForm R M) (W : Submodule R M) :
    sigPos Q ≤ sigPos (Q.restrict W) + (Module.finrank R M - Module.finrank R W) := by
  rcases le_or_gt Cardinal.aleph0 (Module.rank R M) with hM | hM
  · have := sigPos_le_finrank Q
    rw [Module.finrank, Cardinal.toNat_apply_of_aleph0_le hM] at this
    omega
  have hlt (V : Submodule R M) : Module.rank R V < Cardinal.aleph0 := V.rank_le.trans_lt hM
  have hle (V : Submodule R M) : Module.finrank R V ≤ Module.finrank R M :=
    Cardinal.toNat_le_toNat V.rank_le hM
  obtain ⟨P, hPdim, hP⟩ := exists_submodule_finrank_eq_sigPos_and_posDef Q
  have hdim : Module.finrank R ↥(P ⊔ W) + Module.finrank R ↥(P ⊓ W) =
      Module.finrank R P + Module.finrank R W := by
    simpa only [Module.finrank, Cardinal.toNat_add (hlt _) (hlt _)] using
      congrArg Cardinal.toNat (Submodule.rank_sup_add_rank_inf_eq P W)
  have hpos : ((Q.restrict W).restrict (P.comap W.subtype)).PosDef :=
    posDef_restrict_iff.2 fun x hx hx0 ↦ by
      rw [QuadraticMap.restrict_apply]
      exact posDef_restrict_iff.1 hP x (Submodule.mem_comap.1 hx)
        fun h ↦ hx0 (Submodule.coe_eq_zero.1 h)
  have hcomap := Submodule.finrank_comap_subtype P W
  have hinf : Module.finrank R ↥(P ⊓ W) ≤ Module.finrank R W :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono inf_le_right) (hlt W)
  have hW := finrank_le_sigPos_of_posDef hpos (hcomap.trans_le hinf)
  have := hle (P ⊔ W)
  have := hle W
  omega

/-- Restricting a quadratic form over a linearly ordered commutative domain to a submodule `W`
lowers its negative index by at most the difference `finrank R M - finrank R W`. On a
finite-dimensional vector space this is the codimension of `W`. If `M` has infinite rank, its
negative index is `0` by convention. -/
theorem sigNeg_le_sigNeg_restrict_add (Q : _root_.QuadraticForm R M) (W : Submodule R M) :
    sigNeg Q ≤ sigNeg (Q.restrict W) + (Module.finrank R M - Module.finrank R W) := by
  have hneg : (-Q).restrict W = -(Q.restrict W) := by
    ext x
    simp only [QuadraticMap.restrict_apply, neg_apply]
  simpa only [hneg, sigPos_neg] using sigPos_le_sigPos_restrict_add (-Q) W

/-- **Sylvester's law of inertia through a linear map.** Let `U : M → N` be a linear map of modules
over a linearly ordered commutative domain, and let `R₊`, `R₋` be submodules of its range whose
`finrank`s add up to that of `M`. If a quadratic form on `M` is positive definite on the vectors
sent into `R₊` and nonpositive on those sent into `R₋`, its positive index is the `finrank` of `R₊`.
The two sign conditions force `U` to be injective and `R₊`, `R₋` to be independent. If `M` has
infinite rank, both sides are `0` by convention. -/
theorem sigPos_eq_finrank_of_le_range {N : Type*} [AddCommGroup N] [Module R N]
    (Q : _root_.QuadraticForm R M) {U : M →ₗ[R] N} {Rp Rm : Submodule R N}
    (hp : Rp ≤ U.range) (hm : Rm ≤ U.range)
    (hdim : Module.finrank R M = Module.finrank R Rp + Module.finrank R Rm)
    (hpos : ∀ v, U v ∈ Rp → v ≠ 0 → 0 < Q v) (hneg : ∀ v, U v ∈ Rm → Q v ≤ 0) :
    sigPos Q = Module.finrank R Rp := by
  -- A nonzero vector in the kernel would be sent into both, so that `0 < Q v ≤ 0`.
  have hU : Function.Injective U := (injective_iff_map_eq_zero U).2 fun v hv ↦
    by_contra fun h0 ↦ (hpos v (by simp [hv]) h0).not_ge (hneg v (by simp [hv]))
  have hfp := (Submodule.comap_equiv_self_of_inj_of_le hU hp).finrank_eq
  have hfm := (Submodule.comap_equiv_self_of_inj_of_le hU hm).finrank_eq
  have hposDef : (Q.restrict (Rp.comap U)).PosDef :=
    posDef_restrict_iff.2 fun v hv hv0 ↦ hpos v (Submodule.mem_comap.1 hv) hv0
  have hlower := finrank_le_sigPos_of_posDef hposDef (by omega)
  have hupper := sigPos_le_sigPos_restrict_add Q (Rm.comap U)
  rw [sigPos_eq_zero_of_nonpos (Q := Q.restrict (Rm.comap U)) fun v ↦ by
    simpa only [QuadraticMap.restrict_apply] using hneg v (Submodule.mem_comap.1 v.property)]
    at hupper
  omega

/-- **Sylvester's law of inertia through a linear map.** Let `U : M → N` be a linear map of modules
over a linearly ordered commutative domain whose order is compatible with addition, and let `R₋`,
`R₊` be submodules of its range whose `finrank`s add up to that of `M`. If a quadratic form on `M`
is negative definite on the vectors sent into `R₋` and nonnegative on those sent into `R₊`, its
negative index is the `finrank` of `R₋`. The two sign conditions force `U` to be injective and `R₋`,
`R₊` to be independent. If `M` has infinite rank, both sides are `0` by convention. -/
theorem sigNeg_eq_finrank_of_le_range [IsOrderedAddMonoid R]
    {N : Type*} [AddCommGroup N] [Module R N]
    (Q : _root_.QuadraticForm R M) {U : M →ₗ[R] N} {Rm Rp : Submodule R N}
    (hm : Rm ≤ U.range) (hp : Rp ≤ U.range)
    (hdim : Module.finrank R M = Module.finrank R Rm + Module.finrank R Rp)
    (hneg : ∀ v, U v ∈ Rm → v ≠ 0 → Q v < 0) (hpos : ∀ v, U v ∈ Rp → 0 ≤ Q v) :
    sigNeg Q = Module.finrank R Rm := by
  rw [← sigPos_neg]
  exact sigPos_eq_finrank_of_le_range (-Q) hm hp hdim
    (fun v hv h0 ↦ by simpa only [neg_apply, neg_pos] using hneg v hv h0)
    fun v hv ↦ by simpa only [neg_apply, neg_nonpos] using hpos v hv

end IsDomain

variable [IsStrictOrderedRing R]

/-- A quadratic form on a finite module over a linearly ordered commutative ring whose order is
compatible with addition and multiplication (`IsStrictOrderedRing`) is nonnegative exactly when its
negative index of inertia vanishes. -/
theorem forall_nonneg_iff_sigNeg_eq_zero [Module.Finite R M] (Q : _root_.QuadraticForm R M) :
    (∀ x, 0 ≤ Q x) ↔ sigNeg Q = 0 := by
  refine ⟨sigNeg_eq_zero_of_nonneg, fun hsig x ↦ ?_⟩
  by_contra! hx
  have hneg : 0 < (-Q) x := by rwa [neg_apply, neg_pos]
  -- The line through `x` is negative definite, so its `finrank` vanishes and `x` is torsion.
  have hrank : Module.finrank R (Submodule.span R {x}) = 0 :=
    Nat.le_zero.1 ((le_sigNeg_of_negDef Q (posDef_restrict_span_singleton hneg)).trans_eq hsig)
  obtain ⟨a, ha, hax⟩ :=
    Module.finrank_eq_zero_iff.1 hrank ⟨x, Submodule.mem_span_singleton_self x⟩
  have hax' : a • x = 0 := by
    simpa only [Submodule.coe_smul, Submodule.coe_zero] using congrArg Subtype.val hax
  have h : Q (a • x) = 0 := by rw [hax', map_zero]
  rw [QuadraticMap.map_smul, smul_eq_mul] at h
  exact (mul_neg_of_pos_of_neg (mul_self_pos.2 ha) hx).ne h

/-- A quadratic form on a finite module over a linearly ordered commutative ring whose order is
compatible with addition and multiplication (`IsStrictOrderedRing`) is nonpositive exactly when its
positive index of inertia vanishes. -/
theorem forall_nonpos_iff_sigPos_eq_zero [Module.Finite R M] (Q : _root_.QuadraticForm R M) :
    (∀ x, Q x ≤ 0) ↔ sigPos Q = 0 := by
  simpa only [neg_apply, neg_nonneg, sigNeg_neg] using forall_nonneg_iff_sigNeg_eq_zero (-Q)

/-- Multiplication by a positive scalar preserves the positive index of inertia. -/
@[simp]
theorem sigPos_smul_of_pos (Q : _root_.QuadraticForm R M) {a : R} (ha : 0 < a) :
    sigPos (a • Q) = sigPos Q := by
  classical
  unfold sigPos
  congr 1
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, U, hU, hpos⟩
    exact ⟨hr, U, hU, (QuadraticMap.posDef_smul_iff_of_pos (Q.restrict U) ha).mp hpos⟩
  · rintro ⟨hr, U, hU, hpos⟩
    exact ⟨hr, U, hU, (QuadraticMap.posDef_smul_iff_of_pos (Q.restrict U) ha).mpr hpos⟩

/-- Multiplication by a positive scalar preserves the negative index of inertia. -/
@[simp]
theorem sigNeg_smul_of_pos (Q : _root_.QuadraticForm R M) {a : R} (ha : 0 < a) :
    sigNeg (a • Q) = sigNeg Q := by
  calc
    sigNeg (a • Q) = sigPos (-(a • Q)) := (sigPos_neg (Q := a • Q)).symm
    _ = sigPos (a • (-Q)) := by rw [smul_neg]
    _ = sigPos (-Q) := sigPos_smul_of_pos (-Q) ha
    _ = sigNeg Q := sigPos_neg

/-- Multiplication by a negative scalar exchanges the positive and negative indices of inertia. -/
@[simp]
theorem sigPos_smul_of_neg (Q : _root_.QuadraticForm R M) {a : R} (ha : a < 0) :
    sigPos (a • Q) = sigNeg Q := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have hform : a • Q = (-a) • (-Q) := by simp
  rw [hform, sigPos_smul_of_pos (-Q) hpos, sigPos_neg]

/-- Multiplication by a negative scalar exchanges the negative and positive indices of inertia. -/
@[simp]
theorem sigNeg_smul_of_neg (Q : _root_.QuadraticForm R M) {a : R} (ha : a < 0) :
    sigNeg (a • Q) = sigPos Q := by
  have hpos : 0 < -a := neg_pos.mpr ha
  calc
    sigNeg (a • Q) = sigPos (-(a • Q)) := (sigPos_neg (Q := a • Q)).symm
    _ = sigPos ((-a) • Q) := congrArg sigPos (neg_smul a Q).symm
    _ = sigPos Q := sigPos_smul_of_pos Q hpos

end CommRing

section Field

variable {K M : Type*} [Field K] [LinearOrder K] [AddCommGroup M] [Module K M]

/-- In a space that is not finite, the positive index of inertia is `0`, since it is at most the
dimension, which is `0` by convention. -/
theorem sigPos_eq_zero_of_not_finite (Q : _root_.QuadraticForm K M)
    (h : ¬Module.Finite K M) : sigPos Q = 0 :=
  Nat.le_zero.mp ((sigPos_le_finrank Q).trans_eq (Module.finrank_of_not_finite h))

/-- In a space that is not finite, the negative index of inertia is `0`. -/
theorem sigNeg_eq_zero_of_not_finite (Q : _root_.QuadraticForm K M)
    (h : ¬Module.Finite K M) : sigNeg Q = 0 :=
  sigPos_eq_zero_of_not_finite (-Q) h

end Field


variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace cannot increase its positive index. -/
theorem sigPos_restrict_le (Q : _root_.QuadraticForm K M) (W : Subspace K M) :
    sigPos (Q.restrict W) ≤ sigPos Q := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict W)
  rw [← hUrank, ← Submodule.finrank_map_subtype_eq W U]
  apply le_sigPos_of_posDef (V := U.map W.subtype)
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ hx0
  rw [restrict_apply]
  exact hUpos ⟨x, hx⟩ (by simpa using hx0)

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace cannot increase its negative index. -/
theorem sigNeg_restrict_le (Q : _root_.QuadraticForm K M) (W : Subspace K M) :
    sigNeg (Q.restrict W) ≤ sigNeg Q := by
  have hneg : (-Q).restrict W = -(Q.restrict W) := by
    ext x
    simp only [QuadraticMap.restrict_apply, neg_apply]
  simpa only [hneg, sigPos_neg] using sigPos_restrict_le (-Q) W

/-- A finite family of pairwise orthogonal vectors on which a quadratic form is positive spans a
positive-definite subspace, so its size is at most the positive index of inertia. -/
theorem card_le_sigPos_of_isOrthoᵢ {ι : Type*} [Fintype ι] {Q : _root_.QuadraticForm K M}
    {v : ι → M} (hv : Q.polarBilin.IsOrthoᵢ v) (hpos : ∀ i, 0 < Q (v i)) :
    Fintype.card ι ≤ sigPos Q := by
  classical
  have hli : LinearIndependent K v :=
    LinearMap.linearIndependent_of_isOrthoᵢ hv fun i ↦ by
      rw [polarBilin_apply_apply, polar_self, two_nsmul]
      exact (add_pos (hpos i) (hpos i)).ne'
  rw [← finrank_span_eq_card hli]
  refine le_sigPos_of_posDef Q fun ⟨x, hx⟩ hx0 ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
  -- The cross terms of `Q (∑ i, c i • v i)` vanish by orthogonality.
  have hcross : ∑ ij ∈ univ.sym2 with ¬ij.IsDiag,
      polarSym2 Q (ij.map fun i ↦ c i • v i) = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    induction ij using Sym2.ind with
    | mk i j =>
      have hij' : i ≠ j := by simpa using (Finset.mem_filter.1 hij).2
      simp [← polarBilin_apply_apply, hv hij']
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hx0 (by simp [h])
  rw [restrict_apply, Q.map_sum, hcross, add_zero]
  simp only [QuadraticMap.map_smul, smul_eq_mul]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_self_nonneg _) (hpos j).le)
    ⟨i, mem_univ _, mul_pos (mul_self_pos.2 hi) (hpos i)⟩

/-- A finite family of pairwise orthogonal vectors on which a quadratic form is negative spans a
negative-definite subspace, so its size is at most the negative index of inertia. -/
theorem card_le_sigNeg_of_isOrthoᵢ {ι : Type*} [Fintype ι] {Q : _root_.QuadraticForm K M}
    {v : ι → M} (hv : Q.polarBilin.IsOrthoᵢ v) (hneg : ∀ i, Q (v i) < 0) :
    Fintype.card ι ≤ sigNeg Q := by
  rw [← sigPos_neg]
  refine card_le_sigPos_of_isOrthoᵢ (fun i j hij ↦ ?_) fun i ↦ neg_pos.2 (hneg i)
  simpa [polar_neg] using hv hij

section Prod

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']

/-- The sum of the positive indices of two quadratic forms is a lower bound for the positive
index of their orthogonal product. -/
private theorem add_sigPos_le_sigPos_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigPos Q + sigPos Q' ≤ sigPos (Q.prod Q') := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  have hprod : ((Q.prod Q').restrict (U.prod W)).PosDef := by
    rintro ⟨⟨u, w⟩, hu, hw⟩ hp
    simpa only [QuadraticMap.restrict_apply, QuadraticMap.prod_apply] using
      (hUpos.prod hWpos) (⟨u, hu⟩, ⟨w, hw⟩)
        (by simpa only [ne_eq, Subtype.ext_iff, Prod.mk_eq_zero, Submodule.coe_zero] using hp)
  calc
    sigPos Q + sigPos Q' = Module.finrank K U + Module.finrank K W := by
      rw [hUrank, hWrank]
    _ = Module.finrank K (U × W) := Module.finrank_prod.symm
    _ = Module.finrank K (U.prod W) := LinearEquiv.finrank_eq (Submodule.prodEquiv U W).symm
    _ ≤ sigPos (Q.prod Q') := le_sigPos_of_posDef (Q := Q.prod Q') hprod

/-- The sum of the negative indices of two quadratic forms is a lower bound for the negative
index of their orthogonal product. -/
private theorem add_sigNeg_le_sigNeg_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigNeg Q + sigNeg Q' ≤ sigNeg (Q.prod Q') := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  simpa only [← sigPos_neg, hneg] using add_sigPos_le_sigPos_prod (-Q) (-Q')

/-- The positive index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigPos_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  have hpos := add_sigPos_le_sigPos_prod Q Q'
  have hneg := add_sigNeg_le_sigNeg_prod Q Q'
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.prod Q')
  have hsumQ := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hsumQ' := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q')
  have hrad : Module.finrank K (Q.prod Q').radical =
      Module.finrank K Q.radical + Module.finrank K Q'.radical := by
    let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.radical_prod, ← LinearEquiv.finrank_eq
      (Submodule.prodEquiv Q.radical Q'.radical).symm,
      Module.finrank_prod]
  rw [hrad, Module.finrank_prod] at hsum
  omega

/-- The negative index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigNeg_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  rw [← sigPos_neg, ← hneg, sigPos_prod, sigPos_neg, sigPos_neg]

/-- The positive index of a quadratic form is the sum of those of its restrictions to two
complementary polar-orthogonal subspaces. -/
theorem sigPos_eq_add_of_isCompl (Q : _root_.QuadraticForm K M) {A B : Submodule K M}
    (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ c ∈ B, polar Q a c = 0) :
    sigPos Q = sigPos (Q.restrict A) + sigPos (Q.restrict B) := by
  rw [← QuadraticMap.Equivalent.sigPos_eq ⟨IsometryEquiv.prodRestrictOfIsCompl Q hAB horth⟩,
    sigPos_prod]

/-- The negative index of a quadratic form is the sum of those of its restrictions to two
complementary polar-orthogonal subspaces. -/
theorem sigNeg_eq_add_of_isCompl (Q : _root_.QuadraticForm K M) {A B : Submodule K M}
    (hAB : IsCompl A B) (horth : ∀ a ∈ A, ∀ c ∈ B, polar Q a c = 0) :
    sigNeg Q = sigNeg (Q.restrict A) + sigNeg (Q.restrict B) := by
  rw [← QuadraticMap.Equivalent.sigNeg_eq ⟨IsometryEquiv.prodRestrictOfIsCompl Q hAB horth⟩,
    sigNeg_prod]

end Prod

end QuadraticForm

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M]

/-- Quotienting a quadratic form by its radical preserves its positive index of inertia. -/
theorem sigPos_lift_radical (Q : _root_.QuadraticForm K M) :
    sigPos (Q.lift Q.radical le_rfl) = sigPos Q := by
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨(IsometryEquiv.prodRadicalLift Q).symm⟩, sigPos_prod,
    (forall_nonpos_iff_sigPos_eq_zero (0 : _root_.QuadraticForm K Q.radical)).mp fun _ => le_rfl,
    zero_add]

/-- Quotienting a quadratic form by a subspace of its radical preserves its positive index of
inertia. -/
theorem sigPos_lift (Q : _root_.QuadraticForm K M) (N : Subspace K M) (hN : N ≤ Q.radical) :
    sigPos (Q.lift N hN) = sigPos Q := by
  -- Quotienting `Q.lift N hN` by its radical `Q.radical.map N.mkQ` recovers `Q.lift Q.radical`.
  have hR := QuadraticMap.radical_lift Q hN
  have hlift : ∀ (R : Subspace K (M ⧸ N)) (hR : R = (Q.lift N hN).radical),
      sigPos ((Q.lift N hN).lift R hR.le) = sigPos (Q.lift N hN) := by
    rintro _ rfl
    exact sigPos_lift_radical _
  have hequiv : ((Q.lift N hN).lift (Q.radical.map N.mkQ) hR.ge).Equivalent
      (Q.lift Q.radical le_rfl) :=
    ⟨{ Submodule.quotientQuotientEquivQuotient N Q.radical hN with
      map_app' := fun x => by
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          induction x using Submodule.Quotient.induction_on with
          | H x => rfl }⟩
  rw [← hlift _ hR.symm, hequiv.sigPos_eq, sigPos_lift_radical]

/-- Quotienting a quadratic form by a subspace of its radical preserves its negative index of
inertia. -/
theorem sigNeg_lift (Q : _root_.QuadraticForm K M) (N : Subspace K M) (hN : N ≤ Q.radical) :
    sigNeg (Q.lift N hN) = sigNeg Q := by
  have hlift : (-Q).lift N ((radical_neg Q).symm ▸ hN) = -(Q.lift N hN) := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [QuadraticMap.lift_mk, neg_apply]
  rw [← sigPos_neg, ← hlift, sigPos_lift, sigPos_neg]

/-- Quotienting a quadratic form by its radical preserves its negative index of inertia. -/
theorem sigNeg_lift_radical (Q : _root_.QuadraticForm K M) :
    sigNeg (Q.lift Q.radical le_rfl) = sigNeg Q :=
  sigNeg_lift Q Q.radical le_rfl

section Comp

variable {N : Type*} [AddCommGroup N] [Module K N]

/-- Pulling a quadratic form back along a surjective linear map preserves its positive index of
inertia: the kernel of the map lies in the radical of the pullback, and the quotient by the kernel
is isometric to the original form. -/
theorem sigPos_comp_of_surjective (Q : _root_.QuadraticForm K N) {f : M →ₗ[K] N}
    (hf : Function.Surjective f) : sigPos (Q.comp f) = sigPos Q := by
  have hker : LinearMap.ker f ≤ (Q.comp f).radical := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv
    simp [QuadraticMap.mem_radical_iff', hv]
  have hequiv : ((Q.comp f).lift (LinearMap.ker f) hker).Equivalent Q :=
    ⟨{ f.quotKerEquivOfSurjective hf with
      map_app' := fun x ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H x => simp }⟩
  rw [← sigPos_lift _ _ hker, hequiv.sigPos_eq]

/-- Pulling a quadratic form back along a surjective linear map preserves its negative index of
inertia. -/
theorem sigNeg_comp_of_surjective (Q : _root_.QuadraticForm K N) {f : M →ₗ[K] N}
    (hf : Function.Surjective f) : sigNeg (Q.comp f) = sigNeg Q := by
  have hneg : (-Q).comp f = -(Q.comp f) := by
    ext v
    simp
  rw [← sigPos_neg, ← sigPos_neg, ← hneg, sigPos_comp_of_surjective _ hf]

end Comp

/-- A quadratic form is positive-definite exactly when its negative index vanishes and its
radical is trivial. -/
@[grind =]
theorem posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (Q : _root_.QuadraticForm K M) :
    Q.PosDef ↔ sigNeg Q = 0 ∧ Q.radical = ⊥ := by
  constructor
  · intro hQ
    refine ⟨(forall_nonneg_iff_sigNeg_eq_zero Q).mp hQ.nonneg, ?_⟩
    exact QuadraticMap.Anisotropic.radical_eq_bot hQ.anisotropic
  · rintro ⟨hneg, hrad⟩
    obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hsig := sigPos_add_sigNeg_add_radical (Q := Q)
    rw [hneg, hrad] at hsig
    have hsig' : sigPos Q = Module.finrank K M := by
      simpa only [add_zero, finrank_bot] using hsig
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (hWrank.trans hsig')
    intro x hx
    have hxW : x ∈ W := hWtop.symm ▸ Submodule.mem_top
    exact hWpos ⟨x, hxW⟩ (by simpa only [ne_eq, Submodule.mk_eq_zero])

omit [FiniteDimensional K M] in
/-- The positive and negative indices of inertia of a nondegenerate quadratic form add up to the
dimension of the space. For a space that is not finite both sides are `0` by convention. -/
theorem sigPos_add_sigNeg_of_nondegenerate (Q : _root_.QuadraticForm K M) (hQ : Q.Nondegenerate) :
    sigPos Q + sigNeg Q = Module.finrank K M := by
  by_cases hM : Module.Finite K M
  swap
  · rw [sigPos_eq_zero_of_not_finite Q hM, sigNeg_eq_zero_of_not_finite Q hM,
      Module.finrank_of_not_finite hM]
  have := hM
  have hsig := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hQ.radical_eq_bot] at hsig
  simpa only [finrank_bot, add_zero] using hsig

/-- A quadratic form on a finite-dimensional vector space is positive definite if its
positive index is the dimension. -/
theorem posDef_of_sigPos_eq_finrank {Q : _root_.QuadraticForm K M}
    (h : sigPos Q = Module.finrank K M) : Q.PosDef := by
  rw [posDef_iff_sigNeg_eq_zero_and_radical_eq_bot, ← Submodule.finrank_eq_zero]
  have := sigPos_add_sigNeg_add_radical (Q := Q)
  omega

/-- In finite dimension a quadratic form is positive definite exactly when its signature
equals the dimension. -/
theorem posDef_iff_sigPos_sub_sigNeg_eq_finrank (Q : _root_.QuadraticForm K M) :
    Q.PosDef ↔ (sigPos Q : ℤ) - sigNeg Q = Module.finrank K M := by
  constructor
  · intro h
    rw [sigPos_eq_finrank_of_posDef h, sigNeg_eq_zero_of_posDef h, Nat.cast_zero, sub_zero]
  · intro h
    have hb := sigPos_le_finrank Q
    exact posDef_of_sigPos_eq_finrank (by omega)

omit [FiniteDimensional K M] in
/-- A nondegenerate quadratic form vanishing on two subspaces `A` and `B` spanning the space has
positive index of inertia `dim A`; swapping the roles gives `dim A = dim B`. For example, the real
intersection form on `H²(S¹ × Y)`, for a closed oriented three-manifold `Y`, vanishes on `p*H²(Y)`
and on `[ds] ∪ p*H¹(Y)`, which Poincaré duality pairs perfectly, so its positive index is
`dim H²(Y) = b₁(Y)`. Combine with `QuadraticMap.nondegenerate_of_isCompl` when nondegeneracy
comes from a perfect pairing of `A` with `B`. If the space is not finite, then `A` and `B` are not
either, and both sides are `0` by convention. -/
theorem sigPos_eq_finrank_of_codisjoint (Q : _root_.QuadraticForm K M) (hQ : Q.Nondegenerate)
    {A B : Subspace K M} (hAB : Codisjoint A B) (hA : Q.IsTotallyIsotropic A)
    (hB : Q.IsTotallyIsotropic B) :
    sigPos Q = Module.finrank K A := by
  replace hAB := hA.isCompl_of_codisjoint hB hQ.radical_eq_bot hAB
  by_cases hM : Module.Finite K M
  swap
  · have hAinf : ¬Module.Finite K A := fun _ ↦ hM <|
      have := hB.finiteDimensional_of_codisjoint hQ.radical_eq_bot hAB.codisjoint
      Module.Finite.equiv (Submodule.prodEquivOfIsCompl A B hAB)
    rw [sigPos_eq_zero_of_not_finite Q hM, Module.finrank_of_not_finite hAinf]
  have hsum := sigPos_add_sigNeg_of_nondegenerate Q hQ
  rw [sigNeg_eq_sigPos_of_isCompl Q hAB hA hB] at hsum
  have hdim := Submodule.finrank_add_eq_of_isCompl hAB
  have hleA := sigPos_add_finrank_le_of_nonpos (V := A) fun _ hx ↦ (hA.apply_eq_zero hx).le
  have hleB := sigPos_add_finrank_le_of_nonpos (V := B) fun _ hx ↦ (hB.apply_eq_zero hx).le
  omega

omit [FiniteDimensional K M] in
/-- A nondegenerate quadratic form vanishing on two subspaces `A` and `B` spanning the space has
negative index of inertia `dim A`. If the space is not finite, both sides are `0` by convention. -/
theorem sigNeg_eq_finrank_of_codisjoint (Q : _root_.QuadraticForm K M) (hQ : Q.Nondegenerate)
    {A B : Subspace K M} (hAB : Codisjoint A B) (hA : Q.IsTotallyIsotropic A)
    (hB : Q.IsTotallyIsotropic B) :
    sigNeg Q = Module.finrank K A := by
  rw [sigNeg_eq_sigPos_of_isCompl Q (hA.isCompl_of_codisjoint hB hQ.radical_eq_bot hAB) hA hB,
    sigPos_eq_finrank_of_codisjoint Q hQ hAB hA hB]

/-- The diagonal form `-x₀² - ⋯ - x_{r-1}² + x_r² + ⋯ + x_{r+q-1}²` on `Fin (r + q) → K`, the
normal form of a Morse chart of index `r`, has negative index of inertia `r`: its negative definite
subspaces have dimension at most `r`, and one of dimension `r` exists. -/
@[simp]
theorem sigNeg_weightedSumSquares_ite_lt (r q : ℕ) :
    sigNeg (weightedSumSquares K fun i : Fin (r + q) ↦ if i.val < r then (-1 : K) else 1) = r := by
  have hneg (i : Fin (r + q)) : (if i.val < r then (-1 : K) else 1) < 0 ↔ i.val < r := by
    split_ifs <;> simp [*]
  simp only [sigNeg_weightedSumSquares, hneg, Set.ncard_ofPred, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right (Nat.le_add_right r q)]

section Orthogonal

omit [FiniteDimensional K M] in
/-- Both indices of inertia drop by `finrank K M - finrank K U` on restriction to a subspace `U`
containing its own polar-orthogonal. In finite dimension this is the codimension of `U`: the drops
are at most the codimension, and their sum is twice the codimension, since the radical of the
restriction is `U^⊥`. Otherwise both indices are `0` by convention. -/
private theorem sigPos_sigNeg_eq_restrict_add_of_orthogonal_le (Q : _root_.QuadraticForm K M)
    {U : Submodule K M} (hU : LinearMap.BilinForm.orthogonal (polarBilin Q) U ≤ U) :
    sigPos Q = sigPos (Q.restrict U) + (Module.finrank K M - Module.finrank K U) ∧
      sigNeg Q = sigNeg (Q.restrict U) + (Module.finrank K M - Module.finrank K U) := by
  by_cases hM : Module.Finite K M
  swap
  · -- The orthogonal of a finite-dimensional `U` has finite codimension, so it is not inside `U`.
    have hU' : U.orthogonalBilin (polarBilin Q) ≤ U := by
      simpa only [LinearMap.BilinForm.orthogonal] using hU
    have hUinf : ¬Module.Finite K U := fun _ ↦ hM <|
      have : FiniteDimensional K (U.orthogonalBilin (polarBilin Q)) :=
        Submodule.finiteDimensional_of_le hU'
      Module.Finite.of_submodule_quotient (U.orthogonalBilin (polarBilin Q))
    simp [sigPos_eq_zero_of_not_finite _ hM, sigNeg_eq_zero_of_not_finite _ hM,
      sigPos_eq_zero_of_not_finite _ hUinf, sigNeg_eq_zero_of_not_finite _ hUinf,
      Module.finrank_of_not_finite hM]
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hrad : Q.radical ≤ LinearMap.BilinForm.orthogonal (polarBilin Q) U := by
    rw [radical_eq_ker_polarBilin,
      ← LinearMap.BilinForm.orthogonal_top_eq_ker Q.isRefl_polarBilin]
    exact LinearMap.BilinForm.orthogonal_le le_top
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := polarBilin Q) U
  rw [← radical_eq_ker_polarBilin, inf_eq_right.2 (hrad.trans hU)] at hdim
  have hQ := sigPos_add_sigNeg_add_radical (Q := Q)
  have hQU := sigPos_add_sigNeg_add_radical (Q := Q.restrict U)
  -- The radical of the restriction contains `U^⊥`.
  have hUrad : Module.finrank K (LinearMap.BilinForm.orthogonal (polarBilin Q) U) ≤
      Module.finrank K (Q.restrict U).radical := by
    have h := LinearMap.BilinForm.inf_orthogonal_self_le_ker_restrict (B := polarBilin Q) (W := U)
      Q.isRefl_polarBilin
    rw [inf_eq_right.2 hU] at h
    rw [radical_eq_ker_polarBilin, polarBilin_restrict, ← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono h
  have hpos := sigPos_le_sigPos_restrict_add Q U
  have hneg := sigNeg_le_sigNeg_restrict_add Q U
  have hUM := Submodule.finrank_le U
  omega

omit [FiniteDimensional K M] in
/-- **The algebraic lemma behind Novikov additivity.** If a subspace `U` contains its own
polar-orthogonal `U^⊥`, then restricting a quadratic form to `U` lowers its positive index of
inertia by exactly `finrank K M - finrank K U`, which is the codimension of `U` when `M` is
finite-dimensional. Otherwise the positive index is `0` by convention. The negative index drops by
the same amount (`QuadraticForm.sigNeg_eq_sigNeg_restrict_add_of_orthogonal_le`), so the signature
is unchanged (`QuadraticForm.sigPos_sub_sigNeg_restrict_of_orthogonal_le`). -/
theorem sigPos_eq_sigPos_restrict_add_of_orthogonal_le (Q : _root_.QuadraticForm K M)
    {U : Submodule K M} (hU : LinearMap.BilinForm.orthogonal (polarBilin Q) U ≤ U) :
    sigPos Q = sigPos (Q.restrict U) + (Module.finrank K M - Module.finrank K U) :=
  (sigPos_sigNeg_eq_restrict_add_of_orthogonal_le Q hU).1

omit [FiniteDimensional K M] in
/-- If a subspace `U` contains its own polar-orthogonal `U^⊥`, then restricting a quadratic form
to `U` lowers its negative index of inertia by exactly `finrank K M - finrank K U`, which is the
codimension of `U` when `M` is finite-dimensional. Otherwise the negative index is `0` by
convention. -/
theorem sigNeg_eq_sigNeg_restrict_add_of_orthogonal_le (Q : _root_.QuadraticForm K M)
    {U : Submodule K M} (hU : LinearMap.BilinForm.orthogonal (polarBilin Q) U ≤ U) :
    sigNeg Q = sigNeg (Q.restrict U) + (Module.finrank K M - Module.finrank K U) :=
  (sigPos_sigNeg_eq_restrict_add_of_orthogonal_le Q hU).2

omit [FiniteDimensional K M] in
/-- **Novikov additivity, algebraically.** If a subspace `U` contains its own polar-orthogonal
`U^⊥`, the restriction of a quadratic form to `U` has the same signature as the form. For the
intersection form of a four-manifold glued from two pieces along a closed three-manifold, `U` is
spanned by the classes supported in either piece, and this is Novikov's additivity of the
signature (`LinearMap.IsCobordismGluing.sigPos_sub_sigNeg_eq_add`). -/
theorem sigPos_sub_sigNeg_restrict_of_orthogonal_le (Q : _root_.QuadraticForm K M)
    {U : Submodule K M} (hU : LinearMap.BilinForm.orthogonal (polarBilin Q) U ≤ U) :
    (sigPos (Q.restrict U) : ℤ) - sigNeg (Q.restrict U) = sigPos Q - sigNeg Q := by
  rw [sigPos_eq_sigPos_restrict_add_of_orthogonal_le Q hU,
    sigNeg_eq_sigNeg_restrict_add_of_orthogonal_le Q hU]
  push_cast
  ring

end Orthogonal

end QuadraticForm

namespace LinearMap.BilinForm

open _root_.QuadraticForm

/-- The quadratic form of the Gram matrix of a bilinear form in a basis is equivalent to the
quadratic form of the bilinear form, through the coordinates of the basis. -/
theorem equivalent_toQuadraticForm'_toMatrix {R M I : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype I] [DecidableEq I] (b : Module.Basis I R M)
    (B : LinearMap.BilinForm R M) :
    (B.toMatrix b).toQuadraticForm'.Equivalent B.toQuadraticMap :=
  ⟨{ toLinearEquiv := b.equivFun.symm
     map_app' := fun v ↦ by
       rw [Matrix.toQuadraticForm'_apply, LinearMap.BilinMap.toQuadraticMap_apply]
       exact (B.dotProduct_toMatrix_mulVec b v v).symm }⟩

/-- The positive index of a bilinear form agrees with that of its Gram matrix in any basis. -/
@[simp]
theorem sigPos_toMatrix {R M I : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M]
    [Module R M] [Fintype I] [DecidableEq I] (b : Module.Basis I R M)
    (B : LinearMap.BilinForm R M) :
    _root_.sigPos ((B.toMatrix b).toQuadraticForm') = _root_.sigPos B.toQuadraticMap :=
  (equivalent_toQuadraticForm'_toMatrix b B).sigPos_eq

/-- The negative index of a bilinear form agrees with that of its Gram matrix in any basis. -/
@[simp]
theorem sigNeg_toMatrix {R M I : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M]
    [Module R M] [Fintype I] [DecidableEq I] (b : Module.Basis I R M)
    (B : LinearMap.BilinForm R M) :
    _root_.sigNeg ((B.toMatrix b).toQuadraticForm') = _root_.sigNeg B.toQuadraticMap :=
  (equivalent_toQuadraticForm'_toMatrix b B).sigNeg_eq

/-- A bilinear form whose Gram matrix in some basis is `diagonal w` has as many positive squares as
`w` has positive entries. -/
theorem sigPos_eq_ncard_of_toMatrix_eq_diagonal {K M I : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] [Fintype I] [DecidableEq I]
    (b : Module.Basis I K M) {B : LinearMap.BilinForm K M} {w : I → K}
    (h : B.toMatrix b = Matrix.diagonal w) :
    _root_.sigPos B.toQuadraticMap = {i | 0 < w i}.ncard := by
  rw [← sigPos_toMatrix b, h, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigPos_weightedSumSquares]

/-- A bilinear form whose Gram matrix in some basis is `diagonal w` has as many negative squares as
`w` has negative entries. -/
theorem sigNeg_eq_ncard_of_toMatrix_eq_diagonal {K M I : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] [Fintype I] [DecidableEq I]
    (b : Module.Basis I K M) {B : LinearMap.BilinForm K M} {w : I → K}
    (h : B.toMatrix b = Matrix.diagonal w) :
    _root_.sigNeg B.toQuadraticMap = {i | w i < 0}.ncard := by
  rw [← sigNeg_toMatrix b, h, Matrix.toQuadraticForm'_diagonal,
    QuadraticForm.sigNeg_weightedSumSquares]

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A symmetric bilinear form is positive-semidefinite if and only if the negative index of its
associated quadratic form vanishes. -/
@[grind =]
theorem isPosSemidef_iff_sigNeg_eq_zero (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.IsPosSemidef ↔ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [isPosSemidef_iff_forall_nonneg B hB]
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero B.toQuadraticMap

/-- A family of pairwise orthogonal vectors of positive square spans a positive-definite subspace
of dimension its cardinality, so that cardinality is at most the positive index of inertia. -/
theorem card_le_sigPos_toQuadraticMap_of_iIsOrtho {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm K M) {v : ι → M} (hv : B.iIsOrtho v)
    (hpos : ∀ i, 0 < B (v i) (v i)) :
    Fintype.card ι ≤ _root_.sigPos B.toQuadraticMap := by
  classical
  rw [← finrank_span_eq_card (linearIndependent_of_iIsOrtho hv fun i ↦ (hpos i).ne')]
  apply le_sigPos_of_posDef
  rintro ⟨x, hx⟩ hx0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have hc : c ≠ 0 := by
    rintro rfl
    exact hx0 (by simp)
  have hcv : B.iIsOrtho fun j ↦ c j • v j :=
    iIsOrtho_def.mpr fun j k hjk ↦ by simp [iIsOrtho_def.mp hv j k hjk]
  rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply, hcv.apply_sum_sum]
  refine ((QuadraticMap.posDef_weightedSumSquares_iff _).2 hpos c hc).trans_eq ?_
  rw [QuadraticMap.weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_left, smul_right, smul_eq_mul]
  ring

/-- A family of pairwise orthogonal vectors of negative square has at most as many members as
the negative index of inertia. -/
theorem card_le_sigNeg_toQuadraticMap_of_iIsOrtho {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm K M) {v : ι → M} (hv : B.iIsOrtho v)
    (hneg : ∀ i, B (v i) (v i) < 0) :
    Fintype.card ι ≤ _root_.sigNeg B.toQuadraticMap := by
  have h := card_le_sigPos_toQuadraticMap_of_iIsOrtho (-B) (v := v)
    (iIsOrtho_def.mpr fun i j hij ↦ by simp [iIsOrtho_def.mp hv i j hij])
    fun i ↦ by simpa using hneg i
  rwa [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] at h

/-- For a reflexive form whose restriction to `W` is nondegenerate, the positive indices of `W`
and of `W^⊥` add up to that of the whole space. -/
theorem sigPos_toQuadraticMap_eq_add_restrict_orthogonal {B : LinearMap.BilinForm K M}
    (hB : B.IsRefl) {W : Submodule K M} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigPos B.toQuadraticMap = _root_.sigPos (B.restrict W).toQuadraticMap +
      _root_.sigPos (B.restrict (B.orthogonal W)).toQuadraticMap :=
  QuadraticForm.sigPos_eq_add_of_isCompl _ (B.isCompl_orthogonal_of_restrict_nondegenerate hB hW)
    fun _ ha _ hc ↦ hB.polar_toQuadraticMap_eq_zero_of_mem_orthogonal ha hc

/-- For a reflexive form whose restriction to `W` is nondegenerate, the negative indices of `W`
and of `W^⊥` add up to that of the whole space. -/
theorem sigNeg_toQuadraticMap_eq_add_restrict_orthogonal {B : LinearMap.BilinForm K M}
    (hB : B.IsRefl) {W : Submodule K M} (hW : (B.restrict W).Nondegenerate) :
    _root_.sigNeg B.toQuadraticMap = _root_.sigNeg (B.restrict W).toQuadraticMap +
      _root_.sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap :=
  QuadraticForm.sigNeg_eq_add_of_isCompl _ (B.isCompl_orthogonal_of_restrict_nondegenerate hB hW)
    fun _ ha _ hc ↦ hB.polar_toQuadraticMap_eq_zero_of_mem_orthogonal ha hc

omit [FiniteDimensional K M] in
/-- On the line spanned by a vector of negative square, the positive index vanishes and the
negative index is one. -/
theorem sigPos_sigNeg_restrict_span_of_neg {B : LinearMap.BilinForm K M} {x : M}
    (hx : B x x < 0) :
    _root_.sigPos (B.restrict (K ∙ x)).toQuadraticMap = 0 ∧
      _root_.sigNeg (B.restrict (K ∙ x)).toQuadraticMap = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hrank : Module.finrank K (K ∙ x) = 1 := finrank_span_singleton hx0
  refine ⟨(QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mp fun ⟨y, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, restrict_apply, domRestrict_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hx.le
  · refine le_antisymm ?_ ?_
    · rw [← sigPos_neg]
      exact (sigPos_le_finrank _).trans hrank.le
    · simpa using card_le_sigNeg_toQuadraticMap_of_iIsOrtho (B.restrict (K ∙ x))
        (v := fun _ : Unit ↦ ⟨x, Submodule.mem_span_singleton_self x⟩)
        (iIsOrtho_def.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij) fun _ ↦ hx

omit [FiniteDimensional K M] in
/-- On the line spanned by a vector of positive square, the positive index is one and the
negative index vanishes. -/
theorem sigPos_sigNeg_restrict_span_of_pos {B : LinearMap.BilinForm K M} {x : M}
    (hx : 0 < B x x) :
    _root_.sigPos (B.restrict (K ∙ x)).toQuadraticMap = 1 ∧
      _root_.sigNeg (B.restrict (K ∙ x)).toQuadraticMap = 0 := by
  have hneg : ((-B).restrict (K ∙ x)).toQuadraticMap = -(B.restrict (K ∙ x)).toQuadraticMap := by
    ext
    simp
  have h := sigPos_sigNeg_restrict_span_of_neg (B := -B) (x := x) (by simpa using hx)
  rwa [hneg, sigPos_neg, sigNeg_neg, and_comm] at h

/-- The quadratic form of a symmetric bilinear form is positive-definite if and only if the
kernel of the bilinear form and the negative index of the quadratic form both vanish. -/
@[grind =]
theorem posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.toQuadraticMap.PosDef ↔ Module.finrank K B.ker = 0 ∧ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate B hB,
    isPosSemidef_iff_sigNeg_eq_zero B hB,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    Submodule.finrank_eq_zero, and_comm]

omit [FiniteDimensional K M] in
/-- **The sign of the Gram determinant.** Over a linearly ordered field, the determinant of the
Gram matrix of a symmetric nondegenerate bilinear form, in any basis, has sign `(-1) ^ sigNeg`:
in an orthogonal basis the Gram matrix is diagonal with `sigNeg` negative entries, and a change of
basis multiplies the determinant by a positive square. -/
theorem sign_det_toMatrix_eq_neg_one_pow_sigNeg {B : LinearMap.BilinForm K M} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K M) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    SignType.sign (B.toMatrix e).det = (-1) ^ _root_.sigNeg B.toQuadraticMap := by
  have := e.finiteDimensional_of_finite
  let := invertibleOfNonzero (two_ne_zero' K)
  -- Diagonalize `B` in an orthogonal basis `v`; Sylvester's law counts its negative entries.
  obtain ⟨v, hv⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  set d : Fin (Module.finrank K M) → K := fun i ↦ B (v i) (v i)
  have hd : ∀ i, d i ≠ 0 := hv.not_isOrtho_basis_self_of_separatingLeft hnd.1
  have hneg : _root_.sigNeg B.toQuadraticMap = #{i | d i < 0} := by
    have hQ : (associated (R := K) B.toQuadraticMap).IsOrthoᵢ v := by
      rwa [associated_left_inverse K fun x y ↦ hB.eq x y]
    rw [sigNeg_of_equiv_weightedSumSquares ⟨isometryEquivWeightedSumSquares _ v hQ⟩,
      Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    rfl
  -- A change of basis multiplies the Gram determinant by a positive square.
  let v' := v.reindex (v.indexEquiv e)
  have hP : 0 < (v'.toMatrix e).det ^ 2 := by
    let := v'.invertibleToMatrix e
    have := (Matrix.isUnit_det_of_invertible (v'.toMatrix e)).ne_zero
    positivity
  have hdet : (B.toMatrix e).det = (v'.toMatrix e).det ^ 2 * ∏ i, d i := by
    rw [det_toMatrix_eq_det_sq_mul_det v' e, det_toMatrix_reindex, iIsOrtho.det_toMatrix hv]
  -- The product of the diagonal entries has sign `(-1) ^ #{i | d i < 0}`.
  have hprod : 0 < (-1) ^ #{i | d i < 0} * ∏ i, d i := by
    rw [← prod_abs_eq_neg_one_pow_card_filter_neg_mul_prod]
    exact prod_pos fun i _ ↦ abs_pos.mpr (hd i)
  have hsq : ∏ i, d i = (-1) ^ #{i | d i < 0} * ((-1) ^ #{i | d i < 0} * ∏ i, d i) := by
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [hdet, hneg, hsq]
  simp only [sign_mul, sign_pow, sign_pos hP, sign_pos hprod, sign_neg neg_one_lt_zero, one_mul,
    mul_one]

end LinearMap.BilinForm

namespace Matrix

/-- The two indices of inertia of the quadratic form `x ↦ xᵀ A x` of a symmetric matrix `A` over
an ordered field add up to the rank of `A`: the radical of the form is the kernel of `A`. -/
theorem sigPos_add_sigNeg_toQuadraticForm' {K n : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype n] [DecidableEq n] {A : Matrix n n K} (hA : A.IsSymm) :
    _root_.sigPos A.toQuadraticForm' + _root_.sigNeg A.toQuadraticForm' = A.rank := by
  let := invertibleOfNonzero (two_ne_zero' K)
  -- The polar form is `(x, y) ↦ 2 xᵀ A y = 2 (A x) ⬝ᵥ y`, so the radical is the kernel of `A`.
  have hrad : A.toQuadraticForm'.radical = LinearMap.ker A.mulVecLin := by
    ext x
    simp only [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff,
      QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply, hA.polar_toQuadraticForm',
      dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_eq_zero_iff, mulVecLin_apply,
      mul_eq_zero, two_ne_zero, false_or]
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticForm')
  have h₂ := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hrad] at h₁
  rw [finrank_range_mulVecLin] at h₂
  omega

end Matrix
