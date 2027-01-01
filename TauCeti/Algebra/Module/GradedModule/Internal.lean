/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Internally graded modules

This file packages an indexed graded module as a total module together with an internal direct-sum
decomposition. The total-module presentation is convenient for DG and `A∞` operations, while
`DirectSum.IsInternal` ensures that every element is a finite, uniquely determined sum of
homogeneous elements.

Mathlib already provides the direct-sum equivalence and its induction principle through
`DirectSum.Decomposition`.  An `InternalGrading` retains the family of homogeneous submodules and
the proof that it is internal; the instance below makes Mathlib's decomposition API available
without duplicating it.

The file also records that a finitely generated internally graded module has only finitely many
nonzero pieces, the Koszul twist operator used to encode Koszul signs on homogeneous elements, and
the letterwise tuple operation that applies it on a half-open index interval. These sign
operations use integer degrees, while decomposition and transport allow any index type. The
Koszul twist and its tuple operation work over any ring: their integer signs are central scalars.

## Main definitions

* `InternalGrading`: an internal grading of a module.
* `InternalGrading.ofDecomposition`: the internal grading carried by a family of submodules with a
  `DirectSum.Decomposition`, as graded algebras store it.
* `InternalGrading.ofRangeCoe`: the internal grading on the range of `DirectSum.coeLinearMap` for
  a family with injective recomposition (generalized from Wentao Li's
  `TauCeti.Algebra.Module.GradedModule.Product`).
* `InternalGrading.map`: transport an internal grading across a linear equivalence.
* `InternalGrading.koszulTwist`: the operator scaling degree-`e` elements by `(-1)^(q * e)`.
* `InternalGrading.quadraticExponent`: the exponent `p choose 2` of the quadratic sign in
  degree `p`.
* `InternalGrading.quadraticTwist`: multiplication of degree `p` by
  `(-1)^(p choose 2)`.
* `InternalGrading.quadraticTwistEquiv`: the quadratic twist as a linear involution.
* `InternalGrading.twistedTuple`: a tuple with a consecutive block of letters Koszul-twisted.

## Main results

* `TauCeti.InternalGrading.ext`: internal gradings are determined by their homogeneous pieces.
* `TauCeti.InternalGrading.coe_decompose_ofDecomposition_piece_apply`: the decomposition carried by
  `ofDecomposition ℳ` is the given decomposition of `ℳ`, componentwise.
* `TauCeti.InternalGrading.mem_ofRangeCoe_piece_iff`: piece membership for `ofRangeCoe`.
* `TauCeti.InternalGrading.instGradedMonoidOfDecompositionPiece`: the pieces of
  `ofDecomposition 𝒜` inherit the graded-monoid structure of `𝒜`.
* `TauCeti.InternalGrading.instGradedSMulOfDecompositionSelf`: left multiplication respects the
  grading of a graded algebra.
* `TauCeti.InternalGrading.instGradedSMulOfDecompositionPiece`: the pieces of
  `ofDecomposition ℳ` inherit any graded action on `ℳ`.
* `TauCeti.InternalGrading.gradedSMul_ofDecomposition_of_algebraMap_mem`: `A` acts homogeneously
  on the regular grading of an `A`-algebra `B` when `A → B` preserves degrees.
* `TauCeti.InternalGrading.linearMap_ext`: linear maps agree when they agree on homogeneous
  elements.
* `TauCeti.InternalGrading.induction_on_nonneg`: when negative pieces vanish, an additive
  predicate follows from its values on homogeneous elements of natural-number degree.
* `TauCeti.InternalGrading.decompose_mem_of_mem_span_sigma`: the components of an element in the
  span of homogeneous families `s p ⊆ C p` lie in the matching `C p`.
* `TauCeti.InternalGrading.finite_piece_ne_bot`: a finitely generated internally graded module has
  only finitely many nonzero homogeneous pieces.
* `TauCeti.InternalGrading.koszulTwist_apply_of_mem`,
  `TauCeti.InternalGrading.koszulTwist_eq_negOnePow_smul`,
  `TauCeti.InternalGrading.koszulTwist_one_eq_negOnePow_smul`, and
  `TauCeti.InternalGrading.koszulTwist_one_smul_eq_negOnePow_smul`: the twist acts by the Koszul
  scalar (or unit sign on an additive group or module action) on each homogeneous piece.
* `TauCeti.InternalGrading.koszulTwist_mem_of_isHomogeneous`: the twist preserves every
  homogeneous submodule.
* `TauCeti.InternalGrading.koszulTwist_comp` and
  `TauCeti.InternalGrading.koszulTwist_koszulTwist_add`: twists compose by adding the twist
  parameters.
* `TauCeti.InternalGrading.koszulTwist_ofDecomposition_mul` and
  `TauCeti.InternalGrading.koszulTwist_ofDecomposition_one`: the Koszul twist of a graded algebra
  is multiplicative and fixes the unit, so it may be applied factorwise to products.
* `TauCeti.InternalGrading.quadraticTwist_involutive`: the quadratic twist is an involution.
* `TauCeti.InternalGrading.negOnePow_quadraticExponent_add`,
  `TauCeti.InternalGrading.negOnePow_quadraticExponent_cancel` and
  `TauCeti.InternalGrading.negOnePow_quadraticExponent_neg_add`: the quadratic signs differ under
  addition by the Koszul sign.
* `LinearMap.IsHomogeneous.linearEquiv_symm`: the inverse of a degree-zero homogeneous
  linear equivalence is homogeneous.
* `LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff`: a degree-zero homogeneous
  equivalence preserves and reflects membership in each piece.
* `LinearMap.IsHomogeneous.pieceEquiv`: restriction of a degree-zero homogeneous
  equivalence to one piece.
* `LinearMap.IsHomogeneous.map_decompose` and
  `LinearMap.IsHomogeneous.restrict_decompose`: a homogeneous map commutes with homogeneous
  projection, up to the shift of degree.
* `TauCeti.InternalGrading.mem_piece_of_piece_eq_bot`: when all pieces outside one degree vanish,
  every element lies in that piece.
* `LinearMap.IsHomogeneous.isHomogeneous_ker` and
  `LinearMap.IsHomogeneous.isHomogeneous_range`: the kernel and the image of a homogeneous
  map are homogeneous submodules.
* `LinearMap.IsHomogeneous.map_piece_eq_inf_range`: a homogeneous map of degree `r` carries the
  degree-`p` piece onto the degree-`(p + r)` part of its image. Without cancellation of
  degrees, use `LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_injective` or
  `LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_degree_zero`.
* `LinearMap.IsHomogeneous.exists_mem_range_eq_of_comp_eq`: a homogeneous element of the image of
  a homogeneous map, fixed by a projection compatible with the map, lifts to a homogeneous element
  of the image of the matching projection.
* `TauCeti.exists_relative_boundary_of_comp`: relative cycles of a map factoring through a relative
  quasi-isomorphism, along a map inducing an isomorphism on homology, are relative boundaries.
* `TauCeti.exists_relative_boundary_of_forall_homogeneous`: for maps of graded modules with
  homogeneous differentials, relative cycles modulo homogeneous submodules are relative boundaries
  once the homogeneous ones are.
* `TauCeti.exists_differential_eq_and_add_eq_of_forall_homogeneous`: its absolute case, without
  submodules, and conversely `TauCeti.exists_mem_relative_boundary_of_forall_exists` takes
  homogeneous components of a relative boundary.
* `LinearMap.IsHomogeneous.koszulTwist_apply` and
  `LinearMap.IsHomogeneous.koszulTwist_comp`: pointwise and operator forms of commuting a
  homogeneous linear map with Koszul twists up to the sign determined by its degree.
* `LinearMap.IsHomogeneous.twistedTuple_map`: a degree-zero homogeneous map commutes with
  twisting a block of a tuple.

Later files use Mathlib's decomposition API to define maps of nonzero degree, shifts,
tensor-product gradings, and signed multilinear operations.
-/

public section

open scoped DirectSum

namespace TauCeti

universe u v w uι

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

/-- An internal grading of an `R`-module `M` indexed by `ι`.

The `isInternal` field says that the canonical map from the external direct sum of the `piece p`
to `M` is bijective.  Thus elements of `M` have unique finite homogeneous decompositions.

The index equality instance is required by Mathlib's `DirectSum.IsInternal` and
`DirectSum.Decomposition`. For an index type without a computable equality instance, use
`classical` locally to supply it; no computability assumption on the index type is needed. -/
structure InternalGrading (ι : Type uι) [DecidableEq ι] where
  /-- The submodule of elements of degree `p`. -/
  piece : ι → Submodule R M
  /-- The homogeneous pieces form an internal direct sum. -/
  isInternal : DirectSum.IsInternal piece

namespace InternalGrading

variable {R M} {ι : Type*} [DecidableEq ι]

/-- Two internal gradings of the same module are equal as soon as their homogeneous pieces
agree. -/
@[ext]
theorem ext : ∀ {G H : InternalGrading R M ι}, (∀ p, G.piece p = H.piece p) → G = H
  | ⟨_, _⟩, ⟨_, _⟩, h => by
    obtain rfl := funext h
    rfl

/-- The decomposition attached to an internal grading. -/
noncomputable instance (G : InternalGrading R M ι) : DirectSum.Decomposition G.piece :=
  G.isInternal.chooseDecomposition

/-- The internal grading carried by a family of submodules with a `DirectSum.Decomposition`.  This
is the bridge from Mathlib's decomposition typeclass, under which graded algebras are stated, to
the bundled internal grading of this file. -/
noncomputable def ofDecomposition (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] :
    InternalGrading R M ι :=
  ⟨ℳ, DirectSum.Decomposition.isInternal ℳ⟩

/-- The pieces of `ofDecomposition ℳ` are the given submodules `ℳ`. -/
@[simp]
theorem ofDecomposition_piece (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] :
    (ofDecomposition ℳ).piece = ℳ := (rfl)

/-- The pieces of `ofDecomposition 𝒜` are those of `𝒜`, so they inherit its graded-monoid
structure. -/
instance instGradedMonoidOfDecompositionPiece {A : Type*} [Semiring A] [Module R A]
    [AddMonoid ι] (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMonoid 𝒜] : SetLike.GradedMonoid (ofDecomposition 𝒜).piece := by
  rw [ofDecomposition_piece]
  infer_instance

/-- Reconstructing an internal grading from any decomposition of its pieces recovers it. -/
@[simp]
theorem ofDecomposition_piece_eq (G : InternalGrading R M ι) [DirectSum.Decomposition G.piece] :
    ofDecomposition G.piece = G := (rfl)

/-- The decomposition carried by `ofDecomposition ℳ` is the given one, on every component. The two
instances are not definitionally equal (the one on `(ofDecomposition ℳ).piece` is chosen from
internality), but decompositions are unique. -/
@[simp]
theorem coe_decompose_ofDecomposition_piece_apply (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (x : M) (i : ι) :
    (DirectSum.decompose (ofDecomposition ℳ).piece x i : M) = DirectSum.decompose ℳ x i := by
  unfold ofDecomposition
  exact congrArg (fun d ↦ ((@DirectSum.decompose _ _ _ _ _ _ _ ℳ d x i : M)))
    (Subsingleton.elim _ _)

/-- A submodule is homogeneous for the internal grading `ofDecomposition ℳ` exactly when it is
homogeneous for `ℳ`: the decomposition carried by `ofDecomposition ℳ` is the given one, as
decompositions are unique. -/
@[simp]
theorem isHomogeneous_ofDecomposition_piece_iff (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (U : Submodule R M) :
    DirectSum.SetLike.IsHomogeneous (ofDecomposition ℳ).piece U ↔
      DirectSum.SetLike.IsHomogeneous ℳ U :=
  Iff.of_eq (congrArg (fun d ↦ @DirectSum.SetLike.IsHomogeneous _ _ _ _ _ _ _ ℳ d _ _ U)
    (Subsingleton.elim _ _))

/-- Left multiplication respects the grading of a graded algebra, viewed as the internal grading
of its regular module. This is the counterpart of `TauCeti.instGradedSMulOppositeSelf` for the
left action; multiplication need not be unital or associative. -/
instance instGradedSMulOfDecompositionSelf {A : Type*} [AddCommMonoid A] [Module R A] [Mul A]
    [Add ι] (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    SetLike.GradedSMul 𝒜 (ofDecomposition 𝒜).piece where
  smul_mem {_ _} _ _ ha hb := by
    rw [ofDecomposition_piece] at hb ⊢
    exact SetLike.GradedMul.mul_mem ha hb

/-- The pieces of `ofDecomposition ℳ` are those of `ℳ`, so they inherit any graded action
on `ℳ`. -/
instance instGradedSMulOfDecompositionPiece {ιA S A : Type*} [SetLike S A] [SMul A M] [VAdd ιA ι]
    (𝒜 : ιA → S) (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] :
    SetLike.GradedSMul 𝒜 (ofDecomposition ℳ).piece := by
  rw [ofDecomposition_piece]
  infer_instance

/-- When an algebra map `A → B` sends each `𝒜ᵢ` into `ℬᵢ`, `𝒜` acts homogeneously on the regular
grading of `B`. -/
theorem gradedSMul_ofDecomposition_of_algebraMap_mem {A B : Type*} [CommSemiring A] [Module R A]
    [Semiring B] [Module R B] [Algebra A B] [Add ι] {𝒜 : ι → Submodule R A}
    {ℬ : ι → Submodule R B} [DirectSum.Decomposition ℬ] [SetLike.GradedMul ℬ]
    (hf : ∀ ⦃i : ι⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i) :
    SetLike.GradedSMul 𝒜 (ofDecomposition ℬ).piece where
  smul_mem {_ _} _ _ ha hb := by
    rw [ofDecomposition_piece] at hb ⊢
    rw [Algebra.smul_def]
    exact SetLike.GradedMul.mul_mem (hf ha) hb

/-- When the negative pieces vanish, a predicate closed under addition holds everywhere if it
holds on homogeneous elements of natural-number degree. The degree-zero case already supplies
the predicate at zero, so no separate zero hypothesis is needed. -/
@[elab_as_elim]
theorem induction_on_nonneg (G : InternalGrading R M ℤ) (hneg : ∀ p < 0, G.piece p = ⊥)
    {P : M → Prop}
    (homogeneous : ∀ (n : ℕ) (a : G.piece (n : ℤ)), P a.val)
    (add : ∀ a b, P a → P b → P (a + b)) (a : M) : P a := by
  have hzero : P 0 := by
    simpa only [Submodule.coe_zero] using homogeneous 0 0
  induction a using DirectSum.Decomposition.inductionOn G.piece with
  | zero => exact hzero
  | add x y hx hy => exact add x y hx hy
  | @homogeneous p a =>
    cases p with
    | ofNat n => exact homogeneous n a
    | negSucc n =>
      have ha : a.val = 0 :=
        (Submodule.eq_bot_iff _).1 (hneg _ (Int.negSucc_lt_zero _)) _ a.prop
      simpa only [ha] using hzero

/-- Two linear maps over any scalar semiring on an internally graded module agree if they agree
on homogeneous elements. No compatibility between the scalar action and the grading is needed. -/
theorem linearMap_ext {S : Type*} [Semiring S] [Module S M]
    {N : Type w} [AddCommMonoid N] [Module S N]
    (G : InternalGrading R M ι) {f g : M →ₗ[S] N}
    (h : ∀ (p : ι) (x : M), x ∈ G.piece p → f x = g x) : f = g := by
  apply (Submodule.linearMap_eq_iff_of_span_eq_top f g
    (GradedModule.span_setOf_exists_mem_piece_eq_top S G.piece)).2
  rintro ⟨x, p, hx⟩
  exact h p x hx

/-- The components of an element in the span of a family `s p ⊆ C p` of homogeneous elements of
degree `p` lie in the matching `C p`. -/
theorem decompose_mem_of_mem_span_sigma (G : InternalGrading R M ι) (C : ι → Submodule R M)
    (s : ι → Set M) (hsC : ∀ p, s p ⊆ C p) (hCG : ∀ p, C p ≤ G.piece p) {z : M}
    (hz : z ∈ Submodule.span R (Set.range fun i : (Σ p : ι, s p) ↦ (i.2 : M))) (p : ι) :
    (DirectSum.decompose G.piece z p : M) ∈ C p := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i.1 = p
    · rw [DirectSum.decompose_of_mem_same _ (hi ▸ hCG _ (hsC _ i.2.property))]
      exact hi ▸ hsC _ i.2.property
    · rw [DirectSum.decompose_of_mem_ne _ (hCG _ (hsC _ i.2.property)) hi]
      exact (C p).zero_mem
  | zero => simp
  | add x y _ _ hx hy => simpa using (C p).add_mem hx hy
  | smul a x _ hx =>
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    exact (C p).smul_mem a hx

section Map

variable {N : Type w} [AddCommMonoid N] [Module R N]

private noncomputable def mapPiecesEquiv (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) :
    (⨁ p : ι, G.piece p) ≃ₗ[R] (⨁ p : ι, (G.piece p).map e.toLinearMap) :=
  DirectSum.congrLinearEquiv fun p ↦
    Submodule.equivMapOfInjective e.toLinearMap e.injective (G.piece p)

private theorem mapPiecesEquiv_lof (G : InternalGrading R M ι) (e : M ≃ₗ[R] N)
    (p : ι) (x : G.piece p) :
    mapPiecesEquiv G e (DirectSum.lof R ι (fun i ↦ G.piece i) p x) =
      DirectSum.lof R ι (fun i ↦ (G.piece i).map e.toLinearMap) p
        ((Submodule.equivMapOfInjective e.toLinearMap e.injective (G.piece p)).toLinearMap x) := by
  -- Expose the bundled linear map so the direct-sum application lemma can rewrite it.
  change (mapPiecesEquiv G e).toLinearMap
    (DirectSum.lof R ι (fun i ↦ G.piece i) p x) = _
  rw [mapPiecesEquiv, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof]

private theorem coeLinearMap_comp_mapPiecesEquiv (G : InternalGrading R M ι)
    (e : M ≃ₗ[R] N) :
    (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap) ∘ₗ
        (mapPiecesEquiv G e).toLinearMap =
      e.toLinearMap ∘ₗ DirectSum.coeLinearMap G.piece := by
  apply DirectSum.linearMap_ext R
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  calc
    (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
        ((mapPiecesEquiv G e).toLinearMap
          (DirectSum.lof R ι (fun i ↦ G.piece i) p x)) =
        (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
          (DirectSum.lof R ι (fun i ↦ (G.piece i).map e.toLinearMap) p
            ((Submodule.equivMapOfInjective e.toLinearMap e.injective
              (G.piece p)).toLinearMap x)) :=
      congrArg _ (mapPiecesEquiv_lof G e p x)
    _ = e x := by
      rw [DirectSum.coeLinearMap_lof]
      exact Submodule.coe_equivMapOfInjective_apply e.toLinearMap e.injective (G.piece p) x
    _ = e.toLinearMap (DirectSum.coeLinearMap G.piece
        (DirectSum.lof R ι (fun i ↦ G.piece i) p x)) := by
      rw [DirectSum.coeLinearMap_lof]
      rfl

/-- Transport an internal grading across a linear equivalence. The degree-`p` piece of the target
is the image of the degree-`p` piece of the source. -/
noncomputable def map (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) : InternalGrading R N ι where
  piece p := (G.piece p).map e.toLinearMap
  isInternal := by
    -- Expose `coeLinearMap` rather than its definitionally equal additive coercion so it can be
    -- composed with `mapPiecesEquiv` below.
    change Function.Bijective
      (DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap)
    let E := mapPiecesEquiv G e
    have hcomp : Function.Bijective
        ((DirectSum.coeLinearMap fun p : ι ↦ (G.piece p).map e.toLinearMap) ∘ₗ E.toLinearMap) := by
      rw [coeLinearMap_comp_mapPiecesEquiv]
      exact e.bijective.comp G.isInternal
    constructor
    · intro x y hxy
      obtain ⟨x', rfl⟩ := E.surjective x
      obtain ⟨y', rfl⟩ := E.surjective y
      exact congrArg E (hcomp.injective (by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hxy))
    · intro y
      obtain ⟨x, hx⟩ := hcomp.surjective y
      exact ⟨E x, by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using hx⟩

/-- The degree-`p` piece of a transported grading is the image of the original piece. -/
@[simp]
theorem map_piece (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι) :
    (G.map e).piece p = (G.piece p).map e.toLinearMap :=
  (rfl)

/-- Membership in a transported piece can be checked after applying the inverse equivalence.

This is not a `simp` lemma: `map_piece` already rewrites the left-hand side to a `Submodule.map`,
on which the `simp` set fires `Submodule.mem_map_equiv` to reach the same right-hand side. -/
theorem mem_map_piece_iff (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι) (y : N) :
    y ∈ (G.map e).piece p ↔ e.symm y ∈ G.piece p := by
  exact Submodule.mem_map_equiv (p := G.piece p) (e := e)

/-- A linear equivalence maps a homogeneous element into the transported piece of the same
degree. This is the special case of `mem_map_piece_iff` that `simp` already reaches. -/
theorem apply_mem_map_piece_iff (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι) (x : M) :
    e x ∈ (G.map e).piece p ↔ x ∈ G.piece p := by
  simp

/-- Membership in a grading transported to a universe lift is checked after lowering. -/
theorem mem_map_ulift_piece_iff (G : InternalGrading R M ι) (p : ι) (x : ULift.{w} M) :
    x ∈ (G.map (ULift.moduleEquiv : ULift.{w} M ≃ₗ[R] M).symm).piece p ↔ x.down ∈ G.piece p := by
  rw [mem_map_piece_iff, LinearEquiv.symm_symm, ULift.moduleEquiv_apply]

/-- The equivalence used to transport a grading is homogeneous of degree zero. -/
theorem isHomogeneous_map [AddMonoid ι] (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) :
    LinearMap.IsHomogeneous e.toLinearMap G.piece (G.map e).piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  simpa using hx

/-- The inverse of an equivalence used to transport a grading is homogeneous of degree zero. -/
theorem isHomogeneous_map_symm [AddMonoid ι] (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) :
    LinearMap.IsHomogeneous e.symm.toLinearMap (G.map e).piece G.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p y hy
  simpa using hy

/-- Transport along the identity equivalence leaves an internal grading unchanged. -/
@[simp]
theorem map_refl (G : InternalGrading R M ι) : G.map (LinearEquiv.refl R M) = G := by
  apply InternalGrading.ext
  intro p
  apply Submodule.ext
  intro x
  simp

/-- Successive transport agrees with transport along the composite equivalence. -/
@[simp]
theorem map_trans {P : Type*} [AddCommMonoid P] [Module R P]
    (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) :
    (G.map e).map f = G.map (e.trans f) := by
  apply InternalGrading.ext
  intro p
  apply Submodule.ext
  intro x
  simp

/-- Transporting a finitely generated homogeneous piece across a linear equivalence preserves finite
generation. -/
instance finite_map_piece (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (p : ι)
    [Module.Finite R (G.piece p)] : Module.Finite R ((G.map e).piece p) := by
  rw [map_piece]
  infer_instance

end Map

section RangeCoe

/-- The internal grading on the range of an injective `DirectSum.coeLinearMap C`, transported from
the summands of `⨁ p, C p`. -/
noncomputable def ofRangeCoe (C : ι → Submodule R M)
    (hinj : Function.Injective (DirectSum.coeLinearMap C)) :
    InternalGrading R (LinearMap.range (DirectSum.coeLinearMap C)) ι :=
  (ofDecomposition (DirectSum.summand R (fun p ↦ C p))).map
    (LinearEquiv.ofInjective (DirectSum.coeLinearMap C) hinj)

/-- An element of `LinearMap.range (DirectSum.coeLinearMap C)` lies in the degree-`p` piece of
`ofRangeCoe C hinj` iff its underlying value in `M` lies in `C p`. -/
@[simp]
theorem mem_ofRangeCoe_piece_iff (C : ι → Submodule R M)
    (hinj : Function.Injective (DirectSum.coeLinearMap C))
    (p : ι) (x : LinearMap.range (DirectSum.coeLinearMap C)) :
    x ∈ (ofRangeCoe C hinj).piece p ↔ x.val ∈ C p := by
  rw [ofRangeCoe, map_piece, ofDecomposition_piece, DirectSum.summand_def]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.ofInjective_apply,
        DirectSum.coeLinearMap_lof]
      using t.property
  · refine ⟨DirectSum.lof R ι (fun q ↦ C q) p ⟨x.val, hx⟩, ⟨⟨x.val, hx⟩, rfl⟩, Subtype.ext ?_⟩
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.ofInjective_apply,
        DirectSum.coeLinearMap_lof]

end RangeCoe

/-- An additive map that vanishes on every homogeneous piece except degree `i` sees only the
degree-`i` component of each argument. -/
theorem map_eq_map_decompose {N : Type w} [AddCommMonoid N] (G : InternalGrading R M ι)
    (f : M →+ N) {i : ι}
    (hf : ∀ j (x : M), x ∈ G.piece j → j ≠ i → f x = 0) (x : M) :
    f x = f (DirectSum.decompose G.piece x i : M) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose G.piece x]
  rw [map_sum]
  refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun hi ↦ ?_
  · exact hf j _ (DirectSum.decompose G.piece x j).property hj
  · rw [DFinsupp.notMem_support_iff.mp hi, Submodule.coe_zero, map_zero]

end InternalGrading

/-- When all homogeneous pieces outside degree `i` vanish, every element has degree `i`. -/
theorem InternalGrading.mem_piece_of_piece_eq_bot {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {ι : Type*} [DecidableEq ι] (G : InternalGrading R M ι) {i : ι}
    (hG : ∀ j, j ≠ i → G.piece j = ⊥) (x : M) : x ∈ G.piece i :=
  DirectSum.mem_of_forall_ne_eq_bot hG x

section LinearMapIsHomogeneous

variable {R S : Type*} {M : Type v} {N : Type w} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [Module S M] [AddCommMonoid N] [Module R N] [Module S N]

/-- The inverse of a degree-zero homogeneous linear equivalence of additive decompositions is
again homogeneous of degree zero. The homogeneous pieces need only be additive subobjects;
no scalar closure is required. -/
theorem _root_.LinearMap.IsHomogeneous.linearEquiv_symm {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {σM σN : Type*} [SetLike σM M] [SetLike σN N]
    [AddSubmonoidClass σM M] [AddSubmonoidClass σN N]
    {ℳ : ι → σM} {𝓝 : ι → σN} [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝓝] {e : M ≃ₗ[S] N}
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝓝 0) :
    LinearMap.IsHomogeneous e.symm.toLinearMap 𝓝 ℳ 0 := by
  -- The restrictions `ep p : ℳ p → 𝓝 p` assemble to a map of direct sums lying over
  -- `e`; it is surjective because `e` and both decompositions are, hence so is each `ep p`.
  let ep : (p : ι) → ℳ p →+ 𝓝 p := fun p ↦
    { toFun := fun x ↦ ⟨e.toLinearMap x, by simpa only [add_zero] using he.map_mem x.property⟩
      map_zero' := Subtype.ext (map_zero e.toLinearMap)
      map_add' := fun x y ↦ Subtype.ext (map_add e.toLinearMap (x : M) (y : M)) }
  have hcomm : (DirectSum.coeAddMonoidHom 𝓝).comp (DirectSum.map ep) =
      e.toAddEquiv.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom ℳ) := by
    apply DirectSum.addHom_ext
    intro p x
    simp [ep]
  have hmap_surj : Function.Surjective (DirectSum.map ep) := by
    intro y
    obtain ⟨x, hx⟩ := (DirectSum.Decomposition.isInternal ℳ).surjective
      (e.symm (DirectSum.coeAddMonoidHom 𝓝 y))
    refine ⟨x, (DirectSum.Decomposition.isInternal 𝓝).injective ?_⟩
    have hc := DFunLike.congr_fun hcomm x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hx] at hc
    exact hc.trans (e.apply_symm_apply _)
  -- A degree-`p` element `y` is `e x` for some `x` of degree `p`, so `e.symm y = x`.
  rw [LinearMap.isHomogeneous_def]
  intro p y hy
  obtain ⟨x, hx⟩ := (DirectSum.map_surjective ep).mp hmap_surj p ⟨y, hy⟩
  have hxy : e.symm y = x := by
    rw [← e.symm_apply_apply (x : M)]
    exact congrArg e.symm (congrArg Subtype.val hx).symm
  simpa only [add_zero, LinearEquiv.coe_toLinearMap, hxy] using x.property

/-- A degree-zero equivalence of additive decompositions preserves and reflects each piece.
The homogeneous pieces need only be additive subobjects. -/
theorem _root_.LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {σM σN : Type*} [SetLike σM M] [SetLike σN N]
    [AddSubmonoidClass σM M] [AddSubmonoidClass σN N]
    {ℳ : ι → σM} {𝓝 : ι → σN} [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition 𝓝] {e : M ≃ₗ[S] N}
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝓝 0) (p : ι) (x : M) :
    e x ∈ 𝓝 p ↔ x ∈ ℳ p := by
  constructor
  · intro hx
    simpa only [add_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
      he.linearEquiv_symm.map_mem hx
  · intro hx
    simpa only [add_zero, LinearEquiv.coe_toLinearMap] using he.map_mem hx

/-- Restrict a degree-zero homogeneous equivalence to one piece of submodule decompositions. -/
noncomputable def _root_.LinearMap.IsHomogeneous.pieceEquiv
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {e : M ≃ₗ[R] N}
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝓝 0) (p : ι) :
    ℳ p ≃ₗ[R] 𝓝 p :=
  e.ofSubmodules _ _ (by
    ext y
    rw [Submodule.mem_map_equiv, ← he.linearEquiv_mem_piece_iff p,
      LinearEquiv.apply_symm_apply])

/-- The piece equivalence applies the original equivalence to the underlying element. -/
@[simp]
theorem _root_.LinearMap.IsHomogeneous.coe_pieceEquiv_apply
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {e : M ≃ₗ[R] N}
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝓝 0) (p : ι) (x : ℳ p) :
    (he.pieceEquiv p x : N) = e x.val := by
  rw [LinearMap.IsHomogeneous.pieceEquiv, LinearEquiv.ofSubmodules_apply]

/-- The inverse piece equivalence applies the original inverse to the underlying element. -/
@[simp]
theorem _root_.LinearMap.IsHomogeneous.coe_pieceEquiv_symm_apply
    {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {e : M ≃ₗ[R] N}
    (he : LinearMap.IsHomogeneous e.toLinearMap ℳ 𝓝 0) (p : ι) (x : 𝓝 p) :
    ((he.pieceEquiv p).symm x : M) = e.symm x.val := by
  rw [LinearMap.IsHomogeneous.pieceEquiv, LinearEquiv.ofSubmodules_symm_apply]

/-- A homogeneous linear map whose degree `r` shifts degrees injectively carries the degree-`p`
piece onto the elements of its image of degree `p + r`. When addition of degrees is cancellative,
this is `LinearMap.IsHomogeneous.map_piece_eq_inf_range`. -/
theorem _root_.LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_injective
    {ι : Type*} [DecidableEq ι] [Add ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {g : M →ₗ[R] N} {r : ι}
    (hg : LinearMap.IsHomogeneous g ℳ 𝓝 r) (hr : Function.Injective (· + r)) (p : ι) :
    (ℳ p).map g = 𝓝 (p + r) ⊓ _root_.LinearMap.range g := by
  refine le_antisymm (fun _ ⟨x, hx, hgx⟩ ↦ ⟨hgx ▸ hg.map_mem hx, x, hgx⟩) ?_
  rintro y ⟨hy, x, rfl⟩
  refine ⟨DirectSum.decompose ℳ x p, SetLike.coe_mem _, ?_⟩
  have h := DirectSum.map_decompose_shift ℳ 𝓝 g.toAddMonoidHom (· + r) hr
    (fun _ _ hx ↦ hg.map_mem hx) p x
  exact h.trans (DirectSum.decompose_of_mem_same 𝓝 hy)

/-- A homogeneous linear map of degree zero carries the degree-`p` piece onto the elements of its
image of degree `p`. Addition of degrees need be neither associative nor cancellative. -/
theorem _root_.LinearMap.IsHomogeneous.map_piece_eq_inf_range_of_degree_zero
    {ι : Type*} [DecidableEq ι] [AddZeroClass ι]
    {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {g : M →ₗ[R] N}
    (hg : LinearMap.IsHomogeneous g ℳ 𝓝 0) (p : ι) :
    (ℳ p).map g = 𝓝 p ⊓ _root_.LinearMap.range g := by
  simpa only [add_zero] using hg.map_piece_eq_inf_range_of_injective
    (fun _ _ h ↦ by simpa only [add_zero] using h) p

section Decompose

variable {ι : Type*} [DecidableEq ι] [AddRightCancelMonoid ι]
  {R S : Type*} {M : Type v} {N : Type w} [Semiring R] [Semiring S]
  [AddCommMonoid M] [Module R M] [Module S M]
  [AddCommMonoid N] [Module R N] [Module S N]
  {f : M →ₗ[S] N} {r : ι}

/-- A homogeneous linear map of degree `r` carries the degree-`p` component of an element to the
degree-`(p + r)` component of its image.  The gradings are any families of submodules with
`DirectSum.Decomposition` instances, so this applies to the pieces of internal gradings and to
Mathlib's graded algebras alike. -/
theorem _root_.LinearMap.IsHomogeneous.map_decompose
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝] (hf : LinearMap.IsHomogeneous f ℳ 𝓝 r)
    (p : ι) (x : M) :
    f (DirectSum.decompose ℳ x p : M) = (DirectSum.decompose 𝓝 (f x) (p + r) : N) :=
  DirectSum.map_decompose_shift ℳ 𝓝 f.toAddMonoidHom (· + r)
    (add_left_injective r) (fun _ _ hx ↦ hf.map_mem hx) p x

/-- An injective homogeneous linear map of degree `r` reflects degrees: an element whose image has
degree `p + r` has degree `p`. -/
theorem _root_.LinearMap.IsHomogeneous.mem_of_injective
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝] (hf : LinearMap.IsHomogeneous f ℳ 𝓝 r)
    (hinj : Function.Injective f) {p : ι} {x : M} (hx : f x ∈ 𝓝 (p + r)) : x ∈ ℳ p := by
  -- `x` and its degree-`p` component have the same image, the degree-`(p + r)` component of
  -- `f x`, which is `f x` itself.
  have hxp : (DirectSum.decompose ℳ x p : M) = x :=
    hinj (by rw [hf.map_decompose, DirectSum.decompose_of_mem_same 𝓝 hx])
  exact hxp ▸ SetLike.coe_mem _

/-- A homogeneous linear map of degree `r` carries the degree-`p` piece onto the elements of its
image of degree `p + r`. The gradings are any families of submodules with
`DirectSum.Decomposition` instances, such as the pieces of internal gradings. -/
theorem _root_.LinearMap.IsHomogeneous.map_piece_eq_inf_range {g : M →ₗ[R] N}
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝]
    (hg : LinearMap.IsHomogeneous g ℳ 𝓝 r) (p : ι) :
    (ℳ p).map g = 𝓝 (p + r) ⊓ _root_.LinearMap.range g :=
  hg.map_piece_eq_inf_range_of_injective (add_left_injective r) p

/-- **Homogeneous lifts through a map compatible with projections.** Let `f` be homogeneous of
degree `r`, and let `P` and `Q` be degree-zero homogeneous endomorphisms with
`f ∘ P = Q ∘ f`, such as projections onto matching summands. An element `y` of the image of `f`
of degree `p + r` fixed by `Q` is the image of an element of degree `p` in the image of `P`: the
image under `P` of the degree-`p` component of any preimage of `y`. -/
theorem _root_.LinearMap.IsHomogeneous.exists_mem_range_eq_of_comp_eq
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝓝 : ι → Submodule R N} [DirectSum.Decomposition 𝓝] (hf : LinearMap.IsHomogeneous f ℳ 𝓝 r)
    {P : M →ₗ[S] M} {Q : N →ₗ[S] N} (hP : LinearMap.IsHomogeneous P ℳ ℳ 0)
    (hPQ : f ∘ₗ P = Q ∘ₗ f) {p : ι} {y : N} (hy : y ∈ 𝓝 (p + r))
    (hyf : y ∈ _root_.LinearMap.range f) (hQy : Q y = y) :
    ∃ x ∈ ℳ p, x ∈ _root_.LinearMap.range P ∧ f x = y := by
  obtain ⟨w, rfl⟩ := hyf
  refine ⟨P (DirectSum.decompose ℳ w p), by simpa using hP.map_mem (SetLike.coe_mem _),
    _root_.LinearMap.mem_range_self _ _, ?_⟩
  rw [← _root_.LinearMap.comp_apply, hPQ, _root_.LinearMap.comp_apply, hf.map_decompose,
    DirectSum.decompose_of_mem_same 𝓝 hy, hQy]

variable {G : InternalGrading R M ι} {H : InternalGrading R N ι}

/-- The kernel of a homogeneous linear map is a homogeneous submodule. -/
theorem _root_.LinearMap.IsHomogeneous.isHomogeneous_ker
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    DirectSum.SetLike.IsHomogeneous G.piece (_root_.LinearMap.ker f) := fun p x hx ↦ by
  rw [_root_.LinearMap.mem_ker] at hx ⊢
  rw [hf.map_decompose, hx, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

end Decompose

/-- Restricting a degree-zero homogeneous map to a graded piece commutes with decomposition into
homogeneous components, for degrees in any additive monoid. -/
@[simp]
theorem _root_.LinearMap.IsHomogeneous.restrict_decompose {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {g : M →ₗ[R] N} {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    {𝒩 : ι → Submodule R N} [DirectSum.Decomposition 𝒩]
    (hg : LinearMap.IsHomogeneous g ℳ 𝒩 0) (k : ι) (x : M) :
    hg.restrict k (DirectSum.decompose ℳ x k) = DirectSum.decompose 𝒩 (g x) k := by
  apply Subtype.ext
  rw [hg.coe_restrict_apply]
  exact DirectSum.map_decompose_shift ℳ 𝒩 g.toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ by
      simpa only [_root_.LinearMap.toAddMonoidHom_coe, id_eq, add_zero] using hg.map_mem hx) k x

/-- The image of a homogeneous linear map is a homogeneous submodule, for degrees in any
additive monoid. -/
theorem _root_.LinearMap.IsHomogeneous.isHomogeneous_range {ι : Type*} [DecidableEq ι] [AddMonoid ι]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {f : M →ₗ[S] N} {r : ι}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) :
    DirectSum.SetLike.IsHomogeneous H.piece (_root_.LinearMap.range f) := by
  rintro q _ ⟨x, rfl⟩
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous p x =>
    by_cases hpq : p + r = q
    · subst q
      rw [DirectSum.decompose_of_mem_same H.piece (hf.map_mem x.property)]
      exact ⟨x, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne H.piece (hf.map_mem x.property) hpq]
      exact Submodule.zero_mem _
  | add x y hx hy => simpa using Submodule.add_mem _ hx hy

end LinearMapIsHomogeneous

section RelativeBoundary

open _root_.DirectSum

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {𝒢 : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N}
  [DirectSum.Decomposition 𝒢] [DirectSum.Decomposition 𝒩]

/-- Summing the components of `y` of degrees `i - 1`, over a set of degrees `i` containing the
support of `y` shifted up by one, recovers `y`. -/
private theorem sum_decompose_sub_one [∀ (i) (x : 𝒩 i), Decidable (x ≠ 0)] {F : Finset ℤ}
    (y : N) (hF : (decompose 𝒩 y).support.image (· + 1) ⊆ F) :
    ∑ i ∈ F, (decompose 𝒩 y (i - 1) : N) = y := by
  rw [← Finset.sum_subset hF fun i _ hi ↦ by
      rw [DFinsupp.notMem_support_iff.1 fun h ↦
        hi (Finset.mem_image.2 ⟨_, h, sub_add_cancel i 1⟩), ZeroMemClass.coe_zero],
    Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel_right]).trans
    (sum_support_decompose 𝒩 y)

/-- **Relative cycles are relative boundaries once homogeneous ones are.** For maps of graded
modules `Φ : M → N`, of degree `0`, and differentials `dM`, `dN` of degree `1`, and homogeneous
submodules `A` of `M` and `S`, `T` of `N`: if every homogeneous pair `(x, y)` with `dM x ∈ A`,
`y ∈ T` and `Φ x - dN y ∈ S` is `(dM u, Φ u + dN v)` modulo `A` and `S`, with `v ∈ T`, then so is
every pair. -/
theorem exists_relative_boundary_of_forall_homogeneous {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {Φ : M →ₗ[R] N} (hdM : LinearMap.IsHomogeneous dM 𝒢 𝒢 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hΦ : LinearMap.IsHomogeneous Φ 𝒢 𝒩 0)
    {A : Submodule R M} {S T : Submodule R N} (hA : DirectSum.SetLike.IsHomogeneous 𝒢 A)
    (hS : DirectSum.SetLike.IsHomogeneous 𝒩 S) (hT : DirectSum.SetLike.IsHomogeneous 𝒩 T)
    (H : ∀ i, ∀ x ∈ 𝒢 i, ∀ y ∈ 𝒩 (i - 1), dM x ∈ A → y ∈ T → Φ x - dN y ∈ S →
      ∃ u v, v ∈ T ∧ dM u - x ∈ A ∧ Φ u + dN v - y ∈ S)
    {x : M} {y : N} (hx : dM x ∈ A) (hy : y ∈ T) (hxy : Φ x - dN y ∈ S) :
    ∃ u v, v ∈ T ∧ dM u - x ∈ A ∧ Φ u + dN v - y ∈ S := by
  classical
  -- The pair `(x, y)` splits into the homogeneous pairs `(xᵢ, yᵢ₋₁)`.
  have key (i : ℤ) : ∃ u v, v ∈ T ∧ dM u - (decompose 𝒢 x i : M) ∈ A ∧
      Φ u + dN v - (decompose 𝒩 y (i - 1) : N) ∈ S := by
    refine H i _ (SetLike.coe_mem _) _ (SetLike.coe_mem _) ?_ (hT _ hy) ?_
    · rw [hdM.map_decompose]
      exact hA _ hx
    · rw [hΦ.map_decompose, hdN.map_decompose, add_zero, sub_add_cancel]
      simpa [decompose_sub] using hS i hxy
  choose u v hv hu huv using key
  let F : Finset ℤ := (decompose 𝒢 x).support ∪ (decompose 𝒩 y).support.image (· + 1)
  have hx' : ∑ i ∈ F, (decompose 𝒢 x i : M) = x := by
    rw [← Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      rw [DFinsupp.notMem_support_iff.1 hi, ZeroMemClass.coe_zero]]
    exact sum_support_decompose 𝒢 x
  have hy' := sum_decompose_sub_one y (F := F) Finset.subset_union_right
  refine ⟨∑ i ∈ F, u i, ∑ i ∈ F, v i, sum_mem fun i _ ↦ hv i, ?_, ?_⟩
  · rw [map_sum, ← hx', ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ ↦ hu i
  · rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← hy', ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ ↦ huv i

/-- **Relative cycles are relative boundaries once homogeneous ones are**, the absolute case of
`TauCeti.exists_relative_boundary_of_forall_homogeneous`: if every homogeneous relative cycle
`(x, y)` of `Φ`, with `dM x = 0` and `Φ x = dN y`, is a relative boundary `(dM u, Φ u + dN v)`,
then so is every relative cycle. -/
theorem exists_differential_eq_and_add_eq_of_forall_homogeneous {dM : M →ₗ[R] M}
    {dN : N →ₗ[R] N} {Φ : M →ₗ[R] N} (hdM : LinearMap.IsHomogeneous dM 𝒢 𝒢 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hΦ : LinearMap.IsHomogeneous Φ 𝒢 𝒩 0)
    (H : ∀ i, ∀ x ∈ 𝒢 i, ∀ y ∈ 𝒩 (i - 1), dM x = 0 → Φ x = dN y →
      ∃ u v, dM u = x ∧ Φ u + dN v = y)
    {x : M} {y : N} (hx : dM x = 0) (hxy : Φ x = dN y) :
    ∃ u v, dM u = x ∧ Φ u + dN v = y := by
  obtain ⟨u, v, -, hu, huv⟩ := exists_relative_boundary_of_forall_homogeneous hdM hdN hΦ
    (A := ⊥) (S := ⊥) (T := ⊤) (fun _ _ hm ↦ by simp [(Submodule.mem_bot R).1 hm])
    (fun _ _ hm ↦ by simp [(Submodule.mem_bot R).1 hm]) (fun _ _ _ ↦ Submodule.mem_top)
    (fun i x hx y hy hdx _ hxy ↦ by
      obtain ⟨u, v, hu, huv⟩ := H i x hx y hy ((Submodule.mem_bot R).1 hdx)
        (sub_eq_zero.1 ((Submodule.mem_bot R).1 hxy))
      exact ⟨u, v, Submodule.mem_top, by simp [hu], by simp [huv]⟩)
    (x := x) (y := y) (by simp [hx]) Submodule.mem_top (by simp [hxy])
  exact ⟨u, v, sub_eq_zero.1 ((Submodule.mem_bot R).1 hu),
    sub_eq_zero.1 ((Submodule.mem_bot R).1 huv)⟩

/-- **The homogeneous components of a relative boundary.** For a map `Φ : M → N` of graded modules
of degree `0` and differentials `dM`, `dN` of degree `1`, let `(dM u, Φ u + dN v) = (x, y)` with
`x` of degree `n + 1` and `y` of degree `n`. Then the components of `u` in degree `n` and of `v` in
degree `n - 1` bound the same relative cycle `(x, y)`. -/
theorem map_decompose_eq_and_add_map_decompose_eq {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {Φ : M →ₗ[R] N} (hdM : LinearMap.IsHomogeneous dM 𝒢 𝒢 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hΦ : LinearMap.IsHomogeneous Φ 𝒢 𝒩 0)
    {n : ℤ} {x u : M} {y v : N} (hx : x ∈ 𝒢 (n + 1)) (hy : y ∈ 𝒩 n) (hu : dM u = x)
    (huv : Φ u + dN v = y) :
    dM (decompose 𝒢 u n) = x ∧ Φ (decompose 𝒢 u n) + dN (decompose 𝒩 v (n - 1)) = y := by
  refine ⟨?_, ?_⟩
  · rw [hdM.map_decompose, hu, decompose_of_mem_same _ hx]
  · rw [hΦ.map_decompose, hdN.map_decompose, add_zero, sub_add_cancel, ← Submodule.coe_add,
      ← DirectSum.add_apply, ← decompose_add, huv, decompose_of_mem_same _ hy]

/-- **Homogeneous relative boundaries.** For a map `Φ : M → N` of graded modules of degree `0` and
differentials `dM`, `dN` of degree `1`: if every relative cycle `(x, y)`, with `dM x = 0` and
`Φ x = dN y`, is a relative boundary `(dM u, Φ u + dN v)`, then a homogeneous relative cycle, with
`x` of degree `n + 1` and `y` of degree `n`, is the relative boundary of homogeneous elements of
degrees `n` and `n - 1`: take homogeneous components. -/
theorem exists_mem_relative_boundary_of_forall_exists {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {Φ : M →ₗ[R] N} (hdM : LinearMap.IsHomogeneous dM 𝒢 𝒢 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hΦ : LinearMap.IsHomogeneous Φ 𝒢 𝒩 0)
    (H : ∀ x y, dM x = 0 → Φ x = dN y → ∃ u v, dM u = x ∧ Φ u + dN v = y)
    {n : ℤ} {x : M} {y : N} (hx : x ∈ 𝒢 (n + 1)) (hy : y ∈ 𝒩 n) (hdx : dM x = 0)
    (hxy : Φ x = dN y) :
    ∃ u ∈ 𝒢 n, ∃ v ∈ 𝒩 (n - 1), dM u = x ∧ Φ u + dN v = y := by
  obtain ⟨u, v, hu, huv⟩ := H x y hdx hxy
  exact ⟨_, SetLike.coe_mem (decompose 𝒢 u n), _, SetLike.coe_mem (decompose 𝒩 v (n - 1)),
    map_decompose_eq_and_add_map_decompose_eq hdM hdN hΦ hx hy hu huv⟩

/-- **Relative cycles of a map factoring through a relative quasi-isomorphism are relative
boundaries.** Let `Φ = π ∘ Ψ` for maps `Ψ : M → P` and `π : P → N` of graded modules of degree `0`,
where `π` commutes with differentials `dP`, `dN` of degree `1`. Let `Z` be a homogeneous submodule
of `P` and `S`, `T` homogeneous submodules of `N`, with `π` sending `P` into `T` and `Z` into `S`.
Assume that

* `Ψ` commutes with the differentials modulo `Z` on homogeneous elements (`hΨd`);
* `π` induces a quasi-isomorphism from `P / Z` to `T / S`, written on relative cycles (`hπq`);
* `Ψ` induces, in every degree, an injection (`hinj`) and a surjection (`hsurj`) from the homology
  of `(M, dM)` to that of `P / Z`, written on cycles.

Then every relative cycle `(x, y)` of `Φ`, with `dM x = 0`, `y ∈ T` and `Φ x - dN y ∈ S`, is a
relative boundary `(dM x', Φ x' + dN y')` with `y' ∈ T`, modulo `S`. -/
theorem exists_relative_boundary_of_comp {P : Type*} [AddCommGroup P] [Module R P]
    {𝒦 : ℤ → Submodule R P} [DirectSum.Decomposition 𝒦] {dM : M →ₗ[R] M} {dP : P →ₗ[R] P}
    {dN : N →ₗ[R] N} {Ψ : M →ₗ[R] P} {π : P →ₗ[R] N} {Φ : M →ₗ[R] N}
    (hdM : LinearMap.IsHomogeneous dM 𝒢 𝒢 1) (hdP : LinearMap.IsHomogeneous dP 𝒦 𝒦 1)
    (hdN : LinearMap.IsHomogeneous dN 𝒩 𝒩 1) (hΨ : LinearMap.IsHomogeneous Ψ 𝒢 𝒦 0)
    (hπ : LinearMap.IsHomogeneous π 𝒦 𝒩 0) (hΦ : ∀ x, π (Ψ x) = Φ x)
    (hπd : ∀ x, dN (π x) = π (dP x)) {Z : Submodule R P} {S T : Submodule R N}
    (hZ : DirectSum.SetLike.IsHomogeneous 𝒦 Z) (hS : DirectSum.SetLike.IsHomogeneous 𝒩 S)
    (hT : DirectSum.SetLike.IsHomogeneous 𝒩 T) (hπT : ∀ x, π x ∈ T) (hπZ : ∀ x ∈ Z, π x ∈ S)
    (hΨd : ∀ i, ∀ x ∈ 𝒢 i, dP (Ψ x) - Ψ (dM x) ∈ Z)
    (hπq : ∀ x, dP x ∈ Z → ∀ y ∈ T, π x - dN y ∈ S →
      ∃ u v, v ∈ T ∧ dP u - x ∈ Z ∧ π u + dN v - y ∈ S)
    (hinj : ∀ i, ∀ x ∈ 𝒢 i, dM x = 0 → ∀ u ∈ 𝒦 (i - 1), Ψ x - dP u ∈ Z →
      ∃ x' ∈ 𝒢 (i - 1), dM x' = x)
    (hsurj : ∀ i, ∀ r ∈ 𝒦 i, dP r ∈ Z → ∃ x u, dM x = 0 ∧ r - Ψ x - dP u ∈ Z)
    {x : M} {y : N} (hx : dM x = 0) (hy : y ∈ T) (hxy : Φ x - dN y ∈ S) :
    ∃ x' y', y' ∈ T ∧ dM x' = x ∧ Φ x' + dN y' - y ∈ S := by
  classical
  have hΨ' {i : ℤ} {x : M} (hx : x ∈ 𝒢 i) : Ψ x ∈ 𝒦 i := by simpa using hΨ.map_mem hx
  have hΦ' : LinearMap.IsHomogeneous Φ 𝒢 𝒩 0 := LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
    rw [← hΦ]
    exact hπ.map_mem (hΨ' hx)
  have H (i : ℤ) (x : M) (hxi : x ∈ 𝒢 i) (y : N) (hyi : y ∈ 𝒩 (i - 1))
      (hdx : dM x ∈ (⊥ : Submodule R M)) (hy : y ∈ T) (hxy : Φ x - dN y ∈ S) :
      ∃ u v, v ∈ T ∧ dM u - x ∈ (⊥ : Submodule R M) ∧ Φ u + dN v - y ∈ S := by
    rw [Submodule.mem_bot] at hdx
    -- Lift the relative cycle `Ψ x` of `P / Z` along `π`, keeping the components of the degrees of
    -- `x` and `y`.
    obtain ⟨u, v, hv, hu, huv⟩ := hπq _ (by simpa [hdx] using hΨd i x hxi) y hy (by rwa [hΦ])
    set u₀ := (decompose 𝒦 u (i - 1) : P)
    set v₀ := (decompose 𝒩 v (i - 1 - 1) : N)
    have hu₀ : dP u₀ - Ψ x ∈ Z := by
      have h := hZ i hu
      rwa [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, ← sub_add_cancel i 1,
        ← hdP.map_decompose, sub_add_cancel, decompose_of_mem_same _ (hΨ' hxi)] at h
    have huv₀ : π u₀ + dN v₀ - y ∈ S := by
      have h := hS (i - 1) huv
      rwa [decompose_sub, decompose_add, DirectSum.sub_apply, DirectSum.add_apply,
        AddSubgroupClass.coe_sub, AddMemClass.coe_add, decompose_of_mem_same _ hyi,
        ← add_zero (i - 1), ← hπ.map_decompose, add_zero, ← sub_add_cancel (i - 1) 1,
        ← hdN.map_decompose, sub_add_cancel] at h
    -- `x` is a boundary `dM x'`, and `u₀ - Ψ x'` is a relative cycle of `P / Z`.
    obtain ⟨x', hx'i, rfl⟩ :=
      hinj i x hxi hdx u₀ (SetLike.coe_mem _) (neg_sub (dP u₀) (Ψ x) ▸ neg_mem hu₀)
    have hr : dP (u₀ - Ψ x') ∈ Z := by
      convert sub_mem hu₀ (hΨd _ x' hx'i) using 1
      rw [map_sub]
      abel
    -- That relative cycle is `Ψ z` up to a relative boundary `dP w`.
    obtain ⟨z, w, hz, hzw⟩ :=
      hsurj (i - 1) _ (sub_mem (SetLike.coe_mem _) (hΨ' hx'i)) hr
    refine ⟨x' + z, π w + v₀, add_mem (hπT w) (hT _ hv), ?_, ?_⟩
    · simp [hz]
    · convert sub_mem huv₀ (hπZ _ hzw) using 1
      rw [map_add, map_add, ← hΦ, ← hΦ, hπd]
      simp only [map_sub]
      abel
  obtain ⟨x', y', hy', hx', hxy'⟩ := exists_relative_boundary_of_forall_homogeneous (A := ⊥)
    hdM hdN hΦ' (fun _ _ hx ↦ by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, decompose_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero]) hS hT H
    ((Submodule.mem_bot R).2 hx) hy hxy
  exact ⟨x', y', hy', sub_eq_zero.1 ((Submodule.mem_bot R).1 hx'), hxy'⟩

end RelativeBoundary

namespace InternalGrading

section Semiring

variable {k : Type u} [Semiring k] {A : Type v} [Semiring A] [Module k A]
  {M : Type w} [AddCommMonoid M] [Module k M] [Module A M]
  (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜]
  {G : InternalGrading k M ℤ} [SetLike.GradedSMul 𝒜 G.piece]

/-- Over a scalar semiring graded with a lower bound, an internally graded module finitely generated
over `A` has grading bounded below: all homogeneous pieces strictly below some degree vanish. -/
theorem exists_piece_eq_bot_of_lt_of_moduleFinite [Module.Finite A M]
    {b : ℤ} (h𝒜 : ∀ i < b, 𝒜 i = ⊥) :
    ∃ b : ℤ, ∀ p < b, G.piece p = ⊥ := by
  obtain ⟨b, hb⟩ := GradedModule.exists_forall_lt_forall_mem_piece_eq_zero 𝒜 G.piece id
    (fun i hi ↦ (Submodule.eq_bot_iff _).mp (h𝒜 i hi)) fun i j a ha x hx ↦ by
      rw [id_eq, add_comm]
      exact SetLike.GradedSMul.smul_mem ha hx
  exact ⟨b, fun p hp ↦ (Submodule.eq_bot_iff _).mpr (hb p hp)⟩

end Semiring

end InternalGrading

section FiniteSupport

variable {ι : Type*} [DecidableEq ι]
  {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A finitely generated internally graded module has only finitely many nonzero homogeneous
pieces. -/
theorem InternalGrading.finite_piece_ne_bot (G : InternalGrading R M ι) [Module.Finite R M] :
    {p | G.piece p ≠ ⊥}.Finite :=
  G.isInternal.submodule_iSupIndep.finite_ne_bot_of_fg
    (by rw [G.isInternal.submodule_iSup_eq_top]; exact Module.Finite.fg_top)

/-- For a finitely generated internally graded module there is a degree strictly below
which all pieces vanish. In a preorder a minimal support degree suffices. -/
theorem InternalGrading.exists_piece_eq_bot_of_lt_of_finite [Preorder ι] [Nonempty ι]
    (G : InternalGrading R M ι) [Module.Finite R M] :
    ∃ b : ι, ∀ p < b, G.piece p = ⊥ := by
  obtain ⟨b, _, hb⟩ := (G.finite_piece_ne_bot.insert (Classical.arbitrary ι)).exists_minimal
    (Set.insert_nonempty _ _)
  exact ⟨b, fun _ hp ↦ of_not_not fun h ↦ hp.not_ge (hb (Set.mem_insert_of_mem _ h) hp.le)⟩

/-- Summing the homogeneous components over the finite set of nonzero pieces reconstructs the
original element. -/
theorem InternalGrading.sum_decompose_toFinset (G : InternalGrading R M ι)
    (hG : {p | G.piece p ≠ ⊥}.Finite) (x : M) :
    ∑ p ∈ hG.toFinset, (DirectSum.decompose G.piece x p : M) = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose G.piece x]
  refine (Finset.sum_subset (fun p hp ↦ ?_) fun p _ hp ↦ ?_).symm
  · refine hG.mem_toFinset.mpr fun hbot ↦ DFinsupp.mem_support_iff.mp hp
      (Submodule.coe_eq_zero.mp
        ((Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose G.piece x p).property))
  · rw [DFinsupp.notMem_support_iff.mp hp]
    simp

/-- A nonzero finitely generated internally graded module over a linearly ordered index has a top
degree `p`: all pieces above `p` vanish and the piece at `p` does not. -/
theorem InternalGrading.exists_top_piece [LinearOrder ι] (G : InternalGrading R M ι)
    [Module.Finite R M] [Nontrivial M] :
    ∃ p, (∀ q, p < q → G.piece q = ⊥) ∧ G.piece p ≠ ⊥ := by
  have hfin := G.finite_piece_ne_bot
  -- A nonzero element has a nonzero homogeneous component, so some piece is nonzero.
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hne : hfin.toFinset.Nonempty := by
    by_contra h
    apply hx
    rw [← G.sum_decompose_toFinset hfin x, Finset.not_nonempty_iff_eq_empty.1 h,
      Finset.sum_empty]
  refine ⟨hfin.toFinset.max' hne, fun q hq => ?_, hfin.mem_toFinset.1 (hfin.toFinset.max'_mem hne)⟩
  by_contra h
  exact (hfin.toFinset.le_max' q (hfin.mem_toFinset.2 h)).not_gt hq

end FiniteSupport

section KoszulTwist

variable {R : Type u} {M : Type v} [Ring R] [AddCommMonoid M] [Module R M]

/-- The Koszul twist of parameter `q`: on the homogeneous piece of degree `e` it acts as the
scalar `(-1)^(q * e)`.

This is multiplication by the same coefficient that `MultilinearMap.koszulSign` records for a
single homogeneous input of degree `e`.  Downstream modules express their Koszul signs through this
operator: the sign acquired by moving an operation of degree `q` past homogeneous inputs of total
degree `D` is the scalar by which `koszulTwist G q` scales those inputs. -/
noncomputable def InternalGrading.koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) : M →ₗ[R] M :=
  DirectSum.coeLinearMap (fun e => G.piece e) ∘ₗ
    DirectSum.toModule R ℤ (⨁ e : ℤ, G.piece e)
      (fun e => DirectSum.lof R ℤ (fun e => G.piece e) e ∘ₗ
        Module.End.smulLeft (((q * e).negOnePow : ℤ) : R) (Set.intCast_mem_center R _)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := G.piece)).toLinearMap

/-- The tuple `x` with exactly the letters at positions in the half-open interval `[a, a + p)`
Koszul-twisted.  Downstream, the Taylor summand collapsing the block of length `d` starting at
`a + p` is supported on this tuple: the collapse carries the Koszul sign of moving the operation
past those preceding letters, and twisting them is how that sign is encoded. -/
noncomputable def InternalGrading.twistedTuple (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) : Fin n → M :=
  fun i => if a ≤ i.val ∧ i.val < a + p then koszulTwist G q (x i) else x i

end KoszulTwist

section KoszulTwistLemmas

variable {R : Type u} {M : Type v} [Ring R] [AddCommMonoid M] [Module R M]

/-- On a homogeneous element of degree `e`, the Koszul twist of parameter `q` acts as the scalar
`(-1)^(q * e)`. -/
theorem InternalGrading.koszulTwist_apply_of_mem (G : InternalGrading R M ℤ) {x : M} {e : ℤ}
    (hx : x ∈ G.piece e) (q : ℤ) :
    koszulTwist G q x = (((q * e).negOnePow : ℤ) : R) • x := by
  rw [koszulTwist]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ => G.piece i)]
  simp [DirectSum.toModule_lof]

/-- The Koszul twist fixes the elements of degree zero. -/
theorem InternalGrading.koszulTwist_apply_of_mem_zero (G : InternalGrading R M ℤ) {x : M}
    (hx : x ∈ G.piece 0) (q : ℤ) : koszulTwist G q x = x := by
  rw [InternalGrading.koszulTwist_apply_of_mem G hx q, mul_zero, Int.negOnePow_zero,
    Units.val_one, Int.cast_one, one_smul]

/-- The Koszul twist of parameter one acts on an element of degree `e` as the sign `(-1)^e`. -/
theorem InternalGrading.koszulTwist_one_apply_of_mem (G : InternalGrading R M ℤ) {x : M} {e : ℤ}
    (hx : x ∈ G.piece e) : koszulTwist G 1 x = ((e.negOnePow : ℤ) : R) • x := by
  rw [InternalGrading.koszulTwist_apply_of_mem G hx 1, one_mul]

/-- The Koszul twist preserves each homogeneous piece. -/
theorem InternalGrading.koszulTwist_mem_piece (G : InternalGrading R M ℤ) {x : M} {e : ℤ}
    (hx : x ∈ G.piece e) (q : ℤ) :
    koszulTwist G q x ∈ G.piece e := by
  rw [InternalGrading.koszulTwist_apply_of_mem G hx q]
  exact Submodule.smul_mem _ _ hx

/-- The Koszul twist preserves every homogeneous submodule. -/
theorem InternalGrading.koszulTwist_mem_of_isHomogeneous (G : InternalGrading R M ℤ)
    {p : Submodule R M} (hp : DirectSum.SetLike.IsHomogeneous G.piece p) (q : ℤ) {x : M}
    (hx : x ∈ p) : koszulTwist G q x ∈ p := by
  classical
  rw [← DirectSum.sum_support_decompose G.piece x, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [koszulTwist_apply_of_mem G (DirectSum.decompose G.piece x i).property q]
  exact Submodule.smul_mem _ _ (hp i hx)

/-- The Koszul twist of the grading of a decomposition `ℳ` preserves each piece `ℳ k`. -/
theorem InternalGrading.koszulTwist_mem_ofDecomposition (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] {x : M} {k : ℤ} (hx : x ∈ ℳ k) (q : ℤ) :
    koszulTwist (InternalGrading.ofDecomposition ℳ) q x ∈ ℳ k := by
  have hx' : x ∈ (InternalGrading.ofDecomposition ℳ).piece k := by
    rwa [InternalGrading.ofDecomposition_piece]
  have := koszulTwist_mem_piece _ hx' q
  rwa [InternalGrading.ofDecomposition_piece] at this

/-- The Koszul twist is homogeneous of degree zero. -/
theorem InternalGrading.isHomogeneous_koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) :
    LinearMap.IsHomogeneous (G.koszulTwist q) G.piece G.piece 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simpa only [add_zero] using G.koszulTwist_mem_piece hx q

/-- The Koszul twist of a decomposition `ℳ` is homogeneous of degree zero. -/
theorem InternalGrading.isHomogeneous_koszulTwist_ofDecomposition (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] (q : ℤ) :
    LinearMap.IsHomogeneous ((InternalGrading.ofDecomposition ℳ).koszulTwist q) ℳ ℳ 0 := by
  simpa only [InternalGrading.ofDecomposition_piece] using
    (InternalGrading.ofDecomposition ℳ).isHomogeneous_koszulTwist q

/-- On an element of degree `e` of a decomposition `ℳ`, the Koszul twist of parameter `q` of the
grading of `ℳ` acts as the scalar `(-1)^(q * e)`. -/
theorem InternalGrading.koszulTwist_ofDecomposition_apply_of_mem (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] {x : M} {e : ℤ} (hx : x ∈ ℳ e) (q : ℤ) :
    koszulTwist (InternalGrading.ofDecomposition ℳ) q x = (((q * e).negOnePow : ℤ) : R) • x :=
  koszulTwist_apply_of_mem _ (by rwa [InternalGrading.ofDecomposition_piece]) q

/-- The Koszul twist of parameter zero is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_zero (G : InternalGrading R M ℤ) :
    koszulTwist G 0 = LinearMap.id := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  simp only [LinearMap.comp_apply]
  have h := InternalGrading.koszulTwist_apply_of_mem G (Submodule.coe_mem x) 0
  simpa using h

/-- Koszul twists compose by adding their parameters. -/
theorem InternalGrading.koszulTwist_comp (G : InternalGrading R M ℤ) (q q' : ℤ) :
    koszulTwist G q ∘ₗ koszulTwist G q' = koszulTwist G (q + q') := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  have hx : (x : M) ∈ G.piece e := Submodule.coe_mem x
  have : koszulTwist G q (koszulTwist G q' (x : M)) = koszulTwist G (q + q') (x : M) := by
    rw [koszulTwist_apply_of_mem G hx q', map_smul, koszulTwist_apply_of_mem G hx q,
      koszulTwist_apply_of_mem G hx (q + q'), smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, add_mul, add_comm]
  simpa [LinearMap.comp_apply] using this

/-- Koszul twists compose by adding their parameters, pointwise.  This is not a `simp` lemma: for
equal parameters the normal form is `TauCeti.InternalGrading.koszulTwist_koszulTwist`. -/
theorem InternalGrading.koszulTwist_koszulTwist_add (G : InternalGrading R M ℤ) (q q' : ℤ)
    (x : M) : koszulTwist G q (koszulTwist G q' x) = koszulTwist G (q + q') x := by
  rw [← LinearMap.comp_apply, koszulTwist_comp]

/-- The Koszul twist of an even parameter is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_two_mul (G : InternalGrading R M ℤ) (q : ℤ) :
    koszulTwist G (2 * q) = LinearMap.id := by
  refine DirectSum.decompose_lhom_ext (ℳ := G.piece) fun e => ?_
  ext x
  have hx : (x : M) ∈ G.piece e := Submodule.coe_mem x
  have : koszulTwist G (2 * q) (x : M) = (x : M) := by
    rw [koszulTwist_apply_of_mem G hx (2 * q), mul_assoc, Int.negOnePow_two_mul]
    simp
  simpa [LinearMap.comp_apply] using this

/-- The Koszul twist of parameter two is the identity. -/
@[simp]
theorem InternalGrading.koszulTwist_two (G : InternalGrading R M ℤ) :
    koszulTwist G 2 = LinearMap.id := by
  simpa using koszulTwist_two_mul G 1

/-- The Koszul twist of any parameter is an involution. -/
@[simp]
theorem InternalGrading.koszulTwist_comp_self (G : InternalGrading R M ℤ) (q : ℤ) :
    koszulTwist G q ∘ₗ koszulTwist G q = LinearMap.id := by
  rw [koszulTwist_comp, ← two_mul, koszulTwist_two_mul]

/-- Postcomposing a linear map twice with the same Koszul twist leaves it unchanged. -/
@[simp]
theorem InternalGrading.koszulTwist_comp_koszulTwist_comp {N : Type w}
    [AddCommMonoid N] [Module R N] (G : InternalGrading R M ℤ) (q : ℤ) (f : N →ₗ[R] M) :
    koszulTwist G q ∘ₗ koszulTwist G q ∘ₗ f = f := by
  rw [← LinearMap.comp_assoc, koszulTwist_comp_self, LinearMap.id_comp]

/-- The Koszul twist of any parameter is an involution, pointwise. -/
@[simp]
theorem InternalGrading.koszulTwist_koszulTwist (G : InternalGrading R M ℤ) (q : ℤ) (x : M) :
    koszulTwist G q (koszulTwist G q x) = x := by
  have h := LinearMap.congr_fun (koszulTwist_comp_self G q) x
  rwa [LinearMap.comp_apply, LinearMap.id_apply] at h

/-- The Koszul twist only depends on the parity of its parameter; in particular, negating the
parameter does not change it. -/
@[simp]
theorem InternalGrading.koszulTwist_neg (G : InternalGrading R M ℤ) (q : ℤ) :
    koszulTwist G (-q) = koszulTwist G q := by
  rw [← LinearMap.comp_id (koszulTwist G (-q)), ← koszulTwist_comp_self G q,
    ← LinearMap.comp_assoc, koszulTwist_comp, neg_add_cancel, koszulTwist_zero,
    LinearMap.id_comp]

/-- An additive map that vanishes on every nonzero homogeneous piece is invariant under any Koszul
twist. -/
theorem InternalGrading.map_koszulTwist_of_map_eq_zero {N : Type w} [AddCommMonoid N]
    (G : InternalGrading R M ℤ) (f : M →+ N)
    (hf : ∀ p : ℤ, ∀ x : M, x ∈ G.piece p → p ≠ 0 → f x = 0) (q : ℤ) (x : M) :
    f (G.koszulTwist q x) = f x := by
  have h0 := (G.isHomogeneous_koszulTwist q).map_decompose 0 x
  rw [add_zero] at h0
  rw [G.map_eq_map_decompose f hf, G.map_eq_map_decompose f hf x, ← h0,
    G.koszulTwist_apply_of_mem_zero (DirectSum.decompose G.piece x 0).property q]

section LinearMapIsHomogeneous

variable {N : Type w} [AddCommMonoid N] [Module R N]

/-- A homogeneous linear map of degree `r` commutes pointwise with the Koszul twist of
parameter `q` up to the scalar `(-1)^(q * r)`. -/
theorem _root_.LinearMap.IsHomogeneous.koszulTwist_apply
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {f : M →ₗ[R] N} {r : ℤ} (hf : LinearMap.IsHomogeneous f G.piece H.piece r) (q : ℤ) (x : M) :
    H.koszulTwist q (f x) = (((q * r).negOnePow : ℤ) : R) • f (G.koszulTwist q x) := by
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous p x =>
    rw [H.koszulTwist_apply_of_mem (hf.map_mem x.property) q,
      G.koszulTwist_apply_of_mem x.property q, map_smul, smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    ring_nf
  | add x y hx hy => simp [map_add, hx, hy, smul_add]

/-- A degree-zero homogeneous linear map commutes pointwise with the Koszul twist. -/
theorem _root_.LinearMap.IsHomogeneous.koszulTwist_apply_zero
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {f : M →ₗ[R] N} (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (q : ℤ) (x : M) :
    H.koszulTwist q (f x) = f (G.koszulTwist q x) := by
  simpa only [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul] using
    hf.koszulTwist_apply q x

/-- A homogeneous linear map of degree `r` commutes with the Koszul twist of parameter `q` up to
the scalar `(-1)^(q * r)`. This is the operator form of the sign acquired by moving a degree-`r`
map past a homogeneous input. The sign acts through its central scalar endomorphism, so this
formula also applies over a noncommutative ring. -/
theorem _root_.LinearMap.IsHomogeneous.koszulTwist_comp
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {f : M →ₗ[R] N} {r : ℤ} (hf : LinearMap.IsHomogeneous f G.piece H.piece r) (q : ℤ) :
    H.koszulTwist q ∘ₗ f =
      Module.End.smulLeft (((q * r).negOnePow : ℤ) : R) (Set.intCast_mem_center R _) ∘ₗ
        (f ∘ₗ G.koszulTwist q) := by
  ext x
  simpa only [LinearMap.comp_apply, Module.End.smulLeft_apply] using hf.koszulTwist_apply q x

/-- Over a commutative ring, the Koszul compatibility of a homogeneous map is a scalar multiple
of the composition with the source twist. -/
theorem _root_.LinearMap.IsHomogeneous.koszulTwist_comp_eq_smul
    {R : Type u} [CommRing R] {M : Type v} {N : Type w}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ} {f : M →ₗ[R] N} {r : ℤ}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece r) (q : ℤ) :
    H.koszulTwist q ∘ₗ f = (((q * r).negOnePow : ℤ) : R) • (f ∘ₗ G.koszulTwist q) := by
  simpa only [Module.End.smulLeft_eq, LinearMap.smul_comp, LinearMap.id_comp] using
    hf.koszulTwist_comp q

end LinearMapIsHomogeneous

/-- Evaluation of `twistedTuple` on an index inside the twisted interval `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply_of_mem_Ico (G : InternalGrading R M ℤ) (q : ℤ)
    {n : ℕ} (x : Fin n → M) (a p : ℕ) (i : Fin n) (hi : a ≤ i.val ∧ i.val < a + p) :
    twistedTuple G q x a p i = koszulTwist G q (x i) :=
  ite_eq_left hi

/-- Evaluation of `twistedTuple` on an index outside the twisted interval `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply_of_not_mem_Ico (G : InternalGrading R M ℤ) (q : ℤ)
    {n : ℕ} (x : Fin n → M) (a p : ℕ) (i : Fin n) (hi : ¬(a ≤ i.val ∧ i.val < a + p)) :
    twistedTuple G q x a p i = x i :=
  ite_eq_right hi

/-- Unfolding of `twistedTuple` as a branch on membership in `[a, a + p)`. -/
@[simp]
theorem InternalGrading.twistedTuple_apply (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) (i : Fin n) :
    twistedTuple G q x a p i =
      if a ≤ i.val ∧ i.val < a + p then koszulTwist G q (x i) else x i := by
  split_ifs with h
  · exact twistedTuple_apply_of_mem_Ico G q x a p i h
  · exact twistedTuple_apply_of_not_mem_Ico G q x a p i h

/-- Two twistings of the same tuple agree at an index lying in both twisted intervals or in
neither. -/
theorem InternalGrading.twistedTuple_apply_eq_twistedTuple_apply (G : InternalGrading R M ℤ)
    (q : ℤ) {n : ℕ} (x : Fin n → M) {a p a' p' : ℕ} (i : Fin n)
    (h : a ≤ i.val ∧ i.val < a + p ↔ a' ≤ i.val ∧ i.val < a' + p') :
    twistedTuple G q x a p i = twistedTuple G q x a' p' i := by
  by_cases hi : a ≤ i.val ∧ i.val < a + p
  · rw [twistedTuple_apply_of_mem_Ico G q x a p i hi,
      twistedTuple_apply_of_mem_Ico G q x a' p' i (h.1 hi)]
  · rw [twistedTuple_apply_of_not_mem_Ico G q x a p i hi,
      twistedTuple_apply_of_not_mem_Ico G q x a' p' i (mt h.2 hi)]

/-- A degree-zero homogeneous linear map commutes with twisting a consecutive block of a tuple. -/
theorem _root_.LinearMap.IsHomogeneous.twistedTuple_map {N : Type w} [AddCommMonoid N] [Module R N]
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ} {f : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) :
    H.twistedTuple q (fun i ↦ f (x i)) a p = fun i ↦ f (G.twistedTuple q x a p i) := by
  funext i
  simp only [InternalGrading.twistedTuple_apply]
  split_ifs with h
  · simpa using hf.koszulTwist_apply q (x i)
  · rfl

/-- Twisting an empty interval leaves the tuple unchanged. -/
@[simp]
theorem InternalGrading.twistedTuple_zero_length (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) (a : ℕ) : twistedTuple G q x a 0 = x := by
  funext i
  exact twistedTuple_apply_of_not_mem_Ico G q x a 0 i (by omega)

/-- The Koszul twist of parameter zero leaves every letter of the tuple unchanged. -/
@[simp]
theorem InternalGrading.twistedTuple_zero_twist (G : InternalGrading R M ℤ) {n : ℕ}
    (x : Fin n → M) (a p : ℕ) : twistedTuple G 0 x a p = x := by
  funext i
  simp [twistedTuple]

end KoszulTwistLemmas

section KoszulTwistNegOnePow

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- On a homogeneous element of degree `e` in an additive group, the Koszul twist of parameter `q`
acts as the unit sign `(-1)^(q * e)`. -/
theorem InternalGrading.koszulTwist_eq_negOnePow_smul (G : InternalGrading R M ℤ) {x : M} {e : ℤ}
    (hx : x ∈ G.piece e) (q : ℤ) :
    koszulTwist G q x = (q * e).negOnePow • x := by
  rw [InternalGrading.koszulTwist_apply_of_mem G hx q, Int.cast_smul_eq_zsmul, Units.smul_def]

/-- On a homogeneous element of degree `e` in an additive group, the Koszul twist of parameter one
acts as the unit sign `(-1)^e`. -/
theorem InternalGrading.koszulTwist_one_eq_negOnePow_smul (G : InternalGrading R M ℤ) {x : M}
    {e : ℤ} (hx : x ∈ G.piece e) :
    koszulTwist G 1 x = e.negOnePow • x := by
  rw [InternalGrading.koszulTwist_eq_negOnePow_smul G hx 1, one_mul]

/-- Acting by the Koszul twist of parameter one of a homogeneous element of degree `e` multiplies
by the unit sign `(-1)^e`, even when the graded acting module `A` is only an `AddCommMonoid`. -/
theorem InternalGrading.koszulTwist_one_smul_eq_negOnePow_smul {A : Type*} [AddCommMonoid A]
    [Module R A] [SMul A M] [IsScalarTower R A M] (G : InternalGrading R A ℤ) {a : A} {e : ℤ}
    (ha : a ∈ G.piece e) (y : M) :
    koszulTwist G 1 a • y = e.negOnePow • (a • y) := by
  rw [InternalGrading.koszulTwist_one_apply_of_mem G ha, smul_assoc,
    Int.cast_smul_eq_zsmul R, ← Units.smul_def]

end KoszulTwistNegOnePow

namespace InternalGrading

section KoszulTwistMul

variable {R : Type u} {A : Type v} [Ring R]

/-- **The Koszul twist of a graded algebra is multiplicative**: degrees add under multiplication,
so the signs `(-1) ^ (q |a|)` multiply. -/
theorem koszulTwist_ofDecomposition_mul [NonUnitalNonAssocSemiring A] [Module R A]
    {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
    [DirectSum.Decomposition 𝒜] (q : ℤ) (a b : A) :
    (ofDecomposition 𝒜).koszulTwist q (a * b) =
      (ofDecomposition 𝒜).koszulTwist q a * (ofDecomposition 𝒜).koszulTwist q b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | homogeneous a =>
    obtain ⟨a, hap⟩ := a
    induction b using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | homogeneous b =>
      obtain ⟨b, hbq⟩ := b
      rw [koszulTwist_ofDecomposition_apply_of_mem _ (SetLike.GradedMul.mul_mem hap hbq),
        koszulTwist_ofDecomposition_apply_of_mem _ hap,
        koszulTwist_ofDecomposition_apply_of_mem _ hbq, intUnits_smul_mul_smul, mul_add,
        Int.negOnePow_add]

/-- The Koszul twist of a graded algebra fixes the unit, which has degree zero. -/
@[simp]
theorem koszulTwist_ofDecomposition_one [Semiring A] [Module R A] {𝒜 : ℤ → Submodule R A}
    [SetLike.GradedOne 𝒜] [DirectSum.Decomposition 𝒜] (q : ℤ) :
    (ofDecomposition 𝒜).koszulTwist q 1 = 1 :=
  koszulTwist_apply_of_mem_zero _
    (by rw [ofDecomposition_piece]; exact SetLike.GradedOne.one_mem (A := 𝒜)) q

end KoszulTwistMul

section QuadraticTwist

variable {R : Type u} {M : Type v} [Ring R] [AddCommMonoid M] [Module R M]

/-- The quadratic sign exponent attached to degree `p`, namely the generalized binomial
coefficient `p choose 2`. -/
def quadraticExponent (p : ℤ) : ℤ := Ring.choose p 2

/-- The quadratic exponent vanishes in degree zero. -/
@[simp]
theorem quadraticExponent_zero : quadraticExponent 0 = 0 := by
  norm_num [quadraticExponent]

/-- The quadratic exponent vanishes in degree one. -/
@[simp]
theorem quadraticExponent_one : quadraticExponent 1 = 0 := by
  rw [quadraticExponent, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Ring.choose_natCast]
  simp

/-- The quadratic exponent turns addition into addition plus the bilinear cross term. -/
theorem quadraticExponent_add (p q : ℤ) :
    quadraticExponent (p + q) = quadraticExponent p + quadraticExponent q + p * q := by
  rw [quadraticExponent, quadraticExponent, quadraticExponent,
    Ring.add_choose_eq 2 (Commute.all _ _)]
  norm_num [Finset.antidiagonal]
  ring

/-- The signs associated to the quadratic exponent differ under addition by the Koszul sign. -/
theorem negOnePow_quadraticExponent_add (p q : ℤ) :
    (quadraticExponent (p + q)).negOnePow =
      (p * q).negOnePow * (quadraticExponent p).negOnePow *
        (quadraticExponent q).negOnePow := by
  rw [quadraticExponent_add, Int.negOnePow_add, Int.negOnePow_add]
  ac_rfl

/-- The product of three quadratic signs reduces to the bilinear Koszul sign. -/
theorem negOnePow_quadraticExponent_cancel (p r : ℤ) :
    (quadraticExponent p).negOnePow *
        (quadraticExponent r).negOnePow *
        (quadraticExponent (r + p)).negOnePow = (p * r).negOnePow := by
  rw [negOnePow_quadraticExponent_add]
  calc
    _ = (r * p).negOnePow *
        ((quadraticExponent p).negOnePow *
          (quadraticExponent p).negOnePow) *
        ((quadraticExponent r).negOnePow *
          (quadraticExponent r).negOnePow) := by ac_rfl
    _ = (p * r).negOnePow := by rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one,
      mul_comm r p]

/-- The quadratic signs of two negated degrees multiply with the Koszul composition sign. -/
theorem negOnePow_quadraticExponent_neg_add (s t : ℤ) :
    (quadraticExponent (-t)).negOnePow *
        (quadraticExponent (-s)).negOnePow =
      (s * t).negOnePow * (quadraticExponent (-(t + s))).negOnePow := by
  rw [neg_add, negOnePow_quadraticExponent_add, neg_mul_neg,
    mul_comm t s]
  rw [← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]

/-- The quadratic twist multiplies the degree-`p` component by `(-1) ^ (p choose 2)`.

Transporting the ordinary opposite multiplication through this involution produces the
Koszul-signed opposite multiplication. -/
noncomputable def quadraticTwist (G : InternalGrading R M ℤ) : M →ₗ[R] M :=
  DirectSum.coeLinearMap (fun p => G.piece p) ∘ₗ
    DirectSum.toModule R ℤ (⨁ p : ℤ, G.piece p)
      (fun p => DirectSum.lof R ℤ (fun p => G.piece p) p ∘ₗ
        Module.End.smulLeft (((quadraticExponent p).negOnePow : ℤ) : R)
          (Set.intCast_mem_center R _)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ℳ := G.piece)).toLinearMap

/-- On a homogeneous element of degree `p`, the quadratic twist is multiplication by
`(-1) ^ (p choose 2)`. -/
theorem quadraticTwist_apply_of_mem (G : InternalGrading R M ℤ) {x : M} {p : ℤ}
    (hx : x ∈ G.piece p) :
    G.quadraticTwist x = (((quadraticExponent p).negOnePow : ℤ) : R) • x := by
  rw [quadraticTwist]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ => G.piece i)]
  simp [DirectSum.toModule_lof]

/-- The quadratic twist preserves every homogeneous piece. -/
theorem quadraticTwist_mem_piece (G : InternalGrading R M ℤ) {x : M} {p : ℤ}
    (hx : x ∈ G.piece p) : G.quadraticTwist x ∈ G.piece p := by
  rw [G.quadraticTwist_apply_of_mem hx]
  exact Submodule.smul_mem _ _ hx

/-- Applying the quadratic twist twice is the identity. -/
theorem quadraticTwist_involutive (G : InternalGrading R M ℤ) :
    Function.Involutive G.quadraticTwist :=
  fun x => by
    have hmaps : G.quadraticTwist ∘ₗ G.quadraticTwist = LinearMap.id := by
      apply G.linearMap_ext
      intro p y hy
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [G.quadraticTwist_apply_of_mem hy, map_smul, G.quadraticTwist_apply_of_mem hy,
        smul_smul]
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    exact LinearMap.congr_fun hmaps x

/-- The quadratic twist as a linear involution. -/
noncomputable def quadraticTwistEquiv (G : InternalGrading R M ℤ) : M ≃ₗ[R] M :=
  LinearEquiv.ofInvolutive G.quadraticTwist G.quadraticTwist_involutive

/-- The quadratic twist equivalence acts as the quadratic twist. -/
@[simp]
theorem quadraticTwistEquiv_apply (G : InternalGrading R M ℤ) (x : M) :
    G.quadraticTwistEquiv x = G.quadraticTwist x := by
  exact congr_fun (LinearEquiv.coe_ofInvolutive G.quadraticTwist
    G.quadraticTwist_involutive) x

/-- The inverse of the quadratic twist equivalence acts as the quadratic twist, since the twist is
an involution. -/
@[simp]
theorem quadraticTwistEquiv_symm_apply (G : InternalGrading R M ℤ) (x : M) :
    G.quadraticTwistEquiv.symm x = G.quadraticTwist x := by
  rfl

end QuadraticTwist

end InternalGrading

end TauCeti
