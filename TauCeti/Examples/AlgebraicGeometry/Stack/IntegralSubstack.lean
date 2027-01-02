/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Grading
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Substack
public import TauCeti.Algebra.Module.GradedModule.Polynomial
public import TauCeti.Examples.AlgebraicGeometry.Stack.ReducedInduced
public import TauCeti.RingTheory.GradedAlgebra.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.Algebra.MonoidAlgebra.Smooth
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty

/-!
# Integral closed substacks of `[𝔸¹/μₙ]`

Let `k` be a field and let `n` be a natural number which is invertible in `k`, for instance `n = 2`
if the characteristic of `k` is not two. The group scheme `μₙ` over `k` acts on the affine line
`Spec k[x]` by scaling, which is the action given by the grading of `k[x]` by the degree modulo `n`.
The closed subschemes `V(xᵐ)` are invariant, so they give closed substacks `[V(xᵐ)/μₙ]` of
`[𝔸¹/μₙ]`. For `m ≠ 0` they all have the same support, but only `[V(x)/μₙ]` is reduced. It is an
integral closed substack, and it is the reduced induced substack on the support of each of them.

So `[V(x)/μ₂]` and `[V(x²)/μ₂]` have the same support in `[𝔸¹/μ₂]`, and only the first is reduced.
-/

public section

open CategoryTheory Opposite Polynomial
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.IntegralSubstackExample

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.ReducedInducedExample
open TauCeti.AlgebraicGeometry.Substack TauCeti.AlgebraicGeometry.StackInGroupoids
open TauCeti.AlgebraicGeometry.SchPseudofunctor

noncomputable section

universe u

attribute [local instance] ComoduleAlgebra.algSpecBraided

variable (k : Type u) [Field k] (n m : ℕ)

/-- The reduction of integer degrees modulo `n`, with values in the character group of `μₙ`. -/
abbrev degreeMod : ℤ →+ ULift.{u} (ZMod n) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp (Int.castAddHom (ZMod n))

/-- The grading of `k[x]` by the degree modulo `n`. -/
abbrev lineGrading : ULift.{u} (ZMod n) → Submodule k k[X] :=
  coarsenGrading (Polynomial.degreeGrade k) (degreeMod n)

/-- The ideal `(xᵐ)` is homogeneous for the degree modulo `n`. -/
theorem isHomogeneous_span_X_pow :
    (Ideal.span {(X : k[X]) ^ m}).IsHomogeneous (lineGrading k n) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ rfl
  exact ⟨_, mem_coarsenGrading_of_mem _ (Polynomial.X_pow_mem_degreeGrade m)⟩

/-- The grading of `k[x] ⧸ (xᵐ)` by the degree modulo `n`. -/
instance gradedAlgebraThickOrigin :
    GradedAlgebra (GradedAlgebra.quotientPiece (lineGrading k n) (Ideal.span {(X : k[X]) ^ m})) :=
  GradedAlgebra.gradedAlgebraQuotientPiece _ _ (isHomogeneous_span_X_pow k n m)

/-- The group scheme `μₙ = Spec k[ℤ/n]` over `k`. -/
abbrev mu : Grp (Over (Spec (.of k))) :=
  (hopfSpec (.of k)).obj (op (.of k (AddMonoidAlgebra k (ULift.{u} (ZMod n)))))

/-- The affine line `Spec k[x]` over `k`. -/
abbrev line : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (.of k k[X]))

/-- The closed subscheme `V(xᵐ)` of the affine line. -/
abbrev thickOrigin : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (.of k (k[X] ⧸ Ideal.span {(X : k[X]) ^ m})))

/-- The inclusion `V(xᵐ) ⟶ 𝔸¹` over `k`, whose underlying morphism of schemes is
`originInclusion k m`. -/
abbrev thickOriginInclusion : thickOrigin k m ⟶ line k :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ m}))).op

/-- The action of `μₙ` on the affine line by scaling. -/
instance lineModObj : ModObj (mu k n).X (line k) :=
  letI := GradedAlgebra.comoduleAlgebra (lineGrading k n)
  ComoduleAlgebra.specModObjOfIsCocomm k (AddMonoidAlgebra k (ULift.{u} (ZMod n))) k[X]

/-- The action of `μₙ` on `V(xᵐ)` by scaling. -/
instance thickOriginModObj : ModObj (mu k n).X (thickOrigin k m) :=
  letI := GradedAlgebra.comoduleAlgebra
    (GradedAlgebra.quotientPiece (lineGrading k n) (Ideal.span {(X : k[X]) ^ m}))
  ComoduleAlgebra.specModObjOfIsCocomm k (AddMonoidAlgebra k (ULift.{u} (ZMod n)))
    (k[X] ⧸ Ideal.span {(X : k[X]) ^ m})

/-- The inclusion `V(xᵐ) ⟶ 𝔸¹` is equivariant for `μₙ`. -/
instance isModHom_thickOriginInclusion : IsModHom (mu k n).X (thickOriginInclusion k m) :=
  (GradedAlgebra.specModObjOfIsCocomm_isModHom_iff (lineGrading k n)
    (GradedAlgebra.quotientPiece (lineGrading k n) (Ideal.span {(X : k[X]) ^ m}))
    (Ideal.Quotient.mkₐ k _)).2 fun _ _ ha ↦ GradedAlgebra.mk_mem_quotientPiece _ _ ha

/-- The inclusion `V(xᵐ) ⟶ 𝔸¹` is a closed immersion. -/
instance isClosedImmersion_thickOriginInclusion :
    _root_.AlgebraicGeometry.IsClosedImmersion (thickOriginInclusion k m).left :=
  isClosedImmersion_originInclusion k m

/-- The inclusion `V(xᵐ) ⟶ 𝔸¹` is a monomorphism of schemes. -/
instance mono_thickOriginInclusion : Mono (thickOriginInclusion k m).left :=
  inferInstance

/-- The closed substack `[V(xᵐ)/μₙ]` of `[𝔸¹/μₙ]`. -/
abbrev thickOriginSubstack : Substack (actionQuotient (mu k n) (line k)) :=
  actionQuotient.substack (mu k n) (thickOriginInclusion k m)

/-- The substack `[V(xᵐ)/μₙ]` is closed. -/
theorem isClosed_thickOriginSubstack : (thickOriginSubstack k n m).IsClosed :=
  (actionQuotient.isClosed_substack_iff _ _).2 inferInstance

/-- **The closed substacks `[V(xᵐ)/μₙ]` of `[𝔸¹/μₙ]`, for `m ≠ 0`, have the same support.** -/
theorem support_thickOriginSubstack {m : ℕ} (hm : m ≠ 0) :
    (thickOriginSubstack k n m).support = (thickOriginSubstack k n 1).support := by
  refine (actionQuotient.support_substack_eq_iff _ _ _).2 ?_
  have h := congrArg (schemeEquivPointSet _ ⁻¹' ·) (support_ofMono_originInclusion k hm)
  simp only [preimage_support_ofMono] at h
  -- By definition of `algSpec`, the morphism of schemes underlying `thickOriginInclusion k m` is
  -- `originInclusion k m`.
  exact h

variable {n}

/-- The group scheme `μₙ` is affine over `k`. -/
instance isAffineHom_mu (n : ℕ) : IsAffineHom (mu k n).X.hom := by
  rw [hopfSpec_obj_X_hom]
  infer_instance

variable {k} in
/-- The group scheme `μₙ` is smooth over `k` if `n` is invertible in `k`. -/
theorem smooth_mu (hn : (n : k) ≠ 0) : Smooth (mu k n).X.hom := by
  have : NeZero n := ⟨fun h ↦ hn (h ▸ Nat.cast_zero)⟩
  have hs : Algebra.Smooth k (MonoidAlgebra k (Multiplicative (ULift.{u} (ZMod n)))) := by
    refine (MonoidAlgebra.smooth_iff_isUnit_card k (Multiplicative (ULift.{u} (ZMod n)))).2 ?_
    rw [Nat.card_congr (Multiplicative.toAdd.trans Equiv.ulift), Nat.card_zmod]
    exact hn.isUnit
  have : Algebra.Smooth k (AddMonoidAlgebra k (ULift.{u} (ZMod n))) :=
    .of_equiv (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (ULift.{u} (ZMod n))).symm
  exact (smoothAffineGroupSchemeProperty_iff _ _).1
    ((algebraSmooth_iff_smooth_hopfSpec k _).1 ((smoothCommHopfAlgProperty_iff _).2 this))

variable {k}

/-- **The closed substack `[V(xᵐ)/μₙ]` of `[𝔸¹/μₙ]` is reduced exactly when `m ≤ 1`.** -/
theorem isReducedStack_thickOriginSubstack_iff (hn : (n : k) ≠ 0) :
    IsReducedStack (thickOriginSubstack k n m).toStack.toSchPseudofunctor ↔ m ≤ 1 := by
  have := smooth_mu hn
  refine (actionQuotient.hasSmoothLocalProperty_toStack_substack_iff _ _).trans ?_
  exact (hasSmoothLocalProperty_toStack_ofMono_iff (originInclusion k m)).symm.trans
    (isReducedStack_ofMono_originInclusion_iff k m)

/-- **The closed substack `[V(x)/μₙ]` of `[𝔸¹/μₙ]` is an integral closed substack.** -/
theorem isIntegralClosed_thickOriginSubstack_one (hn : (n : k) ≠ 0) :
    (thickOriginSubstack k n 1).IsIntegralClosed := by
  have := smooth_mu hn
  have : IsDomain (k[X] ⧸ Ideal.span {(X : k[X]) ^ 1}) := by
    rw [Ideal.Quotient.isDomain_iff_prime, pow_one]
    exact (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  have : IsIntegral (thickOrigin k 1).left := (affine_isIntegral_iff _).2 this
  exact actionQuotient.isIntegralClosed_substack _ _

/-- The reduced induced substack on the support of `[V(xᵐ)/μₙ]`, for `m ≠ 0`, is `[V(x)/μₙ]`. -/
theorem reducedInduced_support_thickOriginSubstack (hn : (n : k) ≠ 0) (hm : m ≠ 0) :
    reducedInduced (thickOriginSubstack k n m).support = thickOriginSubstack k n 1 := by
  rw [support_thickOriginSubstack k n hm]
  exact (isIntegralClosed_thickOriginSubstack_one hn).reducedInduced_support

/-- For `m ≠ 0`, the only irreducible component of `[V(xᵐ)/μₙ]` is `[V(x)/μₙ]`. -/
theorem irreducibleComponents_thickOriginSubstack (hn : (n : k) ≠ 0) (hm : m ≠ 0) :
    (thickOriginSubstack k n m).irreducibleComponents = {thickOriginSubstack k n 1} := by
  have := smooth_mu hn
  rw [irreducibleComponents_eq_of_support_eq (actionQuotient.smoothAtlas_π (mu k n) (line k))
    (isClosed_thickOriginSubstack k n m) (isClosed_thickOriginSubstack k n 1)
    (support_thickOriginSubstack k n hm)]
  exact (isIntegralClosed_thickOriginSubstack_one hn).irreducibleComponents_eq

-- The substacks `[V(x)/μ₂]` and `[V(x²)/μ₂]` of `[𝔸¹/μ₂]`, over a field of characteristic not two,
-- have the same support, and only the first is reduced.
example (h2 : (2 : k) ≠ 0) :
    (thickOriginSubstack k 2 1).support = (thickOriginSubstack k 2 2).support ∧
      IsReducedStack (thickOriginSubstack k 2 1).toStack.toSchPseudofunctor ∧
      ¬ IsReducedStack (thickOriginSubstack k 2 2).toStack.toSchPseudofunctor := by
  have h2' : ((2 : ℕ) : k) ≠ 0 := by exact_mod_cast h2
  refine ⟨(support_thickOriginSubstack k 2 two_ne_zero).symm, ?_, ?_⟩
  · exact (isReducedStack_thickOriginSubstack_iff 1 h2').2 le_rfl
  · rw [isReducedStack_thickOriginSubstack_iff 2 h2']
    decide

end

end TauCeti.IntegralSubstackExample
