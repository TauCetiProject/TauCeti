/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Map

/-!
# Evaluation of the group-like monoid algebra

For a bialgebra `H` over a commutative semiring `R`, Mathlib's
`MonoidAlgebra.liftGroupLikeBialgHom` sends each basis element of `R[GroupLike R H]` to
the corresponding group-like element of `H`. Its image is the span of the group-like
elements, both as a module and as a coalgebra. It is injective exactly when these
elements are linearly independent.

If the group-like elements are linearly independent and span `H`, evaluation gives
a bialgebra equivalence. Linear independence is automatic when `R` is a commutative ring
without zero divisors and `H` is torsion-free over `R`.

## Main declarations

* `GroupLike.liftGroupLikeBialgHom_single` and
  `MonoidAlgebra.liftGroupLikeBialgHom_apply_eq_sum` describe evaluation on a single term
  and on an arbitrary finite linear combination.
* `TauCeti.GroupLike.range_liftGroupLikeBialgHom` and
  `TauCeti.GroupLike.map_top_liftGroupLikeBialgHom` identify the linear and coalgebra images.
* `AlgHom.ext_of_span_groupLike`: algebra homomorphisms out of a bialgebra spanned by its
  group-like elements are determined by their values on these.
* `TauCeti.GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop` gives the equivalence
  from independence and spanning.
* `TauCeti.GroupLike.evaluationBialgEquiv` specializes this equivalence to torsion-free
  bialgebras over commutative rings without zero divisors.

## References

Over a domain, the independence statement extends Milne, *Algebraic Groups*, Proposition 4.23.
Reconstruction in the spanning case is the bialgebra form of Definition 12.7 and Theorem 12.8.
-/

public section

open MonoidAlgebra (liftGroupLikeBialgHom)

variable (R H : Type*)

section Semiring

variable [CommSemiring R] [Semiring H] [Bialgebra R H]

section Evaluation

open MonoidAlgebra

variable {R H}

/-- Evaluation on a scalar multiple of a standard basis element. -/
theorem GroupLike.liftGroupLikeBialgHom_single (g : GroupLike R H) (r : R) :
    liftGroupLikeBialgHom (single g r) = r • g.val := by
  rw [liftGroupLikeBialgHom_apply, lift_single, MonoidHom.coe_mk, OneHom.coe_mk]

/-- Evaluation sums the underlying group-like elements weighted by their coefficients. -/
theorem MonoidAlgebra.liftGroupLikeBialgHom_apply_eq_sum (x : MonoidAlgebra R (GroupLike R H)) :
    liftGroupLikeBialgHom x = x.coeff.sum fun g r => r • g.val := by
  simp only [liftGroupLikeBialgHom_apply, lift_apply, MonoidHom.coe_mk, OneHom.coe_mk]

end Evaluation

namespace TauCeti.GroupLike

/-- In coefficient coordinates, evaluation is the linear combination map for the family of
group-like elements. -/
theorem liftGroupLikeBialgHom_toLinearMap :
    (liftGroupLikeBialgHom (R := R) (A := H) : MonoidAlgebra R (GroupLike R H) →ₗ[R] H) =
      (Finsupp.linearCombination R GroupLike.val).comp
        (MonoidAlgebra.coeffLinearEquiv R).toLinearMap := by
  apply LinearMap.ext
  intro x
  rw [BialgHom.coe_toLinearMap, x.liftGroupLikeBialgHom_apply_eq_sum,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearCombination_apply]

/-- Evaluation is injective exactly when the group-like elements are linearly independent. -/
theorem liftGroupLikeBialgHom_injective_iff_linearIndependent :
    Function.Injective (liftGroupLikeBialgHom (R := R) (A := H)) ↔
      LinearIndependent R (GroupLike.val : GroupLike R H → H) := by
  rw [← BialgHom.coe_toLinearMap, liftGroupLikeBialgHom_toLinearMap,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    linearIndependent_iff_injective_finsuppLinearCombination]
  exact Function.Injective.of_comp_iff' _ (MonoidAlgebra.coeffLinearEquiv R).bijective

/-- The linear range of evaluation is the span of the group-like elements. -/
theorem range_liftGroupLikeBialgHom :
    LinearMap.range (liftGroupLikeBialgHom (R := R) (A := H) :
        MonoidAlgebra R (GroupLike R H) →ₗ[R] H) =
      Submodule.span R (Set.range (GroupLike.val : GroupLike R H → H)) := by
  rw [liftGroupLikeBialgHom_toLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (MonoidAlgebra.coeffLinearEquiv R).range,
    Finsupp.range_linearCombination]

/-- Evaluation is surjective exactly when the group-like elements span the whole bialgebra. -/
theorem liftGroupLikeBialgHom_surjective_iff_span_eq_top :
    Function.Surjective (liftGroupLikeBialgHom (R := R) (A := H)) ↔
      Submodule.span R (Set.range (GroupLike.val : GroupLike R H → H)) = ⊤ := by
  rw [← range_liftGroupLikeBialgHom, LinearMap.range_eq_top, BialgHom.coe_toLinearMap]

/-- The linear range of evaluation is the underlying submodule of the subcoalgebra spanned by
all group-like elements. -/
theorem range_liftGroupLikeBialgHom_eq_groupLikeSetSpan_toSubmodule :
    LinearMap.range (liftGroupLikeBialgHom (R := R) (A := H) :
        MonoidAlgebra R (GroupLike R H) →ₗ[R] H) =
      (Subcoalgebra.groupLikeSetSpan (R := R) (C := H) Set.univ).toSubmodule := by
  rw [range_liftGroupLikeBialgHom, Subcoalgebra.groupLikeSetSpan_toSubmodule, Set.image_univ]

/-- The subcoalgebra image of evaluation is spanned by all group-like elements. -/
theorem map_top_liftGroupLikeBialgHom :
    Subcoalgebra.map (CoalgHom.ofClass (liftGroupLikeBialgHom (R := R) (A := H))) ⊤ =
      Subcoalgebra.groupLikeSetSpan (R := R) (C := H) Set.univ := by
  apply Subcoalgebra.ext
  intro h
  simp only [← Subcoalgebra.mem_toSubmodule, Subcoalgebra.map_top_toSubmodule,
    ← range_liftGroupLikeBialgHom_eq_groupLikeSetSpan_toSubmodule, LinearMap.mem_range,
    CoalgHom.coe_toLinearMap, CoalgHom.coe_ofClass, BialgHom.coe_toLinearMap]

/-- Evaluation is surjective exactly when the subcoalgebra spanned by all group-like elements is
the full subcoalgebra. -/
theorem liftGroupLikeBialgHom_surjective_iff_groupLikeSetSpan_eq_top :
    Function.Surjective (liftGroupLikeBialgHom (R := R) (A := H)) ↔
      Subcoalgebra.groupLikeSetSpan (R := R) (C := H) Set.univ = ⊤ := by
  rw [Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top,
    liftGroupLikeBialgHom_surjective_iff_span_eq_top]

end TauCeti.GroupLike

variable {R H} in
/-- Two algebra homomorphisms out of a bialgebra spanned by its group-like elements are equal when
they agree on these elements. -/
theorem AlgHom.ext_of_span_groupLike {A : Type*} [Semiring A] [Algebra R A]
    (hspan : Submodule.span R (Set.range (GroupLike.val : GroupLike R H → H)) = ⊤)
    {f g : H →ₐ[R] A} (h : ∀ χ : GroupLike R H, f χ = g χ) : f = g :=
  AlgHom.toLinearMap_injective <| LinearMap.ext_on_range hspan h

variable (hlinear : LinearIndependent R (GroupLike.val : GroupLike R H → H))
  (hspan : Submodule.span R (Set.range (GroupLike.val : GroupLike R H → H)) = ⊤)

namespace TauCeti.GroupLike

/-- If the group-like elements are linearly independent and span the bialgebra, evaluation is
a bialgebra equivalence. -/
noncomputable def evaluationBialgEquivOfLinearIndependentOfSpanEqTop :
    MonoidAlgebra R (GroupLike R H) ≃ₐc[R] H :=
  BialgEquiv.ofBijective liftGroupLikeBialgHom
    ⟨(liftGroupLikeBialgHom_injective_iff_linearIndependent R H).2 hlinear,
      (liftGroupLikeBialgHom_surjective_iff_span_eq_top R H).2 hspan⟩

/-- The forward map of the equivalence is evaluation. -/
@[simp]
theorem evaluationBialgEquivOfLinearIndependentOfSpanEqTop_apply
    (x : MonoidAlgebra R (GroupLike R H)) :
    evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H hlinear hspan x =
      liftGroupLikeBialgHom x := by
  -- Pass to the forward map of the equivalence built from bijectivity.
  rw [evaluationBialgEquivOfLinearIndependentOfSpanEqTop]
  exact congrFun (BialgEquiv.coe_ofBijective _ _) x

/-- The bialgebra morphism of the equivalence is evaluation. -/
@[simp]
theorem evaluationBialgEquivOfLinearIndependentOfSpanEqTop_toBialgHom :
    BialgHom.ofClass (evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H hlinear hspan) =
      liftGroupLikeBialgHom (R := R) (A := H) := by
  apply BialgHom.ext
  intro x
  simp only [BialgHom.coe_ofClass, evaluationBialgEquivOfLinearIndependentOfSpanEqTop_apply]

end TauCeti.GroupLike

open TauCeti.GroupLike in
/-- The inverse sends each group-like element to the corresponding standard basis element. -/
@[simp]
theorem GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop_symm_val
    (g : GroupLike R H) :
    (evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H hlinear hspan).symm g.val =
      MonoidAlgebra.single g 1 := by
  apply EquivLike.injective (evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H hlinear hspan)
  simp only [BialgEquiv.apply_symm_apply, evaluationBialgEquivOfLinearIndependentOfSpanEqTop_apply,
    g.liftGroupLikeBialgHom_single, one_smul]

end Semiring

section NoZeroDivisors

variable [CommRing R] [NoZeroDivisors R] [Semiring H] [Bialgebra R H]
  [Module.IsTorsionFree R H]
variable (hspan : Submodule.span R (Set.range (GroupLike.val : GroupLike R H → H)) = ⊤)

namespace TauCeti.GroupLike

/-- Over a commutative ring without zero divisors, evaluation is injective for a torsion-free
bialgebra. -/
theorem liftGroupLikeBialgHom_injective :
    Function.Injective (liftGroupLikeBialgHom (R := R) (A := H)) := by
  apply (liftGroupLikeBialgHom_injective_iff_linearIndependent R H).2
  rcases subsingleton_or_nontrivial R with h | h
  · exact linearIndependent_of_subsingleton
  · let := NoZeroDivisors.to_isDomain R
    let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
    exact linearIndep_groupLikeVal

/-- Over a commutative ring without zero divisors, evaluation is a bialgebra equivalence if the
group-like elements span the torsion-free bialgebra. -/
noncomputable def evaluationBialgEquiv : MonoidAlgebra R (GroupLike R H) ≃ₐc[R] H :=
  evaluationBialgEquivOfLinearIndependentOfSpanEqTop R H
    ((liftGroupLikeBialgHom_injective_iff_linearIndependent R H).1
      (liftGroupLikeBialgHom_injective R H)) hspan

-- The spanning equivalence specializes the general equivalence with automatic independence.
/-- The forward map of the spanning equivalence is evaluation. -/
@[simp]
theorem evaluationBialgEquiv_apply (x : MonoidAlgebra R (GroupLike R H)) :
    evaluationBialgEquiv R H hspan x = liftGroupLikeBialgHom x := by
  rw [evaluationBialgEquiv, evaluationBialgEquivOfLinearIndependentOfSpanEqTop_apply]

/-- The bialgebra morphism of the spanning equivalence is evaluation. -/
@[simp]
theorem evaluationBialgEquiv_toBialgHom :
    BialgHom.ofClass (evaluationBialgEquiv R H hspan) =
      liftGroupLikeBialgHom (R := R) (A := H) := by
  rw [evaluationBialgEquiv, evaluationBialgEquivOfLinearIndependentOfSpanEqTop_toBialgHom]

end TauCeti.GroupLike

open TauCeti.GroupLike in
/-- The inverse of the spanning equivalence sends each group-like element to the corresponding
standard basis element. -/
@[simp]
theorem GroupLike.evaluationBialgEquiv_symm_val (g : GroupLike R H) :
    (evaluationBialgEquiv R H hspan).symm g.val = MonoidAlgebra.single g 1 := by
  rw [evaluationBialgEquiv, GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop_symm_val]

end NoZeroDivisors
