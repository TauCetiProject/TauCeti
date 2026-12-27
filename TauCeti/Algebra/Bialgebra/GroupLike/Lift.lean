/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.Map

/-!
# Extending homomorphisms of group-like elements

Evaluation commutes with every bialgebra homomorphism
(`BialgHom.comp_liftGroupLikeBialgHom`).

When group-like elements form a basis of a bialgebra over a commutative semiring, every
monoid homomorphism from its group-like elements extends uniquely to a bialgebra homomorphism.
Over a domain, linear independence follows from torsion-freeness by
`linearIndep_groupLikeVal`. Only the source needs the basis hypotheses. This is the
coordinate-algebra extension step in descent of morphisms between groups of multiplicative type.

The construction uses `TauCeti.GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop`
and Mathlib's `MonoidAlgebra.mapDomainBialgHom`. See Milne, *Algebraic Groups* (2017), §12.
-/

public section

open scoped TensorProduct

variable {R A B : Type*} [CommSemiring R]
  [Semiring A] [Bialgebra R A]
  [Semiring B] [Bialgebra R B]

/-- Evaluation on group-like elements is natural in the bialgebra. -/
theorem BialgHom.comp_liftGroupLikeBialgHom (f : A →ₐc[R] B) :
    f.comp (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := A)) =
      (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B)).comp
        (MonoidAlgebra.mapDomainBialgHom R f.mapGroupLike) := by
  refine MonoidAlgebra.bialgHom_ext (fun x ↦ ?_) (Subsingleton.elim _ _)
  simp

namespace MonoidHom

/-- Extend a homomorphism of group-like elements across a group-like spanning basis.
No linear independence or spanning assumption is imposed on the target. -/
noncomputable def liftBialgHom (f : GroupLike R A →* GroupLike R B)
    (hlinear : LinearIndependent R (GroupLike.val (R := R) (A := A)))
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤) :
    A →ₐc[R] B :=
  (MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := B)).comp
    ((MonoidAlgebra.mapDomainBialgHom R f).comp
      (TauCeti.GroupLike.evaluationBialgEquivOfLinearIndependentOfSpanEqTop
        R A hlinear hA).symm.toBialgHom)

/-- The extension agrees with the prescribed homomorphism on group-like elements. -/
@[simp]
theorem liftBialgHom_apply_val (f : GroupLike R A →* GroupLike R B)
    (hlinear : LinearIndependent R (GroupLike.val (R := R) (A := A)))
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤)
    (x : GroupLike R A) :
    f.liftBialgHom hlinear hA x.val = (f x).val := by
  simp [liftBialgHom]

/-- Restricting the extension to group-like elements recovers the given homomorphism. -/
@[simp]
theorem mapGroupLike_liftBialgHom (f : GroupLike R A →* GroupLike R B)
    (hlinear : LinearIndependent R (GroupLike.val (R := R) (A := A)))
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤) :
    (f.liftBialgHom hlinear hA).mapGroupLike = f := by
  ext x
  simp only [BialgHom.val_mapGroupLike, liftBialgHom_apply_val]

/-- A bialgebra morphism extending the prescribed group-like homomorphism is unique. -/
theorem liftBialgHom_unique (f : GroupLike R A →* GroupLike R B)
    (hlinear : LinearIndependent R (GroupLike.val (R := R) (A := A)))
    (hA : Submodule.span R (Set.range (GroupLike.val (R := R) (A := A))) = ⊤)
    (g : A →ₐc[R] B) (hg : ∀ x : GroupLike R A, g x.val = (f x).val) :
    g = f.liftBialgHom hlinear hA := by
  have h : (g : A →ₗ[R] B) = (f.liftBialgHom hlinear hA : A →ₗ[R] B) := by
    apply LinearMap.ext_on_range hA
    intro x
    simpa only [BialgHom.coe_toLinearMap, liftBialgHom_apply_val] using hg x
  exact BialgHom.ext (LinearMap.congr_fun h)

end MonoidHom
