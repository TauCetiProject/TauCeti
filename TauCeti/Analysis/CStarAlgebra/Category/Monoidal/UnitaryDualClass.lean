/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.PositiveAut
public import TauCeti.CategoryTheory.Dagger.UnitaryDual.Equivalence
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.Analysis.CStarAlgebra.Category.Standard.DualFunctor

/-!
# Classification of unitary dual functors by positive automorphisms of the identity

Let `C` be a C*-category with a dagger monoidal structure. The group
`TauCeti.positiveMonoidalAut C` of positive monoidal automorphisms of the identity functor acts on
the unitary dual functors of `C`: `u` composes the coevaluation of `X` with `u_X`, and the
evaluation with `u_X⁻¹`. For any two unitary dual functors `R` and `S` there is exactly one positive
`u` for which `u • R` is unitarily equivalent to `S`, that is, for which the canonical monoidal
isomorphism between their right dual functors, the one which intertwines the evaluations and the
coevaluations, has unitary components.

So the unitary dual functors up to unitary equivalence are a torsor over the positive monoidal
automorphisms, if there are any. Neither simplicity of the tensor unit nor semisimplicity of `C` is
assumed. If the pairings of `R` are standard solutions of the conjugate equations,
then those of `u • R` are standard only for `u = 1`.

To find `u`, compare the right duals of `X` in `R` and in `S` by the canonical isomorphism `T_X`.
Then `T_X ≫ T_X†` is the mate of a positive endomorphism `h_X`. The `h_X` form a positive monoidal
automorphism of the identity functor, and `u` is its square root.

## Main declarations

* `CategoryTheory.RightRigidCategory.existsUnique_smul_isUnitarilyEquivalent`: for unitary dual
  functors `R` and `S`, exactly one positive `u` makes `u • R` unitarily equivalent to `S`;
* `TauCeti.UnitaryDualFunctorClass.instTorsor`: the unitary dual functors up to unitary equivalence
  form a torsor over the positive monoidal automorphisms of the identity functor;
* `CategoryTheory.RightRigidCategory.forall_isStandard_smul_iff_eq_one`: a positive rescaling of
  standard solutions is standard only if it is trivial.

## References

* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323). Numbers refer to the
  arXiv version. This is the part of Theorem A which concerns unitary dual functors, with positive
  monoidal automorphisms of the identity functor in place of homomorphisms from the universal
  grading groupoid to the positive reals.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing LaxMonoidalFunctor TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] [MonoidalCategory C]

namespace CategoryTheory.RightRigidCategory

variable {R S : RightRigidCategory C}

/-- If taking mates with respect to `R` commutes with the dagger, then an endomorphism of `X` is
positive as soon as its mate is of the form `g ≫ dagger g`. -/
theorem nonneg_of_rightMate_eq_comp_dagger (hR : @IsDaggerDualFunctor C _ _ _ R) {X Y : C}
    {f : X ⟶ X} (g : (R.rightDual X).rightDual ⟶ Y)
    (h : rightMate (R.rightDual X).exact (R.rightDual X).exact f = g ≫ dagger g) :
    0 ≤ End.of f := by
  -- The square root of `g ≫ dagger g` is the mate of a self-adjoint square root `b` of `f`.
  let s := CFC.sqrt (End.of (g ≫ dagger g))
  let b : X ⟶ X := leftMate (R.rightDual X).exact (R.rightDual X).exact s.asHom
  have hb : rightMate (R.rightDual X).exact (R.rightDual X).exact b = s.asHom :=
    rightMate_leftMate _ _ _
  have hs : dagger s.asHom = s.asHom :=
    End.dagger_asHom_of_nonneg (CFC.sqrt_nonneg _)
  have hss : s.asHom ≫ s.asHom = g ≫ dagger g :=
    congrArg End.asHom (CFC.sqrt_mul_sqrt_self _ (End.self_comp_dagger_nonneg g))
  have hf : f = b ≫ dagger b := by
    refine rightMate_injective (R.rightDual X).exact (R.rightDual X).exact ?_
    rw [h, comp_rightMate (pY := (R.rightDual X).exact), ← dagger_rightMate hR, hb, hs, hss]
  rw [hf]
  exact End.self_comp_dagger_nonneg b

/-- **Unitary dual functors differ by a unique positive automorphism.** For any two unitary dual
functors `R` and `S` on a C*-category with a dagger monoidal structure, there is exactly one
positive monoidal automorphism `u` of the identity functor such that the rescaled choice `u • R` is
unitarily equivalent to `S`. -/
theorem existsUnique_smul_isUnitarilyEquivalent [DaggerMonoidalCategory C]
    (hR : @IsUnitaryDualFunctor C _ _ _ R) (hS : @IsUnitaryDualFunctor C _ _ _ S) :
    ∃! u : positiveMonoidalAut C, (u • R).IsUnitarilyEquivalent S := by
  have hR' := hR.toIsDaggerDualFunctor
  obtain ⟨h, hh⟩ := exists_aut_rightMate_eq hR hS
  have hpos : h ∈ positiveMonoidalAut C :=
    mem_positiveMonoidalAut_iff.2 fun X ↦ nonneg_of_rightMate_eq_comp_dagger hR' _ (hh X)
  -- For a positive `u`, the rescaled choice `u • R` is equivalent to `S` exactly when `u * u = h`.
  have key (u : positiveMonoidalAut C) :
      (u • R).IsUnitarilyEquivalent S ↔ (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) * u = h := by
    refine (smul_isUnitarilyEquivalent_iff hR' _).trans ⟨fun H ↦ ?_, fun H X ↦ ?_⟩
    · refine autIdApp_injective (funext fun X ↦ Iso.ext ?_)
      refine rightMate_injective (R.rightDual X).exact (R.rightDual X).exact ?_
      rw [hh, ← H, dagger_autIdApp_hom_of_mem_positiveMonoidalAut u.property, autIdApp_mul,
        Iso.trans_hom]
    · rw [← hh, ← H, dagger_autIdApp_hom_of_mem_positiveMonoidalAut u.property, autIdApp_mul,
        Iso.trans_hom]
  obtain ⟨v, ⟨hv, hvh⟩, huniq⟩ := existsUnique_mul_self_eq_of_mem_positiveMonoidalAut hpos
  exact ⟨⟨v, hv⟩, (key _).2 hvh, fun w hw ↦ Subtype.ext (huniq w ⟨w.property, (key w).1 hw⟩)⟩

/-- Let every chosen pairing of `R` be a standard solution of the conjugate equations. After
rescaling by a positive monoidal automorphism `u` of the identity functor, the pairings are all
standard only if `u` is the identity. -/
theorem forall_isStandard_smul_iff_eq_one [MonoidalPreadditive C] [DaggerMonoidalCategory C]
    (hR : ∀ X : C, (R.rightDual X).exact.IsStandard) (u : positiveMonoidalAut C) :
    (∀ X : C, ((u • R).rightDual X).exact.IsStandard) ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [h, one_smul]⟩
  have hD : @IsUnitaryDualFunctor C _ _ _ R :=
    letI := R
    isUnitaryDualFunctor_of_isStandard hR
  have hu := isUnitarilyEquivalent_iff_rightDualFunctorIso.2
    ((isUnitary_rightDualFunctorIso_hom_app_iff (u • R) R hR).2 h)
  exact Subtype.ext (eq_one_of_mem_positiveMonoidalAut_of_isUnitary u.property
    ((smul_isUnitarilyEquivalent_self_iff hD.toIsDaggerDualFunctor _).1 hu))

end CategoryTheory.RightRigidCategory

namespace TauCeti.UnitaryDualFunctorClass

variable [DaggerMonoidalCategory C]

/-- For any two classes `x` and `y` of unitary dual functors, exactly one positive monoidal
automorphism of the identity functor carries `x` to `y`. -/
theorem existsUnique_smul_eq (x y : UnitaryDualFunctorClass C) :
    ∃! u : positiveMonoidalAut C, u • x = y := by
  induction x with | h R
  induction y with | h S
  simpa only [Subgroup.smul_def, smul_mk, mk_eq_mk_iff, UnitaryDualFunctor.smul_rightDuals] using
    RightRigidCategory.existsUnique_smul_isUnitarilyEquivalent R.isUnitaryDualFunctor
      S.isUnitaryDualFunctor

/-- **The torsor of unitary dual functors.** If a C*-category with a dagger monoidal structure has a
unitary dual functor, then the positive monoidal automorphisms of its identity functor act freely
and transitively on the unitary dual functors up to unitary equivalence. -/
noncomputable instance instTorsor [Nonempty (UnitaryDualFunctorClass C)] :
    Torsor (positiveMonoidalAut C) (UnitaryDualFunctorClass C) where
  sdiv x y := (existsUnique_smul_eq y x).choose
  sdiv_smul' x y := (existsUnique_smul_eq y x).choose_spec.1
  smul_sdiv' u x := ((existsUnique_smul_eq x (u • x)).choose_spec.2 u rfl).symm

end TauCeti.UnitaryDualFunctorClass
