/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Derived tensor products of perfect objects

On an arbitrary scheme `X`, the derived tensor product `E ⊗ᴸ F` of two perfect objects of `D(𝒪_X)`
is perfect (`AlgebraicGeometry.Scheme.Modules.isPerfect_derivedTensor`). No finiteness of `X` is
needed, because perfectness is a local condition.

Locally `E` is represented by a bounded complex of finite free modules. For a fixed perfect `F`, the
objects `E` for which `E ⊗ᴸ F` is perfect form a triangulated subcategory. It contains `𝒪_X`, hence
finite free modules, hence bounded complexes of these.

## References

* [Stacks Project, Lemma 20.49.8](https://stacks.math.columbia.edu/tag/09J5).
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, The Grothendieck Festschrift III (1990), 2.5.1.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- The derived tensor product of a bounded complex of finite free modules with a perfect object is
perfect. This is the local case of `isPerfect_derivedTensor`. -/
private theorem isPerfect_derivedTensor_Q_obj_of_free {P : CochainComplex X.Modules ℤ}
    (hP : CochainComplex.bounded _ P)
    (hfree : ∀ i : ℤ, ∃ I : Type u, Finite I ∧ Nonempty (P.X i ≅ SheafOfModules.free I))
    {F : DerivedCategory X.Modules} (hF : isPerfect X F) :
    isPerfect X (((TauCeti.derivedTensor X.Modules).obj (Q.obj P)).obj F) := by
  let T := (TauCeti.derivedTensor X.Modules).flip.obj F
  refine ((isPerfect X).inverseImage T).prop_Q_obj_of_bounded hP fun n ↦ ?_
  obtain ⟨I, _, ⟨e⟩⟩ := hfree n
  let G : X.Modules ⥤ DerivedCategory X.Modules := singleFunctor X.Modules 0 ⋙ T
  let O : X.Modules := SheafOfModules.unit _
  have hO : (isPerfect X).inverseImage G O :=
    (isPerfect X).prop_of_iso ((TauCeti.derivedTensorLeftUnitor X.Modules).app F).symm hF
  have : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts
  have := (isPerfect X).isClosedUnderFiniteProducts_inverseImage G
  exact ((isPerfect X).inverseImage G).prop_of_iso
    ((biproduct.isoProduct fun _ : I ↦ O).symm ≪≫ biproduct.isoCoproduct _ ≪≫ e.symm)
    (((isPerfect X).inverseImage G).prop_product fun _ ↦ hO)

/-- **The derived tensor product of perfect objects is perfect** (Stacks, Lemma 20.49.8,
Tag 09J5), on an arbitrary scheme. -/
theorem isPerfect_derivedTensor {E F : DerivedCategory X.Modules} (hE : isPerfect X E)
    (hF : isPerfect X F) :
    isPerfect X (((TauCeti.derivedTensor X.Modules).obj E).obj F) := by
  refine (isPerfect_iff_exists_isOpenImmersion _).2 fun x ↦ ?_
  obtain ⟨V, j, _, ⟨v, hv⟩, P, hP, hfree, ⟨e⟩⟩ := (isPerfect_iff_exists_free E).1 hE x
  let := HasDerivedCategory.standard V.Modules
  -- On `V`, the restriction of `E ⊗ᴸ F` is `P ⊗ᴸ F|_V`.
  have hV : isPerfect V (j.derivedRestrict.obj
      (((TauCeti.derivedTensor X.Modules).obj E).obj F)) :=
    (isPerfect V).prop_of_iso
      (((TauCeti.derivedTensor _).mapIso e).app _ ≪≫ (j.derivedRestrictTensorIso.app E).app F)
      (isPerfect_derivedTensor_Q_obj_of_free hP hfree (isPerfect_derivedRestrict j hF))
  obtain ⟨W, hW, P', hP', ⟨e'⟩⟩ := (isPerfect_iff _).1 hV v
  let := HasDerivedCategory.standard W.toScheme.Modules
  exact ⟨W, W.ι ≫ j, inferInstance, ⟨⟨v, hW⟩, hv⟩, P', hP',
    ⟨e' ≪≫ (Scheme.Hom.derivedRestrictComp W.ι j _ rfl).app _⟩⟩

end AlgebraicGeometry.Scheme.Modules
