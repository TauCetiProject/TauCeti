/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Connecting

/-!
# The closed-immersion comparison, connecting maps and Mayer–Vietoris classes

Let `f : X ⟶ Y` be a closed immersion and `M` a sheaf of modules on `X`. The comparison isomorphism
`Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` is the Leray edge map `f.lerayEdge M n`: pullback of classes along
`f`, followed by the map induced by the counit `f^* f_* M ⟶ M`. It follows that the comparison
commutes with the connecting maps of short exact sequences, and that it sends the class of a
section for a cover of `Y` by two opens to its class for the inverse images of these opens.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardIso_hom_apply`: the closed-immersion
  comparison is the Leray edge map `lerayEdge`;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv_cohomologyδBaseLinear`:
  compatibility with connecting maps;
* `AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv_mayerVietorisBoundaryLinear`:
  the value on Mayer–Vietoris classes.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10, for the comparison isomorphism. The
  compatibilities proved here are not stated there.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

/-- For a closed immersion `f`, the comparison isomorphism `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` is the map
`f.lerayEdge M n`: pullback along `f` followed by the map induced by the counit
`f^* f_* M ⟶ M`. -/
theorem cohomologyPushforwardIso_hom_apply (M : X.Modules) (n : ℕ)
    (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIso f M n).hom x = f.lerayEdge M n x := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (cohomologyOnTopIso ((pushforward f).obj M) n).hom).surjective x
  refine (cohomologyPushforwardIso_hom_cohomologyOnTopIso_hom f M n y).trans
    (Eq.trans (congrArg (cohomologyOnTopIso M n).hom ?_)
      (f.cohomologyOnTopIso_hom_cohomologyOnPushforwardMap M n y))
  refine (TopCat.Hom.cohomologyPushforwardIso_hom_apply f.base f.isClosedEmbedding
    ((toSheaf X).obj M) n ⊤ y).trans
      (Eq.trans ?_
        (f.cohomologyOnPushforwardMap_eq_sheafAdjunctionContinuous_counit M n ⊤ y).symm)
  -- By definition, `TopCat.Sheaf.pullbackPushforwardAdjunction` is `sheafAdjunctionContinuous`, and
  -- the abelian sheaf underlying `f_* M` is the direct image of that of `M`.
  rfl

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- For a closed immersion over `R` and any module `M`, the comparison for modules whose positive
higher direct images vanish and the comparison for closed immersions are the same `R`-linear
isomorphism `Hⁿ(Y, f_* M) ≃ Hⁿ(X, M)`. No quasi-coherence is assumed. -/
theorem cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_eq (M : X.Modules) (n : ℕ) :
    f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R M
        (f.isZero_higherDirectImage_succ_of_isClosedImmersion M) n =
      f.cohomologyPushforwardBaseLinearEquiv R M n := by
  ext x
  rw [cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_apply,
    cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_apply,
    cohomologyPushforwardBaseLinearEquiv_apply, cohomologyPushforwardIso_hom_apply]

/-- **The closed-immersion comparison commutes with connecting maps.** Let `f : X ⟶ Y` be a closed
immersion over `R` and `S` a short exact sequence of modules on `X`. Then `f_* S` is short exact,
and in every degree the `R`-linear isomorphisms `Hⁿ(Y, f_* S.Xᵢ) ≃ Hⁿ(X, S.Xᵢ)` for `i = 3, 1`
commute with the connecting maps of `f_* S` and `S`. No quasi-coherence is assumed. -/
theorem cohomologyPushforwardBaseLinearEquiv_cohomologyδBaseLinear {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : Cohomology ((pushforward f).obj S.X₃) n₀) :
    f.cohomologyPushforwardBaseLinearEquiv R S.X₁ n₁
        (cohomologyδBaseLinear R Y (hS.map_of_exact (pushforward f)) n₀ n₁ h x) =
      cohomologyδBaseLinear R X hS n₀ n₁ h
        (f.cohomologyPushforwardBaseLinearEquiv R S.X₃ n₀ x) := by
  rw [cohomologyδBaseLinear_apply, cohomologyδBaseLinear_apply,
    cohomologyPushforwardBaseLinearEquiv_apply, cohomologyPushforwardBaseLinearEquiv_apply,
    cohomologyPushforwardIso_hom_apply, cohomologyPushforwardIso_hom_apply]
  exact f.lerayEdge_cohomologyδ hS _ h x

/-- **The closed-immersion comparison on Mayer–Vietoris classes.** Let `Y = U ∪ V` and let `s` be a
section of `f_* M` over `U ∩ V`, that is, a section of `M` over `f⁻¹ U ∩ f⁻¹ V`. The isomorphism
`H¹(Y, f_* M) ≃ H¹(X, M)` sends the Mayer–Vietoris class of `s` for the cover `U`, `V` to its class
for the cover `f⁻¹ U`, `f⁻¹ V`. -/
theorem cohomologyPushforwardBaseLinearEquiv_mayerVietorisBoundaryLinear (M : X.Modules)
    (U V : Y.Opens) (hUV : U ⊔ V = ⊤) (s : Γ((pushforward f).obj M, U ⊓ V)) :
    f.cohomologyPushforwardBaseLinearEquiv R M 1
        (mayerVietorisBoundaryLinear ((pushforward f).obj M) U V hUV s) =
      mayerVietorisBoundaryLinear M (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (f.preimage_sup_eq_top hUV) s := by
  rw [cohomologyPushforwardBaseLinearEquiv_apply, cohomologyPushforwardIso_hom_apply,
    lerayEdge_mayerVietorisBoundaryLinear]

/-- Let `f : X ⟶ Y` be an open and closed immersion over `R` and `M` a module on `Y`. Restriction
`H¹(Y, M) ⟶ H¹(Y, f_* f^* M) ≃ H¹(X, f^* M)` sends the Mayer–Vietoris class of a section `s` of `M`
over `U ∩ V`, for a cover `Y = U ∪ V`, to the Mayer–Vietoris class of the restriction of `s` for
the cover `f⁻¹ U`, `f⁻¹ V`. -/
theorem cohomologyPushforwardBaseLinearEquiv_restrict_mayerVietorisBoundaryLinear
    [IsOpenImmersion f] (M : Y.Modules) (U V : Y.Opens) (hUV : U ⊔ V = ⊤) (s : Γ(M, U ⊓ V)) :
    f.cohomologyPushforwardBaseLinearEquiv R ((Modules.restrictFunctor f).obj M) 1
        (cohomologyMapBaseLinear R Y ((restrictAdjunction f).unit.app M) 1
          (mayerVietorisBoundaryLinear M U V hUV s)) =
      mayerVietorisBoundaryLinear ((Modules.restrictFunctor f).obj M) (f ⁻¹ᵁ U) (f ⁻¹ᵁ V)
        (f.preimage_sup_eq_top hUV) (((restrictAdjunction f).unit.app M).app (U ⊓ V) s) := by
  refine Eq.trans (congrArg _ ?_)
    (f.cohomologyPushforwardBaseLinearEquiv_mayerVietorisBoundaryLinear R _ U V hUV _)
  rw [cohomologyMapBaseLinear_apply]
  exact (cohomologyMapLinear_apply _ _ _).symm.trans
    (mayerVietorisBoundaryLinear_naturality M U V hUV _ s)

end AlgebraicGeometry.Scheme.Hom
