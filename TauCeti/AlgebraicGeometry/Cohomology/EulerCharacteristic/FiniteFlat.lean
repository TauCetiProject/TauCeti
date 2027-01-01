/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.VectorBundle
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.ProjectionFormula
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Euler characteristics of pullbacks along finite flat morphisms

Let `f : X ⟶ Y` be a finite flat morphism of degree `n` over a field `k`, with `Y` proper over `k`.
If `f^* f_* 𝒪_X` is a free sheaf, for instance if `f` is a torsor under a finite group scheme over
`k`, then `χ(X, f^* M) = n · χ(Y, M)` for every coherent `𝒪_Y`-module `M`. Without the freeness
this fails: a double cover of the projective line by an elliptic curve has `χ(X, 𝒪_X) = 0`.

By the projection formula `χ(X, f^* M) = χ(Y, f_* 𝒪_X ⊗ M)`, and `E = f_* 𝒪_X` is a vector bundle of
rank `n` with `E ⊗ E ≅ f_* f^* E ≅ f_* 𝒪_X^n ≅ 𝒪_Y^n ⊗ E`. For such an `E`,
`χ(Y, E ⊗ M) = n · χ(Y, M)` by
`AlgebraicGeometry.Scheme.Modules.twistedEulerChar_tensor_of_tensor_self_iso`.

The statement is proved for the twists by the class of a line bundle on `Y`; the class `1` gives the
Euler characteristics themselves.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pullback_of_pullback_pushforward_unit_iso_free`:
  `χ(X, f^* M) = n · χ(Y, M)` for a finite flat morphism `f` of degree `n` with `f^* f_* 𝒪_X` free.

## References

* D. Mumford, *Abelian Varieties*, §12, Theorem 2, for the quotient by a finite group scheme acting
  freely.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

/-- **The Euler characteristic of a pullback along a finite flat morphism.** Let `f : X ⟶ Y` be a
finite flat morphism of constant degree `n` over a field, with `Y` proper, such that
`f^* f_* 𝒪_X ≅ 𝒪_X^n`. Then `χ(X, f^* (M ⊗ c)) = n · χ(Y, M ⊗ c)` for every coherent `𝒪_Y`-module
`M` and every line-bundle class `c` on `Y`.

The degree has to be prescribed on all of `Y`: over the points outside the image of `f` the
isomorphism says nothing, and for `X = ∅` it exists for every `n`. -/
theorem twistedEulerChar_pullback_of_pullback_pushforward_unit_iso_free {n : ℕ}
    (hf : ∀ y, f.finrank y = n)
    (e : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X))) ≅
      FiniteLocallyFreeSheaf.free X (ULift.{u} (Fin n)))
    (M : Y.Modules) [M.IsFinitePresentation] (c : LineBundleClass Y) :
    Modules.twistedEulerChar k ((Modules.pullback f).obj M) (LineBundleClass.pullback f c) =
      n * Modules.twistedEulerChar k M c := by
  let E : FiniteLocallyFreeSheaf.FixedRank Y n :=
    ⟨(FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf X)),
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).mpr fun y ↦
        (FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y).trans (hf y)⟩
  let F := FiniteLocallyFreeSheaf.free Y (ULift.{u} (Fin n))
  have hE : E.obj.obj = (Modules.pushforward f).obj (𝟙_ X.Modules) := by
    rw [FiniteLocallyFreeSheaf.pushforward_obj_obj, ObjectProperty.tensorUnit_obj]
  -- `E ⊗ E ≅ f_* (f^* E) ≅ f_* (f^* 𝒪_Y^n) ≅ 𝒪_Y^n ⊗ E` by the projection formula.
  let e' : E.obj.obj ⊗ E.obj.obj ≅ F.obj ⊗ E.obj.obj :=
    whiskerLeftIso _ (eqToIso hE) ≪≫ FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E.obj ≪≫
      (Modules.pushforward f).mapIso (eqToIso (ObjectProperty.ι_obj _).symm ≪≫
        (Modules.isFiniteLocallyFree X).ι.mapIso
          (e ≪≫ (FiniteLocallyFreeSheaf.pullbackFreeIso f _).symm) ≪≫
        eqToIso (ObjectProperty.ι_obj _)) ≪≫
      (FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f F).symm ≪≫
      whiskerLeftIso _ (eqToIso hE.symm)
  -- `f_* (f^* M) ≅ M ⊗ f_* 𝒪_X ≅ E ⊗ M`, again by the projection formula.
  let i : (Modules.pushforward f).obj ((Modules.pullback f).obj M) ≅ E.obj.obj ⊗ M :=
    (Modules.pushforward f).mapIso (ρ_ _).symm ≪≫
      (asIso (f.tensorPushforwardHom M (𝟙_ X.Modules))).symm ≪≫ β_ _ _ ≪≫
      whiskerRightIso (eqToIso hE.symm) M
  rw [← f.twistedEulerChar_pushforward_of_isAffineHom k, Modules.twistedEulerChar_congr i,
    Modules.twistedEulerChar_tensor_of_tensor_self_iso k E e']

end AlgebraicGeometry.Scheme.Hom

end
