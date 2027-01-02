/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Perfect
public import TauCeti.AlgebraicGeometry.Modules.Derived.Support
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete
import TauCeti.AlgebraicGeometry.Modules.Perfect.Pullback
import TauCeti.AlgebraicGeometry.Modules.Perfect.Retract
import TauCeti.AlgebraicGeometry.Modules.Perfect.Tensor

/-!
# Perfect objects supported on a closed subset

For a closed subset `Z` of a scheme `X`, `Perf_Z(X)` is the full subcategory of `D(𝒪_X)` on the
perfect objects whose restriction to `X ∖ Z` is zero. This file defines the corresponding property
of objects, `AlgebraicGeometry.Scheme.Modules.isPerfectSupportedOn Z`. It is the conjunction of
`isPerfect X` and `derivedSupportedOn Z`, and depends only on `Z` as a subset, not on a subscheme
structure. No finiteness of `X` or of the complement of `Z` is assumed.

The categories `Perf_Z(X)` are the source of K-theory with supports.
They are triangulated, closed under direct summands and idempotent complete.

## Main results

* `isPerfectSupportedOn_inf`, `isPerfectSupportedOn_top`, `isPerfectSupportedOn_bot_iff`:
  `Perf_{Z ∩ W}(X) = Perf_Z(X) ∩ Perf_W(X)`, `Perf_X(X)` consists of all perfect objects and
  `Perf_∅(X)` of the zero objects.
* `isPerfectSupportedOn_derivedPullback`: for an arbitrary morphism `f`, the derived pullback
  `Lf^*` sends `Perf_Z` to `Perf_{f⁻¹ Z}`.
* `isPerfectSupportedOn_derivedTensor`: the derived tensor product of objects of `Perf_Z(X)` and
  `Perf_W(X)` lies in `Perf_{Z ∩ W}(X)`.
* `isPerfectSupportedOn_mapDerivedCategory_tilde_obj_iff`: on `Spec A`, the sheaf complex of a
  perfect complex `M` of `A`-modules lies in `Perf_Z` if and only if the cohomology modules of `M`
  have support in `Z`.
* `isPerfectSupportedOn_cone_globalSectionsSmul`: the cone of a global function `s` on a finite
  locally free sheaf lies in `Perf_{V(s)}(X)`.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, The Grothendieck Festschrift III (1990), Definition 3.1.
* [Stacks Project, Definition 36.6.1](https://stacks.math.columbia.edu/tag/08DA), for complexes
  supported on a closed subset.
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated TopologicalSpace

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
  {Z W : Closeds X} {E F : DerivedCategory X.Modules}

/-- The perfect objects of `D(𝒪_X)` **supported on a closed subset** `Z`, that is, whose restriction
to the open complement of `Z` is zero. The corresponding full subcategory is `Perf_Z(X)`. It is an
abbreviation, so that it is a triangulated subcategory stable under direct summands by instance
inference. -/
abbrev isPerfectSupportedOn (Z : Closeds X) : ObjectProperty (DerivedCategory X.Modules) :=
  isPerfect X ⊓ derivedSupportedOn Z

/-- **The category `Perf_Z(X)` is idempotent complete.** -/
instance : IsIdempotentComplete (isPerfectSupportedOn Z).FullSubcategory :=
  (isPerfectSupportedOn Z).isIdempotentComplete_fullSubcategory

/-- `Perf_Z(X)` is monotone in `Z`. -/
@[gcongr]
theorem isPerfectSupportedOn_mono (h : Z ≤ W) : isPerfectSupportedOn Z ≤ isPerfectSupportedOn W :=
  inf_le_inf_left _ (derivedSupportedOn_mono h)

/-- `Perf_{Z ∩ W}(X) = Perf_Z(X) ∩ Perf_W(X)`. -/
theorem isPerfectSupportedOn_inf (Z W : Closeds X) :
    isPerfectSupportedOn (Z ⊓ W) = isPerfectSupportedOn Z ⊓ isPerfectSupportedOn W := by
  rw [isPerfectSupportedOn, derivedSupportedOn_inf, inf_inf_distrib_left]

/-- `Perf_X(X)` consists of all perfect objects. -/
theorem isPerfectSupportedOn_top : isPerfectSupportedOn (⊤ : Closeds X) = isPerfect X := by
  simp [isPerfectSupportedOn]

/-- `Perf_∅(X)` consists of the zero objects. -/
theorem isPerfectSupportedOn_bot_iff : isPerfectSupportedOn ⊥ E ↔ IsZero E := by
  rw [isPerfectSupportedOn, ObjectProperty.prop_inf_iff, derivedSupportedOn_bot_iff]
  exact and_iff_right_of_imp (isPerfect X).prop_of_isZero

/-- **Derived pullback of perfect objects with support**: for an arbitrary morphism of schemes
`f : Y ⟶ X`, `Lf^*` sends `Perf_Z(X)` to `Perf_{f⁻¹ Z}(Y)`. -/
theorem isPerfectSupportedOn_derivedPullback (f : Y ⟶ X) (hE : isPerfectSupportedOn Z E) :
    isPerfectSupportedOn (Z.preimage f.continuous) (f.derivedPullback.obj E) :=
  ⟨isPerfect_derivedPullback f hE.1, derivedSupportedOn_derivedPullback f hE.2⟩

/-- Restriction along an open immersion `f : Y ⟶ X` sends `Perf_Z(X)` to `Perf_{f⁻¹ Z}(Y)`. -/
theorem isPerfectSupportedOn_derivedRestrict (f : Y ⟶ X) [IsOpenImmersion f]
    (hE : isPerfectSupportedOn Z E) :
    isPerfectSupportedOn (Z.preimage f.continuous) (f.derivedRestrict.obj E) :=
  ⟨isPerfect_derivedRestrict f hE.1, derivedSupportedOn_derivedRestrict f hE.2⟩

/-- **Derived tensor products of perfect objects intersect supports**: if `E` lies in `Perf_Z(X)`
and `F` in `Perf_W(X)`, then `E ⊗ᴸ F` lies in `Perf_{Z ∩ W}(X)`. -/
theorem isPerfectSupportedOn_derivedTensor (hE : isPerfectSupportedOn Z E)
    (hF : isPerfectSupportedOn W F) :
    isPerfectSupportedOn (Z ⊓ W) (((TauCeti.derivedTensor X.Modules).obj E).obj F) :=
  ⟨isPerfect_derivedTensor hE.1 hF.1, derivedSupportedOn_derivedTensor hE.2 hF.2⟩

/-- **The cone of a global function.** For a finite locally free sheaf `M` and a global function
`s`, the cone of multiplication by `s` on `M`, placed in degree `n`, is perfect and supported on the
zero locus of `s`. For `M = 𝒪_X` this is the cone of `s : 𝒪_X ⟶ 𝒪_X`. -/
theorem isPerfectSupportedOn_cone_globalSectionsSmul {M : X.Modules}
    (hM : isFiniteLocallyFree X M) (s : Γ(X, ⊤)) (n : ℤ) {C : DerivedCategory X.Modules}
    {g : (singleFunctor X.Modules n).obj M ⟶ C}
    {h : C ⟶ ((singleFunctor X.Modules n).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor X.Modules n).map (M.globalSectionsSmul s)) g h ∈
      distTriang _) :
    isPerfectSupportedOn (X.basicOpen s).compl C :=
  ⟨(isPerfect X).ext_of_isTriangulatedClosed₃ _ hT (isPerfect_singleFunctor_obj hM n)
    (isPerfect_singleFunctor_obj hM n), derivedSupportedOn_cone_globalSectionsSmul M s n hT⟩

section Affine

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- On `Spec A`, the sheaf complex of a perfect complex `M` of `A`-modules lies in `Perf_Z(Spec A)`
if and only if the supports of the cohomology modules of `M` are contained in `Z`. -/
theorem isPerfectSupportedOn_mapDerivedCategory_tilde_obj_iff {Z : Closeds (Spec A)}
    {M : DerivedCategory (ModuleCat.{u} A)} (hM : TauCeti.DerivedDeRham.IsPerfect A M) :
    isPerfectSupportedOn Z ((tilde.functor A).mapDerivedCategory.obj M) ↔
      ∀ n : ℤ, _root_.Module.support A ((homologyFunctor (ModuleCat.{u} A) n).obj M) ⊆
        (Z : Set (Spec A)) :=
  (and_iff_right (isPerfect_mapDerivedCategory_tilde_obj hM)).trans
    derivedSupportedOn_mapDerivedCategory_tilde_obj_iff

end Affine

end AlgebraicGeometry.Scheme.Modules
