/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete
public import TauCeti.AlgebraicGeometry.Modules.Derived.Support
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Retract
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Support
import TauCeti.AlgebraicGeometry.Modules.Perfect.Pullback
import TauCeti.AlgebraicGeometry.Modules.Perfect.Tensor

/-!
# Perfect objects supported on a closed subset

For a closed subset `Z` of a scheme `X`, `Perf_Z(X)` is the full subcategory of `D(𝒪_X)` on the
perfect objects whose restriction to `X ∖ Z` is zero. This file defines the corresponding property
of objects, `AlgebraicGeometry.Scheme.Modules.isPerfectSupportedOn Z`. It is the conjunction of
`isPerfect X` and `derivedSupportedOn Z`, and depends only on `Z` as a subset, not on a subscheme
structure. No finiteness of `X` or of the complement of `Z` is assumed.

The categories `Perf_Z(X)` are triangulated, closed under direct summands and idempotent complete.
These properties are found by instance inference.

For quasi-compact `X`, `Perf_Z(X)` is the triangulated category underlying the K-theory of `X` with
supports in `Z`. Thomason and Trobaugh define the spectrum by the complicial Waldhausen category of
perfect complexes of globally finite Tor-amplitude that are acyclic on `X ∖ Z`. Perfectness is a
local condition, and bounds the Tor-amplitude locally on `X`. If `X` is quasi-compact, the bound is
therefore global, but in general it need not be. This file does not construct the Waldhausen
category or the spectrum.

## Main results

* `isPerfectSupportedOn_iff`, `Scheme.Hom.isPerfectSupportedOn_iff_isZero_derivedRestrict`,
  `isPerfectSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset`: an object of `Perf_Z(X)`
  is a perfect object supported on `Z`; for a perfect object this can be tested by restriction to
  `X ∖ Z`, or on the supports of the cohomology sheaves.
* `isPerfectSupportedOn_inf`, `isPerfectSupportedOn_top`, `isPerfectSupportedOn_bot_iff`:
  `Perf_{Z ∩ W}(X) = Perf_Z(X) ∩ Perf_W(X)`, `Perf_X(X)` consists of all perfect objects and
  `Perf_∅(X)` of the zero objects.
* `Scheme.Hom.isPerfectSupportedOn_derivedPullback`: for an arbitrary morphism `f`, the derived
  pullback `Lf^*` sends `Perf_Z` to `Perf_{f⁻¹ Z}`.
* `isPerfectSupportedOn_derivedTensor`: the derived tensor product of objects of `Perf_Z(X)` and
  `Perf_W(X)` lies in `Perf_{Z ∩ W}(X)`.
* `isPerfectSupportedOn_mapDerivedCategory_tilde_obj_iff`: on `Spec A`, the sheaf complex of a
  perfect complex `M` of `A`-modules lies in `Perf_Z` if and only if the cohomology modules of `M`
  have support in `Z`.
* `isPerfectSupportedOn_cone_globalSectionsSmul`: the cone of a global function `s` on a module
  which is perfect as a complex in one degree lies in `Perf_{V(s)}(X)`.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, The Grothendieck Festschrift III (1990), Definition 3.1, and 3.14–3.15 for pullback
  and for the tensor pairing with intersected supports.
* [Stacks Project, Remark 36.38.9](https://stacks.math.columbia.edu/tag/0FDN), for the triangulated
  subcategory of perfect complexes supported on a closed subset.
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
to the open complement of `Z` is zero. The corresponding full subcategory is `Perf_Z(X)`. -/
def isPerfectSupportedOn (Z : Closeds X) : ObjectProperty (DerivedCategory X.Modules) :=
  isPerfect X ⊓ derivedSupportedOn Z

/-- `Perf_Z(X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance : (isPerfectSupportedOn Z).IsTriangulated :=
  inferInstanceAs (isPerfect X ⊓ derivedSupportedOn Z).IsTriangulated

/-- `Perf_Z(X)` is stable under direct summands. -/
instance : (isPerfectSupportedOn Z).IsStableUnderRetracts :=
  inferInstanceAs (isPerfect X ⊓ derivedSupportedOn Z).IsStableUnderRetracts

/-- An object lies in `Perf_Z(X)` if and only if it is perfect and supported on `Z`. -/
theorem isPerfectSupportedOn_iff :
    isPerfectSupportedOn Z E ↔ isPerfect X E ∧ derivedSupportedOn Z E :=
  ObjectProperty.prop_inf_iff _ _ _

/-- A perfect object lies in `Perf_Z(X)` if and only if it restricts to zero along an open immersion
`j` whose image is the complement of `Z`. Any such `j`, and any model of the derived category of its
source, may be used. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isPerfectSupportedOn_iff_isZero_derivedRestrict
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = Z.compl) (hE : isPerfect X E) :
    isPerfectSupportedOn Z E ↔ IsZero (j.derivedRestrict.obj E) := by
  rw [isPerfectSupportedOn_iff, and_iff_right hE,
    j.derivedSupportedOn_iff_isZero_derivedRestrict hj]

/-- A perfect object lies in `Perf_Z(X)` if and only if the supports of its cohomology sheaves are
contained in `Z`. -/
theorem isPerfectSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset
    (hE : isPerfect X E) :
    isPerfectSupportedOn Z E ↔ ∀ n : ℤ,
      {x : X | Nontrivial (((homologyFunctor X.Modules n).obj E).presheaf.stalk x)} ⊆ Z := by
  rw [isPerfectSupportedOn_iff, and_iff_right hE,
    derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset]

/-- `Perf_Z(X)` is monotone in `Z`. -/
@[gcongr]
theorem isPerfectSupportedOn_mono (h : Z ≤ W) : isPerfectSupportedOn Z ≤ isPerfectSupportedOn W :=
  fun _ hE ↦ isPerfectSupportedOn_iff.2
    ((isPerfectSupportedOn_iff.1 hE).imp_right (derivedSupportedOn_mono h _))

/-- `Perf_{Z ∩ W}(X) = Perf_Z(X) ∩ Perf_W(X)`. -/
theorem isPerfectSupportedOn_inf (Z W : Closeds X) :
    isPerfectSupportedOn (Z ⊓ W) = isPerfectSupportedOn Z ⊓ isPerfectSupportedOn W := by
  unfold isPerfectSupportedOn
  rw [derivedSupportedOn_inf, inf_inf_distrib_left]

/-- `Perf_X(X)` consists of all perfect objects. -/
@[simp]
theorem isPerfectSupportedOn_top : isPerfectSupportedOn (⊤ : Closeds X) = isPerfect X := by
  simp [isPerfectSupportedOn]

/-- `Perf_∅(X)` consists of the zero objects. -/
@[simp]
theorem isPerfectSupportedOn_bot_iff : isPerfectSupportedOn ⊥ E ↔ IsZero E := by
  rw [isPerfectSupportedOn_iff, derivedSupportedOn_bot_iff]
  exact and_iff_right_of_imp (isPerfect X).prop_of_isZero

/-- **Derived pullback of perfect objects with support**: for an arbitrary morphism of schemes
`f : Y ⟶ X`, `Lf^*` sends `Perf_Z(X)` to `Perf_{f⁻¹ Z}(Y)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isPerfectSupportedOn_derivedPullback (f : Y ⟶ X)
    (hE : isPerfectSupportedOn Z E) :
    isPerfectSupportedOn (Z.preimage f.continuous) (f.derivedPullback.obj E) :=
  isPerfectSupportedOn_iff.2 <| (isPerfectSupportedOn_iff.1 hE).imp
    (isPerfect_derivedPullback f) f.derivedSupportedOn_derivedPullback

/-- Restriction along an open immersion `f : Y ⟶ X` sends `Perf_Z(X)` to `Perf_{f⁻¹ Z}(Y)`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isPerfectSupportedOn_derivedRestrict (f : Y ⟶ X)
    [IsOpenImmersion f] (hE : isPerfectSupportedOn Z E) :
    isPerfectSupportedOn (Z.preimage f.continuous) (f.derivedRestrict.obj E) :=
  isPerfectSupportedOn_iff.2 <| (isPerfectSupportedOn_iff.1 hE).imp
    (isPerfect_derivedRestrict f) f.derivedSupportedOn_derivedRestrict

/-- If `E` lies in `Perf_Z(X)` and `F` in `Perf_W(X)`, then the derived tensor product `E ⊗ᴸ F` lies
in `Perf_{Z ∩ W}(X)`: it is perfect and supported on the intersection `Z ∩ W`. -/
theorem isPerfectSupportedOn_derivedTensor (hE : isPerfectSupportedOn Z E)
    (hF : isPerfectSupportedOn W F) :
    isPerfectSupportedOn (Z ⊓ W) (((TauCeti.derivedTensor X.Modules).obj E).obj F) := by
  rw [isPerfectSupportedOn_iff] at hE hF ⊢
  exact ⟨isPerfect_derivedTensor hE.1 hF.1, derivedSupportedOn_derivedTensor hE.2 hF.2⟩

/-- **The cone of a global function.** For a module `M` which is perfect when placed in degree `n`,
for instance a finite locally free sheaf, and a global function `s`, the cone of multiplication by
`s` on `M`, placed in degree `n`, is perfect and supported on the zero locus of `s`. For `M = 𝒪_X`
this is the cone of `s : 𝒪_X ⟶ 𝒪_X`. -/
theorem isPerfectSupportedOn_cone_globalSectionsSmul {M : X.Modules} {n : ℤ}
    (hM : isPerfect X ((singleFunctor X.Modules n).obj M)) (s : Γ(X, ⊤))
    {C : DerivedCategory X.Modules} {g : (singleFunctor X.Modules n).obj M ⟶ C}
    {h : C ⟶ ((singleFunctor X.Modules n).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor X.Modules n).map (M.globalSectionsSmul s)) g h ∈
      distTriang _) :
    isPerfectSupportedOn (X.basicOpen s).compl C :=
  isPerfectSupportedOn_iff.2 ⟨(isPerfect X).ext_of_isTriangulatedClosed₃ _ hT hM hM,
    derivedSupportedOn_cone_globalSectionsSmul M s n hT⟩

section Affine

variable {A : CommRingCat.{u}} [HasDerivedCategory.{w} (Spec A).Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- On `Spec A`, the sheaf complex of a perfect complex `M` of `A`-modules lies in `Perf_Z(Spec A)`
if and only if the supports of the cohomology modules of `M` are contained in `Z`. -/
theorem isPerfectSupportedOn_mapDerivedCategory_tilde_obj_iff {Z : Closeds (Spec A)}
    {M : DerivedCategory (ModuleCat.{u} A)} (hM : TauCeti.DerivedDeRham.IsPerfect A M) :
    isPerfectSupportedOn Z ((tilde.functor A).mapDerivedCategory.obj M) ↔
      ∀ n : ℤ, _root_.Module.support A ((homologyFunctor (ModuleCat.{u} A) n).obj M) ⊆
        (Z : Set (Spec A)) := by
  rw [isPerfectSupportedOn_iff, and_iff_right (isPerfect_mapDerivedCategory_tilde_obj hM),
    derivedSupportedOn_mapDerivedCategory_tilde_obj_iff]

end Affine

end AlgebraicGeometry.Scheme.Modules
