/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Functor
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn.Bounded
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.ExtensionByZero
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Extensions
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Kernels
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.SepClosed
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Products
public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# The bounded constructible derived category of étale sheaves

Let `X` be a scheme and `Λ` a ring. In the derived category `D(X, Λ)` of étale sheaves of
`Λ`-modules on `X`, this file defines the property of being bounded with constructible cohomology
sheaves, whose full subcategory is `Dᵇ_c(X, Λ)`, and the property of being lisse, that is, of having
finite lisse cohomology sheaves. Both are properties of objects of Mathlib's `DerivedCategory`, so
they are invariant under quasi-isomorphism by construction.

Constructible sheaves over a Noetherian ring `Λ` are closed under kernels, cokernels and extensions.
Hence `Dᵇ_c(X, Λ)` is a triangulated subcategory of `D(X, Λ)`, the canonical t-structure induces a
t-structure on it with the same truncations, and the heart of the latter is the category of
constructible sheaves.

## Main definitions

* `AlgebraicGeometry.Scheme.boundedConstructible X Λ`: the bounded objects of `D(X, Λ)` with
  constructible cohomology sheaves.
* `AlgebraicGeometry.Scheme.isLisse X Λ`: the objects of `D(X, Λ)` with finite lisse cohomology
  sheaves. A sheaf placed in one degree is lisse exactly when it is finite lisse
  (`AlgebraicGeometry.Scheme.isLisse_singleFunctor_obj_iff`).
* `AlgebraicGeometry.Scheme.heartBoundedConstructible`: constructible sheaves are the heart of
  `Dᵇ_c(X, Λ)`.
* `AlgebraicGeometry.Scheme.truncLEBoundedConstructibleIso`,
  `AlgebraicGeometry.Scheme.truncGEBoundedConstructibleIso`: truncations in `Dᵇ_c(X, Λ)` are
  truncations in `D(X, Λ)`.

## Main results

* `AlgebraicGeometry.Scheme.isTriangulated_boundedConstructible` and
  `AlgebraicGeometry.Scheme.hasInducedTStructure_boundedConstructible`: for `Λ` Noetherian,
  `Dᵇ_c(X, Λ)` is triangulated and has an induced t-structure; likewise for lisse complexes.
* `AlgebraicGeometry.Scheme.boundedConstructible_smallEtalePullback` and
  `AlgebraicGeometry.Scheme.boundedConstructible_smallEtaleExtensionByZero`: `Dᵇ_c` is preserved by
  inverse images and by extension by zero along quasi-compact open immersions.
* `AlgebraicGeometry.Scheme.boundedConstructible_Spec_iff`: over a separably closed field,
  `Dᵇ_c` consists of the bounded complexes whose cohomology sheaves have finitely generated stalks.
* `AlgebraicGeometry.Scheme.homologyIn_constructibleSheaf_sigma_shift` and
  `AlgebraicGeometry.Scheme.not_boundedConstructible_sigma_shift`: `⨁_{n ≥ 0} Λ⟦n⟧` has
  constructible cohomology sheaves, but is not in `Dᵇ_c` if `X` is nonempty and `Λ` nonzero.

## References

* The Stacks Project, Tag 095W and Tag 06UQ.
-/

public section

universe w w' u

open CategoryTheory Limits Triangulated DerivedCategory TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- The *bounded constructible* objects of the derived category `D(X, Λ)` of étale sheaves of
`Λ`-modules on `X`: the bounded objects all of whose cohomology sheaves are constructible. The full
subcategory on them is `Dᵇ_c(X, Λ)`. -/
def boundedConstructible :
    ObjectProperty (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  TStructure.t.bounded ⊓ homologyIn (X.constructibleSheaf Λ)

/-- The *lisse* objects of `D(X, Λ)`: those all of whose cohomology sheaves are finite lisse, that
is, locally constant with finitely generated values. No boundedness is required. -/
def isLisse :
    ObjectProperty (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  homologyIn Sheaf.IsFiniteLisse

variable {X Λ} {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}

lemma boundedConstructible_iff :
    X.boundedConstructible Λ K ↔ TStructure.t.bounded K ∧
      ∀ n : ℤ, X.constructibleSheaf Λ ((homologyFunctor _ n).obj K) :=
  and_congr_right fun _ ↦ homologyIn_iff K

lemma isLisse_iff :
    X.isLisse Λ K ↔ ∀ n : ℤ, ((homologyFunctor _ n).obj K).IsFiniteLisse :=
  homologyIn_iff K

variable (X Λ)

instance isClosedUnderIsomorphisms_boundedConstructible :
    (X.boundedConstructible Λ).IsClosedUnderIsomorphisms :=
  inferInstanceAs (TStructure.t.bounded ⊓ homologyIn _).IsClosedUnderIsomorphisms

instance isClosedUnderIsomorphisms_isLisse : (X.isLisse Λ).IsClosedUnderIsomorphisms :=
  inferInstanceAs (homologyIn _).IsClosedUnderIsomorphisms

instance isStableUnderShift_isLisse : (X.isLisse Λ).IsStableUnderShift ℤ :=
  inferInstanceAs ((homologyIn _).IsStableUnderShift ℤ)

section Noetherian

variable [IsNoetherianRing Λ]

/-- **`Dᵇ_c(X, Λ)` is triangulated** for a Noetherian coefficient ring `Λ`. -/
instance isTriangulated_boundedConstructible : (X.boundedConstructible Λ).IsTriangulated :=
  inferInstanceAs (TStructure.t.bounded ⊓ homologyIn _).IsTriangulated

/-- The canonical t-structure of `D(X, Λ)` induces a t-structure on `Dᵇ_c(X, Λ)`. Its truncations
are those of `D(X, Λ)`: see `truncLEBoundedConstructibleIso`. -/
instance hasInducedTStructure_boundedConstructible :
    (X.boundedConstructible Λ).HasInducedTStructure TStructure.t :=
  inferInstanceAs ((TStructure.t.bounded ⊓ homologyIn _).HasInducedTStructure TStructure.t)

/-- Lisse complexes form a triangulated subcategory of `D(X, Λ)`, for `Λ` Noetherian. -/
instance isTriangulated_isLisse : (X.isLisse Λ).IsTriangulated :=
  inferInstanceAs (homologyIn (Sheaf.IsFiniteLisse :
    ObjectProperty (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))).IsTriangulated

/-- The canonical t-structure of `D(X, Λ)` induces a t-structure on lisse complexes. -/
instance hasInducedTStructure_isLisse : (X.isLisse Λ).HasInducedTStructure TStructure.t :=
  have : (homologyIn (Sheaf.IsFiniteLisse :
    ObjectProperty (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))).IsTriangulated :=
    X.isTriangulated_isLisse Λ
  hasInducedTStructure_homologyIn _

end Noetherian

variable {X Λ}

/-- A sheaf placed in one degree is in `Dᵇ_c(X, Λ)` if and only if it is constructible. -/
@[simp]
theorem boundedConstructible_singleFunctor_obj_iff
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℤ) :
    X.boundedConstructible Λ ((singleFunctor _ n).obj F) ↔ X.constructibleSheaf Λ F :=
  bounded_inf_homologyIn_singleFunctor_obj_iff F n

/-- A sheaf placed in one degree is a lisse complex if and only if it is finite lisse. -/
@[simp]
theorem isLisse_singleFunctor_obj_iff
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) (n : ℤ) :
    X.isLisse Λ ((singleFunctor _ n).obj F) ↔ F.IsFiniteLisse :=
  homologyIn_singleFunctor_obj_iff (P := Sheaf.IsFiniteLisse) F n

/-- A bounded lisse complex is in `Dᵇ_c(X, Λ)`. -/
theorem boundedConstructible_of_isLisse (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) :
    X.boundedConstructible Λ K :=
  boundedConstructible_iff.2
    ⟨hb, fun n ↦ constructibleSheaf_of_isFiniteLisse (isLisse_iff.1 hK n)⟩

section Heart

variable (X Λ) [IsNoetherianRing Λ]

/-- **The heart of `Dᵇ_c(X, Λ)` is the category of constructible sheaves.** The inclusion places a
constructible sheaf in degree `0`. -/
noncomputable instance heartBoundedConstructible :
    ((X.boundedConstructible Λ).tStructure TStructure.t).Heart
      (X.constructibleSheaf Λ).FullSubcategory :=
  heartOfSingleFunctor _ _ fun F ↦ boundedConstructible_singleFunctor_obj_iff F 0

/-- **Truncations in `Dᵇ_c(X, Λ)` are truncations in `D(X, Λ)`**, for `τ^{≤ n}`. The isomorphism is
compatible with the maps to the identity by
`CategoryTheory.Functor.truncLECompIso_hom_app_truncLEι_app`. -/
noncomputable abbrev truncLEBoundedConstructibleIso (n : ℤ) :
    ((X.boundedConstructible Λ).tStructure TStructure.t).truncLE n ⋙ (X.boundedConstructible Λ).ι ≅
      (X.boundedConstructible Λ).ι ⋙ TStructure.t.truncLE n :=
  (X.boundedConstructible Λ).ι.truncLECompIso _ _ n

/-- **Truncations in `Dᵇ_c(X, Λ)` are truncations in `D(X, Λ)`**, for `τ^{≥ n}`. The isomorphism is
compatible with the maps from the identity by
`CategoryTheory.Functor.map_truncGEπ_app_truncGECompIso_hom_app`. -/
noncomputable abbrev truncGEBoundedConstructibleIso (n : ℤ) :
    ((X.boundedConstructible Λ).tStructure TStructure.t).truncGE n ⋙ (X.boundedConstructible Λ).ι ≅
      (X.boundedConstructible Λ).ι ⋙ TStructure.t.truncGE n :=
  (X.boundedConstructible Λ).ι.truncGECompIso _ _ n

end Heart

section Functoriality

variable {Y : Scheme.{u}}
  [HasDerivedCategory.{w'} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- The inverse image along any morphism of schemes `g : Y ⟶ X` sends `Dᵇ_c(X, Λ)` to
`Dᵇ_c(Y, Λ)`. -/
theorem boundedConstructible_smallEtalePullback (g : Y ⟶ X) (hK : X.boundedConstructible Λ K) :
    Y.boundedConstructible Λ ((g.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) :=
  ⟨Functor.bounded_mapDerivedCategory _ K hK.1, homologyIn_mapDerivedCategory_obj _
    (fun _ hF ↦ constructibleSheaf_smallEtalePullback hF g) hK.2⟩

/-- The inverse image along any morphism of schemes sends lisse complexes to lisse complexes. -/
theorem isLisse_smallEtalePullback (g : Y ⟶ X) (hK : X.isLisse Λ K) :
    Y.isLisse Λ ((g.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) :=
  homologyIn_mapDerivedCategory_obj (P' := Sheaf.IsFiniteLisse) _
    (fun _ hF ↦ Sheaf.IsFiniteLisse.smallEtalePullback hF g) hK

/-- Extension by zero along a quasi-compact open immersion `j : Y ⟶ X` sends `Dᵇ_c(Y, Λ)` to
`Dᵇ_c(X, Λ)`. -/
theorem boundedConstructible_smallEtaleExtensionByZero (j : Y ⟶ X) [IsOpenImmersion j]
    [QuasiCompact j] {L : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))}
    (hL : Y.boundedConstructible Λ L) :
    X.boundedConstructible Λ
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.obj L) :=
  ⟨Functor.bounded_mapDerivedCategory _ L hL.1, homologyIn_mapDerivedCategory_obj _
    (fun _ hF ↦ j.constructibleSheaf_smallEtaleExtensionByZero hF) hL.2⟩

end Functoriality

section Examples

/-- A Grothendieck abelian category has exact countable coproducts. -/
private theorem hasExactColimitsOfShape_discrete_nat (C : Type*) [Category* C] [Abelian C]
    [IsGrothendieckAbelian.{u} C] :
    ∃ _ : HasColimitsOfShape (Discrete ℕ) C, HasExactColimitsOfShape (Discrete ℕ) C :=
  ⟨inferInstance, inferInstance⟩

/-- The shifts `M⟦n⟧` of the constant sheaf on a finitely generated `Λ`-module are lisse, for
instance `Λ⟦3⟧`. -/
theorem isLisse_shift_constantSheaf (M : ModuleCat.{u} Λ) [Module.Finite Λ M] (n : ℤ) :
    X.isLisse Λ (((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M))⟦n⟧) :=
  (X.isLisse Λ).le_shift n _
    ((isLisse_singleFunctor_obj_iff _ 0).2 (Sheaf.isFiniteLisse_constantSheaf M))

/-- `D(X, Λ)` has countable coproducts, as the derived category of a Grothendieck abelian
category. -/
instance hasColimitsOfShape_discrete_nat_derivedCategory : HasColimitsOfShape (Discrete ℕ)
    (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  have := (hasExactColimitsOfShape_discrete_nat
    (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))).choose
  inferInstance

/-- For a finitely generated `Λ`-module `M`, for instance `Λ` itself, the cohomology sheaves of
`⨁_{n ≥ 0} M⟦n⟧` are constructible. -/
theorem homologyIn_constructibleSheaf_sigma_shift (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    homologyIn (X.constructibleSheaf Λ) (∐ fun n : ℕ ↦ ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M))⟦(n : ℤ)⟧) := by
  obtain ⟨_, _⟩ := hasExactColimitsOfShape_discrete_nat
    (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))
  exact homologyIn_sigma_shift_singleFunctor (constructibleSheaf_constantSheaf M)

/-- `⨁_{n ≥ 0} M⟦n⟧` is not in `Dᵇ_c(X, Λ)` for a nonzero module `M` on a nonempty scheme `X`:
it is not bounded. -/
theorem not_boundedConstructible_sigma_shift [Nonempty X] (M : ModuleCat.{u} Λ) [Nontrivial M] :
    ¬ X.boundedConstructible Λ (∐ fun n : ℕ ↦ ((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M))⟦(n : ℤ)⟧) := by
  obtain ⟨_, _⟩ := hasExactColimitsOfShape_discrete_nat
    (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))
  refine fun h ↦ not_bounded_sigma_shift_singleFunctor (fun hM ↦ not_subsingleton M ?_)
    (boundedConstructible_iff.1 h).1
  -- the stalk of the constant sheaf at a geometric point is `M`
  let p := (pointSmallEtale (GeometricPoint.ofPoint (Classical.arbitrary X)).hom)
  exact ModuleCat.isZero_iff_subsingleton.1
    ((p.sheafFiber.map_isZero hM).of_iso (p.sheafFiberConstantSheafIso M).symm)

end Examples

section SepClosed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))]

/-- **`Dᵇ_c` of a geometric point.** Over a separably closed field, an object of the derived
category of étale sheaves of `Λ`-modules is in `Dᵇ_c` if and only if it is bounded and the stalks of
its cohomology sheaves are finitely generated. -/
theorem boundedConstructible_Spec_iff
    {K : DerivedCategory (Sheaf (smallEtaleTopology (Spec (.of Ω))) (ModuleCat.{u} Λ))} :
    (Spec (.of Ω)).boundedConstructible Λ K ↔ TStructure.t.bounded K ∧
      ∀ n : ℤ, Module.Finite Λ ((etaleStalk Λ (𝟙 _)).obj ((homologyFunctor _ n).obj K)) :=
  boundedConstructible_iff.trans <| and_congr_right fun _ ↦
    forall_congr' fun _ ↦ constructibleSheaf_Spec_iff_finite_etaleStalk

end SepClosed

end AlgebraicGeometry.Scheme
