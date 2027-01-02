/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.RankFiltration
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Subobject
public import TauCeti.AlgebraicTopology.TitsBuilding.LayerPoset
public import TauCeti.CategoryTheory.Exact.QConstruction.AdmissibleLayer
import TauCeti.CategoryTheory.Exact.Cancellation

/-!
# The rank filtration and the poset of layers of a vector space

Let `R` be a Prüfer domain, for instance a Dedekind domain, with fraction field `K`. Let `P` be a
finitely generated projective `R`-module of rank `m + 1`, and let `V = K ⊗ P`. Consider the
category of the finitely generated projective modules of rank at most `m` with a Q-morphism to `P`,
that is, the comma category over `P` of the `m`-th stage of the rank filtration of `Q(P(R))`. We
identify it with the partially ordered set `LayerPoset K V` of the proper layers of `V`, the pairs
of subspaces `W₀ ≤ W₁` other than `(0, V)`.

A Q-morphism `X ⟶ P` is a span `X ↞ M ↣ P`. It goes to the layer of the subspaces which the kernel
of `M ↠ X` and `M` span in `V`. In the other direction a layer `(W₀, W₁)` gives the span
`(W₁ ∩ P) / (W₀ ∩ P) ↞ W₁ ∩ P ↣ P`. The identification is compatible with isomorphisms `P ≅ P'` and
the induced isomorphisms of vector spaces, in particular with the action of the automorphisms
of `P`.

The reduced homology of the partially ordered set of proper layers is the Steinberg module of `V`,
in a single degree (`TauCeti.LayerPoset.homologyIsoSteinbergModule`). In this way the Steinberg
modules enter Quillen's proof that the K-groups of a ring of algebraic integers are finitely
generated.

## Main definitions

* `TauCeti.FiniteProjectiveModules.toLayerPoset K f hP`: the functor from the comma category to the
  poset of proper layers of `V`, for a localization `f : P → V` at the nonzero elements of `R`.

## Main results

* `TauCeti.FiniteProjectiveModules.isEquivalence_toLayerPoset`: the functor is an equivalence of
  categories.
* `TauCeti.FiniteProjectiveModules.fst_toLayerPoset_obj_spanOver` and
  `TauCeti.FiniteProjectiveModules.snd_toLayerPoset_obj_spanOver`: the layer of a span.
* `TauCeti.FiniteProjectiveModules.toLayerPoset_obj_map_obj`: compatibility with isomorphisms.

## References

* Daniel Quillen, *Finite generation of the groups `K_i` of rings of algebraic integers*, in
  *Algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 179--198, §1.
* Bruno Kahn, *Around Quillen's theorem A*, <https://arxiv.org/abs/1108.2441>, Proposition 4.2.4,
  Corollary 4.2.6 and §4.3.
-/

public section

noncomputable section

open CategoryTheory Limits Module TauCeti.ExactStructure TauCeti.ExactStructure.QConstruction
open scoped nonZeroDivisors

universe u

namespace TauCeti.FiniteProjectiveModules

variable {R : Type u} [CommRing R] [IsDomain R] [IsPruferDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {P P' : (finiteProjectiveModules R).FullSubcategory}
  {V V' : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']
  (f : P.obj →ₗ[R] V) [IsLocalizedModule R⁰ f] (f' : P'.obj →ₗ[R] V') [IsLocalizedModule R⁰ f']
  {m : ℕ} (hP : rankFunction R P = m + 1) (hP' : rankFunction R P' = m + 1)

/-- Let `P` be a finitely generated projective module of rank `m + 1` over a Prüfer domain `R` with
fraction field `K`, and let `f : P → V` be a localization at the nonzero elements. This is the
functor from the comma category over `P` of the finitely generated projective modules of rank at
most `m` in `Q(P(R))` to the poset of proper layers of `V`. It sends a span `X ↞ M ↣ P` to the
layer of the subspaces spanned by the kernel of `M ↠ X` and by `M`. -/
def toLayerPoset :
    CostructuredArrow (rankFiltration (rankFunction R) m).ι
      (mk (finiteProjectiveModulesExactStructure R) P) ⥤ LayerPoset K V :=
  properLayerFunctor (rankFunction R) hP ⋙
    (admissibleSubobjectOrderIsoSubmodule K f).properInterval.monotone.functor

/-- **The comma category of the rank filtration is the poset of proper layers of `K ⊗ P`**: the
functor `toLayerPoset` is an equivalence of categories. -/
instance isEquivalence_toLayerPoset : (toLayerPoset K f hP).IsEquivalence :=
  have : (admissibleSubobjectOrderIsoSubmodule K f).properInterval.monotone.functor.IsEquivalence :=
    (admissibleSubobjectOrderIsoSubmodule K f).properInterval.equivalence.isEquivalence_functor
  Functor.isEquivalence_trans _ _

/-- The functor `toLayerPoset` sends a Q-morphism to its admissible layer, seen in `V`. -/
theorem coe_toLayerPoset_obj (A : CostructuredArrow (rankFiltration (rankFunction R) m).ι
    (mk (finiteProjectiveModulesExactStructure R) P)) :
    ((toLayerPoset K f hP).obj A : NonemptyInterval (Submodule K V)) =
      (layer (X := A.left.obj.obj) A.hom).map
        (OrderHom.ofClass (admissibleSubobjectOrderIsoSubmodule K f)) :=
  (OrderIso.coe_properInterval_apply _ _).trans
    (congrArg _ (coe_properLayerFunctor_obj (rankFunction R) hP A))

section Span

variable {X M : (finiteProjectiveModules R).FullSubcategory}
  (hX : rankFiltration (rankFunction R) m (mk (finiteProjectiveModulesExactStructure R) X))
  {p : M ⟶ X} (hp : (finiteProjectiveModulesExactStructure R).IsDeflation p)
  {i : M ⟶ P} (hi : (finiteProjectiveModulesExactStructure R).IsInflation i)

/-- The object of the comma category over `P` given by a span `X ↞ M ↣ P`, where `X` has rank at
most `m`. -/
abbrev spanOver : CostructuredArrow (rankFiltration (rankFunction R) m).ι
    (mk (finiteProjectiveModulesExactStructure R) P) :=
  .mk (show (rankFiltration (rankFunction R) m).ι.obj ⟨mk _ X, hX⟩ ⟶ mk _ P from homMk p hp i hi)

/-- The smaller subspace of the layer of a span `X ↞ M ↣ P` is spanned by the kernel of `M ↠ X`. -/
theorem fst_toLayerPoset_obj_spanOver :
    ((toLayerPoset K f hP).obj (spanOver hX hp hi)).val.fst =
      ((LinearMap.ker p.hom.hom).map i.hom.hom).localized' K R⁰ f := by
  obtain ⟨L, k, hkp, h⟩ := (ConflationClass.isDeflation_iff _ p).1 hp
  have h' := (finiteProjectiveModulesExactStructure_conflation_iff R _).1 h
  have hk : LinearMap.range k.hom.hom = LinearMap.ker p.hom.hom := h'.exact.moduleCat_range_eq_ker
  rw [coe_toLayerPoset_obj, ← hk, ← LinearMap.range_comp]
  exact (congrArg (admissibleSubobjectOrderIsoSubmodule K f)
    ((layer_fst _).trans (mapAdmissibleSubobject_homMk_bot h (hi := hi)))).trans
      (admissibleSubobjectOrderIsoSubmodule_mk K f _ _)

/-- The larger subspace of the layer of a span `X ↞ M ↣ P` is spanned by `M`. -/
theorem snd_toLayerPoset_obj_spanOver :
    ((toLayerPoset K f hP).obj (spanOver hX hp hi)).val.snd =
      (LinearMap.range i.hom.hom).localized' K R⁰ f := by
  rw [coe_toLayerPoset_obj]
  exact (congrArg (admissibleSubobjectOrderIsoSubmodule K f)
    ((layer_snd _).trans mapAdmissibleSubobject_homMk_top)).trans
      (admissibleSubobjectOrderIsoSubmodule_mk K f _ _)

end Span

/-! ### Compatibility with isomorphisms -/

section Iso

variable (e : P ≅ P') (g : V ≃ₗ[K] V') (hg : ∀ x, g (f x) = f' (e.hom.hom.hom x))

include hg in
/-- An isomorphism `e : P ≅ P'` acts on admissible subobjects as the induced isomorphism `V ≃ V'`
acts on subspaces. -/
theorem admissibleSubobjectOrderIsoSubmodule_mapAdmissibleSubobject_ofIso
    (S : (finiteProjectiveModulesExactStructure R).AdmissibleSubobject P) :
    admissibleSubobjectOrderIsoSubmodule K f' (mapAdmissibleSubobject (ofIso e).hom S) =
      (admissibleSubobjectOrderIsoSubmodule K f S).map (g : V →ₗ[K] V') := by
  obtain ⟨X, l, hl, rfl⟩ := S.exists_eq_mk
  rw [ofIso_hom, mapAdmissibleSubobject_ofInflation_mk]
  exact admissibleSubobjectOrderIsoSubmodule_mk_comp K f f' hl
    ((finiteProjectiveModulesExactStructure R).isInflation_of_isIso e.hom) hg

include hg in
/-- **The identification of the comma category with layers is equivariant.** Let `e : P ≅ P'` be an
isomorphism and `g : V ≃ V'` the induced isomorphism of vector spaces. Composition with `e` in
`Q(P(R))` corresponds to the action of `g` on layers. -/
theorem toLayerPoset_obj_map_obj (A : CostructuredArrow (rankFiltration (rankFunction R) m).ι
    (mk (finiteProjectiveModulesExactStructure R) P)) :
    (toLayerPoset K f' hP').obj ((CostructuredArrow.map (ofIso e).hom).obj A) =
      LayerPoset.map g ((toLayerPoset K f hP).obj A) := by
  have h := admissibleSubobjectOrderIsoSubmodule_mapAdmissibleSubobject_ofIso K f f' e g hg
  have hl := layer_comp (X := A.left.obj.obj) A.hom (ofIso e).hom
  ext1
  rw [coe_toLayerPoset_obj]
  refine (congrArg _ hl).trans ?_
  ext1
  refine Prod.ext ?_ ?_
  · refine (h _).trans ?_
    rw [LayerPoset.fst_map_apply, coe_toLayerPoset_obj]
    rfl
  · refine (h _).trans ?_
    rw [LayerPoset.snd_map_apply, coe_toLayerPoset_obj]
    rfl

/-- The equivariance `toLayerPoset_obj_map_obj` as an isomorphism of functors. -/
def mapCompToLayerPosetIso :
    CostructuredArrow.map (ofIso e).hom ⋙ toLayerPoset K f' hP' ≅
      toLayerPoset K f hP ⋙ (LayerPoset.map g).monotone.functor :=
  NatIso.ofComponents (fun A ↦ eqToIso (toLayerPoset_obj_map_obj K f f' hP hP' e g hg A))
    fun _ ↦ Subsingleton.elim _ _

end Iso

end TauCeti.FiniteProjectiveModules
