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
* `TauCeti.FiniteProjectiveModules.spanOfLayer f hP I`: the object of the comma category given by a
  layer.

## Main results

* `TauCeti.FiniteProjectiveModules.isEquivalence_toLayerPoset`: the functor is an equivalence of
  categories.
* `TauCeti.FiniteProjectiveModules.fst_toLayerPoset_obj_spanOver` and
  `TauCeti.FiniteProjectiveModules.snd_toLayerPoset_obj_spanOver`: the layer of a span.
* `TauCeti.FiniteProjectiveModules.toLayerPoset_obj_spanOfLayer`: a layer `(W₀, W₁)` is the layer
  of the span `(W₁ ∩ P) / (W₀ ∩ P) ↞ W₁ ∩ P ↣ P`.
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
  .mk (Y := (⟨mk _ X, hX⟩ : (rankFiltration (rankFunction R) m).FullSubcategory))
    (homMk p hp i hi)

/-- The layer of the Q-morphism of a span `X ↞ M ↣ P`, seen in `V`. -/
private theorem map_layer_homMk :
    ((layer (homMk p hp i hi)).map
        (OrderHom.ofClass (admissibleSubobjectOrderIsoSubmodule K f))).toProd =
      (((LinearMap.ker p.hom.hom).map i.hom.hom).localized' K R⁰ f,
        (LinearMap.range i.hom.hom).localized' K R⁰ f) := by
  obtain ⟨L, k, hkp, h⟩ := (ConflationClass.isDeflation_iff _ p).1 hp
  have h' := (finiteProjectiveModulesExactStructure_conflation_iff R _).1 h
  have hk : LinearMap.range k.hom.hom = LinearMap.ker p.hom.hom := h'.exact.moduleCat_range_eq_ker
  ext1 <;> simp [mapAdmissibleSubobject_homMk_bot h, ← hk, LinearMap.range_comp]

/-- The smaller subspace of the layer of a span `X ↞ M ↣ P` is spanned by the kernel of `M ↠ X`. -/
theorem fst_toLayerPoset_obj_spanOver :
    ((toLayerPoset K f hP).obj (spanOver hX hp hi)).val.fst =
      ((LinearMap.ker p.hom.hom).map i.hom.hom).localized' K R⁰ f := by
  rw [coe_toLayerPoset_obj]
  exact congrArg Prod.fst (map_layer_homMk K f hp hi)

/-- The larger subspace of the layer of a span `X ↞ M ↣ P` is spanned by `M`. -/
theorem snd_toLayerPoset_obj_spanOver :
    ((toLayerPoset K f hP).obj (spanOver hX hp hi)).val.snd =
      (LinearMap.range i.hom.hom).localized' K R⁰ f := by
  rw [coe_toLayerPoset_obj]
  exact congrArg Prod.snd (map_layer_homMk K f hp hi)

end Span

/-! ### The inverse -/

section Inverse

/-- The intersection `W ∩ P` of a subspace `W` of `V = K ⊗ P` with `P` has projective quotient. -/
theorem projective_quotient_comap (W : Submodule K V) :
    Module.Projective R (P.obj ⧸ (W.restrictScalars R).comap f) :=
  Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors.2
    (Submodule.isClosed_saturation_comap K R⁰ f W)

variable {K} (I : LayerPoset K V)

/-- The quotient `(W₁ ∩ P) / (W₀ ∩ P)` of a layer `(W₀, W₁)` of `V = K ⊗ P`, as a finitely generated
projective module. -/
abbrev layerQuotient : (finiteProjectiveModules R).FullSubcategory :=
  ⟨.of R ((I.val.snd.restrictScalars R).comap f ⧸
      ((I.val.fst.restrictScalars R).comap f).submoduleOf ((I.val.snd.restrictScalars R).comap f)),
    by
      have : Module.Finite R ((I.val.snd.restrictScalars R).comap f) :=
        (finiteProjectiveModules_iff.1
          (ofSubmodule _ (projective_quotient_comap K f I.val.snd)).property).1
      refine finiteProjectiveModules_iff.2 ⟨inferInstanceAs (Module.Finite R (_ ⧸ _)), ?_⟩
      exact Submodule.projective_quotient_iff_isClosed_saturation_nonZeroDivisors.2
        (Submodule.isClosed_saturation_iff.2 fun r hr x ↦ Submodule.isClosed_saturation_iff.1
          (Submodule.isClosed_saturation_comap K R⁰ f I.val.fst) r hr x)⟩

/-- The projection of `W₁ ∩ P` onto the quotient `(W₁ ∩ P) / (W₀ ∩ P)` of a layer `(W₀, W₁)`. -/
abbrev layerProjection :
    ofSubmodule _ (projective_quotient_comap K f I.val.snd) ⟶ layerQuotient f I :=
  ObjectProperty.homMk (ModuleCat.ofHom (Submodule.mkQ _))

/-- The projection of `W₁ ∩ P` onto `(W₁ ∩ P) / (W₀ ∩ P)` is a deflation. -/
theorem isDeflation_layerProjection :
    (finiteProjectiveModulesExactStructure R).IsDeflation (layerProjection f I) :=
  (finiteProjectiveModulesExactStructure_isDeflation_iff R _).2 (Submodule.mkQ_surjective _)

/-- The layer of the span `(W₁ ∩ P) / (W₀ ∩ P) ↞ W₁ ∩ P ↣ P`, seen in `V`, is `(W₀, W₁)`. -/
private theorem map_layer_layerProjection :
    (layer (homMk (layerProjection f I) (isDeflation_layerProjection f I) _
      (isInflation_ofSubmoduleι _ (projective_quotient_comap K f I.val.snd)))).map
        (OrderHom.ofClass (admissibleSubobjectOrderIsoSubmodule K f)) = I.val := by
  have h : (I.val.fst.restrictScalars R).comap f ≤ (I.val.snd.restrictScalars R).comap f :=
    Submodule.comap_mono I.val.fst_le_snd
  have hker : LinearMap.ker (layerProjection f I).hom.hom =
      ((I.val.fst.restrictScalars R).comap f).submoduleOf _ := Submodule.ker_mkQ _
  ext1
  rw [map_layer_homMk, hker]
  refine Prod.ext ?_ ?_
  · exact (congrArg _ ((Submodule.map_comap_subtype _ _).trans (inf_eq_right.2 h))).trans
      ((Submodule.localized'gi K R⁰ f).l_u_eq _)
  · exact (congrArg _ (Submodule.range_subtype _)).trans
      ((Submodule.localized'gi K R⁰ f).l_u_eq _)

include hP in
/-- If `P` has rank `m + 1`, the quotient `(W₁ ∩ P) / (W₀ ∩ P)` of a layer `(W₀, W₁) ≠ (0, V)` has
rank at most `m`. -/
theorem rankFiltration_layerQuotient : rankFiltration (rankFunction R) m
    (mk (finiteProjectiveModulesExactStructure R) (layerQuotient f I)) := by
  refine rankFiltration_iff.2 (Nat.lt_succ_iff.1 (((layer_ne_top_iff (rankFunction R)
    (homMk (layerProjection f I) (isDeflation_layerProjection f I) _ (isInflation_ofSubmoduleι _
      (projective_quotient_comap K f I.val.snd)))).1 fun h ↦ I.property ?_).trans_eq hP))
  rw [← map_layer_layerProjection f I, h]
  ext1
  simp [Prod.ext_iff]

/-- The object `(W₁ ∩ P) / (W₀ ∩ P) ↞ W₁ ∩ P ↣ P` of the comma category over `P` given by a layer
`(W₀, W₁)` of `V = K ⊗ P`. -/
abbrev spanOfLayer : CostructuredArrow (rankFiltration (rankFunction R) m).ι
    (mk (finiteProjectiveModulesExactStructure R) P) :=
  spanOver (rankFiltration_layerQuotient f hP I) (isDeflation_layerProjection f I)
    (isInflation_ofSubmoduleι _ (projective_quotient_comap K f I.val.snd))

/-- **The inverse of `toLayerPoset` is `W ↦ W ∩ P`**: the layer of the span
`(W₁ ∩ P) / (W₀ ∩ P) ↞ W₁ ∩ P ↣ P` is `(W₀, W₁)`. -/
@[simp]
theorem toLayerPoset_obj_spanOfLayer :
    (toLayerPoset K f hP).obj (spanOfLayer f hP I) = I :=
  Subtype.ext ((coe_toLayerPoset_obj K f hP _).trans (map_layer_layerProjection f I))

end Inverse

/-! ### Compatibility with isomorphisms -/

/-- An inflation `i : P ↣ P'` acts on admissible subobjects as the induced linear map `V → V'` acts
on subspaces. -/
theorem admissibleSubobjectOrderIsoSubmodule_mapAdmissibleSubobject_ofInflation
    {i : P ⟶ P'} (hi : (finiteProjectiveModulesExactStructure R).IsInflation i)
    {g : V →ₗ[K] V'} (hg : ∀ x, g (f x) = f' (i.hom.hom x))
    (S : (finiteProjectiveModulesExactStructure R).AdmissibleSubobject P) :
    admissibleSubobjectOrderIsoSubmodule K f' (mapAdmissibleSubobject (ofInflation i hi) S) =
      (admissibleSubobjectOrderIsoSubmodule K f S).map g := by
  obtain ⟨X, l, hl, rfl⟩ := S.exists_eq_mk
  rw [mapAdmissibleSubobject_ofInflation_mk]
  exact admissibleSubobjectOrderIsoSubmodule_mk_comp K f f' hl hi hg

section Iso

variable (e : P ≅ P') (g : V ≃ₗ[K] V') (hg : ∀ x, g (f x) = f' (e.hom.hom.hom x))

include hg in
/-- **The identification of the comma category with layers is equivariant.** Let `e : P ≅ P'` be an
isomorphism and `g : V ≃ V'` the induced isomorphism of vector spaces. Composition with `e` in
`Q(P(R))` corresponds to the action of `g` on layers. -/
theorem toLayerPoset_obj_map_obj (A : CostructuredArrow (rankFiltration (rankFunction R) m).ι
    (mk (finiteProjectiveModulesExactStructure R) P)) :
    (toLayerPoset K f' hP').obj ((CostructuredArrow.map (ofIso e).hom).obj A) =
      LayerPoset.map g ((toLayerPoset K f hP).obj A) := by
  have h := admissibleSubobjectOrderIsoSubmodule_mapAdmissibleSubobject_ofInflation K f f'
    (isInflation_of_isIso _ e.hom) (g := g) hg
  have hl : layer (X := A.left.obj.obj) ((CostructuredArrow.map (ofIso e).hom).obj A).hom =
      (layer (X := A.left.obj.obj) A.hom).map
        (mapAdmissibleSubobject (ofInflation e.hom (isInflation_of_isIso _ e.hom))) :=
    (layer_comp (X := A.left.obj.obj) A.hom (ofIso e).hom).trans (by rw [ofIso_hom])
  ext1
  rw [coe_toLayerPoset_obj, hl]
  ext1
  ext1 <;> simp [coe_toLayerPoset_obj, h]

/-- The equivariance `toLayerPoset_obj_map_obj` as an isomorphism of functors. -/
def mapCompToLayerPosetIso :
    CostructuredArrow.map (ofIso e).hom ⋙ toLayerPoset K f' hP' ≅
      toLayerPoset K f hP ⋙ (LayerPoset.map g).monotone.functor :=
  NatIso.ofComponents (fun A ↦ eqToIso (toLayerPoset_obj_map_obj K f f' hP hP' e g hg A))
    fun _ ↦ Subsingleton.elim _ _

end Iso

end TauCeti.FiniteProjectiveModules
