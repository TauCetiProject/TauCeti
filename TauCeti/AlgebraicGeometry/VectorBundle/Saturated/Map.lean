/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic
import Mathlib.CategoryTheory.Abelian.CommSq
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# Saturated subbundles along a monomorphism of vector bundles

Let `f : E ⟶ F` be a morphism of vector bundles on a normal curve, `W` a subspace of the generic
fiber of `E` and `W'` a subspace of the generic fiber of `F` containing the image of `W`. Then `f`
restricts to a morphism `E ∩ W ⟶ F ∩ W'` of saturated subbundles
(`FiniteLocallyFreeSheaf.saturatedSubbundleMap`).

If `W` is the inverse image of `W'`, then `E ∩ W` is the inverse image of `F ∩ W'` in `E`
(`FiniteLocallyFreeSheaf.isPullback_saturatedSubbundleMap`), and so `E ∩ W ⟶ F ∩ W'` is an
isomorphism wherever `f` is one. If `f` is a monomorphism, `W'` is the image of `W`, and `E` and `F`
have the same rank, then the degree of the saturated subbundle grows from `E` to `F`, by at most as
much as the degree of the whole bundle
(`FiniteLocallyFreeSheaf.degree_saturatedSubbundle_le_degree_saturatedSubbundle_map` and
`FiniteLocallyFreeSheaf.degree_saturatedSubbundle_map_add_degree_le`). For a line subbundle this
describes the effect of an elementary modification.

## Main declarations

* `FiniteLocallyFreeSheaf.saturatedSubbundleMap`: the morphism of saturated subbundles.
* `FiniteLocallyFreeSheaf.isPullback_saturatedSubbundleMap`: the saturated subbundle of an inverse
  image is the inverse image of the saturated subbundle.
* `FiniteLocallyFreeSheaf.isIso_stalkFunctor_map_saturatedSubbundleMap`: the morphism of saturated
  subbundles is an isomorphism on the stalks where `f` is one.
* `FiniteLocallyFreeSheaf.degree_saturatedSubbundle_le_degree_saturatedSubbundle_map` and
  `FiniteLocallyFreeSheaf.degree_saturatedSubbundle_map_add_degree_le`: the change of the degree of
  a saturated subbundle along a monomorphism.
* `FiniteLocallyFreeSheaf.degree_saturatedSubbundle_add_degree_saturatedSubbundle_of_commSq`:
  additivity of these degrees in a square whose opposite sides are isomorphisms on stalks.

## References

* M. Maruyama, *Elementary transformations in the theory of algebraic vector bundles*, in
  *Algebraic Geometry (La Rábida, 1981)*, Lecture Notes in Math. 961, Springer, 1982,
  pp. 241–266.
-/

public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] {E F G : FiniteLocallyFreeSheaf X}

variable [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)

/-- **The universal property of a saturated subbundle.** A morphism `g : M ⟶ E` from a sheaf of
modules to a vector bundle on a normal curve factors through the saturated subbundle of `W` exactly
when it takes all sections over nonempty affine opens to sections with generic value in `W`. The
factorization is unique, since the inclusion of the saturated subbundle is a monomorphism. -/
theorem exists_comp_saturatedSubbundleι_hom_eq_iff {M : X.Modules} (g : M ⟶ E.obj)
    {W : Submodule X.functionField ((genericFiber X).obj E).obj} :
    (∃ g' : M ⟶ (E.saturatedSubbundle W hX).obj, g' ≫ (E.saturatedSubbundleι W hX).hom = g) ↔
      ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)] (s : Γ(M, U)),
        sectionsToGenericFiber E U (g.app U s) ∈ W := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g', rfl⟩ U _ s
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact (E.exists_saturatedSubbundleι_app_eq_iff W hX).mp ⟨_, rfl⟩
  · have hg : g ≫ (E.saturatedSubsheaf W).π = 0 :=
      (Scheme.Modules.AffineSubmoduleData.comp_π_eq_zero_iff _ _).mpr fun U s ↦ by
        rcases isEmpty_or_nonempty (U : X.Opens) with hU | hU
        · rw [Subsingleton.elim (g.app U s) 0]
          exact zero_mem _
        · exact mem_submodule_saturatedSubsheaf_iff.mpr (h U s)
    rw [saturatedSubbundleι_hom]
    exact ⟨(E.saturatedSubsheaf W).exact_ι_π.lift g hg, ShortComplex.Exact.lift_f _ _ _⟩

private theorem exists_saturatedSubbundleMap (f : E ⟶ F)
    {W : Submodule X.functionField ((genericFiber X).obj E).obj}
    {W' : Submodule X.functionField ((genericFiber X).obj F).obj}
    (h : W ≤ W'.comap ((genericFiber X).map f).hom.hom) :
    ∃ g : (E.saturatedSubbundle W hX).obj ⟶ (F.saturatedSubbundle W' hX).obj,
      g ≫ (F.saturatedSubbundleι W' hX).hom = (E.saturatedSubbundleι W hX).hom ≫ f.hom :=
  (exists_comp_saturatedSubbundleι_hom_eq_iff hX _).mpr fun U _ s ↦ by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, sectionsToGenericFiber_naturality]
    exact h ((E.exists_saturatedSubbundleι_app_eq_iff W hX).mp ⟨s, rfl⟩)

/-- For a morphism `f : E ⟶ F` of vector bundles on a normal curve taking the subspace `W` of the
generic fiber of `E` into the subspace `W'` of the generic fiber of `F`, the morphism of saturated
subbundles `E ∩ W ⟶ F ∩ W'` given by `f`. -/
def saturatedSubbundleMap (f : E ⟶ F) {W : Submodule X.functionField ((genericFiber X).obj E).obj}
    {W' : Submodule X.functionField ((genericFiber X).obj F).obj}
    (h : W ≤ W'.comap ((genericFiber X).map f).hom.hom) :
    E.saturatedSubbundle W hX ⟶ F.saturatedSubbundle W' hX :=
  ObjectProperty.homMk (exists_saturatedSubbundleMap hX f h).choose

section Map

variable (f : E ⟶ F) {W : Submodule X.functionField ((genericFiber X).obj E).obj}
  {W' : Submodule X.functionField ((genericFiber X).obj F).obj}
  (h : W ≤ W'.comap ((genericFiber X).map f).hom.hom)

/-- The morphism of saturated subbundles is compatible with their inclusions. -/
@[reassoc (attr := simp)]
theorem saturatedSubbundleMap_comp_ι :
    saturatedSubbundleMap hX f h ≫ F.saturatedSubbundleι W' hX = E.saturatedSubbundleι W hX ≫ f :=
  ObjectProperty.hom_ext _ (exists_saturatedSubbundleMap hX f h).choose_spec

/-- The morphism of saturated subbundles is the only one compatible with their inclusions. -/
theorem eq_saturatedSubbundleMap_iff {g : E.saturatedSubbundle W hX ⟶ F.saturatedSubbundle W' hX} :
    g = saturatedSubbundleMap hX f h ↔
      g ≫ F.saturatedSubbundleι W' hX = E.saturatedSubbundleι W hX ≫ f := by
  rw [← saturatedSubbundleMap_comp_ι hX f h]
  refine ⟨fun hg ↦ hg ▸ rfl, fun hg ↦ ObjectProperty.hom_ext _ ?_⟩
  exact (cancel_mono (F.saturatedSubbundleι W' hX).hom).mp (congrArg (·.hom) hg)

/-- The morphisms of saturated subbundles compose. -/
@[reassoc]
theorem saturatedSubbundleMap_comp (g : F ⟶ G)
    {W'' : Submodule X.functionField ((genericFiber X).obj G).obj}
    (h' : W' ≤ W''.comap ((genericFiber X).map g).hom.hom)
    (h'' : W ≤ W''.comap ((genericFiber X).map (f ≫ g)).hom.hom) :
    saturatedSubbundleMap hX f h ≫ saturatedSubbundleMap hX g h' =
      saturatedSubbundleMap hX (f ≫ g) h'' := by
  rw [eq_saturatedSubbundleMap_iff, Category.assoc, saturatedSubbundleMap_comp_ι,
    saturatedSubbundleMap_comp_ι_assoc]

instance [Mono f.hom] : Mono (saturatedSubbundleMap hX f h).hom := by
  have : Mono ((saturatedSubbundleMap hX f h).hom ≫ (F.saturatedSubbundleι W' hX).hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, saturatedSubbundleMap_comp_ι,
      ObjectProperty.FullSubcategory.comp_hom]
    infer_instance
  exact mono_of_mono _ (F.saturatedSubbundleι W' hX).hom

/-- **Saturated subbundles of inverse images.** Along a morphism `f : E ⟶ F` of vector bundles on a
normal curve, the saturated subbundle of `E` given by the inverse image of `W'` is the inverse image
of the saturated subbundle of `F` given by `W'`. -/
theorem isPullback_saturatedSubbundleMap (hW : W = W'.comap ((genericFiber X).map f).hom.hom) :
    IsPullback (saturatedSubbundleMap hX f hW.le).hom (E.saturatedSubbundleι W hX).hom
      (F.saturatedSubbundleι W' hX).hom f.hom := by
  have w := congrArg (·.hom) (saturatedSubbundleMap_comp_ι hX f hW.le)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at w
  have hs (s : PullbackCone (F.saturatedSubbundleι W' hX).hom f.hom) :
      ∃ u, u ≫ (E.saturatedSubbundleι W hX).hom = s.snd :=
    (exists_comp_saturatedSubbundleι_hom_eq_iff hX _).mpr fun U _ t ↦ by
      have ht := (exists_comp_saturatedSubbundleι_hom_eq_iff hX _).mp ⟨_, s.condition⟩ U t
      rwa [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        sectionsToGenericFiber_naturality, ← Submodule.mem_comap, ← hW] at ht
  choose u hu using hs
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w u (fun s ↦ ?_) hu fun s m _ hm ↦ ?_⟩⟩
  · rw [← cancel_mono (F.saturatedSubbundleι W' hX).hom, Category.assoc, w, reassoc_of% hu s,
      s.condition]
  · rw [← cancel_mono (E.saturatedSubbundleι W hX).hom, hm, hu]

/-- On the stalks where `f : E ⟶ F` is an isomorphism, so is the morphism from the saturated
subbundle of an inverse image `f⁻¹ W'` to that of `W'`. -/
theorem isIso_stalkFunctor_map_saturatedSubbundleMap
    (hW : W = W'.comap ((genericFiber X).map f).hom.hom) (x : X)
    [IsIso ((Scheme.Modules.stalkFunctor x).map f.hom)] :
    IsIso ((Scheme.Modules.stalkFunctor x).map (saturatedSubbundleMap hX f hW.le).hom) :=
  have : PreservesFiniteLimits (Scheme.Modules.stalkFunctor x) := by
    unfold Scheme.Modules.stalkFunctor
    infer_instance
  have sq := (isPullback_saturatedSubbundleMap hX f hW).map (Scheme.Modules.stalkFunctor x)
  sq.isIso_fst_of_isIso

section Degree

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- The degree of a saturated subbundle does not decrease along a monomorphism `f : E ⟶ F`. -/
theorem degree_saturatedSubbundle_le_degree_saturatedSubbundle_map [Mono f.hom] :
    degree k (E.saturatedSubbundle W hX) ≤
      degree k (F.saturatedSubbundle (W.map ((genericFiber X).map f).hom.hom) hX) :=
  degree_le_of_mono k hX (saturatedSubbundleMap hX f (Submodule.le_comap_map _ _)) <| by
    rw [rank_saturatedSubbundle, rank_saturatedSubbundle]
    exact (Submodule.equivMapOfInjective _ (genericFiber_map_injective f) W).finrank_eq

/-- **Additivity of degrees of saturated subbundles.** Consider a commutative square of vector
bundles on a normal curve such that, on the stalks at every point, two opposite sides are
isomorphisms. For a subspace `W` of the generic fiber of the last corner, the degrees at opposite
corners of the saturated subbundles given by `W` have the same sum. -/
theorem degree_saturatedSubbundle_add_degree_saturatedSubbundle_of_commSq
    {E₁ E₂ E₃ E₄ : FiniteLocallyFreeSheaf X} {t : E₁ ⟶ E₂} {l : E₁ ⟶ E₃} {r : E₂ ⟶ E₄} {b : E₃ ⟶ E₄}
    (sq : CommSq t l r b)
    (h : ∀ x : X, (IsIso ((Scheme.Modules.stalkFunctor x).map t.hom) ∧
        IsIso ((Scheme.Modules.stalkFunctor x).map b.hom)) ∨
      (IsIso ((Scheme.Modules.stalkFunctor x).map l.hom) ∧
        IsIso ((Scheme.Modules.stalkFunctor x).map r.hom)))
    (W : Submodule X.functionField ((genericFiber X).obj E₄).obj) :
    degree k (E₁.saturatedSubbundle (W.comap ((genericFiber X).map (t ≫ r)).hom.hom) hX) +
        degree k (E₄.saturatedSubbundle W hX) =
      degree k (E₂.saturatedSubbundle (W.comap ((genericFiber X).map r).hom.hom) hX) +
        degree k (E₃.saturatedSubbundle (W.comap ((genericFiber X).map b).hom.hom) hX) := by
  have ht : W.comap ((genericFiber X).map (t ≫ r)).hom.hom =
      (W.comap ((genericFiber X).map r).hom.hom).comap ((genericFiber X).map t).hom.hom := by
    rw [Functor.map_comp]; rfl
  have hl : W.comap ((genericFiber X).map (t ≫ r)).hom.hom =
      (W.comap ((genericFiber X).map b).hom.hom).comap ((genericFiber X).map l).hom.hom := by
    rw [sq.w, Functor.map_comp]; rfl
  have sq' : CommSq (saturatedSubbundleMap hX t ht.le).hom (saturatedSubbundleMap hX l hl.le).hom
      (saturatedSubbundleMap hX r (le_refl (W.comap _))).hom
      (saturatedSubbundleMap hX b (le_refl (W.comap _))).hom := by
    refine ⟨?_⟩
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
      saturatedSubbundleMap_comp hX t ht.le r le_rfl le_rfl,
      saturatedSubbundleMap_comp hX l hl.le b le_rfl (sq.w ▸ le_rfl)]
    simp only [sq.w]
  refine degree_add_degree_eq_of_shortExact_shortComplex k hX sq'
    (Scheme.Modules.shortExact_shortComplex_of_forall_isIso_stalkFunctor_map _ fun x ↦ ?_)
  exact (h x).imp
    (fun ⟨_, _⟩ ↦ ⟨isIso_stalkFunctor_map_saturatedSubbundleMap hX t ht x,
      isIso_stalkFunctor_map_saturatedSubbundleMap hX b rfl x⟩)
    fun ⟨_, _⟩ ↦ ⟨isIso_stalkFunctor_map_saturatedSubbundleMap hX l hl x,
      isIso_stalkFunctor_map_saturatedSubbundleMap hX r rfl x⟩

/-- The quotient `E / (E ∩ W)`, a vector bundle. -/
private def quotientBundle (E : FiniteLocallyFreeSheaf X)
    (W : Submodule X.functionField ((genericFiber X).obj E).obj) : FiniteLocallyFreeSheaf X :=
  ⟨_, E.isFiniteLocallyFree_cokernel_saturatedSubbundleι W hX⟩

/-- The projection `E ⟶ E / (E ∩ W)`. -/
private def quotientBundleπ (E : FiniteLocallyFreeSheaf X)
    (W : Submodule X.functionField ((genericFiber X).obj E).obj) : E ⟶ quotientBundle hX E W :=
  ObjectProperty.homMk (cokernel.π _)

private theorem shortExact_quotientBundle (E : FiniteLocallyFreeSheaf X)
    (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
    (ShortComplex.mk (E.saturatedSubbundleι W hX).hom (quotientBundleπ hX E W).hom
      (cokernel.condition _)).ShortExact where
  exact := ShortComplex.exact_cokernel _
  epi_g := inferInstanceAs (Epi (cokernel.π _))

/-- Along a monomorphism `f : E ⟶ F` of vector bundles of the same rank, the degree of a saturated
subbundle increases by at most `deg F - deg E`. -/
theorem degree_saturatedSubbundle_map_add_degree_le [Mono f.hom]
    (hr : E.rank (genericPoint X) = F.rank (genericPoint X)) :
    degree k (F.saturatedSubbundle (W.map ((genericFiber X).map f).hom.hom) hX) + degree k E ≤
      degree k (E.saturatedSubbundle W hX) + degree k F := by
  have hf := genericFiber_map_injective f
  let W' := W.map ((genericFiber X).map f).hom.hom
  have hW : W = W'.comap ((genericFiber X).map f).hom.hom :=
    (Submodule.comap_map_eq_of_injective hf W).symm
  -- The quotient of `E` embeds in that of `F`.
  have sq := (isPullback_saturatedSubbundleMap hX f hW).flip
  let q : quotientBundle hX E W ⟶ quotientBundle hX F W' :=
    ObjectProperty.homMk (cokernel.map _ _ _ _ sq.w.symm)
  have : Mono q.hom := Abelian.mono_cokernel_map_of_isPullback sq
  have hle := degree_le_of_mono k hX q <| by
    have h₁ := rank_apply_of_shortExact (shortExact_quotientBundle hX E W) (genericPoint X)
    have h₂ := rank_apply_of_shortExact (shortExact_quotientBundle hX F W') (genericPoint X)
    have h₃ : Module.finrank X.functionField W = Module.finrank X.functionField W' :=
      (Submodule.equivMapOfInjective _ hf W).finrank_eq
    rw [rank_saturatedSubbundle] at h₁ h₂
    omega
  have h₁ := degree_add_of_shortExact k hX (shortExact_quotientBundle hX E W)
  have h₂ := degree_add_of_shortExact k hX (shortExact_quotientBundle hX F W')
  linarith

end Degree

end Map

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
