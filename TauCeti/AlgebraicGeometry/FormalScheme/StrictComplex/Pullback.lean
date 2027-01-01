/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.StrictComplex.GrothendieckGroup
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.HomologyAnnihilator
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor

/-!
# Inverse images of strict complexes with formal support

Let `f : X ⟶ Y` be a morphism of formal schemes and `V(𝒥)` a closed formal subscheme of `Y`. The
termwise inverse image `f^* E` of a strict complex `E` on `Y` with support in `V(𝒥)` is a strict
complex on `X` with support in the inverse image `f⁻¹ V(𝒥) = V(𝒥 · 𝒪_X)`
(`TauCeti.FormalScheme.IdealSheafData.strictComplexes_extension_pullback`). Neither flatness of `f`
nor a finiteness condition on `𝒥` is needed.

The homology of `f^* E` is not the inverse image of the homology of `E`. The statement rests on the
following: if `𝒥` kills the homology of a complex `E` of finite locally free modules concentrated in
the degrees `[a, b]`, and `b < a + n`, then `(𝒥 · 𝒪_X) ^ n` kills the homology of `f^* E`
(`TauCeti.FormalScheme.IdealSheafData.extension_pow_le_annihilator_homology_pullback`).

Inverse image also preserves the short exact sequences of strict complexes and the
quasi-isomorphisms between them, so it induces a homomorphism of the Gillet–Soulé groups
`f^* : K₀^Z(Y) →+ K₀^{Z'}(X)` for every closed formal subscheme `Z'` of `X` containing `f⁻¹ Z`
(`TauCeti.FormalScheme.IdealSheafData.strictK0Pullback`). Allowing `Z'` to be larger than `f⁻¹ Z`
lets the functoriality be stated without identifying the closed formal subschemes
`(f ∘ g)⁻¹ Z` and `g⁻¹ (f⁻¹ Z)`: inverse image along the identity is the enlargement of supports
(`strictK0Pullback_id`), and inverse images compose (`strictK0Pullback_comp`).

## Main results

* `strictComplexes_extension_pullback`: inverse images of strict complexes with formal support.
* `preservesRelations_pullback`: inverse image respects the relations of the groups `K₀^Z`.
* `strictK0Pullback`: the induced homomorphism, with `strictK0Pullback_of`, `strictK0Pullback_id`,
  `strictK0Pullback_comp`, and its compatibility with the enlargement of supports.

## References

* H. Gillet and C. Soulé, *Intersection theory using Adams operations*, Invent. Math. 90 (1987),
  243–277, Section 1.
* W. Zhang, *Weil representation and arithmetic fundamental lemma*, Ann. of Math. 193 (2021),
  863–978, Appendix B.1.
-/

public section

open CategoryTheory Limits HomologicalComplex TopologicalSpace Opposite

universe w w' w'' u

namespace TauCeti.FormalScheme.IdealSheafData

open SheafOfModules.Submodule

variable {X Y Z : FormalScheme.{u}} {𝒥 𝒥' : Y.IdealSheafData} {𝒦 𝒦' : X.IdealSheafData}
  {ℒ : Z.IdealSheafData}

/-- Let `E` be a complex of finite locally free modules on `Y`, concentrated in the degrees
`[a, b]`, whose homology is killed by the ideal sheaf `𝒥`. If `b < a + n`, then the `n`-th power of
the extension of `𝒥` along `f : X ⟶ Y` kills the homology of the inverse image `f^* E`. -/
theorem extension_pow_le_annihilator_homology_pullback (f : X ⟶ Y)
    {E : CochainComplex Y.Modules ℤ}
    (hE : ∀ i, SheafOfModules.isFiniteLocallyFree Y.ringCatSheaf (E.X i))
    {a b : ℤ} [E.IsStrictlyGE a] [E.IsStrictlyLE b] {n : ℕ} (hn : b < a + n)
    (h : ∀ i, 𝒥 ≤ SheafOfModules.annihilator (R := Y.sheaf) (E.homology i)) (i : ℤ) :
    𝒥.extension f ^ n ≤ SheafOfModules.annihilator (R := X.sheaf)
      ((((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj E).homology i) := by
  rw [← extension_pow, extension_le_iff]
  exact fun U s hs ↦ TauCeti.SheafOfModules.app_mem_annihilator_homology_pullback
    (𝒪X := Y.sheaf) (𝒪Y := X.sheaf) (toRingCatSheafHom f) (fun i x ↦
      have := SheafOfModules.free_stalk_of_isFiniteLocallyFree (R := Y.sheaf) (hE i)
        (f.hom.base x)
      inferInstance) hn h hs i

/-- **Inverse images of strict complexes.** The termwise inverse image along `f : X ⟶ Y` of a strict
complex with support in the closed formal subscheme `V(𝒥)` of `Y` is a strict complex with support
in its inverse image `V(𝒥 · 𝒪_X)`. No flatness of `f` is needed. -/
theorem strictComplexes_extension_pullback {E : CochainComplex Y.Modules ℤ}
    (hE : 𝒥.strictComplexes E) (f : X ⟶ Y) :
    (𝒥.extension f).strictComplexes
      (((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj E) := by
  obtain ⟨hb, hfree, hH⟩ := strictComplexes_iff.mp hE
  refine strictComplexes_iff.mpr ⟨(Modules.pullback f).bounded_mapHomologicalComplex hb,
    fun i ↦ Modules.isFiniteLocallyFree_pullback f (hfree i),
    fun i ↦ formallySupported_iff.mpr fun x ↦ ?_⟩
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ E).mp hb
  -- one product `ofOpen U * 𝒥 ^ n` kills all the homology of `E`
  obtain ⟨U, hxU, n, hn⟩ := exists_forall_ofOpen_mul_pow_le_annihilator (t := Finset.Icc a b)
    (fun j _ ↦ hH j) (f.hom.base x)
  have hn' (j : ℤ) : ofOpen Y.sheaf U * 𝒥 ^ n ≤
      SheafOfModules.annihilator (R := Y.sheaf) (E.homology j) := by
    by_cases hj : j ∈ Finset.Icc a b
    · exact hn j hj
    · exact le_top.trans_eq ((SheafOfModules.annihilator_eq_top_iff (R := Y.sheaf)).mpr
        (ShortComplex.isZero_homology_of_isZero_X₂ _ (E.isZero_X_of_notMem_Icc a b hj))).symm
  refine ⟨(Opens.map f.hom.base).obj U, hxU, n * ((b - a).toNat + 1), ?_⟩
  refine le_trans (le_of_eq ?_) (extension_pow_le_annihilator_homology_pullback f hfree
    (a := a) (b := b) (n := (b - a).toNat + 1) (by lia) hn' i)
  have hU : IsIdempotentElem (ofOpen X.sheaf ((Opens.map f.hom.base).obj U)) :=
    (ofOpen_mul_ofOpen (R := X.sheaf) _ _).trans (by rw [inf_idem])
  rw [extension_mul, extension_ofOpen, extension_pow, mul_pow, ← pow_mul, hU.pow_succ_eq]

/-- Inverse image along `f : X ⟶ Y` respects the relations of the groups `K₀^Z`, for closed formal
subschemes `V(𝒥)` of `Y` and `V(𝒦)` of `X` with `f⁻¹ V(𝒥) ⊆ V(𝒦)`: it preserves strict complexes
with these supports, short exact sequences of them, and quasi-isomorphisms between them. -/
theorem preservesRelations_pullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    QuasiIsoK0.PreservesRelations 𝒥.strictComplexes 𝒦.strictComplexes
      ((Modules.pullback f).mapHomologicalComplex (.up ℤ)) where
  prop_obj _ hE := strictComplexes_anti h _ (strictComplexes_extension_pullback hE f)
  shortExact S hS _ _ h₃ := shortExact_of_degreewise_shortExact _ fun i ↦
    Modules.shortExact_map_pullback_of_isFiniteLocallyFree_X₃ f
      ((shortExact_iff_degreewise_shortExact S).mp hS i) ((strictComplexes_iff.mp h₃).2.1 i)
  quasiIso E F u hE hF hu := by
    -- the mapping cone of `u` is strict with empty support, hence so is its inverse image
    rw [CochainComplex.quasiIso_iff_acyclic_mappingCone] at hu ⊢
    obtain ⟨hb, hfree, -⟩ := strictComplexes_iff.mp (𝒥.strictComplexes.prop_mappingCone u hE hF)
    have hu' := strictComplexes_extension_pullback
      (strictComplexes_top_iff.mpr ⟨hb, hfree, hu⟩) f
    rw [extension_top, strictComplexes_top_iff] at hu'
    exact fun i ↦ (hu'.2.2 i).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso u _)

/-! ### Inverse images on `K₀` with supports -/

variable [EssentiallySmall.{w} 𝒥.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w} 𝒥'.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒦.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w'} 𝒦'.strictComplexes.FullSubcategory]
  [EssentiallySmall.{w''} ℒ.strictComplexes.FullSubcategory]

/-- **Inverse image on `K₀` with supports**: the homomorphism `f^* : K₀^Z(Y) →+ K₀^{Z'}(X)`,
`[E] ↦ [f^* E]`, along a morphism `f : X ⟶ Y` of formal schemes, for closed formal subschemes
`Z = V(𝒥)` of `Y` and `Z' = V(𝒦)` of `X` with `f⁻¹ Z ⊆ Z'`, that is, `𝒦 ≤ 𝒥 · 𝒪_X`. For
`𝒦 = 𝒥.extension f` it takes values in `K₀^{f⁻¹ Z}(X)`. -/
noncomputable def strictK0Pullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    StrictK0 𝒥 →+ StrictK0 𝒦 :=
  QuasiIsoK0.map (preservesRelations_pullback f h)

/-- Inverse image on `K₀` with supports is the homomorphism induced by the termwise inverse image of
strict complexes. -/
theorem strictK0Pullback_def (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) :
    strictK0Pullback f h = QuasiIsoK0.map (preservesRelations_pullback f h) :=
  (rfl)

/-- The inverse image of the class of `E` is the class of the termwise inverse image of `E`. -/
@[simp]
theorem strictK0Pullback_of (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (E : 𝒥.strictComplexes.FullSubcategory) :
    strictK0Pullback f h (.of E) =
      .of ⟨((Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj E.obj,
        (preservesRelations_pullback f h).prop_obj E.property⟩ :=
  QuasiIsoK0.map_of _ E

/-- Inverse image along the identity is the enlargement of supports. -/
@[simp]
theorem strictK0Pullback_id (h : 𝒥' ≤ 𝒥.extension (𝟙 Y)) :
    strictK0Pullback (𝟙 Y) h = strictK0Enlarge (h.trans_eq 𝒥.extension_id) :=
  QuasiIsoK0.hom_ext fun E ↦ by
    rw [strictK0Pullback_of, strictK0Enlarge_of]
    exact QuasiIsoK0.of_congr ((NatIso.mapHomologicalComplex (Modules.pullbackId Y) _ ≪≫
      Functor.mapHomologicalComplexIdIso _ _).app E.obj) _ _

/-- Inverse images compose: `g^* ∘ f^* = (f ∘ g)^*` on `K₀` with supports. -/
@[simp]
theorem strictK0Pullback_comp (g : Z ⟶ X) (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (h' : ℒ ≤ 𝒦.extension g) :
    (strictK0Pullback g h').comp (strictK0Pullback f h) =
      strictK0Pullback (g ≫ f)
        (h'.trans ((extension_mono h g).trans_eq (𝒥.extension_comp g f).symm)) :=
  QuasiIsoK0.hom_ext fun E ↦ by
    rw [AddMonoidHom.comp_apply, strictK0Pullback_of, strictK0Pullback_of, strictK0Pullback_of]
    exact QuasiIsoK0.of_congr
      ((NatIso.mapHomologicalComplex (Modules.pullbackComp g f) _).app E.obj) _ _

@[simp]
theorem strictK0Pullback_strictK0Pullback (g : Z ⟶ X) (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f)
    (h' : ℒ ≤ 𝒦.extension g) (x : StrictK0 𝒥) :
    strictK0Pullback g h' (strictK0Pullback f h x) =
      strictK0Pullback (g ≫ f)
        (h'.trans ((extension_mono h g).trans_eq (𝒥.extension_comp g f).symm)) x :=
  DFunLike.congr_fun (strictK0Pullback_comp g f h h') x

/-- Enlarging the supports after an inverse image. -/
@[simp]
theorem strictK0Enlarge_comp_strictK0Pullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) (h' : 𝒦' ≤ 𝒦) :
    (strictK0Enlarge h').comp (strictK0Pullback f h) = strictK0Pullback f (h'.trans h) :=
  QuasiIsoK0.hom_ext fun E ↦ by simp

@[simp]
theorem strictK0Enlarge_strictK0Pullback (f : X ⟶ Y) (h : 𝒦 ≤ 𝒥.extension f) (h' : 𝒦' ≤ 𝒦)
    (x : StrictK0 𝒥) :
    strictK0Enlarge h' (strictK0Pullback f h x) = strictK0Pullback f (h'.trans h) x :=
  DFunLike.congr_fun (strictK0Enlarge_comp_strictK0Pullback f h h') x

/-- Enlarging the supports before an inverse image. -/
@[simp]
theorem strictK0Pullback_comp_strictK0Enlarge (f : X ⟶ Y) (h : 𝒥' ≤ 𝒥)
    (h' : 𝒦 ≤ 𝒥'.extension f) :
    (strictK0Pullback f h').comp (strictK0Enlarge h) =
      strictK0Pullback f (h'.trans (extension_mono h f)) :=
  QuasiIsoK0.hom_ext fun E ↦ by simp

@[simp]
theorem strictK0Pullback_strictK0Enlarge (f : X ⟶ Y) (h : 𝒥' ≤ 𝒥) (h' : 𝒦 ≤ 𝒥'.extension f)
    (x : StrictK0 𝒥) :
    strictK0Pullback f h' (strictK0Enlarge h x) =
      strictK0Pullback f (h'.trans (extension_mono h f)) x :=
  DFunLike.congr_fun (strictK0Pullback_comp_strictK0Enlarge f h h') x

end TauCeti.FormalScheme.IdealSheafData
