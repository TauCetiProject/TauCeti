/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
public import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Extension of finitely presented modules

On a quasi-compact quasi-separated scheme, a quasi-coherent module that is finitely presented on
a quasi-compact open receives a morphism from a finitely presented module that is an isomorphism
there. Consequently, along a quasi-compact open immersion `j : U ⟶ X` into a quasi-compact
quasi-separated scheme, a morphism `F ⟶ j^* H` from a finitely presented `𝒪_U`-module to the
restriction of a quasi-coherent `𝒪_X`-module is the restriction of a morphism `G ⟶ H` from a
finitely presented `𝒪_X`-module, two such morphisms out of the same `F` are restrictions of two
morphisms out of the same `G`, and every finitely presented `𝒪_U`-module is the restriction of a
finitely presented `𝒪_X`-module.

The construction covers `X` by finitely many affine opens and enlarges the open of finite
presentation one affine `W` at a time. On `W` it applies the affine approximation
`Scheme.Modules.exists_isFinitePresentation_isIso_restrict`, and it extends the result along
`W ⟶ X` by `Scheme.Modules.exists_isQuasicoherent_restrictFunctor_map_eq`, which changes nothing
over the region already treated.

For an affine morphism `f : X ⟶ Y` to a quasi-compact quasi-separated scheme, every quasi-coherent
`𝒪_X`-module `E` of finite type is a quotient of the pullback of a finitely presented `𝒪_Y`-module
(`Scheme.Modules.exists_isFinitePresentation_epi_pullback`). Over an affine open of `Y`, finitely
many sections generating `E` are a morphism from a free module to `f_* E`, which extends to a
morphism from a finitely presented `𝒪_Y`-module as above; the direct sum of these over a finite
affine open cover works.

## References

* The Stacks Project, Lemmas 28.23.4 (Tag 01PI) and 28.23.5 (Tag 0G41).
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

-- This is the affine enlargement step in the finite-cover construction below.
private theorem exists_finitePresentation_restrict_sup [QuasiSeparatedSpace X]
    {N : X.Modules} [N.IsQuasicoherent] (V : X.Opens) (hV : IsCompact (V : Set X))
    [(N.restrict V.ι).IsFinitePresentation] (U : X.affineOpens) :
    ∃ (N' : X.Modules) (_ : N'.IsQuasicoherent) (i : N' ⟶ N),
      IsIso ((restrictFunctor V.ι).map i) ∧ (N'.restrict (V ⊔ U.val).ι).IsFinitePresentation := by
  have : IsAffine U.val.toScheme := U.property
  have : QuasiCompact U.val.ι := inferInstance
  let W := U.val.ι ⁻¹ᵁ V
  let f := U.val.ι.resLE V W le_rfl
  have : IsOpenImmersion f := by dsimp [f, Scheme.Hom.resLE]; infer_instance
  have : ((N.restrict V.ι).restrict f).IsFinitePresentation := inferInstance
  have : ((N.restrict U.val.ι).restrict W.ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation W.toScheme.ringCatSheaf).prop_of_iso
      (((restrictFunctorComp f V.ι).app N).symm ≪≫
        (restrictFunctorCongr (U.val.ι.resLE_comp_ι le_rfl)).app N ≪≫
        (restrictFunctorComp W.ι U.val.ι).app N) this
  obtain ⟨Q, _, q, hq⟩ :=
    exists_isFinitePresentation_isIso_restrict (N := N.restrict U.val.ι) W
      (U.val.ι.isCompact_preimage hV)
  have : Q.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation Q
  obtain ⟨N', _, i, e, -, hkeep⟩ := exists_isQuasicoherent_restrictFunctor_map_eq U.val.ι q
  have hi : IsIso ((restrictFunctor V.ι).map i) := hkeep V hq
  have : (N'.restrict V.ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
      (asIso ((restrictFunctor V.ι).map i)).symm inferInstance
  have : (N'.restrict U.val.ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso e.symm
      inferInstance
  refine ⟨N', inferInstance, i, hi, ?_⟩
  rw [sup_eq_iSup V U.val]
  exact isFinitePresentation_restrict_iSup N' (fun b : Bool ↦ cond b V U.val)
    (by intro b; cases b <;> assumption)

/-- On a quasi-compact quasi-separated scheme, a quasi-coherent module `N` that is finitely
presented on a quasi-compact open `V` receives a morphism from a finitely presented module that
is an isomorphism over `V`. No finiteness condition is imposed on `N` away from `V`. -/
theorem exists_isFinitePresentation_isIso_restrict_of_quasiSeparatedSpace
    [CompactSpace X] [QuasiSeparatedSpace X] {N : X.Modules} [N.IsQuasicoherent]
    (V : X.Opens) (hV : IsCompact (V : Set X)) [(N.restrict V.ι).IsFinitePresentation] :
    ∃ (N' : X.Modules) (_ : N'.IsFinitePresentation) (i : N' ⟶ N),
      IsIso ((restrictFunctor V.ι).map i) := by
  classical
  -- The invariant retains finite presentation on `V` and the affine opens already visited.
  have aux (s : Finset X.affineOpens) :
      ∃ (N' : X.Modules) (_ : N'.IsQuasicoherent) (i : N' ⟶ N),
        IsIso ((restrictFunctor V.ι).map i) ∧
          (N'.restrict (V ⊔ ⨆ U ∈ s, U.val).ι).IsFinitePresentation := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨N, inferInstance, 𝟙 N, ?_, ?_⟩
      · rw [CategoryTheory.Functor.map_id]
        infer_instance
      · have h : V ⊔ ⨆ U ∈ (∅ : Finset X.affineOpens), U.val = V := by simp
        rw [h]
        infer_instance
    | insert U s _ ih =>
      obtain ⟨M, _, i, hi, hM⟩ := ih
      let W := V ⊔ ⨆ U ∈ s, U.val
      have hW : IsCompact (W : Set X) :=
        hV.union (by simpa using s.finite_toSet.isCompact_biUnion (fun U _ ↦ U.property.isCompact))
      have : (M.restrict W.ι).IsFinitePresentation := hM
      obtain ⟨M', _, a, ha, hM'⟩ := exists_finitePresentation_restrict_sup (N := M) W hW U
      have : IsIso ((restrictFunctor V.ι).map a) :=
        isIso_restrictFunctor_map_of_le a (W := W) le_sup_left
      refine ⟨M', inferInstance, a ≫ i, ?_, ?_⟩
      · rw [CategoryTheory.Functor.map_comp]
        infer_instance
      · rw [Finset.iSup_insert, ← sup_assoc, sup_right_comm]
        exact hM'
  have hX : IsCompact ((⊤ : X.Opens) : Set X) := isCompact_univ
  obtain ⟨s, hs, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hX
  obtain ⟨N', _, i, hi, hN'⟩ := aux hs.toFinset
  have htop : V ⊔ ⨆ U ∈ hs.toFinset, U.val = ⊤ := by simpa using congrArg (V ⊔ ·) hcover.symm
  rw [htop] at hN'
  have : ((N'.restrict (⊤ : X.Opens).ι).restrict X.topIso.inv).IsFinitePresentation :=
    inferInstance
  have : N'.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      ((restrictFunctorInvCompHomIso X.topIso.symm).app N') this
  exact ⟨N', this, i, hi⟩

/-- **Extension of morphisms from finitely presented modules.** Let `j : U ⟶ X` be a
quasi-compact open immersion into a quasi-compact quasi-separated scheme, `H` a quasi-coherent
`𝒪_X`-module and `φ : F ⟶ j^* H` a morphism from a finitely presented `𝒪_U`-module. Then `φ` is
the restriction of a morphism `ψ : G ⟶ H` from a finitely presented `𝒪_X`-module: there is an
isomorphism `j^* G ≅ F` carrying `j^* ψ` to `φ`. -/
theorem exists_isFinitePresentation_restrictFunctor_map_eq [CompactSpace X]
    [QuasiSeparatedSpace X] {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {H : X.Modules} [H.IsQuasicoherent] {F : U.Modules} [F.IsFinitePresentation]
    (φ : F ⟶ H.restrict j) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ : G ⟶ H) (e : G.restrict j ≅ F),
      (restrictFunctor j).map ψ = e.hom ≫ φ := by
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  obtain ⟨P, _, p, e, he, -⟩ := exists_isQuasicoherent_restrictFunctor_map_eq j φ
  have : (P.restrict j).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation U.ringCatSheaf).prop_of_iso e.symm inferInstance
  have : ((P.restrict j).restrict j.isoOpensRange.inv).IsFinitePresentation := inferInstance
  have : (P.restrict j.opensRange.ι).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation j.opensRange.toScheme.ringCatSheaf).prop_of_iso
      (((restrictFunctorComp j.isoOpensRange.inv j).app P).symm ≪≫
        (restrictFunctorCongr j.isoOpensRange_inv_comp).app P) this
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  have hV : IsCompact (j.opensRange : Set X) := isCompact_range j.continuous
  obtain ⟨G, _, b, hb⟩ :=
    exists_isFinitePresentation_isIso_restrict_of_quasiSeparatedSpace (N := P) j.opensRange hV
  have : IsIso ((restrictFunctor j).map b) := (isIso_restrictFunctor_map_iff_opensRange j b).mpr hb
  refine ⟨G, inferInstance, b ≫ p, asIso ((restrictFunctor j).map b) ≪≫ e, ?_⟩
  simp [CategoryTheory.Functor.map_comp, he]

open Limits in
/-- **Extension of pairs of morphisms from finitely presented modules.** Let `j : U ⟶ X` be a
quasi-compact open immersion into a quasi-compact quasi-separated scheme and
`φ₁ : F ⟶ j^* H₁`, `φ₂ : F ⟶ j^* H₂` two morphisms from a finitely presented `𝒪_U`-module to
restrictions of quasi-coherent `𝒪_X`-modules. Then they are the restrictions of two morphisms
`ψ₁ : G ⟶ H₁` and `ψ₂ : G ⟶ H₂` from one finitely presented `𝒪_X`-module, along a common
isomorphism `j^* G ≅ F`. -/
theorem exists_isFinitePresentation_restrictFunctor_map_eq_pair [CompactSpace X]
    [QuasiSeparatedSpace X] {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {H₁ H₂ : X.Modules} [H₁.IsQuasicoherent] [H₂.IsQuasicoherent] {F : U.Modules}
    [F.IsFinitePresentation] (φ₁ : F ⟶ H₁.restrict j) (φ₂ : F ⟶ H₂.restrict j) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ₁ : G ⟶ H₁) (ψ₂ : G ⟶ H₂)
      (e : G.restrict j ≅ F),
      (restrictFunctor j).map ψ₁ = e.hom ≫ φ₁ ∧ (restrictFunctor j).map ψ₂ = e.hom ≫ φ₂ := by
  -- Extend the morphism into the biproduct `H₁ ⊞ H₂` with components `φ₁` and `φ₂`.
  obtain ⟨G, _, ψ, e, hψ⟩ := exists_isFinitePresentation_restrictFunctor_map_eq j
    (H := H₁ ⊞ H₂) (φ₁ ≫ (restrictFunctor j).map biprod.inl +
      φ₂ ≫ (restrictFunctor j).map biprod.inr)
  refine ⟨G, inferInstance, ψ ≫ biprod.fst, ψ ≫ biprod.snd, e, ?_, ?_⟩
  all_goals
    rw [Functor.map_comp, hψ]
    simp [← Functor.map_comp]

/-- A finitely presented module on a quasi-compact open subscheme of a quasi-compact
quasi-separated scheme extends to a finitely presented module on the whole scheme. -/
theorem exists_isFinitePresentation_restrict_iso [CompactSpace X] [QuasiSeparatedSpace X]
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : U.Modules) [F.IsFinitePresentation] :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation), Nonempty (G.restrict j ≅ F) := by
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  let φ : F ⟶ ((pushforward j).obj F).restrict j := inv ((restrictAdjunction j).counit.app F)
  obtain ⟨G, _, -, e, -⟩ := exists_isFinitePresentation_restrictFunctor_map_eq j φ
  exact ⟨G, inferInstance, ⟨e⟩⟩

section AffinePullback

open Limits

variable {Y : Scheme.{u}}

/-- The chart step of `exists_isFinitePresentation_epi_pullback`: over the preimage of an affine
open `U` of `Y`, finitely many generators of `E` come from a finitely presented module on `Y`. The
open is written as the image of the top open of `U`, which is how sections of a restriction to `U`
are sections over an open of `Y`. -/
private theorem exists_surjective_app_pullback (f : X ⟶ Y) [IsAffineHom f] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    ∃ (G : Y.Modules) (_ : G.IsFinitePresentation) (q : (pullback f).obj G ⟶ E),
      Function.Surjective (q.app (f ⁻¹ᵁ (U.ι ''ᵁ ⊤))) := by
  have hW : IsAffineOpen (U.ι ''ᵁ ⊤) := by rwa [U.ι_image_top]
  have := E.finite_sections_of_isAffineOpen _ (hW.preimage f)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Γ(X, f ⁻¹ᵁ (U.ι ''ᵁ ⊤)))
    (M := Γ(E, f ⁻¹ᵁ (U.ι ''ᵁ ⊤)))
  let H := (pushforward f).obj E
  have : H.IsQuasicoherent := isQuasicoherent_pushforward E f
  have : IsAffine U.toScheme := hU
  let F : U.toScheme.Modules := SheafOfModules.free (ULift.{u} (Fin n))
  -- The sections of `H` over an open are those of `E` over its preimage, by `pushforward_obj_obj`.
  let s' (k : Fin n) : Γ(H, U.ι ''ᵁ ⊤) := s k
  let t (k : ULift.{u} (Fin n)) : Γ(H.restrict U.ι, ⊤) := (H.restrictAppIso U.ι ⊤).inv (s' k.down)
  let φ : F ⟶ H.restrict U.ι :=
    (H.restrict U.ι).freeHomEquiv.symm fun k ↦ (H.restrict U.ι).sectionsEquivTop.symm (t k)
  have : F.IsFinitePresentation := inferInstance
  obtain ⟨G, hG, ψ, e, hψ⟩ := exists_isFinitePresentation_restrictFunctor_map_eq U.ι φ
  refine ⟨G, hG, ((pullbackPushforwardAdjunction f).homEquiv G E).symm ψ, fun y ↦ ?_⟩
  refine Hom.exists_app_eq_of_mem_span _ (s := Set.range s) ?_ (hs ▸ Submodule.mem_top)
  rintro _ ⟨k, rfl⟩
  let z := e.inv.app ⊤ (F.sectionsEquivTop (SheafOfModules.freeSection ⟨k⟩))
  let w := (G.restrictAppIso U.ι ⊤).hom z
  refine ⟨f.pullbackSections G (U.ι ''ᵁ ⊤) w, ?_⟩
  refine (pullbackPushforwardAdjunction_homEquiv_app_apply f _ _ w).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  have h1 : ((restrictFunctor U.ι).map ψ).app ⊤ z = φ.app ⊤ (e.hom.app ⊤ z) := by
    rw [hψ, Hom.comp_app, ConcreteCategory.comp_apply]
  have h2 : e.hom.app ⊤ z = F.sectionsEquivTop (SheafOfModules.freeSection ⟨k⟩) := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.inv_hom_id, Hom.id_app,
      ConcreteCategory.id_apply]
  have h3 : φ.app ⊤ (F.sectionsEquivTop (SheafOfModules.freeSection ⟨k⟩)) = t ⟨k⟩ :=
    app_freeHomEquiv_symm_freeSection _ t ⟨k⟩
  have h4 : ψ.app (U.ι ''ᵁ ⊤) w = s' k := by
    rw [← ConcreteCategory.comp_apply, ← restrictFunctor_map_app_restrictAppIso_hom,
      ConcreteCategory.comp_apply, h1, h2, h3, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
      ConcreteCategory.id_apply]
  exact h4

/-- **Finitely presented modules on the base generate along an affine morphism.** Let `f : X ⟶ Y` be
an affine morphism to a quasi-compact quasi-separated scheme. Every quasi-coherent `𝒪_X`-module of
finite type is a quotient of the pullback of a finitely presented `𝒪_Y`-module. For `f = 𝟙 Y` this
writes a quasi-coherent module of finite type as a quotient of a finitely presented one. -/
theorem exists_isFinitePresentation_epi_pullback (f : X ⟶ Y) [IsAffineHom f] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ (G : Y.Modules) (_ : G.IsFinitePresentation) (q : (pullback f).obj G ⟶ E), Epi q := by
  obtain ⟨s, hs, hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : Y.Opens))).mp isCompact_univ
  have := hs.to_subtype
  choose G hG q hq using fun U : s ↦ exists_surjective_app_pullback f E U.val.property
  have (U : s) : (G U).IsFinitePresentation := hG U
  let a (U : s) : G U ⟶ (pushforward f).obj E :=
    (pullbackPushforwardAdjunction f).homEquiv _ _ (q U)
  let Q : (pullback f).obj (⨁ G) ⟶ E :=
    ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (biproduct.desc a)
  have hQ (U : s) : (pullback f).map (biproduct.ι G U) ≫ Q = q U := by
    rw [← Adjunction.homEquiv_naturality_left_symm, biproduct.ι_desc, Equiv.symm_apply_apply]
  refine ⟨⨁ G, isFinitePresentation_biproduct G, Q, ?_⟩
  refine Q.epi_of_forall_surjective_app (V := fun U : s ↦ f ⁻¹ᵁ (U.val.val.ι ''ᵁ ⊤))
    (fun U ↦ ?_) ?_ fun U y ↦ ?_
  · rw [Scheme.Opens.ι_image_top]
    exact U.val.property.preimage f
  · simp only [Scheme.Opens.ι_image_top, ← Scheme.Hom.preimage_iSup]
    have : ⨆ U : s, U.val.val = ⊤ := by rw [iSup_subtype]; exact hcover.symm
    rw [this, Scheme.Hom.preimage_top]
  · obtain ⟨z, rfl⟩ := hq U y
    refine ⟨((pullback f).map (biproduct.ι G U)).app _ z, ?_⟩
    rw [← hQ U, Hom.comp_app, ConcreteCategory.comp_apply]

end AffinePullback

end AlgebraicGeometry.Scheme.Modules
