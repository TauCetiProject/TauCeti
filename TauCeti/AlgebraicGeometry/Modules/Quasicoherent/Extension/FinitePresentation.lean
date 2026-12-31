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

The same extension argument shows that finitely many sections of a quasi-coherent sheaf `H` over
quasi-compact opens all lie in the image of one morphism from a finitely presented module
(`Scheme.Modules.exists_isFinitePresentation_forall_exists_app_eq`), and that an epimorphism
`G ⟶ E` of quasi-coherent sheaves with `E` of finite type stays an epimorphism after composition
with some morphism `P ⟶ G` from a finitely presented module
(`Scheme.Modules.exists_isFinitePresentation_epi_comp`).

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

section Sections

open Limits

/-- The one-section case of `exists_isFinitePresentation_forall_exists_app_eq`. The open `U` is
written as the image of the top open of `U`, which is how sections of a restriction to `U` are
sections over an open of `X`. -/
private theorem exists_isFinitePresentation_exists_app_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (H : X.Modules) [H.IsQuasicoherent] {U : X.Opens} (hU : IsCompact (U : Set X))
    (s : Γ(H, U.ι ''ᵁ ⊤)) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ : G ⟶ H) (w : Γ(G, U.ι ''ᵁ ⊤)),
      ψ.app (U.ι ''ᵁ ⊤) w = s := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 hU
  let F : U.toScheme.Modules := SheafOfModules.free PUnit.{u + 1}
  let t (_ : PUnit.{u + 1}) : Γ(H.restrict U.ι, ⊤) := (H.restrictAppIso U.ι ⊤).inv s
  let φ : F ⟶ H.restrict U.ι :=
    (H.restrict U.ι).freeHomEquiv.symm fun k ↦ (H.restrict U.ι).sectionsEquivTop.symm (t k)
  have : F.IsFinitePresentation := inferInstance
  obtain ⟨G, hG, ψ, e, hψ⟩ := exists_isFinitePresentation_restrictFunctor_map_eq U.ι φ
  let z := e.inv.app ⊤ (F.sectionsEquivTop (SheafOfModules.freeSection ⟨⟩))
  refine ⟨G, hG, ψ, (G.restrictAppIso U.ι ⊤).hom z, ?_⟩
  have h1 : ((restrictFunctor U.ι).map ψ).app ⊤ z = φ.app ⊤ (e.hom.app ⊤ z) := by
    rw [hψ, Hom.comp_app, ConcreteCategory.comp_apply]
  have h2 : e.hom.app ⊤ z = F.sectionsEquivTop (SheafOfModules.freeSection ⟨⟩) := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.inv_hom_id, Hom.id_app,
      ConcreteCategory.id_apply]
  have h3 : φ.app ⊤ (F.sectionsEquivTop (SheafOfModules.freeSection ⟨⟩)) = t ⟨⟩ :=
    app_freeHomEquiv_symm_freeSection _ t ⟨⟩
  rw [← ConcreteCategory.comp_apply, ← restrictFunctor_map_app_restrictAppIso_hom,
    ConcreteCategory.comp_apply, h1, h2, h3, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
    ConcreteCategory.id_apply]

/-- On a quasi-compact quasi-separated scheme, finitely many sections of a quasi-coherent module
`H`, each over some quasi-compact open, come from one morphism to `H` from a finitely presented
module. -/
theorem exists_isFinitePresentation_forall_exists_app_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (H : X.Modules) [H.IsQuasicoherent] {κ : Type*} [Finite κ] (U : κ → X.Opens)
    (hU : ∀ k, IsCompact (U k : Set X)) (s : ∀ k, Γ(H, U k)) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ : G ⟶ H),
      ∀ k, ∃ w : Γ(G, U k), ψ.app (U k) w = s k := by
  have key (k : κ) : ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ : G ⟶ H)
      (w : Γ(G, U k)), ψ.app (U k) w = s k := by
    have h := exists_isFinitePresentation_exists_app_eq H (hU k)
    rw [Scheme.Opens.ι_image_top] at h
    exact h (s k)
  choose G hG ψ w hw using key
  refine ⟨⨁ G, isFinitePresentation_biproduct G, biproduct.desc ψ, fun k ↦
    ⟨(biproduct.ι G k).app _ (w k), ?_⟩⟩
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, biproduct.ι_desc, hw]

/-- Let `E` be a quasi-coherent module of finite type and `U` a finite affine open cover. There are
finitely many sections of `E` over the members of `U` such that every morphism to `E` reaching all
of them is an epimorphism. -/
private theorem exists_forall_epi_of_forall_exists_app_eq (E : X.Modules) [E.IsQuasicoherent]
    [E.IsFiniteType] {κ : Type*} (U : κ → X.Opens) (hU : ∀ k, IsAffineOpen (U k))
    (hcover : ⨆ k, U k = ⊤) :
    ∃ (n : κ → ℕ) (s : ∀ k : Σ k, Fin (n k), Γ(E, U k.1)), ∀ ⦃F : X.Modules⦄ (q : F ⟶ E),
      (∀ k, ∃ w : Γ(F, U k.1), q.app (U k.1) w = s k) → Epi q := by
  have hfin (k : κ) := E.finite_sections_of_isAffineOpen _ (hU k)
  choose n s hs using fun k ↦ (hfin k).exists_fin
  refine ⟨n, fun k ↦ s k.1 k.2, fun F q hq ↦ q.epi_of_forall_surjective_app hU hcover fun k y ↦ ?_⟩
  refine Hom.exists_app_eq_of_mem_span _ (s := Set.range (s k)) ?_ (hs k ▸ Submodule.mem_top)
  rintro _ ⟨i, rfl⟩
  exact hq ⟨k, i⟩

/-- On a quasi-compact quasi-separated scheme, let `p : G ⟶ E` be an epimorphism of quasi-coherent
modules with `E` of finite type. Then some morphism `q : P ⟶ G` from a finitely presented module
has `q ≫ p` an epimorphism. -/
theorem exists_isFinitePresentation_epi_comp [CompactSpace X] [QuasiSeparatedSpace X]
    {G E : X.Modules} [G.IsQuasicoherent] [E.IsQuasicoherent] [E.IsFiniteType] (p : G ⟶ E)
    [Epi p] : ∃ (P : X.Modules) (_ : P.IsFinitePresentation) (q : P ⟶ G), Epi (q ≫ p) := by
  obtain ⟨c, hc, hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).mp isCompact_univ
  have := hc.to_subtype
  obtain ⟨n, s, hs⟩ := exists_forall_epi_of_forall_exists_app_eq E (fun U : c ↦ U.val.val)
    (fun U ↦ U.val.property) (by rw [iSup_subtype]; exact hcover.symm)
  -- Lift the generators of `E` over the members of the cover to `G`, and then to `P`.
  choose t ht using fun k ↦
    p.app_surjective_of_epi_of_isAffineOpen _ k.1.val.property (s k)
  obtain ⟨P, hP, q, hq⟩ := exists_isFinitePresentation_forall_exists_app_eq G
    (fun k : Σ U : c, Fin (n U) ↦ k.1.val.val) (fun k ↦ k.1.val.property.isCompact) t
  refine ⟨P, hP, q, hs _ fun k ↦ ?_⟩
  obtain ⟨w, hw⟩ := hq k
  exact ⟨w, by rw [Hom.comp_app, ConcreteCategory.comp_apply, hw]; exact ht k⟩

end Sections

section AffinePullback

variable {Y : Scheme.{u}}

/-- **Finitely presented modules on the base generate along an affine morphism.** Let `f : X ⟶ Y` be
an affine morphism to a quasi-compact quasi-separated scheme. Every quasi-coherent `𝒪_X`-module of
finite type is a quotient of the pullback of a finitely presented `𝒪_Y`-module. For `f = 𝟙 Y` this
writes a quasi-coherent module of finite type as a quotient of a finitely presented one. -/
theorem exists_isFinitePresentation_epi_pullback (f : X ⟶ Y) [IsAffineHom f] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    ∃ (G : Y.Modules) (_ : G.IsFinitePresentation) (q : (pullback f).obj G ⟶ E), Epi q := by
  obtain ⟨c, hc, hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : Y.Opens))).mp isCompact_univ
  have := hc.to_subtype
  obtain ⟨n, s, hs⟩ := exists_forall_epi_of_forall_exists_app_eq E (fun U : c ↦ f ⁻¹ᵁ U.val.val)
    (fun U ↦ U.val.property.preimage f)
    (f.iSup_preimage_eq_top (by rw [iSup_subtype]; exact hcover.symm))
  have : ((pushforward f).obj E).IsQuasicoherent := isQuasicoherent_pushforward E f
  -- The sections of `f_* E` over an open are those of `E` over its preimage, by
  -- `pushforward_obj_obj`.
  obtain ⟨G, hG, ψ, hψ⟩ := exists_isFinitePresentation_forall_exists_app_eq ((pushforward f).obj E)
    (fun k : Σ U : c, Fin (n U) ↦ k.1.val.val) (fun k ↦ k.1.val.property.isCompact) s
  refine ⟨G, hG, ((pullbackPushforwardAdjunction f).homEquiv G E).symm ψ, hs _ fun k ↦ ?_⟩
  obtain ⟨w, hw⟩ := hψ k
  refine ⟨f.pullbackSections G k.1.val w, ?_⟩
  refine (pullbackPushforwardAdjunction_homEquiv_app_apply f _ _ w).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  exact hw

end AffinePullback

end AlgebraicGeometry.Scheme.Modules
