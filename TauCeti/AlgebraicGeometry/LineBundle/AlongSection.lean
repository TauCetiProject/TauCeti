/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Line bundles along a section of a morphism

Let `π : X ⟶ S` have a section `e`. Over an open `W` of `S` on which every function on `π⁻¹ W`
is pulled back from `W`, a section of a line bundle `L` over `π⁻¹ W`, on which `L` is trivial, is
determined by its pullback along `e`
(`AlgebraicGeometry.Scheme.Modules.eq_of_pullbackSectionsLE_eq`): the difference of two such
sections is a function on `π⁻¹ W`, hence pulled back from `W`, where `e` recovers it. Every
generator of `e^* L` over `W` is the pullback of a generator of `L` over `π⁻¹ W`
(`AlgebraicGeometry.Scheme.Modules.exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus`).

Suppose now that `π_* 𝒪_X = 𝒪_S`, in the form that every `π.app V : Γ(S, V) ⟶ Γ(X, π⁻¹ V)` is
surjective. If `L` is trivial over `π⁻¹ U` for every member `U` of an open cover of `S`, and
along `e`, then local lifts of a fixed generator of `e^* L` glue to a nowhere vanishing global
section, and `L` is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_pullback_ι_eq_one`). This is how the
seesaw principle over an affine base is glued over a general base.

A section of `π` along which a class is trivial induces such a section of every base change of `π`
(`TauCeti.AlgebraicGeometry.LineBundleClass.exists_comp_eq_id_pullback_eq_one_of_isPullback`).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} {π : X ⟶ S} {e : S ⟶ X}

/-- Pulling back a nowhere-vanishing section along a section of a morphism preserves
nonvanishing on any smaller open. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id
    (he : e ≫ π = 𝟙 S) {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U W : S.Opens} {a : Γ(L, π ⁻¹ᵁ U)} (ha : L.nonvanishingLocus a = π ⁻¹ᵁ U)
    (h : W ≤ U) :
    ((pullback e).obj L).nonvanishingLocus
        (e.pullbackSectionsLE L _ W (h.trans (preimage_preimage_of_comp_eq_id π he U).ge) a) =
      W := by
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, ha,
    preimage_preimage_of_comp_eq_id π he U, inf_eq_left.mpr h]

/-- **Sections are determined along a section of the base.** Let `π : X ⟶ S` have a section `e`,
and let `W` be an open of `S` over which every function on `π⁻¹ W` is pulled back from `W`. If a
line bundle `L` on `X` is trivial over `π⁻¹ W`, two of its sections over `π⁻¹ W` with the same
pullback along `e` are equal. -/
theorem eq_of_pullbackSectionsLE_eq (he : e ≫ π = 𝟙 S) {W : S.Opens}
    (hπ : Function.Surjective (π.app W)) {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (hW : W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W) {t : Γ(L, π ⁻¹ᵁ W)} (ht : π ⁻¹ᵁ W ≤ L.nonvanishingLocus t)
    {s s' : Γ(L, π ⁻¹ᵁ W)}
    (h : e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s = e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s') :
    s = s' := by
  -- The difference `s - s'` is a function `f` times the generator `t`, and `f` comes from `S`.
  obtain ⟨f, hf⟩ := surjective_smul_of_le_nonvanishingLocus ht (s - s')
  obtain ⟨g, rfl⟩ := hπ f
  beta_reduce at hf
  have hzero : g • e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW t = 0 := by
    have h1 := congrArg (e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW) hf
    rw [map_sub, h, sub_self, map_smulₛₗ, app_comp_appLE_of_comp_eq_id_apply π he] at h1
    exact h1
  have ht' := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id he
    (le_antisymm (nonvanishingLocus_le t) ht) le_rfl
  have hg : g = 0 := injective_smul_of_le_nonvanishingLocus ht'.ge
    (hzero.trans (zero_smul _ _).symm)
  rw [← sub_eq_zero, ← hf, hg, map_zero, zero_smul]

/-- **Trivializations along a section extend over the preimage.** Let `π : X ⟶ S` have a section
`e`, and let `L` be a line bundle on `X` trivial over `π⁻¹ W`. Every section of `e^* L` over `W`
vanishing nowhere on `W` is the pullback along `e` of a section of `L` over `π⁻¹ W` vanishing
nowhere on `π⁻¹ W`. -/
theorem exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus (he : e ≫ π = 𝟙 S) {W : S.Opens}
    (hW : W ≤ e ⁻¹ᵁ π ⁻¹ᵁ W) {L : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] {t : Γ(L, π ⁻¹ᵁ W)}
    (ht : π ⁻¹ᵁ W ≤ L.nonvanishingLocus t) {σ : Γ((Scheme.Modules.pullback e).obj L, W)}
    (hσ : W ≤ ((Scheme.Modules.pullback e).obj L).nonvanishingLocus σ) :
    ∃ s : Γ(L, π ⁻¹ᵁ W), π ⁻¹ᵁ W ≤ L.nonvanishingLocus s ∧
      e.pullbackSectionsLE L (π ⁻¹ᵁ W) W hW s = σ := by
  -- Rescale `t` by the function from `W` comparing its pullback with `σ`.
  have ht' := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE_eq_of_comp_eq_id he
    (le_antisymm (nonvanishingLocus_le t) ht) le_rfl
  obtain ⟨c, hc⟩ := surjective_smul_of_le_nonvanishingLocus ht'.ge σ
  beta_reduce at hc
  refine ⟨π.app W c • t, ?_, by rw [map_smulₛₗ, app_comp_appLE_of_comp_eq_id_apply π he, hc]⟩
  have hbasic : W ≤ S.basicOpen c := by
    have h1 := congrArg ((Scheme.Modules.pullback e).obj L).nonvanishingLocus hc
    rw [nonvanishingLocus_smul] at h1
    exact hσ.trans (h1.symm.le.trans inf_le_left)
  rw [nonvanishingLocus_smul, ← Scheme.preimage_basicOpen]
  exact le_inf (Scheme.Hom.preimage_mono _ hbasic) ht

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/-- A section `e` of `π : X ⟶ S` along which a line-bundle class `c` is trivial induces a section of
every base change `q : Y ⟶ T` of `π`, along which the pullback of `c` to `Y` is trivial. -/
theorem exists_comp_eq_id_pullback_eq_one_of_isPullback {Y T : Scheme.{u}} {π : X ⟶ S} {e : S ⟶ X}
    (he : e ≫ π = 𝟙 S) {c : LineBundleClass X} (hec : pullback e c = 1) {t : T ⟶ S} {g : Y ⟶ X}
    {q : Y ⟶ T} (H : IsPullback g q π t) :
    ∃ e' : T ⟶ Y, e' ≫ q = 𝟙 T ∧ pullback e' (pullback g c) = 1 :=
  ⟨H.lift (t ≫ e) (𝟙 T) (by simp [he]), H.lift_snd _ _ _, by
    rw [pullback_comp, H.lift_fst, ← pullback_comp, hec, pullback_one]⟩

/-- **Triviality is local on the base, given triviality along a section.** Let `π : X ⟶ S` have a
section `e` and satisfy `π_* 𝒪_X = 𝒪_S`, in the form that every `π.app V` is surjective. If a
line-bundle class `c` on `X` is trivial over `π⁻¹ Uᵢ` for every member of an open cover `(Uᵢ)` of
`S`, and its pullback along `e` is trivial, then `c` is trivial. -/
theorem eq_one_of_pullback_ι_eq_one {π : X ⟶ S} {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (hπ : ∀ V, Function.Surjective (π.app V)) (c : LineBundleClass X) {ι : Type*}
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤)
    (hloc : ∀ i, LineBundleClass.pullback (π ⁻¹ᵁ U i).ι c = 1)
    (hec : LineBundleClass.pullback e c = 1) : c = 1 := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  choose t ht using fun i ↦ (InvertibleSheaf.pullback_ι_mk_eq_one_iff L _).mp (hloc i)
  rw [LineBundleClass.pullback_mk] at hec
  obtain ⟨σ₀, hσ₀⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top _).mp hec
  -- Fix a generator `σ` of `e^* L`, and lift its restrictions to generators over the `π⁻¹ Uᵢ`.
  let E := (Scheme.Modules.pullback e).obj L.obj
  let σ : Γ(E, ⊤) := (eqToIso (InvertibleSheaf.pullback_obj_obj e L)).hom.app ⊤ σ₀
  have hσ : E.nonvanishingLocus σ = ⊤ := by
    rw [nonvanishingLocus_hom_app]
    exact hσ₀
  have hW (W : S.Opens) := (preimage_preimage_of_comp_eq_id π he W).ge
  choose s hsgen hs using fun i ↦
    exists_pullbackSectionsLE_eq_of_le_nonvanishingLocus he (hW (U i)) (ht i)
      (σ := E.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op σ)
      (by rw [nonvanishingLocus_map, hσ, inf_top_eq])
  -- The local lifts agree on overlaps, since they all pull back to `σ`.
  have key (W : S.Opens) (k : ι) (hk : W ≤ U k) :
      e.pullbackSectionsLE L.obj (π ⁻¹ᵁ W) W (hW W)
        (L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hk)).op (s k)) =
        E.presheaf.map (homOfLE le_top : W ⟶ ⊤).op σ := by
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ (hk.trans (hW (U k))),
      ← Scheme.Hom.presheaf_map_pullbackSectionsLE _ _ _ _ (hW (U k)) (homOfLE hk), hs k,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    -- Morphisms between two opens are unique.
    exact congrArg (fun f ↦ E.presheaf.map f σ) (Subsingleton.elim _ _)
  have hcompat : TopCat.Presheaf.IsCompatible L.obj.presheaf (fun i ↦ π ⁻¹ᵁ U i) s := by
    intro i j
    have hij : U i ⊓ U j ≤ U i := inf_le_left
    have htij : π ⁻¹ᵁ (U i ⊓ U j) ≤ L.obj.nonvanishingLocus
        (L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π hij)).op (t i)) := by
      rw [nonvanishingLocus_map]
      exact le_inf le_rfl ((Scheme.Hom.preimage_mono _ hij).trans (ht i))
    exact eq_of_pullbackSectionsLE_eq he (hπ _) _ htij
      ((key _ i inf_le_left).trans (key _ j inf_le_right).symm)
  -- The glued section vanishes nowhere.
  have hcover : (⊤ : X.Opens) ≤ ⨆ i, π ⁻¹ᵁ U i := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) (fun i ↦ π ⁻¹ᵁ U i) ⊤
    (fun i ↦ homOfLE le_top) hcover s hcompat
  refine LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus g
    (hcover.trans (iSup_le fun i ↦ ?_))
  have h1 := nonvanishingLocus_map (M := L.obj) (homOfLE le_top : π ⁻¹ᵁ U i ⟶ ⊤) g
  rw [hg i] at h1
  exact (hsgen i).trans (h1.le.trans inf_le_right)

end TauCeti.AlgebraicGeometry.LineBundleClass
