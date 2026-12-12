/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.FinitePresentation
public import TauCeti.AlgebraicGeometry.Compactification.Strict
public import TauCeti.AlgebraicGeometry.Limits.OpenImmersion
public import TauCeti.AlgebraicGeometry.Limits.Proper

/-!
# Finitely presented compactifications over a cofiltered limit

Let `S = lim Dᵢ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and let `f₀ : X₀ ⟶ D₀` be a morphism of finite presentation to a member. A
compactification of the base change `X₀ ×_{D₀} S ⟶ S` whose proper map is locally of finite
presentation is, up to isomorphism, the base change of a finitely presented compactification
of `X₀ ×_{D₀} Dᵢ ⟶ Dᵢ` for some member `Dᵢ` over `D₀`
(`TauCeti.Compactification.exists_iso_precomp_baseChange_of_isLimit`). The two sources are
identified by `CategoryTheory.Limits.Cone.pullbackSndOverIso`.

Morphisms descend as well. For compactifications `C` and `C'` of `f₀` with `C'` finitely
presented, every morphism between their base changes to `S` is the base change of a morphism
between their base changes to some `Dᵢ` over `D₀`
(`TauCeti.Compactification.exists_pullbackMap_comp_eq_of_isLimit`), and two such descents
agree after passing to a later member
(`TauCeti.Compactification.exists_baseChangeMap_eq_of_pullbackMap_comp_eq`). Two morphisms
`C ⟶ C'` have equal base changes to `S` exactly when their base changes to some `Dᵢ` agree
(`TauCeti.Compactification.baseChangeMap_π_app_eq_iff`), and a morphism has a strict base change
to `S` exactly when its base change to some `Dᵢ` is strict
(`TauCeti.Compactification.strict_baseChangeMap_π_app_iff`); neither needs finite presentation.

Together these say that base change from finitely presented compactifications over the members
to those over the limit (`TauCeti.FPCompactification.baseChangeFunctor`) is essentially surjective
and fully faithful in the colimit over the members, and detects strictness at a finite stage; the
colimit of categories itself is not formed here.
This allows finitely presented compactifications over a quasi-compact quasi-separated base, and
finite diagrams of them, to be descended to a Noetherian approximation of the base, where finite
type and finite presentation agree.

The ambient proper scheme descends by `CategoryTheory.Limits.IsLimit.exists_isPullback_of_isProper`,
and the interior then descends as an open immersion of finitely presented schemes over a later
member (`CategoryTheory.Limits.IsLimit.exists_isOpenImmersion_pullbackMap_comp_eq`). Maps of
ambient schemes descend by
`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`, equalities of
maps by `AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType`, and
strictness through the equality of the two quasi-compact opens `h⁻¹(C'.j(X₀))` and
`C.j(X₀)` (`CategoryTheory.Limits.IsLimit.exists_pullbackFst_preimage_eq_pullbackFst_preimage`).

## References

* B. Zavyalov, *Mod-p Poincaré duality in p-adic analytic geometry*, Lemma 2.1.4.
* The Stacks Project, Tags 01Z4, 01ZC, 01ZM, 0EUU and 081F.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti.Compactification

variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} {c : Cone D} {i₀ : I}
  {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ D.obj i₀}

/-- A compactification `C` over the cone point is the base change of a compactification `C₀`
over a member `Dₗ` once its ambient scheme is the base change of that of `C₀`, compatibly with
the interiors. -/
private theorem nonempty_iso_precomp_baseChange {l : I} (t : l ⟶ i₀)
    (C : Compactification (pullback.snd f₀ (c.π.app i₀)))
    (C₀ : Compactification (pullback.snd f₀ (D.map t))) (a₀ : C.Xbar ⟶ C₀.Xbar)
    (hpb : IsPullback a₀ C.p C₀.p (c.π.app l))
    (hj : C.j ≫ a₀ = (c.pullbackSndOverIso t f₀).inv ≫ pullback.fst _ _ ≫ C₀.j) :
    Nonempty (C ≅ (C₀.baseChange (c.π.app l)).precomp (c.pullbackSndOverIso t f₀).inv
      (c.pullbackSndOverIso_inv_snd t f₀)) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ : ∃ φ : C.Xbar ≅ pullback C₀.p (c.π.app l),
      φ.hom ≫ pullback.fst _ _ = a₀ ∧ φ.hom ≫ pullback.snd _ _ = C.p :=
    ⟨hpb.isoPullback, hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd⟩
  refine ⟨isoMk φ ?_ (by simp [hφ₂])⟩
  apply pullback.hom_ext
  · simp [hφ₁, hj]
  · simp [hφ₂]

/-- The projection from `Z ×_{D₀} S` to `Z` factors through `Z ×_{D₀} Dᵢ`. -/
private theorem pullback_fst_eq_pullbackMap_comp_fst {Z : Scheme.{u}} (q : Z ⟶ D.obj i₀) {i : I}
    (t : i ⟶ i₀) : pullback.fst q (c.π.app i₀) = pullback.map q (c.π.app i₀) q (D.map t) (𝟙 _)
      (c.π.app i) (𝟙 _) (by simp) (by simp) ≫ pullback.fst q (D.map t) := by
  simp

variable [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

/-- The descent once the ambient scheme of `C` is known to be the base change of a finitely
presented proper scheme `Z` over a member `Dₖ` over `D₀`. -/
private theorem exists_iso_precomp_baseChange_of_isPullback (hc : IsLimit c)
    [QuasiCompact f₀] [QuasiSeparated f₀] [LocallyOfFinitePresentation f₀]
    (C : Compactification (pullback.snd f₀ (c.π.app i₀)))
    {k : I} (t₁ : k ⟶ i₀) {Z : Scheme.{u}} (q : Z ⟶ D.obj k) [IsProper q]
    [LocallyOfFinitePresentation q] (a : C.Xbar ⟶ Z) (ha : IsPullback a C.p q (c.π.app k)) :
    ∃ (i : I) (t : i ⟶ i₀) (C₀ : Compactification (pullback.snd f₀ (D.map t))),
      LocallyOfFinitePresentation C₀.p ∧
        Nonempty (C ≅ (C₀.baseChange (c.π.app i)).precomp (c.pullbackSndOverIso t f₀).inv
          (c.pullbackSndOverIso_inv_snd t f₀)) := by
  -- Over the limit, the interior of `C` is an open immersion between base changes of
  -- `X₀ ×_{D₀} Dₖ` and of `Z`, so it descends to an open immersion `b` over some `Dₗ`.
  let ψ : pullback (c.π.app k) (pullback.snd f₀ (D.map t₁)) ≅ pullback f₀ (c.π.app i₀) :=
    pullbackSymmetry _ _ ≪≫ c.pullbackSndOverIso t₁ f₀
  obtain ⟨ρ, hρ₁, hρ₂⟩ : ∃ ρ : C.Xbar ≅ pullback (c.π.app k) q,
      ρ.hom ≫ pullback.fst _ _ = C.p ∧ ρ.hom ≫ pullback.snd _ _ = a :=
    ⟨ha.flip.isoPullback, ha.flip.isoPullback_hom_fst, ha.flip.isoPullback_hom_snd⟩
  obtain ⟨l, hlk, b, hb, hb₁, hb₂⟩ :=
    hc.exists_isOpenImmersion_pullbackMap_comp_eq (ψ.hom ≫ C.j ≫ ρ.hom) (by simp [ψ, hρ₁])
  have key : ψ.hom ≫ C.j ≫ a = pullback.map (c.π.app k) _ (D.map hlk) _ (c.π.app l)
      (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ b ≫ pullback.snd _ _ := by
    simpa [hρ₂] using congr($hb₂ ≫ pullback.snd _ _).symm
  -- The compactification `C₀` over `Dₗ` with interior `b` and ambient scheme `Dₗ ×_{Dₖ} Z`.
  let ε : pullback f₀ (D.map (hlk ≫ t₁)) ≅ pullback (D.map hlk) (pullback.snd f₀ (D.map t₁)) :=
    pullback.congrHom rfl (D.map_comp hlk t₁) ≪≫
      (pullbackLeftPullbackSndIso f₀ (D.map t₁) (D.map hlk)).symm ≪≫ pullbackSymmetry _ _
  have hfac :
      (ε.hom ≫ b) ≫ pullback.fst (D.map hlk) q = pullback.snd f₀ (D.map (hlk ≫ t₁)) := by
    simp [ε, hb₁]
  have : CompactSpace ↑(pullback f₀ (D.map (hlk ≫ t₁))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₀ (D.map (hlk ≫ t₁)))
  have : QuasiSeparatedSpace ↑(pullback (D.map hlk) q) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.map hlk) q)
  let C₀ := ofHom (ε.hom ≫ b) (pullback.fst (D.map hlk) q) hfac
  refine ⟨l, hlk ≫ t₁, C₀, inferInstanceAs (LocallyOfFinitePresentation (pullback.fst _ _)), ?_⟩
  -- The ambient scheme of `C` is the base change of `Dₗ ×_{Dₖ} Z`, compatibly with interiors.
  let a₀ : C.Xbar ⟶ pullback (D.map hlk) q := pullback.lift (C.p ≫ c.π.app l) a (by simp [ha.w])
  refine nonempty_iso_precomp_baseChange _ C C₀ a₀
    (IsPullback.of_right (by simpa [a₀] using ha) (by simp [a₀, C₀])
      (IsPullback.of_hasPullback (D.map hlk) q).flip) ?_
  have hε : (c.pullbackSndOverIso (hlk ≫ t₁) f₀).inv ≫ pullback.fst _ _ ≫ ε.hom =
      ψ.inv ≫ pullback.map (c.π.app k) _ (D.map hlk) _ (c.π.app l) (𝟙 _) (𝟙 _)
        (by simp) (by simp) := by
    apply pullback.hom_ext
    · simp [ε, ψ]
    · apply pullback.hom_ext <;> simp [ε, ψ]
  apply pullback.hom_ext
  · simp [a₀, C₀, ε, hb₁]
  · simp only [Category.assoc, a₀, pullback.lift_snd]
    rw [← Iso.inv_hom_id_assoc ψ (C.j ≫ a), key]
    simp [C₀, reassoc_of% hε]

/-- **Descent of finitely presented compactifications along a cofiltered limit.** Let
`S = lim Dᵢ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine transition
maps, and `f₀ : X₀ ⟶ D₀` a morphism of finite presentation to a member. Every compactification `C`
of the base change `X₀ ×_{D₀} S ⟶ S` whose proper map is locally of finite presentation is
isomorphic to the base change to `S` of a compactification `C₀` of `X₀ ×_{D₀} Dᵢ ⟶ Dᵢ`, for some
member `Dᵢ` over `D₀`, whose proper map is again locally of finite presentation. The sources are
identified by `CategoryTheory.Limits.Cone.pullbackSndOverIso`. -/
theorem exists_iso_precomp_baseChange_of_isLimit (hc : IsLimit c)
    [QuasiCompact f₀] [QuasiSeparated f₀] [LocallyOfFinitePresentation f₀]
    (C : Compactification (pullback.snd f₀ (c.π.app i₀))) [LocallyOfFinitePresentation C.p] :
    ∃ (i : I) (t : i ⟶ i₀) (C₀ : Compactification (pullback.snd f₀ (D.map t))),
      LocallyOfFinitePresentation C₀.p ∧
        Nonempty (C ≅ (C₀.baseChange (c.π.app i)).precomp (c.pullbackSndOverIso t f₀).inv
          (c.pullbackSndOverIso_inv_snd t f₀)) := by
  -- The ambient scheme descends to a member over `D₀`.
  have {i j : Over i₀} (t : i ⟶ j) : IsAffineHom ((Over.forget i₀ ⋙ D).map t) :=
    inferInstanceAs (IsAffineHom (D.map t.left))
  have (i : Over i₀) : CompactSpace ((Over.forget i₀ ⋙ D).obj i) :=
    inferInstanceAs (CompactSpace (D.obj i.left))
  have (i : Over i₀) : QuasiSeparatedSpace ((Over.forget i₀ ⋙ D).obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i.left))
  have hc' : IsLimit (c.whisker (Over.forget i₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc
  obtain ⟨k, Z, q, hq, hqfp, a, ha⟩ := hc'.exists_isPullback_of_isProper (Over.mk (𝟙 i₀)) C.p
  exact exists_iso_precomp_baseChange_of_isPullback hc C k.hom q a ha

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- **Descent of equalities of morphisms of compactifications along a cofiltered limit.** Two
morphisms `h₁ h₂ : C ⟶ C'` of compactifications of `f₀ : X₀ ⟶ D₀` have equal base changes to the
limit `S` exactly when they have equal base changes to some member `Dᵢ` over `D₀`. No finite
presentation is needed. -/
theorem baseChangeMap_π_app_eq_iff (hc : IsLimit c) {C C' : Compactification f₀}
    (h₁ h₂ : C ⟶ C') :
    baseChangeMap h₁ (c.π.app i₀) = baseChangeMap h₂ (c.π.app i₀) ↔
      ∃ (i : I) (t : i ⟶ i₀), baseChangeMap h₁ (D.map t) = baseChangeMap h₂ (D.map t) := by
  simp only [baseChangeMap_eq_baseChangeMap_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, t, h⟩ ↦ ?_⟩
  · have : QuasiCompact (Over.mk C.p).hom := inferInstanceAs (QuasiCompact C.p)
    have : LocallyOfFiniteType (Over.mk C'.p).hom := inferInstanceAs (LocallyOfFiniteType C'.p)
    obtain ⟨i, t, e⟩ := hc.exists_overPullback_map_eq_map (A := Over.mk C.p)
      (B := Over.mk C'.p) (Over.homMk h₁.hom.h h₁.hom.h_π) (Over.homMk h₂.hom.h h₂.hom.h_π)
      ((Over.pullback_map_eq_map_iff _ _ _).mpr h)
    exact ⟨i, t, (Over.pullback_map_eq_map_iff _ _ _).mp e⟩
  · rw [pullback_fst_eq_pullbackMap_comp_fst C.p t, Category.assoc, Category.assoc, h]

omit [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- **Strictness descends along a cofiltered limit.** A morphism `h : C ⟶ C'` of
compactifications of `f₀ : X₀ ⟶ D₀` has a strict base change to the limit `S` exactly when it has
a strict base change to some member `Dᵢ` over `D₀`. Only `D₀` needs to be quasi-compact. -/
theorem strict_baseChangeMap_π_app_iff [CompactSpace (D.obj i₀)] (hc : IsLimit c)
    {C C' : Compactification f₀} (h : C ⟶ C') :
    strict _ (baseChangeMap h (c.π.app i₀)) ↔
      ∃ (i : I) (t : i ⟶ i₀), strict _ (baseChangeMap h (D.map t)) := by
  simp only [strict_baseChangeMap_iff]
  refine ⟨fun hh ↦ ?_, fun ⟨i, t, hh⟩ ↦ ?_⟩
  · -- Both opens of `C.Xbar` are quasi-compact, since `X₀` is quasi-compact and `h` is proper.
    have := C.quasiCompact
    have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
    have hj {Y : Scheme.{u}} (j : X₀ ⟶ Y) [IsOpenImmersion j] :
        IsCompact (j.opensRange : Set Y) := by
      simpa using isCompact_range j.continuous
    exact hc.exists_pullbackFst_preimage_eq_pullbackFst_preimage C.p
      (h.hom.h.isCompact_preimage (hj C'.j)) (hj C.j) hh
  · rw [pullback_fst_eq_pullbackMap_comp_fst C.p t, Scheme.Hom.comp_preimage,
      Scheme.Hom.comp_preimage, hh]

/-- The ambient map of a morphism `φ` between base changes to the limit, followed by the projection
to the ambient scheme of `C'`, factors through the base change of `C` to some member `Dᵢ` over
`D₀`, by a map lying over `D₀` and compatible with the interiors. -/
private theorem exists_comp_eq_of_isLimit (hc : IsLimit c) {C C' : Compactification f₀}
    [LocallyOfFinitePresentation C'.p]
    (φ : C.baseChange (c.π.app i₀) ⟶ C'.baseChange (c.π.app i₀)) :
    ∃ (i : I) (t : i ⟶ i₀) (g : pullback C.p (D.map t) ⟶ C'.Xbar),
      g ≫ C'.p = pullback.fst _ _ ≫ C.p ∧
      (C.baseChange (D.map t)).j ≫ g = pullback.fst f₀ (D.map t) ≫ C'.j ∧
      pullback.map C.p (c.π.app i₀) C.p (D.map t) (𝟙 _) (c.π.app i) (𝟙 _) (by simp) (by simp) ≫
        g = φ.hom.h ≫ pullback.fst C'.p (c.π.app i₀) := by
  have := C.quasiCompact
  have hφ : φ.hom.h ≫ pullback.snd C'.p (c.π.app i₀) = pullback.snd C.p (c.π.app i₀) :=
    φ.hom.h_π
  -- The base changes `Dⱼ ×_{D₀} C.Xbar` and `Dⱼ ×_{D₀} X₀` of the members over `D₀`, as diagrams
  -- over `D₀` with limits `S ×_{D₀} C.Xbar` and `S ×_{D₀} X₀`.
  let tE : D.pullbackOver C.p ⟶ (Functor.const (Over i₀)).obj (D.obj i₀) :=
    { app j := pullback.snd _ _ ≫ C.p
      naturality j k f := by simp [D.pullbackOver_map_snd_assoc C.p f] }
  let tF : D.pullbackOver f₀ ⟶ (Functor.const (Over i₀)).obj (D.obj i₀) :=
    { app j := pullback.snd _ _ ≫ f₀
      naturality j k f := by simp [D.pullbackOver_map_snd_assoc f₀ f] }
  -- The map from `S ×_{D₀} C.Xbar` to `C'.Xbar` induced by `φ` descends to some `Dⱼ ×_{D₀} C.Xbar`.
  obtain ⟨j, g, hg₁, hg₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (D.pullbackOver C.p) tE C'.p _ (hc.pullbackOver C.p)
    ((pullbackSymmetry C.p (c.π.app i₀)).inv ≫ φ.hom.h ≫ pullback.fst C'.p (c.π.app i₀)) (by
      ext j
      simp [tE, reassoc_of% hφ, pullback.condition])
  -- Its restriction to the interior agrees with `C'.j` over the limit, hence over some `Dₖ`.
  have hj : (c.pullbackOver f₀).π.app j ≫
        pullback.map _ _ _ _ (𝟙 _) C.j (𝟙 _) (by simp) (by simp) =
      (pullbackSymmetry _ _).hom ≫ (C.baseChange (c.π.app i₀)).j ≫ (pullbackSymmetry _ _).hom ≫
        (c.pullbackOver C.p).π.app j := by
    apply pullback.hom_ext <;> simp
  obtain ⟨k, hkj, e⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (D.pullbackOver f₀) tF C'.p _ (hc.pullbackOver f₀) (i := j)
    (pullback.map _ _ _ _ (𝟙 _) C.j (𝟙 _) (by simp) (by simp) ≫ g) (pullback.snd _ _ ≫ C'.j)
    (by simp [tF, hg₂, tE]) (by simp [tF]) (by simp [reassoc_of% hj, hg₁])
  refine ⟨k.left, k.hom, (pullbackSymmetry _ _).hom ≫ (D.pullbackOver C.p).map hkj ≫ g,
    by simp [hg₂, tE, pullback.condition], ?_, ?_⟩
  · have hk : (C.baseChange (D.map k.hom)).j ≫ (pullbackSymmetry _ _).hom ≫
        (D.pullbackOver C.p).map hkj = (pullbackSymmetry _ _).hom ≫ (D.pullbackOver f₀).map hkj ≫
          pullback.map _ _ _ _ (𝟙 _) C.j (𝟙 _) (by simp) (by simp) := by
      apply pullback.hom_ext <;> simp
    simp [reassoc_of% hk, e]
  · have hk : pullback.map C.p (c.π.app i₀) C.p (D.map k.hom) (𝟙 _) (c.π.app k.left) (𝟙 _)
          (by simp) (by simp) ≫ (pullbackSymmetry _ _).hom ≫ (D.pullbackOver C.p).map hkj =
        (pullbackSymmetry _ _).hom ≫ (c.pullbackOver C.p).π.app j := by
      apply pullback.hom_ext <;> simp
    simp [reassoc_of% hk, hg₁]

/-- **Descent of morphisms of finitely presented compactifications along a cofiltered limit.**
Let `S = lim Dᵢ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps, and `C`, `C'` compactifications of a morphism `f₀ : X₀ ⟶ D₀` to a member, with `C'`
finitely presented. Every morphism `φ` between the base changes of `C` and `C'` to `S` is the base
change of a morphism `ψ` between their base changes to some member `Dᵢ` over `D₀`: the ambient
map of `φ` followed by the projection `S ×_{D₀} C'.Xbar ⟶ Dᵢ ×_{D₀} C'.Xbar` is the projection
`S ×_{D₀} C.Xbar ⟶ Dᵢ ×_{D₀} C.Xbar` followed by the ambient map of `ψ`. By
`exists_baseChangeMap_eq_of_pullbackMap_comp_eq`, `ψ` is unique after passing to a later member. -/
theorem exists_pullbackMap_comp_eq_of_isLimit (hc : IsLimit c) {C C' : Compactification f₀}
    [LocallyOfFinitePresentation C'.p]
    (φ : C.baseChange (c.π.app i₀) ⟶ C'.baseChange (c.π.app i₀)) :
    ∃ (i : I) (t : i ⟶ i₀) (ψ : C.baseChange (D.map t) ⟶ C'.baseChange (D.map t)),
      pullback.map C.p (c.π.app i₀) C.p (D.map t) (𝟙 _) (c.π.app i) (𝟙 _) (by simp) (by simp) ≫
        ψ.hom.h = φ.hom.h ≫ pullback.map C'.p (c.π.app i₀) C'.p (D.map t) (𝟙 _) (c.π.app i)
          (𝟙 _) (by simp) (by simp) := by
  obtain ⟨i, t, g, hg₁, hg₂, hg₃⟩ := exists_comp_eq_of_isLimit hc φ
  have hφ : φ.hom.h ≫ pullback.snd C'.p (c.π.app i₀) = pullback.snd C.p (c.π.app i₀) :=
    φ.hom.h_π
  let ψ : C.baseChange (D.map t) ⟶ C'.baseChange (D.map t) := ObjectProperty.homMk
    { h := pullback.lift g (pullback.snd _ _) (by rw [hg₁, pullback.condition])
      ι_h := by apply pullback.hom_ext <;> simp [hg₂]
      h_π := pullback.lift_snd _ _ _ }
  refine ⟨i, t, ψ, ?_⟩
  apply pullback.hom_ext <;> simp [ψ, hg₃, reassoc_of% hφ]

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- **Uniqueness of descended morphisms of compactifications.** Two morphisms `ψ₁ ψ₂` between the
base changes of compactifications `C`, `C'` of `f₀ : X₀ ⟶ D₀` to a member `Dᵢ` over `D₀`, both
compatible as in `exists_pullbackMap_comp_eq_of_isLimit` with the same morphism `φ` over the limit
`S`, have equal base changes to some member `Dₖ` over `Dᵢ`. -/
theorem exists_baseChangeMap_eq_of_pullbackMap_comp_eq (hc : IsLimit c)
    {C C' : Compactification f₀} {φ : C.baseChange (c.π.app i₀) ⟶ C'.baseChange (c.π.app i₀)}
    {i : I} {t : i ⟶ i₀} {ψ₁ ψ₂ : C.baseChange (D.map t) ⟶ C'.baseChange (D.map t)}
    (h₁ : pullback.map C.p (c.π.app i₀) C.p (D.map t) (𝟙 _) (c.π.app i) (𝟙 _) (by simp)
      (by simp) ≫ ψ₁.hom.h = φ.hom.h ≫ pullback.map C'.p (c.π.app i₀) C'.p (D.map t) (𝟙 _)
        (c.π.app i) (𝟙 _) (by simp) (by simp))
    (h₂ : pullback.map C.p (c.π.app i₀) C.p (D.map t) (𝟙 _) (c.π.app i) (𝟙 _) (by simp)
      (by simp) ≫ ψ₂.hom.h = φ.hom.h ≫ pullback.map C'.p (c.π.app i₀) C'.p (D.map t) (𝟙 _)
        (c.π.app i) (𝟙 _) (by simp) (by simp)) :
    ∃ (k : I) (s : k ⟶ i), baseChangeMap ψ₁ (D.map s) = baseChangeMap ψ₂ (D.map s) := by
  refine (baseChangeMap_π_app_eq_iff hc ψ₁ ψ₂).mp
    ((baseChangeMap_eq_baseChangeMap_iff _ _ _).mpr ?_)
  -- The projection from `S ×_{Dᵢ} (Dᵢ ×_{D₀} C.Xbar)` to `Dᵢ ×_{D₀} C.Xbar` factors through
  -- `S ×_{D₀} C.Xbar`.
  have hcond : pullback.fst (C.baseChange (D.map t)).p (c.π.app i) ≫ pullback.snd C.p (D.map t) =
      pullback.snd _ _ ≫ c.π.app i :=
    pullback.condition
  obtain ⟨e, he⟩ : ∃ e, pullback.fst (C.baseChange (D.map t)).p (c.π.app i) =
      e ≫ pullback.map C.p (c.π.app i₀) C.p (D.map t) (𝟙 _) (c.π.app i) (𝟙 _) (by simp)
        (by simp) :=
    ⟨pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      (by simp [pullback.condition, reassoc_of% hcond]), by apply pullback.hom_ext <;> simp [hcond]⟩
  rw [he, Category.assoc, Category.assoc, h₁, h₂]

end TauCeti.Compactification
