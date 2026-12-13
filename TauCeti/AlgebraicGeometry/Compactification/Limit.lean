/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.FinitePresentation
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

This is the descent of objects for base change from finitely presented compactifications over
the members to those over the limit (`TauCeti.FPCompactification.baseChangeFunctor`). It allows
finitely presented compactifications over a quasi-compact quasi-separated base to be descended
to a Noetherian approximation of the base, where finite type and finite presentation agree.

The ambient proper scheme descends by `CategoryTheory.Limits.IsLimit.exists_isPullback_of_isProper`,
and the interior then descends as an open immersion of finitely presented schemes over a later
member (`CategoryTheory.Limits.IsLimit.exists_isOpenImmersion_pullbackMap_comp_eq`).

## References

* B. Zavyalov, *Mod-p Poincaré duality in p-adic analytic geometry*, Lemma 2.1.4.
* The Stacks Project, Tags 01ZM, 0EUU and 081F.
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

end TauCeti.Compactification
