/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.PullbackClass
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Lift
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Morphisms from product coordinates

Let `Y` be embedded in projective space over `Spec R` by sections `s' b` of a line bundle `M`,
and let `Z` be reduced over `Spec R`, with sections `s i` of a line bundle `N` and sections
`t (b, i)` of a line bundle `L`, both without common zero. If at points `y j` of `Z` with dense
images the products `v_b * u_i ^ k` of homogeneous coordinates `v` of points `p j` of `Y` and `u`
of the `y j` are homogeneous coordinates for the `t (b, i)`, then there is a morphism
`ψ : Z ⟶ Y` over `R` with `y j ≫ ψ = p j`, and `[L] = ψ^* [M] · [N] ^ k`.

On the locus where `t (b₀, i₀)` does not vanish, `ψ` is the lift through the embedding of the
projective map of the sections `t (b, i₀)`; these local maps agree on overlaps at the dense
points, so they glue.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_hom_of_isHomogeneousCoordinates_mul`: the
  morphism `ψ`, glued from the local maps.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_pullback_mul_of_isHomogeneousCoordinates`: the
  class identity, for any morphism through the points.

## References

* The morphism step of `New.Variety.exists_hom_of_hasThetaCoords` in
  `src/Lib/Shimura/ArcExtension.lean` of https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6` (Apache 2.0), which builds the morphism on the graph from a section;
  here the morphism is glued directly from product coordinates.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- The restrictions to an open of a family of points with dense images have dense images. -/
theorem _root_.AlgebraicGeometry.dense_iUnion_range_pullback_snd {X U : Scheme.{0}} (o : U ⟶ X)
    [IsOpenImmersion o] {J : Type*} {T : J → Scheme.{0}} (y : ∀ j, T j ⟶ X)
    (hy : Dense (⋃ j, Set.range (y j))) :
    Dense (⋃ j, Set.range (pullback.snd (y j) o)) := by
  refine (hy.preimage o.isOpenEmbedding.isOpenMap).mono fun x hx ↦ ?_
  obtain ⟨j, w, hw⟩ := Set.mem_iUnion.1 hx
  obtain ⟨w', -, hw'⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  exact Set.mem_iUnion.2 ⟨j, w', hw'⟩

/-- The coefficient map of a scheme over `Spec R`, composed with the pull-back along a point, is
the coefficient map of the composite. -/
theorem appTop_comp_coeff {R : Type} [CommRing R] {T X : Scheme.{0}} (a : T ⟶ X)
    (f : X ⟶ Spec (.of R)) :
    a.appTop.hom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (a ≫ f).appTop).hom := by
  rw [Scheme.Hom.comp_appTop, ← CommRingCat.hom_comp, Category.assoc]

variable {R : Type} [CommRing R] {Z Y T : Scheme.{0}} [IsReduced Z] (fZ : Z ⟶ Spec (.of R))
  (fY : Y ⟶ Spec (.of R)) (M : InvertibleSheaf Y) {κ ι : Type} (s' : κ → Γ(M.obj, ⊤))
  (hs' : ⨆ b, M.obj.nonvanishingLocus (s' b) = ⊤)
  [IsClosedImmersion (M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs')]
  (L : InvertibleSheaf Z) (t : κ × ι → Γ(L.obj, ⊤)) (k : ℕ) {J : Type*} (y : J → (T ⟶ Z))
  (p : J → (T ⟶ Y)) (hp : ∀ j, p j ≫ fY = y j ≫ fZ) (v : J → κ → Γ(T, ⊤))
  (u : J → ι → Γ(T, ⊤)) (hpv : ∀ j, (p j).IsHomogeneousCoordinates M.obj s' (v j))
  (hyt : ∀ j, (y j).IsHomogeneousCoordinates L.obj t fun q ↦ v j q.1 * u j q.2 ^ k)

omit [IsReduced Z]
  [IsClosedImmersion (M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs')] in
include hp hpv hyt in
/-- **The local maps at the points.** Let `o : W ⟶ Z` be a morphism along which `t (b₀, i₀)`
pulls back to a section without zero, by a lift `Φ`. At a point `x` of `W` over a point `y j`, the
projective map of the sections `Φ (t (b, i₀))` agrees with the projective map of `Y` at `p j`. -/
theorem comp_projectiveMap_lift_eq {W P : Scheme.{0}} {o : W ⟶ Z} {LW : InvertibleSheaf W}
    {Φ : Γ(L.obj, ⊤) → Γ(LW.obj, ⊤)} (hΦ : o.IsSectionLift L.obj LW.obj Φ) (b₀ : κ) (i₀ : ι)
    (hσ₀ : LW.obj.nonvanishingLocus (Φ (t (b₀, i₀))) = ⊤)
    (hσ : ⨆ b, LW.obj.nonvanishingLocus (Φ (t (b, i₀))) = ⊤) (j : J) (q : P ⟶ T) (x : P ⟶ W)
    (hq : q ≫ y j = x ≫ o) :
    x ≫ LW.projectiveMap (fun b ↦ Φ (t (b, i₀)))
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (o ≫ fZ).appTop).hom hσ =
      (q ≫ p j) ≫ M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs' := by
  have hx : x.IsHomogeneousCoordinates LW.obj (fun b ↦ Φ (t (b, i₀)))
      fun b ↦ q.appTop (v j b * u j i₀ ^ k) :=
    (Scheme.Hom.IsHomogeneousCoordinates.comp_isSectionLift hΦ
      (hq ▸ (hyt j).comp q)).comp_sections fun b ↦ (b, i₀)
  -- the factor `u j i₀ ^ k` is a unit on `P`, as `Φ (t (b₀, i₀))` has no zero
  have hunit : IsUnit (q.appTop (u j i₀ ^ k)) := by
    have h := hx.preimage_nonvanishingLocus b₀
    rw [hσ₀, Scheme.Hom.preimage_top] at h
    have hu : IsUnit (q.appTop (v j b₀ * u j i₀ ^ k)) :=
      P.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun z hz ↦
        (P.mem_basicOpen _ z hz).1 (by rw [← h]; trivial)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hX : x.IsHomogeneousCoordinates LW.obj (fun b ↦ Φ (t (b, i₀)))
      fun b ↦ hunit.unit * q.appTop (v j b) := by
    have hfun : (fun b ↦ (hunit.unit : Γ(P, ⊤)) * q.appTop (v j b)) =
        fun b ↦ q.appTop (v j b * u j i₀ ^ k) :=
      funext fun b ↦ by rw [map_mul, IsUnit.unit_spec, mul_comm]
    rw [hfun]
    exact hx
  refine LW.comp_projectiveMap_eq_of_isHomogeneousCoordinates _ hσ M _ hs' ?_ hX
    (((hpv j).comp q).units_mul hunit.unit)
  rw [appTop_comp_coeff, appTop_comp_coeff, ← Category.assoc, ← hq, Category.assoc, ← hp,
    Category.assoc]

include hp hpv hyt hs' in
/-- **The local maps.** On the locus `V` where `t (b₀, i₀)` does not vanish, there is a morphism
`V ⟶ Y` over `R` that sends the restrictions of the points `y j` to the points `p j`: the lift
through the embedding of `Y` of the projective map of the sections `t (b, i₀)`. -/
theorem exists_local_hom (hy : Dense (⋃ j, Set.range (y j))) (b₀ : κ) (i₀ : ι) :
    ∃ G : (L.obj.nonvanishingLocus (t (b₀, i₀))).toScheme ⟶ Y,
      G ≫ fY = (L.obj.nonvanishingLocus (t (b₀, i₀))).ι ≫ fZ ∧
      ∀ j, pullback.snd (y j) (L.obj.nonvanishingLocus (t (b₀, i₀))).ι ≫ G =
        pullback.fst (y j) (L.obj.nonvanishingLocus (t (b₀, i₀))).ι ≫ p j := by
  classical
  set V := L.obj.nonvanishingLocus (t (b₀, i₀))
  let LV := (InvertibleSheaf.pullback V.ι).obj L
  have hlift : V.ι.IsSectionLift L.obj LV.obj
      fun a ↦ V.ι.pullbackSectionsLE L.obj ⊤ ⊤ V.ι.preimage_top.ge a :=
    Scheme.Hom.isSectionLift_of_iso V.ι (Iso.refl _)
  let σ (b : κ) : Γ(LV.obj, ⊤) := V.ι.pullbackSectionsLE L.obj ⊤ ⊤ V.ι.preimage_top.ge (t (b, i₀))
  have hσ₀ : LV.obj.nonvanishingLocus (σ b₀) = ⊤ := by
    rw [hlift.nonvanishingLocus_apply, Scheme.Opens.ι_preimage_self]
  have hσ : ⨆ b, LV.obj.nonvanishingLocus (σ b) = ⊤ :=
    eq_top_iff.2 (hσ₀.ge.trans (le_iSup (fun b ↦ LV.obj.nonvanishingLocus (σ b)) b₀))
  let gV := LV.projectiveMap σ ((Scheme.ΓSpecIso (.of R)).inv ≫ (V.ι ≫ fZ).appTop).hom hσ
  -- at the restricted points, `gV` is the projective map of `Y` at the points `p j`
  have key (j : J) : pullback.snd (y j) V.ι ≫ gV = (pullback.fst (y j) V.ι ≫ p j) ≫
      M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs' :=
    comp_projectiveMap_lift_eq fZ fY M s' hs' L t k y p hp v u hpv hyt hlift b₀ i₀ hσ₀ hσ j _ _
      pullback.condition
  -- the projective map of the `σ b` lands in the image of `Y`, at a dense set of points
  have hdense := dense_iUnion_range_pullback_snd V.ι y hy
  have hsub : gV '' (⋃ j, Set.range (pullback.snd (y j) V.ι)) ⊆ Set.range
      (M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs') := by
    rintro _ ⟨_, hx, rfl⟩
    obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨(pullback.fst (y j) V.ι ≫ p j) w, by rw [← Scheme.Hom.comp_apply, ← key,
      Scheme.Hom.comp_apply]⟩
  obtain ⟨G, hG⟩ := IsClosedImmersion.exists_comp_eq_of_dense _ gV hdense hsub
  refine ⟨G, ?_, fun j ↦ (cancel_mono (M.projectiveMap s'
    ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs')).1 ?_⟩
  · rw [← M.projectiveMap_appTop_toSpecCoeff s' hs' fY, ← Category.assoc, hG,
      LV.projectiveMap_appTop_toSpecCoeff]
  · rw [Category.assoc, hG, key, Category.assoc]

omit [IsClosedImmersion (M.projectiveMap s' ((Scheme.ΓSpecIso (.of R)).inv ≫ fY.appTop).hom hs')] in
include hpv hyt hs' in
/-- **The class of `L`.** If a morphism `ψ : Z ⟶ Y` sends the points `y j` to the points `p j`,
then `[L] = ψ^* [M] · [N] ^ k`: the sections of `ψ^* M ⊗ N ^ k` that are the products of the
pulled-back `s' b` and the powers of the `s i` have the homogeneous coordinates `v_b * u_i ^ k` at
the `y j`, so `L` and `ψ^* M ⊗ N ^ k` define the same map to projective space. -/
theorem mk_eq_pullback_mul_of_isHomogeneousCoordinates (hy : Dense (⋃ j, Set.range (y j)))
    (ht : ⨆ q, L.obj.nonvanishingLocus (t q) = ⊤) (N : InvertibleSheaf Z) (s : ι → Γ(N.obj, ⊤))
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hyu : ∀ j, (y j).IsHomogeneousCoordinates N.obj s (u j)) (hk : 0 < k) (ψ : Z ⟶ Y)
    (hψy : ∀ j, y j ≫ ψ = p j) :
    LineBundleClass.mk L =
      LineBundleClass.pullback ψ (LineBundleClass.mk M) * LineBundleClass.mk N ^ k := by
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift_iff.2 (LineBundleClass.pullback_mk ψ M).symm
  let L' := (InvertibleSheaf.pullback ψ).obj M ⊗ N.objTensorPow k
  let t' (q : κ × ι) : Γ(L'.obj, ⊤) := Scheme.Modules.tmulRight _
    (Scheme.Modules.tensorPowSection (s q.2) k) (Φ (s' q.1))
  have hco (j : J) : (y j).IsHomogeneousCoordinates L'.obj t' fun q ↦ v j q.1 * u j q.2 ^ k :=
    (Scheme.Hom.IsHomogeneousCoordinates.comp_isSectionLift hΦ
      (by rw [hψy]; exact hpv j)).tensorObj ((hyu j).tensorPow k)
  have ht' : ⨆ q, L'.obj.nonvanishingLocus (t' q) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 (hs'.ge (Set.mem_univ (ψ x)))
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hs.ge (Set.mem_univ x))
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨(b, i), ?_⟩
    change x ∈ (((InvertibleSheaf.pullback ψ).obj M).obj ⊗
      (N.objTensorPow k).obj).nonvanishingLocus _
    rw [Scheme.Modules.nonvanishingLocus_tmulRight, hΦ.nonvanishingLocus_apply]
    exact ⟨hb, (Scheme.Modules.nonvanishingLocus_tensorPowSection (s i) hk).ge hi⟩
  have hproj : L.projectiveMap t (Int.castRingHom _) ht =
      L'.projectiveMap t' (Int.castRingHom _) ht' :=
    ext_of_dense_iUnion_range_of_isSeparated (Proj.toSpecCoeff _)
      (specZIsTerminal.hom_ext _ _) y hy
      fun j ↦ L.comp_projectiveMap_eq_of_isHomogeneousCoordinates _ ht L' _ ht' rfl (hyt j) (hco j)
  rw [mk_eq_pullback_projectiveMap L t (Int.castRingHom _) ht, hproj,
    ← mk_eq_pullback_projectiveMap,
    LineBundleClass.mk_tensorObj, LineBundleClass.mk_objTensorPow, LineBundleClass.pullback_mk]

include hp hpv hyt hs' in
/-- **Morphisms from product coordinates.** Let `Y` be embedded over `R` by sections `s' b` of
`M`, and let `Z` be reduced over `R`, with sections `s i` of `N` and `t (b, i)` of `L`, each family
without common zero. If at points `y j` of `Z` with dense images the products `v_b * u_i ^ k` of
homogeneous coordinates `v` of points `p j` of `Y` over the same points of `Spec R` and `u` of the
`y j` for the `s i` are homogeneous coordinates of the `y j` for the `t (b, i)`, then there is a
morphism `ψ : Z ⟶ Y` over `R` with `y j ≫ ψ = p j`, and `[L] = ψ^* [M] · [N] ^ k`. -/
theorem exists_hom_of_isHomogeneousCoordinates_mul (hy : Dense (⋃ j, Set.range (y j)))
    (ht : ⨆ q, L.obj.nonvanishingLocus (t q) = ⊤) (N : InvertibleSheaf Z) (s : ι → Γ(N.obj, ⊤))
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hyu : ∀ j, (y j).IsHomogeneousCoordinates N.obj s (u j)) (hk : 0 < k) :
    ∃ ψ : Z ⟶ Y, ψ ≫ fY = fZ ∧ (∀ j, y j ≫ ψ = p j) ∧
      LineBundleClass.mk L =
        LineBundleClass.pullback ψ (LineBundleClass.mk M) * LineBundleClass.mk N ^ k := by
  classical
  let V (q : κ × ι) := L.obj.nonvanishingLocus (t q)
  choose G₀ hG₀f hG₀ using fun q : κ × ι ↦
    exists_local_hom fZ fY M s' hs' L t k y p hp v u hpv hyt hy q.1 q.2
  replace hG₀f (q : κ × ι) : G₀ q ≫ fY = (V q).ι ≫ fZ := hG₀f q
  replace hG₀ (q : κ × ι) (j : J) :
      pullback.snd (y j) (V q).ι ≫ G₀ q = pullback.fst (y j) (V q).ι ≫ p j := hG₀ q j
  have hG₀' (q : κ × ι) {T' : Scheme.{0}} (x : T' ⟶ V q) (w : T' ⟶ T) (j : J)
      (hw : w ≫ y j = x ≫ (V q).ι) : x ≫ G₀ q = w ≫ p j := by
    rw [← pullback.lift_snd w x hw, Category.assoc, hG₀ q j, pullback.lift_fst_assoc]
  let 𝒰 := Z.openCoverOfIsOpenCover V (TopologicalSpace.IsOpenCover.mk ht)
  have : IsSeparated fY := by
    rw [← M.projectiveMap_appTop_toSpecCoeff s' hs' fY]
    infer_instance
  -- the local maps agree on overlaps, at the dense restricted points
  have hcompat (q q' : κ × ι) :
      pullback.fst (𝒰.f q) (𝒰.f q') ≫ G₀ q = pullback.snd (𝒰.f q) (𝒰.f q') ≫ G₀ q' := by
    change pullback.fst (V q).ι (V q').ι ≫ G₀ q = pullback.snd (V q).ι (V q').ι ≫ G₀ q'
    have := isReduced_of_isOpenImmersion (pullback.fst (V q).ι (V q').ι ≫ (V q).ι)
    refine ext_of_dense_iUnion_range_of_isSeparated fY ?_
      (fun j ↦ pullback.snd (y j) (pullback.fst (V q).ι (V q').ι ≫ (V q).ι))
      (dense_iUnion_range_pullback_snd _ y hy) fun j ↦ ?_
    · rw [Category.assoc, hG₀f, Category.assoc, hG₀f, ← Category.assoc, ← Category.assoc,
        pullback.condition]
    · rw [← Category.assoc, ← Category.assoc,
        hG₀' q _ (pullback.fst (y j) _) j
          (pullback.condition.trans (by simp only [Category.assoc])),
        hG₀' q' _ (pullback.fst (y j) _) j
          (pullback.condition.trans (by simp only [Category.assoc, pullback.condition]))]
  let ψ : Z ⟶ Y := 𝒰.glueMorphisms G₀ hcompat
  have hψ (q : κ × ι) : (V q).ι ≫ ψ = G₀ q := 𝒰.ι_glueMorphisms G₀ _ q
  have hψy (j : J) : y j ≫ ψ = p j :=
    Scheme.Cover.hom_ext (𝒰.pullback₁ (y j)) _ _ fun (q : κ × ι) ↦ by
      change pullback.fst (y j) (V q).ι ≫ y j ≫ ψ = pullback.fst (y j) (V q).ι ≫ p j
      rw [← hG₀ q j, ← hψ q, ← Category.assoc, pullback.condition, Category.assoc]
  have hψf : ψ ≫ fY = fZ := 𝒰.hom_ext _ _ fun (q : κ × ι) ↦ by
    change (V q).ι ≫ ψ ≫ fY = (V q).ι ≫ fZ
    rw [reassoc_of% hψ q, hG₀f]
  exact ⟨ψ, hψf, hψy, mk_eq_pullback_mul_of_isHomogeneousCoordinates M s' hs' L t k y p v u
    hpv hyt hy ht N s hs hyu hk ψ hψy⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
