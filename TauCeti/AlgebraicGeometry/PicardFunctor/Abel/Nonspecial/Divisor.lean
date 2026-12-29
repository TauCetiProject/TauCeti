/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.Family
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Chart
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Locus
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Family
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.Hilbert.Sheaf
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalLift
import TauCeti.AlgebraicGeometry.PicardFunctor.FpqcLocalKernel

/-!
# The Abel map over the nonspecial locus of a family of curves

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves over a locally
Noetherian scheme `S`, and let `T` be a scheme over `S`. The Abel map sends a relative effective
Cartier divisor `D` on `X_T = T ×_S X` to the class of `𝒪(D)` in `Pic(X_T) / Pic(T)`.

* The points of `T` at which a relative Picard class is rank-one nonspecial form an open subset of
  `T` (`isOpen_relativePicardRankOneNonspecialLocus`).
* If the curves have genus `g`, a class which is rank-one nonspecial at every point of `T` is the
  Abel class of exactly one relative effective Cartier divisor of degree `g`
  (`existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ`).

There is no hypothesis on `T` and no section of `f`. Locally on `T`, the class comes from a
scheme of finite type over an affine open of `S`, over which the pushforward of a nonspecial line
bundle has a section that is nonzero on every fibre. Its zero scheme is the divisor. These local
divisors are unique, so they glue, because the relative effective Cartier divisors of degree `g`
form a Zariski sheaf; and the relative Picard presheaf of `f` is separated for the Zariski topology,
because `f_* 𝒪_X = 𝒪_S` holds after every base change.

The Jacobian Challenge proves the corresponding statement for its cohomology chart of the Picard
functor of a curve over a field: the evaluation divisor of a class in the chart is the divisor of
degree the genus with that class.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge: The evaluation divisor of the Picard
  cohomology chart][HilbertChart] and [Jacobian Challenge: Representing the Picard cohomology chart
  by a Hilbert open][ChartRepresentability].

[HilbertChart]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/HilbertChart.lean
[ChartRepresentability]: https://github.com/frenzymath/Jacobian-Challenge/blob/c4254cce15b3e284a0a3ae1d73936f2ee195d272/Jacobian/AlgebraicGeometry/Picard/ChartRepresentability.lean
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} {f : X ⟶ S}

local notation "Pic" => relativePicardPresheaf f

/-- Near every point of the base, a relative Picard class comes from a Noetherian affine base. -/
private theorem exists_isNoetherianRing_map_eq [IsLocallyNoetherian S] [QuasiCompact f]
    [QuasiSeparated f] {T : Over S} (x : (Pic).obj (op T)) (t : T.left) :
    ∃ (V : T.left.Opens) (hV : IsAffineOpen V) (R : Type u) (_ : CommRing R)
      (_ : IsNoetherianRing R) (r : Spec (.of R) ⟶ S)
      (c : Over.mk (hV.fromSpec ≫ T.hom) ⟶ Over.mk r) (y : (Pic).obj (op (Over.mk r))),
      t ∈ V ∧ (Pic).map c.op y =
        (Pic).map (Over.homMk hV.fromSpec : Over.mk (hV.fromSpec ≫ T.hom) ⟶ T).op x := by
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (x := T.hom t) (U := ⊤) trivial
  obtain ⟨V, hV, htV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := T.hom ⁻¹ᵁ U) htU
  let TV : Over S := Over.mk (hV.fromSpec ≫ T.hom)
  let jV : TV ⟶ T := Over.homMk hV.fromSpec
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((Pic).map jV.op x)
  -- The class descends along `Spec Γ(T, V) ⟶ Spec Γ(S, U)` to a scheme `U₀` of finite type.
  let v : Spec Γ(T.left, V) ⟶ Spec Γ(S, U) := Spec.map (T.hom.appLE U V hVU)
  have hv : v ≫ hU.fromSpec = hV.fromSpec ≫ T.hom := IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV hVU
  let q := pullback.fst hU.fromSpec f
  have H : IsPullback (pullback.lift (pullback.fst (hV.fromSpec ≫ T.hom) f ≫ v)
      (pullback.snd (hV.fromSpec ≫ T.hom) f) (by rw [Category.assoc, hv, pullback.condition]))
      (pullback.fst (hV.fromSpec ≫ T.hom) f) q v :=
    .of_right (by simpa [hv] using (IsPullback.of_hasPullback (hV.fromSpec ≫ T.hom) f).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback hU.fromSpec f).flip
  obtain ⟨U₀, _, _, u, h, b, Hh, hh, huv, hb⟩ :=
    exists_isPullback_lineBundleClass_pullback_finiteType H a
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsAffine U₀.left := isAffine_of_isAffineHom U₀.hom
  have : IsLocallyNoetherian U₀.left := LocallyOfFiniteType.isLocallyNoetherian U₀.hom
  have : IsNoetherianRing Γ(U₀.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let e := pullbackRightPullbackFstIso hU.fromSpec f U₀.hom
  let U₁ : Over S := Over.mk (U₀.hom ≫ hU.fromSpec)
  have he₁ : e.hom ≫ pullback.fst U₁.hom f = pullback.fst U₀.hom q :=
    pullbackRightPullbackFstIso_hom_fst _ _ _
  have he₂ : e.hom ≫ pullback.snd U₁.hom f = pullback.snd U₀.hom q ≫ pullback.snd _ _ :=
    pullbackRightPullbackFstIso_hom_snd _ _ _
  let y₀ : (Pic).obj (op U₁) := QuotientGroup.mk (LineBundleClass.pullback e.inv b)
  let ι₀ : TV ⟶ U₁ := Over.homMk u (by simp [U₁, TV, reassoc_of% huv, hv])
  have hy₀ : (Pic).map ι₀.op y₀ = (Pic).map jV.op x := by
    rw [← ha]
    refine (relativePicardPresheaf_map_mk f ι₀.op _).trans (congrArg QuotientGroup.mk ?_)
    rw [LineBundleClass.pullback_comp, ← hb]
    congr 1
    rw [Iso.comp_inv_eq]
    apply pullback.hom_ext
    · rw [Category.assoc, he₁, Hh.w]
      simp [ι₀, TV]
    · rw [Category.assoc, he₂, reassoc_of% hh]
      simp [TV]
  -- Replace the affine scheme of finite type by the spectrum of its ring of functions.
  let r₀ : Spec (.of Γ(U₀.left, ⊤)) ⟶ S := U₀.left.isoSpec.inv ≫ U₁.hom
  let e₁ : Over.mk r₀ ⟶ U₁ := Over.homMk U₀.left.isoSpec.inv
  let ι₁ : TV ⟶ Over.mk r₀ := ι₀ ≫ Over.homMk U₀.left.isoSpec.hom (by simp [r₀, U₁])
  have hι : ι₁ ≫ e₁ = ι₀ := by
    ext1
    simp [ι₁, e₁, U₁]
  refine ⟨V, hV, _, _, inferInstance, r₀, ι₁, (Pic).map e₁.op y₀, htV, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, hι, hy₀]

/-- A morphism from an affine open of the test scheme to a scheme `R` over `S` restricts, over the
inverse image of an open subscheme `W` of `R`, to a morphism from an open of the test scheme
to `W`. -/
private theorem exists_opens_comp_eq {T R W : Over S} {V : T.left.Opens} (hV : IsAffineOpen V)
    (a : Over.mk (hV.fromSpec ≫ T.hom) ⟶ R) (c : W ⟶ R) [IsOpenImmersion c.left] {t : T.left}
    {tV : Spec Γ(T.left, V)} (ht : hV.fromSpec tV = t) (htc : a.left tV ∈ Set.range c.left) :
    ∃ (U : T.left.Opens) (m : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (hV.fromSpec ≫ T.hom))
      (c' : Over.mk (U.ι ≫ T.hom) ⟶ W), t ∈ U ∧ c' ≫ c = m ≫ a ∧
        m ≫ Over.homMk hV.fromSpec = (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T) := by
  let U₁ : (Spec Γ(T.left, V)).Opens := a.left ⁻¹ᵁ c.left.opensRange
  let U : T.left.Opens := hV.fromSpec ''ᵁ U₁
  let m : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (hV.fromSpec ≫ T.hom) :=
    Over.homMk ((hV.fromSpec.isoImage U₁).inv ≫ U₁.ι) (by simp [U])
  have hmc : Set.range (m ≫ a).left ⊆ Set.range c.left := by
    rintro _ ⟨z, rfl⟩
    exact ((hV.fromSpec.isoImage U₁).inv z).property
  refine ⟨U, m, Over.homMk (IsOpenImmersion.lift c.left (m ≫ a).left hmc) (by
    rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w]), ⟨tV, htc, ht⟩, ?_, ?_⟩
  · ext1
    exact IsOpenImmersion.lift_fac _ _ _
  · ext1
    simp [m, U]

/-- The relative Picard class of a line bundle on the base change of `f` to an affine scheme. -/
private def bundleClass {R : Type u} [CommRing R] {r : Spec (.of R) ⟶ S}
    (M : InvertibleSheaf (pullback r f)) : (Pic).obj (op (Over.mk r)) :=
  QuotientGroup.mk (LineBundleClass.mk M)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- Near a nonspecial point of any base, a relative Picard class is the pullback of the class of a
line bundle `M` over a Noetherian affine base which is nonspecial everywhere and has a section `s`
which is nonzero on every residue fibre. -/
private theorem exists_section [IsLocallyNoetherian S] {T : Over S} (x : (Pic).obj (op T))
    {t : T.left} (ht : t ∈ relativePicardRankOneNonspecialLocus f x) :
    ∃ (U : T.left.Opens) (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R)
      (r : Spec (.of R) ⟶ S) (c : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk r)
      (M : InvertibleSheaf (pullback r f)) (s : Γ(M.obj, ⊤)), t ∈ U ∧
      (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x =
        (Pic).map c.op (bundleClass M) ∧
      M.rankOneNonspecialLocus (pullback.fst r f) = Set.univ ∧
      ∀ p, ((pullback.fst r f).fiberι p).pullbackSections M.obj ⊤ s ≠ 0 := by
  have := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨V, hV, R, _, _, r, ι₁, y, htV, hy⟩ := exists_isNoetherianRing_map_eq x t
  obtain ⟨tV, htV'⟩ : t ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have hty : ι₁.left tV ∈ relativePicardRankOneNonspecialLocus f y := by
    rw [← Set.mem_preimage, ← relativePicardRankOneNonspecialLocus_map, hy,
      relativePicardRankOneNonspecialLocus_map, Set.mem_preimage]
    exact htV'.symm ▸ ht
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨R', _, _, r', c, hc, htc, M, s, hM, hloc, hs⟩ :=
    exists_isOpenImmersion_section_of_mem_rankOneNonspecialLocus f L
      ((relativePicardRankOneNonspecialLocus_mk f (T := Over.mk r) L).le hty)
  obtain ⟨U, m, c', htU, hc', hm⟩ := exists_opens_comp_eq hV ι₁ c htV' htc
  have hcM : (Pic).map c.op (bundleClass L) = bundleClass M :=
    (relativePicardPresheaf_map_mk f c.op (LineBundleClass.mk L)).trans
      (congrArg QuotientGroup.mk hM.symm)
  refine ⟨U, R', _, ‹_›, r', c', M, s, htU, ?_, hloc, hs⟩
  rw [← hcM, ← Functor.map_comp_apply, ← op_comp, hc', ← hm, op_comp, op_comp,
    Functor.map_comp_apply, Functor.map_comp_apply, ← hy]
  rfl

/-- On a smooth proper family of geometrically connected curves over a locally Noetherian scheme,
the rank-one nonspecial locus of a relative Picard class over any scheme is open. -/
theorem isOpen_relativePicardRankOneNonspecialLocus [IsLocallyNoetherian S] {T : Over S}
    (x : (relativePicardPresheaf f).obj (op T)) :
    IsOpen (relativePicardRankOneNonspecialLocus f x) := by
  refine isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_
  obtain ⟨U, R, _, _, r, c, M, s, htU, hc, hM, -⟩ := exists_section x ht
  refine ⟨U, fun z hz ↦ ?_, U.isOpen, htU⟩
  have h := congrArg (relativePicardRankOneNonspecialLocus f) hc
  have hM' : relativePicardRankOneNonspecialLocus f (bundleClass M) = Set.univ :=
    (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk r) M).trans hM
  rw [relativePicardRankOneNonspecialLocus_map, relativePicardRankOneNonspecialLocus_map, hM',
    Set.preimage_univ] at h
  exact h.ge (Set.mem_univ (⟨z, hz⟩ : U))

variable {d : ℕ}

variable (f d) in
/-- The functor of relative effective Cartier divisors of degree `d`. -/
private abbrev divisorFunctor : (Over S)ᵒᵖ ⥤ Type u :=
  (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor

local notation "Div" => divisorFunctor f d

/-- The class in `Pic(X_T) / Pic(T)` of a relative effective Cartier divisor on `X_T` of degree
`d`. -/
private def abelClass {T : Over S} (D : (Div).obj (op T)) : (Pic).obj (op T) :=
  (abelMap f).app (op T) (ULift.up D.val)

omit [GeometricallyConnected f] in
private theorem map_abelClass {T T' : Over S} (b : T' ⟶ T) (D : (Div).obj (op T)) :
    (Pic).map b.op (abelClass D) = abelClass ((Div).map b.op D) :=
  relativePicardPresheaf_map_abelMap_app f b D.val

/-- Near a nonspecial point of any base, a relative Picard class is the pullback of the class of a
divisor `D₀` of degree the genus, and every divisor with class a pullback of that of `D₀` is the
pullback of `D₀`. -/
private theorem exists_chart [IsLocallyNoetherian S] (hd : f.HasGenus d) {T : Over S}
    (x : (Pic).obj (op T)) {t : T.left} (ht : t ∈ relativePicardRankOneNonspecialLocus f x) :
    ∃ (U : T.left.Opens) (W : Over S) (c : Over.mk (U.ι ≫ T.hom) ⟶ W)
      (D₀ : (Div).obj (op W)), t ∈ U ∧
      (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x = (Pic).map c.op (abelClass D₀) ∧
        ∀ {T' : Over S} (b : T' ⟶ W) (D : (Div).obj (op T')),
          abelClass D = (Pic).map b.op (abelClass D₀) → D = (Div).map b.op D₀ := by
  obtain ⟨U, R, _, _, r, c, M, s, htU, hc, hM, hs⟩ := exists_section x ht
  have := SmoothOfRelativeDimension.smooth 1 f
  have hdeg (y : Spec (.of R)) := M.eulerDegree_fiber_eq_of_mem_rankOneNonspecialLocus
    (hd.of_isPullback (IsPullback.of_hasPullback r f).flip) (hM.ge (Set.mem_univ y))
  let D₀ : (Div).obj (op (Over.mk r)) :=
    relativeEffectiveCartierDegreeOfSection (T := op (Over.mk r)) f M s d hs hdeg
  have hD₀ : abelClass D₀ = bundleClass M :=
    abelMap_app_relativeEffectiveCartierDegreeOfSection (T := Over.mk r) f M d s hs hdeg
  refine ⟨U, Over.mk r, c, D₀, htU, hc.trans (congrArg _ hD₀.symm), fun {T'} b D hD ↦ ?_⟩
  rw [hD₀] at hD
  refine Subtype.ext (Subtype.ext ?_)
  exact (val_eq_comap_zeroIdealSheaf_of_abelMap_app_eq f hM hs b D.val hD).trans
    (congrArg (Scheme.IdealSheafData.comap · ((Over.pullback f).map b).left)
      (relativeEffectiveCartierDegreeOfSection_val (T := op (Over.mk r)) f M s d hs hdeg).symm)

/-- A divisor of degree the genus with nonspecial class is determined by its class. -/
private theorem eq_of_abelClass_eq [IsLocallyNoetherian S] (hd : f.HasGenus d) {T : Over S}
    {D D' : (Div).obj (op T)} (h : abelClass D = abelClass D')
    (hD : relativePicardRankOneNonspecialLocus f (abelClass D) = Set.univ) : D = D' := by
  refine Subtype.ext (Subtype.ext (baseChangeIdealSheaf_ext_of_forall_exists f fun t ↦ ?_))
  obtain ⟨U, W, c, D₀, htU, hc, huniq⟩ := exists_chart hd (abelClass D) (hD.ge (Set.mem_univ t))
  let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
  refine ⟨_, j, inferInstanceAs (Flat U.ι), U.range_ι.ge htU, ?_⟩
  have h₁ := huniq c ((Div).map j.op D) ((map_abelClass j D).symm.trans hc)
  have h₂ := huniq c ((Div).map j.op D')
    ((map_abelClass j D').symm.trans ((congrArg _ h).symm.trans hc))
  exact congrArg (fun E ↦ E.val.val) (h₁.trans h₂.symm)

/-- The relative Picard presheaf of a family of curves is separated for the Zariski topology:
classes which agree on an open neighborhood of every point of the base are equal. -/
private theorem eq_of_forall_exists_map_eq [IsLocallyNoetherian S] {T : Over S}
    {x y : (Pic).obj (op T)} (h : ∀ t : T.left, ∃ U : T.left.Opens, t ∈ U ∧
      (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x =
        (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op y) : x = y := by
  have := SmoothOfRelativeDimension.smooth 1 f
  exact relativePicardPresheaf_eq_of_forall_exists_map_eq f (fun p ↦
    f.appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
      (p ≫ T.hom)) h

/-- A nonspecial class is the class of a divisor of degree the genus, glued from the charts. -/
private theorem exists_abelClass_eq [IsLocallyNoetherian S] (hd : f.HasGenus d) {T : Over S}
    {x : (Pic).obj (op T)} (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) :
    ∃ D : (Div).obj (op T), abelClass D = x := by
  choose U W c D₀ htU hc _ using fun t ↦ exists_chart hd x (hx.ge (Set.mem_univ t))
  let T' (t : T.left) : Over S := Over.mk ((U t).ι ≫ T.hom)
  let j (t : T.left) : T' t ⟶ T := Over.homMk (U t).ι
  let D (t : T.left) : (Div).obj (op (T' t)) := (Div).map (c t).op (D₀ t)
  have hD (t : T.left) : abelClass (D t) = (Pic).map (j t).op x :=
    (map_abelClass (c t) (D₀ t)).symm.trans (hc t).symm
  have (t : T.left) : IsOpenImmersion (j t).left := inferInstanceAs (IsOpenImmersion (U t).ι)
  -- The divisors of degree `d` form a Zariski sheaf, being the families of points of degree `d`.
  have hsheaf : Presieve.IsSheafFor (Div) (Presieve.ofArrows T' j) :=
    Presieve.isSheafFor_iso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)
      (Hilbert.isSheafFor_hilbertFunctor_ofArrows f d T j fun t ↦ ⟨t, ⟨t, htU t⟩, rfl⟩)
  obtain ⟨E, hE, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hsheaf D fun s t Z a b hab ↦ by
    have hcomp {t : T.left} (a : Z ⟶ T' t) :
        abelClass ((Div).map a.op (D t)) = (Pic).map (a ≫ j t).op x := by
      rw [← map_abelClass, hD, op_comp, Functor.map_comp_apply]
    refine eq_of_abelClass_eq hd ((hcomp a).trans (hab ▸ (hcomp b).symm)) ?_
    rw [hcomp, relativePicardRankOneNonspecialLocus_map, hx, Set.preimage_univ]
  refine ⟨E, eq_of_forall_exists_map_eq fun t ↦ ⟨U t, htU t, ?_⟩⟩
  exact (map_abelClass (j t) E).trans ((congrArg abelClass (hE t)).trans (hD t))

/-- **The Abel map is bijective over the nonspecial locus.** Let `f : X ⟶ S` be a smooth proper
family of geometrically connected curves of genus `d` over a locally Noetherian scheme, and let `T`
be any scheme over `S`. If a class `x` in `Pic(X_T) / Pic(T)` is rank-one nonspecial at every point
of `T`, there is exactly one relative effective Cartier divisor on `X_T` over `T`, of degree `d`,
whose Abel class is `x`. No section of `f` is needed. -/
theorem existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ
    [IsLocallyNoetherian S] (hd : f.HasGenus d) {T : Over S}
    {x : (relativePicardPresheaf f).obj (op T)}
    (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) :
    ∃! D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op T),
      (abelMap f).app (op T) (ULift.up D.val) = x := by
  obtain ⟨D, hD⟩ := exists_abelClass_eq hd hx
  refine ⟨D, hD, fun D' hD' ↦ ?_⟩
  exact eq_of_abelClass_eq hd (Eq.trans hD' hD.symm) (by rw [show abelClass D' = x from hD', hx])

end

end TauCeti.AlgebraicGeometry
