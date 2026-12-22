/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Chart
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Locus
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.Family
import TauCeti.AlgebraicGeometry.Hilbert.Curve.RelativeDivisor
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalLift
import TauCeti.AlgebraicGeometry.PicardFunctor.FpqcLocalKernel

/-!
# The Abel map over the nonspecial locus of a curve

Let `X` be a smooth proper geometrically connected curve over a field `k`, of genus `g`, and let
`T` be a scheme over `k`. The Abel map sends a relative effective Cartier divisor `D` on
`X_T = T ×ₖ X` to the class of `𝒪(D)` in `Pic(X_T) / Pic(T)`.

* The points of `T` at which a relative Picard class is rank-one nonspecial form an open subset of
  `T` (`isOpen_relativePicardRankOneNonspecialLocus`).
* A class which is rank-one nonspecial at every point of `T` is the Abel class of exactly one
  relative effective Cartier divisor of degree `g`
  (`existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ`).

There is no hypothesis on `T` and no rational point on `X`. Locally on `T`, the class comes from a
scheme of finite type over `k`, over which the pushforward of a nonspecial line bundle has a
section that is nonzero on every fibre. Its zero scheme is the divisor. These local divisors are
unique, so they glue, because the Hilbert scheme of `X` represents the functor of divisors of
degree `g`; and the relative Picard presheaf of `X` is separated for the Zariski topology.

The Jacobian Challenge proves the corresponding statement for its cohomology chart of the Picard
functor: the evaluation divisor of a class in the chart is the divisor of degree the genus with
that class.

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

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

local notation "f" => (X ↘ Spec (CommRingCat.of k))

local notation "g" => X.genus k

variable (k X) in
/-- The functor of relative effective Cartier divisors of degree equal to the genus. -/
private abbrev genusDivisorFunctor : (Over (Spec (.of k)))ᵒᵖ ⥤ Type u :=
  (relativeEffectiveCartierDegreeSubfunctor f g).toFunctor

local notation "Div" => genusDivisorFunctor k X
local notation "Pic" => relativePicardPresheaf (X ↘ Spec (CommRingCat.of k))

/-- The class in `Pic(X_T) / Pic(T)` of a relative effective Cartier divisor on `X_T` of degree
the genus. -/
private def abelClass {T : Over (Spec (.of k))} (D : (Div).obj (op T)) : (Pic).obj (op T) :=
  (abelMap f).app (op T) (ULift.up D.val)

/-- Near a nonspecial point of a Noetherian affine base, a relative Picard class is the class of a
divisor `D₀` of degree the genus, and every divisor with class a pullback of that of `D₀` is the
pullback of `D₀`. -/
private theorem exists_chart_of_isNoetherianRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] {r : Spec (.of R) ⟶ Spec (.of k)}
    (x : (Pic).obj (op (Over.mk r))) {t : Spec (.of R)}
    (ht : t ∈ relativePicardRankOneNonspecialLocus f x) :
    ∃ (W : Over (Spec (.of k))) (c : W ⟶ Over.mk r) (D₀ : (Div).obj (op W)),
      IsOpenImmersion c.left ∧ t ∈ Set.range c.left ∧ (Pic).map c.op x = abelClass D₀ ∧
        relativePicardRankOneNonspecialLocus f (abelClass D₀) = Set.univ ∧
        ∀ {T' : Over (Spec (.of k))} (b : T' ⟶ W) (D : (Div).obj (op T')),
          abelClass D = (Pic).map b.op (abelClass D₀) → D = (Div).map b.op D₀ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have ht' := (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk r) L).le ht
  have := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨R', _, _, r', c, hc, htc, M, s, hM, hloc, hs⟩ :=
    exists_isOpenImmersion_section_of_mem_rankOneNonspecialLocus f L ht'
  have hd (y : Spec (.of R')) := M.eulerDegree_fiber_eq_genus_of_mem_rankOneNonspecialLocus
    (T := Over.mk r') (t := y) (hloc.ge (Set.mem_univ y))
  let D₀ : (Div).obj (op (Over.mk r')) :=
    relativeEffectiveCartierDegreeOfSection (T := op (Over.mk r')) f M s g hs hd
  have hD₀ : abelClass D₀ = (QuotientGroup.mk (LineBundleClass.mk M) :
      (Pic).obj (op (Over.mk r'))) :=
    abelMap_app_relativeEffectiveCartierDegreeOfSection (T := Over.mk r') f M g s hs hd
  refine ⟨Over.mk r', c, D₀, hc, htc, ?_, ?_, fun {T'} b D hD ↦ ?_⟩
  · rw [hD₀, relativePicardPresheaf_map_mk, hM, Quiver.Hom.unop_op]
  · rw [hD₀]
    exact (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk r') M).trans hloc
  · rw [hD₀] at hD
    refine Subtype.ext (Subtype.ext ?_)
    have h := val_eq_comap_zeroIdealSheaf_of_abelMap_app_eq f hloc hs b D.val hD
    rw [h]
    exact congrArg (Scheme.IdealSheafData.comap · ((Over.pullback f).map b).left)
      (relativeEffectiveCartierDegreeOfSection_val (T := op (Over.mk r')) f M s g hs hd).symm

omit [IsProper (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] in
/-- Near every point of the base, a relative Picard class comes from a Noetherian affine base. -/
private theorem exists_isNoetherianRing_map_eq [QuasiCompact f] [QuasiSeparated f]
    {T : Over (Spec (.of k))} (x : (Pic).obj (op T)) (t : T.left) :
    ∃ (V : T.left.Opens) (hV : IsAffineOpen V) (R : Type u) (_ : CommRing R)
      (_ : IsNoetherianRing R) (r : Spec (.of R) ⟶ Spec (.of k))
      (c : Over.mk (hV.fromSpec ≫ T.hom) ⟶ Over.mk r) (y : (Pic).obj (op (Over.mk r))),
      t ∈ V ∧ (Pic).map c.op y =
        (Pic).map (Over.homMk hV.fromSpec : Over.mk (hV.fromSpec ≫ T.hom) ⟶ T).op x := by
  obtain ⟨V, hV, htV, -⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := ⊤) trivial
  let TV : Over (Spec (.of k)) := Over.mk (hV.fromSpec ≫ T.hom)
  let jV : TV ⟶ T := Over.homMk hV.fromSpec
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective ((Pic).map jV.op x)
  have : IsAffineHom (hV.fromSpec ≫ T.hom) := inferInstance
  obtain ⟨U₀, _, _, ι₀, b, hb⟩ :=
    exists_lineBundleClass_pullback_finiteType f (hV.fromSpec ≫ T.hom) a
  have : IsAffine U₀.left := isAffine_of_isAffineHom U₀.hom
  have : IsLocallyNoetherian U₀.left := LocallyOfFiniteType.isLocallyNoetherian U₀.hom
  have : IsNoetherianRing Γ(U₀.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  -- Replace the affine scheme of finite type by the spectrum of its ring of functions.
  let r₀ : Spec (.of Γ(U₀.left, ⊤)) ⟶ Spec (.of k) := U₀.left.isoSpec.inv ≫ U₀.hom
  let e : Over.mk r₀ ⟶ U₀ := Over.homMk U₀.left.isoSpec.inv
  let ι₁ : TV ⟶ Over.mk r₀ := ι₀ ≫ Over.homMk U₀.left.isoSpec.hom (by simp [r₀])
  have hι : ι₁ ≫ e = ι₀ := by
    ext1
    simp [ι₁, e]
  let y₀ : (Pic).obj (op U₀) := QuotientGroup.mk b
  let y : (Pic).obj (op (Over.mk r₀)) := (Pic).map e.op y₀
  refine ⟨V, hV, _, _, inferInstance, r₀, ι₁, y, htV, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, hι, ← ha]
  exact (relativePicardPresheaf_map_mk f ι₀.op b).trans (congrArg QuotientGroup.mk hb)

/-- Near a nonspecial point of any base, a relative Picard class is the pullback of the class of a
divisor `D₀` of degree the genus, and every divisor with class a pullback of that of `D₀` is the
pullback of `D₀`. -/
private theorem exists_chart {T : Over (Spec (.of k))} (x : (Pic).obj (op T)) {t : T.left}
    (ht : t ∈ relativePicardRankOneNonspecialLocus f x) :
    ∃ (U : T.left.Opens) (W : Over (Spec (.of k))) (c : Over.mk (U.ι ≫ T.hom) ⟶ W)
      (D₀ : (Div).obj (op W)), t ∈ U ∧
      (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x = (Pic).map c.op (abelClass D₀) ∧
        relativePicardRankOneNonspecialLocus f (abelClass D₀) = Set.univ ∧
        ∀ {T' : Over (Spec (.of k))} (b : T' ⟶ W) (D : (Div).obj (op T')),
          abelClass D = (Pic).map b.op (abelClass D₀) → D = (Div).map b.op D₀ := by
  obtain ⟨V, hV, R, _, _, r, ι₁, y, htV, hy⟩ := exists_isNoetherianRing_map_eq x t
  let TV : Over (Spec (.of k)) := Over.mk (hV.fromSpec ≫ T.hom)
  let jV : TV ⟶ T := Over.homMk hV.fromSpec
  obtain ⟨tV, htV'⟩ : t ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  have hty : ι₁.left tV ∈ relativePicardRankOneNonspecialLocus f y := by
    rw [← Set.mem_preimage, ← relativePicardRankOneNonspecialLocus_map, hy,
      relativePicardRankOneNonspecialLocus_map, Set.mem_preimage]
    exact htV'.symm ▸ ht
  obtain ⟨W, c, D₀, hc, htc, hcy, hlocD, huniq⟩ := exists_chart_of_isNoetherianRing y hty
  let U₁ : (Spec (.of Γ(T.left, V))).Opens := ι₁.left ⁻¹ᵁ c.left.opensRange
  let U : T.left.Opens := hV.fromSpec ''ᵁ U₁
  have hUV : Set.range U.ι ⊆ Set.range hV.fromSpec := by
    rw [U.range_ι]
    exact Set.image_subset_range _ _
  let m : Over.mk (U.ι ≫ T.hom) ⟶ TV :=
    Over.homMk (IsOpenImmersion.lift hV.fromSpec U.ι hUV)
      (IsOpenImmersion.lift_fac_assoc _ _ _ _)
  have hm : m ≫ jV = Over.homMk U.ι := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  have hmc : Set.range (m ≫ ι₁).left ⊆ Set.range c.left := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz', hzz'⟩ : U.ι z ∈ (U : Set T.left) := U.range_ι ▸ ⟨z, rfl⟩
    have : m.left z = z' := hV.fromSpec.isOpenEmbedding.injective
      ((congrArg (fun φ : Over.mk (U.ι ≫ T.hom) ⟶ T ↦ φ.left z) hm).trans hzz'.symm)
    rw [Over.comp_left, Scheme.Hom.comp_apply, this]
    exact hz'
  let c' : Over.mk (U.ι ≫ T.hom) ⟶ W :=
    Over.homMk (IsOpenImmersion.lift c.left (m ≫ ι₁).left hmc) (by
      rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hc' : c' ≫ c = m ≫ ι₁ := by
    ext1
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨U, W, c', D₀, ⟨tV, htc, htV'⟩, ?_, hlocD, huniq⟩
  rw [← hcy, ← Functor.map_comp_apply, ← op_comp, hc', op_comp, Functor.map_comp_apply, hy,
    ← Functor.map_comp_apply, ← op_comp, hm]

/-- A divisor of degree the genus with nonspecial class is determined by its class. -/
private theorem eq_of_abelClass_eq {T : Over (Spec (.of k))} {D D' : (Div).obj (op T)}
    (h : abelClass D = abelClass D')
    (hD : relativePicardRankOneNonspecialLocus f (abelClass D) = Set.univ) : D = D' := by
  refine Subtype.ext (Subtype.ext (baseChangeIdealSheaf_ext_of_forall_exists f fun t ↦ ?_))
  obtain ⟨U, W, c, D₀, htU, hc, -, huniq⟩ := exists_chart (abelClass D) (hD.ge (Set.mem_univ t))
  let j : Over.mk (U.ι ≫ T.hom) ⟶ T := Over.homMk U.ι
  refine ⟨_, j, inferInstanceAs (IsOpenImmersion U.ι), U.range_ι.ge htU, ?_⟩
  have h₁ := huniq c ((Div).map j.op D)
    ((relativePicardPresheaf_map_abelMap_app f j D.val).symm.trans hc)
  have h₂ := huniq c ((Div).map j.op D')
    ((relativePicardPresheaf_map_abelMap_app f j D'.val).symm.trans ((congrArg _ h).symm.trans hc))
  exact congrArg (fun E ↦ E.val.val) (h₁.trans h₂.symm)

/-- The relative Picard presheaf of a curve is separated for the Zariski topology: classes which
agree on an open neighborhood of every point of the base are equal. -/
private theorem eq_of_forall_exists_map_eq {T : Over (Spec (.of k))} {x y : (Pic).obj (op T)}
    (h : ∀ t : T.left, ∃ U : T.left.Opens, t ∈ U ∧
      (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op x =
        (Pic).map (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T).op y) : x = y := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have hΓ : IsIso (Scheme.Hom.appTop f) :=
    Scheme.Hom.isIso_app_of_universallyClosed_of_geometricallyIntegral f ⊤
  refine relativePicardPresheaf_eq_of_forall_exists_map_eq f (fun p ↦ ?_) h
  have : IsIso (pullback.fst (p ≫ T.hom) f).appTop :=
    isIso_app_pullback_fst_of_isIso_appTop f (p ≫ T.hom) ⊤
  exact ConcreteCategory.bijective_of_isIso _

/-- A nonspecial class is the class of a divisor of degree the genus, glued from the charts. -/
private theorem exists_abelClass_eq {T : Over (Spec (.of k))} {x : (Pic).obj (op T)}
    (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) : ∃ D : (Div).obj (op T),
      abelClass D = x := by
  choose U W c D₀ htU hc _ _ using fun t ↦ exists_chart x (hx.ge (Set.mem_univ t))
  let T' (t : T.left) : Over (Spec (.of k)) := Over.mk ((U t).ι ≫ T.hom)
  let j (t : T.left) : T' t ⟶ T := Over.homMk (U t).ι
  let D (t : T.left) : (Div).obj (op (T' t)) := (Div).map (c t).op (D₀ t)
  have hD (t : T.left) : abelClass (D t) = (Pic).map (j t).op x :=
    (relativePicardPresheaf_map_abelMap_app f (c t) (D₀ t).val).symm.trans (hc t).symm
  let r := relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f g
  let φ (t : T.left) := r.homEquiv.symm (D t)
  have hφ (t : T.left) : r.homEquiv (φ t) = D t := r.homEquiv.apply_symm_apply _
  have hcov : ⨆ t, U t = ⊤ :=
    eq_top_iff.mpr fun t _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨t, htU t⟩
  let 𝒰 := T.left.openCoverOfIsOpenCover U (.mk hcov)
  have hglue (s t : T.left) : pullback.fst (U s).ι (U t).ι ≫ (φ s).left =
      pullback.snd (U s).ι (U t).ι ≫ (φ t).left := by
    let Z : Over (Spec (.of k)) := Over.mk (pullback.fst (U s).ι (U t).ι ≫ (U s).ι ≫ T.hom)
    let a : Z ⟶ T' s := Over.homMk (pullback.fst (U s).ι (U t).ι)
    let b : Z ⟶ T' t := Over.homMk (pullback.snd (U s).ι (U t).ι)
      (pullback.condition_assoc _).symm
    have hab : a ≫ j s = b ≫ j t := by
      ext1
      exact pullback.condition
    suffices h : a ≫ φ s = b ≫ φ t from congrArg CommaMorphism.left h
    apply r.homEquiv.injective
    rw [r.homEquiv_comp, r.homEquiv_comp, hφ, hφ]
    have ha : abelClass ((Div).map a.op (D s)) = (Pic).map (a ≫ j s).op x :=
      (relativePicardPresheaf_map_abelMap_app f a (D s).val).symm.trans <| by
        rw [← abelClass, hD, op_comp, Functor.map_comp_apply]
    refine eq_of_abelClass_eq (ha.trans ?_) ?_
    · rw [hab]
      refine ((relativePicardPresheaf_map_abelMap_app f b (D t).val).symm.trans ?_).symm
      rw [← abelClass, hD, op_comp, Functor.map_comp_apply]
    · rw [ha, relativePicardRankOneNonspecialLocus_map, hx, Set.preimage_univ]
  let ψ : T.left ⟶ _ := 𝒰.glueMorphisms (fun t ↦ (φ t).left) hglue
  have hψ (t : T.left) : (U t).ι ≫ ψ = (φ t).left := 𝒰.ι_glueMorphisms _ hglue t
  let Ψ : T ⟶ _ := Over.homMk ψ (𝒰.hom_ext _ _ fun t ↦ by
    -- `𝒰.f t` is `(U t).ι` by definition of `openCoverOfIsOpenCover`; its `simps` lemma cannot
    -- rewrite it here, because the piece `𝒰.X t` occurs in the type of the composite.
    change (U t).ι ≫ ψ ≫ _ = (U t).ι ≫ T.hom
    rw [reassoc_of% (hψ t)]
    exact Over.w (φ t))
  have hΨ (t : T.left) : j t ≫ Ψ = φ t := by
    ext1
    exact hψ t
  refine ⟨r.homEquiv Ψ, eq_of_forall_exists_map_eq fun t ↦ ⟨U t, htU t, ?_⟩⟩
  refine (relativePicardPresheaf_map_abelMap_app f (j t) (r.homEquiv Ψ).val).trans
    (Eq.trans (congrArg abelClass (?_ : (Div).map (j t).op (r.homEquiv Ψ) = D t)) (hD t))
  exact (r.homEquiv_comp (j t) Ψ).symm.trans ((congrArg r.homEquiv (hΨ t)).trans (hφ t))

/-- **The Abel map is bijective over the nonspecial locus.** Let `X` be a smooth proper
geometrically connected curve over a field `k`, and let `T` be any scheme over `k`. If a class `x`
in `Pic(X_T) / Pic(T)` is rank-one nonspecial at every point of `T`, there is exactly one relative
effective Cartier divisor on `X_T` over `T`, of degree the genus of `X`, whose Abel class is `x`.
No rational point of `X` is needed. -/
theorem existsUnique_abelMap_app_eq_of_relativePicardRankOneNonspecialLocus_eq_univ
    {T : Over (Spec (.of k))} {x : (relativePicardPresheaf f).obj (op T)}
    (hx : relativePicardRankOneNonspecialLocus f x = Set.univ) :
    ∃! D : (relativeEffectiveCartierDegreeSubfunctor f (X.genus k)).toFunctor.obj (op T),
      (abelMap f).app (op T) (ULift.up D.val) = x := by
  obtain ⟨D, hD⟩ := exists_abelClass_eq hx
  refine ⟨D, hD, fun D' hD' ↦ ?_⟩
  exact eq_of_abelClass_eq (Eq.trans hD' hD.symm) (by rw [show abelClass D' = x from hD', hx])

/-- On a smooth proper geometrically connected curve over a field, the rank-one nonspecial locus
of a relative Picard class over any scheme is open. -/
theorem isOpen_relativePicardRankOneNonspecialLocus {T : Over (Spec (.of k))}
    (x : (relativePicardPresheaf f).obj (op T)) :
    IsOpen (relativePicardRankOneNonspecialLocus f x) := by
  refine isOpen_iff_forall_mem_open.mpr fun t ht ↦ ?_
  obtain ⟨U, W, c, D₀, htU, hc, hD₀, -⟩ := exists_chart x ht
  refine ⟨U, fun z hz ↦ ?_, U.isOpen, htU⟩
  have h := congrArg (relativePicardRankOneNonspecialLocus f) hc
  rw [relativePicardRankOneNonspecialLocus_map, relativePicardRankOneNonspecialLocus_map, hD₀,
    Set.preimage_univ] at h
  exact h.ge (Set.mem_univ (⟨z, hz⟩ : U))

end

end TauCeti.AlgebraicGeometry
