/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.Ring.Colimits
import TauCeti.Order.Interval.Set.Directed

/-!
# Limits of affine schemes and colimits of global sections

Over an affine base, any limit of affine schemes in the slice is affine
(`CategoryTheory.Limits.Cone.isAffine_left_of_isLimit`), and so is any product that exists
(`AlgebraicGeometry.isAffine_pi_left`). Over any base, opens of the factors of a finite product
have as their product the intersection of their inverse images
(`AlgebraicGeometry.isLimitFanOpens`). Hence finite intersections of inverse images of affine opens
along morphisms with affine joint morphism are affine
(`AlgebraicGeometry.IsAffineOpen.iInf_preimage`).

Global sections of an affine limit cone form a colimit cocone of rings
(`CategoryTheory.Functor.isColimitΓMapCoconeOfIsLimit`). The comparison between such a cone
and the spectrum of the colimit respects every component. Sections of the pullbacks of one
affine open in an affine-transition inverse limit give a directed ring system; its colimit
is the ring of sections on the corresponding limit open.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

/-- The limit of a diagram of affine schemes over an affine base is affine. -/
lemma CategoryTheory.Limits.Cone.isAffine_left_of_isLimit {X : Scheme.{u}} [IsAffine X]
    {J : Type*} [Category* J] {K : J ⥤ Over X} (c : Cone K) (hc : IsLimit c)
    [∀ j, IsAffine (K.obj j).left] : IsAffine c.pt.left := by
  -- Adjoin the affine base as the terminal vertex of the diagram of schemes.
  have (j : WithTerminal J) : IsAffine ((WithTerminal.liftFromOver.obj K).obj j) := by
    cases j with
    | star => exact inferInstanceAs (IsAffine X)
    | of i => exact inferInstanceAs (IsAffine (K.obj i).left)
  simpa only [WithTerminal.coneEquiv_functor_obj_pt] using
    Scheme.isAffine_of_isLimit (WithTerminal.coneEquiv.functor.obj c)
      (WithTerminal.isLimitEquiv.symm hc)

/-- Any existing product of affine schemes over an affine base is affine. -/
instance AlgebraicGeometry.isAffine_pi_left {X : Scheme.{u}} [IsAffine X] {ι : Type*}
    (V : ι → Over X) [HasProduct V] [∀ i, IsAffine (V i).left] :
    IsAffine (∏ᶜ V).left := by
  have (i : Discrete ι) : IsAffine ((Discrete.functor V).obj i).left :=
    inferInstanceAs (IsAffine (V i.as).left)
  exact Cone.isAffine_left_of_isLimit _ (productIsProduct V)

/-- **Products of opens.** Let `Y i` be finitely many schemes over `S` and let `U i` be an open of
`Y i` for every `i`. The open `⨅ i, (π i)⁻¹ (U i)` of the product `∏ᶜ Y` over `S`, with the
restrictions of the projections `π i`, is the product of the `U i` over `S`. -/
noncomputable def AlgebraicGeometry.isLimitFanOpens {S : Scheme.{u}} {ι : Type*} [Finite ι]
    {Y : ι → Over S} (U : ∀ i, (Y i).left.Opens) :
    IsLimit (Fan.mk (f := fun i ↦ Over.mk ((U i).ι ≫ (Y i).hom))
      (Over.mk ((⨅ i, (Pi.π Y i).left ⁻¹ᵁ U i).ι ≫ (∏ᶜ Y).hom)) fun i ↦
        Over.homMk ((Pi.π Y i).left.resLE (U i) _ (iInf_le _ i)) (by simp [Over.w])) := by
  let W : (∏ᶜ Y).left.Opens := ⨅ i, (Pi.π Y i).left ⁻¹ᵁ U i
  let j (i : ι) : Over.mk ((U i).ι ≫ (Y i).hom) ⟶ Y i := Over.homMk (U i).ι
  let k : Over.mk (W.ι ≫ (∏ᶜ Y).hom) ⟶ ∏ᶜ Y := Over.homMk W.ι
  have (i : ι) : Mono (j i) := Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono (U i).ι))
  have : Mono k := Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono W.ι))
  let c : Fan fun i ↦ Over.mk ((U i).ι ≫ (Y i).hom) :=
    Fan.mk (Over.mk (W.ι ≫ (∏ᶜ Y).hom)) fun i ↦
      Over.homMk ((Pi.π Y i).left.resLE (U i) W (iInf_le _ i)) (by simp [Over.w])
  have hcj (i : ι) : c.proj i ≫ j i = k ≫ Pi.π Y i := Over.OverMorphism.ext (by simp [c, j, k])
  have hπ (s : Fan fun i ↦ Over.mk ((U i).ι ≫ (Y i).hom)) (i : ι) :
      (Pi.lift fun i ↦ s.proj i ≫ j i) ≫ Pi.π Y i = s.proj i ≫ j i := Pi.lift_comp_π _ i
  have hl (s : Fan fun i ↦ Over.mk ((U i).ι ≫ (Y i).hom)) :
      ∃ l : s.pt ⟶ c.pt, l ≫ k = Pi.lift fun i ↦ s.proj i ≫ j i := by
    have hr : Set.range (Pi.lift fun i ↦ s.proj i ≫ j i).left ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_iInf]
      rintro _ ⟨t, rfl⟩
      refine Set.mem_iInter.2 fun i ↦ ?_
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, hπ]
      exact ((s.proj i).left t).property
    exact ⟨Over.homMk (IsOpenImmersion.lift W.ι _ hr) (by simp [c]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac W.ι _ hr)⟩
  choose l hl using hl
  exact Fan.IsLimit.mk c l
    (fun s i ↦ by rw [← cancel_mono (j i), Category.assoc, hcj, reassoc_of% hl, hπ])
    fun s m hm ↦ by
      rw [← cancel_mono k, hl]
      exact Pi.hom_ext _ _ fun i ↦ by rw [Category.assoc, ← hcj, reassoc_of% hm, hπ]

/-- **Intersections of inverse images of affine opens.** Let `f i : X ⟶ Y i` be finitely many
morphisms over an affine scheme `S` whose joint morphism `X ⟶ ∏ᶜ Y` is affine, for instance a closed
immersion. For affine opens `U i` of the schemes `Y i`, the intersection of the inverse images of
the `U i` is an affine open of `X`. -/
theorem AlgebraicGeometry.IsAffineOpen.iInf_preimage {S : Scheme.{u}} [IsAffine S]
    {ι : Type*} [Finite ι] {X : Over S} {Y : ι → Over S} (f : ∀ i, X ⟶ Y i)
    [IsAffineHom (Pi.lift f).left] {U : ∀ i, (Y i).left.Opens} (hU : ∀ i, IsAffineOpen (U i)) :
    IsAffineOpen (⨅ i, (f i).left ⁻¹ᵁ U i) := by
  -- It is the inverse image of an open of the product, which is the product of the `U i`.
  have h : (Pi.lift f).left ⁻¹ᵁ (⨅ i, (Pi.π Y i).left ⁻¹ᵁ U i) = ⨅ i, (f i).left ⁻¹ᵁ U i := by
    ext x
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage]
    simp only [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left,
      Pi.lift_comp_π]
  have (j : Discrete ι) :
      IsAffine ((Discrete.functor fun i ↦ Over.mk ((U i).ι ≫ (Y i).hom)).obj j).left := hU j.as
  have hW : IsAffineOpen (⨅ i, (Pi.π Y i).left ⁻¹ᵁ U i) :=
    Cone.isAffine_left_of_isLimit _ (isLimitFanOpens U)
  exact h ▸ hW.preimage _

namespace CategoryTheory.Functor

/-- Global sections of an affine limit cone form a colimit cocone of rings. -/
noncomputable def isColimitΓMapCoconeOfIsLimit
    {J : Type u} [Category.{u} J] (E : Jᵒᵖ ⥤ Scheme.{u})
    [∀ j, IsAffine (E.obj j)] (c : Cone E) (hc : IsLimit c) :
    IsColimit (Scheme.Γ.mapCocone (coconeRightOpOfCone c)) := by
  have (j : J) : IsAffine (E.rightOp.obj j).unop :=
    inferInstanceAs (IsAffine (E.obj (op j)))
  exact isColimitOfPreserves Scheme.Γ (isColimitCoconeRightOpOfCone E hc)

/-- The limit of any diagram of affine schemes is the spectrum of the colimit
of its rings of global sections, compatibly with every cone projection. -/
theorem exists_isoSpec_colimit_of_isLimit
    {J : Type u} [Category.{u} J] (E : Jᵒᵖ ⥤ Scheme.{u})
    [∀ j, IsAffine (E.obj j)] (c : Cone E) (hc : IsLimit c) :
    ∃ e : c.pt ≅ Spec (colimit (E.rightOp ⋙ Scheme.Γ)), ∀ j : J,
      c.π.app (op j) ≫ (E.obj (op j)).isoSpec.hom =
        e.hom ≫ Spec.map (colimit.ι (E.rightOp ⋙ Scheme.Γ) j) := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  let F := E.rightOp ⋙ Scheme.Γ
  let hΓ := isColimitΓMapCoconeOfIsLimit E c hc
  let eΓ : Γ(c.pt, ⊤) ≅ colimit F :=
    hΓ.coconePointUniqueUpToIso (colimit.isColimit F)
  refine ⟨c.pt.isoSpec ≪≫ Scheme.Spec.mapIso eΓ.symm.op, fun j ↦ ?_⟩
  -- Expose the composite Spec isomorphism to use Spec.map_comp.
  change c.π.app (op j) ≫ (E.obj (op j)).isoSpec.hom =
    (c.pt.isoSpec.hom ≫ Spec.map eΓ.inv) ≫ Spec.map (colimit.ι F j)
  rw [Category.assoc, ← Spec.map_comp]
  have hι := hΓ.comp_coconePointUniqueUpToIso_inv (colimit.isColimit F) j
  -- Expose the sections cocone underlying the transported colimit.
  change colimit.ι F j ≫ eΓ.inv = (c.π.app (op j)).appTop at hι
  rw [hι]
  exact (Scheme.isoSpec_hom_naturality (X := c.pt) (Y := E.obj (op j))
    (c.π.app (op j))).symm

end CategoryTheory.Functor

noncomputable section

namespace CategoryTheory.Functor

private def tailOver {I : Type u} [Preorder I] (i₀ : I) :
    {i : I // i₀ ≤ i}ᵒᵖ ⥤ Over (op i₀) where
  obj i := Over.mk (homOfLE i.unop.property).op
  map f := Over.homMk (homOfLE (leOfHom f.unop)).op (Subsingleton.elim _ _)

private theorem tailOver_initial {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (i₀ : I) : (tailOver i₀).Initial := by
  have : Nonempty I := ⟨i₀⟩
  have : Nonempty {i : I // i₀ ≤ i} := ⟨⟨i₀, le_rfl⟩⟩
  have : IsDirected {i : I // i₀ ≤ i} (· ≤ ·) := inferInstanceAs (IsDirectedOrder (Set.Ici i₀))
  exact Functor.initial_of_exists_of_isCofiltered (tailOver i₀)
    (fun i ↦ ⟨op ⟨i.left.unop, leOfHom i.hom.unop⟩,
      ⟨Over.homMk (𝟙 _) (Subsingleton.elim _ _)⟩⟩)
    (fun {_ _} f g ↦ ⟨_, 𝟙 _, by
      apply Over.OverMorphism.ext
      apply Subsingleton.elim⟩)

private theorem tail_opens_comparison
    {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u})
    (c : Cone D) (i₀ : I) (W : (D.obj (op i₀)).Opens) :
    let J := {i : I // i₀ ≤ i}
    let o : J := ⟨i₀, le_rfl⟩
    let K := tailOver i₀
    let E := K ⋙ opensDiagram D (op i₀) W
    let cE := (opensCone D c (op i₀) W).whisker K
    ∃ q : E.obj (op o) ≅ W.toScheme,
      -- The explicit order type selects the tail category, rather than I.
      (∀ i : J, E.map (homOfLE (show o ≤ i from i.property)).op ≫ q.hom =
        (D.map (homOfLE i.property).op).resLE W _ le_rfl) ∧
      cE.π.app (op o) ≫ q.hom = (c.π.app (op i₀)).resLE W _ le_rfl := by
  dsimp only
  let o : {i : I // i₀ ≤ i} := ⟨i₀, le_rfl⟩
  have h₀ : D.map (homOfLE o.property).op ⁻¹ᵁ W = W := by
    have : (homOfLE o.property).op = 𝟙 (op i₀) := Subsingleton.elim _ _
    rw [this, D.map_id]
    rfl
  refine ⟨(D.obj (op i₀)).isoOfEq h₀, ?_, ?_⟩
  · intro i
    -- Expose opensDiagram so restriction composition can be checked after the inclusion.
    change (D.map (homOfLE i.property).op).resLE
      (D.map (homOfLE o.property).op ⁻¹ᵁ W) (D.map (homOfLE i.property).op ⁻¹ᵁ W)
      (by simp [o]) ≫ ((D.obj (op i₀)).isoOfEq h₀).hom =
      (D.map (homOfLE i.property).op).resLE W _ le_rfl
    rw [← cancel_mono W.ι]
    simp only [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.resLE_comp_ι]
  -- Expose opensCone so its component can be compared after the inclusion.
  · change (c.π.app (op i₀)).resLE _ _ _ ≫ ((D.obj (op i₀)).isoOfEq h₀).hom = _
    rw [← cancel_mono W.ι]
    simp only [Category.assoc, Scheme.isoOfEq_hom_ι]
    calc
      _ = (c.π.app (op i₀) ⁻¹ᵁ W).ι ≫ c.π.app (op i₀) :=
        Scheme.Hom.resLE_comp_ι _ _
      _ = _ := (Scheme.Hom.resLE_comp_ι _ _).symm

/-- Global sections of pulled-back affine opens give a directed ring-colimit presentation. -/
theorem exists_affineOpen_directedRingSystem
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (W : (D.obj (op i₀)).Opens) (hW : IsAffineOpen W) :
    ∃ (F : {i : I // i₀ ≤ i} ⥤ CommRingCat.{u})
      (e0 : W.toScheme ≅ Spec (F.obj ⟨i₀, le_rfl⟩)),
      (∀ i : {i : I // i₀ ≤ i},
        ∃ e : (D.map (homOfLE i.property).op ⁻¹ᵁ W).toScheme ≅ Spec (F.obj i),
          (D.map (homOfLE i.property).op).resLE W _ le_rfl ≫ e0.hom =
            e.hom ≫ Spec.map (F.map (homOfLE i.property))) ∧
      ∃ eL : (c.π.app (op i₀) ⁻¹ᵁ W).toScheme ≅ Spec (colimit F),
        (c.π.app (op i₀)).resLE W _ le_rfl ≫ e0.hom =
          eL.hom ≫ Spec.map (colimit.ι F ⟨i₀, le_rfl⟩) := by
  classical
  let : Nonempty I := ⟨i₀⟩
  let J := {i : I // i₀ ≤ i}
  let o : J := ⟨i₀, le_rfl⟩
  let : Nonempty J := ⟨o⟩
  let : IsDirected J (· ≤ ·) := inferInstanceAs (IsDirectedOrder (Set.Ici i₀))
  let K : Jᵒᵖ ⥤ Over (op i₀) := tailOver i₀
  let : K.Initial := tailOver_initial i₀
  let E := K ⋙ opensDiagram D (op i₀) W
  let cE : Cone E := (opensCone D c (op i₀) W).whisker K
  have hE : IsLimit cE :=
    (Functor.Initial.isLimitWhiskerEquiv K _).symm (isLimitOpensCone D c hc (op i₀) W)
  let (i : Jᵒᵖ) : IsAffine (E.obj i) := hW.preimage (D.map (homOfLE i.unop.property).op)
  let : IsAffine cE.pt := Scheme.isAffine_of_isLimit cE hE
  let F : J ⥤ CommRingCat := E.rightOp ⋙ Scheme.Γ
  let (i : J) : IsAffine (E.rightOp.obj i).unop := inferInstanceAs (IsAffine (E.obj (op i)))
  obtain ⟨q, hqstage, hqlim⟩ := tail_opens_comparison D c i₀ W
  let e0 : W.toScheme ≅ Spec (F.obj o) := q.symm ≪≫ (E.obj (op o)).isoSpec
  refine ⟨F, e0, ?_, ?_⟩
  · intro i
    refine ⟨(E.obj (op i)).isoSpec, ?_⟩
    -- Expose opensDiagram so restriction composition can be checked after the inclusion.
    change (D.map (homOfLE i.property).op).resLE W _ le_rfl ≫
      (q.inv ≫ (E.obj (op o)).isoSpec.hom) = _
    rw [← hqstage i]
    -- Expose the chosen e0 composite to cancel the comparison isomorphism.
    change (E.map (homOfLE (show o ≤ i from i.property)).op ≫ q.hom) ≫
      (q.inv ≫ (E.obj (op o)).isoSpec.hom) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (Scheme.isoSpec_hom_naturality (E.map (homOfLE i.property).op)).symm
  · obtain ⟨eL, heL⟩ := CategoryTheory.Functor.exists_isoSpec_colimit_of_isLimit E cE hE
    refine ⟨eL, ?_⟩
    -- Expose the chosen e0 composite before using the cone comparison.
    change (c.π.app (op i₀)).resLE W _ le_rfl ≫
      (q.inv ≫ (E.obj (op o)).isoSpec.hom) = _
    rw [← hqlim]
    -- Expose e0 after the cone comparison to cancel the comparison isomorphism.
    change (cE.π.app (op o) ≫ q.hom) ≫ (q.inv ≫ (E.obj (op o)).isoSpec.hom) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact heL o


end CategoryTheory.Functor
