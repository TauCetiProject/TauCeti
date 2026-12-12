/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Mapping path factorizations for quasicategories

The mapping path object of `f : X ⟶ Y` consists of a vertex `x` and an equivalence
in `Y` starting at `f x`. Forgetting the equivalence is a trivial fibration with a
section given by identity edges. Evaluation at the other endpoint is a categorical
fibration and hits exactly the vertices equivalent to some `f x`.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Simplicial
  Opposite

universe u

namespace SSet

variable {X Y A B : SSet.{u}}

noncomputable section

/-- Evaluation of an equivalence at either endpoint. -/
@[expose]
def isom.endpoint (Y : SSet.{u}) (k : Fin 2) : (isom Y : SSet) ⟶ Y :=
  (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm k) Y

/-- The mapping path object for a functor of quasicategories, formed using
the full enhanced subcategory of equivalences in the target. -/
@[expose]
def mappingPath (f : X ⟶ Y) : SSet.{u} :=
  pullback f (isom.endpoint Y 0)

namespace mappingPath

variable (f : X ⟶ Y)

/-- Forget the equivalence. -/
@[expose]
def fst : mappingPath f ⟶ X :=
  pullback.fst f (isom.endpoint Y 0)

/-- The equivalence starting at the image of the first projection. -/
@[expose]
def path : mappingPath f ⟶ (isom Y : SSet) :=
  pullback.snd f (isom.endpoint Y 0)

/-- Evaluate at the target of the equivalence. -/
@[expose]
def snd : mappingPath f ⟶ Y :=
  path f ≫ isom.endpoint Y 1

/-- The defining pullback square. -/
theorem isPullback : IsPullback (fst f) (path f) f (isom.endpoint Y 0) :=
  IsPullback.of_hasPullback _ _

/-- The section given by identity edges. -/
@[expose]
def ι : X ⟶ mappingPath f :=
  (isPullback f).lift (𝟙 X) (f ≫ Subcomplex.lift _ isom.range_constMaps_le)
    (by simp [isom.endpoint])

@[reassoc (attr := simp)]
lemma ι_fst : ι f ≫ fst f = 𝟙 X :=
  (isPullback f).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ι_path : ι f ≫ path f = f ≫ Subcomplex.lift _ isom.range_constMaps_le :=
  (isPullback f).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma ι_snd : ι f ≫ snd f = f := by
  simp [snd, isom.endpoint]

/-- The projection to the source is a trivial fibration. -/
theorem rlp_fst [Y.Quasicategory] : (monomorphisms SSet.{u}).rlp (fst f) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback f).flip (isom.rlp_evalAt 0)

end mappingPath

/-- An edge determines a vertex of the quasicategory of equivalences precisely
when its representing map factors through the core. -/
theorem isom.range_ihomObj₀Equiv_le_core_iff (v : ((ihom Δ[1]).obj Y) _⦋0⦌) :
    Subcomplex.range (ihomObj₀Equiv Δ[1] Y v) ≤ Y.core ↔ v ∈ (isom Y).obj (op ⦋0⦌) := by
  have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
    ext i
    fin_cases i <;> rfl
  rw [range_le_core_iff_isEquivalence_yonedaEquiv, mem_isom_obj_zero_iff, h,
    ← yonedaEquiv_comp, Category.id_comp]

/-- The vertices of the quasicategory of equivalences above fixed endpoints
are precisely equivalence edges with those endpoints. -/
theorem isom.exists_vertex_iff (x y : Y _⦋0⦌) :
    (∃ v : (isom Y : SSet) _⦋0⦌,
      (isom.endpoint Y 0).app _ v = x ∧ (isom.endpoint Y 1).app _ v = y) ↔
      ∃ e : Y.Edge x y, e.IsEquivalence := by
  constructor
  · rintro ⟨⟨v, hv⟩, rfl, rfl⟩
    obtain ⟨φ, rfl⟩ := (ihomObj₀Equiv Δ[1] Y).symm.surjective v
    let e := Edge.mk' (yonedaEquiv φ)
    have he : e.IsEquivalence := by
      rwa [← isom.range_ihomObj₀Equiv_le_core_iff, Equiv.apply_symm_apply,
        range_le_core_iff_isEquivalence_yonedaEquiv] at hv
    have e₀ := e.yonedaEquiv_symm_edge_app_zero
    have e₁ := e.yonedaEquiv_symm_edge_app_one
    simp only [e, Edge.mk'_edge, Equiv.symm_apply_apply] at e₀ e₁
    exact ⟨e.ofEq (e₀.symm.trans (evalAt_app_ihomObj₀Equiv_symm _ φ).symm)
      (e₁.symm.trans (evalAt_app_ihomObj₀Equiv_symm _ φ).symm),
      (Edge.isEquivalence_ofEq_iff _ _).2 he⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨(ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge), ?_⟩, ?_, ?_⟩
    · rw [← isom.range_ihomObj₀Equiv_le_core_iff, Equiv.apply_symm_apply,
        range_le_core_iff_isEquivalence_yonedaEquiv, Equiv.apply_symm_apply]
      exact (Edge.isEquivalence_mk'_edge_iff e).2 he
    · exact (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_zero
    · exact (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_one

namespace mappingPath

/-- The image of the second projection on vertices is the essential image. -/
theorem exists_app_snd_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (∃ t : (mappingPath f) _⦋0⦌, (snd f).app _ t = y) ↔
      ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(fst f).app _ t, (isom.exists_vertex_iff _ _).1
      ⟨(path f).app _ t, ?_, rfl⟩⟩
    exact congrArg (fun g ↦ g.app _ t) (isPullback f).w.symm
  · rintro ⟨x, e, he⟩
    obtain ⟨v, hv, hv'⟩ := (isom.exists_vertex_iff _ _).2 ⟨e, he⟩
    have w : yonedaEquiv.symm x ≫ f = yonedaEquiv.symm v ≫ isom.endpoint Y 0 := by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hv]
    refine ⟨yonedaEquiv ((isPullback f).lift _ _ w), ?_⟩
    rw [← yonedaEquiv_comp, snd, (isPullback f).lift_snd_assoc, yonedaEquiv_comp,
      Equiv.apply_symm_apply, hv']

/-- The second projection is surjective on vertices exactly when the original
functor is essentially surjective. -/
theorem surjective_snd_iff [Y.Quasicategory] (f : X ⟶ Y) :
    Function.Surjective ((snd f).app (op ⦋0⦌)) ↔ (mapHomotopyCategory f).EssSurj := by
  rw [essSurj_mapHomotopyCategory_iff]
  exact forall_congr' (exists_app_snd_iff f)

end mappingPath

/-- Extending a family of edges with prescribed endpoints amounts by adjunction
to lifting a 1-simplex of the internal hom with prescribed boundary. -/
theorem exists_lift_evalAt {i : A ⟶ B} [HasLiftingProperty ∂Δ[1].ι ((pre i).app Y)]
    (a : A ⟶ (ihom Δ[1]).obj Y) (f g : B ⟶ Y)
    (hf : a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y = i ≫ f)
    (hg : a ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y = i ≫ g) :
    ∃ b : B ⟶ (ihom Δ[1]).obj Y, i ≫ b = a ∧
      b ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y = f ∧
      b ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y = g := by
  let v := (ihomObj₀Equiv B Y).symm
  let u := ihomSwapEquiv Δ[1] A Y a
  let t := boundary.descOne (v f) (v g)
  have sq : CommSq t ∂Δ[1].ι ((pre i).app Y) u := by
    refine ⟨boundary.hom_ext fun j ↦ ?_⟩
    rw [boundary.ι_ι_assoc]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> decide
    · rw [stdSimplex.δ_zero_eq_const, const_comp]
      simp only [t, boundary.ι_descOne_assoc, Matrix.cons_val_zero, const_comp,
        v, pre_app_app_ihomObj₀Equiv_symm]
      congr 1
      apply (ihomObj₀Equiv A Y).injective
      simpa only [u, ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply] using hg.symm
    · rw [stdSimplex.δ_one_eq_const, const_comp]
      simp only [t, boundary.ι_descOne_assoc, Matrix.cons_val_one, Matrix.cons_val_zero,
        const_comp, v, pre_app_app_ihomObj₀Equiv_symm]
      congr 1
      apply (ihomObj₀Equiv A Y).injective
      simpa only [u, ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply] using hf.symm
  refine ⟨ihomSwapEquiv B Δ[1] Y sq.lift, ?_, ?_, ?_⟩
  · rw [← ihomSwapEquiv_comp_pre_app, sq.fac_right, ← ihomSwapEquiv_symm]
    exact Equiv.symm_apply_apply _ _
  · rw [ihomSwapEquiv_evalAt]
    have h := congrArg (fun z ↦ yonedaEquiv (boundary.ι 1 ≫ z)) sq.fac_left
    simp only [boundary.ι_ι_assoc, t, boundary.ι_descOne, Matrix.cons_val_one, Matrix.cons_val_zero,
      stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at h
    rw [h, Equiv.apply_symm_apply]
  · rw [ihomSwapEquiv_evalAt]
    have h := congrArg (fun z ↦ yonedaEquiv (boundary.ι 0 ≫ z)) sq.fac_left
    simp only [boundary.ι_ι_assoc, t, boundary.ι_descOne, Matrix.cons_val_zero,
      stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h
    rw [h, Equiv.apply_symm_apply]

namespace mappingPath

/-- The second projection is an inner fibration. -/
instance innerFibration_snd {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    InnerFibration (snd f) where
  mem := by
    let t := terminal.from C
    have : InnerFibration t :=
      (quasicategory_iff_of_isTerminal t terminalIsTerminal).1 inferInstance
    intro U V j hj
    obtain ⟨k, hk, hk'⟩ := hj
    have hi := innerAnodyneExtensions.horn_ι.{u} hk hk'
    have := hi _ (mem_innerFibrations t)
    have : InnerFibration (isom D).ι := by rw [isom_def]; infer_instance
    have := hi _ (mem_innerFibrations (isom D).ι)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq (a ≫ fst f) Λ[_, k].ι t (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    have := hi.rlp_monomorphisms_pre_app D _ (monomorphisms.infer_property ∂Δ[1].ι)
    obtain ⟨d, hd, hd₀, hd₁⟩ := exists_lift_evalAt (i := Λ[_, k].ι)
      (a ≫ path f ≫ (isom D).ι)
      (sq'.lift ≫ f) b
      (by rw [Category.assoc, Category.assoc, sq'.fac_left_assoc, Category.assoc,
        (isPullback f).w]; rfl)
      (by rw [Category.assoc, Category.assoc]; exact sq.w)
    have sq'' : CommSq (a ≫ path f) Λ[_, k].ι (isom D).ι d :=
      ⟨by rw [hd, Category.assoc]⟩
    have hw : sq'.lift ≫ f = sq''.lift ≫ isom.endpoint D 0 := by
      rw [isom.endpoint, sq''.fac_right_assoc, hd₀]
    refine ⟨⟨{ l := (isPullback f).lift _ _ hw, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (isPullback f).hom_ext
      · rw [Category.assoc, (isPullback f).lift_fst, sq'.fac_left]
      · rw [Category.assoc, (isPullback f).lift_snd, sq''.fac_left]
    · rw [snd, (isPullback f).lift_snd_assoc, isom.endpoint, sq''.fac_right_assoc, hd₁]

instance quasicategory [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    Quasicategory (mappingPath f) :=
  quasicategory_of_innerFibration (snd f)

end mappingPath

namespace mappingPath

/-- Weak homotopy equivalences on right mapping spaces pass from `f` to the
second projection. The comparison factors through the two evaluations of the
equivalence associated to a point of the mapping path object. -/
theorem isWeakHomotopyEquivalence_map_snd [Y.Quasicategory] (f : X ⟶ Y)
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y f))
    (x y : (mappingPath f) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (snd f)) := by
  have hfst : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (fst f)) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rightMappingSpace.rlp_map (rlp_fst f) x y)
  have he (k : Fin 2) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map ((path f).app _ x) ((path f).app _ y) (isom.endpoint Y k)) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rightMappingSpace.rlp_map (isom.rlp_evalAt k) _ _)
  have hp : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (path f)) := by
    have H : IsWeakHomotopyEquivalence
        (rightMappingSpace.map x y (path f ≫ isom.endpoint Y 0)) := by
      rw [← (isPullback f).w, rightMappingSpace.map_comp]
      have := h ((fst f).app _ x) ((fst f).app _ y)
      infer_instance
    rw [rightMappingSpace.map_comp] at H
    have := he 0
    exact IsWeakHomotopyEquivalence.of_postcomp _
      (rightMappingSpace.map ((path f).app _ x) ((path f).app _ y) (isom.endpoint Y 0))
  rw [snd, rightMappingSpace.map_comp]
  have := he 1
  infer_instance

end mappingPath

/-- Edges valued in the core determine families of equivalences. -/
theorem isom.range_ihom_map_core_ι (Y : SSet.{u}) :
    Subcomplex.range ((ihom Δ[1]).map Y.core.ι) ≤ isom Y := by
  apply (range_le_isom_iff _).2
  intro v
  rw [ihomObj₀Equiv_ihom_map_app]
  let w := (ihomObj₀Equiv Δ[1] _ v).app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _))
  exact (Edge.isEquivalence_iff_of_edge_eq rfl).1
    ((core.isEquivalence (Edge.mk' w)).map Y.core.ι)

/-- The path induced by a core-valued family evaluates in the ambient simplicial set. -/
lemma isom.lift_evalAt_core (Y : SSet.{u}) (k : Fin 2) :
    Subcomplex.lift _ (isom.range_ihom_map_core_ι Y) ≫ isom.endpoint Y k =
      evalAt (stdSimplex.obj₀Equiv.symm k) (Y.core : SSet) ≫ Y.core.ι := by
  rw [isom.endpoint, Subcomplex.lift_ι_assoc]
  have h := curry_evalAt (stdSimplex.obj₀Equiv.symm k)
    (uncurry (𝟙 ((ihom Δ[1]).obj (Y.core : SSet))) ≫ Y.core.ι)
  rw [curry_natural_right, curry_uncurry, Category.id_comp,
    ← Category.assoc, ← curry_evalAt, curry_uncurry, Category.id_comp] at h
  exact h

/-- An equivalence out of the endpoint of a path lifts to a square of
equivalences whose other vertical edge is the identity. -/
theorem isom.exists_lift_endpoint_one [KanComplex (Y.core : SSet)]
    (v : (isom Y : SSet) _⦋0⦌)
    {y : Y _⦋0⦌} (e : Y.Edge ((isom.endpoint Y 1).app _ v) y) (he : e.IsEquivalence) :
    ∃ b : Δ[1] ⟶ (isom Y : SSet), stdSimplex.δ 1 ≫ b = const v ∧
      b ≫ isom.endpoint Y 0 = const ((isom.endpoint Y 0).app _ v) ∧
      b ≫ isom.endpoint Y 1 = yonedaEquiv.symm e.edge := by
  let g := ihomObj₀Equiv Δ[1] Y v.val
  have hg : Subcomplex.range g ≤ Y.core :=
    (isom.range_ihomObj₀Equiv_le_core_iff _).2 v.property
  let G := Subcomplex.lift g hg
  let E := Subcomplex.lift (yonedaEquiv.symm e.edge)
    ((range_le_core_iff_isEquivalence_yonedaEquiv _).2
      (by rw [Equiv.apply_symm_apply]; exact (Edge.isEquivalence_mk'_edge_iff _).2 he))
  have hG (k : Fin 2) : Y.core.ι.app _ (G.app _ (stdSimplex.obj₀Equiv.symm k)) =
      (isom.endpoint Y k).app _ v := by
    change g.app _ _ = (evalAt _ Y).app _ v.val
    rw [← evalAt_app_ihomObj₀Equiv_symm _ g]
    rw [show (ihomObj₀Equiv _ _).symm g = v.val from Equiv.symm_apply_apply _ _]
  have := rlp_monomorphisms_pre_app (anodyneExtensions_δ 1) (Y.core : SSet)
    _ (monomorphisms.infer_property ∂Δ[1].ι)
  obtain ⟨B, hB, h₀, h₁⟩ := exists_lift_evalAt (i := stdSimplex.δ 1)
    (const ((ihomObj₀Equiv _ _).symm G)) (const (G.app _ (stdSimplex.obj₀Equiv.symm 0))) E
    (by rw [const_comp, evalAt_app_ihomObj₀Equiv_symm, comp_const])
    (by rw [const_comp, evalAt_app_ihomObj₀Equiv_symm, ← cancel_mono Y.core.ι,
      const_comp, hG, Category.assoc, Subcomplex.lift_ι,
      stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero])
  refine ⟨B ≫ Subcomplex.lift _ (isom.range_ihom_map_core_ι Y), ?_, ?_, ?_⟩
  · rw [← cancel_mono (isom Y).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, hB, const_comp, const_comp]
    congr 1
    apply (ihomObj₀Equiv _ _).injective
    rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Subcomplex.lift_ι]
    rfl
  · rw [Category.assoc, isom.lift_evalAt_core,
      ← Category.assoc, h₀, const_comp, hG]
  · rw [Category.assoc, isom.lift_evalAt_core,
      ← Category.assoc, h₁, Subcomplex.lift_ι]

namespace mappingPath

/-- The target projection of the mapping path factorization is a categorical
fibration. Equivalences lift with the source object held constant. -/
instance categoricalFibration_snd [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    CategoricalFibration (snd f) where
  exists_isEquivalence_lift t y e he := by
    obtain ⟨b, hb, hb₀, hb₁⟩ :=
      isom.exists_lift_endpoint_one ((path f).app _ t) e he
    have hw : const ((fst f).app _ t) ≫ f = b ≫ isom.endpoint Y 0 := by
      rw [const_comp, hb₀]
      exact congrArg (fun m ↦ const (X := Δ[1]) (m.app _ t)) (isPullback f).w
    let d := (isPullback f).lift _ _ hw
    have hd : stdSimplex.δ 1 ≫ d = const t := by
      apply (isPullback f).hom_ext
      · rw [Category.assoc, (isPullback f).lift_fst, comp_const, const_comp]
      · rw [Category.assoc, (isPullback f).lift_snd, hb, const_comp]
    let e' : Edge t _ := Edge.mk (yonedaEquiv d)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hd, yonedaEquiv_const]) rfl
    refine ⟨_, e', ?_, ?_⟩
    · have := IsFullyFaithful.of_rlp_monomorphisms (rlp_fst f)
      rw [← Edge.isEquivalence_map_iff_of_isFullyFaithful (fst f)]
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id ((fst f).app _ t))
      change (Edge.id _).edge = (fst f).app _ (yonedaEquiv d)
      rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const, ← yonedaEquiv_comp, (isPullback f).lift_fst]
    · change (snd f).app _ (yonedaEquiv d) = _
      change (path f ≫ isom.endpoint Y 1).app _ (yonedaEquiv d) = _
      rw [← yonedaEquiv_comp, (isPullback f).lift_snd_assoc, hb₁, Equiv.apply_symm_apply]
      rfl

end mappingPath

end

end SSet
