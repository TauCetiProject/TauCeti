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
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner

/-!
# Mapping path factorizations for quasicategories

The mapping path object of `f : X ⟶ Y` consists of a vertex `x` and an equivalence
in `Y` starting at `f x`. Forgetting the equivalence is a trivial fibration with a
section given by identity edges. Evaluation at the other endpoint is a categorical
fibration and hits exactly the vertices equivalent to some `f x`.

This is Brown's mapping path construction with the full subcategory of equivalences
as path object. The right mapping space test for `snd f` at two vertices agrees with
the test for `f` at their images under `fst f`.

## References

* K. S. Brown, *Abstract homotopy theory and generalized sheaf cohomology*,
  Trans. Amer. Math. Soc. 186 (1973), p. 421, factorization lemma.
* E. Riehl and D. Verity, *Fibrations and Yoneda's lemma in an ∞-cosmos*,
  Lemma 2.1.6, for the mapping path factorization with a cotensor path object.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Simplicial
  Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

noncomputable section

/-- The mapping path object for a functor of quasicategories, formed using
the full enhanced subcategory of equivalences in the target. -/
def mappingPath (f : X ⟶ Y) : SSet.{u} :=
  pullback f (isom.endpoint Y 0)

namespace mappingPath

variable (f : X ⟶ Y)

/-- Forget the equivalence. -/
def fst : mappingPath f ⟶ X :=
  pullback.fst f (isom.endpoint Y 0)

/-- The equivalence starting at the image of the first projection. -/
def path : mappingPath f ⟶ (isom Y : SSet) :=
  pullback.snd f (isom.endpoint Y 0)

/-- Evaluate at the target of the equivalence. -/
def snd : mappingPath f ⟶ Y :=
  path f ≫ isom.endpoint Y 1

/-- The defining pullback square. -/
theorem isPullback : IsPullback (fst f) (path f) f (isom.endpoint Y 0) :=
  IsPullback.of_hasPullback _ _

@[reassoc]
lemma condition : fst f ≫ f = path f ≫ isom.endpoint Y 0 :=
  (isPullback f).w

@[reassoc (attr := simp)]
lemma path_endpoint_one : path f ≫ isom.endpoint Y 1 = snd f :=
  (rfl)

/-- The section given by identity edges. -/
def ι : X ⟶ mappingPath f :=
  (isPullback f).lift (𝟙 X) (f ≫ Subcomplex.lift _ isom.range_constMaps_le)
    (by simp)

@[reassoc (attr := simp)]
lemma ι_fst : ι f ≫ fst f = 𝟙 X :=
  (isPullback f).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ι_path : ι f ≫ path f = f ≫ Subcomplex.lift _ isom.range_constMaps_le :=
  (isPullback f).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma ι_snd : ι f ≫ snd f = f := by
  rw [← path_endpoint_one, ← Category.assoc, ι_path]
  simp

/-- The projection to the source is a trivial fibration. -/
theorem rlp_fst [Y.Quasicategory] : (monomorphisms SSet.{u}).rlp (fst f) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback f).flip (isom.rlp_endpoint 0)

/-- The image of the second projection on vertices is the essential image. -/
theorem exists_app_snd_iff (f : X ⟶ Y) (y : Y _⦋0⦌) :
    (∃ t : (mappingPath f) _⦋0⦌, (snd f).app _ t = y) ↔
      ∃ (x : X _⦋0⦌) (e : Y.Edge (f.app _ x) y), e.IsEquivalence := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(fst f).app _ t, (isom.exists_vertex_iff _ _).1
      ⟨(path f).app _ t, ?_, ?_⟩⟩
    · exact congrArg (fun g ↦ g.app _ t) (condition f).symm
    · exact congrArg (fun g ↦ g.app _ t) (path_endpoint_one f)
  · rintro ⟨x, e, he⟩
    obtain ⟨v, hv, hv'⟩ := (isom.exists_vertex_iff _ _).2 ⟨e, he⟩
    have w : yonedaEquiv.symm x ≫ f = yonedaEquiv.symm v ≫ isom.endpoint Y 0 := by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hv]
    refine ⟨yonedaEquiv ((isPullback f).lift _ _ w), ?_⟩
    rw [← yonedaEquiv_comp, ← path_endpoint_one, (isPullback f).lift_snd_assoc, yonedaEquiv_comp,
      Equiv.apply_symm_apply, hv']

/-- The second projection is surjective on vertices exactly when the original
functor is essentially surjective. -/
theorem surjective_snd_iff [Y.Quasicategory] (f : X ⟶ Y) :
    Function.Surjective ((snd f).app (op ⦋0⦌)) ↔ (mapHomotopyCategory f).EssSurj := by
  rw [essSurj_mapHomotopyCategory_iff]
  exact forall_congr' (exists_app_snd_iff f)

/-- The second projection is an inner fibration. -/
instance innerFibration_snd {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) :
    InnerFibration (snd f) where
  mem := by
    let t := terminal.from C
    have ht : InnerFibration t :=
      (quasicategory_iff_of_isTerminal t terminalIsTerminal).1 inferInstance
    intro U V j hj
    obtain ⟨k, hk, hk'⟩ := hj
    have hi := innerAnodyneExtensions.horn_ι.{u} hk hk'
    -- Lift the source component through its terminal map.
    have := hi _ (mem_innerFibrations t)
    -- The inclusion of the equivalences is an inner fibration.
    have : InnerFibration (isom D).ι := by rw [isom_def]; infer_instance
    -- Lift the resulting horn into the equivalences.
    have := hi _ (mem_innerFibrations (isom D).ι)
    refine ⟨fun {a b} sq ↦ ?_⟩
    have sq' : CommSq (a ≫ fst f) Λ[_, k].ι t (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    -- Extend the path with the two prescribed endpoints.
    have := hi.rlp_monomorphisms_pre_app D _ (monomorphisms.infer_property ∂Δ[1].ι)
    obtain ⟨d, hd, hd₀, hd₁⟩ := exists_lift_evalAt (i := Λ[_, k].ι)
      (a ≫ path f ≫ (isom D).ι)
      (sq'.lift ≫ f) b
      (by rw [Category.assoc, Category.assoc, sq'.fac_left_assoc, Category.assoc,
        condition, isom.endpoint_def])
      (by rw [Category.assoc, Category.assoc, ← isom.endpoint_def, path_endpoint_one, sq.w])
    have sq'' : CommSq (a ≫ path f) Λ[_, k].ι (isom D).ι d :=
      ⟨by rw [hd, Category.assoc]⟩
    have hw : sq'.lift ≫ f = sq''.lift ≫ isom.endpoint D 0 := by
      rw [isom.endpoint_def, sq''.fac_right_assoc, hd₀]
    refine ⟨⟨{ l := (isPullback f).lift _ _ hw, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (isPullback f).hom_ext
      · rw [Category.assoc, (isPullback f).lift_fst, sq'.fac_left]
      · rw [Category.assoc, (isPullback f).lift_snd, sq''.fac_left]
    · rw [← path_endpoint_one, (isPullback f).lift_snd_assoc, isom.endpoint_def,
        sq''.fac_right_assoc, hd₁]

instance quasicategory [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    Quasicategory (mappingPath f) :=
  quasicategory_of_innerFibration (snd f)

/-- The right mapping space test for the target projection agrees with that for
`f` at the two projected vertices of the source. -/
theorem isWeakHomotopyEquivalence_map_snd_iff [Y.Quasicategory] (f : X ⟶ Y)
    (x y : (mappingPath f) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (snd f)) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.map ((fst f).app _ x) ((fst f).app _ y) f) := by
  have hfst : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (fst f)) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rightMappingSpace.rlp_map (rlp_fst f) x y)
  have he (k : Fin 2) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map ((path f).app _ x) ((path f).app _ y) (isom.endpoint Y k)) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rightMappingSpace.rlp_map (isom.rlp_endpoint k) _ _)
  have hpost (k : Fin 2) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y (path f ≫ isom.endpoint Y k)) ↔
        IsWeakHomotopyEquivalence (rightMappingSpace.map x y (path f)) := by
    rw [rightMappingSpace.map_comp]
    have hk := he k
    exact ⟨fun _ ↦ .of_postcomp _ (rightMappingSpace.map _ _ (isom.endpoint Y k)),
      fun _ ↦ inferInstance⟩
  rw [← path_endpoint_one, hpost 1, ← hpost 0, ← condition, rightMappingSpace.map_comp]
  exact ⟨fun _ ↦ .of_precomp (rightMappingSpace.map x y (fst f)) _, fun _ ↦ inferInstance⟩

/-- The target projection of the mapping path factorization is a categorical
fibration between quasicategories. -/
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
      simp only [e', Edge.map_edge, Edge.mk_edge, Edge.id_edge]
      rw [σ_zero_eq_yonedaEquiv_const, ← yonedaEquiv_comp, (isPullback f).lift_fst]
    · simp only [e', Edge.mk_edge]
      -- Only rewrite the left side, since the source of `e` itself depends on `snd f`.
      conv_lhs => rw [← path_endpoint_one]
      rw [← yonedaEquiv_comp, (isPullback f).lift_snd_assoc, hb₁]
      exact SSet.yonedaEquiv.apply_symm_apply e.edge

end mappingPath

end

end SSet
