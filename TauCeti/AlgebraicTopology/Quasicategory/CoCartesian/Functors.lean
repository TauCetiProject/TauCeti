/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Composition

/-!
# Relative functors preserving coCartesian edges

For maps `p : X ⟶ B` and `q : Y ⟶ B`, `SSet.coCartesianFunctors p q` is the full
subcomplex of `Fun_B(X, Y)` spanned by functors preserving coCartesian edges. When `q` is
an inner fibration it is a quasicategory. Its higher simplices are relative families whose
functors at parameter vertices preserve coCartesian edges; no preservation condition is
imposed on transformation edges.

Composition and units restrict from relative internal homs. The case with source `𝟙 B`
recovers `SSet.coCartesianSections q`.

The vertices of `SSet.coCartesianFunctors p q` are the coCartesian functors
`SSet.CoCartesianFunctor p q`: maps over `B` sending `p`-coCartesian edges to `q`-coCartesian
edges, with their identities, composites and induced maps of fibres. Over the nerve of the category
of finite pointed sets they are the symmetric monoidal functors.

A map over `B` commutes with coCartesian transport along an edge `e` of `B`, up to natural
equivalence, as soon as it preserves the coCartesian edges lying over `e`
(`SSet.CoCartesianTransport.exists_isEquivalence_fiberMap`). Hence it commutes with the maps to
products of fibres defined by a family of transports
(`SSet.CoCartesianTransport.exists_isEquivalence_piFunctor_fiberMap`). Both apply to maps which
preserve only some coCartesian edges, such as lax monoidal functors, and in particular to
coCartesian functors.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3 (marked mapping objects) and
  Corollary 3.3.3.2 (the coCartesian dual for sections).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

universe u v

namespace SSet

variable {B X Y Z W : SSet.{u}} (p : X ⟶ B) (q : Y ⟶ B) (r : Z ⟶ B) (s : W ⟶ B)

/-- The relative functors which preserve coCartesian edges, as a full subcomplex. -/
def coCartesianFunctors : (ihomOver q p : SSet).Subcomplex :=
  (ihomOver q p : SSet).fullEnhancedSubcategory fun f ↦
    ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
      (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q

/-- The full-subcategory presentation of relative coCartesian functors. -/
lemma coCartesianFunctors_eq_fullEnhancedSubcategory :
    coCartesianFunctors p q = (ihomOver q p : SSet).fullEnhancedSubcategory
      (fun f ↦ ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q) :=
  (rfl)

variable {p q r s}

/-- Membership of a vertex means preservation of coCartesian edges. -/
@[simp]
lemma mem_coCartesianFunctors_obj_zero_iff (f : (ihomOver q p : SSet) _⦋0⦌) :
    f ∈ (coCartesianFunctors p q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_zero_iff]

/-- Preservation for a family is tested only at parameter vertices. -/
@[simp low]
lemma mem_coCartesianFunctors_obj_iff {n : ℕ} (f : (ihomOver q p : SSet) _⦋n⦌) :
    f ∈ (coCartesianFunctors p q).obj (op ⦋n⦌) ↔
      ∀ (i : Fin (n + 1)) ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv ((ihomOver q p : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op f)).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- A family of relative functors factors through the preserving functors exactly when
it preserves coCartesian edges at each parameter vertex. -/
@[simp]
lemma range_le_coCartesianFunctors_iff {P : SSet.{u}} (f : P ⟶ ihomOver q p) :
    Subcomplex.range f ≤ coCartesianFunctors p q ↔
      ∀ a : P _⦋0⦌, ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map (ihomOver.obj₀Equiv (f.app _ a)).val).IsCoCartesian q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]

namespace coCartesianFunctors

/-- The inclusion of the preserving functors is fully faithful. -/
instance isFullyFaithful_ι : IsFullyFaithful (coCartesianFunctors p q).ι :=
  inferInstanceAs (IsFullyFaithful ((ihomOver q p : SSet).fullEnhancedSubcategory _).ι)

/-- The inclusion of the preserving functors is an inner fibration. -/
instance innerFibration_ι : InnerFibration (coCartesianFunctors p q).ι :=
  inferInstanceAs (InnerFibration ((ihomOver q p : SSet).fullEnhancedSubcategory _).ι)

/-- The relative coCartesian functors into an inner fibration form a quasicategory. -/
instance quasicategory [InnerFibration q] : Quasicategory (coCartesianFunctors p q : SSet) :=
  inferInstanceAs (Quasicategory ((ihomOver q p : SSet).fullEnhancedSubcategory _ : SSet))

/-- Vertices are maps over the base which preserve coCartesian edges. -/
def obj₀Equiv :
    (coCartesianFunctors p q : SSet) _⦋0⦌ ≃
      {f : {f : X ⟶ Y // f ≫ q = p} //
        ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
          (e.map f.val).IsCoCartesian q} :=
  (fullEnhancedSubcategory.verticesEquiv _).trans
    ((ihomOver.obj₀Equiv (p := q) (f := p)).subtypeEquiv (fun _ ↦ Iff.rfl))

/-- The underlying relative map of a preserving functor. -/
@[simp]
lemma obj₀Equiv_apply_val (f : (coCartesianFunctors p q : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f).val = ihomOver.obj₀Equiv f.val :=
  congrArg (ihomOver.obj₀Equiv (p := q) (f := p))
    (fullEnhancedSubcategory.verticesEquiv_apply_coe _ _)

/-- A map over the base preserving coCartesian edges gives its corresponding vertex. -/
@[simp]
lemma obj₀Equiv_symm_apply_val
    (f : {f : {f : X ⟶ Y // f ≫ q = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        (e.map f.val).IsCoCartesian q}) :
    dsimp% (obj₀Equiv.symm f).val = ihomOver.obj₀Equiv.symm f.val :=
  fullEnhancedSubcategory.verticesEquiv_symm_apply_coe _ _

/-- The underlying relative functor of a vertex preserves coCartesian edges. -/
lemma isCoCartesian_map (f : (coCartesianFunctors p q : SSet) _⦋0⦌)
    {x y : X _⦋0⦌} (e : Edge x y) (he : e.IsCoCartesian p) :
    (e.map (ihomOver.obj₀Equiv f.val).val).IsCoCartesian q :=
  (mem_coCartesianFunctors_obj_zero_iff f.val).1 f.property e he

/-- The identity functor preserves coCartesian edges. -/
def id (p : X ⟶ B) : 𝟙_ SSet.{u} ⟶ coCartesianFunctors p p :=
  Subcomplex.lift (ihomOver.id p) ((range_le_coCartesianFunctors_iff _).2 fun a _ _ e he ↦ by
    rw [ihomOver.obj₀Equiv_id_app_coe]
    exact he.of_edge_eq (by simp))

/-- Forgetting preservation sends the unit to the relative identity. -/
@[reassoc (attr := simp)]
lemma id_ι (p : X ⟶ B) : id p ≫ (coCartesianFunctors p p).ι = ihomOver.id p :=
  Subcomplex.lift_ι _ _

/-- Composition of relative coCartesian functors, including parameter families. -/
def comp (p : X ⟶ B) (q : Y ⟶ B) (r : Z ⟶ B) :
    (coCartesianFunctors p q : SSet) ⊗ (coCartesianFunctors q r : SSet) ⟶
      coCartesianFunctors p r :=
  Subcomplex.lift
    (ihomOver.compHom (fst _ _ ≫ (coCartesianFunctors p q).ι)
      (snd _ _ ≫ (coCartesianFunctors q r).ι))
    ((range_le_coCartesianFunctors_iff _).2 fun a _ _ e he ↦ by
      rw [ihomOver.obj₀Equiv_compHom_app_coe]
      exact (isCoCartesian_map
        ((snd (coCartesianFunctors p q : SSet) (coCartesianFunctors q r : SSet)).app _ a) _
        (isCoCartesian_map
          ((fst (coCartesianFunctors p q : SSet) (coCartesianFunctors q r : SSet)).app _ a)
          e he)).of_edge_eq (by
            simp only [Edge.map_edge, NatTrans.comp_app_apply, Subfunctor.ι_app,
              TypeCat.hom_ofHom, TypeCat.Fun.mk_apply]))

/-- The preserving composition is induced by relative simplicial composition. -/
@[reassoc (attr := simp)]
lemma comp_ι (p : X ⟶ B) (q : Y ⟶ B) (r : Z ⟶ B) :
    comp p q r ≫ (coCartesianFunctors p r).ι =
      ((coCartesianFunctors p q).ι ⊗ₘ (coCartesianFunctors q r).ι) ≫
        ihomOver.comp p q r := by
  rw [comp, Subcomplex.lift_ι, ← lift_fst_comp_snd_comp, ihomOver.lift_comp]

/-- Left unit law for relative coCartesian functors. -/
@[reassoc (attr := simp)]
lemma id_comp (p : X ⟶ B) (q : Y ⟶ B) :
    (λ_ (coCartesianFunctors p q : SSet)).inv ≫ id p ▷ _ ≫ comp p p q = 𝟙 _ := by
  rw [← cancel_mono (coCartesianFunctors p q).ι]
  simp only [Category.assoc, comp_ι, tensorHom_def_assoc, ← comp_whiskerRight_assoc, id_ι]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    ihomOver.id_comp, Category.comp_id, Category.id_comp]

/-- Right unit law for relative coCartesian functors. -/
@[reassoc (attr := simp)]
lemma comp_id (p : X ⟶ B) (q : Y ⟶ B) :
    (ρ_ (coCartesianFunctors p q : SSet)).inv ≫ _ ◁ id q ≫ comp p q q = 𝟙 _ := by
  rw [← cancel_mono (coCartesianFunctors p q).ι]
  simp only [Category.assoc, comp_ι, tensorHom_def_assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, id_ι,
    ← rightUnitor_inv_naturality_assoc, ihomOver.comp_id,
    Category.comp_id, Category.id_comp]

/-- Associativity of composition of relative coCartesian functors. -/
@[reassoc]
lemma assoc (p : X ⟶ B) (q : Y ⟶ B) (r : Z ⟶ B) (s : W ⟶ B) :
    (α_ (coCartesianFunctors p q : SSet) (coCartesianFunctors q r : SSet)
      (coCartesianFunctors r s : SSet)).inv ≫ comp p q r ▷ _ ≫ comp p r s =
        _ ◁ comp q r s ≫ comp p q s := by
  rw [← cancel_mono (coCartesianFunctors p s).ι]
  simp [comp, ihomOver.comp_compHom, ihomOver.compHom_assoc]

end coCartesianFunctors

/-- Functors from the base itself preserving coCartesian edges are exactly coCartesian
sections: every edge is coCartesian over the identity. -/
@[simp]
lemma coCartesianFunctors_id_left (q : Y ⟶ B) :
    coCartesianFunctors (𝟙 B) q = coCartesianSections q := by
  rw [coCartesianFunctors_eq_fullEnhancedSubcategory,
    coCartesianSections_eq_fullEnhancedSubcategory]
  congr 1
  funext f
  exact propext ⟨fun h _ _ e ↦ h e (Edge.isCoCartesian_of_isIso _ _),
    fun h _ _ e _ ↦ h e⟩

/-! ### Naturality of coCartesian transport -/

namespace CoCartesianTransport

/-- **Naturality of coCartesian transport.** Let `f : X ⟶ Y` be a map over `B` sending the
`p`-coCartesian edges over `e : s ⟶ t` to `q`-coCartesian edges. The square formed by the maps of
fibres `X_s ⟶ Y_s` and `X_t ⟶ Y_t` and by transports along `e` commutes up to natural
equivalence. -/
theorem exists_isEquivalence_fiberMap [InnerFibration q] {s t : B _⦋0⦌} {e : Edge s t}
    (T : CoCartesianTransport p e) (U : CoCartesianTransport q e) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfe : ∀ ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p → p.app _ g.edge = e.edge →
      (g.map f).IsCoCartesian q) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ fiber.map f hf t))
      ((ihomObj₀Equiv _ _).symm (fiber.map f hf s ≫ U.functor)), α.IsEquivalence := by
  let H : Homotopy ((fiber p s).ι ≫ f) ((T.functor ≫ fiber.map f hf t) ≫ (fiber q t).ι) :=
    .mk' (T.homotopy ≫ f) (by simp) (by simp)
  let H' : Homotopy ((fiber p s).ι ≫ f) ((fiber.map f hf s ≫ U.functor) ≫ (fiber q t).ι) :=
    .mk' (fiber.map f hf s ▷ Δ[1] ≫ U.homotopy)
      (by rw [ι₀_comp_assoc, U.ι₀_homotopy, fiber.map_ι])
      (by rw [ι₁_comp_assoc, U.ι₁_homotopy, Category.assoc])
  refine H.exists_isEquivalence_of_isCoCartesian (e := e) H' ?_ ?_ ?_ ?_
  · simp [H, hf]
  · simp [H']
  · intro x
    refine (hfe _ (T.isCoCartesian x) ?_).of_edge_eq ?_
    · rw [Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, T.homotopy_comp, lift_snd_assoc,
        Category.id_comp, Equiv.apply_symm_apply]
    · rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← yonedaEquiv_comp,
        Category.assoc]
  · intro x
    apply (U.isCoCartesian ((fiber.map f hf s).app _ x)).of_edge_eq
    rw [Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← Category.assoc, lift_whiskerRight,
      const_comp]

/-- **Naturality of the product of coCartesian transports.** Let `f : X ⟶ Y` be a map over `B`
sending the `p`-coCartesian edges over each edge `e i : s ⟶ r i` to `q`-coCartesian edges. The
square formed by the map of fibres over `s`, the product of the maps of fibres over the `r i`, and
the product maps of transports along the `e i` commutes up to natural equivalence. -/
theorem exists_isEquivalence_piFunctor_fiberMap [InnerFibration q] {ι : Type v} {s : B _⦋0⦌}
    {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    [HasProduct fun i ↦ (fiber q (r i) : SSet)] (T : ∀ i, CoCartesianTransport p (e i))
    (U : ∀ i, CoCartesianTransport q (e i)) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfe : ∀ i ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p → p.app _ g.edge = (e i).edge →
      (g.map f).IsCoCartesian q) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm
      (piFunctor T ≫ Limits.Pi.map fun i ↦ fiber.map f hf (r i)))
      ((ihomObj₀Equiv _ _).symm (fiber.map f hf s ≫ piFunctor U)), α.IsEquivalence := by
  apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber q (r i) : SSet))
  intro i
  rw [Category.assoc, Pi.map_π, piFunctor_π_assoc, Category.assoc, piFunctor_π]
  exact (T i).exists_isEquivalence_fiberMap (U i) f hf (hfe i)

end CoCartesianTransport

/-! ### CoCartesian functors -/

/-- A coCartesian functor from `p : X ⟶ B` to `q : Y ⟶ B`: a map `X ⟶ Y` over `B` sending
`p`-coCartesian edges to `q`-coCartesian edges. -/
@[ext]
structure CoCartesianFunctor (p : X ⟶ B) (q : Y ⟶ B) where
  /-- The underlying map of total spaces. -/
  hom : X ⟶ Y
  hom_comp : hom ≫ q = p
  isCoCartesian_map {x y : X _⦋0⦌} (f : Edge x y) (hf : f.IsCoCartesian p) :
    (f.map hom).IsCoCartesian q

attribute [reassoc (attr := simp)] CoCartesianFunctor.hom_comp

namespace CoCartesianFunctor

/-- The identity coCartesian functor. -/
def id (p : X ⟶ B) : CoCartesianFunctor p p where
  hom := 𝟙 X
  hom_comp := Category.id_comp p
  isCoCartesian_map f hf := hf.of_edge_eq (by simp)

@[simp]
lemma id_hom (p : X ⟶ B) : (id p).hom = 𝟙 X :=
  (rfl)

/-- The composite of two coCartesian functors. -/
def comp (F : CoCartesianFunctor p q) (G : CoCartesianFunctor q r) : CoCartesianFunctor p r where
  hom := F.hom ≫ G.hom
  hom_comp := by simp
  isCoCartesian_map f hf :=
    (G.isCoCartesian_map _ (F.isCoCartesian_map f hf)).of_edge_eq (by simp)

@[simp]
lemma comp_hom (F : CoCartesianFunctor p q) (G : CoCartesianFunctor q r) :
    (F.comp G).hom = F.hom ≫ G.hom :=
  (rfl)

@[simp]
lemma id_comp (F : CoCartesianFunctor p q) : (id p).comp F = F :=
  CoCartesianFunctor.ext (Category.id_comp _)

@[simp]
lemma comp_id (F : CoCartesianFunctor p q) : F.comp (id q) = F :=
  CoCartesianFunctor.ext (Category.comp_id _)

lemma comp_assoc (F : CoCartesianFunctor p q) (G : CoCartesianFunctor q r)
    (H : CoCartesianFunctor r s) : (F.comp G).comp H = F.comp (G.comp H) :=
  CoCartesianFunctor.ext (Category.assoc _ _ _)

/-- The map `X_b ⟶ Y_b` of fibres over a vertex `b` induced by a coCartesian functor. -/
abbrev fiberMap (F : CoCartesianFunctor p q) (b : B _⦋0⦌) :
    (fiber p b : SSet) ⟶ (fiber q b : SSet) :=
  fiber.map F.hom F.hom_comp b

/-- The identity coCartesian functor induces the identity on fibres. -/
@[simp]
lemma id_fiberMap (p : X ⟶ B) (b : B _⦋0⦌) : (id p).fiberMap b = 𝟙 _ :=
  fiber.map_id _ _

/-- A composite of coCartesian functors induces the composite on fibres. -/
@[simp]
lemma comp_fiberMap (F : CoCartesianFunctor p q) (G : CoCartesianFunctor q r) (b : B _⦋0⦌) :
    (F.comp G).fiberMap b = F.fiberMap b ≫ G.fiberMap b :=
  fiber.map_comp _ _ _ _ _

/-- The square of fibre functors defined by a coCartesian functor and two choices of transport
along a base edge commutes up to natural equivalence. -/
theorem exists_isEquivalence_transport [InnerFibration q] (F : CoCartesianFunctor p q)
    {s t : B _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e) (U : CoCartesianTransport q e) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ F.fiberMap t))
      ((ihomObj₀Equiv _ _).symm (F.fiberMap s ≫ U.functor)), α.IsEquivalence :=
  T.exists_isEquivalence_fiberMap U F.hom F.hom_comp fun _ _ g hg _ ↦ F.isCoCartesian_map g hg

/-- The square defined by a coCartesian functor and product maps of transport functors
commutes up to natural equivalence. -/
theorem exists_isEquivalence_piFunctor [InnerFibration q] (F : CoCartesianFunctor p q)
    {ι : Type v} {s : B _⦋0⦌} {r : ι → B _⦋0⦌} {e : ∀ i, Edge s (r i)}
    [HasProduct fun i ↦ (fiber p (r i) : SSet)] [HasProduct fun i ↦ (fiber q (r i) : SSet)]
    (T : ∀ i, CoCartesianTransport p (e i)) (U : ∀ i, CoCartesianTransport q (e i)) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm
      (CoCartesianTransport.piFunctor T ≫ Limits.Pi.map fun i ↦ F.fiberMap (r i)))
      ((ihomObj₀Equiv _ _).symm (F.fiberMap s ≫ CoCartesianTransport.piFunctor U)),
      α.IsEquivalence :=
  CoCartesianTransport.exists_isEquivalence_piFunctor_fiberMap T U F.hom F.hom_comp
    fun _ _ _ g hg _ ↦ F.isCoCartesian_map g hg

end CoCartesianFunctor

namespace coCartesianFunctors

/-- The vertices of the simplicial set `SSet.coCartesianFunctors p q` are the coCartesian functors
from `p` to `q`. -/
def obj₀EquivCoCartesianFunctor :
    (coCartesianFunctors p q : SSet) _⦋0⦌ ≃ CoCartesianFunctor p q where
  toFun f :=
    { hom := (obj₀Equiv f).val.val
      hom_comp := (obj₀Equiv f).val.property
      isCoCartesian_map e := (obj₀Equiv f).property e }
  invFun F := obj₀Equiv.symm ⟨⟨F.hom, F.hom_comp⟩, fun _ _ ↦ F.isCoCartesian_map⟩
  left_inv f := by simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv F := by ext1; simp only [Equiv.apply_symm_apply]

/-- The underlying map of the coCartesian functor of a vertex is its underlying relative map. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_apply_hom (f : (coCartesianFunctors p q : SSet) _⦋0⦌) :
    dsimp% (obj₀EquivCoCartesianFunctor f).hom = (ihomOver.obj₀Equiv f.val).val :=
  congrArg Subtype.val (obj₀Equiv_apply_val f)

/-- The vertex of a coCartesian functor is that of its underlying map over the base. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_symm_apply (F : CoCartesianFunctor p q) :
    dsimp% obj₀EquivCoCartesianFunctor.symm F =
      obj₀Equiv.symm ⟨⟨F.hom, F.hom_comp⟩, fun _ _ ↦ F.isCoCartesian_map⟩ :=
  (rfl)

variable (p) in
/-- On vertices, the simplicial identity is the identity coCartesian functor. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_id_app (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% obj₀EquivCoCartesianFunctor ((id p).app _ a) = CoCartesianFunctor.id p := by
  apply CoCartesianFunctor.ext
  rw [obj₀EquivCoCartesianFunctor_apply_hom, CoCartesianFunctor.id_hom,
    ← ihomOver.obj₀Equiv_id_app_coe p a, ← id_ι]
  -- The subtype projection is definitionally evaluation after the inclusion.
  rfl

/-- On vertices, simplicial composition gives the composite coCartesian functor. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_comp_app (f : (coCartesianFunctors p q : SSet) _⦋0⦌)
    (g : (coCartesianFunctors q r : SSet) _⦋0⦌) :
    dsimp% obj₀EquivCoCartesianFunctor ((comp p q r).app _ (f, g)) =
      (obj₀EquivCoCartesianFunctor f).comp (obj₀EquivCoCartesianFunctor g) := by
  apply CoCartesianFunctor.ext
  rw [obj₀EquivCoCartesianFunctor_apply_hom, CoCartesianFunctor.comp_hom,
    obj₀EquivCoCartesianFunctor_apply_hom, obj₀EquivCoCartesianFunctor_apply_hom]
  -- The subtype projection is definitionally evaluation after the inclusion.
  change (ihomOver.obj₀Equiv ((comp p q r ≫ (coCartesianFunctors p r).ι).app _ (f, g))).val = _
  rw [comp_ι, ← lift_fst_comp_snd_comp, ihomOver.lift_comp, ihomOver.obj₀Equiv_compHom_app_coe]
  rfl

end coCartesianFunctors

end SSet
