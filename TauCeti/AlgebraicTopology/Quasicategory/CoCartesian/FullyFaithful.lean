/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverEdge
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# CoCartesian transport on mapping spaces

Let `p : X ⟶ S` be an inner fibration, `e : s ⟶ t` an edge of `S` and `T` a coCartesian transport
`X_s ⟶ X_t` along `e`, with homotopy `H : X_s ⊗ Δ[1] ⟶ X`. For vertices `x` and `y` of `X_s`,
evaluating `H` along the diagonal gives a map
`Hom_{X_s}(x, y) ⟶ Hom_X(x, T y)_e`, which sends `f : x ⟶ y` to the composite of `f` with the
coCartesian edge `y ⟶ T y`, and also to the composite of the coCartesian edge `x ⟶ T x` with `T f`.
The square `H (f, -)` supplies the second composition triangle. Since precomposition with a
coCartesian edge is an equivalence `Hom_{X_t}(T x, T y) ≃ Hom_X(x, T y)_e`, this identifies the
effect of `T` on mapping spaces with the diagonal map.

For a family of transports `T i` along edges `e i : s ⟶ r i`, the functor `X_s ⟶ ∏ᵢ X_{r i}` is an
equivalence on mapping spaces as soon as the maps `Hom_{X_s}(x, y) ⟶ ∏ᵢ Hom_X(x, T i y)_{e i}`
are weak homotopy equivalences.

## Main definitions

* `SSet.CoCartesianTransport.diagonal`: the map `Hom_{X_s}(x, y) ⟶ Hom_X(x, T y)_e`.

## Main results

* `SSet.CoCartesianTransport.isWeakHomotopyEquivalence_mappingSpace_map_piFunctor`: a family of
  transports is jointly fully faithful at `x` and `y` when the diagonal maps are jointly a weak
  homotopy equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.2.
* J. Lurie, *Higher Algebra*, Proposition 2.1.2.12.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial MorphismProperty HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe v u

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-! ### Mapping spaces of a product of fibres -/

section product

variable {ι : Type v} [Finite ι] {r : ι → S _⦋0⦌}
  {a b : (∏ᶜ fun i ↦ (fiber p (r i) : SSet.{u}) : SSet.{u}) _⦋0⦌} {a' b' : ι → X _⦋0⦌}
  (ha : ∀ i, (Pi.π (fun i ↦ (fiber p (r i) : SSet.{u})) i ≫ (fiber p (r i)).ι).app _ a = a' i)
  (hb : ∀ i, (Pi.π (fun i ↦ (fiber p (r i) : SSet.{u})) i ≫ (fiber p (r i)).ι).app _ b = b' i)

/-- The mapping space of a product of fibres `X_{r i}`, as the product of the spaces of maps of `X`
lying over the vertices `r i`. -/
noncomputable def mappingSpaceOver.ofPiFiber :
    ((∏ᶜ fun i ↦ (fiber p (r i) : SSet.{u}) : SSet.{u}).mappingSpace a b : SSet.{u}) ⟶
      ∏ᶜ fun i ↦ (mappingSpaceOver p (const (r i)) (a' i) (b' i) : SSet.{u}) :=
  Pi.lift fun i ↦ mappingSpaceOver.lift
    (uncurry (mappingSpace _ a b).ι ≫ Pi.π _ i ≫ (fiber p (r i)).ι)
    (by rw [mappingSpace.whiskerRight_δ_one_uncurry_ι_assoc, const_comp, ha])
    (by rw [mappingSpace.whiskerRight_δ_zero_uncurry_ι_assoc, const_comp, hb])
    (by simp)

lemma mappingSpaceOver.ofPiFiber_π (i : ι) : ofPiFiber ha hb ≫ Pi.π _ i = mappingSpaceOver.lift
    (uncurry (mappingSpace _ a b).ι ≫ Pi.π _ i ≫ (fiber p (r i)).ι)
    (by rw [mappingSpace.whiskerRight_δ_one_uncurry_ι_assoc, const_comp, ha])
    (by rw [mappingSpace.whiskerRight_δ_zero_uncurry_ι_assoc, const_comp, hb]) (by simp) :=
  limit.lift_π _ _

lemma mappingSpaceOver.family_comp_ofPiFiber {Z : SSet.{u}}
    (φ : Z ⟶ ((∏ᶜ fun i ↦ (fiber p (r i) : SSet.{u}) : SSet.{u}).mappingSpace a b : SSet.{u}))
    (i : ι) :
    family ((φ ≫ ofPiFiber ha hb) ≫ Pi.π _ i) =
      uncurry (φ ≫ (mappingSpace _ a b).ι) ≫ Pi.π _ i ≫ (fiber p (r i)).ι := by
  rw [Category.assoc, ofPiFiber_π, family_comp, family_lift,
    uncurry_natural_left, Category.assoc]

instance mappingSpaceOver.isIso_ofPiFiber : IsIso (ofPiFiber ha hb) := by
  refine isIso_of_yoneda_map_bijective _ fun Z ↦ ⟨fun φ ψ h ↦ ?_, fun ψ ↦ ?_⟩
  · rw [← cancel_mono (mappingSpace _ a b).ι]
    refine uncurry_injective (Pi.hom_ext _ _ fun i ↦ ?_)
    rw [← cancel_mono (fiber p (r i)).ι, Category.assoc, Category.assoc,
      ← family_comp_ofPiFiber ha hb, ← family_comp_ofPiFiber ha hb]
    exact congrArg (fun χ ↦ family (χ ≫ Pi.π _ i)) h
  · have hψ (i : ι) := family_spec (ψ ≫ Pi.π _ i)
    let u : Δ[1] ⊗ Z ⟶ ∏ᶜ fun i ↦ (fiber p (r i) : SSet.{u}) := Pi.lift fun i ↦
      fiber.lift (family (ψ ≫ Pi.π _ i)) p (r i) (by rw [(hψ i).2, comp_const])
    have hu (i : ι) : u ≫ Pi.π _ i ≫ (fiber p (r i)).ι = family (ψ ≫ Pi.π _ i) := by
      rw [← Category.assoc, limit.lift_π, Fan.mk_π_app, fiber.lift_ι]
    have hr : Subcomplex.range (curry u) ≤ mappingSpace _ a b := by
      rw [range_le_mappingSpace_iff, uncurry_curry]
      constructor <;> refine Pi.hom_ext _ _ fun i ↦ ?_ <;>
        rw [← cancel_mono (fiber p (r i)).ι, Category.assoc, Category.assoc, Category.assoc,
          hu, const_comp]
      · rw [ha, (hψ i).1.1]
      · rw [hb, (hψ i).1.2]
    refine ⟨Subcomplex.lift (curry u) hr, Pi.hom_ext _ _ fun i ↦ hom_ext ?_⟩
    rw [family_comp_ofPiFiber, Subcomplex.lift_ι, uncurry_curry, hu]

end product

namespace CoCartesianTransport

/-! ### The diagonal of a transport -/

section diagonal

/-- A cylinder map whose time coordinate factors through the vertex `0` is an initial one. -/
private lemma lift_comp_δ_one {Z Y : SSet.{u}} (f : Z ⟶ Y) (q : Z ⟶ Δ[0]) :
    CartesianMonoidalCategory.lift f (q ≫ stdSimplex.δ (1 : Fin 2)) = f ≫ ι₀ := by
  rw [stdSimplex.δ_one_eq_const, comp_const, lift_const_zero_eq_comp_ι₀]

/-- A cylinder map whose time coordinate factors through the vertex `1` is a final one. -/
private lemma lift_comp_δ_zero {Z Y : SSet.{u}} (f : Z ⟶ Y) (q : Z ⟶ Δ[0]) :
    CartesianMonoidalCategory.lift f (q ≫ stdSimplex.δ (0 : Fin 2)) = f ≫ ι₁ := by
  rw [stdSimplex.δ_zero_eq_const, comp_const, lift_const_one_eq_comp_ι₁]

private lemma const_fiber_ι {Z : SSet.{u}} {s : S _⦋0⦌} (x : (fiber p s : SSet.{u}) _⦋0⦌) :
    (const x : Z ⟶ _) ≫ (fiber p s).ι = const x.val :=
  const_comp _ _

variable {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e)
  (x y : (fiber p s : SSet.{u}) _⦋0⦌)

private lemma const_functor_ι {Z : SSet.{u}} :
    (const x : Z ⟶ _) ≫ T.functor ≫ (fiber p t).ι = const (T.functor.app _ x).val := by
  rw [← Category.assoc, const_comp, const_fiber_ι]

/-- The coCartesian edge `x ⟶ T x`, as a map `Δ[1] ⟶ X`. -/
noncomputable def edgeMap : Δ[1] ⟶ X :=
  CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ T.homotopy

lemma edgeMap_comp : T.edgeMap x ≫ p = yonedaEquiv.symm e.edge := by
  rw [edgeMap, Category.assoc, T.homotopy_comp, lift_snd_assoc, Category.id_comp]

lemma isCoCartesian_edgeMap : (Edge.mk' (yonedaEquiv (T.edgeMap x))).IsCoCartesian p :=
  T.isCoCartesian x

lemma δ_one_edgeMap : stdSimplex.δ 1 ≫ T.edgeMap x = const x.val := by
  rw [edgeMap, comp_lift_assoc, comp_const, Category.comp_id, ← Category.id_comp (stdSimplex.δ _),
    lift_comp_δ_one, Category.assoc, T.ι₀_homotopy, const_fiber_ι]

lemma δ_zero_edgeMap : stdSimplex.δ 0 ≫ T.edgeMap x = const (T.functor.app _ x).val := by
  rw [edgeMap, comp_lift_assoc, comp_const, Category.comp_id, ← Category.id_comp (stdSimplex.δ _),
    lift_comp_δ_zero, Category.assoc, T.ι₁_homotopy, const_functor_ι]

/-- The coCartesian edge `x ⟶ T x` of a transport `T` at a vertex `x`. -/
noncomputable def edgeAt : Edge x.val (T.functor.app _ x).val :=
  Edge.mk (yonedaEquiv (T.edgeMap x))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, T.δ_one_edgeMap, yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, T.δ_zero_edgeMap, yonedaEquiv_const])

lemma yonedaEquiv_symm_edgeAt_edge : yonedaEquiv.symm (T.edgeAt x).edge =
    CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ T.homotopy :=
  yonedaEquiv.symm_apply_apply _

lemma isCoCartesian_edgeAt : (T.edgeAt x).IsCoCartesian p :=
  (T.isCoCartesian_edgeMap x).of_edge_eq (by rfl)

lemma map_edgeAt_edge : ((T.edgeAt x).map p).edge = e.edge := by
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  rw [T.edgeMap_comp, Equiv.apply_symm_apply]

/-- The map `Hom_{X_s}(x, y) ⟶ Hom_X(x, T y)_e` given by the homotopy of the transport `T`: it sends
`f` to the composite of `f` with the coCartesian edge `y ⟶ T y`. -/
noncomputable def diagonal : ((fiber p s : SSet.{u}).mappingSpace x y : SSet.{u}) ⟶
    (mappingSpaceOver p (yonedaEquiv.symm e.edge) x.val (T.functor.app _ y).val : SSet.{u}) :=
  mappingSpaceOver.lift
    (CartesianMonoidalCategory.lift (uncurry (mappingSpace _ x y).ι) (fst _ _) ≫ T.homotopy)
    (by
      rw [comp_lift_assoc, mappingSpace.whiskerRight_δ_one_uncurry_ι, whiskerRight_fst,
        lift_comp_δ_one, Category.assoc, T.ι₀_homotopy, const_fiber_ι])
    (by
      rw [comp_lift_assoc, mappingSpace.whiskerRight_δ_zero_uncurry_ι, whiskerRight_fst,
        lift_comp_δ_zero, Category.assoc, T.ι₁_homotopy, const_functor_ι])
    (by rw [Category.assoc, T.homotopy_comp, lift_snd_assoc])

/-- The family of edges attached to a family `φ` of maps `x ⟶ y` by the diagonal of `T`. -/
lemma uncurry_comp_diagonal_ι {Z : SSet.{u}}
    (φ : Z ⟶ ((fiber p s : SSet.{u}).mappingSpace x y : SSet.{u})) :
    uncurry ((φ ≫ T.diagonal x y) ≫ (mappingSpaceOver p _ _ _).ι) =
      CartesianMonoidalCategory.lift (uncurry (φ ≫ (mappingSpace _ x y).ι)) (fst _ _) ≫
        T.homotopy := by
  rw [← mappingSpaceOver.family_eq, mappingSpaceOver.family_comp, diagonal,
    mappingSpaceOver.family_lift, comp_lift_assoc, ← uncurry_natural_left,
    whiskerLeft_fst]

private lemma δ_two_σ_zero : (stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 0 =
    stdSimplex.σ 0 ≫ stdSimplex.δ 1 :=
  stdSimplex.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)

private lemma δ_zero_σ_one : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 1 =
    stdSimplex.σ 0 ≫ stdSimplex.δ 0 :=
  stdSimplex.δ_comp_σ_of_le (i := 0) (j := 0) (by decide)

private lemma δ_two_σ_one : (stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 1 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := 1)

private lemma δ_one_σ_zero : (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 0 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_succ (i := 0)

private lemma δ_one_σ_one : (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 1 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := 1)

private lemma δ_zero_σ_zero : (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.σ.{u} 0 = 𝟙 _ :=
  stdSimplex.δ_comp_σ_self (i := 0)

/-- The composition triangles of the coCartesian edge `x ⟶ T x` with the edges `T f`. -/
noncomputable def triangle : ((fiber p s : SSet.{u}).mappingSpace x y : SSet.{u}) ⟶
    (triangleSpaceOver p (stdSimplex.σ 1 ≫ yonedaEquiv.symm e.edge) (T.edgeMap x)
      (T.functor.app _ y).val : SSet.{u}) :=
  triangleSpaceOver.lift
    (CartesianMonoidalCategory.lift (stdSimplex.σ 0 ▷ _ ≫ uncurry (mappingSpace _ x y).ι)
      (fst _ _ ≫ stdSimplex.σ 1) ≫ T.homotopy)
    (by
      rw [comp_lift_assoc, ← comp_whiskerRight_assoc, δ_two_σ_zero, comp_whiskerRight_assoc,
        mappingSpace.whiskerRight_δ_one_uncurry_ι, comp_const, whiskerRight_fst_assoc,
        δ_two_σ_one, Category.comp_id, edgeMap, comp_lift_assoc, comp_const, Category.comp_id])
    (by
      rw [comp_lift_assoc, ← comp_whiskerRight_assoc, Category.assoc, δ_zero_σ_zero,
        Category.comp_id, mappingSpace.whiskerRight_δ_zero_uncurry_ι, whiskerRight_fst_assoc,
        Category.assoc, δ_zero_σ_one, ← Category.assoc, ← Category.assoc, lift_comp_δ_zero,
        Category.assoc, T.ι₁_homotopy, const_functor_ι])
    (by rw [Category.assoc, T.homotopy_comp, lift_snd_assoc, Category.assoc])

/-- The long edges of the triangles of `T` are the diagonal. -/
lemma triangle_comp_edge₀₂
    (hσ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm e.edge) :
    T.triangle x y ≫ triangleSpaceOver.edge₀₂ p _ _ _ hσ (T.δ_one_edgeMap x) = T.diagonal x y := by
  refine mappingSpaceOver.hom_ext ?_
  rw [triangleSpaceOver.family_comp_edge₀₂, triangle, triangleSpaceOver.family_lift, diagonal,
    mappingSpaceOver.family_lift, comp_lift_assoc, ← comp_whiskerRight_assoc, δ_one_σ_zero,
    id_whiskerRight, Category.id_comp, whiskerRight_fst_assoc, δ_one_σ_one, Category.comp_id]

/-- The edges `1 ⟶ 2` of the triangles of `T` are the images of the maps `x ⟶ y` under `T`. -/
lemma family_triangle_comp_edge₁₂ (hσ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 ≫
      yonedaEquiv.symm e.edge = const t) :
    mappingSpaceOver.family (T.triangle x y ≫
        triangleSpaceOver.edge₁₂ p _ _ _ hσ (T.δ_zero_edgeMap x)) =
      uncurry (mappingSpace _ x y).ι ≫ T.functor ≫ (fiber p t).ι := by
  rw [triangleSpaceOver.family_comp_edge₁₂, triangle, triangleSpaceOver.family_lift,
    comp_lift_assoc, ← comp_whiskerRight_assoc, δ_zero_σ_zero, id_whiskerRight, Category.id_comp,
    whiskerRight_fst_assoc, δ_zero_σ_one, ← Category.assoc (fst _ _), lift_comp_δ_zero,
    Category.assoc, T.ι₁_homotopy]

end diagonal

/-- **Joint full faithfulness of coCartesian transports.** For a family of coCartesian transports
`T i` along edges `e i : s ⟶ r i`, the functor `X_s ⟶ ∏ᵢ X_{r i}` induces a weak homotopy
equivalence `Hom(x, y) ⟶ Hom((T i x)ᵢ, (T i y)ᵢ)` as soon as the diagonal maps
`Hom_{X_s}(x, y) ⟶ Hom_X(x, T i y)_{e i}` are jointly a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_mappingSpace_map_piFunctor [InnerFibration p] {ι : Type v}
    [Finite ι] {s : S _⦋0⦌} {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)}
    (T : ∀ i, CoCartesianTransport p (e i)) (x y : (fiber p s : SSet.{u}) _⦋0⦌)
    (h : IsWeakHomotopyEquivalence (Pi.lift fun i ↦ (T i).diagonal x y)) :
    IsWeakHomotopyEquivalence (mappingSpace.map x y (piFunctor T)) := by
  have h₁ (i : ι) : stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ yonedaEquiv.symm (e i).edge =
      yonedaEquiv.symm (e i).edge := by
    rw [← Category.assoc, δ_one_σ_one, Category.id_comp]
  have h₀ (i : ι) : stdSimplex.δ 0 ≫ stdSimplex.σ 1 ≫ yonedaEquiv.symm (e i).edge =
      const (r i) := by
    rw [← Category.assoc, δ_zero_σ_one, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (e i).tgt_eq, yonedaEquiv_symm_zero, comp_const]
  have hh (i : ι) : (T i).edgeMap x ≫ p =
      stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ yonedaEquiv.symm (e i).edge := by
    rw [edgeMap_comp, ← Category.assoc, δ_two_σ_one, Category.id_comp]
  have hv (z : (fiber p s : SSet.{u}) _⦋0⦌) (i : ι) :
      (Pi.π (fun i ↦ (fiber p (r i) : SSet.{u})) i ≫ (fiber p (r i)).ι).app _
        ((piFunctor T).app _ z) = ((T i).functor.app _ z).val := by
    rw [← NatTrans.comp_app_apply, piFunctor_π_assoc]
    rfl
  let G := Pi.lift fun i ↦ (T i).triangle x y
  let P₀₂ := Limits.Pi.map fun i ↦ triangleSpaceOver.edge₀₂ p _ _
    ((T i).functor.app _ y).val (h₁ i) ((T i).δ_one_edgeMap x)
  let P₁₂ := Limits.Pi.map fun i ↦ triangleSpaceOver.edge₁₂ p _ _
    ((T i).functor.app _ y).val (h₀ i) ((T i).δ_zero_edgeMap x)
  have : IsWeakHomotopyEquivalence P₀₂ :=
    isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦
      triangleSpaceOver.rlp_edge₀₂ _ _ (hh i) ((T i).isCoCartesian_edgeMap x)
  have : IsWeakHomotopyEquivalence P₁₂ :=
    isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦
      triangleSpaceOver.rlp_edge₁₂ _ _ (hh i)
  have hG₀₂ : G ≫ P₀₂ = Pi.lift fun i ↦ (T i).diagonal x y :=
    Pi.hom_ext _ _ fun i ↦ by
      simpa [G, P₀₂] using (T i).triangle_comp_edge₀₂ x y (h₁ i)
  have hG₁₂ : G ≫ P₁₂ = mappingSpace.map x y (piFunctor T) ≫
      mappingSpaceOver.ofPiFiber (hv x) (hv y) := by
    refine Pi.hom_ext _ _ fun i ↦ mappingSpaceOver.hom_ext ?_
    rw [mappingSpaceOver.family_comp_ofPiFiber, mappingSpace.map_ι, uncurry_natural_right,
      Category.assoc (uncurry _), reassoc_of% (piFunctor_π T i),
      ← family_triangle_comp_edge₁₂ _ _ _ (h₀ i)]
    simp [G, P₁₂]
  have : IsWeakHomotopyEquivalence G := by
    have : IsWeakHomotopyEquivalence (G ≫ P₀₂) := hG₀₂ ▸ h
    exact .of_postcomp G P₀₂
  have : IsWeakHomotopyEquivalence (mappingSpace.map x y (piFunctor T) ≫
      mappingSpaceOver.ofPiFiber (hv x) (hv y)) := hG₁₂ ▸ inferInstance
  exact .of_postcomp _ (mappingSpaceOver.ofPiFiber (hv x) (hv y))

end CoCartesianTransport

end SSet
