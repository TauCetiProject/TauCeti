/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Coboundary
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Sigma
public import TauCeti.Geometry.Manifold.Instances.Sigma
public import TauCeti.Topology.Sheaves.Cech.OneVanishing
public import TauCeti.Topology.Sheaves.Cech.Pushforward
public import TauCeti.Topology.Category.TopCat.Quotient

/-!
# The normalization sequence of a vector bundle on a glued nodal curve

Let `d` be flag-pair gluing data whose normalization components `X i` are charted spaces on a
common complex model, with glued curve `C = NodalGluing.GluedCurve d` and normalization map
`ν : Σ i, X i → C`. Let `V` be a holomorphic vector bundle on the normalization, and at each flag
pair `f` let `ev₀ f : V (fstPoint d f) → T f` and `ev₁ f : V (sndPoint d f) → T f` be linear maps
of its fibres at the two branches into a common vector space `T f`. For the pullback `u* TM` of
the tangent bundle along a map `u` of the normalization which takes equal values at the two points
of every flag pair, `T f` is the tangent space of `M` at the image of the node and `ev₀ f`, `ev₁ f`
are identities.

The sections of `V` on the nodal curve are the holomorphic sections on the components whose values
at the two branches of every node agree after `ev₀` and `ev₁`. They form a sheaf on `C`, the
**sheaf of nodal sections** (`NodalGluing.nodalSectionSheaf`), which sits in the normalization
sequence

`0 ⟶ 𝒱_C ⟶ ν_* 𝒱 ⟶ ⊕_f (T f)_{node f}`,

whose last map sends a section `s` of `ν_* 𝒱` over `U` to the differences
`ev₀ f (s (fstPoint d f)) - ev₁ f (s (sndPoint d f))` at the nodes in `U`
(`NodalGluing.nodeDifference`). The last term is the direct sum of the skyscraper sheaves at the
nodes, whose sections over `U` are the families of vectors of `T f` indexed by the nodes in `U`
(`NodalGluing.nodeValueSheaf`).

* `NodalGluing.normalizationSequence_exact`: the normalization sequence is exact, and its first
  map is a monomorphism.
* `NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf`: if `H¹(Σ i, X i, 𝒱) = 0` and the node
  differences of global sections of `ν_* 𝒱` take every value, then `H¹(C, 𝒱_C) = 0`. This is
  `TauCeti.Topology.isZero_cechCohomology_one_of_exact` applied to the normalization sequence,
  with `H¹(C, ν_* 𝒱) = 0` from `TauCeti.Topology.isZero_cechCohomology_one_pushforward`.
* `NodalGluing.nodeDifference_app_top_surjective_of_card_add_one_le`: on a connected curve with
  fewer nodes than components, whose dual graph (`NodalGluing.dualGraph`) is then a tree, as for
  a nodal curve of arithmetic genus `0`, the node differences of global sections take every value
  as soon as the global sections of `V` on the normalization take every value at each branch of
  each node. The components are open in the normalization, so sections may be chosen
  independently on each of them and glued, and the twisted coboundary of a tree is onto
  (`TauCeti.DualGraph.twistedCoboundary_surjective_of_firstBetti_eq_zero`).
* `NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le`: the two
  combined, `H¹(C, 𝒱_C) = 0` on such a curve.
* `NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_components`: the same with its
  hypotheses read on the components `X i`, for the pullbacks `ι_i* V` of `V` along the inclusions
  `ι_i = Sigma.mk i`: `H¹(X i, ι_i* V) = 0` for every `i`, global sections of `ι_i* V` taking
  every value at each branch point of `X i`, and `ev₀`, `ev₁` onto
  (`TauCeti.isZero_holomorphicSectionCechCohomology_one_sigma`,
  `TauCeti.holomorphicSectionSheaf.sectionEval_surjective_sigma`).

For a genus-zero stable map `u` into `M`, with `V = u* TM`, this is the step in the proof of
Lemma 10 of Fulton–Pandharipande from the components to the nodal curve: `H¹(C, u* TM) = 0`
follows from `H¹ = 0` on each component, hence on the normalization, their disjoint union, and
from the global generation of `u* TM` on the components, which makes the node differences onto.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, proof of Lemma 10 (the normalization sequence of `μ* T_X` on a nodal
  curve of genus zero).
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §15–§16 (Čech cohomology and its long exact sequence).
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry Manifold ContDiff

namespace TauCeti.NodalGluing

variable {ι Flag : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] (d : FlagPairData ι Flag X)

/-! ### The values at the nodes -/

section NodeValue

variable (T : Flag → Type) [∀ f, AddCommGroup (T f)] [∀ f, Module ℂ (T f)]

/-- The presheaf of values at the nodes: its sections over `U` are the families of vectors
`t f ∈ T f` indexed by the flag pairs `f` whose node lies in `U`, and restriction forgets the nodes
outside the smaller open set. It is the direct sum over the nodes of the skyscraper sheaves with
values `T f`. -/
@[expose] def nodeValuePresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) where
  obj U := ModuleCat.of ℂ (∀ f : {f // nodeOfFlag d f ∈ unop U}, T f)
  map {U W} h := ModuleCat.ofHom
    { toFun t f := t ⟨f.val, leOfHom h.unop f.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Restriction of values at the nodes forgets the nodes outside the smaller open set. -/
@[simp]
theorem nodeValuePresheaf_map_apply {U W : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ} (h : U ⟶ W)
    (t : ∀ f : {f // nodeOfFlag d f ∈ unop U}, T f) (f : {f // nodeOfFlag d f ∈ unop W}) :
    (nodeValuePresheaf d T).map h t f = t ⟨f.val, leOfHom h.unop f.property⟩ := (rfl)

/-- The values at the nodes form a sheaf: compatible families on a cover glue uniquely. -/
theorem isSheaf_nodeValuePresheaf : (nodeValuePresheaf d T).IsSheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun κ U s hs ↦ ?_
  have hpt : ∀ i j (f : Flag) (hi : nodeOfFlag d f ∈ U i) (hj : nodeOfFlag d f ∈ U j),
      s i ⟨f, hi⟩ = s j ⟨f, hj⟩ := fun i j f hi hj ↦
    congrFun (hs i j) (⟨f, hi, hj⟩ : {f // nodeOfFlag d f ∈ U i ⊓ U j})
  choose c hc using fun f : {f // nodeOfFlag d f ∈ iSup U} ↦ Opens.mem_iSup.1 f.property
  refine ⟨fun f ↦ s (c f) ⟨f.val, hc f⟩, fun i ↦ funext fun f ↦ hpt _ _ _ _ _, fun t ht ↦ ?_⟩
  funext f
  exact congrFun (ht (c f)) ⟨f.val, hc f⟩

/-- The sheaf of values at the nodes, the direct sum over the nodes of the skyscraper sheaves with
values `T f`. -/
@[expose] def nodeValueSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) :=
  ⟨nodeValuePresheaf d T, isSheaf_nodeValuePresheaf d T⟩

end NodeValue

/-! ### The normalization sequence -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [∀ i, ChartedSpace H (X i)]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : (Σ i, X i) → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  {T : Flag → Type} [∀ f, AddCommGroup (T f)] [∀ f, Module ℂ (T f)]
  (ev₀ : ∀ f, V (fstPoint d f) →ₗ[ℂ] T f) (ev₁ : ∀ f, V (sndPoint d f) →ₗ[ℂ] T f)

/-- The first point of a flag pair lies over every open set of the glued curve containing its
node. -/
theorem fstPoint_mem_map_quotientMk {U : Opens (TopCat.of (GluedCurve d))} {f : Flag}
    (hf : nodeOfFlag d f ∈ U) :
    fstPoint d f ∈ (Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj U := by
  rwa [Opens.mem_map, TopCat.quotientMk_apply, mk_fstPoint]

/-- The second point of a flag pair lies over every open set of the glued curve containing its
node. -/
theorem sndPoint_mem_map_quotientMk {U : Opens (TopCat.of (GluedCurve d))} {f : Flag}
    (hf : nodeOfFlag d f ∈ U) :
    sndPoint d f ∈ (Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj U := by
  rwa [Opens.mem_map, TopCat.quotientMk_apply, mk_sndPoint]

/-- **The node differences.** The morphism from the direct image `ν_* 𝒱` of the sheaf of
holomorphic sections of `V` on the normalization to the values at the nodes, sending a section `s`
over the preimage of `U` to the differences `ev₀ f (s (fstPoint d f)) - ev₁ f (s (sndPoint d f))` at
the nodes of `U`. -/
def nodeDifference :
    TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj ⟶
      nodeValuePresheaf d T where
  app U := ModuleCat.ofHom
    { toFun s f := ev₀ f.val (s ⟨fstPoint d f.val, fstPoint_mem_map_quotientMk d f.property⟩) -
        ev₁ f.val (s ⟨sndPoint d f.val, sndPoint_mem_map_quotientMk d f.property⟩)
      map_add' s t := funext fun f ↦ by
        simp only [holomorphicSectionSheaf.add_apply, map_add, Pi.add_apply]
        abel
      map_smul' c s := funext fun f ↦ by
        simp only [holomorphicSectionSheaf.smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply,
          smul_sub] }
  naturality _ _ h := by
    ext s
    funext f
    exact congrArg₂ (fun a b ↦ ev₀ f.val a - ev₁ f.val b) (holomorphicSectionSheaf.map_apply _ s _)
      (holomorphicSectionSheaf.map_apply _ s _)

/-- The node difference of a section at a node is the difference of its values at the two
branches, read in `T f`. -/
theorem nodeDifference_app_apply (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ)
    (s : (holomorphicSectionSheaf I F V).obj.obj
      (op ((Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj (unop U))))
    (f : {f // nodeOfFlag d f ∈ unop U}) :
    (nodeDifference d I F V ev₀ ev₁).app U s f =
      ev₀ f.val (s ⟨fstPoint d f.val, fstPoint_mem_map_quotientMk d f.property⟩) -
        ev₁ f.val (s ⟨sndPoint d f.val, sndPoint_mem_map_quotientMk d f.property⟩) := (rfl)

/-- The presheaf of nodal sections of `V`: over `U`, the holomorphic sections of `V` over the
preimage of `U` in the normalization whose values at the two branches of every node of `U` agree
after `ev₀` and `ev₁`, the kernel of the node differences. -/
@[expose] def nodalSectionPresheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d))
    where
  obj U := ModuleCat.of ℂ (LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom)
  map {U W} h := ModuleCat.ofHom <| LinearMap.restrict
      ((TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj).map h).hom
      fun s hs ↦ by
        rw [LinearMap.mem_ker] at hs ⊢
        rw [← ModuleCat.comp_apply, (nodeDifference d I F V ev₀ ev₁).naturality,
          ModuleCat.comp_apply, hs, map_zero]
  map_id _ := by
    ext s
    exact holomorphicSectionSheaf.ext fun x ↦ holomorphicSectionSheaf.map_apply _ s.val x
  map_comp g g' := by
    ext s
    refine holomorphicSectionSheaf.ext fun x ↦ ?_
    let q := TopCat.quotientMk (gluedRelSetoid d)
    exact (holomorphicSectionSheaf.map_apply ((Opens.map q).op.map (g ≫ g')) s.val x).trans
      ((holomorphicSectionSheaf.map_apply ((Opens.map q).op.map g) s.val _).symm.trans
        (holomorphicSectionSheaf.map_apply ((Opens.map q).op.map g') _ x).symm)

/-- Restriction of nodal sections restricts the underlying sections of `ν_* 𝒱`. -/
@[simp]
theorem nodalSectionPresheaf_map_apply {U W : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ} (h : U ⟶ W)
    (s : LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom) :
    ((nodalSectionPresheaf d I F V ev₀ ev₁).map h s).val =
      (TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj).map h s.val :=
  (rfl)

variable {d I F V ev₀ ev₁} in
/-- **Nodal sections.** A holomorphic section of `V` over the preimage of `U` is a nodal section
exactly when its values at the two branches of every node of `U` agree after `ev₀` and `ev₁`. -/
theorem mem_ker_nodeDifference_app_iff {U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ}
    {s : (holomorphicSectionSheaf I F V).obj.obj
      (op ((Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj (unop U)))} :
    s ∈ LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom ↔
      ∀ (f : Flag) (hf : nodeOfFlag d f ∈ unop U),
        ev₀ f (s ⟨fstPoint d f, fstPoint_mem_map_quotientMk d hf⟩) =
          ev₁ f (s ⟨sndPoint d f, sndPoint_mem_map_quotientMk d hf⟩) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h f hf ↦ sub_eq_zero.1 (congrFun h ⟨f, hf⟩), fun h ↦ funext fun f ↦ ?_⟩
  exact sub_eq_zero.2 (h f.val f.property)

/-- The inclusion of the nodal sections into the direct image of the sections on the
normalization. -/
def nodalSectionι :
    nodalSectionPresheaf d I F V ev₀ ev₁ ⟶
      TopCat.quotientMk (gluedRelSetoid d) _* (holomorphicSectionSheaf I F V).obj where
  app U := ModuleCat.ofHom (LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom).subtype
  naturality _ _ _ := rfl

/-- The inclusion of the nodal sections forgets that a section matches at the nodes. -/
theorem nodalSectionι_app_apply (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ)
    (s : LinearMap.ker ((nodeDifference d I F V ev₀ ev₁).app U).hom) :
    (nodalSectionι d I F V ev₀ ev₁).app U s = s.val := (rfl)

/-- The node differences of nodal sections vanish. -/
@[reassoc (attr := simp)]
theorem nodalSectionι_comp_nodeDifference :
    nodalSectionι d I F V ev₀ ev₁ ≫ nodeDifference d I F V ev₀ ev₁ = 0 :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ s.property

/-- The nodal sections of `V` form a sheaf on the glued curve. -/
theorem isSheaf_nodalSectionPresheaf : (nodalSectionPresheaf d I F V ev₀ ev₁).IsSheaf :=
  TopCat.isSheaf_of_isLimit (parallelPair (nodeDifference d I F V ev₀ ev₁) 0)
    (fun j ↦ match j with
      | .zero => TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (holomorphicSectionSheaf I F V).property
      | .one => isSheaf_nodeValuePresheaf d T)
    (c := KernelFork.ofι _ (nodalSectionι_comp_nodeDifference d I F V ev₀ ev₁))
    (evaluationJointlyReflectsLimits _ fun U ↦
      (isLimitMapConeForkEquiv' ((evaluation _ _).obj U) _).symm (ModuleCat.kernelIsLimit _))

/-- **The sheaf of nodal sections** of `V` on the glued curve: holomorphic sections of `V` on the
components whose values at the two branches of every node agree after `ev₀` and `ev₁`. For the
pullback `u* TM` of a tangent bundle, with identities at the nodes, it is the sheaf of sections of
`u* TM` on the nodal curve. -/
@[expose] def nodalSectionSheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (GluedCurve d)) :=
  ⟨nodalSectionPresheaf d I F V ev₀ ev₁, isSheaf_nodalSectionPresheaf d I F V ev₀ ev₁⟩

/-- **The normalization sequence** `0 ⟶ 𝒱_C ⟶ ν_* 𝒱 ⟶ ⊕_f (T f)_{node f}` of the nodal sections
of `V`. -/
@[expose] def normalizationSequence :
    ShortComplex ((Opens (TopCat.of (GluedCurve d)))ᵒᵖ ⥤ ModuleCat.{0} ℂ) :=
  ShortComplex.mk _ _ (nodalSectionι_comp_nodeDifference d I F V ev₀ ev₁)

/-- The first map of the normalization sequence is the inclusion of the nodal sections. -/
@[simp]
theorem normalizationSequence_f :
    (normalizationSequence d I F V ev₀ ev₁).f = nodalSectionι d I F V ev₀ ev₁ := (rfl)

/-- The second map of the normalization sequence is the node difference. -/
@[simp]
theorem normalizationSequence_g :
    (normalizationSequence d I F V ev₀ ev₁).g = nodeDifference d I F V ev₀ ev₁ := (rfl)

/-- The first map of the normalization sequence is a monomorphism. -/
instance mono_normalizationSequence_f : Mono (normalizationSequence d I F V ev₀ ev₁).f :=
  have (U : (Opens (TopCat.of (GluedCurve d)))ᵒᵖ) :
      Mono ((normalizationSequence d I F V ev₀ ev₁).f.app U) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  NatTrans.mono_of_mono_app _

/-- **The normalization sequence is exact**: a section of `ν_* 𝒱` with vanishing node differences
is a nodal section. -/
theorem normalizationSequence_exact : (normalizationSequence d I F V ev₀ ev₁).Exact := by
  refine ShortComplex.exact_of_forall_evaluation _ fun U ↦ ?_
  rw [ShortComplex.moduleCat_exact_iff]
  exact fun s hs ↦ ⟨⟨s, hs⟩, rfl⟩

/-- **`H¹` of the nodal sections.** If the sheaf of holomorphic sections of `V` on the
normalization has vanishing first Čech cohomology and the node differences of its global sections
take every value, then the sheaf of nodal sections of `V` on the glued curve has vanishing first
Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf
    (hV : IsZero ((Topology.cechCohomology (TopCat.of (Σ i, X i)) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicSectionSheaf I F V).obj))
    (hsurj : Function.Surjective ((nodeDifference d I F V ev₀ ev₁).app (op ⊤))) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  Topology.isZero_cechCohomology_one_of_exact (normalizationSequence d I F V ev₀ ev₁)
    (normalizationSequence_exact d I F V ev₀ ev₁)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf _ (holomorphicSectionSheaf I F V).property)
    (isSheaf_nodeValuePresheaf d T) hsurj
    (Topology.isZero_cechCohomology_one_pushforward _ _ hV)

/-! ### Curves of arithmetic genus zero -/

section GenusZero

variable [Fintype ι] [Fintype Flag] [∀ i, ConnectedSpace (X i)] [ConnectedSpace (GluedCurve d)]

/-- **Node differences on a curve of genus zero.** Suppose that there are fewer nodes than
components, so that the dual graph of the connected curve is a tree, as for a nodal curve of
arithmetic genus `0` with components of genus `0`, and that the global holomorphic sections of `V`
on the normalization take every value at each branch of each node, after `ev₀` and `ev₁`. Then
the node differences of global sections of `ν_* 𝒱` take every value. -/
theorem nodeDifference_app_top_surjective_of_card_add_one_le
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (h₀ : ∀ f, Function.Surjective
      (ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) trivial))
    (h₁ : ∀ f, Function.Surjective
      (ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) trivial)) :
    Function.Surjective ((nodeDifference d I F V ev₀ ev₁).app (op ⊤)) := by
  classical
  -- the dual graph, with the genera and marks it carries chosen arbitrarily, is a tree
  let m : Marking d Empty := ⟨Empty.elim, fun a ↦ a.elim, fun a ↦ a.elim⟩
  have hG' : (dualGraph (fun _ ↦ 0) m).firstBetti = 0 := by
    rw [DualGraph.firstBetti_def]
    exact Nat.sub_eq_zero_of_le hG
  let ev (f : Flag) : Fin 2 → (holomorphicSectionSheaf I F V).obj.obj (op ⊤) →ₗ[ℂ] T f
    | 0 => ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) (Opens.mem_top _)
    | 1 => ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) (Opens.mem_top _)
  have hev (f : Flag) : ∀ k, Function.Surjective (ev f k)
    | 0 => h₀ f
    | 1 => h₁ f
  intro y
  obtain ⟨a, ha⟩ := (dualGraph (fun _ ↦ 0) m).twistedCoboundary_surjective_of_firstBetti_eq_zero
    (A := fun _ ↦ (holomorphicSectionSheaf I F V).obj.obj (op ⊤)) hG' ev hev
    (fun f ↦ y ⟨f, trivial⟩)
  -- the section `a i` on the open copy `W i` of the component `i`
  let W (i : ι) : Opens (TopCat.of (Σ i, X i)) := ⟨Set.range (Sigma.mk i), isOpen_range_sigmaMk⟩
  let b (i : ι) := (holomorphicSectionSheaf I F V).obj.map (homOfLE (le_top : W i ≤ ⊤)).op (a i)
  have hpt (i j : ι) (x : Σ i, X i) (hi : x ∈ W i) (hj : x ∈ W j) :
      b i ⟨x, hi⟩ = b j ⟨x, hj⟩ := by
    obtain ⟨x, rfl⟩ := hi
    obtain ⟨x', hx'⟩ := hj
    obtain rfl : j = i := congrArg Sigma.fst hx'
    rfl
  obtain ⟨t, ht⟩ := holomorphicSectionSheaf.exists_gluing_of_le W b hpt
    (W := (Opens.map (TopCat.quotientMk (gluedRelSetoid d))).obj ⊤)
    fun x _ ↦ Opens.mem_iSup.2 ⟨x.1, x.2, rfl⟩
  refine ⟨t, funext fun f ↦ ?_⟩
  rw [nodeDifference_app_apply,
    ht (d.fst f.val) (fstPoint d f.val) _ ⟨d.fstPt f.val, (fstPoint_def d f.val).symm⟩,
    ht (d.snd f.val) (sndPoint d f.val) _ ⟨d.sndPt f.val, (sndPoint_def d f.val).symm⟩]
  have h := congrFun ha f.val
  rw [DualGraph.twistedCoboundary_apply, endpoint_dualGraph_zero, endpoint_dualGraph_one] at h
  simp only [ev, LinearMap.comp_apply] at h
  rw [holomorphicSectionSheaf.sectionEval_apply, holomorphicSectionSheaf.sectionEval_apply] at h
  simpa only [b, holomorphicSectionSheaf.map_apply] using h

/-- **`H¹` of the nodal sections on a curve of genus zero.** If there are fewer nodes than
components, so that the dual graph of the connected curve is a tree, the sheaf of holomorphic
sections of `V` on the normalization has vanishing first Čech cohomology, and its global sections
take every value at each branch of each node after `ev₀` and `ev₁`, then the sheaf of nodal
sections of `V` has vanishing first Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (hV : IsZero ((Topology.cechCohomology (TopCat.of (Σ i, X i)) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicSectionSheaf I F V).obj))
    (h₀ : ∀ f, Function.Surjective
      (ev₀ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (fstPoint d f) trivial))
    (h₁ : ∀ f, Function.Surjective
      (ev₁ f ∘ₗ holomorphicSectionSheaf.sectionEval I F V ⊤ (sndPoint d f) trivial)) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  isZero_cechCohomology_one_nodalSectionSheaf d I F V ev₀ ev₁ hV
    (nodeDifference_app_top_surjective_of_card_add_one_le d I F V ev₀ ev₁ hG h₀ h₁)

/-- **`H¹` of the nodal sections on a curve of genus zero, from the components.** Let `ι_i* V` be
the pullback of `V` to the component `X i` along the inclusion `ι_i = Sigma.mk i`. Suppose that
there are fewer nodes than components, so that the dual graph of the connected curve is a tree,
that `H¹(X i, ι_i* V) = 0` for every component, that at each branch point of each node the global
holomorphic sections of the pullback to its component take every value, and that `ev₀` and `ev₁`
are onto. Then the sheaf of nodal sections of `V` has vanishing first Čech cohomology. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf_of_components
    (hG : Fintype.card Flag + 1 ≤ Fintype.card ι)
    (hV : ∀ i, IsZero (holomorphicSectionCechCohomology I F
      ((ContinuousMap.sigmaMk i : X i → Σ i, X i) *ᵖ V) 1))
    (h₀ : ∀ f, Function.Surjective (holomorphicSectionSheaf.sectionEval I F
      ((ContinuousMap.sigmaMk (fstPoint d f).fst : X (fstPoint d f).fst → Σ i, X i) *ᵖ V) ⊤
        (fstPoint d f).snd trivial))
    (h₁ : ∀ f, Function.Surjective (holomorphicSectionSheaf.sectionEval I F
      ((ContinuousMap.sigmaMk (sndPoint d f).fst : X (sndPoint d f).fst → Σ i, X i) *ᵖ V) ⊤
        (sndPoint d f).snd trivial))
    (hev₀ : ∀ f, Function.Surjective (ev₀ f)) (hev₁ : ∀ f, Function.Surjective (ev₁ f)) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d I F V ev₀ ev₁).obj) :=
  isZero_cechCohomology_one_nodalSectionSheaf_of_card_add_one_le d I F V ev₀ ev₁ hG
    (isZero_holomorphicSectionCechCohomology_one_sigma I F V hV)
    (fun f ↦ (hev₀ f).comp (holomorphicSectionSheaf.sectionEval_surjective_sigma I F V (h₀ f)))
    (fun f ↦ (hev₁ f).comp (holomorphicSectionSheaf.sectionEval_surjective_sigma I F V (h₁ f)))

end GenusZero

end TauCeti.NodalGluing
