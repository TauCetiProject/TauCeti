/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import Mathlib.CategoryTheory.Adhesive.Basic
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization
import TauCeti.Topology.Homotopy.HomotopyPullback.OpenCover
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting

/-!
# Pullbacks of simplicial sets with homotopy-cartesian realization

Let `p : X ⟶ S` be a map of simplicial sets. For a simplex `σ : Δ[n] ⟶ S`, let `X_σ` be the base
change of `X` along `σ`; it contains, for each vertex `v` of `Δ[n]`, the fibre of `X` over `σ v`.
Suppose that these inclusions of fibres are weak equivalences for all `σ` and `v`. Then every
pullback square of `p` along a map `K ⟶ S` realizes to a homotopy-cartesian square of spaces
(`SSet.isHomotopyCartesian_toTop_map_of_isPullback`). In particular the realization of the fibre of
`p` over a vertex is a homotopy fibre of `|p|`. For example, Kan fibrations have this property, and
so do the maps of nerves in Quillen's Theorem B, which are not Kan fibrations in general.

The proof first treats the pullbacks along the vertices `Δ[0] ⟶ K`. If `K` is finite we attach its
simplices one at a time. In one step `K` is the pushout of `A` and `Δ[n]` along `∂Δ[n]`, and the
base change of `X` to `K` is the pushout of the base changes. The squares over `∂Δ[n] ⟶ A` and
`∂Δ[n] ⟶ Δ[n]` are homotopy-cartesian by induction and by hypothesis, so those over `A ⟶ K` and
`Δ[n] ⟶ K` are too, by the second cube theorem of Mather
(`CategoryTheory.IsPushout.isHomotopyCartesian_left_of_isHomotopyCartesian`,
`CategoryTheory.IsPushout.isHomotopyCartesian_right_of_isHomotopyCartesian`). For general `K` we
use that a compact subset of the realization lies in a finite subcomplex. Finally,
homotopy-cartesian squares are detected on homotopy fibres over the vertices, so the case of
vertices implies the general one.

## Main results

* `SSet.isHomotopyCartesian_toTop_map_of_isPullback`: the realization of a pullback square of `p` is
  homotopy-cartesian. The hypothesis on `p` may be checked on any choice of base changes.
* `SSet.isHomotopyCartesian_toTop_map_of_fibration`: in particular this holds for a Kan fibration
  over a Kan complex.

## References

* D. Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in Math.
  341, Springer, 1973, §1, the lemma in the proof of Theorem B, pp. 98–99.
* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263, Theorem 25.
* P. G. Goerss, J. F. Jardine, *Simplicial homotopy theory*, Progress in Math. 174, Birkhäuser,
  1999, Chapter IV, §5.2.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial Topology TauCeti

universe u

namespace SSet

open modelCategoryQuillen

variable {X S : SSet.{u}}

/-- The inclusions of the fibres of `q` over the vertices of a simplex of the target in the base
change of `q` to the simplex are weak equivalences, for any choice of pullback squares. -/
private def FiberwiseWeak (q : X ⟶ S) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃σ : Δ[n] ⟶ S⦄ ⦃E : SSet.{u}⦄ ⦃e : E ⟶ X⦄ ⦃r : E ⟶ Δ[n]⦄, IsPullback e r q σ →
    ∀ ⦃v : Δ[0] ⟶ Δ[n]⦄ ⦃F : SSet.{u}⦄ ⦃f : F ⟶ E⦄ ⦃c : F ⟶ Δ[0]⦄, IsPullback f c r v →
      WeakEquivalence f

/-- The condition on the fibres is stable under base change. -/
private lemma FiberwiseWeak.of_isPullback {Y K : SSet.{u}} {p : X ⟶ S} (hp : FiberwiseWeak p)
    {a : Y ⟶ X} {q : Y ⟶ K} {s : K ⟶ S} (sq : IsPullback a q p s) : FiberwiseWeak q :=
  fun _ _ _ _ _ h _ _ _ _ h' ↦ hp (h.paste_horiz sq) h'

/-- The pullback squares of `q` along the vertices of the target are homotopy-cartesian. -/
private def VertexCartesian (q : X ⟶ S) : Prop :=
  ∀ ⦃v : Δ[0] ⟶ S⦄ ⦃F : SSet.{u}⦄ ⦃f : F ⟶ X⦄ ⦃c : F ⟶ Δ[0]⦄ (sq : IsPullback f c q v),
    (sq.toCommSq.map toTop).IsHomotopyCartesian

/-- If the pullback squares along the vertices are homotopy-cartesian for `p` and for a base change
`q` of `p`, then the pullback square from `q` to `p` is homotopy-cartesian: every point of `|K|` is
joined to a vertex. -/
private lemma VertexCartesian.isHomotopyCartesian {Y K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ K}
    (hp : VertexCartesian p) (hq : VertexCartesian q) {a : Y ⟶ X} {s : K ⟶ S}
    (sq : IsPullback a q p s) : (sq.toCommSq.map toTop).IsHomotopyCartesian := by
  rw [CommSq.isHomotopyCartesian_iff]
  refine isHomotopyCartesian_of_forall_exists_paste_horiz _ fun y ↦ ?_
  obtain ⟨x, hx⟩ := exists_joined_toTopPoint y
  let v : Δ[0] ⟶ K := yonedaEquiv.symm x
  have sqv := IsPullback.of_hasPullback q v
  refine ⟨|pullback q v|, |Δ[0]|, _, _, (toTop.map (pullback.fst q v)).hom,
    (toTop.map (pullback.snd q v)).hom, (toTop.map v).hom, (sqv.toCommSq.map toTop).hom_comp_eq,
    (CommSq.isHomotopyCartesian_iff _).1 (hq sqv), ?_, toTopPoint (yonedaEquiv (𝟙 _)), ?_⟩
  · exact ((CommSq.isHomotopyCartesian_iff _).1 (hp (sqv.paste_horiz sq))).congr_horiz
      (by simp) (by simp) _
  · have hv : v.app _ (yonedaEquiv (𝟙 _)) = x := by
      rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    rw [← hv, ← toTop_map_toTopPoint] at hx
    exact hx

/-- Over a finite simplicial set, the condition on the fibres implies that the pullback squares
along the vertices are homotopy-cartesian. -/
private lemma FiberwiseWeak.vertexCartesian_of_finite (K : SSet.{u}) [K.Finite] :
    ∀ ⦃Y : SSet.{u}⦄ ⦃q : Y ⟶ K⦄, FiberwiseWeak q → VertexCartesian q := by
  induction K using induction_of_finite with
  | of_not_nonempty K hK =>
    exact fun Y q _ v ↦ (hK (nonempty_of_hom v)).elim
  | @of_isPushout n A K t i b sq hbdry hA =>
    intro Y q hq
    have pi := IsPullback.of_hasPullback q i
    have pb := IsPullback.of_hasPullback q b
    obtain ⟨_, _, g, _, pt, pg, sq'⟩ := (Adhesive.van_kampen' sq).exists_cube_filling pi pb
    have : Mono g := pg.mono_fst_of_mono
    -- Over a simplex, the inclusions of the fibre and of the vertex are weak equivalences.
    have hΔ : VertexCartesian (pullback.snd q b) := by
      intro v F f c h
      rw [CommSq.isHomotopyCartesian_iff]
      exact (isHomotopyCartesian_iff_top_of_bot _
        (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)).2
        ((modelCategoryQuillen.weakEquivalence_iff f).1 (hq pb h))
    have hA' := hA (hq.of_isPullback pi)
    have hbd := hbdry ((hq.of_isPullback pi).of_isPullback pt)
    have hsg := hΔ.isHomotopyCartesian hbd pg
    have hst := hA'.isHomotopyCartesian hbd pt
    have eg := (isClosedEmbedding_toTop_map g).isEmbedding
    have ebd := (isClosedEmbedding_toTop_map ∂Δ[n].ι).isEmbedding
    have hg := hasHomotopyExtensionProperty_range_toTop_map g
    have hbd' := hasHomotopyExtensionProperty_range_toTop_map ∂Δ[n].ι
    have hD := (sq'.flip.map toTop).isHomotopyCartesian_left_of_isHomotopyCartesian
      (sq.flip.map toTop) eg ebd hg hbd' (pb.toCommSq.map toTop) (pi.toCommSq.map toTop) hsg hst
    have hB := (sq'.flip.map toTop).isHomotopyCartesian_right_of_isHomotopyCartesian
      (sq.flip.map toTop) eg ebd hg hbd' (pb.toCommSq.map toTop) (pi.toCommSq.map toTop) hsg hst
    intro v F f c h
    -- The vertex `v` lies in `A` or in the attached simplex.
    have key {L Z : SSet.{u}} {j : L ⟶ K} {j' : Z ⟶ Y} {r : Z ⟶ L} (pj : IsPullback j' r q j)
        (hr : VertexCartesian r) (hj : (pj.toCommSq.map toTop).IsHomotopyCartesian)
        (w : Δ[0] ⟶ L) (hw : w ≫ j = v) : (h.toCommSq.map toTop).IsHomotopyCartesian := by
      subst hw
      have h' := hr (h.of_right' pj)
      rw [CommSq.isHomotopyCartesian_iff] at h' hj ⊢
      exact (h'.paste_horiz hj).congr_horiz (by simp [← TopCat.hom_comp, ← Functor.map_comp])
        (by simp) _
    have hlift {L : SSet.{u}} {j : L ⟶ K} (x : L _⦋0⦌) (hx : yonedaEquiv v = j.app _ x) :
        yonedaEquiv.symm x ≫ j = v :=
      yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx])
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := Types.eq_or_eq_of_isPushout
      (sq.map ((evaluation _ _).obj (.op ⦋0⦌))) (yonedaEquiv v)
    · exact key pi hA' hB _ (hlift _ hx.symm)
    · exact key pb hΔ hD _ (hlift _ hx.symm)

/-- The condition on the fibres implies that the pullback squares along the vertices are
homotopy-cartesian: every compact subset of `|S|` lies in the realization of a finite subcomplex. -/
private lemma FiberwiseWeak.vertexCartesian {q : X ⟶ S} (hq : FiberwiseWeak q) :
    VertexCartesian q := by
  intro v F f c h
  have hv : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  have hf : Mono f := h.mono_fst_of_mono
  have wv := IsEmbedding.isWeakHomotopyEquivalence_codRestrict (f := (toTop.map v).hom)
    (isClosedEmbedding_toTop_map v).isEmbedding rfl Set.mem_range_self
  have wf := IsEmbedding.isWeakHomotopyEquivalence_codRestrict (f := (toTop.map f).hom)
    (isClosedEmbedding_toTop_map f).isEmbedding (range_toTop_map_of_isPullback h)
    fun x ↦ (range_toTop_map_of_isPullback h).subset (Set.mem_range_self x)
  rw [CommSq.isHomotopyCartesian_iff,
    ← isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_eq_univ
    (h.toCommSq.map toTop).hom_comp_eq (Set.subset_univ _) rfl wf wv]
  refine isHomotopyCartesian_restrictPreimage_comp_inclusion_of_forall_isCompact _ fun C _ hC ↦ ?_
  obtain ⟨B, _, ⟨w, hw⟩, hCB⟩ := exists_finite_subcomplex_of_isCompact_of_hom hC v
  have hvB : Set.range (toTop.map v) ⊆ Set.range (toTop.map B.ι) := by
    rw [← hw, Functor.map_comp, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  refine ⟨Set.range (toTop.map B.ι), hvB, Set.subset_univ _, hCB, ?_⟩
  -- The base change to `B` is covered by the finite case.
  have pB := IsPullback.of_hasPullback q B.ι
  have hf' : Mono (pullback.fst q B.ι) := inferInstance
  have wB := IsEmbedding.isWeakHomotopyEquivalence_codRestrict (f := (toTop.map B.ι).hom)
    (isClosedEmbedding_toTop_map B.ι).isEmbedding rfl Set.mem_range_self
  have wY := IsEmbedding.isWeakHomotopyEquivalence_codRestrict
    (f := (toTop.map (pullback.fst q B.ι)).hom) (isClosedEmbedding_toTop_map _).isEmbedding
    (range_toTop_map_of_isPullback pB)
    fun x ↦ (range_toTop_map_of_isPullback pB).subset (Set.mem_range_self x)
  have h₁ : IsPullback f c q (w ≫ B.ι) := by rwa [hw]
  have hcart := vertexCartesian_of_finite B (hq.of_isPullback pB) (h₁.of_right' pB)
  rw [CommSq.isHomotopyCartesian_iff] at hcart
  refine (isHomotopyCartesian_restrictPreimage_comp_inclusion_iff_of_homotopy _
    (pB.toCommSq.map toTop).hom_comp_eq hvB wY wB wf wv
    ((ContinuousMap.Homotopy.refl _).cast rfl ?_) ((ContinuousMap.Homotopy.refl _).cast rfl ?_)
    ?_ ?_).2 hcart
  · rw [← TopCat.hom_comp, ← Functor.map_comp, IsPullback.lift_fst]
  · rw [← TopCat.hom_comp, ← Functor.map_comp, hw]
  · exact fun x ↦ (DFunLike.congr_fun (pB.toCommSq.map toTop).hom_comp_eq _).trans <|
      congrArg (toTop.map B.ι)
        (DFunLike.congr_fun ((h₁.of_right' pB).toCommSq.map toTop).hom_comp_eq x.2)
  · exact fun x ↦ by simp

/-- **Pullbacks with homotopy-cartesian realization.** Let `p : X ⟶ S` be a map of simplicial sets
such that for every simplex `σ` of `S` and every vertex `v` of `σ`, the inclusion of the fibre of
`p` over `v` in the base change of `X` along `σ` is a weak equivalence. This may be checked on any
choice of the base change `E` and of the fibre `F`. Then every pullback square of `p` realizes to a
homotopy-cartesian square. -/
theorem isHomotopyCartesian_toTop_map_of_isPullback {p : X ⟶ S}
    (hp : ∀ {n : ℕ} (σ : Δ[n] ⟶ S) (v : Δ[0] ⟶ Δ[n]),
      ∃ (E F : SSet.{u}) (e : E ⟶ X) (r : E ⟶ Δ[n]) (f : F ⟶ E) (c : F ⟶ Δ[0]),
        IsPullback e r p σ ∧ IsPullback f c r v ∧ WeakEquivalence f)
    {Y K : SSet.{u}} {a : Y ⟶ X} {q : Y ⟶ K} {s : K ⟶ S} (sq : IsPullback a q p s) :
    (sq.toCommSq.map toTop).IsHomotopyCartesian := by
  have hp' : FiberwiseWeak p := by
    intro n σ E' e' r' h v F' f' c' h'
    obtain ⟨E, F, e, r, f, c, k, k', _⟩ := hp σ v
    -- The two choices of the base change and of the fibre are isomorphic over `f` and `f'`.
    let i := h.isoIsPullback _ _ k
    have hi : IsPullback i.hom r' r (𝟙 _) := .of_horiz_isIso ⟨by simp [i]⟩
    have h'' : IsPullback (f' ≫ i.hom) c' r v := by simpa using h'.paste_horiz hi
    have hf : f' = (h''.isoIsPullback _ _ k').hom ≫ f ≫ i.inv := by
      rw [IsPullback.isoIsPullback_hom_fst_assoc, Category.assoc, i.hom_inv_id, Category.comp_id]
    rw [hf]
    infer_instance
  exact hp'.vertexCartesian.isHomotopyCartesian (hp'.of_isPullback sq).vertexCartesian sq

/-- **Pullbacks of Kan fibrations realize to homotopy-cartesian squares.** If `p : X ⟶ S` is a Kan
fibration over a Kan complex, then every pullback square of `p` realizes to a homotopy-cartesian
square. -/
theorem isHomotopyCartesian_toTop_map_of_fibration {p : X ⟶ S} [Fibration p] [KanComplex S]
    {Y K : SSet.{u}} {a : Y ⟶ X} {q : Y ⟶ K} {s : K ⟶ S} (sq : IsPullback a q p s) :
    (sq.toCommSq.map toTop).IsHomotopyCartesian := by
  refine isHomotopyCartesian_toTop_map_of_isPullback (fun {n} σ v ↦ ?_) sq
  -- Factor `σ` as an anodyne extension `i` followed by a Kan fibration. The base change of `p` to
  -- the Kan complex `d.Z` is a Kan fibration, and `i` and `v ≫ i` are weak homotopy equivalences.
  let d := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u}) σ
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have : KanComplex d.Z := isFibrant_of_fibration d.p
  have := d.hi.isWeakHomotopyEquivalence
  have hv : IsWeakHomotopyEquivalence v := by
    have : IsWeakHomotopyEquivalence (v ≫ stdSimplex.isTerminalObj₀.from Δ[n]) := by
      rw [stdSimplex.isTerminalObj₀.hom_ext (v ≫ _) (𝟙 _)]
      infer_instance
    exact .of_postcomp v (stdSimplex.isTerminalObj₀.from Δ[n])
  have sqZ := IsPullback.of_hasPullback p d.p
  have sqE := IsPullback.of_hasPullback (pullback.snd p d.p) d.i
  have sqF := IsPullback.of_hasPullback (pullback.snd (pullback.snd p d.p) d.i) v
  have := isWeakHomotopyEquivalence_fst_of_isPullback sqE
  have := isWeakHomotopyEquivalence_fst_of_isPullback (sqF.paste_horiz sqE)
  have := IsWeakHomotopyEquivalence.of_postcomp
    (pullback.fst (pullback.snd (pullback.snd p d.p) d.i) v) (pullback.fst (pullback.snd p d.p) d.i)
  exact ⟨_, _, _, _, _, _, by simpa only [d.fac] using sqE.paste_horiz sqZ, sqF,
    weakEquivalence_of_isWeakHomotopyEquivalence _⟩

end SSet
