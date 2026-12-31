/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import TauCeti.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Sites.LocallyBijective

/-!
# Functors with the same fibres over an open cover

Let `F → G` and `H → G` be maps from Zariski sheaves of sets on perfect `R`-algebras of
characteristic `p` to a separated presheaf, and suppose that `G` is covered by a family of open
charts `g i`, indexed by a preorder, such that every point over a perfect field which lies in two
charts `g i` and `g l` lies in a common smaller chart `g r`, with `r ≤ i` and `r ≤ l`. If the fibres
of `F` and `H` over each `g i` are identified with the same functor, and these identifications are
compatible for `r ≤ i`, then `F` and `H` are isomorphic over `G`. For example, a sheaf whose fibres
over the affine opens of a perfect scheme are the Grassmannians of the sections of a vector bundle,
compatibly with restriction, is the relative Grassmannian of this bundle.

The isomorphism is constructed from the subfunctor of `F × H` of the pairs of points which
correspond to each other in some fibre. Its projections to `F` and to `H` are locally bijective, so
that `F` and `H` are both its sheafification.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.exists_iso_of_isFiber`: two sheaves over `G` with compatibly
  identified fibres over a cover of `G` by open charts with common refinements are isomorphic over
  `G`.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.
-/

public section

open CategoryTheory Opposite CommAlgCat TauCeti.CommAlgCat

universe w v u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} {R : Type u} [CommRing R] {F H G : PerfectFpAlgCat.{u} p R ⥤ Type u}
  {π : F ⟶ G} {π' : H ⟶ G} {ι : Type*} {S : ι → PerfectFpAlgCat.{u} p R}
  {g : ∀ i, G.obj (S i)} {X : ∀ i, PerfectFpAlgCat.{u} p (S i).obj ⥤ Type u}
  (j : ∀ i, X i ⟶ perfectRestrictScalars (algebraMap R (S i).obj) ⋙ F)
  (j' : ∀ i, X i ⟶ perfectRestrictScalars (algebraMap R (S i).obj) ⋙ H)

/-- The points `y ∈ F(A)` and `z ∈ H(A)` correspond to each other in the fibres over the chart `g
i`: they are the images of the same point `t ∈ X_i(T)`. -/
private def Corresponds (i : ι) (A : PerfectFpAlgCat.{u} p R) (y : F.obj A) (z : H.obj A) : Prop :=
  ∃ (T : PerfectFpAlgCat.{u} p (S i).obj)
    (ψ : (perfectRestrictScalars (algebraMap R (S i).obj)).obj T ⟶ A) (t : (X i).obj T),
    F.map ψ ((j i).app T t) = y ∧ H.map ψ ((j' i).app T t) = z

variable {j j'}

private theorem Corresponds.symm {i : ι} {A : PerfectFpAlgCat.{u} p R} {y : F.obj A} {z : H.obj A}
    (h : Corresponds j j' i A y z) : Corresponds j' j i A z y := by
  obtain ⟨T, ψ, t, h, h'⟩ := h
  exact ⟨T, ψ, t, h', h⟩

private theorem Corresponds.map {i : ι} {A B : PerfectFpAlgCat.{u} p R} {y : F.obj A} {z : H.obj A}
    (h : Corresponds j j' i A y z) (φ : A ⟶ B) :
    Corresponds j j' i B (F.map φ y) (H.map φ z) := by
  obtain ⟨T, ψ, t, rfl, rfl⟩ := h
  exact ⟨T, ψ ≫ φ, t, Functor.map_comp_apply .., Functor.map_comp_apply ..⟩

variable (j j') in
/-- The subfunctor of `F × H` of the pairs of points which correspond to each other over some chart.
-/
private def correspondence : Subfunctor (FunctorToTypes.prod F H) where
  obj A := {x | ∃ i, Corresponds j j' i A x.1 x.2}
  map φ := fun _ ⟨i, h⟩ ↦ ⟨i, h.map φ⟩

/-- The projection of the correspondence to `F` sends a pair of points to its first entry. -/
private theorem whiskerLeft_correspondence_fst_app_apply {A : (PerfectFpAlgCat.{u} p R)ᵒᵖᵒᵖ}
    (x : (correspondence j j').obj A.unop.unop) :
    (Functor.whiskerLeft (unopUnop _)
      ((correspondence j j').ι ≫ FunctorToTypes.prod.fst)).app A x = x.val.1 :=
  rfl

/-- A point of `F` corresponds to at most one point of `H` over a given chart. -/
private theorem Corresponds.unique (hj : ∀ i, IsFiber π (g i) (j i))
    (hg : ∀ i, IsOpenChart (g i))
    {i : ι} {A : PerfectFpAlgCat.{u} p R} {y : F.obj A} {z z' : H.obj A}
    (h : Corresponds j j' i A y z) (h' : Corresponds j j' i A y z') : z = z' := by
  obtain ⟨T, ψ, t, rfl, rfl⟩ := h
  obtain ⟨T', ψ', t', hy, rfl⟩ := h'
  obtain ⟨A', e, χ, χ', hχ, hχ', ht⟩ :=
    (hj i).exists_map_eq_of_map_app_eq (hg i).injective hy.symm
  refine (ConcreteCategory.bijective_of_isIso (H.map e.hom)).injective ?_
  have := congrArg ((j' i).app A') ht
  simpa only [NatTrans.naturality_apply, Functor.comp_map, hχ, hχ', Functor.map_comp_apply]
    using this

/-- A point of `F` which lies over the chart `g i` corresponds to some point of `H`. -/
private theorem Corresponds.exists_of_map_eq (hj : ∀ i, IsFiber π (g i) (j i))
    {i : ι} {A : PerfectFpAlgCat.{u} p R} {y : F.obj A} {θ : S i ⟶ A}
    (hy : π.app A y = G.map θ (g i)) : ∃ z, Corresponds j j' i A y z := by
  obtain ⟨T, e, t, -, ht⟩ := (hj i).exists_app_eq hy
  exact ⟨_, T, e.inv, t, by
    rw [ht, ← Functor.map_comp_apply, e.hom_inv_id, Functor.map_id_apply], rfl⟩

private theorem Corresponds.exists_app_eq (hj : ∀ i, IsFiber π (g i) (j i))
    {i : ι} {A : PerfectFpAlgCat.{u} p R} {y : F.obj A} {z : H.obj A}
    (h : Corresponds j j' i A y z) : ∃ θ : S i ⟶ A, π.app A y = G.map θ (g i) := by
  obtain ⟨T, ψ, t, rfl, -⟩ := h
  exact ⟨_, (hj i).app_map_app t ψ⟩

/-- The projection of the correspondence to `F` is locally bijective. -/
private theorem isLocallyBijective_fst [Preorder ι] [Fact p.Prime]
    (hj : ∀ i, IsFiber π (g i) (j i))
    (hg : ∀ i, IsOpenChart (g i))
    (hcov : ∀ K : PerfectFpAlgCat.{u} p R, IsField K.obj → ∀ y : G.obj K,
      ∃ (i : ι) (θ : S i ⟶ K), G.map θ (g i) = y)
    (href : ∀ K : PerfectFpAlgCat.{u} p R, IsField K.obj → ∀ {i l : ι} (θ : S i ⟶ K)
      (θ' : S l ⟶ K), G.map θ (g i) = G.map θ' (g l) →
        ∃ r ≤ i, r ≤ l ∧ ∃ χ : S r ⟶ K, G.map χ (g r) = G.map θ (g i))
    (hjj' : ∀ {i r : ι}, r ≤ i → ∀ (T : PerfectFpAlgCat.{u} p (S r).obj) (t : (X r).obj T),
      Corresponds j j' i _ ((j r).app T t) ((j' r).app T t)) :
    Presheaf.IsLocallyInjective (perfectZariskiTopology p R)
        (Functor.whiskerLeft (unopUnop _) ((correspondence j j').ι ≫ FunctorToTypes.prod.fst)) ∧
      Presheaf.IsLocallySurjective (perfectZariskiTopology p R)
        (Functor.whiskerLeft (unopUnop _) ((correspondence j j').ι ≫ FunctorToTypes.prod.fst)) := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · rintro ⟨⟨A⟩⟩ ⟨⟨y, z⟩, i, h⟩ ⟨⟨y', z'⟩, l, h'⟩ hyy
    obtain rfl : y = y' := (whiskerLeft_correspondence_fst_app_apply _).symm.trans <|
      hyy.trans (whiskerLeft_correspondence_fst_app_apply _)
    obtain ⟨θ, hθ⟩ := h.exists_app_eq hj
    obtain ⟨θ', hθ'⟩ := h'.exists_app_eq hj
    refine IsOpenChart.sieve_mem_perfectZariskiTopology
      (x := fun r : {r // r ≤ i ∧ r ≤ l} ↦ g r) (fun r ↦ hg r) (π.app A y) (fun K hK φ ↦ ?_)
      fun B φ ⟨r, hri, hrl⟩ χ hχ ↦ ?_
    · obtain ⟨r, hri, hrl, χ, hχ⟩ := href K hK (θ ≫ φ) (θ' ≫ φ) (by
        rw [Functor.map_comp_apply, Functor.map_comp_apply, ← hθ, ← hθ'])
      exact ⟨⟨r, hri, hrl⟩, χ, hχ.trans <| (Functor.map_comp_apply ..).trans (congrArg _ hθ).symm⟩
    obtain ⟨w, T', ψ, t, hy, hw⟩ := Corresponds.exists_of_map_eq (j' := j') hj
      (y := F.map φ y) (θ := χ) ((NatTrans.naturality_apply π φ y).trans hχ.symm)
    have key {i : ι} (hri : r ≤ i) {z : H.obj A} (h : Corresponds j j' i A y z) :
        H.map φ z = w := by
      refine Corresponds.unique hj hg (h.map φ) ?_
      have := (hjj' hri T' t).map ψ
      rwa [hy, hw] at this
    exact Subtype.ext (Prod.ext rfl ((key hri h).trans (key hrl h').symm))
  · intro ⟨A⟩ (y : F.obj A)
    refine IsOpenChart.sieve_mem_perfectZariskiTopology hg (π.app A y)
      (fun K hK φ ↦ hcov K hK _) fun B φ i θ hθ ↦ ?_
    obtain ⟨w, hw⟩ := Corresponds.exists_of_map_eq (j' := j') hj
      (y := F.map φ y) (θ := θ) (by rw [NatTrans.naturality_apply, hθ])
    exact ⟨⟨⟨_, w⟩, i, hw⟩, whiskerLeft_correspondence_fst_app_apply _⟩

variable (j j') in
/-- Exchanging `F` and `H` exchanges the entries of the corresponding pairs. -/
private def correspondenceSwap :
    (correspondence j j').toFunctor ≅ (correspondence j' j).toFunctor where
  hom := { app _ := ↾fun x ↦ ⟨x.val.swap, x.property.imp fun _ h ↦ h.symm⟩ }
  inv := { app _ := ↾fun x ↦ ⟨x.val.swap, x.property.imp fun _ h ↦ h.symm⟩ }

/-- **Sheaves with the same fibres over an open cover are isomorphic.** Let `F → G` and `H → G` be
maps from Zariski sheaves on perfect `R`-algebras to a separated presheaf. Let `g i ∈ G(S i)` be
open charts, indexed by a preorder, through which all points of `G` over perfect fields factor
(`hcov`), and such that a point over a perfect field which factors through two charts factors
through a smaller third one (`href`). Let `j i : X i ⟶ F` and `j' i : X i ⟶ H` identify the same
functor `X i` with the fibres of `F` and `H` over `g i`. Suppose that for `r ≤ i` every point of
`X r` is induced by a point of `X i`, in `F` and in `H` (`hjj'`). Then `F` and `H` are isomorphic
over `G`, compatibly with all the maps `j i` and `j' i`. -/
theorem exists_iso_of_isFiber [Preorder ι] [Fact p.Prime]
    (hF : Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ F))
    (hH : Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ H))
    (hG : Presieve.IsSeparated (perfectZariskiTopology p R) (unopUnop _ ⋙ G))
    (hj : ∀ i, IsFiber π (g i) (j i)) (hj' : ∀ i, IsFiber π' (g i) (j' i))
    (hg : ∀ i, IsOpenChart (g i))
    (hcov : ∀ K : PerfectFpAlgCat.{u} p R, IsField K.obj → ∀ y : G.obj K,
      ∃ (i : ι) (θ : S i ⟶ K), G.map θ (g i) = y)
    (href : ∀ K : PerfectFpAlgCat.{u} p R, IsField K.obj → ∀ {i l : ι} (θ : S i ⟶ K)
      (θ' : S l ⟶ K), G.map θ (g i) = G.map θ' (g l) →
        ∃ r ≤ i, r ≤ l ∧ ∃ χ : S r ⟶ K, G.map χ (g r) = G.map θ (g i))
    (hjj' : ∀ {i r : ι}, r ≤ i → ∀ (T : PerfectFpAlgCat.{u} p (S r).obj) (t : (X r).obj T),
      ∃ (T' : PerfectFpAlgCat.{u} p (S i).obj)
        (ψ : (perfectRestrictScalars (algebraMap R (S i).obj)).obj T' ⟶
          (perfectRestrictScalars (algebraMap R (S r).obj)).obj T) (t' : (X i).obj T'),
        F.map ψ ((j i).app T' t') = (j r).app T t ∧ H.map ψ ((j' i).app T' t') = (j' r).app T t) :
    ∃ e : F ≅ H, e.hom ≫ π' = π ∧ ∀ i, j i ≫ Functor.whiskerLeft _ e.hom = j' i := by
  obtain ⟨_, _⟩ := isLocallyBijective_fst (j' := j') hj hg hcov href hjj'
  obtain ⟨_, _⟩ := isLocallyBijective_fst (j' := j) hj' hg hcov href
    fun h T t ↦ Corresponds.symm (hjj' h T t)
  let a := Functor.whiskerLeft (unopUnop _) ((correspondence j j').ι ≫ FunctorToTypes.prod.fst)
  let σ := Functor.isoWhiskerLeft (unopUnop _) (correspondenceSwap j j')
  let b := σ.hom ≫
    Functor.whiskerLeft (unopUnop _) ((correspondence j' j).ι ≫ FunctorToTypes.prod.fst)
  -- Sheafification inverts `a` and `b`, so `b` factors through `a` by an isomorphism `f`.
  have ha := (perfectZariskiTopology p R).W_of_isLocallyBijective_type a
  have hb := (perfectZariskiTopology p R).W_of_isLocallyBijective_type b
  have hF' := (isSheaf_iff_isSheaf_of_type _ _).2 hF
  have hH' := (isSheaf_iff_isSheaf_of_type _ _).2 hH
  let f := ObjectProperty.isoOfIsLocal ha hb hF' hH'
  have hf : a ≫ f.hom = b := ObjectProperty.comp_isoOfIsLocal_hom ha hb hF' hH'
  have hfπ : f.hom ≫ Functor.whiskerLeft _ π' = Functor.whiskerLeft _ π := by
    have h : a ≫ f.hom ≫ Functor.whiskerLeft _ π' = a ≫ Functor.whiskerLeft _ π := by
      refine (reassoc_of% hf) _ |>.trans ?_
      ext A ⟨⟨y, z⟩, i, T, ψ, t, hy, hz⟩
      -- By definition `b` sends the pair `(y, z)` to `z`, and `a` sends it to `y`.
      exact (congrArg (π'.app _) hz).symm.trans <| ((hj' i).app_map_app t ψ).trans <|
        ((hj i).app_map_app t ψ).symm.trans (congrArg (π.app _) hy)
    ext A y
    refine (hG _ (Presheaf.imageSieve_mem _ a y)).ext fun B φ ⟨x, hx⟩ ↦ ?_
    refine (NatTrans.naturality_apply _ _ _).symm.trans <|
      .trans ?_ (NatTrans.naturality_apply (Functor.whiskerLeft _ π) _ _)
    rw [← hx]
    -- The equality `h` at the pair `x`.
    exact congr($(h).app (op B) x)
  -- By definition the component of `isoWhiskerLeft (opOp _) f` at `A` is the component of `f` at
  -- `op (op A)`.
  refine ⟨Functor.isoWhiskerLeft (opOp _) f, ?_, fun i ↦ ?_⟩
  · ext A y
    exact congr($(hfπ).app (op (op A)) y)
  · ext T t
    -- The points `j i t` and `j' i t` correspond to each other.
    exact congr($(hf).app (op (op _)) ⟨((j i).app T t, (j' i).app T t), i, T, 𝟙 _, t,
      Functor.map_id_apply .., Functor.map_id_apply ..⟩)

end TauCeti.FunctorOfPoints.Perfect
