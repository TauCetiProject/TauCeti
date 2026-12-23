/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Weighted
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.FrontFace

/-!
# The weighted nerve of a diagram of quasicategories is a coCartesian fibration

Let `Φ : B ⥤ SSet` be a diagram on a category `B` whose values are quasicategories. The projection
`π Φ` of the weighted nerve `Φ.weightedNerve` to the nerve of `B` is a coCartesian fibration: it is
the coCartesian fibration that the strict diagram `Φ` classifies. An edge from `(b, x)` to `(b', y)`
is a morphism `f : b ⟶ b'` with an edge `e` of `Φ.obj b'` from the image of `x` under `Φ.map f` to
`y`, and it is coCartesian exactly when `e` is an equivalence. The transport of the fibres along `f`
is `Φ.map f`.

The proof reduces lifting problems against `π Φ` to extension problems in the values of the diagram.
Let `A` be a subcomplex of `Δ[n]` that contains the face opposite to the last vertex, and let
`A ⟶ Φ.weightedNerve` lie over a string `b₀ ⟶ ⋯ ⟶ bₙ`. The last simplices of the families, moved to
`Φ.obj bₙ` by the maps of the diagram, give a map `A ⟶ Φ.obj bₙ`, and each extension of this map to
`Δ[n]` gives an extension of `A ⟶ Φ.weightedNerve` over the string. For `A = Λ[n, i]` with
`0 < i < n` there is an extension since `Φ.obj bₙ` is a quasicategory, and for `A = Λ[n, 0]` there
is one when the initial edge of the horn is an equivalence.

## Main definitions

The names below are in the namespace `CategoryTheory.Functor.weightedNerve`.

* `cylinder Φ f`: for `f : b ⟶ b'`, the homotopy `Φ.obj b ⊗ Δ[1] ⟶ Φ.weightedNerve` over `f` from
  the inclusion of `Φ.obj b` to `Φ.map f` followed by the inclusion of `Φ.obj b'`.
* `transport Φ f`: the map `Φ.map f` as a coCartesian transport of the fibres along `f`.
* `mapCoCartesianFunctor α`: the coCartesian functor of weighted nerves that a natural
  transformation `α` of diagrams induces.

## Main results

* `innerFibration_π`, `coCartesianFibration_π`: the projection of the weighted nerve is an inner
  fibration and a coCartesian fibration.
* `isCoCartesian_iff`, `isCoCartesian_edgeMk_iff`: the coCartesian edges of the weighted nerve are
  the edges whose component in the value of the diagram is an equivalence.
* `isCoCartesian_map_ι_iff`: an edge of `Φ.obj b` is coCartesian in the weighted nerve exactly when
  it is an equivalence.

For a constant diagram the weighted nerve is a product (`constIso`), and the description of the
coCartesian edges is that of `SSet.Edge.isCoCartesian_snd_iff`.

## References

* J. Lurie, *Kerodon*, Corollary 5.3.3.16 (tag 046Y).
* J. Lurie, *Higher Topos Theory*, Proposition 3.2.5.21, where the weighted nerve is called the
  relative nerve.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

universe v u

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [Category.{v} B] {Φ Ψ Θ : B ⥤ SSet.{max u v}}

/-- The maps of the diagram compose on simplices. -/
private lemma map_app_map_app {c d e : B} {u : c ⟶ d} {v : d ⟶ e} {w : c ⟶ e} (h : u ≫ v = w)
    {n : SimplexCategoryᵒᵖ} (x : (Φ.obj c).obj n) :
    (Φ.map v).app n ((Φ.map u).app n x) = (Φ.map w).app n x := by
  rw [← h, Φ.map_comp, NatTrans.comp_app_apply]

section Extension

variable {N m : ℕ} {b : ComposableArrows B N}

/-- The image of the last simplex of the family of `s` under a morphism out of the last object of
the string. -/
private def Simplex.push (s : Simplex Φ m) {c : B} (u : s.base.obj (Fin.last m) ⟶ c) :
    (Φ.obj c) _⦋m⦌ :=
  (Φ.map u).app _ (s.fib (Fin.last m))

private lemma Simplex.map_push (s : Simplex Φ m) {c d : B} (u : s.base.obj (Fin.last m) ⟶ c)
    (v : c ⟶ d) : (Φ.map v).app _ (s.push u) = s.push (u ≫ v) :=
  map_app_map_app rfl _

/-- The passage to the last simplex is compatible with simplicial operators. -/
private lemma Simplex.push_map (s : Simplex Φ m) {l : ℕ} (g : ⦋l⦌ ⟶ ⦋m⦌) {c : B}
    (u : s.base.obj (Fin.last m) ⟶ c) :
    (s.map g).push (s.base.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last l)))) ≫ u) =
      (Φ.obj c).map g.op (s.push u) := by
  have h₁ := s.map_app_fib (Fin.le_last (g.toOrderHom (Fin.last l)))
  refine (map_push _ _ _).symm.trans ?_
  refine (congrArg _ ?_).trans ((Φ.map u).naturality_apply g.op _)
  refine ((Φ.map _).naturality_apply (g.restrictFront (Fin.last l)).op _).trans ?_
  refine (congrArg _ h₁).trans ((map_restrictFront_map_subinterval _ g _ _).trans ?_)
  exact map_subinterval_self _ _

/-- The morphism from the last object of the reindexing of `b₀ ⟶ ⋯ ⟶ b_N` along `f` to `b_j`, when
`f` takes values at most `j`. -/
private def arr {c : ComposableArrows B m} (f : ⦋m⦌ ⟶ ⦋N⦌)
    (h : c = b.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) (j : Fin (N + 1))
    (hj : f.toOrderHom (Fin.last m) ≤ j) : c.obj (Fin.last m) ⟶ b.obj j :=
  eqToHom (congrArg (·.obj (Fin.last m)) h) ≫ b.map (homOfLE hj)

private lemma arr_comp {c : ComposableArrows B m} (f : ⦋m⦌ ⟶ ⦋N⦌)
    (h : c = b.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) {j k : Fin (N + 1)}
    (hj : f.toOrderHom (Fin.last m) ≤ j) (hjk : j ≤ k) :
    arr f h j hj ≫ b.map (homOfLE hjk) = arr f h k (hj.trans hjk) := by
  rw [arr, arr, Category.assoc, ← b.map_comp]
  rfl

/-- The images in `Φ.obj b_j` of the last simplices are compatible with simplicial operators. -/
private lemma push_arr_map (s : Simplex Φ m) (f : ⦋m⦌ ⟶ ⦋N⦌)
    (h : s.base = b.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) {l : ℕ} (g : ⦋l⦌ ⟶ ⦋m⦌)
    {t : Simplex Φ l} (ht : t = s.map g) {f' : ⦋l⦌ ⟶ ⦋N⦌} (hf' : f' = g ≫ f)
    (h' : t.base = b.whiskerLeft (SimplexCategory.toCat.map f').toFunctor) {j : Fin (N + 1)}
    (hj : f.toOrderHom (Fin.last m) ≤ j) (hj' : f'.toOrderHom (Fin.last l) ≤ j) :
    t.push (arr f' h' j hj') = (Φ.obj (b.obj j)).map g.op (s.push (arr f h j hj)) := by
  subst ht hf'
  refine Eq.trans ?_ (Simplex.push_map s g _)
  congr 1
  obtain ⟨c, x, hx⟩ := s
  obtain rfl : c = _ := h
  refine (Category.id_comp _).trans ?_
  exact (b.map_comp (homOfLE _) (homOfLE _)).trans
    congr(b.map (homOfLE _) ≫ $((Category.id_comp (b.map (homOfLE hj))).symm))

/-- The inclusion of the front face `0, …, k`. -/
private abbrev front (k : Fin (m + 1)) : ⦋k⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.subinterval 0 k ((Nat.zero_add _).trans_le k.is_le)

/-- The simplex of the family of `s` at `k` is the last simplex of the family of the front face
`0, …, k` of `s`. -/
private lemma Simplex.push_map_subinterval (s : Simplex Φ m) (k : Fin (m + 1)) {c : B}
    (u : s.base.obj k ⟶ c) (hk : (front k).toOrderHom (Fin.last k) ≤ k) :
    (s.map (front k)).push (s.base.map (homOfLE hk) ≫ u) = (Φ.map u).app _ (s.fib k) := by
  refine (map_push _ _ _).symm.trans (congrArg _ ?_)
  refine ((Φ.map _).naturality_apply ((front k).restrictFront (Fin.last k)).op
    (s.fib ((front k).toOrderHom (Fin.last k)))).trans ?_
  refine (congrArg _ (s.map_app_fib hk)).trans ((Functor.map_comp_apply _ _ _ _).symm.trans ?_)
  have h : (front k).restrictFront (Fin.last k) ≫ SimplexCategory.subinterval 0
      ((front k).toOrderHom (Fin.last k)) (by simp) = 𝟙 ⦋k⦌ := by
    ext v : 3
    exact Fin.ext (by simp)
  exact .trans congr((Φ.obj (s.base.obj k)).map (Quiver.Hom.op $h) (s.fib k))
    (Functor.map_id_apply _ _ _)

section Subcomplex

variable {A : (Δ[N] : SSet.{max u v}).Subcomplex} (σ₀ : (A : SSet) ⟶ weightedNerve Φ)

/-- The value of a map `A ⟶ weightedNerve Φ` on the simplex of `A ⊆ Δ[N]` given by an operator. -/
private def simplexAt (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌)) :
    Simplex Φ m :=
  σ₀.app _ ⟨stdSimplex.objEquiv.symm f, hf⟩

private lemma simplexAt_comp (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    {l : ℕ} (g : ⦋l⦌ ⟶ ⦋m⦌) (hgf : stdSimplex.objEquiv.symm (g ≫ f) ∈ A.obj (op ⦋l⦌)) :
    simplexAt σ₀ (g ≫ f) hgf = (simplexAt σ₀ f hf).map g :=
  σ₀.naturality_apply g.op ⟨stdSimplex.objEquiv.symm f, hf⟩

variable (b : ComposableArrows B N) (h : σ₀ ≫ π Φ = A.ι ≫ SSet.yonedaEquiv.symm b)

include h in
private lemma simplexAt_base (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌)) :
    (simplexAt σ₀ f hf).base = b.whiskerLeft (SimplexCategory.toCat.map f).toFunctor :=
  (π_app _).symm.trans congr(($h).app (op ⦋m⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩)

/-- For a map `σ₀` from a subcomplex `A` of `Δ[N]` to the weighted nerve over the string
`b₀ ⟶ ⋯ ⟶ b_N`, and a simplex `f` of `A` with vertices at most `j`, the image in `Φ.obj b_j` of the
last simplex of the family of `σ₀ f`. -/
private def toObj (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    (j : Fin (N + 1)) (hj : f.toOrderHom (Fin.last m) ≤ j) : (Φ.obj (b.obj j)) _⦋m⦌ :=
  (simplexAt σ₀ f hf).push (arr f (simplexAt_base σ₀ b h f hf) j hj)

private lemma toObj_comp (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    {l : ℕ} (g : ⦋l⦌ ⟶ ⦋m⦌) {f' : ⦋l⦌ ⟶ ⦋N⦌} (hf' : f' = g ≫ f)
    (hgf : stdSimplex.objEquiv.symm f' ∈ A.obj (op ⦋l⦌)) {j : Fin (N + 1)}
    (hj : f.toOrderHom (Fin.last m) ≤ j) (hj' : f'.toOrderHom (Fin.last l) ≤ j) :
    toObj σ₀ b h f' hgf j hj' = (Φ.obj (b.obj j)).map g.op (toObj σ₀ b h f hf j hj) := by
  subst hf'
  exact push_arr_map _ _ _ g (simplexAt_comp σ₀ f hf g hgf) rfl _ _ _

private lemma map_toObj (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    {j k : Fin (N + 1)} (hj : f.toOrderHom (Fin.last m) ≤ j) (hjk : j ≤ k) :
    (Φ.map (b.map (homOfLE hjk))).app _ (toObj σ₀ b h f hf j hj) =
      toObj σ₀ b h f hf k (hj.trans hjk) := by
  rw [toObj, toObj, Simplex.map_push, arr_comp]

/-- A map `A ⟶ weightedNerve Φ` over the string `b₀ ⟶ ⋯ ⟶ b_N` gives a map `A ⟶ Φ.obj b_N`. -/
private def pushHom : (A : SSet) ⟶ Φ.obj (b.obj (Fin.last N)) where
  app m := ↾fun x ↦ toObj (m := m.unop.len) σ₀ b h (stdSimplex.objEquiv x.val) x.property
    (Fin.last N) (Fin.le_last _)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    toObj_comp σ₀ b h (stdSimplex.objEquiv x.val) x.property g.unop rfl _ _ _

private lemma pushHom_app (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌)) :
    (pushHom σ₀ b h).app _ ⟨stdSimplex.objEquiv.symm f, hf⟩ =
      toObj σ₀ b h f hf (Fin.last N) (Fin.le_last _) := rfl

/-- The simplex at `k` of the family of the value of `σ₀` at `f`, in terms of the value of `σ₀` at
the front face `0, …, k` of `f`. -/
private lemma map_eqToHom_simplexAt_fib (f : ⦋m⦌ ⟶ ⦋N⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌)) (k : Fin (m + 1)) {f' : ⦋k⦌ ⟶ ⦋N⦌}
    (hf' : f' = front k ≫ f) (hgf : stdSimplex.objEquiv.symm f' ∈ A.obj (op ⦋k⦌))
    (hk : f'.toOrderHom (Fin.last k) ≤ f.toOrderHom k) :
    (Φ.map (eqToHom (congrArg (·.obj k) (simplexAt_base σ₀ b h f hf)))).app _
        ((simplexAt σ₀ f hf).fib k) = toObj σ₀ b h f' hgf (f.toOrderHom k) hk := by
  subst hf'
  have hk' : (front k).toOrderHom (Fin.last k) ≤ k := Fin.le_def.2 (by simp)
  refine (Simplex.push_map_subinterval _ k _ hk').symm.trans ?_
  have key {s : Simplex Φ m} (hs : s.base = b.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)
      {t : Simplex Φ k} (ht : t = s.map (front k))
      (ht' : t.base = b.whiskerLeft (SimplexCategory.toCat.map (front k ≫ f)).toFunctor) :
      (s.map (front k)).push (s.base.map (homOfLE hk') ≫ eqToHom (congrArg (·.obj k) hs)) =
        t.push (arr _ ht' _ hk) := by
    subst ht
    obtain ⟨c, x, hx⟩ := s
    obtain rfl : c = _ := hs
    congr 1
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key (simplexAt_base σ₀ b h f hf) (simplexAt_comp σ₀ f hf _ hgf) _

private lemma map_app_injective {j : Fin (N + 1)} (hj : j = Fin.last N) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((Φ.map (b.map (homOfLE (Fin.le_last j)))).app n) := by
  subst hj
  have h : Φ.map (b.map (homOfLE (Fin.le_last (Fin.last N)))) = 𝟙 _ :=
    (congrArg Φ.map (b.map_id _)).trans (Φ.map_id _)
  rw [h]
  exact fun _ _ ↦ id

private lemma front_toOrderHom_last (k : Fin (m + 1)) :
    (front k).toOrderHom (Fin.last k) = k :=
  Fin.ext (by simp)

/-- The simplices of the filler: if `P₀` extends the simplices of `Φ.obj b_N` that `σ₀` gives, there
is a `j`-simplex of `Φ.obj b_j` over the front face `0, …, j` of `P₀` that extends the simplices of
`Φ.obj b_j` that `σ₀` gives. It is `P₀` for `j = N`, and it comes from `σ₀` for `j < N`. -/
private lemma exists_fib (hA : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋N⦌), f.toOrderHom (Fin.last m) ≠ Fin.last N →
      stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    {P₀ : (Φ.obj (b.obj (Fin.last N))) _⦋N⦌}
    (hP₀ : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋N⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌)),
      toObj σ₀ b h f hf (Fin.last N) (Fin.le_last _) = (Φ.obj _).map f.op P₀)
    (j : Fin (N + 1)) : ∃ x : (Φ.obj (b.obj j)) _⦋j⦌,
      (Φ.map (b.map (homOfLE (Fin.le_last j)))).app _ x = (Φ.obj _).map (front j).op P₀ ∧
        ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋j⦌) {f : ⦋l⦌ ⟶ ⦋N⦌} (_ : f = g ≫ front j)
          (hf : stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋l⦌))
          (hj : f.toOrderHom (Fin.last l) ≤ j),
          toObj σ₀ b h f hf j hj = (Φ.obj (b.obj j)).map g.op x := by
  by_cases hj : j = Fin.last N
  · obtain ⟨x, hx⟩ : ∃ x : (Φ.obj (b.obj j)) _⦋j⦌,
        (Φ.map (b.map (homOfLE (Fin.le_last j)))).app _ x = (Φ.obj _).map (front j).op P₀ := by
      subst hj
      exact ⟨P₀, congr(($((congrArg Φ.map (b.map_id _)).trans (Φ.map_id _))).app _ P₀).trans
        (map_subinterval_self _ _).symm⟩
    refine ⟨x, hx, fun g f hg hf hj' ↦ map_app_injective (b := b) hj _ ?_⟩
    rw [map_toObj, hP₀, NatTrans.naturality_apply, hx, ← Functor.map_comp_apply, ← op_comp, ← hg]
  · have hmem := hA (front j) ((front_toOrderHom_last j).trans_ne hj)
    exact ⟨toObj σ₀ b h (front j) hmem j (front_toOrderHom_last j).le,
      (map_toObj σ₀ b h _ _ _ _).trans (hP₀ _ _),
      fun g _ hg hf _ ↦ toObj_comp σ₀ b h _ hmem g hg hf _ _⟩

/-- **Extension along the projection of the weighted nerve.** Let `A` be a subcomplex of `Δ[N]` that
contains the face opposite to the last vertex, and let `σ₀ : A ⟶ weightedNerve Φ` lie over the
string `b₀ ⟶ ⋯ ⟶ b_N`. An extension to `Δ[N]` of the map `A ⟶ Φ.obj b_N` that `σ₀` gives yields an
extension of `σ₀` to `Δ[N]` over the string. -/
private lemma exists_extension
    (hA : ∀ {m : ℕ} (f : ⦋m⦌ ⟶ ⦋N⦌), f.toOrderHom (Fin.last m) ≠ Fin.last N →
      stdSimplex.objEquiv.symm f ∈ A.obj (op ⦋m⦌))
    (P : Δ[N] ⟶ Φ.obj (b.obj (Fin.last N))) (hP : A.ι ≫ P = pushHom σ₀ b h) :
    ∃ σ : Δ[N] ⟶ weightedNerve Φ, A.ι ≫ σ = σ₀ ∧ σ ≫ π Φ = SSet.yonedaEquiv.symm b := by
  obtain ⟨P₀, rfl⟩ := SSet.yonedaEquiv.symm.surjective P
  choose fib hfib₁ hfib₂ using exists_fib σ₀ b h hA (P₀ := P₀) fun {m} f hf ↦ by
    rw [← pushHom_app, ← hP]
    exact SSet.yonedaEquiv_symm_app_objEquiv_symm P₀ (m := op ⦋m⦌) f
  let s : Simplex Φ N :=
    { base := b
      fib := fib
      map_app_fib {i j} hij := by
        have hfront : front i = SimplexCategory.subinterval 0 i (by simpa using hij) ≫ front j :=
          (TauCeti.SimplexCategory.subinterval_comp_subinterval 0 i 0 0 _ _ rfl).symm
        by_cases hj : j = Fin.last N
        · refine map_app_injective (b := b) hj _ ?_
          rw [NatTrans.naturality_apply, hfib₁, ← Functor.map_comp_apply, ← op_comp, ← hfront]
          exact (map_app_map_app (b.map_comp _ _).symm _).trans (hfib₁ i)
        · -- Before the last vertex the family is given by `σ₀`.
          have hi : i ≠ Fin.last N := fun hi ↦ hj (Fin.last_le_iff.1 (hi ▸ hij))
          have hle := (front_toOrderHom_last i).le
          have hmem := hA (front i) ((front_toOrderHom_last i).trans_ne hi)
          rw [← hfib₂ j _ hfront hmem (hle.trans hij), ← map_toObj σ₀ b h _ hmem hle hij,
            hfib₂ i (𝟙 _) (Category.id_comp _).symm hmem hle, op_id, Functor.map_id_apply] }
  let t : (weightedNerve Φ) _⦋N⦌ := s
  refine ⟨SSet.yonedaEquiv.symm t, ?_,
    (SSet.yonedaEquiv_symm_comp t (π Φ)).trans (congrArg _ (π_app t))⟩
  ext ⟨⟨m⟩⟩ ⟨x, hx⟩
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  -- The value of the filler at `f` is `s.map f`, by the definition of the Yoneda equivalence.
  suffices s.map f = simplexAt σ₀ f hx from this
  refine (Simplex.ext (simplexAt_base σ₀ b h f hx) fun k ↦ ?_).symm
  exact (map_eqToHom_simplexAt_fib σ₀ b h f hx k rfl (A.map (front k).op hx)
    (congrArg f.toOrderHom (front_toOrderHom_last k)).le).trans
      (hfib₂ _ _ (f.restrictFront_comp_subinterval k).symm _ _)

private lemma exists_pushHom_app_eq (x : (A : SSet) _⦋m⦌) {s : Simplex Φ m}
    (hs : σ₀.app _ x = s) : ∃ u : s.base.obj (Fin.last m) ⟶ b.obj (Fin.last N),
      (pushHom σ₀ b h).app _ x = (Φ.map u).app _ (s.fib (Fin.last m)) := by
  subst hs
  exact ⟨_, rfl⟩

end Subcomplex

private lemma mem_horn_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : f.toOrderHom (Fin.last m) ≠ Fin.last n) :
    stdSimplex.objEquiv.symm f ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨Fin.last n, hi.symm, fun ⟨k, hk⟩ ↦ hf (le_antisymm (Fin.le_last _) ?_)⟩
  exact hk.symm.le.trans (f.toOrderHom.monotone (Fin.le_last k))

end Extension

section Cylinder

variable (Φ) {b b' : B} (f : b ⟶ b')

/-- For a morphism `f : b ⟶ b'`, the homotopy `Φ.obj b ⊗ Δ[1] ⟶ weightedNerve Φ` from the inclusion
of `Φ.obj b` to `Φ.map f` followed by the inclusion of `Φ.obj b'`. It sends a pair of a simplex `x`
and an operator `g : ⦋n⦌ ⟶ ⦋1⦌` to the reindexing of the arrow `f` along `g`, with the images of the
front faces of `x`. -/
-- As for the other maps to the weighted nerve, the string must reduce, so that the simplices of the
-- family have their stated types.
@[expose]
def cylinder : Φ.obj b ⊗ Δ[1] ⟶ weightedNerve Φ where
  app n := ↾fun p ↦
    { base := (ComposableArrows.mk₁ f).whiskerLeft
        (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor
      fib j := (Φ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le _)))).app _
        ((Φ.obj b).map
          (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1)
      map_app_fib {i j} hij := by
        refine .trans ?_ ((Φ.map _).naturality_apply _ _)
        refine .trans ?_ (congrArg _ (map_subinterval_map_subinterval (Φ.obj b) _ _ p.1).symm)
        exact map_app_map_app ((ComposableArrows.mk₁ f).map_comp (homOfLE (Fin.zero_le _))
          (homOfLE ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij))).symm _ }
  naturality m n g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Simplex.ext rfl fun j ↦ congr(($(Φ.map_id _)).app _ _).trans ?_
    refine (congrArg _ (map_restrictFront_map_subinterval (Φ.obj b) g.unop j p.1).symm).trans ?_
    exact (Φ.map _).naturality_apply _ _

@[simp]
lemma cylinder_app_base {n : SimplexCategoryᵒᵖ} (p : (Φ.obj b ⊗ Δ[1]).obj n) :
    dsimp% ((cylinder Φ f).app n p).base = (ComposableArrows.mk₁ f).whiskerLeft
      (SimplexCategory.toCat.map (stdSimplex.objEquiv p.2)).toFunctor := (rfl)

@[simp]
lemma cylinder_app_fib {n : SimplexCategoryᵒᵖ} (p : (Φ.obj b ⊗ Δ[1]).obj n)
    (j : Fin (n.unop.len + 1)) :
    dsimp% ((cylinder Φ f).app n p).fib j =
      (Φ.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le _)))).app _
        ((Φ.obj b).map
          (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)).op p.1) := (rfl)

/-- The homotopy `cylinder Φ f` lies over the edge of `f`. -/
@[reassoc (attr := simp)]
lemma cylinder_π : cylinder Φ f ≫ π Φ = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  ext n p
  exact π_app _

/-- The homotopy given by an edge `e` starts at the source of `e`. -/
private lemma ι₀_snd_yonedaEquiv_symm_edge {X S : SSet.{u}} {s t : S _⦋0⦌} (e : Edge s t) :
    ι₀ ≫ snd X _ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const s := by
  rw [ι₀_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_zero]

/-- The homotopy given by an edge `e` ends at the target of `e`. -/
private lemma ι₁_snd_yonedaEquiv_symm_edge {X S : SSet.{u}} {s t : S _⦋0⦌} (e : Edge s t) :
    ι₁ ≫ snd X _ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const t := by
  rw [ι₁_snd_assoc, const_comp, Edge.yonedaEquiv_symm_edge_app_one]

/-- The homotopy `cylinder Φ f` starts at the inclusion of `Φ.obj b`. -/
@[reassoc (attr := simp)]
lemma ι₀_cylinder : ι₀ ≫ cylinder Φ f = ι Φ b := by
  have h : ι₀ ≫ cylinder Φ f ≫ π Φ = ι Φ b ≫ π Φ := by
    rw [cylinder_π, ι_π]
    exact ι₀_snd_yonedaEquiv_symm_edge (nerve.edgeMk f)
  ext n x
  refine Simplex.ext ((π_app _).symm.trans (congr(($h).app n x).trans (π_app _))) fun j ↦ ?_
  exact (map_app_map_app ((Category.comp_id _).trans ((ComposableArrows.mk₁ f).map_id 0)) _).trans
    congr(($(Φ.map_id b)).app _ _)

/-- The homotopy `cylinder Φ f` ends at `Φ.map f`, followed by the inclusion of `Φ.obj b'`. -/
@[reassoc (attr := simp)]
lemma ι₁_cylinder : ι₁ ≫ cylinder Φ f = Φ.map f ≫ ι Φ b' := by
  have h : ι₁ ≫ cylinder Φ f ≫ π Φ = Φ.map f ≫ ι Φ b' ≫ π Φ := by
    rw [cylinder_π, ι_π]
    exact (ι₁_snd_yonedaEquiv_symm_edge (nerve.edgeMk f)).trans (comp_const _ _).symm
  ext n x
  refine Simplex.ext ((π_app _).symm.trans (congr(($h).app n x).trans (π_app _))) fun j ↦ ?_
  exact (map_app_map_app (Category.comp_id _) _).trans ((Φ.map f).naturality_apply (front j).op x)

/-- On `{x} × Δ[1]` the homotopy `cylinder Φ f` is the edge given by `f` and the degenerate edge at
the image of `x`. -/
@[simp]
lemma yonedaEquiv_lift_const_cylinder (x : (Φ.obj b) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ cylinder Φ f) =
      (edgeMk f (Edge.id ((Φ.map f).app _ x))).edge := by
  have h : (π Φ).app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ cylinder Φ f)) =
      ComposableArrows.mk₁ f := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, cylinder_π, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply, nerve.edgeMk_edge]
  refine Simplex.ext ((π_app _).symm.trans h) fun j ↦ ?_
  match j with
  | ⟨0, _⟩ =>
    refine (map_app_map_app
      ((Category.comp_id _).trans ((ComposableArrows.mk₁ f).map_id 0)) _).trans ?_
    refine congr(($(Φ.map_id b)).app _ _).trans ?_
    refine ((Φ.obj b).map_comp_apply (⦋1⦌.const ⦋0⦌ 0).op (front 0).op x).symm.trans ?_
    rw [← op_comp, Subsingleton.elim (front 0 ≫ ⦋1⦌.const ⦋0⦌ 0) (𝟙 ⦋0⦌)]
    exact (Φ.obj b).map_id_apply _ x
  | ⟨1, _⟩ =>
    refine (map_app_map_app (Category.comp_id _) _).trans ?_
    refine (congrArg _ (map_subinterval_self (Φ.obj b) _)).trans ?_
    exact ((Φ.map f).naturality_apply (⦋1⦌.const ⦋0⦌ 0).op x).trans
      congr((Φ.obj b').map (Quiver.Hom.op $(Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) _)

end Cylinder

variable [∀ b, Quasicategory (Φ.obj b)] [∀ b, Quasicategory (Ψ.obj b)]
  [∀ b, Quasicategory (Θ.obj b)]

/-- The projection of the weighted nerve of a diagram of quasicategories to the nerve of the
indexing category is an inner fibration. -/
instance innerFibration_π : InnerFibration (π Φ) where
  mem := by
    rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {σ₀ τ} sq ↦ ?_⟩
    obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
    obtain ⟨P, hP⟩ := Quasicategory.hornFilling h0 hn (pushHom σ₀ b sq.w)
    obtain ⟨σ, h₁, h₂⟩ := exists_extension σ₀ b sq.w (mem_horn_of_ne_last hn.ne) P hP.symm
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- The weighted nerve of a diagram of quasicategories is a quasicategory. -/
instance quasicategory : Quasicategory (weightedNerve Φ) :=
  quasicategory_of_innerFibration (π Φ)

section Edge

/-- A map of simplicial sets preserves the `1`-simplices that are equivalences. -/
private lemma isEquivalence_mk'_app {X Y : SSet.{u}} (g : X ⟶ Y) {s : X _⦋1⦌}
    (hs : (Edge.mk' s).IsEquivalence) : (Edge.mk' (g.app _ s)).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' s).map g) (e' := Edge.mk' (g.app _ s)) rfl).1
    (hs.map g)

variable {x y : (weightedNerve Φ) _⦋0⦌}

private lemma isCoCartesian_of_isEquivalence (e : (weightedNerve Φ).Edge x y)
    (he : (Edge.mk' (X := Φ.obj (e.edge.base.obj 1)) (e.edge.fib 1)).IsEquivalence) :
    e.IsCoCartesian (π Φ) := by
  refine Edge.isCoCartesian_of_hornFilling_zero e _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  obtain ⟨u, hu⟩ := exists_pushHom_app_eq σ₀ b hτ _ hσ₀
  obtain ⟨P, hP⟩ := Quasicategory.hornFilling_zero (pushHom σ₀ b hτ)
    ((Edge.isEquivalence_iff_of_edge_eq (by simpa using hu.symm)).1 (he.map (Φ.map u)))
  exact exists_extension σ₀ b hτ (mem_horn_of_ne_last (Fin.last_pos.ne)) P hP.symm

omit [∀ b, Quasicategory (Φ.obj b)] in
/-- An edge of the base starting at the image of `x` lifts to an edge starting at `x` whose edge of
the value of the diagram is degenerate. -/
private lemma exists_lift {t : (nerve B) _⦋0⦌} (e : Edge ((π Φ).app _ x) t) :
    ∃ (y : (weightedNerve Φ) _⦋0⦌) (f : Edge x y), (f.map (π Φ)).edge = e.edge ∧
      (Edge.mk' (X := Φ.obj (f.edge.base.obj 1)) (f.edge.fib 1)).IsEquivalence := by
  obtain ⟨b, x, rfl⟩ : ∃ b x', (ι Φ b).app _ x' = x :=
    ⟨_, _, (vertexEquiv_symm_apply _).symm.trans ((vertexEquiv Φ).symm_apply_apply x)⟩
  obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨f, hf⟩ : ∃ f : b ⟶ b', e.edge = (nerve.edgeMk f).edge :=
    nerve.exists_edge_eq_edgeMk e congr(($(ι_π b)).app _ x) rfl
  exact ⟨_, edgeMk f (Edge.id _), (Edge.map_edge _ _).trans ((π_app _).trans hf.symm),
    (Edge.isEquivalence_mk'_edge_iff _).2 (Edge.isEquivalence_id _)⟩

/-- The projection of the weighted nerve of a diagram of quasicategories to the nerve of the
indexing category is a coCartesian fibration. -/
instance coCartesianFibration_π : CoCartesianFibration (π Φ) where
  exists_isCoCartesian_lift e := by
    obtain ⟨y, f, hf, h⟩ := exists_lift e
    exact ⟨y, f, isCoCartesian_of_isEquivalence f h, hf⟩

/-- The property of a `1`-simplex of the weighted nerve that characterizes the coCartesian edges:
the edge in its family is an equivalence. -/
private def IsEquivalenceFib (s : (weightedNerve Φ) _⦋1⦌) : Prop :=
  (Edge.mk' (X := Φ.obj (s.base.obj 1)) (s.fib 1)).IsEquivalence

/-- The faces of a `2`-simplex `z` of the weighted nerve have in their families the faces of the
`2`-simplex in the family of `z`, up to a map of the diagram, so the equivalences among them have
the two-out-of-three property. -/
private lemma isEquivalenceFib_δ_one (z : (weightedNerve Φ) _⦋2⦌)
    (h₂ : IsEquivalenceFib ((weightedNerve Φ).δ 2 z))
    (h₀ : IsEquivalenceFib ((weightedNerve Φ).δ 0 z)) :
    IsEquivalenceFib ((weightedNerve Φ).δ 1 z) := by
  let w : (Φ.obj (z.base.obj 2)) _⦋2⦌ := z.fib 2
  have r (i : Fin 3) (g : ⦋1⦌ ⟶ ⦋(SimplexCategory.δ i).toOrderHom 1⦌)
      (hg : ∀ k, (g.toOrderHom k : ℕ) = (SimplexCategory.δ i).toOrderHom k) :
      (SimplexCategory.δ i).restrictFront 1 = g := by
    ext v : 3
    exact Fin.ext ((SimplexCategory.Hom.val_restrictFront_toOrderHom_apply _ _ _).trans (hg v).symm)
  have hw₂ : (Φ.map (z.base.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).app _
      (((weightedNerve Φ).δ 2 z).fib 1) = (Φ.obj _).δ 2 w := by
    refine .trans (congrArg _ ?_)
      ((z.map_app_fib (i := 1) (j := 2) (by decide)).trans (map_subinterval_eq_δ_last _ w))
    exact .trans congr((Φ.obj (z.base.obj 1)).map (Quiver.Hom.op $(r 2 (𝟙 ⦋1⦌) (by decide)))
      (z.fib 1)) (Functor.map_id_apply _ _ _)
  have hw₀ : ((weightedNerve Φ).δ 0 z).fib 1 = (Φ.obj (z.base.obj 2)).δ 0 w :=
    congr((Φ.obj (z.base.obj 2)).map (Quiver.Hom.op $(r 0 (SimplexCategory.δ 0) (by decide))) w)
  have hw₁ : ((weightedNerve Φ).δ 1 z).fib 1 = (Φ.obj (z.base.obj 2)).δ 1 w :=
    congr((Φ.obj (z.base.obj 2)).map (Quiver.Hom.op $(r 1 (SimplexCategory.δ 1) (by decide))) w)
  have key {s t : (Φ.obj (z.base.obj 2)) _⦋1⦌} (h : s = t) (hs : (Edge.mk' s).IsEquivalence) :
      (Edge.mk' t).IsEquivalence := h ▸ hs
  exact key hw₁.symm (Edge.isEquivalence_mk'_δ_one w
    (key hw₂ (isEquivalence_mk'_app (Φ.map _) h₂)) (key hw₀ h₀))

omit [∀ b, Quasicategory (Φ.obj b)] in
private lemma isEquivalenceFib_ι_app {b : B} (x : (Φ.obj b) _⦋1⦌) :
    IsEquivalenceFib ((ι Φ b).app _ x) ↔ (Edge.mk' x).IsEquivalence :=
  Edge.isEquivalence_iff_of_edge_eq (ι_app_fib_last b x)

/-- **CoCartesian edges of the weighted nerve.** An edge of the weighted nerve of a diagram of
quasicategories is coCartesian over the nerve of the indexing category exactly when the edge in its
family is an equivalence. For the edges in the form `edgeMk f e`, see
`CategoryTheory.Functor.weightedNerve.isCoCartesian_edgeMk_iff`. -/
theorem isCoCartesian_iff (e : (weightedNerve Φ).Edge x y) :
    e.IsCoCartesian (π Φ) ↔
      (Edge.mk' (X := Φ.obj (e.edge.base.obj 1)) (e.edge.fib 1)).IsEquivalence := by
  refine ⟨fun he ↦ ?_, isCoCartesian_of_isEquivalence e⟩
  -- Compare `e` with a coCartesian edge `f` over the same edge whose family is known.
  obtain ⟨z, f, hfe, hf⟩ := exists_lift (e.map (π Φ))
  obtain ⟨b', hb'⟩ := nerveEquiv.symm.surjective ((π Φ).app _ y)
  have hz : (π Φ).app _ z = nerveEquiv.symm b' := by
    rw [← (f.map (π Φ)).tgt_eq, hfe, (e.map (π Φ)).tgt_eq, hb']
  obtain ⟨y, rfl⟩ : ∃ y' : (fiber (π Φ) (nerveEquiv.symm b') : SSet) _⦋0⦌, y'.val = y :=
    ⟨_, fiber.coe_basePoint (π Φ) hb'.symm⟩
  obtain ⟨z, rfl⟩ : ∃ z' : (fiber (π Φ) (nerveEquiv.symm b') : SSet) _⦋0⦌, z'.val = z :=
    ⟨_, fiber.coe_basePoint (π Φ) hz⟩
  -- The two edges differ by an equivalence `g` of the fibre, that is of `Φ.obj b'`.
  obtain ⟨g, hg, c, -⟩ := (isCoCartesian_of_isEquivalence f hf).exists_isEquivalence he
    (by simpa only [Edge.map_edge] using hfe.symm)
  have hg' : IsEquivalenceFib (g.map (fiber (π Φ) (nerveEquiv.symm b')).ι).edge := by
    rw [← fiberIso_hom_ι, Edge.map_edge, NatTrans.comp_app_apply, isEquivalenceFib_ι_app]
    exact (Edge.isEquivalence_iff_of_edge_eq (by simp)).1 (hg.map (fiberIso Φ b').hom)
  have h := isEquivalenceFib_δ_one c.simplex (by rwa [c.d₂]) (by rwa [c.d₀])
  rwa [c.d₁] at h

/-- The edge of the weighted nerve given by a morphism `f : b ⟶ b'` and an edge `e` of `Φ.obj b'`
is coCartesian over the nerve of the indexing category exactly when `e` is an equivalence. -/
@[simp]
theorem isCoCartesian_edgeMk_iff {b b' : B} {x : (Φ.obj b) _⦋0⦌} {y : (Φ.obj b') _⦋0⦌}
    (f : b ⟶ b') (e : (Φ.obj b').Edge ((Φ.map f).app _ x) y) :
    (edgeMk f e).IsCoCartesian (π Φ) ↔ e.IsEquivalence :=
  (isCoCartesian_iff _).trans (Edge.isEquivalence_mk'_edge_iff e)

/-- An edge of a value of the diagram is coCartesian in the weighted nerve exactly when it is an
equivalence. Over a category with one object and one morphism, where `ι Φ b` is an isomorphism, this
describes all coCartesian edges. -/
@[simp]
theorem isCoCartesian_map_ι_iff {b : B} {x y : (Φ.obj b) _⦋0⦌} (e : Edge x y) :
    (e.map (ι Φ b)).IsCoCartesian (π Φ) ↔ e.IsEquivalence :=
  (isCoCartesian_iff _).trans
    ((isEquivalenceFib_ι_app e.edge).trans (Edge.isEquivalence_mk'_edge_iff e))

end Edge

section Functor

/-- The map of weighted nerves that a natural transformation of diagrams of quasicategories induces
is a coCartesian functor. -/
@[expose, simps]
def mapCoCartesianFunctor (α : Φ ⟶ Ψ) : CoCartesianFunctor (π Φ) (π Ψ) where
  hom := map α
  hom_comp := map_π α
  isCoCartesian_map e he := by
    rw [isCoCartesian_iff] at he ⊢
    exact isEquivalence_mk'_app (α.app (e.edge.base.obj 1)) he

@[simp]
lemma mapCoCartesianFunctor_id : mapCoCartesianFunctor (𝟙 Φ) = .id (π Φ) :=
  CoCartesianFunctor.ext (map_id.trans (CoCartesianFunctor.id_hom _).symm)

lemma mapCoCartesianFunctor_comp (α : Φ ⟶ Ψ) (β : Ψ ⟶ Θ) :
    mapCoCartesianFunctor (α ≫ β) = (mapCoCartesianFunctor α).comp (mapCoCartesianFunctor β) :=
  CoCartesianFunctor.ext ((map_comp α β).trans
    (CoCartesianFunctor.comp_hom (mapCoCartesianFunctor α) (mapCoCartesianFunctor β)).symm)

end Functor

section Transport

variable (Φ) {b b' : B} (f : b ⟶ b')

/-- The map `Φ.map f`, under the identifications of the fibres of the weighted nerve with the values
of the diagram, is a coCartesian transport along the edge of the morphism `f`. The homotopy sends
`{x} × Δ[1]` to the edge given by `f` and a degenerate edge of `Φ.obj b'`. -/
noncomputable def transport : CoCartesianTransport (π Φ) (nerve.edgeMk f) where
  functor := (fiberIso Φ b).hom ≫ Φ.map f ≫ (fiberIso Φ b').inv
  homotopy := (fiberIso Φ b).hom ▷ Δ[1] ≫ cylinder Φ f
  ι₀_homotopy := by rw [ι₀_comp_assoc, ι₀_cylinder, fiberIso_hom_ι]
  ι₁_homotopy := by
    rw [ι₁_comp_assoc, ι₁_cylinder, Category.assoc, Category.assoc, fiberIso_inv_ι]
  homotopy_comp := by rw [Category.assoc, cylinder_π, whiskerRight_snd_assoc]
  isCoCartesian x := by
    refine ((isCoCartesian_edgeMk_iff f (Edge.id _)).2 (Edge.isEquivalence_id _)).of_edge_eq
      ((yonedaEquiv_lift_const_cylinder Φ f ((fiberIso Φ b).hom.app _ x)).symm.trans ?_)
    rw [Edge.mk'_edge, lift_whiskerRight_assoc, const_comp]

@[simp]
lemma transport_functor :
    (transport Φ f).functor = (fiberIso Φ b).hom ≫ Φ.map f ≫ (fiberIso Φ b').inv := (rfl)

@[simp]
lemma transport_homotopy :
    (transport Φ f).homotopy = (fiberIso Φ b).hom ▷ Δ[1] ≫ cylinder Φ f := (rfl)

end Transport

end CategoryTheory.Functor.weightedNerve
