/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Criterion
import TauCeti.AlgebraicTopology.SimplicialSet.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Colimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Gluing localizations along colimits

Localizations of simplicial sets glue along pushouts of monomorphisms, along coproducts and along
colimits of sequences of monomorphisms: if the maps `f j : X j ⟶ Y j` of such a diagram are
localizations at sets `W j` of edges, then the map induced on the colimits is a localization at the
union of the images of the `W j`. The transition maps of the diagram need not send the sets `W j`
to one another.

The proof uses the criterion for localizations on equivalence classes of maps
(`SSet.isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso`): it suffices to show that,
for a quasicategory `E`, precomposition with the induced map is a bijection on equivalence classes
of maps to `E`. The function complexes out of the colimits are the limits of the function complexes
`Fun(Y j, E)` and `Fun(X j, E)`, and precomposition with each `f j` is fully faithful on homotopy
categories. A vertex or an edge of a limit is a strictly compatible family, whereas the
localizations only provide families compatible up to equivalence. For pushouts and sequences these
are made strict one piece at a time, because restriction along a monomorphism is a categorical
fibration of functor quasicategories.

## Main results

* `SSet.IsLocalization.of_isPushout`: localizations glue along pushouts of monomorphisms.
* `SSet.IsLocalization.of_isColimit_cofan`: a coproduct of localizations is a localization.
* `SSet.IsLocalization.of_isColimit_nat`: localizations glue along sequences of monomorphisms.

## References

* J. Lurie, *Kerodon*, §6.3. Proposition 6.3.5.3 (tag 01N7) and Corollary 6.3.2.12 (tag 05ZQ) are
  variants in which the sets of edges are compatible with the transition maps.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open HomotopyCategory

/-! ### Squares

A commutative square with sides `p : A₁ ⟶ A₀` and `q : B₁ ⟶ B₀` and comparison maps `φ₁` and `φ₀`
that are fully faithful on homotopy categories. Vertices and edges of `A₁` over given ones of `A₀`
are found from their images in `B₁`. -/

section Square

variable {A₁ A₀ B₁ B₀ : SSet.{u}} {p : A₁ ⟶ A₀} {φ₁ : A₁ ⟶ B₁} {φ₀ : A₀ ⟶ B₀} {q : B₁ ⟶ B₀}

/-- An edge is an equivalence if its image under a map that is fully faithful on homotopy categories
is homotopic to an equivalence. -/
private lemma isEquivalence_of_homMk_map_eq [Quasicategory A₁] [Quasicategory B₁] (φ : A₁ ⟶ B₁)
    [(mapHomotopyCategory φ).Full] [(mapHomotopyCategory φ).Faithful] {x y : A₁ _⦋0⦌}
    {δ : Edge x y} {θ : Edge (φ.app _ x) (φ.app _ y)} (h : homMk (δ.map φ) = homMk θ)
    (hθ : θ.IsEquivalence) : δ.IsEquivalence :=
  (reflectsIsomorphisms_mapHomotopyCategory_iff φ).1 inferInstance _
    ((Edge.isEquivalence_iff_of_homMk_eq h).2 hθ)

/-- A commutative square of simplicial sets, evaluated at a simplex. -/
private lemma app_app_eq (w : p ≫ φ₀ = φ₁ ≫ q) {n : SimplexCategoryᵒᵖ} (a : A₁.obj n) :
    q.app _ (φ₁.app _ a) = φ₀.app _ (p.app _ a) := by
  rw [← NatTrans.comp_app_apply, ← w, NatTrans.comp_app_apply]

/-- **Extending edges.** Suppose that the image in `B₀` of an edge `δ₀` of `A₀` is homotopic to the
image of an edge `θ` of `B₁`. Then `δ₀` lifts strictly to an edge of `A₁` whose image in `B₁` is
homotopic to `θ`. -/
private lemma exists_edge_of_homMk_eq [Quasicategory A₀] [Quasicategory A₁]
    (w : p ≫ φ₀ = φ₁ ≫ q) [InnerFibration p]
    [(mapHomotopyCategory φ₁).Full] [(mapHomotopyCategory φ₀).Faithful]
    {a a' : A₁ _⦋0⦌} (θ : Edge (φ₁.app _ a) (φ₁.app _ a')) (δ₀ : Edge (p.app _ a) (p.app _ a'))
    (h : homMk (δ₀.map φ₀) = homMk ((θ.map q).ofEq (app_app_eq w a) (app_app_eq w a'))) :
    ∃ δ : Edge a a', δ.map p = δ₀ ∧ homMk (δ.map φ₁) = homMk θ := by
  obtain ⟨d, hd⟩ := exists_homMk_map_eq φ₁ θ
  have hd₀ : homMk (d.map p) = homMk δ₀ := by
    refine homMk_eq_of_homMk_map_eq φ₀ (Eq.trans ?_ h.symm)
    rw [← homMk_ofEq_congr (homMk_map_congr q hd) (app_app_eq w a) (app_app_eq w a')]
    exact congrArg _ (Edge.ext (app_app_eq w d.edge).symm)
  obtain ⟨δ, hδ, hδ'⟩ := InnerFibration.exists_map_eq_and_homMk_eq p d δ₀ hd₀
  exact ⟨δ, hδ, (homMk_map_congr φ₁ hδ').trans hd⟩

/-- **Extending vertices.** Let `e` be an equivalence of `B₁` from the image of a vertex of `A₁` to
`b`, and `α₀` an equivalence of `B₀` from the image of a vertex `a₀` of `A₀` to `q b`. Then `a₀`
lifts strictly to a vertex `a` of `A₁`, and `α₀` to an equivalence from the image of `a` to `b`. -/
private lemma exists_vertex_of_edge [Quasicategory A₀] [Quasicategory B₀]
    [Quasicategory B₁] (w : p ≫ φ₀ = φ₁ ≫ q) [CategoricalFibration p] [InnerFibration q]
    [(mapHomotopyCategory φ₀).Full] [(mapHomotopyCategory φ₀).Faithful]
    {a' : A₁ _⦋0⦌} {b : B₁ _⦋0⦌} (e : Edge (φ₁.app _ a') b) (he : e.IsEquivalence)
    {a₀ : A₀ _⦋0⦌} (α₀ : Edge (φ₀.app _ a₀) (q.app _ b)) (hα₀ : α₀.IsEquivalence) :
    ∃ (a : A₁ _⦋0⦌) (α : Edge (φ₁.app _ a) b), α.IsEquivalence ∧ p.app _ a = a₀ ∧
      q.app _ α.edge = α₀.edge := by
  -- Fullness of `φ₀` gives an equivalence `γ` from `a₀` to `p a'` that compares `α₀` with `q e`.
  let e₀ : Edge (φ₀.app _ (p.app _ a')) (q.app _ b) := (e.map q).ofEq (app_app_eq w a') rfl
  have he₀ : e₀.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (he.map q)
  have := he₀.isIso_homotopyCategoryHomMk
  obtain ⟨θ, hθ⟩ := homMk_surjective (homMk α₀ ≫ inv (homMk e₀))
  rw [IsIso.eq_comp_inv] at hθ
  obtain ⟨γ, hγ⟩ := exists_homMk_map_eq φ₀ θ
  rw [← hγ] at hθ
  obtain ⟨c₀⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hθ
  have hγ' : γ.IsEquivalence := isEquivalence_of_homMk_map_eq φ₀ rfl (c₀.isEquivalence₀₁ he₀ hα₀)
  -- Lift `γ` along `p`; the composite of the lift with `e` then lies over `α₀` up to homotopy.
  obtain ⟨a, f, hf, hfγ⟩ := CategoricalFibration.exists_isEquivalence_lift_target p a' γ hγ'
  obtain rfl : p.app _ a = a₀ := by
    rw [← f.src_eq, ← γ.src_eq, ← hfγ, δ_naturality_apply]
  obtain rfl : f.map p = γ := Edge.ext hfγ
  obtain ⟨α', ⟨c⟩⟩ := Edge.exists_compStruct (f.map φ₁) e
  have hα' : homMk (α'.map q) = homMk (α₀.ofEq (app_app_eq w a).symm rfl) := by
    have hc := homMk_comp_homMk ((c.map q).ofEq
      (f₀₁ := (f.map p).map φ₀) (f₁₂ := e₀) (f₀₂ := (α'.map q).ofEq (app_app_eq w a) rfl)
      (app_app_eq w f.edge) rfl rfl)
    exact homMk_ofEq_congr (hc.symm.trans hθ) (app_app_eq w a).symm rfl
  obtain ⟨α, hα, hαα'⟩ := InnerFibration.exists_map_eq_and_homMk_eq q α' _ hα'
  exact ⟨a, α,
    (Edge.isEquivalence_iff_of_homMk_eq hαα').2 (c.isEquivalence₀₂ (hf.map φ₁) he), rfl,
    congrArg Edge.edge hα⟩

/-- If the maps `b i` are jointly injective on vertices, then a `1`-simplex whose images are given
edges between the images of `x` and `y` is an edge from `x` to `y`. -/
private lemma exists_edge_of_forall_app_eq {ι : Type*} {B : SSet.{u}} {B' : ι → SSet.{u}}
    {b : ∀ i, B ⟶ B' i}
    (hb : ∀ v v' : B _⦋0⦌, (∀ i, (b i).app _ v = (b i).app _ v') → v = v') {x y : B _⦋0⦌}
    (e : ∀ i, Edge ((b i).app _ x) ((b i).app _ y))
    (h : ∃ s : B _⦋1⦌, ∀ i, (b i).app _ s = (e i).edge) :
    ∃ e' : Edge x y, ∀ i, e'.map (b i) = e i := by
  obtain ⟨s, hs⟩ := h
  exact ⟨.mk s (hb _ _ fun i ↦ by rw [δ_naturality_apply, hs, (e i).src_eq])
    (hb _ _ fun i ↦ by rw [δ_naturality_apply, hs, (e i).tgt_eq]), fun i ↦ Edge.ext (hs i)⟩

end Square

/-! ### Pullbacks

A map `φ` from the pullback `A` of `A₁ ⟶ A₀ ⟵ A₂` to the pullback `B` of `B₁ ⟶ B₀ ⟵ B₂`, induced by
maps that are fully faithful on homotopy categories. -/

section Pullback

variable {A A₁ A₂ A₀ B B₁ B₂ B₀ : SSet.{u}} {a₁ : A ⟶ A₁} {a₂ : A ⟶ A₂} {p : A₁ ⟶ A₀}
  {p₂ : A₂ ⟶ A₀} {b₁ : B ⟶ B₁} {b₂ : B ⟶ B₂} {q : B₁ ⟶ B₀} {q₂ : B₂ ⟶ B₀}
  {φ : A ⟶ B} {φ₁ : A₁ ⟶ B₁} {φ₂ : A₂ ⟶ B₂} {φ₀ : A₀ ⟶ B₀}

/-- A pullback of simplicial sets is a pullback of sets in each degree. -/
private lemma isPullback_app (hB : IsPullback b₁ b₂ q q₂) (n : SimplexCategoryᵒᵖ) :
    IsPullback (b₁.app n) (b₂.app n) (q.app n) (q₂.app n) :=
  hB.map ((evaluation _ _).obj n)

/-- Edges of a pullback are given by pairs of edges with the same image. -/
private lemma exists_edge_of_isPullback (hB : IsPullback b₁ b₂ q q₂) {x y : B _⦋0⦌}
    (e₁ : Edge (b₁.app _ x) (b₁.app _ y)) (e₂ : Edge (b₂.app _ x) (b₂.app _ y))
    (h : q.app _ e₁.edge = q₂.app _ e₂.edge) :
    ∃ e : Edge x y, e.map b₁ = e₁ ∧ e.map b₂ = e₂ := by
  obtain ⟨s, hs₁, hs₂⟩ := Limits.Types.exists_of_isPullback (isPullback_app hB _) _ _ h
  refine ⟨.mk s (Limits.Types.ext_of_isPullback (isPullback_app hB _) ?_ ?_)
    (Limits.Types.ext_of_isPullback (isPullback_app hB _) ?_ ?_), Edge.ext hs₁, Edge.ext hs₂⟩
  · rw [δ_naturality_apply, hs₁, e₁.src_eq]
  · rw [δ_naturality_apply, hs₂, e₂.src_eq]
  · rw [δ_naturality_apply, hs₁, e₁.tgt_eq]
  · rw [δ_naturality_apply, hs₂, e₂.tgt_eq]

/-- If both projections of a vertex `b` of `B` are equivalent to images of vertices of `A₁` and
`A₂`, then `b` receives an edge from the image of a vertex of `A` whose projections are
equivalences. -/
private lemma exists_vertex_of_isPullback [Quasicategory A₀] [Quasicategory B₀]
    [Quasicategory B₁] [CategoricalFibration p] [InnerFibration q]
    [(mapHomotopyCategory φ₀).Full] [(mapHomotopyCategory φ₀).Faithful]
    (hA : IsPullback a₁ a₂ p p₂) (hB : IsPullback b₁ b₂ q q₂)
    (h₁ : a₁ ≫ φ₁ = φ ≫ b₁) (h₂ : a₂ ≫ φ₂ = φ ≫ b₂) (w₁ : p ≫ φ₀ = φ₁ ≫ q)
    (w₂ : p₂ ≫ φ₀ = φ₂ ≫ q₂) (b : B _⦋0⦌) {x₁ : A₁ _⦋0⦌} (e₁ : Edge (φ₁.app _ x₁) (b₁.app _ b))
    (he₁ : e₁.IsEquivalence) {x₂ : A₂ _⦋0⦌} (e₂ : Edge (φ₂.app _ x₂) (b₂.app _ b))
    (he₂ : e₂.IsEquivalence) :
    ∃ (a : A _⦋0⦌) (e : Edge (φ.app _ a) b), (e.map b₁).IsEquivalence ∧
      (e.map b₂).IsEquivalence := by
  let α₀ : Edge (φ₀.app _ (p₂.app _ x₂)) (q.app _ (b₁.app _ b)) :=
    (e₂.map q₂).ofEq (app_app_eq w₂ x₂) (app_app_eq hB.w b)
  obtain ⟨y₁, α₁, hα₁, hy₁, hα⟩ := exists_vertex_of_edge w₁ e₁ he₁ α₀
    ((Edge.isEquivalence_ofEq_iff _ _).2 (he₂.map q₂))
  obtain ⟨a, rfl, rfl⟩ := Limits.Types.exists_of_isPullback (isPullback_app hA _) _ _ hy₁
  obtain ⟨e, he, he'⟩ := exists_edge_of_isPullback hB (x := φ.app _ a) (y := b)
    (α₁.ofEq (app_app_eq h₁ a).symm rfl) (e₂.ofEq (app_app_eq h₂ a).symm rfl) hα
  refine ⟨a, e, ?_, ?_⟩
  · rw [he]
    exact (Edge.isEquivalence_ofEq_iff _ _).2 hα₁
  · rw [he']
    exact (Edge.isEquivalence_ofEq_iff _ _).2 he₂

/-- An equivalence between the images in `B` of two vertices of `A` implies that these vertices are
joined by an edge of `A` whose projections are equivalences. -/
private lemma exists_edge_of_edge_map_of_isPullback [Quasicategory A₀]
    [Quasicategory A₁] [Quasicategory A₂] [Quasicategory B₁] [Quasicategory B₂]
    [InnerFibration p] [(mapHomotopyCategory φ₀).Faithful]
    [(mapHomotopyCategory φ₁).Full] [(mapHomotopyCategory φ₁).Faithful]
    [(mapHomotopyCategory φ₂).Full] [(mapHomotopyCategory φ₂).Faithful]
    (hA : IsPullback a₁ a₂ p p₂) (hB : b₁ ≫ q = b₂ ≫ q₂)
    (h₁ : a₁ ≫ φ₁ = φ ≫ b₁) (h₂ : a₂ ≫ φ₂ = φ ≫ b₂) (w₁ : p ≫ φ₀ = φ₁ ≫ q)
    (w₂ : p₂ ≫ φ₀ = φ₂ ≫ q₂) {a a' : A _⦋0⦌} (θ : Edge (φ.app _ a) (φ.app _ a'))
    (hθ : θ.IsEquivalence) :
    ∃ δ : Edge a a', (δ.map a₁).IsEquivalence ∧ (δ.map a₂).IsEquivalence := by
  let θ₁ := (θ.map b₁).ofEq (app_app_eq h₁ a) (app_app_eq h₁ a')
  let θ₂ := (θ.map b₂).ofEq (app_app_eq h₂ a) (app_app_eq h₂ a')
  have hθ₁ : θ₁.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (hθ.map b₁)
  have hθ₂ : θ₂.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (hθ.map b₂)
  obtain ⟨d₂, hd₂⟩ := exists_homMk_map_eq φ₂ θ₂
  let δ₀ := (d₂.map p₂).ofEq (app_app_eq hA.w a) (app_app_eq hA.w a')
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_edge_of_homMk_eq w₁ θ₁ δ₀ (by
    have hv (x : A _⦋0⦌) : q₂.app _ (φ₂.app _ (a₂.app _ x)) = φ₀.app _ (p.app _ (a₁.app _ x)) :=
      (app_app_eq w₂ _).trans (congrArg _ (app_app_eq hA.w x))
    refine Eq.trans (congrArg _ (Edge.ext ?_))
      ((homMk_ofEq_congr (homMk_map_congr q₂ hd₂) (hv a) (hv a')).trans
        (congrArg _ (Edge.ext ?_)))
    · exact (app_app_eq w₂ d₂.edge).symm
    · exact app_app_eq hB θ.edge)
  obtain ⟨δ, rfl, rfl⟩ := exists_edge_of_isPullback hA δ₁ d₂ (congrArg Edge.edge hδ₁)
  exact ⟨δ, isEquivalence_of_homMk_map_eq φ₁ hδ₁' hθ₁, isEquivalence_of_homMk_map_eq φ₂ hd₂ hθ₂⟩

end Pullback

/-! ### Towers

A map `φ` from the limit `A` of a tower `⋯ ⟶ A' 1 ⟶ A' 0` to the limit `B` of a tower
`⋯ ⟶ B' 1 ⟶ B' 0`, induced by maps that are fully faithful on homotopy categories. -/

section Tower

variable {A B : SSet.{u}} {A' B' : ℕ → SSet.{u}} {p : ∀ n, A' (n + 1) ⟶ A' n}
  {q : ∀ n, B' (n + 1) ⟶ B' n} {a : ∀ n, A ⟶ A' n} {b : ∀ n, B ⟶ B' n} {φ : A ⟶ B}
  {φ' : ∀ n, A' n ⟶ B' n}

/-- The maps `a n : A ⟶ A' n` exhibit `A` as the limit of the tower of the maps `p n`: a compatible
family of simplices of the `A' n` comes from a unique simplex of `A`. -/
private def IsTowerLimit (p : ∀ n, A' (n + 1) ⟶ A' n) (a : ∀ n, A ⟶ A' n) : Prop :=
  (∀ n, a (n + 1) ≫ p n = a n) ∧ ∀ (m : ℕ) (s : ∀ n, (A' n) _⦋m⦌),
    (∀ n, (p n).app _ (s (n + 1)) = s n) → ∃! x : A _⦋m⦌, ∀ n, (a n).app _ x = s n

/-- Simplices of the limit of a tower are determined by their projections. -/
private lemma IsTowerLimit.ext (hB : IsTowerLimit q b) {m : ℕ} {x y : B _⦋m⦌}
    (h : ∀ n, (b n).app _ x = (b n).app _ y) : x = y :=
  (hB.2 m (fun n ↦ (b n).app _ y) fun n ↦ by rw [← hB.1 n, NatTrans.comp_app_apply]).unique
    h fun _ ↦ rfl

/-- Edges of the limit of a tower are given by compatible families of edges. -/
private lemma IsTowerLimit.exists_edge (hB : IsTowerLimit q b) {x y : B _⦋0⦌}
    (e : ∀ n, Edge ((b n).app _ x) ((b n).app _ y))
    (h : ∀ n, (q n).app _ (e (n + 1)).edge = (e n).edge) :
    ∃ e' : Edge x y, ∀ n, e'.map (b n) = e n :=
  exists_edge_of_forall_app_eq (fun _ _ ↦ hB.ext) e (hB.2 1 (fun n ↦ (e n).edge) h).exists

variable [∀ n, Quasicategory (A' n)] [∀ n, Quasicategory (B' n)]
  [∀ n, (mapHomotopyCategory (φ' n)).Full] [∀ n, (mapHomotopyCategory (φ' n)).Faithful]

/-- If every projection of a vertex `y` of `B` is equivalent to the image of a vertex of `A' n`,
then `y` receives an edge from the image of a vertex of `A` whose projections are equivalences. -/
private lemma IsTowerLimit.exists_vertex (hA : IsTowerLimit p a) (hB : IsTowerLimit q b)
    [∀ n, CategoricalFibration (p n)] [∀ n, InnerFibration (q n)]
    (h : ∀ n, a n ≫ φ' n = φ ≫ b n) (w : ∀ n, p n ≫ φ' n = φ' (n + 1) ≫ q n) (y : B _⦋0⦌)
    (hy : ∀ n, ∃ (x : (A' n) _⦋0⦌) (e : Edge ((φ' n).app _ x) ((b n).app _ y)), e.IsEquivalence) :
    ∃ (x : A _⦋0⦌) (e : Edge (φ.app _ x) y), ∀ n, (e.map (b n)).IsEquivalence := by
  -- `S n` is the set of solutions at the stage `n`; solutions extend to the next stage.
  let S (n : ℕ) := {s : Σ x : (A' n) _⦋0⦌, Edge ((φ' n).app _ x) ((b n).app _ y) //
    s.2.IsEquivalence}
  have hb (n : ℕ) : (b n).app _ y = (q n).app _ ((b (n + 1)).app _ y) := by
    rw [← hB.1 n, NatTrans.comp_app_apply]
  have step (n : ℕ) (s : S n) : ∃ s' : S (n + 1), (p n).app _ s'.val.1 = s.val.1 ∧
      (q n).app _ s'.val.2.edge = s.val.2.edge := by
    obtain ⟨x, e, he⟩ := hy (n + 1)
    obtain ⟨x', α, hα, hx, hαs⟩ := exists_vertex_of_edge (w n) e he (s.val.2.ofEq rfl (hb n))
      ((Edge.isEquivalence_ofEq_iff _ _).2 s.property)
    exact ⟨⟨⟨x', α⟩, hα⟩, hx, hαs⟩
  choose next h₁ h₂ using step
  obtain ⟨x₀, e₀, he₀⟩ := hy 0
  let s (n : ℕ) : S n := Nat.rec (motive := S) ⟨⟨x₀, e₀⟩, he₀⟩ next n
  obtain ⟨x, hx, -⟩ := hA.2 0 (fun n ↦ (s n).val.1) fun n ↦ h₁ n (s n)
  obtain ⟨e, he⟩ := hB.exists_edge (x := φ.app _ x) (y := y)
    (fun n ↦ (s n).val.2.ofEq (by rw [← hx n, app_app_eq (h n)]) rfl) fun n ↦ h₂ n (s n)
  refine ⟨x, e, fun n ↦ ?_⟩
  rw [he n]
  exact (Edge.isEquivalence_ofEq_iff _ _).2 (s n).property

/-- An equivalence between the images in `B` of two vertices of `A` implies that these vertices are
joined by an edge of `A` whose projections are equivalences. -/
private lemma IsTowerLimit.exists_edge_of_edge_map [∀ n, InnerFibration (p n)]
    (hA : IsTowerLimit p a) (hB : ∀ n, b (n + 1) ≫ q n = b n) (h : ∀ n, a n ≫ φ' n = φ ≫ b n)
    (w : ∀ n, p n ≫ φ' n = φ' (n + 1) ≫ q n) {x x' : A _⦋0⦌} (θ : Edge (φ.app _ x) (φ.app _ x'))
    (hθ : θ.IsEquivalence) : ∃ δ : Edge x x', ∀ n, (δ.map (a n)).IsEquivalence := by
  let θ' (n : ℕ) : Edge ((φ' n).app _ ((a n).app _ x)) ((φ' n).app _ ((a n).app _ x')) :=
    (θ.map (b n)).ofEq (app_app_eq (h n) x) (app_app_eq (h n) x')
  -- `S n` is the set of solutions at the stage `n`; solutions extend to the next stage.
  let S (n : ℕ) := {δ : Edge ((a n).app _ x) ((a n).app _ x') //
    homMk (δ.map (φ' n)) = homMk (θ' n)}
  have ha (n : ℕ) (x : A _⦋0⦌) : (a n).app _ x = (p n).app _ ((a (n + 1)).app _ x) := by
    rw [← hA.1 n, NatTrans.comp_app_apply]
  have step (n : ℕ) (s : S n) : ∃ s' : S (n + 1), (p n).app _ s'.val.edge = s.val.edge := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_edge_of_homMk_eq (w n) (θ' (n + 1))
      (s.val.ofEq (ha n x) (ha n x')) (by
        refine Eq.trans (homMk_ofEq_congr s.property (congrArg _ (ha n x))
          (congrArg _ (ha n x'))) (congrArg _ (Edge.ext ?_))
        exact congr($((hB n).symm).app _ θ.edge))
    exact ⟨⟨δ, hδ'⟩, congrArg Edge.edge hδ⟩
  choose next hnext using step
  obtain ⟨d, hd⟩ := exists_homMk_map_eq (φ' 0) (θ' 0)
  let s (n : ℕ) : S n := Nat.rec (motive := S) ⟨d, hd⟩ next n
  obtain ⟨δ, hδ⟩ := hA.exists_edge (fun n ↦ (s n).val) fun n ↦ hnext n (s n)
  refine ⟨δ, fun n ↦ isEquivalence_of_homMk_map_eq (φ' n) (θ := θ' n) ?_ ?_⟩
  · rw [hδ n]
    exact (s n).property
  · exact (Edge.isEquivalence_ofEq_iff _ _).2 (hθ.map (b n))

/-- The function complex out of the colimit of a sequence is the limit of the tower of function
complexes. -/
private lemma isTowerLimit_pre_app {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (E : SSet.{u}) :
    IsTowerLimit (fun n ↦ (pre (F.map (homOfLE (n.le_add_right 1)))).app E)
      (fun n ↦ (pre (show F.obj n ⟶ c.pt from c.ι.app n)).app E) :=
  ⟨fun n ↦ by rw [← NatTrans.comp_app, ← pre_map, c.w],
    fun _ s hs ↦ existsUnique_pre_app_app_eq_of_nat hc E s hs⟩

end Tower

/-! ### Localizations -/

/-- Edges of the function complex out of a coproduct are given by families of edges. -/
private lemma exists_edge_of_cofan {ι : Type w} {X : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) {E : SSet.{u}} {x y : ((ihom c.pt).obj E) _⦋0⦌}
    (e : ∀ j, Edge (((pre (c.inj j)).app E).app _ x) (((pre (c.inj j)).app E).app _ y)) :
    ∃ e' : Edge x y, ∀ j, e'.map ((pre (c.inj j)).app E) = e j :=
  exists_edge_of_forall_app_eq
    (fun _ _ h ↦ (existsUnique_pre_app_app_eq_of_cofan hc E _).unique h fun _ ↦ rfl) e
    (existsUnique_pre_app_app_eq_of_cofan hc E fun j ↦ (e j).edge).exists

variable {C D : SSet.{u}} {W : Set (C _⦋1⦌)} {f : C ⟶ D}

/-- The criterion for localizations, on vertices and edges of the functor quasicategories. -/
private lemma isLocalization_of_vertices
    (hW : ∀ w ∈ W, IsIso (homMk ((Edge.mk' w).map f)))
    (h₁ : ∀ (E : SSet.{u}) [Quasicategory E] (v : ((ihom C).obj E) _⦋0⦌),
      (∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) →
      ∃ (x : ((ihom D).obj E) _⦋0⦌) (e : Edge (((pre f).app E).app _ x) v), e.IsEquivalence)
    (h₂ : ∀ (E : SSet.{u}) [Quasicategory E] {x x' : ((ihom D).obj E) _⦋0⦌}
      (θ : Edge (((pre f).app E).app _ x) (((pre f).app E).app _ x')), θ.IsEquivalence →
      ∃ δ : Edge x x', δ.IsEquivalence) : IsLocalization f W := by
  refine isLocalization_iff_exists_nonempty_iso_and_forall_nonempty_iso.2
    ⟨hW, fun E _ ↦ ⟨fun g hg ↦ ?_, fun h h' i ↦ ?_⟩⟩
  · obtain ⟨x, e, he⟩ := h₁ E ((ihomObj₀Equiv _ _).symm g) (by rwa [Equiv.apply_symm_apply])
    obtain ⟨h, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective x
    refine ⟨h, ?_⟩
    rw [← pre_app_app_ihomObj₀Equiv_symm]
    exact nonempty_iso_mk_iff.2 ⟨e, he⟩
  · rw [← pre_app_app_ihomObj₀Equiv_symm, ← pre_app_app_ihomObj₀Equiv_symm] at i
    obtain ⟨θ, hθ⟩ := nonempty_iso_mk_iff.1 i
    exact nonempty_iso_mk_iff.2 (h₂ E θ hθ)

namespace IsLocalization

/-- A vertex of `Fun(C, E)` inverting `W` receives an equivalence from the restriction of a vertex
of `Fun(D, E)`. -/
private lemma exists_edge_pre (hf : IsLocalization f W) {E : SSet.{u}} [Quasicategory E]
    (v : ((ihom C).obj E) _⦋0⦌)
    (hv : ∀ w ∈ W, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) :
    ∃ (x : ((ihom D).obj E) _⦋0⦌) (e : Edge (((pre f).app E).app _ x) v), e.IsEquivalence := by
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  rw [Equiv.apply_symm_apply] at hv
  obtain ⟨h, e, he⟩ := hf.exists_factorization_up_to_equivalence g hv
  exact ⟨(ihomObj₀Equiv _ _).symm h, e.ofEq (pre_app_app_ihomObj₀Equiv_symm f h).symm rfl,
    (Edge.isEquivalence_ofEq_iff _ _).2 he⟩

/-- If a vertex of `Fun(C, E)` inverts the image of `V` under `r`, then its restriction along `r`
inverts `V`. -/
private lemma isEquivalence_map_ihomObj₀Equiv_pre {C' E : SSet.{u}} (r : C' ⟶ C)
    {V : Set (C' _⦋1⦌)} (v : ((ihom C).obj E) _⦋0⦌)
    (hv : ∀ w ∈ r.app _ '' V, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence) :
    ∀ w ∈ V, ((Edge.mk' w).map
      (ihomObj₀Equiv _ _ (((pre r).app E).app _ v))).IsEquivalence := by
  intro w hw
  obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  have := hv _ ⟨w, hw, rfl⟩
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply] at this
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 this
  simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply]

/-- Precomposition with a localization is full on homotopy categories. -/
private lemma full_mapHomotopyCategory_pre_app (hf : IsLocalization f W) (E : SSet.{u})
    [Quasicategory E] : (mapHomotopyCategory ((pre f).app E)).Full :=
  (hf.fullyFaithfulMapHomotopyCategoryPreApp E).full

/-- Precomposition with a localization is faithful on homotopy categories. -/
private lemma faithful_mapHomotopyCategory_pre_app (hf : IsLocalization f W) (E : SSet.{u})
    [Quasicategory E] : (mapHomotopyCategory ((pre f).app E)).Faithful :=
  (hf.fullyFaithfulMapHomotopyCategoryPreApp E).faithful

/-- An edge of the function complex out of a pushout is an equivalence if both restrictions are. -/
private lemma isEquivalence_of_isPushout {X₀ X₁ X₂ X E : SSet.{u}} [Quasicategory E]
    {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {b : X₂ ⟶ X} (hX : IsPushout t l r b)
    {F G : ((ihom X).obj E) _⦋0⦌} (α : Edge F G)
    (h₁ : (α.map ((pre r).app E)).IsEquivalence) (h₂ : (α.map ((pre b).app E)).IsEquivalence) :
    α.IsEquivalence := by
  refine Edge.isEquivalence_of_forall_exists_map_pre α fun x ↦ ?_
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Limits.Types.eq_or_eq_of_isPushout
    (hX.map ((evaluation _ _).obj (op ⦋0⦌))) x
  · exact ⟨_, r, y, hy, h₁⟩
  · exact ⟨_, b, y, hy, h₂⟩

/-- An edge of the function complex out of a colimit is an equivalence if all restrictions are. -/
private lemma isEquivalence_of_isColimit {J : Type*} [Category* J] {F : J ⥤ SSet.{u}}
    {c : Cocone F} (hc : IsColimit c) {E : SSet.{u}} [Quasicategory E]
    {x y : ((ihom c.pt).obj E) _⦋0⦌} (α : Edge x y)
    (h : ∀ j, (α.map ((pre (c.ι.app j)).app E)).IsEquivalence) : α.IsEquivalence :=
  Edge.isEquivalence_of_forall_exists_map_pre α fun x ↦
    have ⟨j, y, hy⟩ := exists_ι_app_eq_of_isColimit hc x
    ⟨_, c.ι.app j, y, hy, h j⟩

/-- The map `f` inverts the image of `V`, if it extends a localization at `V`. -/
private lemma isIso_homMk_map_of_mem_image {C' D' : SSet.{u}} {f' : C' ⟶ D'} {r : C' ⟶ C}
    {s : D' ⟶ D} {V : Set (C' _⦋1⦌)} (hf : IsLocalization f' V) (h : r ≫ f = f' ≫ s) :
    ∀ w ∈ r.app _ '' V, IsIso (homMk ((Edge.mk' w).map f)) := by
  rintro _ ⟨w, hw, rfl⟩
  refine (Edge.isIso_homotopyCategoryHomMk_iff_of_edge_eq ?_).1
    (isIso_homotopyCategoryHomMk_map_comp V hf.isIso_homotopyCategoryHomMk_map s w hw)
  rw [← h]
  simp only [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply]

/-- A commutative square of simplicial sets gives a commutative square of function complexes. -/
private lemma pre_app_comm {C' D' : SSet.{u}} {f' : C' ⟶ D'} {r : C' ⟶ C}
    {s : D' ⟶ D} (h : r ≫ f = f' ≫ s) (E : SSet.{u}) :
    (pre s).app E ≫ (pre f').app E = (pre f).app E ≫ (pre r).app E := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]

/-- **Localizations glue along pushouts of monomorphisms.** Consider a map from a pushout square of
simplicial sets, with corners `X₀`, `X₁`, `X₂` and `X`, to another one, with corners `Y₀`, `Y₁`,
`Y₂` and `Y`, such that `X₀ ⟶ X₁` and `Y₀ ⟶ Y₁` are monomorphisms. If its components `f₀`, `f₁` and
`f₂` are localizations at sets of edges `W₀`, `W₁` and `W₂`, then `f : X ⟶ Y` is a localization at
the union of the images of `W₁` and `W₂`. No compatibility of `W₀` with `W₁` and `W₂` is needed. -/
theorem of_isPushout {X₀ X₁ X₂ X Y₀ Y₁ Y₂ Y : SSet.{u}}
    {t : X₀ ⟶ X₁} {l : X₀ ⟶ X₂} {r : X₁ ⟶ X} {b : X₂ ⟶ X} (hX : IsPushout t l r b)
    {t' : Y₀ ⟶ Y₁} {l' : Y₀ ⟶ Y₂} {r' : Y₁ ⟶ Y} {b' : Y₂ ⟶ Y} (hY : IsPushout t' l' r' b')
    [Mono t] [Mono t'] {f₀ : X₀ ⟶ Y₀} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {f : X ⟶ Y}
    (ht : t ≫ f₁ = f₀ ≫ t') (hr : r ≫ f = f₁ ≫ r') (hb : b ≫ f = f₂ ≫ b')
    {W₀ : Set (X₀ _⦋1⦌)} {W₁ : Set (X₁ _⦋1⦌)} {W₂ : Set (X₂ _⦋1⦌)}
    (h₀ : IsLocalization f₀ W₀) (h₁ : IsLocalization f₁ W₁) (h₂ : IsLocalization f₂ W₂) :
    IsLocalization f (r.app _ '' W₁ ∪ b.app _ '' W₂) := by
  -- The remaining face of the cube commutes because `b'` is a monomorphism.
  have : Mono b' :=
    (MorphismProperty.monomorphisms SSet).of_isPushout hY.flip
      (MorphismProperty.monomorphisms.infer_property t')
  have hl : l ≫ f₂ = f₀ ≫ l' := by
    rw [← cancel_mono b', Category.assoc, Category.assoc, ← hb, ← hY.w, ← reassoc_of% ht, ← hr,
      reassoc_of% hX.w]
  refine isLocalization_of_vertices ?_ (fun E _ v hv ↦ ?_) (fun E _ x x' θ hθ ↦ ?_)
  · rintro w (hw | hw)
    · exact isIso_homMk_map_of_mem_image h₁ hr w hw
    · exact isIso_homMk_map_of_mem_image h₂ hb w hw
  all_goals
    have := h₀.full_mapHomotopyCategory_pre_app E
    have := h₀.faithful_mapHomotopyCategory_pre_app E
  · obtain ⟨x₁, e₁, he₁⟩ := h₁.exists_edge_pre _
      (isEquivalence_map_ihomObj₀Equiv_pre r v fun w hw ↦ hv w (Or.inl hw))
    obtain ⟨x₂, e₂, he₂⟩ := h₂.exists_edge_pre _
      (isEquivalence_map_ihomObj₀Equiv_pre b v fun w hw ↦ hv w (Or.inr hw))
    obtain ⟨x, e, he, he'⟩ := exists_vertex_of_isPullback (isPullback_pre_app hY E)
      (isPullback_pre_app hX E) (pre_app_comm hr E) (pre_app_comm hb E)
      (pre_app_comm ht E) (pre_app_comm hl E) v e₁ he₁ e₂ he₂
    exact ⟨x, e, isEquivalence_of_isPushout hX e he he'⟩
  · have := h₁.full_mapHomotopyCategory_pre_app E
    have := h₁.faithful_mapHomotopyCategory_pre_app E
    have := h₂.full_mapHomotopyCategory_pre_app E
    have := h₂.faithful_mapHomotopyCategory_pre_app E
    obtain ⟨δ, hδ, hδ'⟩ := exists_edge_of_edge_map_of_isPullback (isPullback_pre_app hY E)
      (isPullback_pre_app hX E).w (pre_app_comm hr E) (pre_app_comm hb E)
      (pre_app_comm ht E) (pre_app_comm hl E) θ hθ
    exact ⟨δ, isEquivalence_of_isPushout hY δ hδ hδ'⟩

/-- **A coproduct of localizations is a localization.** If each `f' j : X j ⟶ Y j` is a localization
at `W j`, then the map induced on the coproducts is a localization at the union of the images of the
`W j`. -/
theorem of_isColimit_cofan {ι : Type w} {X Y : ι → SSet.{u}} {c : Cofan X}
    (hc : IsColimit c) {d : Cofan Y} (hd : IsColimit d)
    {f' : ∀ j, X j ⟶ Y j} {f : c.pt ⟶ d.pt} (hf : ∀ j, c.inj j ≫ f = f' j ≫ d.inj j)
    {W : ∀ j, Set ((X j) _⦋1⦌)} (h : ∀ j, IsLocalization (f' j) (W j)) :
    IsLocalization f (⋃ j, (c.inj j).app _ '' W j) := by
  refine isLocalization_of_vertices (fun w hw ↦ ?_) (fun E _ v hv ↦ ?_) (fun E _ x x' θ hθ ↦ ?_)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
    exact isIso_homMk_map_of_mem_image (h j) (hf j) w hj
  · choose x e he using fun j ↦ (h j).exists_edge_pre _
      (isEquivalence_map_ihomObj₀Equiv_pre (c.inj j) v fun w hw ↦
        hv w (Set.mem_iUnion_of_mem j hw))
    obtain ⟨y, hy, -⟩ := existsUnique_pre_app_app_eq_of_cofan hd E x
    obtain ⟨e', he'⟩ := exists_edge_of_cofan hc (x := ((pre f).app E).app _ y) (y := v)
      fun j ↦ (e j).ofEq (by rw [← hy j, app_app_eq (pre_app_comm (hf j) E)]) rfl
    refine ⟨y, e', isEquivalence_of_isColimit hc e' fun ⟨j⟩ ↦ ?_⟩
    have : (e'.map ((pre (c.inj j)).app E)).IsEquivalence := by
      rw [he' j]
      exact (Edge.isEquivalence_ofEq_iff _ _).2 (he j)
    exact this
  · have := fun j ↦ (h j).full_mapHomotopyCategory_pre_app E
    have := fun j ↦ (h j).faithful_mapHomotopyCategory_pre_app E
    let θ' (j : ι) := (θ.map ((pre (c.inj j)).app E)).ofEq
      (app_app_eq (pre_app_comm (hf j) E) x) (app_app_eq (pre_app_comm (hf j) E) x')
    choose δ hδ using fun j ↦ exists_homMk_map_eq ((pre (f' j)).app E) (θ' j)
    obtain ⟨δ', hδ'⟩ := exists_edge_of_cofan hd δ
    refine ⟨δ', isEquivalence_of_isColimit hd δ' fun ⟨j⟩ ↦ ?_⟩
    have : (δ'.map ((pre (d.inj j)).app E)).IsEquivalence := by
      rw [hδ' j]
      exact isEquivalence_of_homMk_map_eq ((pre (f' j)).app E) (hδ j)
        ((Edge.isEquivalence_ofEq_iff _ _).2 (hθ.map _))
    exact this

/-- **Localizations glue along sequences of monomorphisms.** Let `α` be a map from a sequence of
monomorphisms `F 0 ⟶ F 1 ⟶ ⋯` to another one `G 0 ⟶ G 1 ⟶ ⋯`. If each `α n` is a localization at
`W n`, then the map induced on the colimits is a localization at the union of the images of the
`W n`. No compatibility between the `W n` is needed. -/
theorem of_isColimit_nat {F G : ℕ ⥤ SSet.{u}}
    [∀ n, Mono (F.map (homOfLE (Nat.le_add_right n 1)))]
    [∀ n, Mono (G.map (homOfLE (Nat.le_add_right n 1)))]
    {c : Cocone F} (hc : IsColimit c) {d : Cocone G} (hd : IsColimit d)
    (α : F ⟶ G) {f : c.pt ⟶ d.pt} (hf : ∀ n, c.ι.app n ≫ f = α.app n ≫ d.ι.app n)
    {W : ∀ n, Set ((F.obj n) _⦋1⦌)} (h : ∀ n, IsLocalization (α.app n) (W n)) :
    IsLocalization f (⋃ n, (c.ι.app n).app _ '' W n) := by
  have hw (n : ℕ) : F.map (homOfLE (n.le_add_right 1)) ≫ α.app (n + 1) =
      α.app n ≫ G.map (homOfLE (n.le_add_right 1)) := α.naturality _
  refine isLocalization_of_vertices (fun w hw ↦ ?_) (fun E _ v hv ↦ ?_) (fun E _ x x' θ hθ ↦ ?_)
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
    exact isIso_homMk_map_of_mem_image (h n) (hf n) w hn
  all_goals
    have := fun n ↦ (h n).full_mapHomotopyCategory_pre_app E
    have := fun n ↦ (h n).faithful_mapHomotopyCategory_pre_app E
  · obtain ⟨x, e, he⟩ := (isTowerLimit_pre_app hd E).exists_vertex (φ := (pre f).app E)
      (φ' := fun n ↦ (pre (α.app n)).app E) (isTowerLimit_pre_app hc E)
      (fun n ↦ pre_app_comm (hf n) E) (fun n ↦ pre_app_comm (hw n) E) v fun n ↦
        (h n).exists_edge_pre _ (isEquivalence_map_ihomObj₀Equiv_pre (c.ι.app n) v fun w hw ↦
          hv w (Set.mem_iUnion_of_mem n hw))
    exact ⟨x, e, isEquivalence_of_isColimit hc e he⟩
  · obtain ⟨δ, hδ⟩ := (isTowerLimit_pre_app hd E).exists_edge_of_edge_map
      (φ := (pre f).app E) (φ' := fun n ↦ (pre (α.app n)).app E)
      (isTowerLimit_pre_app hc E).1 (fun n ↦ pre_app_comm (hf n) E)
      (fun n ↦ pre_app_comm (hw n) E) θ hθ
    exact ⟨δ, isEquivalence_of_isColimit hd δ hδ⟩

end IsLocalization

end SSet
