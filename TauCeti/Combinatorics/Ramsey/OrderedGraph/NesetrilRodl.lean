/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.OrdEmb
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Ramsey.OrderedGraph.PartiteLemma
import TauCeti.Combinatorics.Ramsey.OrderEmbedding
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic

/-!
# The Nešetřil–Rödl theorem for ordered graphs

Finite ordered graphs form a Ramsey class: for ordered graphs `A` and `B`, with `B` finite, and
finitely many colours there is a finite ordered graph `C` such that every colouring of the ordered
embeddings of `A` in `C` is constant on the embeddings of `A` through some ordered embedding of
`B` in `C`. Moreover `C` can be chosen without `n`-cliques for every `n` for which `B` has none, so
the finite ordered graphs without `n`-cliques form a Ramsey class too. Both statements are
`SimpleGraph.exists_forall_ordEmb_comp_eq`.

The proof is the *partite construction* of Nešetřil and Rödl. Vertices are placed on the levels of
a finite linear order `P`. The construction starts with disjoint copies of `B`, one for each of a
family of increasing maps from the vertices of `B` to the levels. Then it treats the placements
`ε` of the vertices of `A` on the levels one after the other. For each `ε` the partite lemma, for
the part of the current graph on the levels of `ε`, gives a graph `E`, and the next graph is the
union of one copy of the current graph for each copy of that part in `E`. In the last graph some
copy of the first one has the property that the colour of a copy of `A` depends only on its
placement on the levels, and a Ramsey property of the placements finds the copy of `B`.

The construction is used twice. The first time the levels are given by the finite Ramsey theorem,
which proves the theorem without control of cliques. The second time the levels are the vertices
of the ordered graph `T` obtained in this way, and the edges of all graphs in the construction lie
over edges of `T`. Then no step creates a clique larger than those of `B`.

## References

* J. Nešetřil and V. Rödl, *Partitions of finite relational and set systems*, Journal of
  Combinatorial Theory, Series A 22 (1977), 289–312.
* M. Bodirsky, *Ramsey classes: examples and constructions*, Surveys in Combinatorics 2015, LMS
  Lecture Note Series 424, Theorems 4.1 and 4.7.
-/

public section

namespace SimpleGraph

universe u v w

/-! ### The union of copies of a graph along a part of it -/

section Glue

variable {U W Φ : Type*} {S : Set W} {E : SimpleGraph U} {G : SimpleGraph W}

/-- The copy with index `f` of the vertices of `G` in the union of `E` and copies of `G`, in which
the part of `G` on `S` is identified with its image in `E` under the embedding `F f`. -/
private noncomputable def glue (F : Φ → G.induce S ↪g E) (f : Φ) (w : W) : U ⊕ Φ × ↥Sᶜ :=
  open Classical in if h : w ∈ S then .inl (F f ⟨w, h⟩) else .inr (f, ⟨w, h⟩)

variable (F : Φ → G.induce S ↪g E)

private theorem glue_of_mem (f : Φ) {w : W} (h : w ∈ S) : glue F f w = .inl (F f ⟨w, h⟩) :=
  dite_eq_left h

private theorem glue_of_notMem (f : Φ) {w : W} (h : w ∉ S) : glue F f w = .inr (f, ⟨w, h⟩) :=
  dite_eq_right h

private theorem glue_eq_inl_iff {f : Φ} {w : W} {u : U} :
    glue F f w = .inl u ↔ ∃ h : w ∈ S, F f ⟨w, h⟩ = u := by
  by_cases h : w ∈ S <;> simp [glue, h]

private theorem glue_eq_inr_iff {f g : Φ} {w : W} {x : ↥Sᶜ} :
    glue F f w = .inr (g, x) ↔ f = g ∧ w = x := by
  by_cases h : w ∈ S
  · simp only [glue_of_mem F f h, reduceCtorEq, false_iff, not_and]
    rintro - rfl
    exact x.prop h
  · simp [glue_of_notMem F f h, Subtype.ext_iff]

private theorem glue_injective (f : Φ) : Function.Injective (glue F f) := by
  intro v w h
  by_cases hw : w ∈ S
  · rw [glue_of_mem F f hw, glue_eq_inl_iff] at h
    obtain ⟨hv, h⟩ := h
    exact congrArg Subtype.val ((F f).injective h)
  · rw [glue_of_notMem F f hw, glue_eq_inr_iff] at h
    exact h.2

/-- The union of `E` and copies of `G`, one for each embedding `F f` of the part of `G` on `S`
in `E`. The copies are disjoint outside `E`. -/
private def amalgam : SimpleGraph (U ⊕ Φ × ↥Sᶜ) where
  Adj x y := (∃ u v, E.Adj u v ∧ x = .inl u ∧ y = .inl v) ∨
    ∃ f v w, G.Adj v w ∧ x = glue F f v ∧ y = glue F f w
  symm := ⟨by
    rintro x y (⟨u, v, h, hx, hy⟩ | ⟨f, v, w, h, hx, hy⟩)
    · exact .inl ⟨v, u, h.symm, hy, hx⟩
    · exact .inr ⟨f, w, v, h.symm, hy, hx⟩⟩
  loopless := ⟨by
    rintro x (⟨u, v, h, rfl, hy⟩ | ⟨f, v, w, h, rfl, hy⟩)
    · exact h.ne (Sum.inl_injective hy)
    · exact h.ne (glue_injective F f hy)⟩

private theorem amalgam_adj_inl {u v : U} :
    (amalgam F).Adj (.inl u) (.inl v) ↔ E.Adj u v := by
  refine ⟨?_, fun h ↦ .inl ⟨u, v, h, rfl, rfl⟩⟩
  rintro (⟨u', v', h, hu, hv⟩ | ⟨f, v', w', h, hu, hv⟩)
  · rwa [Sum.inl_injective hu, Sum.inl_injective hv]
  · obtain ⟨_, rfl⟩ := (glue_eq_inl_iff F).1 hu.symm
    obtain ⟨_, rfl⟩ := (glue_eq_inl_iff F).1 hv.symm
    exact (F f).map_adj_iff.2 h

/-- The neighbours of a vertex outside `E` lie in the copy of `G` of that vertex. -/
private theorem amalgam_adj_inr {f : Φ} {x : ↥Sᶜ} {y : U ⊕ Φ × ↥Sᶜ} :
    (amalgam F).Adj (.inr (f, x)) y ↔ ∃ w, G.Adj x w ∧ y = glue F f w := by
  constructor
  · rintro (⟨u, v, -, h, -⟩ | ⟨g, v, w, h, hx, hy⟩)
    · exact absurd h (by simp)
    · obtain ⟨rfl, rfl⟩ := (glue_eq_inr_iff F).1 hx.symm
      exact ⟨w, h, hy⟩
  · rintro ⟨w, h, rfl⟩
    exact .inr ⟨f, x, w, h, (glue_of_notMem F f x.prop).symm, rfl⟩

private theorem amalgam_adj_glue (f : Φ) (v w : W) :
    (amalgam F).Adj (glue F f v) (glue F f w) ↔ G.Adj v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨f, v, w, h, rfl, rfl⟩⟩
  by_cases hv : v ∈ S
  · by_cases hw : w ∈ S
    · rw [glue_of_mem F f hv, glue_of_mem F f hw, amalgam_adj_inl] at h
      exact (F f).map_adj_iff.1 h
    · rw [glue_of_notMem F f hw, adj_comm, amalgam_adj_inr] at h
      obtain ⟨v', h, hv'⟩ := h
      exact glue_injective F f hv' ▸ h.symm
  · rw [glue_of_notMem F f hv, amalgam_adj_inr] at h
    obtain ⟨w', h, hw'⟩ := h
    exact glue_injective F f hw' ▸ h

/-- The copy of `G` with index `f` in the amalgam. -/
private noncomputable def glueEmbedding (f : Φ) : G ↪g amalgam F :=
  ⟨⟨glue F f, glue_injective F f⟩, amalgam_adj_glue F f _ _⟩

private theorem glueEmbedding_apply (f : Φ) (w : W) : glueEmbedding F f w = glue F f w := rfl

/-- The copy of `E` in the amalgam. -/
private def inlEmbedding : E ↪g amalgam F := ⟨⟨.inl, Sum.inl_injective⟩, amalgam_adj_inl F⟩

private theorem inlEmbedding_apply (u : U) : inlEmbedding F u = .inl u := rfl

/-- A clique of the amalgam lies in `E` or in one of the copies of `G`. -/
private theorem cliqueFree_amalgam {n : ℕ} (hE : E.CliqueFree n) (hG : G.CliqueFree n) :
    (amalgam F).CliqueFree n := by
  rw [cliqueFree_iff_isEmpty_copy_top_fin] at hE hG ⊢
  refine ⟨fun c ↦ ?_⟩
  have hc {i j : Fin n} (hij : i ≠ j) : (amalgam F).Adj (c i) (c j) := c.toHom.map_adj hij
  by_cases h : ∃ i f x, c i = .inr (f, x)
  · obtain ⟨i, f, x, hi⟩ := h
    have hex (j : Fin n) : ∃ w, c j = glue F f w := by
      obtain rfl | hij := eq_or_ne i j
      · exact ⟨x, hi.trans (glue_of_notMem F f x.prop).symm⟩
      · have := hc hij
        rw [hi, amalgam_adj_inr] at this
        exact this.imp fun _ ↦ And.right
    choose g hg using hex
    let φ : completeGraph (Fin n) →g G :=
      ⟨g, fun {i j} hij ↦ (amalgam_adj_glue F f _ _).1 (hg i ▸ hg j ▸ hc hij)⟩
    exact hG.false ⟨φ, φ.injective_of_top_hom⟩
  · have hex (j : Fin n) : ∃ u, c j = .inl u := by
      cases hj : c j with
      | inl u => exact ⟨u, rfl⟩
      | inr x => exact absurd ⟨j, x.1, x.2, hj⟩ h
    choose g hg using hex
    let φ : completeGraph (Fin n) →g E :=
      ⟨g, fun {i j} hij ↦ (amalgam_adj_inl F).1 (hg i ▸ hg j ▸ hc hij)⟩
    exact hE.false ⟨φ, φ.injective_of_top_hom⟩

end Glue

/-! ### The partite construction -/

section Construction

variable {V : Type u} {P : Type*} {W : Type v}

/-- One step of the partite construction. The graph `G` with the level map `π` is contained in a
finite graph `G'` with a level map such that, for every colouring of the copies of `A` in `G'`,
some copy of `G` has all the copies of `A` inside it with placement `ε` on the levels of the same
colour. -/
private theorem exists_partite_step (A : SimpleGraph V) (T : SimpleGraph P) {ε : V → P}
    (hε : ε.Injective) (κ : Type w) [Finite κ] [Finite W] (G : SimpleGraph W) (π : W → P) :
    ∃ (U : Type v) (_ : Finite U) (G' : SimpleGraph U) (π' : U → P),
      (T.comap ε = A → G ≤ T.comap π →
        G' ≤ T.comap π' ∧ ∀ n, G.CliqueFree n → G'.CliqueFree n) ∧
      ∀ χ : (A ↪g G') → κ, ∃ F : G ↪g G', (∀ w, π' (F w) = π w) ∧
        ∀ e₁ e₂ : A ↪g G, (∀ v, π (e₁ v) = ε v) → (∀ v, π (e₂ v) = ε v) →
          χ (F.comp e₁) = χ (F.comp e₂) := by
  let S : Set W := π ⁻¹' Set.range ε
  let δ (w : S) : V := w.prop.choose
  have hδ (w : S) : ε (δ w) = π w := w.prop.choose_spec
  obtain ⟨m, E, ρ, hE, hχ⟩ := exists_partite_forall_comp_eq A (G.induce S) δ κ
  let Φ := {f : G.induce S ↪g E // ∀ w, ρ (f w) = δ w}
  let F : Φ → G.induce S ↪g E := Subtype.val
  let π' : Fin m ⊕ Φ × ↥Sᶜ → P := Sum.elim (ε ∘ ρ) fun x ↦ π x.2
  have hπ' (f : Φ) (w : W) : π' (glue F f w) = π w := by
    by_cases hw : w ∈ S
    · simp [π', glue_of_mem F f hw, F, f.prop, hδ]
    · simp [π', glue_of_notMem F f hw]
  have : Finite (G.induce S ↪g E) := .of_injective _ DFunLike.coe_injective
  have : Finite Φ := Subtype.finite
  refine ⟨_, inferInstance, amalgam F, π', fun hA hG ↦ ?_, fun χ ↦ ?_⟩
  · subst hA
    have hle : G.induce S ≤ (T.comap ε).comap δ := fun v w h ↦ by
      rw [comap_adj, comap_adj, hδ, hδ]
      exact hG h
    refine ⟨?_, fun n hn ↦ cliqueFree_amalgam F ((hE hle).2 n ?_) hn⟩
    · rintro x y (⟨u, v, h, rfl, rfl⟩ | ⟨f, v, w, h, rfl, rfl⟩)
      · exact (hE hle).1 h
      · simpa only [comap_adj, hπ'] using hG h
    · exact hn.comap (Embedding.induce S).isContained
  · obtain ⟨f, hf, hfχ⟩ := hχ fun e ↦ χ ((inlEmbedding F).comp e)
    refine ⟨glueEmbedding F ⟨f, hf⟩, fun w ↦ by rw [glueEmbedding_apply, hπ'],
      fun e₁ e₂ h₁ h₂ ↦ ?_⟩
    -- A copy of `A` in `G` with placement `ε` is a transversal copy in the part of `G` on `S`.
    have key (e : A ↪g G) (he : ∀ v, π (e v) = ε v) : ∃ e' : A ↪g G.induce S,
        (∀ v, δ (e' v) = v) ∧
          (glueEmbedding F ⟨f, hf⟩).comp e = (inlEmbedding F).comp (f.comp e') := by
      have hS (v : V) : e v ∈ S := ⟨v, (he v).symm⟩
      let e' : A ↪g G.induce S :=
        ⟨⟨fun v ↦ ⟨e v, hS v⟩, fun v w h ↦ e.injective (congrArg Subtype.val h)⟩, e.map_adj_iff⟩
      have he' (v : V) : e' v = ⟨e v, hS v⟩ := rfl
      refine ⟨e', fun v ↦ hε (by rw [hδ, he', he]), ?_⟩
      ext v : 1
      simp only [Embedding.coe_comp, Function.comp_apply, glueEmbedding_apply, inlEmbedding_apply,
        glue_of_mem F _ (hS v), he', F]
    obtain ⟨e₁', h₁', h₁⟩ := key e₁ h₁
    obtain ⟨e₂', h₂', h₂⟩ := key e₂ h₂
    rw [h₁, h₂]
    exact hfχ e₁' e₂' h₁' h₂'

/-- The iterated partite construction, for a finite set `s` of placements of the vertices of `A`
on the levels: in some copy of `G` in `G'`, the colour of a copy of `A` with placement in `s`
depends only on the placement. -/
private theorem exists_partite_forall_mem (A : SimpleGraph V) (T : SimpleGraph P)
    {s : Set (V → P)} (hs : s.Finite) (hinj : ∀ ε ∈ s, ε.Injective) (κ : Type w) [Finite κ]
    [Finite W] (G : SimpleGraph W) (π : W → P) :
    ∃ (U : Type v) (_ : Finite U) (G' : SimpleGraph U) (π' : U → P),
      ((∀ ε ∈ s, T.comap ε = A) → G ≤ T.comap π →
        G' ≤ T.comap π' ∧ ∀ n, G.CliqueFree n → G'.CliqueFree n) ∧
      ∀ χ : (A ↪g G') → κ, ∃ F : G ↪g G', (∀ w, π' (F w) = π w) ∧
        ∀ ε ∈ s, ∀ e₁ e₂ : A ↪g G, (∀ v, π (e₁ v) = ε v) → (∀ v, π (e₂ v) = ε v) →
          χ (F.comp e₁) = χ (F.comp e₂) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨W, inferInstance, G, π, fun _ h ↦ ⟨h, fun _ ↦ id⟩, fun _ ↦
      ⟨Embedding.refl, fun _ ↦ rfl, by simp⟩⟩
  | @insert ε s _ _ ih =>
    obtain ⟨U₁, _, G₁, π₁, hT₁, h₁⟩ := ih fun ε' h ↦ hinj ε' (.inr h)
    obtain ⟨U₂, _, G₂, π₂, hT₂, h₂⟩ := exists_partite_step A T (hinj ε (.inl rfl)) κ G₁ π₁
    refine ⟨U₂, inferInstance, G₂, π₂, fun hA hG ↦ ?_, fun χ ↦ ?_⟩
    · obtain ⟨hG₁, hc₁⟩ := hT₁ (fun ε' h ↦ hA ε' (.inr h)) hG
      obtain ⟨hG₂, hc₂⟩ := hT₂ (hA ε (.inl rfl)) hG₁
      exact ⟨hG₂, fun n hn ↦ hc₂ n (hc₁ n hn)⟩
    · obtain ⟨F₂, hF₂, hχ₂⟩ := h₂ χ
      obtain ⟨F₁, hF₁, hχ₁⟩ := h₁ fun e ↦ χ (F₂.comp e)
      refine ⟨F₂.comp F₁, fun w ↦ (hF₂ _).trans (hF₁ w), ?_⟩
      rintro ε' (rfl | hε') e₁ e₂ he₁ he₂
      · exact hχ₂ (F₁.comp e₁) (F₁.comp e₂) (fun v ↦ (hF₁ _).trans (he₁ v))
          fun v ↦ (hF₁ _).trans (he₂ v)
      · exact hχ₁ ε' hε' e₁ e₂ he₁ he₂

end Construction

/-! ### The theorem -/

section Ramsey

variable {V : Type u} {W : Type v} [LinearOrder V] [LinearOrder W] [Finite W]

/-- The partite construction, started with one copy of `B` for each placement of the vertices of
`B` on the levels in a family `J` with a Ramsey property. -/
private theorem exists_ordEmb_of_placements {P : Type*} [LinearOrder P] [Finite P] [Finite V]
    (A : SimpleGraph V) (B : SimpleGraph W) (T : SimpleGraph P) (κ : Type w) [Finite κ]
    (J : Set (W → P)) (hJ : ∀ j ∈ J, StrictMono j)
    (H : ∀ c : (V → P) → Option κ, ∃ j ∈ J, ∀ e₁ e₂ : OrdEmb A B, c (j ∘ e₁) = c (j ∘ e₂)) :
    ∃ (m : ℕ) (C : SimpleGraph (Fin m)),
      ((∀ j ∈ J, T.comap j = B) → ∀ n, B.CliqueFree n → C.CliqueFree n) ∧
      ∀ χ : OrdEmb A C → κ, ∃ f : OrdEmb B C, ∀ e₁ e₂ : OrdEmb A B,
        χ (f.comp e₁) = χ (f.comp e₂) := by
  classical
  -- The disjoint union of the copies of `B`, and the placements of the copies of `A` inside them.
  let G : SimpleGraph (J × W) := ⊥ □ B
  let π : J × W → P := fun x ↦ x.1.val x.2
  let s : Set (V → P) := {ε | ∃ j ∈ J, ∃ e : OrdEmb A B, ε = j ∘ e}
  obtain ⟨U, _, G', π', hT, hχ⟩ := exists_partite_forall_mem A T s.toFinite
    (by rintro _ ⟨j, hj, e, rfl⟩; exact ((hJ j hj).comp e.strictMono).injective) (Option κ) G π
  -- Order the vertices of the last graph compatibly with the levels.
  obtain ⟨m, C, ψ, hψ⟩ := exists_iso_fin_monotone_comp G' π'
  refine ⟨m, C, fun hB n hn ↦ ?_, fun χ ↦ ?_⟩
  · refine ((hT ?_ ?_).2 n ?_).comap ψ.isContained
    · rintro _ ⟨j, hj, e, rfl⟩
      rw [← comap_comap, hB j hj, e.comap_eq]
    · rintro ⟨j, v⟩ ⟨j', w⟩ h
      obtain ⟨hvw, rfl⟩ : B.Adj v w ∧ j = j' := by simpa [G] using h
      rw [← hB j j.prop] at hvw
      exact hvw
    · exact hn.of_hom (G := G) ⟨Prod.snd, fun {x y} h ↦
        (by simpa [G] using h : B.Adj x.2 y.2 ∧ x.1 = y.1).1⟩
  · -- Colour the copies of `A` that are not increasing by `none`.
    let χ' (e : A ↪g G') : Option κ := if h : StrictMono (ψ.symm.toEmbedding.comp e) then
      some (χ ⟨ψ.symm.toEmbedding.comp e, h⟩) else none
    have hχ' (g : OrdEmb A C) (e : A ↪g G') (h : g.toEmbedding = ψ.symm.toEmbedding.comp e) :
        χ' e = some (χ g) := by
      obtain ⟨g, hg⟩ := g
      subst h
      exact dite_eq_left hg
    obtain ⟨F, hF, hFχ⟩ := hχ χ'
    -- The colour of a copy of `A` inside the copy `F` of `G`, as a function of its placement.
    let c (ε : V → P) : Option κ := if h : ∃ e : A ↪g G, ∀ v, π (e v) = ε v then
      χ' (F.comp h.choose) else none
    obtain ⟨j, hj, hjc⟩ := H c
    let i : B ↪g G := boxProdRight ⊥ B ⟨j, hj⟩
    have hπi (w : W) : π (i w) = j w := by
      have hiw : i w = (⟨j, hj⟩, w) := boxProdRight_apply ..
      simp only [π, hiw]
    have hi (w : W) : (π' ∘ ψ) (ψ.symm (F (i w))) = j w := by simp [hF, hπi]
    let f : OrdEmb B C :=
      ⟨ψ.symm.toEmbedding.comp (F.comp i), fun v w h ↦ hψ.reflect_lt
        ((hi v).trans_lt ((hJ j hj h).trans_eq (hi w).symm))⟩
    have key (e : OrdEmb A B) : some (χ (f.comp e)) = c (j ∘ e) := by
      have he (v : V) : π (i.comp e.toEmbedding v) = (j ∘ e) v := by simp [hπi]
      have hex : ∃ e' : A ↪g G, ∀ v, π (e' v) = (j ∘ e) v := ⟨_, he⟩
      simp only [c, dite_eq_left hex]
      rw [hFχ _ ⟨j, hj, e, rfl⟩ _ (i.comp e.toEmbedding) hex.choose_spec he]
      exact (hχ' _ _ (by simp only [f, OrdEmb.toEmbedding_comp, Embedding.comp_assoc])).symm
    exact ⟨f, fun e₁ e₂ ↦ Option.some_injective _ (by rw [key, key, hjc e₁ e₂])⟩

/-- **The Nešetřil–Rödl theorem for ordered graphs.** Let `A` and `B` be graphs on linearly
ordered vertex types, with `B` finite, and let `κ` be a finite set of colours. There is a graph
`C` on some `Fin m` such that every colouring of the ordered embeddings of `A` in `C` is constant
on the embeddings of `A` through some ordered embedding of `B` in `C`. The graph `C` has no
`n`-clique for any `n` for which `B` has none.

So the finite ordered graphs form a Ramsey class, and so do, for each `n`, the finite ordered
graphs without `n`-cliques. -/
theorem exists_forall_ordEmb_comp_eq (A : SimpleGraph V) (B : SimpleGraph W) (κ : Type w)
    [Finite κ] :
    ∃ (m : ℕ) (C : SimpleGraph (Fin m)), (∀ n, B.CliqueFree n → C.CliqueFree n) ∧
      ∀ χ : OrdEmb A C → κ, ∃ f : OrdEmb B C, ∀ e₁ e₂ : OrdEmb A B,
        χ (f.comp e₁) = χ (f.comp e₂) := by
  by_cases hV : Finite V
  · -- First use Ramsey's theorem for the levels, without control of the cliques.
    obtain ⟨N, hN⟩ := TauCeti.exists_forall_orderEmbedding_trans_eq V W (Option (Option κ))
    obtain ⟨m, T, -, hT⟩ := exists_ordEmb_of_placements A B (⊤ : SimpleGraph (Fin N)) (Option κ)
      {j | StrictMono j} (fun _ ↦ id) fun c ↦ by
        obtain ⟨j, hj⟩ := hN fun e ↦ c e
        exact ⟨j, j.strictMono, fun e₁ e₂ ↦ by
          simpa only [RelEmbedding.coe_trans, OrdEmb.coe_toOrderEmbedding] using
            hj e₁.toOrderEmbedding e₂.toOrderEmbedding⟩
    -- Then use the graph obtained in this way as the set of levels.
    obtain ⟨m', C, hC, h⟩ := exists_ordEmb_of_placements A B T κ
      (Set.range fun f : OrdEmb B T ↦ ⇑f) (by rintro _ ⟨f, rfl⟩; exact f.strictMono) fun c ↦
        let ⟨f, hf⟩ := hT fun e ↦ c e
        ⟨f, ⟨f, rfl⟩, fun e₁ e₂ ↦ by simpa only [OrdEmb.coe_comp] using hf e₁ e₂⟩
    exact ⟨m', C, hC (by rintro _ ⟨f, rfl⟩; exact f.comap_eq), h⟩
  · -- An infinite graph has no embedding in `B`, so `C = B` works.
    have := Fintype.ofFinite W
    let o := Fintype.orderIsoFinOfCardEq W rfl
    refine ⟨_, B.comap o, fun n hn ↦ hn.comap (Iso.comap o.toEquiv B).isContained, fun _ ↦
      ⟨⟨(Iso.comap o.toEquiv B).symm.toEmbedding, o.symm.strictMono⟩, fun e ↦ ?_⟩⟩
    exact absurd (.of_injective e e.injective) hV

end Ramsey

end SimpleGraph
