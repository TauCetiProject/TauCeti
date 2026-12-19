/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Star

/-!
# Whitney's line graph isomorphism theorem
## Main results
* `SimpleGraph.pawGraph`, `SimpleGraph.diamondGraph`
* `SimpleGraph.nonempty_iso_of_lineGraph_iso`
Whitney's theorem says that finite connected graphs with isomorphic line graphs are isomorphic,
except for the pair `K₃` and `K_{1,3}`, whose line graphs are both `K₃`.  See e.g. Knauer and
Knauer, *Large Networks and Graph Limits* [KK], Theorem 5.2.8.
-/

@[expose] public section

namespace SimpleGraph

/-- The paw: a triangle `0, 1, 2` with the pendant edge `2 3`. -/
def pawGraph : SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(0, 2), s(2, 3)}

/-- The diamond `K₄ - e`: the complete graph on four vertices without the edge `0 1`. -/
def diamondGraph : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

variable {V : Type*} {G : SimpleGraph V}

section Iso

variable {W : Type*} {H : SimpleGraph W}

/-- A connected graph whose edges are exactly three edges of the star of `v` is `K_{1,3}`. -/
theorem nonempty_iso_completeBipartite_of_three_star (hG : G.Connected) {v : V}
    {e₀ e₁ e₂ : G.edgeSet} (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v)
    (he₂ : e₂ ∈ edgeStar G v) (h₀₁ : e₀ ≠ e₁) (h₀₂ : e₀ ≠ e₂) (h₁₂ : e₁ ≠ e₂)
    (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) := by
  classical
  let A₀ := Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀)
  let A₁ := Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)
  let A₂ := Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)
  have hA₀ : (e₀ : Sym2 V) = s(v, A₀) := sym2_eq_mk_other he₀
  have hA₁ : (e₁ : Sym2 V) = s(v, A₁) := sym2_eq_mk_other he₁
  have hA₂ : (e₂ : Sym2 V) = s(v, A₂) := sym2_eq_mk_other he₂
  have hvA₀ : v ≠ A₀ := (other_ne_self he₀).symm
  have hvA₁ : v ≠ A₁ := (other_ne_self he₁).symm
  have hvA₂ : v ≠ A₂ := (other_ne_self he₂).symm
  have dist : ∀ {e e' : G.edgeSet} (he : v ∈ (e : Sym2 V)) (he' : v ∈ (e' : Sym2 V)),
      e ≠ e' → Sym2.Mem.other he ≠ Sym2.Mem.other he' := by
    intro e e' he he' hne h
    apply hne
    apply Subtype.ext
    rw [sym2_eq_mk_other he, sym2_eq_mk_other he']
    exact congrArg (fun t => s(v, t)) h
  have hA₀₁ : A₀ ≠ A₁ := dist he₀ he₁ h₀₁
  have hA₀₂ : A₀ ≠ A₂ := dist he₀ he₂ h₀₂
  have hA₁₂ : A₁ ≠ A₂ := dist he₁ he₂ h₁₂
  -- every vertex is one of the four
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ := by
    intro x
    obtain ⟨e, he⟩ := edgeStar_nonempty_of_connected hG ⟨e₀, e₀.property⟩ x
    have hx : x ∈ (e : Sym2 V) := he
    rcases hcover e with rfl | rfl | rfl
    · rw [hA₀, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · rw [hA₁, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
    · rw [hA₂, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  -- adjacency: `x` is adjacent to `y` iff one is `v` and the other is an `Aᵢ`
  let ψ : V → Fin 1 ⊕ Fin 3 := fun x =>
    if x = v then Sum.inl 0 else if x = A₀ then Sum.inr 0 else if x = A₁ then Sum.inr 1
    else Sum.inr 2
  let χ : Fin 1 ⊕ Fin 3 → V := fun z =>
    match z with
    | Sum.inl _ => v
    | Sum.inr k => if k = 0 then A₀ else if k = 1 then A₁ else A₂
  have hψv : ψ v = Sum.inl 0 := by simp [ψ]
  have hψA₀ : ψ A₀ = Sum.inr 0 := by simp [ψ, hvA₀.symm]
  have hψA₁ : ψ A₁ = Sum.inr 1 := by simp [ψ, hvA₁.symm, hA₀₁.symm]
  have hψA₂ : ψ A₂ = Sum.inr 2 := by simp [ψ, hvA₂.symm, hA₀₂.symm, hA₁₂.symm]
  have hχψ : ∀ x, χ (ψ x) = x := by
    intro x
    rcases hverts x with hx | hx | hx | hx
    · rw [hx, hψv]
    · rw [hx, hψA₀]; simp [χ]
    · rw [hx, hψA₁]; simp [χ]
    · rw [hx, hψA₂]; simp [χ]
  have hleft : ∀ x, (ψ x).isLeft ↔ x = v := by
    intro x
    rcases hverts x with rfl | rfl | rfl | rfl
    · simp [hψv]
    · simp [hψA₀, hvA₀.symm]
    · simp [hψA₁, hvA₁.symm]
    · simp [hψA₂, hvA₂.symm]
  have hright : ∀ x, (∃ y, ψ x = Sum.inr y) ↔ x ≠ v := by
    intro x
    have := hleft x
    cases hx : ψ x <;> simp_all
  -- edges of `G` are exactly the pairs `s(v, Aᵢ)`
  have hadj : ∀ x y : V, G.Adj x y ↔ (x = v ∧ (y = A₀ ∨ y = A₁ ∨ y = A₂)) ∨
      (y = v ∧ (x = A₀ ∨ x = A₁ ∨ x = A₂)) := by
    intro x y
    constructor
    · intro hxy
      let e : G.edgeSet := ⟨s(x, y), hxy⟩
      have hxy' : x ≠ y := hxy.ne
      rcases hcover e with h | h | h
      · have h' : s(x, y) = s(v, A₀) := (congrArg Subtype.val h).trans hA₀
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · have h' : s(x, y) = s(v, A₁) := (congrArg Subtype.val h).trans hA₁
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩
      · have h' : s(x, y) = s(v, A₂) := (congrArg Subtype.val h).trans hA₂
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩
    · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
      · rcases hy with rfl | rfl | rfl
        · rw [← mem_edgeSet, ← hA₀]; exact e₀.property
        · rw [← mem_edgeSet, ← hA₁]; exact e₁.property
        · rw [← mem_edgeSet, ← hA₂]; exact e₂.property
      · rcases hx with rfl | rfl | rfl
        · rw [adj_comm, ← mem_edgeSet, ← hA₀]; exact e₀.property
        · rw [adj_comm, ← mem_edgeSet, ← hA₁]; exact e₁.property
        · rw [adj_comm, ← mem_edgeSet, ← hA₂]; exact e₂.property
  refine ⟨⟨Equiv.ofBijective ψ ⟨fun x y h => by rw [← hχψ x, ← hχψ y, h], fun z => ?_⟩, ?_⟩⟩
  · rcases z with k | k
    · exact ⟨v, by rw [hψv]; congr; exact Subsingleton.elim _ _⟩
    · fin_cases k
      · exact ⟨A₀, hψA₀⟩
      · exact ⟨A₁, hψA₁⟩
      · exact ⟨A₂, hψA₂⟩
  · intro x y
    change (completeBipartiteGraph (Fin 1) (Fin 3)).Adj (ψ x) (ψ y) ↔ G.Adj x y
    simp only [completeBipartiteGraph_adj, hadj, Sum.isLeft_iff,
      Sum.isRight_iff]
    have lx := hleft x
    have ly := hleft y
    have rx := hright x
    have ry := hright y
    simp only [Sum.isLeft_iff] at lx ly
    rw [lx, ly, rx, ry]
    have hne : ∀ z : V, z ≠ v ↔ (z = A₀ ∨ z = A₁ ∨ z = A₂) := by
      intro z
      rcases hverts z with rfl | rfl | rfl | rfl
      · simp [hvA₀, hvA₁, hvA₂]
      · simp [hvA₀.symm, hA₀₁, hA₀₂]
      · simp [hvA₁.symm, hA₀₁.symm, hA₁₂]
      · simp [hvA₂.symm, hA₀₂.symm, hA₁₂.symm]
    rw [hne, hne]
    rcases hverts x with rfl | rfl | rfl | rfl <;> rcases hverts y with rfl | rfl | rfl | rfl <;>
      simp_all
/-- A connected graph whose edges are exactly the three sides of a triangle is `K₃`. -/
theorem nonempty_iso_top_of_triangle (hH : H.Connected) {a b c : W} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {f₀ f₁ f₂ : H.edgeSet} (h₀ : (f₀ : Sym2 W) = s(a, b))
    (h₁ : (f₁ : Sym2 W) = s(a, c)) (h₂ : (f₂ : Sym2 W) = s(b, c))
    (hcover : ∀ f : H.edgeSet, f = f₀ ∨ f = f₁ ∨ f = f₂) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) := by
  classical
  have hverts : ∀ x : W, x = a ∨ x = b ∨ x = c := by
    intro x
    obtain ⟨f, hf⟩ := edgeStar_nonempty_of_connected hH ⟨f₀, f₀.property⟩ x
    have hx : x ∈ (f : Sym2 W) := hf
    rcases hcover f with rfl | rfl | rfl
    · rw [h₀, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · rw [h₁, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))
    · rw [h₂, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
  have hadj : ∀ x y : W, H.Adj x y ↔ (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) ∧ x ≠ y := by
    intro x y
    constructor
    · intro hxy
      let _f : H.edgeSet := ⟨s(x, y), hxy⟩
      exact ⟨hverts x, hverts y, hxy.ne⟩
    · rintro ⟨hx, hy, hne⟩
      have key : ∀ p q : W, p ≠ q → (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) →
          s(p, q) ∈ H.edgeSet := by
        intro p q hpq hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · rw [← h₀]; exact f₀.property
        · rw [← h₁]; exact f₁.property
        · rw [Sym2.eq_swap, ← h₀]; exact f₀.property
        · exact absurd rfl hpq
        · rw [← h₂]; exact f₂.property
        · rw [Sym2.eq_swap, ← h₁]; exact f₁.property
        · rw [Sym2.eq_swap, ← h₂]; exact f₂.property
        · exact absurd rfl hpq
      exact key x y hne hx hy
  let ψ : W → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  let χ : Fin 3 → W := fun i => if i = 0 then a else if i = 1 then b else c
  have hψa : ψ a = 0 := by simp [ψ]
  have hψb : ψ b = 1 := by simp [ψ, hab.symm]
  have hψc : ψ c = 2 := by simp [ψ, hac.symm, hbc.symm]
  have hχψ : ∀ x, χ (ψ x) = x := by
    intro x
    rcases hverts x with hx | hx | hx
    · rw [hx, hψa]; rfl
    · rw [hx, hψb]; rfl
    · rw [hx, hψc]; simp [χ]
  refine ⟨⟨Equiv.ofBijective ψ ⟨fun x y h => by rw [← hχψ x, ← hχψ y, h], fun i => ?_⟩, ?_⟩⟩
  · fin_cases i
    · exact ⟨a, hψa⟩
    · exact ⟨b, hψb⟩
    · exact ⟨c, hψc⟩
  · intro x y
    change (⊤ : SimpleGraph (Fin 3)).Adj (ψ x) (ψ y) ↔ H.Adj x y
    simp only [top_adj, hadj]
    have hinj : Function.Injective ψ := fun x y h => by rw [← hχψ x, ← hχψ y, h]
    constructor
    · intro h
      exact ⟨hverts x, hverts y, fun hxy => h (congrArg ψ hxy)⟩
    · rintro ⟨-, -, h⟩
      exact fun hψ => h (hinj hψ)
/-- If `f` is adjacent to `e₀` and `e₁` but not to `e₂`, and `f` is none of them, then the image
of `f` is a pendant edge at the common endpoint `a` of the images of `e₀` and `e₁`. -/
theorem exists_image_pendant (φ : G.lineGraph ≃g H.lineGraph) {e₀ e₁ e₂ f : G.edgeSet}
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hf₀ : G.lineGraph.Adj f e₀) (hf₁ : G.lineGraph.Adj f e₁) (hf₂ : ¬ G.lineGraph.Adj f e₂)
    (hne₂ : f ≠ e₂) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(a, t) := by
  have hinj : Function.Injective φ := φ.injective
  refine exists_pendant_of_adj_two hab hac hbc hφ₀ hφ₁ hφ₂ (φ.map_rel_iff.2 hf₀)
    (φ.map_rel_iff.2 hf₁) (fun h => hf₂ (φ.map_rel_iff.1 h)) (fun h => hne₂ (hinj h))
/-- A graph isomorphism from an equivalence that preserves edges in both directions. -/
def isoOfEquivOfAdjIff {X Y : Type*} {K : SimpleGraph X} {K' : SimpleGraph Y} (ψ : X ≃ Y)
    (h : ∀ x y, K'.Adj (ψ x) (ψ y) ↔ K.Adj x y) : K ≃g K' := ⟨ψ, fun {x y} => h x y⟩

/-- An equivalence between two vertex types, each covered by four named vertices. -/
noncomputable def equivOfFour {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) : X ≃ Y := by
  classical
  let ψ : X → Y := fun x => if x = x₀ then y₀ else if x = x₁ then y₁ else if x = x₂ then y₂ else y₃
  let χ : Y → X := fun y => if y = y₀ then x₀ else if y = y₁ then x₁ else if y = y₂ then x₂ else x₃
  have hψ₀ : ψ x₀ = y₀ := by simp [ψ]
  have hψ₁ : ψ x₁ = y₁ := by simp [ψ, hx₀₁.symm]
  have hψ₂ : ψ x₂ = y₂ := by simp [ψ, hx₀₂.symm, hx₁₂.symm]
  have hψ₃ : ψ x₃ = y₃ := by simp [ψ, hx₀₃.symm, hx₁₃.symm, hx₂₃.symm]
  have hχ₀ : χ y₀ = x₀ := by simp [χ]
  have hχ₁ : χ y₁ = x₁ := by simp [χ, hy₀₁.symm]
  have hχ₂ : χ y₂ = x₂ := by simp [χ, hy₀₂.symm, hy₁₂.symm]
  have hχ₃ : χ y₃ = x₃ := by simp [χ, hy₀₃.symm, hy₁₃.symm, hy₂₃.symm]
  refine ⟨ψ, χ, fun x => ?_, fun y => ?_⟩
  · rcases hx x with rfl | rfl | rfl | rfl
    · rw [hψ₀, hχ₀]
    · rw [hψ₁, hχ₁]
    · rw [hψ₂, hχ₂]
    · rw [hψ₃, hχ₃]
  · rcases hy y with rfl | rfl | rfl | rfl
    · rw [hχ₀, hψ₀]
    · rw [hχ₁, hψ₁]
    · rw [hχ₂, hψ₂]
    · rw [hχ₃, hψ₃]

/-- `equivOfFour` maps `x₀` to `y₀`. -/
theorem equivOfFour_apply_zero {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₀ = y₀ := by
  classical
  simp [equivOfFour]

/-- `equivOfFour` maps `x₁` to `y₁`. -/
theorem equivOfFour_apply_one {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₁ = y₁ := by
  classical
  simp [equivOfFour, hx₀₁.symm]

/-- `equivOfFour` maps `x₂` to `y₂`. -/
theorem equivOfFour_apply_two {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₂ = y₂ := by
  classical
  simp [equivOfFour, hx₀₂.symm, hx₁₂.symm]

/-- `equivOfFour` maps `x₃` to `y₃`. -/
theorem equivOfFour_apply_three {X Y : Type*} (x₀ x₁ x₂ x₃ : X) (y₀ y₁ y₂ y₃ : Y)
    (hx : ∀ x, x = x₀ ∨ x = x₁ ∨ x = x₂ ∨ x = x₃) (hy : ∀ y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃)
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₀₃ : x₀ ≠ x₃) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃)
    (hx₂₃ : x₂ ≠ x₃)
    (hy₀₁ : y₀ ≠ y₁) (hy₀₂ : y₀ ≠ y₂) (hy₀₃ : y₀ ≠ y₃) (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃)
    (hy₂₃ : y₂ ≠ y₃) :
    equivOfFour x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ hx hy hx₀₁ hx₀₂ hx₀₃ hx₁₂ hx₁₃ hx₂₃
      hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₁₃ hy₂₃ x₃ = y₃ := by
  classical
  simp [equivOfFour, hx₀₃.symm, hx₁₃.symm, hx₂₃.symm]

/-- Two distinct edges sharing the endpoint `x` are adjacent in the line graph. -/
theorem lineGraph_adj_of_common {x : V} {f g : G.edgeSet} (hf : x ∈ (f : Sym2 V))
    (hg : x ∈ (g : Sym2 V)) (hne : f ≠ g) : G.lineGraph.Adj f g :=
  lineGraph_adj_iff_exists.2 ⟨hne, x, hf, hg⟩

/-- The edges of G are the three spokes at v together with whichever of the three chords
between their outer endpoints are present (as recorded by P01, P02, P12). -/
theorem mem_edgeSet_iff_of_chord_config {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂)) (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂))) (p q : V) :
    s(p, q) ∈ G.edgeSet ↔
      (s(p, q) = s(v, A₀) ∨ s(p, q) = s(v, A₁) ∨ s(p, q) = s(v, A₂) ∨
        (P01 ∧ s(p, q) = s(A₀, A₁)) ∨ (P02 ∧ s(p, q) = s(A₀, A₂)) ∨
        (P12 ∧ s(p, q) = s(A₁, A₂))) := by
  constructor
  · intro h
    exact hclass ⟨s(p, q), h⟩
  · rintro (h | h | h | ⟨hP, h⟩ | ⟨hP, h⟩ | ⟨hP, h⟩)
    · rw [h, ← hA₀]; exact e₀.property
    · rw [h, ← hA₁]; exact e₁.property
    · rw [h, ← hA₂]; exact e₂.property
    · obtain ⟨f, hf⟩ := hP01 hP
      rw [h, ← hf]; exact f.property
    · obtain ⟨f, hf⟩ := hP02 hP
      rw [h, ← hf]; exact f.property
    · obtain ⟨f, hf⟩ := hP12 hP
      rw [h, ← hf]; exact f.property

/-- In the chord configuration, the edges of H are the three sides of the triangle a, b, c
together with the pendants at a, b, c to t corresponding to the chords present. -/
theorem mem_edgeSet_iff_of_chord_config_image (φ : G.lineGraph ≃g H.lineGraph)
    {e₀ e₁ e₂ : G.edgeSet} {v : V} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (himg01 : P01 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : P02 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : P12 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂))) (p q : W) :
    s(p, q) ∈ H.edgeSet ↔
      (s(p, q) = s(a, b) ∨ s(p, q) = s(a, c) ∨ s(p, q) = s(b, c) ∨
        (P01 ∧ s(p, q) = s(a, t)) ∨ (P02 ∧ s(p, q) = s(b, t)) ∨
        (P12 ∧ s(p, q) = s(c, t))) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := (⟨φ.symm ⟨s(p, q), h⟩, φ.apply_symm_apply _⟩ :
      ∃ f : G.edgeSet, φ f = ⟨s(p, q), h⟩)
    have hq : s(p, q) = ((φ e : H.edgeSet) : Sym2 W) := (congrArg Subtype.val he).symm
    rcases hclass e with hc | hc | hc | ⟨hP, hc⟩ | ⟨hP, hc⟩ | ⟨hP, hc⟩
    · left
      have : e = e₀ := Subtype.ext (hc.trans hA₀.symm)
      rw [this] at hq
      exact hq.trans hφ₀
    · right; left
      have : e = e₁ := Subtype.ext (hc.trans hA₁.symm)
      rw [this] at hq
      exact hq.trans hφ₁
    · right; right; left
      have : e = e₂ := Subtype.ext (hc.trans hA₂.symm)
      rw [this] at hq
      exact hq.trans hφ₂
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hP, hq.trans (himg01 hP e hc)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hP, hq.trans (himg02 hP e hc)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hP, hq.trans (himg12 hP e hc)⟩))))
  · rintro (h | h | h | ⟨hP, h⟩ | ⟨hP, h⟩ | ⟨hP, h⟩)
    · rw [h, ← hφ₀]; exact (φ e₀).property
    · rw [h, ← hφ₁]; exact (φ e₁).property
    · rw [h, ← hφ₂]; exact (φ e₂).property
    · obtain ⟨f, hf⟩ := hP01 hP
      rw [h, ← himg01 hP f hf]; exact (φ f).property
    · obtain ⟨f, hf⟩ := hP02 hP
      rw [h, ← himg02 hP f hf]; exact (φ f).property
    · obtain ⟨f, hf⟩ := hP12 hP
      rw [h, ← himg12 hP f hf]; exact (φ f).property

/-- In the chord configuration, every vertex of H is a, b, c or t, provided at least one chord
is present (so that t is an endpoint of an edge of H). -/
theorem forall_eq_of_chord_config_image (hH : H.Connected) (φ : G.lineGraph ≃g H.lineGraph)
    {e₀ e₁ e₂ : G.edgeSet} {v : V} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (P01 P02 P12 : Prop)
    (hP01 : P01 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁))
    (hP02 : P02 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂))
    (hP12 : P12 → ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂))
    (himg01 : P01 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : P02 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : P12 → ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂)))
    (hP : P01 ∨ P02 ∨ P12) (x : W) : x = a ∨ x = b ∨ x = c ∨ x = t := by
  have hE : H.edgeSet.Nonempty := by
    rcases hP with hP | hP | hP
    · obtain ⟨f, -⟩ := hP01 hP
      exact ⟨φ f, (φ f).property⟩
    · obtain ⟨f, -⟩ := hP02 hP
      exact ⟨φ f, (φ f).property⟩
    · obtain ⟨f, -⟩ := hP12 hP
      exact ⟨φ f, (φ f).property⟩
  obtain ⟨g', hg'⟩ := edgeStar_nonempty_of_connected hH hE x
  obtain ⟨e, rfl⟩ : ∃ e : G.edgeSet, φ e = g' := ⟨φ.symm g', φ.apply_symm_apply g'⟩
  have hx : x ∈ ((φ e : H.edgeSet) : Sym2 W) := hg'
  have key : ∀ (z : Sym2 W) (p q : W), z = s(p, q) → x ∈ z → x = p ∨ x = q := by
    intro z p q hz hxz
    rw [hz, Sym2.mem_iff] at hxz
    exact hxz
  rcases hclass e with hc | hc | hc | ⟨hP', hc⟩ | ⟨hP', hc⟩ | ⟨hP', hc⟩
  · have he : e = e₀ := Subtype.ext (hc.trans hA₀.symm)
    rw [he] at hx
    rcases key _ _ _ hφ₀ hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have he : e = e₁ := Subtype.ext (hc.trans hA₁.symm)
    rw [he] at hx
    rcases key _ _ _ hφ₁ hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have he : e = e₂ := Subtype.ext (hc.trans hA₂.symm)
    rw [he] at hx
    rcases key _ _ _ hφ₂ hx with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases key _ _ _ (himg01 hP' e hc) hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases key _ _ _ (himg02 hP' e hc) hx with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases key _ _ _ (himg12 hP' e hc) hx with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- In the chord configuration, if at least one chord between `A₀, A₁, A₂` is present, there is
a unique vertex `t` outside `{a, b, c}` to which all chord images attach as pendants. -/
theorem exists_pendant_image_of_chord (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V} {a b c : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hd : ∃ d : G.edgeSet, (d : Sym2 V) = s(A₀, A₁) ∨ (d : Sym2 V) = s(A₀, A₂) ∨
      (d : Sym2 V) = s(A₁, A₂)) :
    ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
        ((φ f : H.edgeSet) : Sym2 W) = s(a, t)) ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
        ((φ f : H.edgeSet) : Sym2 W) = s(b, t)) ∧
      (∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
        ((φ f : H.edgeSet) : Sym2 W) = s(c, t)) := by
  have img01 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ∃ t : W, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(a, t) := by
    intro f hf
    have a0 : G.lineGraph.Adj f e₀ :=
      (chord_adj_spoke_of_ne A₀ A₁ A₀ hf hA₀ hvA₀.symm hvA₁.symm).2 (Or.inl rfl)
    have a1 : G.lineGraph.Adj f e₁ :=
      (chord_adj_spoke_of_ne A₀ A₁ A₁ hf hA₁ hvA₀.symm hvA₁.symm).2 (Or.inr rfl)
    have a2 : ¬ G.lineGraph.Adj f e₂ := by
      rw [chord_adj_spoke_of_ne A₀ A₁ A₂ hf hA₂ hvA₀.symm hvA₁.symm]
      push Not
      exact ⟨hA₀₂, hA₁₂⟩
    have hne : f ≠ e₂ := by
      intro h
      have hv : v ∈ s(A₀, A₁) := by
        rw [← hf, h, hA₂]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hv with h | h
      · exact hvA₀ h
      · exact hvA₁ h
    exact exists_image_pendant φ hab hac hbc hφ₀ hφ₁ hφ₂ a0 a1 a2 hne
  have img02 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ∃ t : W, t ≠ b ∧ t ≠ a ∧ t ≠ c ∧ ((φ f : H.edgeSet) : Sym2 W) = s(b, t) := by
    intro f hf
    have a0 : G.lineGraph.Adj f e₀ :=
      (chord_adj_spoke_of_ne A₀ A₂ A₀ hf hA₀ hvA₀.symm hvA₂.symm).2 (Or.inl rfl)
    have a2 : G.lineGraph.Adj f e₂ :=
      (chord_adj_spoke_of_ne A₀ A₂ A₂ hf hA₂ hvA₀.symm hvA₂.symm).2 (Or.inr rfl)
    have a1 : ¬ G.lineGraph.Adj f e₁ := by
      rw [chord_adj_spoke_of_ne A₀ A₂ A₁ hf hA₁ hvA₀.symm hvA₂.symm]
      push Not
      exact ⟨hA₀₁, hA₁₂.symm⟩
    have hne : f ≠ e₁ := by
      intro h
      have hv : v ∈ s(A₀, A₂) := by
        rw [← hf, h, hA₁]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hv with h | h
      · exact hvA₀ h
      · exact hvA₂ h
    exact exists_image_pendant φ hab.symm hbc hac (hφ₀.trans Sym2.eq_swap) hφ₂ hφ₁ a0 a2 a1 hne
  have img12 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ∃ t : W, t ≠ c ∧ t ≠ a ∧ t ≠ b ∧ ((φ f : H.edgeSet) : Sym2 W) = s(c, t) := by
    intro f hf
    have a1 : G.lineGraph.Adj f e₁ :=
      (chord_adj_spoke_of_ne A₁ A₂ A₁ hf hA₁ hvA₁.symm hvA₂.symm).2 (Or.inl rfl)
    have a2 : G.lineGraph.Adj f e₂ :=
      (chord_adj_spoke_of_ne A₁ A₂ A₂ hf hA₂ hvA₁.symm hvA₂.symm).2 (Or.inr rfl)
    have a0 : ¬ G.lineGraph.Adj f e₀ := by
      rw [chord_adj_spoke_of_ne A₁ A₂ A₀ hf hA₀ hvA₁.symm hvA₂.symm]
      push Not
      exact ⟨hA₀₁.symm, hA₀₂.symm⟩
    have hne : f ≠ e₀ := by
      intro h
      have hv : v ∈ s(A₁, A₂) := by
        rw [← hf, h, hA₀]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.1 hv with h | h
      · exact hvA₁ h
      · exact hvA₂ h
    exact exists_image_pendant φ hac.symm hbc.symm hab (hφ₁.trans Sym2.eq_swap)
      (hφ₂.trans Sym2.eq_swap) hφ₀ a1 a2 a0 hne
  have chords_adj : ∀ f g : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) → (g : Sym2 V) = s(A₀, A₂) →
      G.lineGraph.Adj f g := by
    intro f g hf hg
    refine lineGraph_adj_iff_exists.2 ⟨?_, A₀, by rw [hf]; exact Sym2.mem_mk_left _ _,
      by rw [hg]; exact Sym2.mem_mk_left _ _⟩
    intro h
    have h' : s(A₀, A₁) = s(A₀, A₂) := by rw [← hf, ← hg, h]
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
    · exact hA₁₂ h'
    · exact hA₀₂ h'
  have chords01_12 : ∀ f g : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      (g : Sym2 V) = s(A₁, A₂) → G.lineGraph.Adj f g := by
    intro f g hf hg
    refine lineGraph_adj_iff_exists.2 ⟨?_, A₁, by rw [hf]; exact Sym2.mem_mk_right _ _,
      by rw [hg]; exact Sym2.mem_mk_left _ _⟩
    intro h
    have h' : s(A₀, A₁) = s(A₁, A₂) := by rw [← hf, ← hg, h]
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h', -⟩ | ⟨h', -⟩
    · exact hA₀₁ h'
    · exact hA₀₂ h'
  have chords02_12 : ∀ f g : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      (g : Sym2 V) = s(A₁, A₂) → G.lineGraph.Adj f g := by
    intro f g hf hg
    refine lineGraph_adj_iff_exists.2 ⟨?_, A₂, by rw [hf]; exact Sym2.mem_mk_right _ _,
      by rw [hg]; exact Sym2.mem_mk_right _ _⟩
    intro h
    have h' : s(A₀, A₂) = s(A₁, A₂) := by rw [← hf, ← hg, h]
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h', -⟩ | ⟨h', -⟩
    · exact hA₀₁ h'
    · exact hA₀₂ h'
  rcases hd with ⟨d, hd⟩
  rcases hd with hd | hd | hd
  · obtain ⟨t, hta, htb, htc, ht⟩ := img01 d hd
    refine ⟨t, hta, htb, htc, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · have hfd : f = d := Subtype.ext (hf.trans hd.symm)
      rw [hfd]; exact ht
    · obtain ⟨u, _hub, hua, _huc, hu⟩ := img02 f hf
      have hadj : H.lineGraph.Adj (φ d) (φ f) :=
        φ.map_rel_iff.2 (chords_adj d f hd hf)
      have htu : t = u :=
        pendant_eq_of_adj hab hta htb hua (φ d) (φ f) ht hu hadj
      rwa [← htu] at hu
    · obtain ⟨u, _huc, hua, _hub, hu⟩ := img12 f hf
      have hadj : H.lineGraph.Adj (φ d) (φ f) :=
        φ.map_rel_iff.2 (chords01_12 d f hd hf)
      have htu : t = u :=
        pendant_eq_of_adj hac hta htc hua (φ d) (φ f) ht hu hadj
      rwa [← htu] at hu
  · obtain ⟨t, htb, hta, htc, ht⟩ := img02 d hd
    refine ⟨t, hta, htb, htc, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨u, hua, hub, _huc, hu⟩ := img01 f hf
      have hadj : H.lineGraph.Adj (φ f) (φ d) :=
        φ.map_rel_iff.2 (chords_adj f d hf hd)
      have hut : u = t :=
        pendant_eq_of_adj hab hua hub hta (φ f) (φ d) hu ht hadj
      rwa [hut] at hu
    · have hfd : f = d := Subtype.ext (hf.trans hd.symm)
      rw [hfd]; exact ht
    · obtain ⟨u, huc, _hua, hub, hu⟩ := img12 f hf
      have hadj : H.lineGraph.Adj (φ f) (φ d) :=
        (φ.map_rel_iff.2 (chords02_12 d f hd hf)).symm
      have hut : u = t :=
        pendant_eq_of_adj hbc.symm huc hub htc (φ f) (φ d) hu ht hadj
      rwa [hut] at hu
  · obtain ⟨t, htc, hta, htb, ht⟩ := img12 d hd
    refine ⟨t, hta, htb, htc, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨u, hua, _hub, huc, hu⟩ := img01 f hf
      have hadj : H.lineGraph.Adj (φ f) (φ d) :=
        φ.map_rel_iff.2 (chords01_12 f d hf hd)
      have hut : u = t :=
        pendant_eq_of_adj hac hua huc hta (φ f) (φ d) hu ht hadj
      rwa [hut] at hu
    · obtain ⟨u, hub, _hua, huc, hu⟩ := img02 f hf
      have hadj : H.lineGraph.Adj (φ f) (φ d) :=
        φ.map_rel_iff.2 (chords02_12 f d hf hd)
      have hut : u = t :=
        pendant_eq_of_adj hbc hub huc htb (φ f) (φ d) hu ht hadj
      rwa [hut] at hu
    · have hfd : f = d := Subtype.ext (hf.trans hd.symm)
      rw [hfd]; exact ht

/-- In the chord configuration, if at least one chord between `A₀, A₁, A₂` is present,
then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_chord_case (hHc : H.Connected) (φ : G.lineGraph ≃g H.lineGraph)
    {v : V} {e₀ e₁ e₂ : G.edgeSet} {A₀ A₁ A₂ : V} {a b c t : W}
    (hA₀ : (e₀ : Sym2 V) = s(v, A₀)) (hA₁ : (e₁ : Sym2 V) = s(v, A₁))
    (hA₂ : (e₂ : Sym2 V) = s(v, A₂))
    (hvA₀ : v ≠ A₀) (hvA₁ : v ≠ A₁) (hvA₂ : v ≠ A₂)
    (hA₀₁ : A₀ ≠ A₁) (hA₀₂ : A₀ ≠ A₂) (hA₁₂ : A₁ ≠ A₂)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hlocal : ∀ f : G.edgeSet, f = e₀ ∨ f = e₁ ∨ f = e₂ ∨ (f : Sym2 V) = s(A₀, A₁) ∨
      (f : Sym2 V) = s(A₀, A₂) ∨ (f : Sym2 V) = s(A₁, A₂))
    (hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂)
    (himg01 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁) →
      ((φ f : H.edgeSet) : Sym2 W) = s(a, t))
    (himg02 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(b, t))
    (himg12 : ∀ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂) →
      ((φ f : H.edgeSet) : Sym2 W) = s(c, t))
    (hd : ∃ d : G.edgeSet, d ≠ e₀ ∧ d ≠ e₁ ∧ d ≠ e₂) :
    Nonempty (G ≃g H) := by
  classical
  let P01 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₁)
  let P02 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₀, A₂)
  let P12 : Prop := ∃ f : G.edgeSet, (f : Sym2 V) = s(A₁, A₂)
  have hclass : ∀ e : G.edgeSet, (e : Sym2 V) = s(v, A₀) ∨ (e : Sym2 V) = s(v, A₁) ∨
      (e : Sym2 V) = s(v, A₂) ∨ (P01 ∧ (e : Sym2 V) = s(A₀, A₁)) ∨
      (P02 ∧ (e : Sym2 V) = s(A₀, A₂)) ∨ (P12 ∧ (e : Sym2 V) = s(A₁, A₂)) := by
    intro e
    rcases hlocal e with h | h | h | h | h | h
    · exact Or.inl ((congrArg Subtype.val h).trans hA₀)
    · exact Or.inr (Or.inl ((congrArg Subtype.val h).trans hA₁))
    · exact Or.inr (Or.inr (Or.inl ((congrArg Subtype.val h).trans hA₂)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, h⟩, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, h⟩, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨e, h⟩, h⟩))))
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := hd
  have hP_or : P01 ∨ P02 ∨ P12 := by
    rcases hlocal d with h | h | h | h | h | h
    · exact absurd h hd₀
    · exact absurd h hd₁
    · exact absurd h hd₂
    · exact Or.inl ⟨d, h⟩
    · exact Or.inr (Or.inl ⟨d, h⟩)
    · exact Or.inr (Or.inr ⟨d, h⟩)
  have hvertsH : ∀ x : W, x = a ∨ x = b ∨ x = c ∨ x = t :=
    forall_eq_of_chord_config_image hHc φ hA₀ hA₁ hA₂ hφ₀ hφ₁ hφ₂ P01 P02 P12
      id id id (fun _ f hf => himg01 f hf) (fun _ f hf => himg02 f hf)
      (fun _ f hf => himg12 f hf) hclass hP_or
  have hGedge := mem_edgeSet_iff_of_chord_config hA₀ hA₁ hA₂ P01 P02 P12 id id id hclass
  have hHedge := mem_edgeSet_iff_of_chord_config_image φ hA₀ hA₁ hA₂ hφ₀ hφ₁ hφ₂ P01 P02 P12
    id id id (fun _ f hf => himg01 f hf) (fun _ f hf => himg02 f hf)
    (fun _ f hf => himg12 f hf) hclass
  have hsym : ∀ (ψ : V ≃ W) (p q r u : V),
      s(ψ p, ψ q) = s(ψ r, ψ u) ↔ s(p, q) = s(r, u) := by
    intro ψ p q r u
    simp only [← Sym2.map_mk]
    exact (Sym2.map.injective ψ.injective).eq_iff
  rcases hP_or with hP01 | hP02 | hP12
  · let ψ := equivOfFour v A₀ A₁ A₂ a b c t hverts hvertsH
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab hac hta.symm hbc htb.symm htc.symm
    have h0 : ψ v = a := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = b := equivOfFour_apply_one ..
    have h2 : ψ A₁ = c := equivOfFour_apply_two ..
    have h3 : ψ A₂ = t := equivOfFour_apply_three ..
    refine ⟨isoOfEquivOfAdjIff ψ fun x y => ?_⟩
    rw [← mem_edgeSet, hHedge (ψ x) (ψ y), ← mem_edgeSet, hGedge x y,
      ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP01, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  · have hvertsH' : ∀ x : W, x = b ∨ x = a ∨ x = t ∨ x = c := fun x => by
      rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp
    let ψ := equivOfFour v A₀ A₁ A₂ b a t c hverts hvertsH'
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ hab.symm htb.symm hbc hta.symm hac htc
    have h0 : ψ v = b := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = a := equivOfFour_apply_one ..
    have h2 : ψ A₁ = t := equivOfFour_apply_two ..
    have h3 : ψ A₂ = c := equivOfFour_apply_three ..
    have hsab : s(a, b) = s(ψ v, ψ A₀) := by rw [h0, h1, Sym2.eq_swap]
    have hsct : s(c, t) = s(ψ A₁, ψ A₂) := by rw [h2, h3, Sym2.eq_swap]
    refine ⟨isoOfEquivOfAdjIff ψ fun x y => ?_⟩
    rw [← mem_edgeSet, hHedge (ψ x) (ψ y), ← mem_edgeSet, hGedge x y,
      hsab, hsct, ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP02, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]
  · have hvertsH' : ∀ x : W, x = c ∨ x = t ∨ x = a ∨ x = b := fun x => by
      rcases hvertsH x with rfl | rfl | rfl | rfl <;> simp
    let ψ := equivOfFour v A₀ A₁ A₂ c t a b hverts hvertsH'
      hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂ htc.symm hac.symm hbc.symm hta htb hab
    have h0 : ψ v = c := equivOfFour_apply_zero ..
    have h1 : ψ A₀ = t := equivOfFour_apply_one ..
    have h2 : ψ A₁ = a := equivOfFour_apply_two ..
    have h3 : ψ A₂ = b := equivOfFour_apply_three ..
    have hsac : s(a, c) = s(ψ v, ψ A₁) := by rw [h0, h2, Sym2.eq_swap]
    have hsbc : s(b, c) = s(ψ v, ψ A₂) := by rw [h0, h3, Sym2.eq_swap]
    have hsat : s(a, t) = s(ψ A₀, ψ A₁) := by rw [h1, h2, Sym2.eq_swap]
    have hsbt : s(b, t) = s(ψ A₀, ψ A₂) := by rw [h1, h3, Sym2.eq_swap]
    refine ⟨isoOfEquivOfAdjIff ψ fun x y => ?_⟩
    rw [← mem_edgeSet, hHedge (ψ x) (ψ y), ← mem_edgeSet, hGedge x y,
      hsac, hsbc, hsat, hsbt, ← h0, ← h1, ← h2, ← h3]
    simp only [hsym ψ, hP12, true_and]
    constructor <;> rintro (h | h | h | h | h | h) <;> simp [h]

/-- If a line-graph isomorphism maps the three edges of the star of `v` onto the sides of a
triangle `a b c` of `H`, and `G` has an edge outside the star of `v`, then `G` and `H` are
isomorphic. -/
theorem nonempty_iso_of_three_star_and_chord (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V} {e₀ e₁ e₂ : G.edgeSet}
    (he₀ : e₀ ∈ edgeStar G v) (he₁ : e₁ ∈ edgeStar G v) (he₂ : e₂ ∈ edgeStar G v)
    (hcover : ∀ e ∈ edgeStar G v, e = e₀ ∨ e = e₁ ∨ e = e₂)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hφ₀ : ((φ e₀ : H.edgeSet) : Sym2 W) = s(a, b))
    (hφ₁ : ((φ e₁ : H.edgeSet) : Sym2 W) = s(a, c))
    (hφ₂ : ((φ e₂ : H.edgeSet) : Sym2 W) = s(b, c))
    (hd : ∃ d : G.edgeSet, d ≠ e₀ ∧ d ≠ e₁ ∧ d ≠ e₂) :
    Nonempty (G ≃g H) := by
  obtain ⟨d, hd₀, hd₁, hd₂⟩ := hd
  let A₀ := Sym2.Mem.other (show v ∈ (e₀ : Sym2 V) from he₀)
  let A₁ := Sym2.Mem.other (show v ∈ (e₁ : Sym2 V) from he₁)
  let A₂ := Sym2.Mem.other (show v ∈ (e₂ : Sym2 V) from he₂)
  have hlocal : ∀ f : G.edgeSet, f = e₀ ∨ f = e₁ ∨ f = e₂ ∨ (f : Sym2 V) = s(A₀, A₁) ∨
      (f : Sym2 V) = s(A₀, A₂) ∨ (f : Sym2 V) = s(A₁, A₂) :=
    local_of_triangle_image hG φ he₀ he₁ he₂ hcover hab hac hbc hφ₀ hφ₁ hφ₂
  have hvA₀ : v ≠ A₀ := (other_ne_self he₀).symm
  have hvA₁ : v ≠ A₁ := (other_ne_self he₁).symm
  have hvA₂ : v ≠ A₂ := (other_ne_self he₂).symm
  have hA₀ : (e₀ : Sym2 V) = s(v, A₀) := sym2_eq_mk_other he₀
  have hA₁ : (e₁ : Sym2 V) = s(v, A₁) := sym2_eq_mk_other he₁
  have hA₂ : (e₂ : Sym2 V) = s(v, A₂) := sym2_eq_mk_other he₂
  have dist : ∀ {e e' : G.edgeSet} (he : v ∈ (e : Sym2 V)) (he' : v ∈ (e' : Sym2 V)),
      e ≠ e' → Sym2.Mem.other he ≠ Sym2.Mem.other he' := by
    intro e e' he he' hne h
    apply hne
    apply Subtype.ext
    rw [sym2_eq_mk_other he, sym2_eq_mk_other he']
    exact congrArg (fun t => s(v, t)) h
  have d₀₁ : e₀ ≠ e₁ := by
    intro h
    have h' := hφ₀.symm.trans
      ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₁)
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbc h
    · exact hac h
  have d₀₂ : e₀ ≠ e₂ := by
    intro h
    have h' := hφ₀.symm.trans
      ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
  have d₁₂ : e₁ ≠ e₂ := by
    intro h
    have h' := hφ₁.symm.trans
      ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h, -⟩ | ⟨h, -⟩
    · exact hab h
    · exact hac h
  have hA₀₁ : A₀ ≠ A₁ := dist he₀ he₁ d₀₁
  have hA₀₂ : A₀ ≠ A₂ := dist he₀ he₂ d₀₂
  have hA₁₂ : A₁ ≠ A₂ := dist he₁ he₂ d₁₂
  have hverts : ∀ x : V, x = v ∨ x = A₀ ∨ x = A₁ ∨ x = A₂ := by
    intro x
    obtain ⟨e, he⟩ := edgeStar_nonempty_of_connected hG ⟨e₀, e₀.property⟩ x
    have hx : x ∈ (e : Sym2 V) := he
    rcases hlocal e with h | h | h | h | h | h
    · rw [h, hA₀, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · rw [h, hA₁, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h)))
    · rw [h, hA₂, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
    · rw [h, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
    · rw [h, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
    · rw [h, Sym2.mem_iff] at hx
      exact hx.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
  have hdcl : (d : Sym2 V) = s(A₀, A₁) ∨ (d : Sym2 V) = s(A₀, A₂) ∨
      (d : Sym2 V) = s(A₁, A₂) := by
    rcases hlocal d with h | h | h | h | h | h
    · exact absurd h hd₀
    · exact absurd h hd₁
    · exact absurd h hd₂
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨t, hta, htb, htc, himg01, himg02, himg12⟩ :=
    exists_pendant_image_of_chord φ hA₀ hA₁ hA₂ hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂
      hab hac hbc hφ₀ hφ₁ hφ₂ ⟨d, hdcl⟩
  exact nonempty_iso_of_chord_case hH φ hA₀ hA₁ hA₂ hvA₀ hvA₁ hvA₂ hA₀₁ hA₀₂ hA₁₂
    hab hac hbc hta htb htc hφ₀ hφ₁ hφ₂ hlocal hverts himg01 himg02 himg12
    ⟨d, hd₀, hd₁, hd₂⟩

/-- If a line-graph isomorphism fails to map the star of `v` into a star, then either `G` is
`K_{1,3}` and `H` is `K₃`, or `G` and `H` are isomorphic. -/
theorem iso_or_triangle_of_not_star (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) {v : V}
    (hv : ∀ w : W, ∃ e ∈ edgeStar G v, φ e ∉ edgeStar H w) :
    (Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)) ∧
      Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3)))) ∨ Nonempty (G ≃g H) := by
  classical
  have := hH.nonempty
  obtain ⟨e₀, e₁, e₂, he₀, he₁, he₂, hcover, a, b, c, hab, hac, hbc, hφ₀, hφ₁, hφ₂⟩ :=
    exists_triangle_of_not_star φ hv
  by_cases hall : ∀ e : G.edgeSet, e = e₀ ∨ e = e₁ ∨ e = e₂
  · left
    have d₀₁ : e₀ ≠ e₁ := by
      intro h
      have := hφ₀.symm.trans
        ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₁)
      rw [Sym2.eq_iff] at this
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact hbc h
      · exact hac h
    have d₀₂ : e₀ ≠ e₂ := by
      intro h
      have := hφ₀.symm.trans
        ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
      rw [Sym2.eq_iff] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · exact hab h
      · exact hac h
    have d₁₂ : e₁ ≠ e₂ := by
      intro h
      have := hφ₁.symm.trans
        ((congrArg (fun x : H.edgeSet => (x : Sym2 W)) (congrArg φ h)).trans hφ₂)
      rw [Sym2.eq_iff] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · exact hab h
      · exact hac h
    refine ⟨nonempty_iso_completeBipartite_of_three_star hG he₀ he₁ he₂ d₀₁ d₀₂ d₁₂ hall,
      nonempty_iso_top_of_triangle hH hab hac hbc hφ₀ hφ₁ hφ₂ (fun f => ?_)⟩
    obtain ⟨e, rfl⟩ : ∃ e : G.edgeSet, φ e = f := ⟨φ.symm f, φ.apply_symm_apply f⟩
    rcases hall e with h | h | h
    · exact Or.inl (congrArg φ h)
    · exact Or.inr (Or.inl (congrArg φ h))
    · exact Or.inr (Or.inr (congrArg φ h))
  · right
    push Not at hall
    obtain ⟨d, hd₀, hd₁, hd₂⟩ := hall
    exact nonempty_iso_of_three_star_and_chord hG hH φ he₀ he₁ he₂ hcover
      hab hac hbc hφ₀ hφ₁ hφ₂ ⟨d, hd₀, hd₁, hd₂⟩

/-- A connected graph with no edges is a single vertex. -/
theorem subsingleton_of_connected_of_edgeSet_eq_empty (hG : G.Connected) (h : G.edgeSet = ∅) :
    Subsingleton V := by
  have hbot : G = ⊥ := edgeSet_eq_empty.1 h
  subst hbot
  exact (connected_bot_iff.1 hG).1

/-- Connected graphs without edges are isomorphic. -/
theorem nonempty_iso_of_edgeSet_eq_empty (hG : G.Connected) (hH : H.Connected)
    (h : G.edgeSet = ∅) (h' : H.edgeSet = ∅) : Nonempty (G ≃g H) := by
  have := subsingleton_of_connected_of_edgeSet_eq_empty hG h
  have := subsingleton_of_connected_of_edgeSet_eq_empty hH h'
  have := hG.nonempty
  have := hH.nonempty
  refine ⟨{ toEquiv := ⟨fun _ => hH.nonempty.some, fun _ => hG.nonempty.some,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, map_rel_iff' := ?_ }⟩
  obtain rfl := edgeSet_eq_empty.1 h
  obtain rfl := edgeSet_eq_empty.1 h'
  intro a b
  simp [bot_adj]

/-- If the star of `a` has two distinct edges, it determines `a`: any vertex whose star contains
it is `a`. -/
theorem eq_of_edgeStar_subset_of_nontrivial {a b : V} (ha : (edgeStar G a).Nontrivial)
    (hsub : edgeStar G a ⊆ edgeStar G b) : a = b := by
  by_contra hab
  obtain ⟨e, he, f, hf, hef⟩ := ha
  have key : ∀ g ∈ edgeStar G a, (g : Sym2 V) = s(a, b) := by
    intro g hg
    exact (Sym2.mem_and_mem_iff hab).1 ⟨hg, hsub hg⟩
  exact hef (Subtype.ext ((key e he).trans (key f hf).symm))

/-- In a connected graph with two distinct edges, equal stars have equal centres. -/
theorem eq_of_edgeStar_eq (hG : G.Connected) (hE : ∃ e f : G.edgeSet, e ≠ f) {a b : V}
    (hstar : edgeStar G a = edgeStar G b) : a = b := by
  by_contra hab
  obtain ⟨e₀, f₀, hef⟩ := hE
  obtain ⟨g, hg⟩ := edgeStar_nonempty_of_connected hG ⟨e₀, e₀.property⟩ a
  have hgb : b ∈ (g : Sym2 V) := by
    have : g ∈ edgeStar G b := hstar ▸ hg
    exact this
  have hg_eq : (g : Sym2 V) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hg, hgb⟩
  -- every edge is `g`
  have hall : ∀ d : G.edgeSet, d = g := by
    apply forall_of_closed_of_connected hG (v := a) (P := fun d => d = g)
    · intro d hd
      have hdb : b ∈ (d : Sym2 V) := by
        have : d ∈ edgeStar G b := hstar ▸ hd
        exact this
      exact Subtype.ext (((Sym2.mem_and_mem_iff hab).1 ⟨hd, hdb⟩).trans hg_eq.symm)
    · intro d d' hd hadj
      subst hd
      obtain ⟨-, x, hxd', hxg⟩ := lineGraph_adj_iff_exists.1 hadj
      rw [hg_eq, Sym2.mem_iff] at hxg
      have hstar' : d' ∈ edgeStar G a ∨ d' ∈ edgeStar G b := by
        rcases hxg with h | h
        · left
          rw [mem_edgeStar, ← h]
          exact hxd'
        · right
          rw [mem_edgeStar, ← h]
          exact hxd'
      have hda : a ∈ (d' : Sym2 V) := by
        rcases hstar' with h | h
        · exact h
        · have h' : d' ∈ edgeStar G a := hstar.symm ▸ h
          exact h'
      have hdb : b ∈ (d' : Sym2 V) := by
        rcases hstar' with h | h
        · have h' : d' ∈ edgeStar G b := hstar ▸ h
          exact h'
        · exact h
      exact Subtype.ext (((Sym2.mem_and_mem_iff hab).1 ⟨hda, hdb⟩).trans hg_eq.symm)
  exact hef ((hall e₀).trans (hall f₀).symm)

/-- A nonempty set that is not nontrivial has at most one element. -/
theorem eq_of_mem_of_nonempty_of_not_nontrivial {α : Type*} {s : Set α}
    (hns : ¬s.Nontrivial) {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b := by
  by_contra hab
  exact hns ⟨a, ha, b, hb, hab⟩

/-- If a line-graph isomorphism and its inverse both preserve stars, and `G` has two distinct
edges, then every vertex of `G` has a unique corresponding vertex of `H`: the centre of the
image of its star. -/
theorem existsUnique_image_edgeStar_eq (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ)
    (hφs : StarPreserving φ.symm) (hE : ∃ e f : G.edgeSet, e ≠ f) (v : V) :
    ∃! w : W, (⇑φ) '' (edgeStar G v) = edgeStar H w := by
  obtain ⟨e₀, f₀, hef₀⟩ := hE
  have hEH : ∃ e f : H.edgeSet, e ≠ f :=
    ⟨φ e₀, φ f₀, fun h => hef₀ (φ.injective h)⟩
  have hGne : G.edgeSet.Nonempty := ⟨e₀, e₀.property⟩
  have good_of_nontrivial : ∀ {x : V}, (edgeStar G x).Nontrivial →
      ∃ w : W, (⇑φ) '' (edgeStar G x) = edgeStar H w := by
    intro x hx
    obtain ⟨w, hw⟩ := hφ x
    obtain ⟨u, hu⟩ := hφs w
    have hsub : edgeStar G x ⊆ edgeStar G u := by
      intro e he
      have hmem : φ.symm (φ e) ∈ edgeStar G u := hu (φ e) (hw e he)
      rwa [RelIso.symm_apply_apply] at hmem
    have hxu : x = u := eq_of_edgeStar_subset_of_nontrivial hx hsub
    subst hxu
    refine ⟨w, ?_⟩
    ext f
    constructor
    · rintro ⟨e, he, rfl⟩
      exact hw e he
    · intro hf
      exact ⟨φ.symm f, hu f hf, φ.apply_symm_apply f⟩
  by_cases hx : (edgeStar G v).Nontrivial
  · obtain ⟨w, hw⟩ := good_of_nontrivial hx
    exact ⟨w, hw, fun w' hw' => eq_of_edgeStar_eq hH hEH (hw'.symm.trans hw)⟩
  · obtain ⟨e, he⟩ := edgeStar_nonempty_of_connected hG hGne v
    have hsingle : ∀ f ∈ edgeStar G v, f = e :=
      fun f hf => eq_of_mem_of_nonempty_of_not_nontrivial hx hf he
    obtain ⟨u, hu, huv⟩ : ∃ u : V, (e : Sym2 V) = s(v, u) ∧ u ≠ v :=
      ⟨Sym2.Mem.other he, sym2_eq_mk_other he, other_ne_self he⟩
    have heu : e ∈ edgeStar G u := by
      rw [mem_edgeStar, hu]
      exact Sym2.mem_mk_right v u
    have hstar_u : (edgeStar G u).Nontrivial := by
      by_contra hnu
      have hsingle_u : ∀ f ∈ edgeStar G u, f = e :=
        fun f hf => eq_of_mem_of_nonempty_of_not_nontrivial hnu hf heu
      obtain ⟨d, hd⟩ : ∃ d : G.edgeSet, d ≠ e := by
        by_cases ha : e₀ = e
        · refine ⟨f₀, fun h => hef₀ (ha.trans h.symm)⟩
        · exact ⟨e₀, ha⟩
      have hall : ∀ f : G.edgeSet, f = e := by
        apply forall_of_closed_of_connected hG (v := v) (P := fun f => f = e)
        · intro f hf
          exact hsingle f hf
        · intro a b ha hadj
          subst ha
          obtain ⟨-, x, hxb, hxe⟩ := lineGraph_adj_iff_exists.1 hadj
          rw [hu, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact hsingle b hxb
          · exact hsingle_u b hxb
      exact hd (hall d)
    obtain ⟨wu, hwu⟩ := good_of_nontrivial hstar_u
    have he_wu : φ e ∈ edgeStar H wu := by
      rw [← hwu]
      exact ⟨e, heu, rfl⟩
    obtain ⟨w1, hw1eq, hw1ne⟩ : ∃ w1 : W,
        ((φ e : H.edgeSet) : Sym2 W) = s(wu, w1) ∧ w1 ≠ wu :=
      ⟨Sym2.Mem.other he_wu, sym2_eq_mk_other he_wu, other_ne_self he_wu⟩
    have hφe_w1 : φ e ∈ edgeStar H w1 := by
      rw [mem_edgeStar, hw1eq]
      exact Sym2.mem_mk_right wu w1
    have hw1_image : (⇑φ) '' (edgeStar G v) = edgeStar H w1 := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        have hge : g = e := hsingle g hg
        subst hge
        exact hφe_w1
      · intro hf
        obtain ⟨u1, hu1⟩ := hφs w1
        have he_u1 : e ∈ edgeStar G u1 := by
          have hmem := hu1 (φ e) hφe_w1
          rwa [RelIso.symm_apply_apply] at hmem
        have hf_u1 : φ.symm f ∈ edgeStar G u1 := hu1 f hf
        have hu1_eq : u1 = v ∨ u1 = u := by
          have hmem : u1 ∈ (e : Sym2 V) := he_u1
          rw [hu, Sym2.mem_iff] at hmem
          exact hmem
        rcases hu1_eq with rfl | rfl
        · have hfe : φ.symm f = e := hsingle _ hf_u1
          refine ⟨e, he, ?_⟩
          rw [← hfe]
          exact φ.apply_symm_apply f
        · by_cases hfn : (edgeStar H w1).Nontrivial
          · exfalso
            have hsubH : edgeStar H w1 ⊆ edgeStar H wu := by
              intro g hg
              have hg1 : φ.symm g ∈ edgeStar G u1 := hu1 g hg
              rw [← hwu]
              exact ⟨φ.symm g, hg1, φ.apply_symm_apply g⟩
            exact hw1ne (eq_of_edgeStar_subset_of_nontrivial hfn hsubH)
          · have hfeq : f = φ e :=
              eq_of_mem_of_nonempty_of_not_nontrivial hfn hf hφe_w1
            exact ⟨e, he, hfeq.symm⟩
    exact ⟨w1, hw1_image,
      fun w' hw' => eq_of_edgeStar_eq hH hEH (hw'.symm.trans hw1_image)⟩

/-- If a line-graph isomorphism and its inverse both preserve stars, and `G` has two distinct
edges, then `G` and `H` are isomorphic, by sending each vertex to the centre of the image of its
star. -/
theorem nonempty_iso_of_starPreserving (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (hφ : StarPreserving φ)
    (hφs : StarPreserving φ.symm) (hE : ∃ e f : G.edgeSet, e ≠ f) :
    Nonempty (G ≃g H) := by
  have hEH : ∃ e f : H.edgeSet, e ≠ f := by
    obtain ⟨e₀, f₀, hef₀⟩ := hE
    exact ⟨φ e₀, φ f₀, fun h => hef₀ (φ.injective h)⟩
  have hψex : ∀ v : V, ∃ w : W, (⇑φ) '' (edgeStar G v) = edgeStar H w :=
    fun v => (existsUnique_image_edgeStar_eq hG hH φ hφ hφs hE v).exists
  choose ψ hψ using hψex
  have hχex : ∀ w : W, ∃ u : V, (⇑φ.symm) '' (edgeStar H w) = edgeStar G u :=
    fun w => (existsUnique_image_edgeStar_eq hH hG φ.symm hφs hφ hEH w).exists
  choose χ hχ using hχex
  have hχψ : ∀ v : V, χ (ψ v) = v := by
    intro v
    apply eq_of_edgeStar_eq hG hE
    calc edgeStar G (χ (ψ v)) = (⇑φ.symm) '' (edgeStar H (ψ v)) := (hχ (ψ v)).symm
      _ = (⇑φ.symm) '' ((⇑φ) '' (edgeStar G v)) := by rw [hψ v]
      _ = edgeStar G v := by
        simp only [Set.image_image, RelIso.symm_apply_apply, Set.image_id']
  have hψχ : ∀ w : W, ψ (χ w) = w := by
    intro w
    apply eq_of_edgeStar_eq hH hEH
    calc edgeStar H (ψ (χ w)) = (⇑φ) '' (edgeStar G (χ w)) := (hψ (χ w)).symm
      _ = (⇑φ) '' ((⇑φ.symm) '' (edgeStar H w)) := by rw [hχ w]
      _ = edgeStar H w := by
        simp only [Set.image_image, RelIso.apply_symm_apply, Set.image_id']
  refine ⟨isoOfEquivOfAdjIff ⟨ψ, χ, hχψ, hψχ⟩ ?_⟩
  intro x y
  change H.Adj (ψ x) (ψ y) ↔ G.Adj x y
  have hψinj : Function.Injective ψ := fun a b h => by
    rw [← hχψ a, ← hχψ b, h]
  constructor
  · intro hxy
    have hne : x ≠ y := by
      intro h
      subst h
      exact hxy.ne rfl
    let eH : H.edgeSet := ⟨s(ψ x, ψ y), (mem_edgeSet H).2 hxy⟩
    have hxmem : x ∈ ((φ.symm eH : G.edgeSet) : Sym2 V) := by
      have h1 : eH ∈ (⇑φ) '' edgeStar G x := by
        rw [hψ x]
        exact mem_edgeStar.2 (Sym2.mem_mk_left _ _)
      obtain ⟨e, he, hef⟩ := h1
      have hee : φ.symm eH = e := by
        rw [← hef]
        exact RelIso.symm_apply_apply φ e
      rw [hee]
      exact mem_edgeStar.1 he
    have hymem : y ∈ ((φ.symm eH : G.edgeSet) : Sym2 V) := by
      have h1 : eH ∈ (⇑φ) '' edgeStar G y := by
        rw [hψ y]
        exact mem_edgeStar.2 (Sym2.mem_mk_right _ _)
      obtain ⟨e, he, hef⟩ := h1
      have hee : φ.symm eH = e := by
        rw [← hef]
        exact RelIso.symm_apply_apply φ e
      rw [hee]
      exact mem_edgeStar.1 he
    have heq : ((φ.symm eH : G.edgeSet) : Sym2 V) = s(x, y) :=
      (Sym2.mem_and_mem_iff hne).1 ⟨hxmem, hymem⟩
    rw [← mem_edgeSet, ← heq]
    exact (φ.symm eH).property
  · intro hxy
    have hne : x ≠ y := hxy.ne
    have hne' : ψ x ≠ ψ y := fun h => hne (hψinj h)
    let eG : G.edgeSet := ⟨s(x, y), (mem_edgeSet G).2 hxy⟩
    have hxmem : ψ x ∈ ((φ eG : H.edgeSet) : Sym2 W) := by
      have h1 : φ eG ∈ (⇑φ) '' edgeStar G x :=
        ⟨eG, mem_edgeStar.2 (Sym2.mem_mk_left _ _), rfl⟩
      rw [hψ x] at h1
      exact mem_edgeStar.1 h1
    have hymem : ψ y ∈ ((φ eG : H.edgeSet) : Sym2 W) := by
      have h1 : φ eG ∈ (⇑φ) '' edgeStar G y :=
        ⟨eG, mem_edgeStar.2 (Sym2.mem_mk_right _ _), rfl⟩
      rw [hψ y] at h1
      exact mem_edgeStar.1 h1
    have heq : ((φ eG : H.edgeSet) : Sym2 W) = s(ψ x, ψ y) :=
      (Sym2.mem_and_mem_iff hne').1 ⟨hxmem, hymem⟩
    rw [← mem_edgeSet, ← heq]
    exact (φ eG).property

/-- Connected graphs each having exactly one edge are isomorphic. -/
theorem nonempty_iso_of_forall_edgeSet_eq (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph) (e0 : G.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e0) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨a, b, he0, hab⟩ : ∃ a b : V, (e0 : Sym2 V) = s(a, b) ∧ a ≠ b := by
    obtain ⟨e0val, he0mem⟩ := e0
    induction e0val using Sym2.inductionOn with
    | mk a b =>
      exact ⟨a, b, rfl, ((mem_edgeSet G).1 he0mem).ne⟩
  obtain ⟨p, q, hf0, hpq⟩ : ∃ p q : W,
      ((φ e0 : H.edgeSet) : Sym2 W) = s(p, q) ∧ p ≠ q := by
    obtain ⟨f0val, hf0mem⟩ := φ e0
    induction f0val using Sym2.inductionOn with
    | mk p q =>
      exact ⟨p, q, rfl, ((mem_edgeSet H).1 hf0mem).ne⟩
  have hvertsG : ∀ x : V, x = a ∨ x = b := by
    intro x
    obtain ⟨e, he⟩ := edgeStar_nonempty_of_connected hG ⟨e0, e0.property⟩ x
    have hx : x ∈ (e : Sym2 V) := mem_edgeStar.1 he
    rw [hcover e, he0, Sym2.mem_iff] at hx
    exact hx
  have hvertsH : ∀ x : W, x = p ∨ x = q := by
    intro x
    obtain ⟨e, he⟩ := edgeStar_nonempty_of_connected hH ⟨φ e0, (φ e0).property⟩ x
    have hx : x ∈ (e : Sym2 W) := mem_edgeStar.1 he
    obtain ⟨g, rfl⟩ : ∃ g : G.edgeSet, φ g = e := ⟨φ.symm e, φ.apply_symm_apply e⟩
    rw [hcover g, hf0, Sym2.mem_iff] at hx
    exact hx
  have hadjG : ∀ x y : V, G.Adj x y ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    constructor
    · intro hxy
      have h : s(x, y) = s(a, b) := by
        have h' : (⟨s(x, y), (mem_edgeSet G).2 hxy⟩ : G.edgeSet) = e0 := hcover _
        exact (congrArg Subtype.val h').trans he0
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← mem_edgeSet, ← he0]
        exact e0.property
      · rw [adj_comm, ← mem_edgeSet, ← he0]
        exact e0.property
  have hadjH : ∀ x y : W, H.Adj x y ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    intro x y
    constructor
    · intro hxy
      have h : s(x, y) = s(p, q) := by
        have h' : (⟨s(x, y), (mem_edgeSet H).2 hxy⟩ : H.edgeSet) = φ e0 := by
          obtain ⟨g, hg⟩ : ∃ g : G.edgeSet, φ g = ⟨s(x, y), (mem_edgeSet H).2 hxy⟩ :=
            ⟨φ.symm ⟨s(x, y), (mem_edgeSet H).2 hxy⟩, φ.apply_symm_apply _⟩
          rw [hcover g] at hg
          exact hg.symm
        exact (congrArg Subtype.val h').trans hf0
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [← mem_edgeSet, ← hf0]
        exact (φ e0).property
      · rw [adj_comm, ← mem_edgeSet, ← hf0]
        exact (φ e0).property
  let ψ : V → W := fun x => if x = a then p else q
  let χ : W → V := fun x => if x = p then a else b
  have hψa : ψ a = p := by simp [ψ]
  have hψb : ψ b = q := by simp [ψ, hab.symm]
  have hχp : χ p = a := by simp [χ]
  have hχq : χ q = b := by simp [χ, hpq.symm]
  refine ⟨isoOfEquivOfAdjIff ⟨ψ, χ, ?_, ?_⟩ ?_⟩
  · intro x
    rcases hvertsG x with rfl | rfl
    · rw [hψa, hχp]
    · rw [hψb, hχq]
  · intro x
    rcases hvertsH x with rfl | rfl
    · rw [hχp, hψa]
    · rw [hχq, hψb]
  · intro x y
    change H.Adj (ψ x) (ψ y) ↔ G.Adj x y
    rw [hadjH (ψ x) (ψ y), hadjG x y]
    rcases hvertsG x with rfl | rfl <;> rcases hvertsG y with rfl | rfl <;>
      simp only [hψa, hψb] <;> grind

/-- **Whitney's isomorphism theorem.** Connected graphs with isomorphic line graphs are
isomorphic, except for the pair `K₃` and `K_{1,3}`.  See Knauer and Knauer [KK, Theorem 5.2.8]. -/
theorem nonempty_iso_of_lineGraph_iso (hG : G.Connected) (hH : H.Connected)
    (φ : G.lineGraph ≃g H.lineGraph)
    (hexc : ¬ (Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) ∧
        Nonempty (H ≃g completeBipartiteGraph (Fin 1) (Fin 3))) ∧
      ¬ (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 3)))) :
    Nonempty (G ≃g H) := by
  classical
  by_cases hempty : G.edgeSet = ∅
  · have hforall : ∀ x : Sym2 V, x ∉ G.edgeSet := Set.eq_empty_iff_forall_notMem.1 hempty
    have hHempty : H.edgeSet = ∅ := by
      ext f
      constructor
      · intro hf
        exact absurd (φ.symm ⟨f, hf⟩).property (hforall _)
      · intro hf
        exact absurd hf (Set.notMem_empty f)
    exact nonempty_iso_of_edgeSet_eq_empty hG hH hempty hHempty
  · have hGne : G.edgeSet.Nonempty := Set.ne_empty_iff_nonempty.1 hempty
    by_cases hdist : ∃ e f : G.edgeSet, e ≠ f
    · by_cases hstar : StarPreserving φ
      · by_cases hstars : StarPreserving φ.symm
        · exact nonempty_iso_of_starPreserving hG hH φ hstar hstars hdist
        · have hvneg : ∃ w : W, ∀ u : V, ∃ e ∈ edgeStar H w,
              φ.symm e ∉ edgeStar G u := by
            by_contra hcon
            apply hstars
            intro w
            by_contra hw
            apply hcon
            refine ⟨w, fun u => ?_⟩
            by_contra hu
            apply hw
            refine ⟨u, fun e he => ?_⟩
            by_contra heG
            exact hu ⟨e, he, heG⟩
          obtain ⟨w, hw⟩ := hvneg
          rcases iso_or_triangle_of_not_star hH hG φ.symm hw with h | h
          · exfalso
            exact hexc.1 ⟨h.2, h.1⟩
          · obtain ⟨e⟩ := h
            exact ⟨e.symm⟩
      · have hvneg : ∃ v : V, ∀ w : W, ∃ e ∈ edgeStar G v, φ e ∉ edgeStar H w := by
          by_contra hcon
          apply hstar
          intro v
          by_contra hv
          apply hcon
          refine ⟨v, fun w => ?_⟩
          by_contra hw
          apply hv
          refine ⟨w, fun e he => ?_⟩
          by_contra heH
          exact hw ⟨e, he, heH⟩
        obtain ⟨v, hv⟩ := hvneg
        rcases iso_or_triangle_of_not_star hG hH φ hv with h | h
        · exfalso
          exact hexc.2 ⟨h.2, h.1⟩
        · exact h
    · obtain ⟨e0, he0⟩ := hGne
      refine nonempty_iso_of_forall_edgeSet_eq hG hH φ ⟨e0, he0⟩ (fun e => ?_)
      by_contra hne
      exact hdist ⟨e, ⟨e0, he0⟩, hne⟩

end Iso

end SimpleGraph
