/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Graph.Maps
public import TauCeti.Combinatorics.Graph.Potts.Basic

/-!
# Wired boundary conditions in the Potts model

A vertex map specifies blocks by its fibres. The wired sum adds the Potts weights of colourings
constant on each block. It equals the Fortuin–Kasteleyn sum on the image graph,
where edges within a block become loops and parallel edges keep their separate weights.
Fixing the colour of one nonempty block removes a factor of the number of colours.
This comparison is independent of any embedding of the graph.
-/

public section

namespace Graph

variable {V W E R C : Type*} [CommSemiring R] (G : Graph V E) [Fintype E(G)]

/-- Pulling a colouring back from the image graph preserves its weight. -/
theorem pottsWeight_map (f : V → W) [Fintype E(G.map f)]
    (v : E(G) → R) (σ : V(G.map f) → C) :
    (G.map f).pottsWeight (fun e ↦ v ⟨e, e.property⟩) σ =
      G.pottsWeight v (σ ∘ Set.imageFactorization f V(G)) := by
  classical
  rw [pottsWeight_def, pottsWeight_def]
  -- The edge sets agree by definition of Graph.map, but their enumerations may differ.
  let i : E(G.map f) ≃ E(G) := Equiv.refl _
  apply Fintype.prod_equiv i
  intro e
  have h : (∀ x y : V(G.map f), (G.map f).IsLink e x y → σ x = σ y) ↔
      ∀ x y : V(G), G.IsLink e x y →
        (σ ∘ Set.imageFactorization f V(G)) x = (σ ∘ Set.imageFactorization f V(G)) y := by
    constructor
    · exact fun H x y hxy ↦ H _ _ (hxy.map f)
    · rintro H ⟨_, hx⟩ ⟨_, hy⟩ ⟨a, b, hab, rfl, rfl⟩
      exact H ⟨a, hab.left_mem⟩ ⟨b, hab.right_mem⟩ hab
  simp only [h]
  rfl

variable [Fintype V(G)]

open scoped Classical in
/-- The Potts sum over colourings assigning equal colours to vertices identified by `f`.
Different fibres may have the same colour. -/
noncomputable def wiredPottsPartition (f : V → W) (q : ℕ) (v : E(G) → R) : R :=
  ∑ σ : V(G) → Fin q with Function.FactorsThrough σ (f ∘ Subtype.val), G.pottsWeight v σ

open scoped Classical in
/-- The wired partition function as a restricted sum on the original vertices. -/
theorem wiredPottsPartition_def (f : V → W) (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition f q v =
      ∑ σ : V(G) → Fin q with Function.FactorsThrough σ (f ∘ Subtype.val),
        G.pottsWeight v σ := by
  rw [wiredPottsPartition]

/-- The wired partition function depends only on the fibres of the map on graph vertices. -/
theorem wiredPottsPartition_congr {W' : Type*} {f : V → W} {g : V → W'}
    (h : ∀ x y : V(G), f x = f y ↔ g x = g y)
    (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition f q v = G.wiredPottsPartition g q v := by
  classical
  rw [wiredPottsPartition_def, wiredPottsPartition_def]
  refine Finset.sum_congr (Finset.filter_congr fun σ _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Function.FactorsThrough, Function.comp_apply, h]

/-- Wiring the fibres of a vertex map gives the free Potts model on the image graph. -/
theorem wiredPottsPartition_eq_pottsPartition_map (f : V → W) [Fintype V(G.map f)]
    [Fintype E(G.map f)] (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition f q v = (G.map f).pottsPartition q (fun e ↦ v ⟨e, e.property⟩) := by
  classical
  rw [wiredPottsPartition_def, pottsPartition_eq_sum_pottsWeight]
  let p : V(G) → V(G.map f) := Set.imageFactorization f V(G)
  have hp : Function.Surjective p := Set.imageFactorization_surjective
  symm
  refine Finset.sum_bij (fun σ _ ↦ σ ∘ p) ?_ ?_ ?_ (fun σ _ ↦ G.pottsWeight_map f v σ)
  · exact fun σ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun _ _ h ↦ congrArg σ (Subtype.ext h)⟩
  · exact fun _ _ _ _ h ↦ hp.injective_comp_right h
  · intro τ hτ
    have H := (Finset.mem_filter.mp hτ).2
    obtain ⟨s, hs⟩ := hp.hasRightInverse
    refine ⟨τ ∘ s, Finset.mem_univ _, funext fun x ↦ H ?_⟩
    exact congrArg Subtype.val (hs (p x))

/-- The wired Potts–Fortuin–Kasteleyn identity, including zero colours. -/
theorem wiredPottsPartition_eq_fkPartition_map (f : V → W) [Fintype E(G.map f)]
    (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition f q v = (G.map f).fkPartition (q : R) (fun e ↦ v ⟨e, e.property⟩) := by
  classical
  let : Fintype V(G.map f) := Set.fintypeImage V(G) f
  rw [wiredPottsPartition_eq_pottsPartition_map, pottsPartition_eq_fkPartition]

/-- With no identifications the wired model has free boundary conditions. -/
theorem wiredPottsPartition_of_injOn {f : V → W} (hf : Set.InjOn f V(G))
    (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition f q v = G.pottsPartition q v := by
  classical
  rw [wiredPottsPartition_def, pottsPartition_eq_sum_pottsWeight]
  have h (σ : V(G) → Fin q) : Function.FactorsThrough σ (f ∘ Subtype.val) :=
    hf.injective.factorsThrough σ
  rw [Finset.filter_true_of_mem (fun σ _ ↦ h σ)]

/-- Wiring by the identity gives the free partition function. -/
@[simp] theorem wiredPottsPartition_id (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition id q v = G.pottsPartition q v :=
  G.wiredPottsPartition_of_injOn (Set.injOn_id _) q v

open scoped Classical in
/-- The wired sum with the colour of the block containing `x` fixed at `c`. -/
noncomputable def pinnedPottsPartition (f : V → W) {q : ℕ} (v : E(G) → R)
    (x : V(G)) (c : Fin q) : R :=
  ∑ σ : V(G) → Fin q with Function.FactorsThrough σ (f ∘ Subtype.val) ∧ σ x = c,
    G.pottsWeight v σ

open scoped Classical in
/-- The pinned sum restricts the wired colourings at a representative of the block. -/
theorem pinnedPottsPartition_def (f : V → W) {q : ℕ} (v : E(G) → R)
    (x : V(G)) (c : Fin q) :
    G.pinnedPottsPartition f v x c =
      ∑ σ : V(G) → Fin q with Function.FactorsThrough σ (f ∘ Subtype.val) ∧ σ x = c,
        G.pottsWeight v σ := by
  rw [pinnedPottsPartition]

/-- The pinned partition function depends only on the fibres of the map on graph vertices. -/
theorem pinnedPottsPartition_congr {W' : Type*} {f : V → W} {g : V → W'}
    (h : ∀ x y : V(G), f x = f y ↔ g x = g y)
    {q : ℕ} (v : E(G) → R) (x : V(G)) (c : Fin q) :
    G.pinnedPottsPartition f v x c = G.pinnedPottsPartition g v x c := by
  classical
  rw [pinnedPottsPartition_def, pinnedPottsPartition_def]
  refine Finset.sum_congr (Finset.filter_congr fun σ _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Function.FactorsThrough, Function.comp_apply, h]

/-- Pinning any vertex in the same wired block imposes the same boundary condition. -/
theorem pinnedPottsPartition_eq_of_map_eq {f : V → W} {q : ℕ} (v : E(G) → R)
    {x y : V(G)} (h : f x = f y) (c : Fin q) :
    G.pinnedPottsPartition f v x c = G.pinnedPottsPartition f v y c := by
  classical
  rw [pinnedPottsPartition_def, pinnedPottsPartition_def]
  refine Finset.sum_congr (Finset.filter_congr fun σ _ ↦ ?_) fun _ _ ↦ rfl
  exact and_congr_right fun H ↦ by rw [H (a := x) (b := y) h]

/-- The pinned partition function is independent of the chosen colour. -/
theorem pinnedPottsPartition_eq (f : V → W) {q : ℕ} (v : E(G) → R)
    (x : V(G)) (c d : Fin q) :
    G.pinnedPottsPartition f v x c = G.pinnedPottsPartition f v x d := by
  classical
  rw [pinnedPottsPartition_def, pinnedPottsPartition_def]
  let e := Equiv.swap c d
  have heσ (σ : V(G) → Fin q) : (Equiv.refl V(G)).arrowCongr e σ = e ∘ σ := by
    ext y
    simp [Equiv.arrowCongr_apply]
  refine Finset.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) ?_ ?_
  · intro σ
    have H : Function.FactorsThrough (e ∘ σ) (f ∘ Subtype.val) ↔
        Function.FactorsThrough σ (f ∘ Subtype.val) :=
      ⟨fun h _ _ hxy ↦ e.injective (h hxy), fun h ↦ h.comp_left e⟩
    have he (a : Fin q) : e a = d ↔ a = c := by
      simpa [e] using (e.injective.eq_iff (a := a) (b := c))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heσ, H, Function.comp_apply, he]
  · intro σ _
    rw [heσ, pottsWeight_comp_of_injective _ _ _ e.injective]

/-- The wired partition function is `q` times the sum with one block pinned to any colour,
even if `q` has no inverse in the weight semiring. -/
theorem wiredPottsPartition_eq_mul_pinnedPottsPartition (f : V → W) {q : ℕ}
    (v : E(G) → R) (x : V(G)) (c : Fin q) :
    G.wiredPottsPartition f q v = (q : R) * G.pinnedPottsPartition f v x c := by
  classical
  rw [wiredPottsPartition_def, ← Finset.sum_fiberwise _ (fun σ ↦ σ x)]
  calc
    _ = ∑ _ : Fin q, G.pinnedPottsPartition f v x c := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← G.pinnedPottsPartition_eq f v x d c, pinnedPottsPartition_def,
        Finset.filter_filter]
    _ = _ := by simp [nsmul_eq_mul]

/-- Fixing the colour of one block divides the wired sum by the number of colours
when this number is nonzero in the coefficient semifield. -/
theorem pinnedPottsPartition_eq_div {K : Type*} [Semifield K] (f : V → W) {q : ℕ}
    (v : E(G) → K) (x : V(G)) (c : Fin q) (hq : (q : K) ≠ 0) :
    G.pinnedPottsPartition f v x c = G.wiredPottsPartition f q v / q := by
  apply eq_div_of_mul_eq hq
  rw [mul_comm, G.wiredPottsPartition_eq_mul_pinnedPottsPartition f v x c]

/-- If every vertex lies in the pinned block, the pinned sum is the product of `1 + v e`
over all edges. -/
theorem pinnedPottsPartition_of_forall_eq {f : V → W} {q : ℕ} (v : E(G) → R)
    (x : V(G)) (c : Fin q) (hf : ∀ y ∈ V(G), f y = f x) :
    G.pinnedPottsPartition f v x c = ∏ e : E(G), (1 + v e) := by
  classical
  rw [pinnedPottsPartition_def, Finset.sum_eq_single_of_mem (fun _ ↦ c)]
  · exact G.pottsWeight_const v c
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ ↦ rfl, rfl⟩
  · intro σ hσ hne
    obtain ⟨h, hx⟩ := (Finset.mem_filter.mp hσ).2
    exact (hne (funext fun y ↦ (h (a := y) (b := x) (hf y y.property)).trans hx)).elim

/-- For a constant vertex map, the pinned sum is the product of `1 + v e` over all edges. -/
@[simp] theorem pinnedPottsPartition_const (w : W) {q : ℕ} (v : E(G) → R)
    (x : V(G)) (c : Fin q) :
    G.pinnedPottsPartition (fun _ ↦ w) v x c = ∏ e : E(G), (1 + v e) :=
  G.pinnedPottsPartition_of_forall_eq v x c (fun _ _ ↦ rfl)

/-- If all vertices form one nonempty block, the wired sum is `q` times the product of
`1 + v e` over all edges, including when there are no colours. -/
theorem wiredPottsPartition_of_forall_eq {f : V → W} (q : ℕ) (v : E(G) → R)
    (x : V(G)) (hf : ∀ y ∈ V(G), f y = f x) :
    G.wiredPottsPartition f q v = (q : R) * ∏ e : E(G), (1 + v e) := by
  cases q with
  | zero =>
    rw [wiredPottsPartition_def, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun σ _ ↦ Fin.elim0 (σ x)
  | succ q =>
    rw [G.wiredPottsPartition_eq_mul_pinnedPottsPartition f v x (0 : Fin (q + 1)),
      G.pinnedPottsPartition_of_forall_eq v x _ hf]

/-- For a constant map on a nonempty vertex set, the wired sum is `q` times the product
of `1 + v e` over all edges. -/
@[simp] theorem wiredPottsPartition_const [Nonempty V(G)] (w : W) (q : ℕ) (v : E(G) → R) :
    G.wiredPottsPartition (fun _ ↦ w) q v = (q : R) * ∏ e : E(G), (1 + v e) :=
  G.wiredPottsPartition_of_forall_eq q v (Classical.arbitrary _) (fun _ _ ↦ rfl)

end Graph
