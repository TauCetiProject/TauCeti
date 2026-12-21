/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.End
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import TauCeti.AlgebraicTopology.BranchComplex.Basic
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# The dual complex of a branch complex

For a branch complex `B : TauCeti.BranchComplex`, its *dual complex* `B.DualComplex` is the coend
of `(m, n) ↦ B(m) × Δⁿ` over `FinInj`, where `Δⁿ = StdSimplex ℝ (Fin n)`. Since `Δ⁰` is empty,
only nonempty finite sets contribute.

Every point has a representative `(c, w)` with all barycentric weights nonzero, unique up to a
bijection `Fin m ≃ Fin n` respecting restriction and weights. On the interior of a cell `c`,
identifications are given precisely by `B.stabilizer c`. The final topology for the cell maps
`mk c : Δⁿ → B.DualComplex` is compactly generated and compact when `B` has finitely many
positive-rank cells. The construction is functorial for morphisms of branch complexes.

The file also characterizes when `B.DualComplex` is empty (iff `B.cell 1` is empty, iff
`B.dualDim = ⊥`) and shows that a unique `1`-cell and no `2`-cells give a one-point dual
complex, as for a smooth connected divisor.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.4).
* T. de Fernex, J. Kollár, C. Xu, *The dual complex of singularities*, arXiv:1212.1675, Def. 8.
* P. Hacking, S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, Def. 3-8.
* M. Chan, S. Galatius, S. Payne, *Tropical curves, graph complexes, and top weight cohomology of
  ℳ_g*, J. Amer. Math. Soc. 34 (2021), 565–594, §3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits Convexity Opposite Topology

namespace TauCeti.BranchComplex

universe u

private noncomputable def dualObj (B : BranchComplex.{u}) (m : FinInjᵒᵖ) : FinInj ⥤ Type u where
  obj n := B.cell m.unop.len × ULift.{u} (StdSimplex ℝ (Fin n.len))
  map f := TypeCat.ofHom fun p ↦ (p.1, ULift.up (p.2.down.map (FinInj.toEmbedding f)))
  map_id X := by
    apply ConcreteCategory.hom_ext; rintro ⟨c, ⟨w⟩⟩
    refine Prod.ext rfl (congrArg ULift.up ?_)
    have h : (FinInj.toEmbedding (𝟙 X) : Fin X.len → Fin X.len) = id :=
      _root_.funext (FinInj.id_apply X)
    exact (congrArg (fun k ↦ w.map k) h).trans (StdSimplex.map_id w)
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext; rintro ⟨c, ⟨w⟩⟩
    refine Prod.ext rfl (congrArg ULift.up ?_)
    have h : (FinInj.toEmbedding (f ≫ g) : Fin X.len → Fin Z.len) =
        FinInj.toEmbedding g ∘ FinInj.toEmbedding f :=
      _root_.funext (FinInj.comp_apply f g)
    exact (congrArg (fun k ↦ w.map k) h).trans (StdSimplex.map_comp w _ _)

private noncomputable def dualDiagram (B : BranchComplex.{u}) : FinInjᵒᵖ ⥤ FinInj ⥤ Type u where
  obj := dualObj B
  map f :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (B.restrict (FinInj.toEmbedding f.unop) p.1, p.2)
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨_⟩⟩; rfl }
  map_id X := by
    ext _ ⟨c, ⟨w⟩⟩
    refine Prod.ext ?_ rfl
    -- The cell component of `dualDiagram` restricts along the underlying identity embedding.
    change B.restrict (FinInj.toEmbedding (𝟙 X.unop)) c = c
    rw [show FinInj.toEmbedding (𝟙 X.unop) = Function.Embedding.refl _ by ext; simp, B.restrict_id]
  map_comp f g := by
    ext _ ⟨c, ⟨w⟩⟩
    refine Prod.ext ?_ rfl
    -- The cell component restricts along the composite in `FinInj`, reversing the opposite order.
    change B.restrict (FinInj.toEmbedding (g.unop ≫ f.unop)) c =
      B.restrict (FinInj.toEmbedding g.unop) (B.restrict (FinInj.toEmbedding f.unop) c)
    rw [show FinInj.toEmbedding (g.unop ≫ f.unop) =
      (FinInj.toEmbedding g.unop).trans (FinInj.toEmbedding f.unop) by ext; simp, B.restrict_comp]

/-- The **dual complex** `𝒟(B)` of a branch complex `B`: the coend of `J ↦ B(J) × Δ^J` over
`FinInj` (only nonempty sets contribute since `Δ⁰ = ∅`). -/
noncomputable def DualComplex (B : BranchComplex.{u}) : Type u :=
  chosenCoend (dualDiagram B)

namespace DualComplex

variable {B : BranchComplex.{u}}

/-- The image of a cell `c ∈ B.cell n` and a simplex point `w ∈ Δⁿ` in `B.DualComplex`. -/
noncomputable def mk {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)) : DualComplex B :=
  chosenCoend.ι (dualDiagram B) ⟨n⟩ (c, ULift.up w)

/-- Coend relation: restricting a cell matches pushing the simplex point forward. -/
theorem mk_restrict {m n : ℕ} (f : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)) :
    mk (B.restrict f c) w = mk c (w.map f) := by
  have h := congrArg (fun k : (B.dualDiagram.obj (op ⟨n⟩)).obj ⟨m⟩ ⟶ chosenCoend (dualDiagram B) ↦
    k (c, ULift.up w))
    (chosenCoend.condition (dualDiagram B) (i := ⟨m⟩) (j := ⟨n⟩) (FinInj.homMk f))
  -- Expose `FinInj.toEmbedding (FinInj.homMk f)` from `dualDiagram` and `dualObj` for rewriting.
  change mk (B.restrict (FinInj.toEmbedding (FinInj.homMk f)) c) w =
    mk c (w.map (FinInj.toEmbedding (FinInj.homMk f))) at h
  simpa only [FinInj.toEmbedding_homMk] using h

/-- Relation for the permutation action of `Equiv.Perm (Fin n)` on rank-`n` cells. -/
theorem mk_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : B.cell n)
    (w : StdSimplex ℝ (Fin n)) :
    letI := B.permAction n
    mk (σ • c) w = mk c (w.map (σ⁻¹ : Equiv.Perm (Fin n))) := by
  let _ := B.permAction n
  rw [permAction_smul]
  exact mk_restrict (σ⁻¹).toEmbedding c w

/-- Induction principle for points of `B.DualComplex`. -/
@[elab_as_elim]
theorem ind {p : DualComplex B → Prop}
    (h : ∀ {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)), p (mk c w))
    (x : DualComplex B) : p x :=
  Quot.ind (fun q ↦ h q.2.1 q.2.2.down) x

/-- Universal property: lift a compatible family of cell maps out of `B.DualComplex`. -/
noncomputable def lift {α : Type*}
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → α)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g)) : DualComplex B → α :=
  Quot.lift (fun q ↦ f q.2.1 q.2.2.down) fun _ _ hr ↦ by
    cases hr with | mk g y => exact hf (FinInj.toEmbedding g) y.1 y.2.down

@[simp]
theorem lift_mk {α : Type*}
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → α)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g))
    {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)) : lift f hf (mk c w) = f c w := (rfl)

@[ext]
theorem hom_ext {α : Type*} {f g : DualComplex B → α}
    (h : ∀ {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)), f (mk c w) = g (mk c w)) :
    f = g :=
  _root_.funext fun x ↦ ind (fun c w ↦ h c w) x

/-- Uniqueness part of the universal property of `B.DualComplex`. -/
theorem lift_unique {α : Type*}
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → α)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g))
    (g : DualComplex B → α)
    (hg : ∀ {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)), g (mk c w) = f c w) :
    g = lift f hf :=
  hom_ext fun c w ↦ (hg c w).trans (lift_mk f hf c w).symm

/-! ### Interior-point normal form and stabilizers -/

/-- Every point of `B.DualComplex` has a positive-rank representative with all weights nonzero.
-/
theorem exists_mk_weights_ne_zero (x : DualComplex B) :
    ∃ (n : ℕ) (c : B.cell (n + 1)) (w : StdSimplex ℝ (Fin (n + 1))),
      (∀ i, w.weights i ≠ 0) ∧ x = mk c w := by
  refine ind (fun c w ↦ ?_) x
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := w.exists_strictMono_map_eq
  exact ⟨k, B.restrict ⟨f, hf.injective⟩ c, w₀, hw₀, (mk_restrict ⟨f, hf.injective⟩ c w₀).symm⟩

private abbrev InteriorPoint (B : BranchComplex.{u}) :=
  Σ n : ℕ, B.cell n × {w : StdSimplex ℝ (Fin n) // ∀ i, w.weights i ≠ 0}

private def interiorSetoid (B : BranchComplex.{u}) : Setoid (InteriorPoint B) where
  r p q := ∃ e : Fin p.1 ≃ Fin q.1,
    B.restrict e.toEmbedding q.2.1 = p.2.1 ∧ p.2.2.val.map e = q.2.2.val
  iseqv :=
    { refl := fun p ↦ ⟨Equiv.refl _, B.restrict_id p.2.1, StdSimplex.map_id p.2.2.val⟩
      symm := fun ⟨e, hc, hw⟩ ↦ ⟨e.symm, by
          rw [← hc]; exact B.restrict_equiv_symm_restrict_equiv e _, by
          rw [← hw, ← StdSimplex.map_comp, Equiv.symm_comp_self, StdSimplex.map_id]⟩
      trans := fun ⟨e₁, hc₁, hw₁⟩ ⟨e₂, hc₂, hw₂⟩ ↦ ⟨e₁.trans e₂, by
          rw [← hc₁, ← hc₂, ← B.restrict_comp]; rfl, by
          rw [← hw₂, ← hw₁, ← StdSimplex.map_comp]; rfl⟩ }

private structure InteriorSimplex {n : ℕ} (w : StdSimplex ℝ (Fin n)) where
  rankPred : ℕ
  embedding : Fin (rankPred + 1) ↪ Fin n
  weights : StdSimplex ℝ (Fin (rankPred + 1))
  weights_ne_zero : ∀ i, weights.weights i ≠ 0
  map_eq : w = weights.map embedding

private noncomputable def interiorSimplex {n : ℕ} (w : StdSimplex ℝ (Fin n)) :
    InteriorSimplex w :=
  Classical.choice (by
    obtain ⟨k, f, w₀, hf, hw₀, hmap⟩ := w.exists_strictMono_map_eq
    exact ⟨⟨k, ⟨f, hf.injective⟩, w₀, hw₀, hmap⟩⟩)

private noncomputable def stripToInterior {n : ℕ} (c : B.cell n) (w : StdSimplex ℝ (Fin n)) :
    Quotient (interiorSetoid B) :=
  let w₀ := interiorSimplex w
  Quotient.mk (interiorSetoid B)
    ⟨w₀.rankPred + 1, B.restrict w₀.embedding c, ⟨w₀.weights, w₀.weights_ne_zero⟩⟩

private lemma stripToInterior_eq_of_map_eq {m n : ℕ} (c : B.cell n) (g : Fin m ↪ Fin n)
    (w : StdSimplex ℝ (Fin m)) {k₁ k₂ : ℕ}
    {f₁ : Fin (k₁ + 1) → Fin m} (hf₁ : f₁.Injective)
    {w₁ : StdSimplex ℝ (Fin (k₁ + 1))} (hw₁ : ∀ i, w₁.weights i ≠ 0) (hm₁ : w = w₁.map f₁)
    {f₂ : Fin (k₂ + 1) → Fin n} (hf₂ : f₂.Injective)
    {w₂ : StdSimplex ℝ (Fin (k₂ + 1))} (hw₂ : ∀ j, w₂.weights j ≠ 0) (hm₂ : w.map g = w₂.map f₂) :
    (Quotient.mk (interiorSetoid B) ⟨k₁ + 1, B.restrict ⟨f₁, hf₁⟩ (B.restrict g c), ⟨w₁, hw₁⟩⟩ :
      Quotient (interiorSetoid B)) =
      Quotient.mk (interiorSetoid B) ⟨k₂ + 1, B.restrict ⟨f₂, hf₂⟩ c, ⟨w₂, hw₂⟩⟩ := by
  have hmap : w₁.map (g ∘ f₁) = w₂.map f₂ := by rw [StdSimplex.map_comp, ← hm₁, hm₂]
  have hgf₁ : (g ∘ f₁).Injective := g.injective.comp hf₁
  let e := StdSimplex.equivOfInjectiveMapEq hgf₁ hw₁ hf₂ hw₂ hmap
  have he : ∀ i, f₂ (e i) = g (f₁ i) := StdSimplex.apply_equivOfInjectiveMapEq hgf₁ hw₁ hf₂ hw₂ hmap
  refine Quotient.sound ⟨e, ?_, ?_⟩
  · rw [← B.restrict_comp, ← B.restrict_comp]
    exact congrArg (fun h ↦ B.restrict h c) (Function.Embedding.ext he)
  · apply StdSimplex.map_injective hf₂
    -- The weight relation in `interiorSetoid` uses the underlying function of `e`.
    change (w₁.map e).map f₂ = w₂.map f₂
    rw [← StdSimplex.map_comp, show f₂ ∘ e = g ∘ f₁ from _root_.funext he, hmap]

private noncomputable def toInteriorQuot : DualComplex B → Quotient (interiorSetoid B) :=
  lift (fun c w ↦ stripToInterior c w) fun g c w ↦
    let w₁ := interiorSimplex w
    let w₂ := interiorSimplex (w.map g)
    stripToInterior_eq_of_map_eq c g w w₁.embedding.injective w₁.weights_ne_zero w₁.map_eq
      w₂.embedding.injective w₂.weights_ne_zero w₂.map_eq

private lemma toInteriorQuot_mk_of_weights_ne_zero {n : ℕ} (c : B.cell n)
    (w : StdSimplex ℝ (Fin n)) (hw : ∀ i, w.weights i ≠ 0) :
    toInteriorQuot (mk c w) = Quotient.mk (interiorSetoid B) ⟨n, c, ⟨w, hw⟩⟩ := by
  let w₀ := interiorSimplex w
  have hf := w₀.embedding.injective
  have hm : w₀.weights.map w₀.embedding = w.map id := by
    rw [StdSimplex.map_id]
    exact w₀.map_eq.symm
  let e := StdSimplex.equivOfInjectiveMapEq hf w₀.weights_ne_zero Function.injective_id hw hm
  have he : ∀ i, e i = w₀.embedding i :=
    StdSimplex.apply_equivOfInjectiveMapEq hf w₀.weights_ne_zero Function.injective_id hw hm
  refine Quotient.sound ⟨e, ?_, ?_⟩
  · exact congrArg (fun k ↦ B.restrict k c) (Function.Embedding.ext he)
  · -- Unfold the weight component of `interiorSetoid` for the chosen representative.
    change w₀.weights.map e = w
    rw [show (⇑e : Fin _ → Fin n) = w₀.embedding from _root_.funext he]
    exact w₀.map_eq.symm

/-- Two interior representatives denote the same point of `B.DualComplex` iff they differ by a
bijection of index sets respecting branch restriction and barycentric weights. -/
theorem mk_eq_mk_iff_of_weights_ne_zero {m n : ℕ} (c₁ : B.cell m) (w₁ : StdSimplex ℝ (Fin m))
    (hw₁ : ∀ i, w₁.weights i ≠ 0) (c₂ : B.cell n) (w₂ : StdSimplex ℝ (Fin n))
    (hw₂ : ∀ j, w₂.weights j ≠ 0) :
    mk c₁ w₁ = mk c₂ w₂ ↔ ∃ e : Fin m ≃ Fin n, B.restrict e.toEmbedding c₂ = c₁ ∧ w₁.map e = w₂ :=
  ⟨fun h ↦ by
    have hq : (Quotient.mk (interiorSetoid B) ⟨m, c₁, ⟨w₁, hw₁⟩⟩ : Quotient (interiorSetoid B)) =
        Quotient.mk (interiorSetoid B) ⟨n, c₂, ⟨w₂, hw₂⟩⟩ := by
      rw [← toInteriorQuot_mk_of_weights_ne_zero c₁ w₁ hw₁,
        ← toInteriorQuot_mk_of_weights_ne_zero c₂ w₂ hw₂, h]
    exact Quotient.exact hq,
  fun ⟨e, hc, hw⟩ ↦ by rw [← hc, mk_restrict]; exact congrArg (mk c₂) hw⟩

/-- Two interior representatives of the same point have the same rank. -/
theorem rank_eq_of_mk_eq_mk_of_weights_ne_zero {m n : ℕ} (c₁ : B.cell m)
    (w₁ : StdSimplex ℝ (Fin m)) (hw₁ : ∀ i, w₁.weights i ≠ 0) (c₂ : B.cell n)
    (w₂ : StdSimplex ℝ (Fin n)) (hw₂ : ∀ j, w₂.weights j ≠ 0) (h : mk c₁ w₁ = mk c₂ w₂) :
    m = n := by
  obtain ⟨e, -, -⟩ := (mk_eq_mk_iff_of_weights_ne_zero c₁ w₁ hw₁ c₂ w₂ hw₂).mp h
  simpa using Fintype.card_congr e

/-- On the open interior of a cell `c`, points are identified precisely by `B.stabilizer c`. -/
theorem mk_eq_mk_iff_exists_mem_stabilizer {n : ℕ} (c : B.cell n)
    (w₁ w₂ : StdSimplex ℝ (Fin n)) (hw₁ : ∀ i, w₁.weights i ≠ 0) (hw₂ : ∀ j, w₂.weights j ≠ 0) :
    mk c w₁ = mk c w₂ ↔ ∃ σ ∈ B.stabilizer c, w₁.map σ = w₂ := by
  simp_rw [mem_stabilizer_iff]
  exact mk_eq_mk_iff_of_weights_ne_zero c w₁ hw₁ c w₂ hw₂

/-- If a cell has trivial stabilizer, then `mk c` is injective on the open interior of `Δⁿ`. -/
theorem mk_injOn_of_stabilizer_eq_bot {n : ℕ} (c : B.cell n) (hstab : B.stabilizer c = ⊥) :
    Set.InjOn (mk c) {w | ∀ i, w.weights i ≠ 0} := by
  intro w₁ hw₁ w₂ hw₂ h
  obtain ⟨σ, hσ, hw⟩ := (mk_eq_mk_iff_exists_mem_stabilizer c w₁ w₂ hw₁ hw₂).mp h
  rw [hstab, Subgroup.mem_bot] at hσ
  simpa [hσ] using hw

/-- The vertex map `B.cell 1 → B.DualComplex` is injective. -/
theorem mk_single_injective :
    Function.Injective fun c : B.cell 1 ↦ mk c (StdSimplex.single 0) := fun c₁ c₂ h ↦ by
  have hw : ∀ i : Fin 1, (StdSimplex.single (R := ℝ) (0 : Fin 1)).weights i ≠ 0 := fun i ↦ by
    rw [Subsingleton.elim i 0]; simp
  obtain ⟨σ, hσ, -⟩ := (mk_eq_mk_iff_of_weights_ne_zero c₁ _ hw c₂ _ hw).mp h
  rw [Subsingleton.elim σ 1] at hσ
  exact hσ.symm.trans (B.restrict_id c₂)

/-! ### Emptiness and zero-dimensional complexes -/

/-- `B.DualComplex` is empty iff every positive-rank cell type is empty. -/
theorem isEmpty_iff_forall : IsEmpty (DualComplex B) ↔ ∀ n, IsEmpty (B.cell (n + 1)) :=
  ⟨fun h n ↦ ⟨fun c ↦ h.false (mk c (StdSimplex.single 0))⟩,
   fun h ↦ ⟨fun x ↦ by obtain ⟨n, c, -, -, -⟩ := exists_mk_weights_ne_zero x; exact (h n).false c⟩⟩

/-- `B.DualComplex` is empty iff `B.cell 1` is empty. -/
theorem isEmpty_iff_isEmpty_cell_one : IsEmpty (DualComplex B) ↔ IsEmpty (B.cell 1) := by
  rw [isEmpty_iff_forall]
  exact ⟨fun h ↦ h 0, fun _ n ↦ B.isEmpty_cell_of_le (Nat.succ_le_succ (Nat.zero_le n))⟩

/-- `B.DualComplex` is empty iff `B.dualDim = ⊥`. -/
theorem isEmpty_iff_dualDim_eq_bot : IsEmpty (DualComplex B) ↔ B.dualDim = ⊥ :=
  isEmpty_iff_forall.trans B.dualDim_eq_bot_iff.symm

/-- `B.DualComplex` is nonempty iff `B.cell 1` is nonempty. -/
theorem nonempty_iff : Nonempty (DualComplex B) ↔ Nonempty (B.cell 1) := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_iff_isEmpty_cell_one]

/-- A branch complex with at most one `1`-cell and no `2`-cells has subsingleton dual complex. -/
theorem subsingleton_of_subsingleton_cell_one_of_isEmpty_cell_two
    [Subsingleton (B.cell 1)] [IsEmpty (B.cell 2)] : Subsingleton (DualComplex B) :=
  ⟨fun x y ↦ by
    obtain ⟨m, c₁, w₁, -, rfl⟩ := exists_mk_weights_ne_zero x
    obtain ⟨n, c₂, w₂, -, rfl⟩ := exists_mk_weights_ne_zero y
    cases m with
    | zero => cases n with
      | zero =>
        rw [Subsingleton.elim c₁ c₂, Subsingleton.elim (α := StdSimplex ℝ (Fin 1)) w₁ w₂]
      | succ n => exact (B.isEmpty_cell_of_le (by omega : 2 ≤ n + 2)).elim c₂
    | succ m => exact (B.isEmpty_cell_of_le (by omega : 2 ≤ m + 2)).elim c₁⟩

/-- A branch complex with a unique `1`-cell and no `2`-cells has a unique point in its dual
complex (the dual complex of a smooth connected divisor). -/
@[instance_reducible]
noncomputable def uniqueOfUniqueCellOneOfIsEmptyCellTwo
    [Unique (B.cell 1)] [IsEmpty (B.cell 2)] : Unique (DualComplex B) where
  default := mk (default : B.cell 1) (StdSimplex.single 0)
  uniq x :=
    have := subsingleton_of_subsingleton_cell_one_of_isEmpty_cell_two (B := B)
    Subsingleton.elim x _

/-! ### Quotient topology and compactness -/

/-- The final (quotient) topology on `B.DualComplex` for the cell maps `mk c`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (DualComplex B) :=
  ⨆ (n : ℕ) (c : B.cell n), TopologicalSpace.coinduced (mk c) inferInstance

/-- A set in `B.DualComplex` is open iff its preimage in every closed simplex is open. -/
theorem isOpen_iff {s : Set (DualComplex B)} :
    IsOpen s ↔ ∀ {n : ℕ} (c : B.cell n), IsOpen (mk c ⁻¹' s) := by
  change IsOpen[⨆ (n : ℕ) (c : B.cell n), TopologicalSpace.coinduced (mk c) inferInstance] s ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A set in `B.DualComplex` is closed iff its preimage in every closed simplex is closed. -/
theorem isClosed_iff {s : Set (DualComplex B)} :
    IsClosed s ↔ ∀ {n : ℕ} (c : B.cell n), IsClosed (mk c ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

/-- Every cell map `mk c : Δⁿ → B.DualComplex` is continuous. -/
@[fun_prop]
theorem continuous_mk {n : ℕ} (c : B.cell n) : Continuous (mk c) :=
  continuous_iff_coinduced_le.mpr <|
    le_iSup₂ (f := fun (n : ℕ) (c : B.cell n) ↦
      TopologicalSpace.coinduced (mk c) inferInstance) n c

/-- A map out of `B.DualComplex` is continuous iff its restriction to every cell is continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : DualComplex B → Y} :
    Continuous f ↔ ∀ {n : ℕ} (c : B.cell n), Continuous (f ∘ mk c) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ ↦ by
    rw [continuous_iSup_dom]; exact forall_congr' fun _ ↦ continuous_coinduced_dom

/-- The disjoint union of all closed simplices projects onto `B.DualComplex` as a quotient map. -/
theorem isQuotientMap_sigma_mk :
    IsQuotientMap (fun q : Σ p : (Σ n : ULift.{u} ℕ, B.cell n.down),
        ULift.{u} (StdSimplex ℝ (Fin p.1.down)) ↦ mk q.1.2 q.2.down) := by
  refine ⟨⟨?_⟩, fun x ↦ ?_⟩
  · refine eq_of_le_of_ge ?_ ?_
    · refine iSup₂_le fun n c ↦ ?_
      let p₀ : Σ k : ULift.{u} ℕ, B.cell k.down := ⟨ULift.up n, c⟩
      let ι : StdSimplex ℝ (Fin n) →
          Σ p : (Σ k : ULift.{u} ℕ, B.cell k.down), ULift.{u} (StdSimplex ℝ (Fin p.1.down)) :=
        fun w ↦ ⟨p₀, ULift.up w⟩
      have hι : Continuous ι := continuous_sigmaMk.comp continuous_uliftUp
      exact fun s hs ↦ isOpen_coinduced.mpr (isOpen_coinduced.mp hs |>.preimage hι)
    · rw [← continuous_iff_coinduced_le]
      exact continuous_sigma fun p ↦ (continuous_mk p.2).comp continuous_uliftDown
  · obtain ⟨n, c, w, -, rfl⟩ := exists_mk_weights_ne_zero x
    exact ⟨⟨⟨ULift.up (n + 1), c⟩, ULift.up w⟩, rfl⟩

/-- `B.DualComplex` is compactly generated. -/
instance instCompactlyGeneratedSpace : CompactlyGeneratedSpace (DualComplex B) := by
  have : ∀ p : Σ n : ULift.{u} ℕ, B.cell n.down,
      CompactlyGeneratedSpace (ULift.{u} (StdSimplex ℝ (Fin p.1.down))) := fun p ↦
    have : CompactSpace (ULift.{u} (StdSimplex ℝ (Fin p.1.down))) :=
      Homeomorph.ulift.symm.compactSpace
    inferInstance
  have h := isQuotientMap_sigma_mk (B := B)
  exact compactlyGeneratedSpace_of_coinduced h.continuous h.eq_coinduced

/-- Continuity criterion for `DualComplex.lift`. -/
theorem continuous_lift {Y : Type*} [TopologicalSpace Y]
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → Y)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g))
    (hc : ∀ {n : ℕ} (c : B.cell n), Continuous (f c)) : Continuous (lift f hf) :=
  continuous_iff.mpr fun c ↦ by simpa only [Function.comp_def, lift_mk] using hc c

/-- Continuous map out of `B.DualComplex` built from compatible continuous cell maps. -/
noncomputable def liftContinuous {Y : Type*} [TopologicalSpace Y]
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → Y)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g))
    (hc : ∀ {n : ℕ} (c : B.cell n), Continuous (f c)) : C(DualComplex B, Y) :=
  ⟨lift f hf, continuous_lift f hf hc⟩

@[simp]
theorem liftContinuous_apply {Y : Type*} [TopologicalSpace Y]
    (f : ∀ {n : ℕ}, B.cell n → StdSimplex ℝ (Fin n) → Y)
    (hf : ∀ {m n : ℕ} (g : Fin m ↪ Fin n) (c : B.cell n) (w : StdSimplex ℝ (Fin m)),
      f (B.restrict g c) w = f c (w.map g))
    (hc : ∀ {n : ℕ} (c : B.cell n), Continuous (f c)) (x : DualComplex B) :
    liftContinuous f hf hc x = lift f hf x := (rfl)

/-- If `B` has finitely many positive-rank cells, then `B.DualComplex` is compact. -/
instance instCompactSpace [Finite (Σ n : ℕ, B.cell (n + 1))] : CompactSpace (DualComplex B) := by
  let g : (Σ p : Σ n : ℕ, B.cell (n + 1), StdSimplex ℝ (Fin (p.1 + 1))) → DualComplex B :=
    fun q ↦ mk q.1.2 q.2
  have hg_cont : Continuous g := continuous_sigma fun p ↦ continuous_mk p.2
  have hg_surj : Function.Surjective g := fun x ↦ by
    obtain ⟨n, c, w, -, rfl⟩ := exists_mk_weights_ne_zero x
    exact ⟨⟨⟨n, c⟩, w⟩, rfl⟩
  exact ⟨by simpa [Set.range_eq_univ.mpr hg_surj] using isCompact_range hg_cont⟩

/-! ### Functoriality -/

/-- A morphism of branch complexes induces a map between their dual complexes. -/
noncomputable def map {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) :
    DualComplex B₁ → DualComplex B₂ :=
  lift (fun c w ↦ mk (φ.app (op ⟨_⟩) c) w) fun g c w ↦ by
    rw [naturality_restrict, mk_restrict]

@[simp]
theorem map_mk {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) {n : ℕ} (c : B₁.cell n)
    (w : StdSimplex ℝ (Fin n)) : map φ (mk c w) = mk (φ.app (op ⟨n⟩) c) w := (rfl)

@[simp]
theorem map_id (B : BranchComplex.{u}) : map (𝟙 B) = id := hom_ext fun c w ↦ by simp

@[simp]
theorem map_comp {B₁ B₂ B₃ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) :
    map (φ ≫ ψ) = map ψ ∘ map φ := hom_ext fun c w ↦ by simp

/-- The map induced by a morphism of branch complexes is continuous. -/
@[fun_prop]
theorem continuous_map {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) : Continuous (map φ) :=
  continuous_lift (fun c w ↦ mk (φ.app (op ⟨_⟩) c) w)
    (fun g c w ↦ by rw [naturality_restrict, mk_restrict])
    fun c ↦ continuous_mk (φ.app (op ⟨_⟩) c)

/-- The continuous map induced by a morphism of branch complexes. -/
noncomputable def mapContinuous {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) :
    C(DualComplex B₁, DualComplex B₂) := ⟨map φ, continuous_map φ⟩

@[simp]
theorem mapContinuous_apply {B₁ B₂ : BranchComplex.{u}} (φ : B₁ ⟶ B₂) (x : DualComplex B₁) :
    mapContinuous φ x = map φ x := (rfl)

/-- An isomorphism of branch complexes induces a homeomorphism of their dual complexes. -/
noncomputable def mapHomeomorph {B₁ B₂ : BranchComplex.{u}} (e : B₁ ≅ B₂) :
    DualComplex B₁ ≃ₜ DualComplex B₂ where
  toFun := map e.hom
  invFun := map e.inv
  left_inv x := by simpa [e.hom_inv_id] using (congrFun (map_comp e.hom e.inv) x).symm
  right_inv x := by simpa [e.inv_hom_id] using (congrFun (map_comp e.inv e.hom) x).symm
  continuous_toFun := continuous_map e.hom
  continuous_invFun := continuous_map e.inv

@[simp]
theorem mapHomeomorph_apply {B₁ B₂ : BranchComplex.{u}} (e : B₁ ≅ B₂) (x : DualComplex B₁) :
    mapHomeomorph e x = map e.hom x := (rfl)

@[simp]
theorem mapHomeomorph_symm {B₁ B₂ : BranchComplex.{u}} (e : B₁ ≅ B₂) :
    (mapHomeomorph e).symm = mapHomeomorph e.symm := (rfl)

end DualComplex

end TauCeti.BranchComplex
