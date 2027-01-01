/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Product

/-!
# Simplicial prisms on joins

Filter the product of a join and a standard simplex by the maximum time on the left
of the join. The piece at time `i` is the join of the left factor over the initial
segment and the right factor over the final segment. The two time segments meet at `i`.

Relative to `(A ⋆ Y) × Δ[m] ∪ (X ⋆ Y) × ∂Δ[m]`, each piece with `j > 0` meets
the preceding stage in the pushout-join of `A × Δ[i] ∪ X × ∂Δ[i]` with `Y × Λ[j, 0]`.
For the last piece the intersection is `(A × Δ[m] ∪ X × ∂Δ[m]) ⋆ (Y × Δ[0])`.

* `stage_succ` adjoins the image of the next piece.
* `preimage_stage_piece` identifies its attaching subcomplex as a pushout-join with
  `Y × Λ[j, 0]` when `j > 0`.
* `preimage_stage_piece_last` computes the attaching subcomplex for `j = 0`.
* `inr_piece_last` and `map_last_piece_last` identify the restrictions at the last corner.
* `corner` is the inclusion of the corner `({i} ⋆ K) × {j}` in the relative boundary of
  `(Δ[n] ⋆ K) × Δ[m]`. It factors through `(∂Δ[n] ⋆ K) × Δ[m]` for positive `n`
  (`corner_succ_left`), and through `(Δ[n] ⋆ K) × ∂Δ[m]` for positive `m` (`corner_succ_right`).
* `map_cornerVertex_piece` identifies the corners at the last time in the last piece.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite

namespace SSet.join.prism

variable {X Y Z : SSet.{u}} {m d i j : ℕ}

private noncomputable def clock (i j : ℕ) :
    join Δ[i] Δ[j] ⟶ (Δ[i + j] : SSet.{u}) :=
  (stdSimplexIso i j).hom ≫ stdSimplex.map (SimplexCategory.σ ⟨i, by omega⟩)

private lemma inl_clock (i j : ℕ) :
    inl _ _ ≫ clock.{u} i j =
      stdSimplex.map (SimplexCategory.subinterval (n := i + j) 0 i (by omega)) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun k ↦ ?_)
  rw [clock, ← Category.assoc, stdSimplex.yonedaEquiv_comp_apply,
    stdSimplex.yonedaEquiv_map_apply, yonedaEquiv_inl_comp_stdSimplexIso_hom,
    stdSimplex.yonedaEquiv_map_apply]
  refine (SimplexCategory.σ_apply ⟨i, by omega⟩ _).trans ?_
  rw [Fin.predAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using k.is_le)]
  rw [Fin.ext_iff, SimplexCategory.val_subinterval_toOrderHom_apply]
  simp

private lemma inr_clock (i j : ℕ) :
    inr _ _ ≫ clock.{u} i j =
      stdSimplex.map (SimplexCategory.subinterval (n := i + j) i j le_rfl) := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun k ↦ ?_)
  rw [clock, ← Category.assoc, stdSimplex.yonedaEquiv_comp_apply,
    stdSimplex.yonedaEquiv_map_apply, yonedaEquiv_inr_comp_stdSimplexIso_hom,
    stdSimplex.yonedaEquiv_map_apply]
  refine (SimplexCategory.σ_apply ⟨i, by omega⟩ _).trans ?_
  rw [Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
  apply Fin.ext
  -- The right inclusion shifts a vertex by i + 1, and the degeneracy subtracts one.
  change i + 1 + k.val - 1 = k.val + i
  omega

/-- At time `i` of the prism on `X ⋆ Y`, the left side ranges over the first `i + 1`
times and the right side over the last `j + 1`. -/
noncomputable def piece (X Y : SSet.{u}) (i j : ℕ) :
    join (X ⊗ Δ[i]) (Y ⊗ Δ[j]) ⟶ join X Y ⊗ Δ[i + j] :=
  lift (map (fst _ _) (fst _ _)) (map (snd _ _) (snd _ _) ≫ clock i j)

variable (X Y i j)

@[reassoc (attr := simp)]
lemma piece_fst :
    piece X Y i j ≫ fst _ _ = map (fst _ _) (fst _ _) := by
  simp [piece]

@[reassoc (attr := simp)]
lemma inl_piece_snd :
    inl _ _ ≫ piece X Y i j ≫ snd _ _ =
      snd _ _ ≫ stdSimplex.map (SimplexCategory.subinterval (n := i + j) 0 i (by omega)) := by
  simp [piece, inl_clock]

@[reassoc (attr := simp)]
lemma inr_piece_snd :
    inr _ _ ≫ piece X Y i j ≫ snd _ _ =
      snd _ _ ≫ stdSimplex.map (SimplexCategory.subinterval (n := i + j) i j le_rfl) := by
  simp [piece, inr_clock]

variable {X Y}

private noncomputable def addTimes (e : JoinData Z X Y) (f : Z ⟶ Δ[i + j]) :
    JoinData Z (X ⊗ Δ[i]) (Y ⊗ Δ[j]) :=
  ⟨e.p, lift e.left ((joinFiber e.p 0).ι ≫ f ≫
      stdSimplex.map (SimplexCategory.subintervalRetraction (i + j) 0 i)),
    lift e.right ((joinFiber e.p 1).ι ≫ f ≫
      stdSimplex.map (SimplexCategory.subintervalRetraction (i + j) i j))⟩

private noncomputable def pieceData (f : Z ⟶ join X Y ⊗ Δ[i + j]) :
    JoinData Z (X ⊗ Δ[i]) (Y ⊗ Δ[j]) :=
  addTimes i j (homEquiv (f ≫ fst _ _)) (f ≫ snd _ _)

private lemma pieceData_piece (d : JoinData Z (X ⊗ Δ[i]) (Y ⊗ Δ[j])) :
    pieceData i j (homEquiv.symm d ≫ piece X Y i j) = d := by
  have hl := joinFiber_zero_ι_comp_homEquiv_symm d
  have hr := joinFiber_one_ι_comp_homEquiv_symm d
  rcases d with ⟨p, l, r⟩
  rw [pieceData, Category.assoc, piece_fst, homEquiv_comp_map, Equiv.apply_symm_apply,
    JoinData.postcomp_mk, addTimes]
  dsimp only at hl hr
  simp [reassoc_of% hl, reassoc_of% hr, ← Functor.map_comp,
    SimplexCategory.subinterval_comp_subintervalRetraction]

instance mono_piece : Mono (piece X Y i j) where
  right_cancellation {T} f g h := by
    obtain ⟨a, rfl⟩ := homEquiv.symm.surjective f
    obtain ⟨b, rfl⟩ := homEquiv.symm.surjective g
    have e := congrArg (pieceData i j) h
    rw [pieceData_piece, pieceData_piece] at e
    rw [e]

open Subcomplex
variable {i j}

/-- The subcomplex of simplices whose left vertices all occur before time `i`. -/
def before (X Y : SSet.{u}) (m i : ℕ) : (join X Y ⊗ Δ[m]).Subcomplex where
  obj n := { x | ∀ k, ((π X Y).app n x.1).down.toOrderHom k = 0 → (x.2.down.toOrderHom k).val < i }
  map {n n'} f x hx k hk := by
    -- Product restriction acts componentwise and simplex restriction precomposes with f.
    change (((Δ[m] : SSet).map f x.2).down.toOrderHom k).val < i
    apply hx (f.unop.toOrderHom k)
    change (((π X Y).app _ ((join X Y).map f x.1)).down.toOrderHom k) = 0 at hk
    rw [NatTrans.naturality_apply] at hk
    exact hk

@[simp]
lemma mem_before_iff (x : (join X Y ⊗ Δ[m]) _⦋d⦌) :
    x ∈ (before X Y m i).obj _ ↔ ∀ k, ((π X Y).app _ x.1) k = 0 → (x.2 k).val < i :=
  Iff.rfl

/-- Adjoin to `(A ⋆ Y) × Δ[m] ∪ (X ⋆ Y) × ∂Δ[m]` every simplex whose left vertices
have time strictly below `i`. Stage zero is the relative boundary, stage `m + 1`
is the whole prism. -/
def stage (A : X.Subcomplex) (Y : SSet.{u}) (m i : ℕ) :
    (join X Y ⊗ Δ[m]).Subcomplex :=
  unionProd (range (map A.ι (𝟙 Y))) ∂Δ[m] ⊔ before X Y m i

@[simp]
lemma mem_stage_iff (A : X.Subcomplex) (x : (join X Y ⊗ Δ[m]) _⦋d⦌) :
    x ∈ (stage A Y m i).obj _ ↔
      x ∈ (unionProd (range (map A.ι (𝟙 Y))) ∂Δ[m]).obj _ ∨ x ∈ (before X Y m i).obj _ :=
  Iff.rfl

/-- Increasing the time bound enlarges the subcomplex of early simplices. -/
lemma before_mono (X Y : SSet.{u}) (m : ℕ) : Monotone (before X Y m) := by
  intro i j hij
  rintro ⟨⟨d⟩⟩ x hx
  rw [mem_before_iff] at hx ⊢
  exact fun k hk ↦ (hx k hk).trans_le hij

/-- The stages form an increasing filtration of the prism. -/
lemma stage_mono (A : X.Subcomplex) (Y : SSet.{u}) (m : ℕ) : Monotone (stage A Y m) :=
  fun _ _ hij ↦ sup_le_sup_left (before_mono X Y m hij) _

@[simp]
lemma stage_last (A : X.Subcomplex) (Y : SSet.{u}) (m : ℕ) : stage A Y m (m + 1) = ⊤ := by
  refine top_unique ?_
  rintro ⟨⟨d⟩⟩ x -
  exact Or.inr fun k _ ↦ (x.2 k).isLt

lemma stage_zero (A : X.Subcomplex) (Y : SSet.{u}) (m : ℕ) :
    stage A Y m 0 = unionProd (range (map A.ι (𝟙 Y))) ∂Δ[m] := by
  apply sup_eq_left.mpr
  rintro ⟨⟨d⟩⟩ x hx
  rw [mem_before_iff, π_app] at hx
  apply (mem_unionProd_iff _ _ _).2
  right
  apply (mem_range_map_ι_id_iff _ _).2
  rintro ⟨⟨r⟩⟩ y hy
  exact False.elim (Nat.not_lt_zero _
    (hx (y 0) (yonedaEquiv_apply_of_mem_joinFiber hy 0)))

/-- The relative boundary is contained in every stage of the prism filtration. -/
lemma le_stage (A : X.Subcomplex) (Y : SSet.{u}) (m i : ℕ) :
    unionProd (range (map A.ι (𝟙 Y))) ∂Δ[m] ≤ stage A Y m i :=
  (stage_zero A Y m).ge.trans (stage_mono A Y m (Nat.zero_le i))

variable (x : (join (X ⊗ Δ[i]) (Y ⊗ Δ[j])) _⦋d⦌)

private lemma coord {r : ℕ} {e : Fin 2} (a : (Δ[d] : SSet.{u}) _⦋r⦌)
    (ha : a ∈ (joinFiber (objEquiv x).p e).obj _) (k : Fin (r + 1))
    (time : (joinFiber (objEquiv x).p e).toSSet ⟶ Δ[i + j])
    (he : (joinFiber (objEquiv x).p e).ι ≫ homEquiv.symm (objEquiv x) ≫
      piece X Y i j ≫ snd _ _ = time) :
    (((piece X Y i j).app _ x).2 (a k)).val = (time.app _ ⟨a, ha⟩ k).val := by
  rw [homEquiv_symm_objEquiv] at he
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app he _) ⟨a, ha⟩
  have hv := congrArg (fun s : (Δ[i + j] : SSet) _⦋r⦌ ↦ (s k).val) h
  dsimp only at hv
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
    yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
  exact hv

private lemma coord_left {r : ℕ} (a : (Δ[d] : SSet.{u}) _⦋r⦌)
    (ha : a ∈ (joinFiber (objEquiv x).p 0).obj _) (k : Fin (r + 1)) :
    (((piece X Y i j).app _ x).2 (a k)).val =
      ((((objEquiv x).left.app _ ⟨a, ha⟩).2 k).val) := by
  exact coord x a ha k ((objEquiv x).left ≫ snd _ _ ≫
    stdSimplex.map (SimplexCategory.subinterval 0 i (by omega))) (by simp)

private lemma coord_right {r : ℕ} (a : (Δ[d] : SSet.{u}) _⦋r⦌)
    (ha : a ∈ (joinFiber (objEquiv x).p 1).obj _) (k : Fin (r + 1)) :
    (((piece X Y i j).app _ x).2 (a k)).val =
      i + ((((objEquiv x).right.app _ ⟨a, ha⟩).2 k).val) := by
  conv_rhs => rw [Nat.add_comm]
  exact coord x a ha k ((objEquiv x).right ≫ snd _ _ ≫
    stdSimplex.map (SimplexCategory.subinterval i j le_rfl)) (by simp)

private lemma mem_before_piece_iff (r : ℕ) :
    (piece X Y i j).app _ x ∈ (before X Y (i + j) r).obj _ ↔
      ∀ k, yonedaEquiv (objEquiv x).p k = 0 → (((piece X Y i j).app _ x).2 k).val < r := by
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((piece_fst_assoc X Y i j (π X Y)).trans (map_π _ _)) _) x
  rw [mem_before_iff]
  -- The first projection of a simplex is the component of fst.
  change (π X Y).app _ ((piece X Y i j).app _ x).1 = (π _ _).app _ x at he
  rw [he, π_app]

private lemma left_le (k : Fin (d + 1)) (h : yonedaEquiv (objEquiv x).p k = 0) :
    (((piece X Y i j).app _ x).2 k).val ≤ i := by
  have e := coord_left x _ ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 h) 0
  exact e.le.trans (Fin.is_le _)

private lemma right_le (k : Fin (d + 1)) (h : yonedaEquiv (objEquiv x).p k = 1) :
    i ≤ (((piece X Y i j).app _ x).2 k).val := by
  have e := coord_right x _ ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 h) 0
  exact (Nat.le_add_right _ _).trans e.symm.le

private lemma restrict_time {start len : ℕ} (p : Δ[d] ⟶ (Δ[1] : SSet.{u})) (c : Fin 2)
    (t : (Δ[m] : SSet.{u}) _⦋d⦌) (h : start + len ≤ m)
    (ht : ∀ k, yonedaEquiv p k = c → start ≤ (t k).val ∧ (t k).val ≤ start + len) :
    (joinFiber p c).ι ≫ yonedaEquiv.symm t ≫
      stdSimplex.map (SimplexCategory.subintervalRetraction m start len) ≫
        stdSimplex.map (SimplexCategory.subinterval start len h) =
      (joinFiber p c).ι ≫ yonedaEquiv.symm t := by
  apply stdSimplex.hom_ext
  rintro ⟨y, hy⟩
  refine stdSimplex.ext _ _ fun k ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  have hk : start ≤ ((yonedaEquiv.symm t).app _ y k).val ∧
      ((yonedaEquiv.symm t).app _ y k).val ≤ start + len := by
    rw [stdSimplex.hom_app_apply, Equiv.apply_symm_apply]
    exact ht _ (yonedaEquiv_apply_of_mem_joinFiber hy k)
  exact SimplexCategory.subinterval_subintervalRetraction_apply h _ hk.1 hk.2

private lemma mem_range_piece (s : (join X Y) _⦋d⦌) (t : (Δ[i + j] : SSet.{u}) _⦋d⦌)
    (hl : ∀ k, yonedaEquiv (objEquiv s).p k = 0 → (t k).val ≤ i)
    (hr : ∀ k, yonedaEquiv (objEquiv s).p k = 1 → i ≤ (t k).val) :
    (s, t) ∈ (range (piece X Y i j)).obj _ := by
  let b := yonedaEquiv.symm t
  let w := addTimes i j (objEquiv s) b
  have he : homEquiv.symm w ≫ piece X Y i j = lift (yonedaEquiv.symm s) b := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, piece_fst, lift_fst, ← homEquiv_symm_objEquiv]
      apply homEquiv.injective
      rw [homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp [w, addTimes]
    · rw [lift_snd]
      apply hom_ext_joinFiber_stdSimplex w.p
      intro c
      rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
      · rw [← Category.assoc, ← Category.assoc, joinFiber_zero_ι_comp_homEquiv_symm,
          Category.assoc, Category.assoc, inl_piece_snd]
        simp only [w, addTimes, lift_snd_assoc, Category.assoc]
        exact restrict_time (objEquiv s).p 0 t (by omega : 0 + i ≤ i + j)
          (fun k hk ↦ ⟨Nat.zero_le _, by simpa using hl k hk⟩)
      · rw [← Category.assoc, ← Category.assoc, joinFiber_one_ι_comp_homEquiv_symm,
          Category.assoc, Category.assoc, inr_piece_snd]
        simp only [w, addTimes, lift_snd_assoc, Category.assoc]
        exact restrict_time (objEquiv s).p 1 t (le_rfl : i + j ≤ i + j)
          (fun k hk ↦ ⟨hr k hk, (t k).is_le⟩)
  refine ⟨yonedaEquiv (homEquiv.symm w), ?_⟩
  rw [← yonedaEquiv_comp, he]
  exact Prod.ext (yonedaEquiv.apply_symm_apply s) (yonedaEquiv.apply_symm_apply t)

/-- Add one prism piece to move to the next stage. -/
lemma stage_succ (A : X.Subcomplex) (Y : SSet.{u}) (i j : ℕ) :
    stage A Y (i + j) (i + 1) = stage A Y (i + j) i ⊔ range (piece X Y i j) := by
  apply le_antisymm
  · rintro ⟨⟨d⟩⟩ ⟨s, t⟩ (h | h)
    · exact Or.inl (Or.inl h)
    rw [mem_before_iff, π_app] at h
    by_cases h' : ∀ k, ((π X Y).app _ s) k = 0 → (t k).val < i
    · exact Or.inl (Or.inr h')
    rw [π_app] at h'
    push Not at h'
    obtain ⟨k, hk, hkt⟩ := h'
    refine Or.inr (mem_range_piece s t (fun k hk ↦ Nat.le_of_lt_succ (h k hk)) ?_)
    intro r hr
    have hkr : k ≤ r := le_of_not_gt fun hrk ↦ by
      have hh := stdSimplex.monotone_apply (yonedaEquiv (objEquiv s).p) hrk.le
      dsimp only at hh
      rw [hr, hk] at hh
      exact (by decide : ¬ (1 : Fin 2) ≤ 0) hh
    exact hkt.trans (stdSimplex.monotone_apply t hkr)
  · apply sup_le
    · rintro ⟨⟨d⟩⟩ x (h | h)
      · exact Or.inl h
      · exact Or.inr (fun k hk ↦ Nat.lt_succ_of_lt (h k hk))
    · rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
      exact Or.inr ((mem_before_piece_iff x _).2 (fun k hk ↦ Nat.lt_succ_of_le (left_le x k hk)))

private lemma first_piece (A : X.Subcomplex) :
    ((piece X Y i j).app _ x).1 ∈ (range (map A.ι (𝟙 Y))).obj _ ↔
      ∀ (k : SimplexCategoryᵒᵖ) (a : (Δ[d] : SSet.{u}).obj k)
        (ha : a ∈ (joinFiber (objEquiv x).p 0).obj k),
          ((objEquiv x).left.app _ ⟨a, ha⟩).1 ∈ A.obj k := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (piece_fst X Y i j) _) x
  -- The product fst acts by taking the first component.
  change ((piece X Y i j).app _ x).1 = (map (fst X Δ[i]) (fst Y Δ[j])).app _ x at he
  rw [he, mem_range_map_ι_id_iff, objEquiv_map_app]
  generalize objEquiv x = e
  cases e
  rw [JoinData.postcomp_mk]
  -- Postcomposition with fst projects the left component pointwise.
  rfl

private lemma no_left (A : X.Subcomplex)
    (hx : x ∉ (range (map (unionProd A ∂Δ[i]).ι (𝟙 (Y ⊗ Δ[j])))).obj _) :
    ((piece X Y i j).app _ x).1 ∉ (range (map A.ι (𝟙 Y))).obj _ ∧
    (piece X Y i j).app _ x ∉ (before X Y (i + j) i).obj _ ∧
    ∀ k : Fin (i + j + 1), k.val ≤ i → k ∈ Set.range ((piece X Y i j).app _ x).2 := by
  rw [mem_range_map_ι_id_iff] at hx
  push Not at hx
  obtain ⟨⟨⟨r⟩⟩, a, ha, h⟩ := hx
  rw [mem_unionProd_iff, not_or] at h
  have hs := h.1
  rw [mem_boundary_iff_notMem_range] at hs
  push Not at hs
  refine ⟨fun he ↦ h.2 ((first_piece x A).1 he _ _ _), ?_, ?_⟩
  · intro he
    obtain ⟨k, hk⟩ := hs (Fin.last i)
    have hlt := (mem_before_piece_iff _ _).1 he _ (yonedaEquiv_apply_of_mem_joinFiber ha k)
    rw [coord_left x a ha, hk] at hlt
    exact lt_irrefl _ hlt
  · intro k hk
    obtain ⟨t, ht⟩ := hs ⟨k.val, by omega⟩
    exact ⟨a t, Fin.ext ((coord_left x a ha t).trans (congrArg Fin.val ht))⟩

private lemma no_right
    (hx : x ∉ (range (map (𝟙 (X ⊗ Δ[i])) ((⊤ : Y.Subcomplex).prod Λ[j, 0]).ι)).obj _) :
    ∀ k : Fin (i + j + 1), i < k.val → k ∈ Set.range ((piece X Y i j).app _ x).2 := by
  rw [mem_range_map_id_ι_iff] at hx
  push Not at hx
  obtain ⟨⟨⟨r⟩⟩, a, ha, h⟩ := hx
  rw [Subcomplex.prod_obj, Set.mem_prod, Subfunctor.top_obj, and_iff_right (Set.mem_univ _),
    mem_horn_iff_notMem_range] at h
  push Not at h
  intro k hk
  obtain ⟨t, ht⟩ := h ⟨k.val - i, by omega⟩ (by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega)
  refine ⟨a t, Fin.ext ?_⟩
  rw [coord_right x a ha, ht]
  exact Nat.add_sub_of_le hk.le

private lemma mem_right_early (hj : 0 < j)
    (hx : x ∈ (range (map (𝟙 (X ⊗ Δ[i])) ((⊤ : Y.Subcomplex).prod Λ[j, 0]).ι)).obj _) :
    ((piece X Y i j).app _ x).2 ∈ ∂Δ[i + j].obj _ := by
  let t := ((piece X Y i j).app _ x).2
  let p := yonedaEquiv (objEquiv x).p
  rw [mem_boundary_iff_notMem_range]
  by_contra hs
  push Not at hs
  obtain ⟨k, hk⟩ := hs ⟨i + 1, by omega⟩
  have hk' : p k = 1 := Fin.eq_one_of_ne_zero _ fun he ↦ by
    have h := left_le x k he
    -- Name the second projection so the chosen preimage can be substituted.
    change (t k).val ≤ i at h
    rw [hk] at h
    exact Nat.not_succ_le_self i h
  let a : (Δ[d] : SSet.{u}) _⦋d⦌ := stdSimplex.objEquiv.symm (SimplexCategory.maxRetraction k)
  have ha := maxRetraction_mem_joinFiber_last (objEquiv x).p k hk'
  have hy := (mem_range_map_id_ι_iff _ _).1 hx _ a ha
  rw [Subcomplex.prod_obj, Set.mem_prod, mem_horn_iff_notMem_range] at hy
  obtain ⟨v, hv, h⟩ := hy.2
  apply h
  obtain ⟨r, hr⟩ := hs ⟨i + v.val, by omega⟩
  refine ⟨r, Fin.ext ?_⟩
  have he := coord_right x a ha r
  have har : a r = max k r := by
    unfold a
    rw [stdSimplex.objEquiv_symm_apply, SimplexCategory.maxRetraction_apply, max_comm]
  rw [har] at he
  have e : t (max k r) = t r := by
    rw [(stdSimplex.monotone_apply t).map_max, hk, hr]
    exact max_eq_right (by
      have := Fin.pos_of_ne_zero hv
      exact Nat.add_le_add_left this i)
  rw [e, hr] at he
  exact Nat.add_left_cancel he.symm

private lemma mem_left_of_retraction {r : ℕ} (a : (Δ[d] : SSet.{u}) _⦋r⦌)
    (ha : a ∈ (joinFiber (objEquiv x).p 0).obj _)
    (b : (Δ[d] : SSet.{u}) _⦋d⦌) (hb : b ∈ (joinFiber (objEquiv x).p 0).obj _)
    (A : X.Subcomplex) (hy : ((objEquiv x).left.app _ ⟨b, hb⟩).1 ∈ A.obj _)
    (h : ∀ u, b (a u) = a u) : ((objEquiv x).left.app _ ⟨a, ha⟩).1 ∈ A.obj _ := by
  have e : (joinFiber (objEquiv x).p 0).toSSet.map (stdSimplex.objEquiv a).op ⟨b, hb⟩ =
      ⟨a, ha⟩ := by
    apply Subtype.ext
    exact stdSimplex.ext _ _ h
  rw [← e, NatTrans.naturality_apply]
  exact A.map (stdSimplex.objEquiv a).op hy

private lemma mem_left_early (A : X.Subcomplex)
    (hx : x ∈ (range (map (unionProd A ∂Δ[i]).ι (𝟙 (Y ⊗ Δ[j])))).obj _) :
    (piece X Y i j).app _ x ∈ (stage A Y (i + j) i).obj _ := by
  by_contra hn
  rw [mem_stage_iff, not_or, mem_unionProd_iff, not_or, first_piece, mem_before_piece_iff] at hn
  obtain ⟨⟨hs, he⟩, hb⟩ := hn
  push Not at he hb
  obtain ⟨⟨⟨r⟩⟩, a, ha, he⟩ := he
  obtain ⟨k, hk, hkt⟩ := hb
  let t := ((piece X Y i j).app _ x).2
  let p := yonedaEquiv (objEquiv x).p
  let l := max k (a (Fin.last r))
  have hl : p l = 0 := by
    unfold l
    rcases max_choice k (a (Fin.last r)) with e | e
    · rw [e]; exact hk
    · rw [e]; exact yonedaEquiv_apply_of_mem_joinFiber ha _
  let b : (Δ[d] : SSet.{u}) _⦋d⦌ := stdSimplex.objEquiv.symm (SimplexCategory.minRetraction l)
  have hbval (u : Fin (d + 1)) : b u = min u l := by
    unfold b
    rw [stdSimplex.objEquiv_symm_apply, SimplexCategory.minRetraction_apply]
  have hb := minRetraction_mem_joinFiber_zero (objEquiv x).p l hl
  have hy := (mem_range_map_ι_id_iff _ _).1 hx _ b hb
  rw [mem_unionProd_iff] at hy
  rcases hy with hy | hy
  · rw [mem_boundary_iff_notMem_range] at hs hy
    push Not at hs
    obtain ⟨v, hv⟩ := hy
    apply hv
    obtain ⟨u, hu⟩ := hs ⟨v.val, by omega⟩
    refine ⟨u, Fin.ext ?_⟩
    have e := coord_left x b hb u
    rw [hbval, (stdSimplex.monotone_apply t).map_min, hu,
      min_eq_left (by
        have h : i ≤ (t l).val := hkt.trans (stdSimplex.monotone_apply t (le_max_left _ _))
        exact Nat.le_trans v.is_le h)] at e
    exact e.symm
  · apply he
    refine mem_left_of_retraction x a ha b hb A hy fun u ↦ ?_
    rw [hbval, min_eq_left ((stdSimplex.monotone_apply a (Fin.le_last u)).trans (le_max_right _ _))]

/-- Before the last piece, the attaching subcomplex is the pushout-join of the
left product boundary and the product with the first horn on the right. -/
theorem preimage_stage_piece (A : X.Subcomplex) (Y : SSet.{u}) (i j : ℕ) (hj : 0 < j) :
    (stage A Y (i + j) i).preimage (piece X Y i j) =
      unionJoin (unionProd A ∂Δ[i]) ((⊤ : Y.Subcomplex).prod Λ[j, 0]) := by
  rw [unionJoin_def]
  apply le_antisymm
  · rintro ⟨⟨d⟩⟩ x h
    by_contra hn
    obtain ⟨hl, hr⟩ := not_or.mp hn
    obtain ⟨h₁, h₂, hs⟩ := no_left x A hl
    have ht := no_right x hr
    rcases h with h | h
    · rcases (mem_unionProd_iff _ _ _).1 h with h | h
      · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 h
        exact hk ((le_or_gt k.val i).elim (hs k) (ht k))
      · exact h₁ h
    · exact h₂ h
  · rintro ⟨⟨d⟩⟩ x (h | h)
    · exact mem_left_early x A h
    · exact Or.inl ((mem_unionProd_iff _ _ _).2 (Or.inl (mem_right_early x hj h)))

/-- The last piece is attached along the join of the left product boundary with
the whole right factor. -/
theorem preimage_stage_piece_last (A : X.Subcomplex) (Y : SSet.{u}) (i : ℕ) :
    (stage A Y i i).preimage (piece X Y i 0) =
      range (map (unionProd A ∂Δ[i]).ι (𝟙 (Y ⊗ Δ[0]))) := by
  apply le_antisymm
  · rintro ⟨⟨d⟩⟩ x h
    by_contra hn
    obtain ⟨h₁, h₂, hs⟩ := no_left x A hn
    rcases h with h | h
    · rcases (mem_unionProd_iff _ _ _).1 h with h | h
      · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 h
        exact hk (hs k k.is_le)
      · exact h₁ h
    · exact h₂ h
  · rintro ⟨⟨d⟩⟩ x h
    exact mem_left_early x A h

/-- The right inclusion of the last piece lies at the final time `Fin.last m`. -/
@[reassoc (attr := simp)]
lemma inr_piece_last (X Y : SSet.{u}) (m : ℕ) :
    inr _ _ ≫ piece X Y m 0 = fst _ _ ≫ inr X Y ≫
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, piece_fst X Y m 0]
    simp
  · have h : SimplexCategory.subinterval (n := m) m 0 le_rfl =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) := by
      ext k
      rw [Fin.eq_zero k]
      simp [SimplexCategory.val_subinterval_toOrderHom_apply]
    rw [Category.assoc, inr_piece_snd X Y m 0, h, stdSimplex.map_const_eq_const]
    simp

/-- Placing the left factor at `Fin.last m` in the last piece restricts the whole
join to the corner at time `m`. -/
@[reassoc]
lemma map_last_piece_last (X Y : SSet.{u}) (m : ℕ) :
    map (lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))))
      (lift (𝟙 Y) (stdSimplex.isTerminalObj₀.from _)) ≫ piece X Y m 0 =
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, piece_fst X Y m 0]
    simp [← map_comp]
  · apply hom_ext_stdSimplex
    · simp only [Category.assoc, inl_map_assoc]
      rw [inl_piece_snd X Y m 0]
      simp [TauCeti.SimplexCategory.subinterval_zero_eq_id]
    · simp

/-- When the first dimension is positive, the corner factors through `(∂Δ[n + 1] ⋆ K) × Δ[m]`. -/
private lemma cornerMap_eq_comp_ι₂_ι (n m : ℕ) (i : Fin (n + 2)) (j : Fin (m + 1)) (K : SSet.{u}) :
    lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm j)) =
      (lift (map (const (X := Δ[0]) (boundary.vertex n i)) (𝟙 K) ≫
        toRange (map ∂Δ[n + 1].ι (𝟙 K))) (const (stdSimplex.obj₀Equiv.symm j)) ≫
        unionProd.ι₂ _ ∂Δ[m]) ≫ (unionProd _ ∂Δ[m]).ι := by
  rw [Category.assoc, unionProd.ι₂_ι, lift_whiskerRight, Category.assoc, toRange_ι, ← map_comp,
    const_comp, Category.id_comp]
  simp

/-- When the second dimension is positive, the corner factors through `(Δ[n] ⋆ K) × ∂Δ[m + 1]`. -/
private lemma cornerMap_eq_comp_ι₁_ι (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 2)) (K : SSet.{u}) :
    lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm j)) =
      (lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
        (const (boundary.vertex m j)) ≫
        unionProd.ι₁ (range (map ∂Δ[n].ι (𝟙 K))) _) ≫ (unionProd _ _).ι := by
  rw [Category.assoc, unionProd.ι₁_ι, lift_whiskerLeft, const_comp]
  simp

private lemma range_cornerMap_le {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1))
    (j : Fin (m + 1)) (K : SSet.{u}) :
    range (lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
      (const (stdSimplex.obj₀Equiv.symm j))) ≤
      unionProd (range (map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] := by
  rcases hnm with hn | hm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [cornerMap_eq_comp_ι₂_ι]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [cornerMap_eq_comp_ι₁_ι]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

/-- The corner `({i} ⋆ K) × {j}` of the prism `(Δ[n] ⋆ K) × Δ[m]`, as a map to the union of
`(∂Δ[n] ⋆ K) × Δ[m]` and `(Δ[n] ⋆ K) × ∂Δ[m]`. It lands there unless `n` and `m` are both
zero. -/
noncomputable def corner {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1)) (j : Fin (m + 1))
    (K : SSet.{u}) :
    join Δ[0] K ⟶ (unionProd (range (map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] : SSet) :=
  Subcomplex.lift _ (range_cornerMap_le hnm i j K)

@[reassoc (attr := simp)]
lemma corner_ι {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1)) (j : Fin (m + 1))
    (K : SSet.{u}) :
    corner hnm i j K ≫ (unionProd _ _).ι =
      lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm j)) :=
  Subcomplex.lift_ι _ _

/-- For a positive first dimension, the corner `(i, j)` of the prism lies in
`(∂Δ[n + 1] ⋆ K) × Δ[m]`: it is the cone of the vertex `i` of `∂Δ[n + 1]`, at the vertex `j` of
`Δ[m]`. -/
lemma corner_succ_left (n m : ℕ) (i : Fin (n + 2)) (j : Fin (m + 1)) (K : SSet.{u}) :
    corner (Or.inl n.succ_ne_zero) i j K =
      lift (map (const (X := Δ[0]) (boundary.vertex n i)) (𝟙 K) ≫
        toRange (map ∂Δ[n + 1].ι (𝟙 K))) (const (stdSimplex.obj₀Equiv.symm j)) ≫
        unionProd.ι₂ _ ∂Δ[m] := by
  rw [← cancel_mono (unionProd _ _).ι, corner_ι]
  exact cornerMap_eq_comp_ι₂_ι n m i j K

/-- For a positive second dimension, the corner `(i, j)` of the prism lies in
`(Δ[n] ⋆ K) × ∂Δ[m + 1]`: it is the cone of the vertex `i` of `Δ[n]`, at the vertex `j` of
`∂Δ[m + 1]`. -/
lemma corner_succ_right (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 2)) (K : SSet.{u}) :
    corner (Or.inr m.succ_ne_zero) i j K =
      lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i)) (𝟙 K))
        (const (boundary.vertex m j)) ≫ unionProd.ι₁ _ _ := by
  rw [← cancel_mono (unionProd _ _).ι, corner_ι]
  exact cornerMap_eq_comp_ι₁_ι n m i j K

/-- The last piece of the prism filtration sends the corner `(i, m)` of `Δ[n] × Δ[m]`, joined with
`K × Δ[0]`, to the corner `({i} ⋆ K) × {m}` of the prism. -/
lemma map_cornerVertex_piece {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (i : Fin (n + 1)) (K : SSet.{u}) :
    map (yonedaEquiv.symm (boundary.cornerVertex hnm i (Fin.last m)) ≫
        (unionProd ∂Δ[n] ∂Δ[m]).ι)
        (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) ≫ piece Δ[n] K m 0 =
      corner hnm i (Fin.last m) K ≫ (unionProd _ _).ι := by
  have hx : yonedaEquiv.symm (boundary.cornerVertex hnm i (Fin.last m)) ≫
        (unionProd ∂Δ[n] ∂Δ[m]).ι =
      const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) ≫
        lift (𝟙 Δ[n]) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) := by
    rw [yonedaEquiv_symm_zero, const_comp, comp_lift, Category.comp_id, comp_const]
    -- The inclusion of a subcomplex acts on each simplex by the subtype projection.
    refine (congrArg const (boundary.cornerVertex_val hnm i _)).trans ?_
    -- After evaluating the lift, only the projections of a pair of vertices are reduced.
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, const_comp]
      rfl
    · rw [lift_snd, const_comp]
      rfl
  rw [hx, ← Category.id_comp (CartesianMonoidalCategory.lift (𝟙 K) _), map_comp_assoc,
    map_last_piece_last, corner_ι, comp_lift, comp_const, Category.comp_id]

end SSet.join.prism
