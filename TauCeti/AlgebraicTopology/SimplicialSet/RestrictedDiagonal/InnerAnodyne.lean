/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.Order.Fin.Tuple

/-!
# The diagonal of a compactification bisimplex

In the restricted diagonal of `Cpt_n`, a simplex is a chain of intervals in `[n]` ordered
componentwise. The ordinary diagonal consists of the chains whose intervals have a common
point. We prove that its inclusion is strong inner anodyne. Thus a diagram on the ordinary
diagonal with values in a quasicategory extends across the interval poset, as needed for
gluing diagrams along restricted nerves.

We use Mathlib's `SSet.Subcomplex.PairingCore` to pair the missing chains. If the first
interval ends at `k`, take the first interval `[i,j]` starting strictly after `k`. Insert
or delete `[k,j]` just before it. Neither the first interval nor `[i,j]` changes.
Since both coordinates of the inserted interval already occur in the chain, the pairing
also works relative to the union of the images of the cofaces of `[n]`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Notation 4.1, Theorem 4.27 and Example 4.28.
* S. Moss, *Another approach to the Kan-Quillen model structure*.
-/

open CategoryTheory Opposite Simplicial SSet

universe u

namespace TauCeti.compactificationBisimplex

variable {n m : ℕ}

private abbrev Interval (n : ℕ) :=
  ULift.{u} {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}

/-- The ordinary diagonal of `Cpt_n` in the interval poset, via the identification of
its restricted diagonal with the nerve. -/
public def diagonalToNerve (n : ℕ) :
    bisimplex.{u}.op ⋙ yoneda.obj (compactificationBisimplex.obj ⦋n⦌) ⟶
      nerve (ULift.{u} {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) :=
  restrictedDiagonalMap _ ≫ (restrictedDiagonalCompactificationBisimplexIso n).hom

public lemma diagonalToNerve_def (n : ℕ) :
    diagonalToNerve.{u} n = restrictedDiagonalMap _ ≫
      (restrictedDiagonalCompactificationBisimplexIso n).hom :=
  (rfl)

private lemma diagonalToNerve_app_apply
    (τ : bisimplex.{u}.obj ⦋m⦌ ⟶ compactificationBisimplex.obj ⦋n⦌) :
    (diagonalToNerve n).app (op ⦋m⦌) τ =
      (restrictedDiagonalCompactificationBisimplexIso n).hom.app (op ⦋m⦌)
        (compactificationBisimplexToBisimplex.app ⦋m⦌ ≫ τ) := by
  rw [diagonalToNerve_def, NatTrans.comp_app, types_comp_apply]
  rw [restrictedDiagonalMap_app_apply]

/-- The two coordinates of the chain are the two maps of the diagonal bisimplex. -/
@[simp]
public lemma diagonalToNerve_app_obj (τ : bisimplex.{u}.obj ⦋m⦌ ⟶ compactificationBisimplex.obj ⦋n⦌)
    (i : Fin (m + 1)) :
    dsimp% (((diagonalToNerve n).app (op ⦋m⦌) τ).obj i).down.val =
      let x := objEquiv (bisimplexHomEquiv _ ⦋m⦌ τ)
      (x.val.1.toOrderHom i, x.val.2.toOrderHom i) := by
  obtain ⟨x, rfl⟩ := (bisimplexHomEquiv _ ⦋m⦌).symm.surjective τ
  let v : (compactificationBisimplex.{u}.obj ⦋m⦌).obj (op ⦋0⦌, op ⦋0⦌) :=
    objEquiv.symm ⟨(SimplexCategory.const _ _ i, SimplexCategory.const _ _ i), fun _ _ => le_rfl⟩
  let φ := compactificationBisimplexToBisimplex.app ⦋m⦌ ≫
    (bisimplexHomEquiv _ ⦋m⦌).symm x
  have h₁ := homEquiv_apply_fst φ v 0
  have h₂ := homEquiv_apply_snd φ v 0
  have hv := bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app v
  simp only [φ, NatTrans.comp_app, types_comp_apply, bisimplexHomEquiv_symm_apply_app,
    hv, v, Equiv.apply_symm_apply] at h₁ h₂
  rw [objEquiv_map_coe] at h₁ h₂
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] at h₁ h₂
  rw [Equiv.apply_symm_apply, diagonalToNerve_app_apply,
    restrictedDiagonalCompactificationBisimplexIso_hom_app_obj]
  exact Prod.ext h₁ h₂

public instance (n : ℕ) : Mono (diagonalToNerve.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨m⟩⟩
  refine (mono_iff_injective _).2 fun τ σ h => (bisimplexHomEquiv _ ⦋m⦌).injective
    (objEquiv.injective (Subtype.ext (Prod.ext ?_ ?_)))
  all_goals
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    have hi := congrArg (fun s : (nerve (Interval.{u} n)) _⦋m⦌ => (s.obj i).down.val) h
    simp only [Functor.comp_obj, Functor.op_obj, yoneda_obj_obj, diagonalToNerve_app_obj] at hi
  · exact congrArg Prod.fst hi
  · exact congrArg Prod.snd hi

/-- The diagonal is the union over `k` of the nerves of the subposets of intervals
containing `k`. -/
public lemma mem_range_diagonalToNerve_iff
    (s : (nerve (ULift.{u} {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2})) _⦋m⦌) :
    s ∈ (Subcomplex.range (diagonalToNerve n)).obj (op ⦋m⦌) ↔
      ∃ k, ∀ i, (s.obj i).down.val.1 ≤ k ∧ k ≤ (s.obj i).down.val.2 := by
  constructor
  · rintro ⟨τ, rfl⟩
    let x := objEquiv (bisimplexHomEquiv _ ⦋m⦌ τ)
    refine ⟨x.val.2.toOrderHom 0, fun i => ?_⟩
    rw [diagonalToNerve_app_obj]
    exact ⟨x.property i 0, x.val.2.toOrderHom.monotone (Fin.zero_le i)⟩
  · rintro ⟨k, hk⟩
    let a := SimplexCategory.mkHom (n := m) (m := n)
      ⟨fun i => (s.obj i).down.val.1, fun _ _ h => (s.monotone h).1⟩
    let b := SimplexCategory.mkHom (n := m) (m := n)
      ⟨fun i => (s.obj i).down.val.2, fun _ _ h => (s.monotone h).2⟩
    let x : (compactificationBisimplex.{u}.obj ⦋n⦌).obj (op ⦋m⦌, op ⦋m⦌) :=
      objEquiv.symm ⟨(a, b), fun i j => (hk i).1.trans (hk j).2⟩
    refine ⟨(bisimplexHomEquiv _ ⦋m⦌).symm x, nerve.ext_of_isThin (funext fun i =>
      ULift.ext (Subtype.ext ?_))⟩
    rw [diagonalToNerve_app_obj, Equiv.apply_symm_apply]
    simp only [x, Equiv.apply_symm_apply]
    rfl

private abbrev image (n : ℕ) := Subcomplex.range (diagonalToNerve.{u} n)

private abbrev left (p : Interval.{u} n) := p.down.val.1
private abbrev right (p : Interval.{u} n) := p.down.val.2

private lemma notMem_of_gap (s : (nerve (Interval.{u} n)) _⦋m⦌)
    {a b : Interval.{u} n} (ha : a ∈ Set.range s.obj) (hb : b ∈ Set.range s.obj)
    (h : right a < left b) : s ∉ (image n).obj _ := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  intro hs
  obtain ⟨k, hk⟩ := (mem_range_diagonalToNerve_iff s).mp hs
  exact h.not_ge ((hk j).1.trans (hk i).2)

variable (s : (image.{u} n).N)

/-- The face order on missing nondegenerate chains is inclusion of vertex sets. -/
private def vertices : (image.{u} n).N ↪o Set (Interval.{u} n) :=
  OrderEmbedding.ofMapLEIff (fun x => Set.range x.simplex.obj) fun x y =>
    (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).symm

private abbrev start : Interval.{u} n := s.simplex.obj 0

private lemma exists_crossing : ∃ i, right (start s) < left (s.simplex.obj i) := by
  by_contra! h
  exact s.notMem ((mem_range_diagonalToNerve_iff _).mpr
    ⟨right (start s), fun i => ⟨h i, (s.simplex.monotone (Fin.zero_le i)).2⟩⟩)

/-- The first index whose interval starts strictly after the initial interval ends. -/
private def cut : Fin (s.dim + 1) :=
  Fin.find _ (exists_crossing s)

private abbrev crossing : Interval.{u} n := s.simplex.obj (cut s)

private lemma gap : right (start s) < left (crossing s) :=
  Fin.find_spec (exists_crossing s)

private lemma cut_ne_zero : cut s ≠ 0 := by
  have h := gap s
  unfold crossing at h
  intro e
  rw [e] at h
  exact h.not_ge (start s).down.property

/-- The interval inserted immediately before the crossing vertex. -/
private def pivot : Interval.{u} n :=
  ⟨⟨(right (start s), right (crossing s)), (gap s).le.trans (crossing s).down.property⟩⟩

private lemma start_ne_pivot : start s ≠ pivot s := by
  intro e
  have h := congrArg right e
  exact ((gap s).trans_le (crossing s).down.property).ne h

private lemma crossing_ne_pivot : crossing s ≠ pivot s :=
  fun e => (gap s).ne' (congrArg left e)

private lemma start_le {a : Interval.{u} n} (h : a ∈ vertices s) : start s ≤ a := by
  obtain ⟨i, rfl⟩ := h
  exact s.simplex.monotone (Fin.zero_le i)

private lemma crossing_le {a : Interval.{u} n} (h : a ∈ vertices s)
    (ha : right (start s) < left a) : crossing s ≤ a := by
  obtain ⟨i, rfl⟩ := h
  exact s.simplex.monotone (Fin.find_le_of_pos (exists_crossing s) ha)

variable {s} {t : (image.{u} n).N}

/-- Passing to a face can only increase the two endpoints of the pivot. Only the
initial and crossing vertices of the face are needed for the comparison. -/
private lemma pivot_le (h₀ : start t ∈ vertices s) (h₁ : crossing t ∈ vertices s) :
    pivot s ≤ pivot t := by
  have h : right (start s) ≤ right (start t) := (start_le s h₀).2
  exact ⟨h, (crossing_le s h₁ (h.trans_lt (gap t))).2⟩

private lemma pivot_insert (h : vertices t = insert (pivot s) (vertices s)) :
    pivot t = pivot s := by
  have hs : vertices s ⊆ vertices t := h.symm ▸ Set.subset_insert _ _
  have h₀ : right (start t) ≤ right (start s) := (start_le t (hs ⟨0, rfl⟩)).2
  have hst : start t ∈ vertices s := by
    have hm : start t ∈ vertices t := ⟨0, rfl⟩
    rw [h] at hm
    refine hm.resolve_left fun e => ?_
    rw [e] at h₀
    exact ((gap s).trans_le (crossing s).down.property).not_ge h₀
  refine le_antisymm (pivot_le (hs ⟨0, rfl⟩) (hs ⟨cut s, rfl⟩)) (pivot_le hst ?_)
  have hm : crossing t ∈ vertices t := ⟨cut t, rfl⟩
  rw [h] at hm
  refine hm.resolve_left fun e => ?_
  have ht := gap t
  rw [e] at ht
  exact ht.not_ge (start_le s hst).2

private lemma pivot_delete (h : vertices t = vertices s \ {pivot s}) :
    pivot t = pivot s := by
  have ht : vertices t ⊆ vertices s := h.symm ▸ Set.sdiff_subset
  apply le_antisymm _ (pivot_le (ht ⟨0, rfl⟩) (ht ⟨cut t, rfl⟩))
  apply pivot_le
  · rw [h]
    exact ⟨⟨0, rfl⟩, start_ne_pivot s⟩
  · rw [h]
    exact ⟨⟨cut s, rfl⟩, crossing_ne_pivot s⟩

/-- Deleting a pivot leaves a chain outside the diagonal, since both witnesses
to the gap survive. -/
private lemma exists_delete (hs : pivot s ∈ vertices s) :
    ∃ t : (image.{u} n).N, vertices t = vertices s \ {pivot s} := by
  obtain ⟨d, x, hx, hx', rfl⟩ := s.mk_surjective
  cases d with
  | zero =>
    exact (cut_ne_zero (Subcomplex.N.mk (A := image n) x hx hx') (Fin.fin_one_eq_zero _)).elim
  | succ d =>
    let s := Subcomplex.N.mk (A := image n) x hx hx'
    obtain ⟨i, hi⟩ := hs
    let y := (nerve (Interval.{u} n)).δ i x
    have hy : Set.range y.obj = vertices s \ {pivot s} := by
      have he : y.obj = x.obj ∘ i.succAbove := funext (nerve.δ_obj i x)
      have hinj := (PartialOrder.mem_nerve_nonDegenerate_iff_injective x).mp hx
      have hr : Set.range (x.obj ∘ i.succAbove) = Set.range x.obj \ {x.obj i} := by
        rw [Set.range_comp, Fin.range_succAbove, Set.image_compl_eq_range_sdiff_image hinj,
          Set.image_singleton]
      simp only [Subcomplex.N.mk_simplex] at hi
      rw [hi] at hr
      exact (congrArg Set.range he).trans hr
    have hy' : y ∉ (image n).obj _ := by
      apply notMem_of_gap y _ _ (gap s)
      · rw [hy]
        exact ⟨⟨0, rfl⟩, start_ne_pivot s⟩
      · rw [hy]
        exact ⟨⟨cut s, rfl⟩, crossing_ne_pivot s⟩
    exact ⟨Subcomplex.N.mk y (nonDegenerate_δ hx i) hy', hy⟩

/-- A lower member of a pair is a chain missing its pivot. -/
private abbrev Lower (n : ℕ) :=
  {s : (image.{u} n).N // pivot s ∉ vertices s}

variable (x : Lower.{u} n)

private def insertPivot : Fin (x.val.dim + 2) → Interval.{u} n :=
  (cut x.val).castSucc.insertNth (pivot x.val) x.val.simplex.obj

private lemma strictMono_insertPivot : StrictMono (insertPivot x) := by
  refine (Fin.strictMono_insertNth_iff ..).mpr
    ⟨(PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp x.val.nonDegenerate,
      fun i h => ?_, fun i h => ?_⟩
  · have hi : i < cut x.val := Fin.castSucc_lt_castSucc_iff.mp h
    refine lt_of_le_of_ne ⟨le_of_not_gt (Fin.find_min (exists_crossing x.val) hi),
      (x.val.simplex.monotone hi.le).2⟩ fun e => x.property ⟨i, e⟩
  · have hi : cut x.val ≤ i := Fin.castSucc_le_castSucc_iff.mp h
    exact lt_of_lt_of_le (lt_of_le_of_ne ⟨(gap x.val).le, le_rfl⟩
      (crossing_ne_pivot x.val).symm) (x.val.simplex.monotone hi)

private def upperSimplex : (nerve (Interval.{u} n)) _⦋x.val.dim + 1⦌ :=
  (strictMono_insertPivot x).monotone.functor

private lemma upperSimplex_obj : (upperSimplex x).obj = insertPivot x := rfl

private lemma δ_upperSimplex :
    (nerve (Interval.{u} n)).δ (cut x.val).castSucc (upperSimplex x) = x.val.simplex := by
  apply nerve.ext_of_isThin
  funext i
  refine (nerve.δ_obj _ (upperSimplex x) i).trans ?_
  rw [upperSimplex_obj]
  exact Fin.insertNth_apply_succAbove _ _ _ _

private lemma upperSimplex_nonDegenerate :
    upperSimplex x ∈ (nerve (Interval.{u} n)).nonDegenerate _ := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono, upperSimplex_obj]
  exact strictMono_insertPivot x

private lemma upperSimplex_notMem : upperSimplex x ∉ (image n).obj _ := by
  intro h
  apply x.val.notMem
  rw [← δ_upperSimplex x]
  exact (image n).map _ h

private def upper : (image.{u} n).N :=
  .mk (upperSimplex x) (upperSimplex_nonDegenerate x) (upperSimplex_notMem x)

private lemma vertices_upper : vertices (upper x) = insert (pivot x.val) (vertices x.val) :=
  Fin.range_insertNth (cut x.val).castSucc (pivot x.val) x.val.simplex.obj

private lemma pivot_upper : pivot (upper x) = pivot x.val :=
  pivot_insert (vertices_upper x)

private lemma pivot_mem_upper : pivot (upper x) ∈ vertices (upper x) := by
  rw [pivot_upper, vertices_upper]
  exact Set.mem_insert _ _

variable {x} {y : Lower.{u} n}

private lemma le_of_le_upper (h : x.val ≤ upper y) (he : pivot x.val = pivot y.val) :
    x.val ≤ y.val := by
  have hv : vertices x.val ⊆ vertices (upper y) := vertices.monotone h
  rw [vertices_upper, ← he, Set.subset_insert_iff_of_notMem x.property] at hv
  exact vertices.le_iff_le.mp hv

private lemma le_upper (x : Lower.{u} n) : x.val ≤ upper x := by
  rw [← vertices.le_iff_le, vertices_upper]
  exact Set.subset_insert _ _

private lemma upper_injective : Function.Injective (upper.{u} (n := n)) := by
  intro x y h
  have he := (pivot_upper x).symm.trans ((congrArg pivot h).trans (pivot_upper y))
  exact Subtype.ext (le_antisymm (le_of_le_upper ((le_upper x).trans h.le) he)
    (le_of_le_upper ((le_upper y).trans h.ge) he.symm))

private lemma exists_upper (hs : pivot s ∈ vertices s) :
    ∃ x : Lower.{u} n, s = upper x := by
  obtain ⟨t, ht⟩ := exists_delete hs
  have hp := pivot_delete ht
  have h : pivot t ∉ vertices t := by
    rw [ht, hp]
    exact fun hm => hm.2 rfl
  refine ⟨⟨t, h⟩, vertices.injective ?_⟩
  rw [vertices_upper]
  dsimp only
  rw [hp, ht, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]

private def pairingCore (n : ℕ) : (image.{u} n).PairingCore where
  ι := Lower.{u} n
  dim x := x.val.dim
  simplex := upperSimplex
  index x := (cut x.val).castSucc
  nonDegenerate₁ := upperSimplex_nonDegenerate
  nonDegenerate₂ x := by rw [δ_upperSimplex]; exact x.val.nonDegenerate
  notMem₁ := upperSimplex_notMem
  notMem₂ x := by rw [δ_upperSimplex]; exact x.val.notMem
  injective_type₁' {x y} h := upper_injective ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  injective_type₂' {x y} h := by
    rw [δ_upperSimplex, δ_upperSimplex] at h
    exact Subtype.ext ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  type₁_ne_type₂' x y h := by
    rw [δ_upperSimplex] at h
    have e : upper x = y.val := (Subcomplex.N.eq_iff_sMk_eq _ _).mpr h
    exact y.property (e ▸ pivot_mem_upper x)
  surjective' s := by
    by_cases h : pivot s ∈ vertices s
    · obtain ⟨x, rfl⟩ := exists_upper h
      exact ⟨x, Or.inl rfl⟩
    · refine ⟨⟨s, h⟩, Or.inr ?_⟩
      rw [δ_upperSimplex]

private instance (n : ℕ) : (pairingCore.{u} n).IsInner where
  ne_zero x := Fin.ne_of_val_ne (fun h => cut_ne_zero x.val (Fin.ext h))
  ne_last _ := Fin.castSucc_ne_last _

private lemma type₂_eq (x : Lower.{u} n) : (pairingCore n).type₂ x = x.val := by
  rw [Subcomplex.N.eq_iff_sMk_eq]
  simp only [Subcomplex.PairingCore.type₂, pairingCore, Subcomplex.N.mk_simplex, δ_upperSimplex]

/-- On faces of equal dimension, a distinct lower member has a strictly larger pivot.
If it had the same pivot, it would have to be a face of the lower member itself. -/
private def weakRank (n : ℕ) : (pairingCore.{u} n).WeakRankFunction (Interval.{u} n)ᵒᵈ where
  rank x := OrderDual.toDual (pivot x.val)
  lt {x y} h hd := by
    have hxy : x.val ≤ upper y := (type₂_eq x).symm.le.trans h.2.le
    have hv : vertices x.val ⊆ vertices (upper y) := vertices.monotone hxy
    have hp : pivot y.val ≤ pivot x.val :=
      (pivot_upper y).symm.le.trans (pivot_le (hv ⟨0, rfl⟩) (hv ⟨cut x.val, rfl⟩))
    refine lt_of_le_of_ne hp fun he => ?_
    have hlt := lt_of_le_of_ne (le_of_le_upper hxy he) (mt Subtype.ext h.1)
    exact (SSet.N.dim_lt_of_lt hlt).ne hd

/-- For every compactification bisimplex, restriction to the upper triangle is a
strong inner anodyne extension from the ordinary to the restricted diagonal. -/
public theorem strongInnerAnodyneExtensions_restrictedDiagonalMap (n : ℕ) :
    strongInnerAnodyneExtensions (restrictedDiagonalMap
      (compactificationBisimplex.{u}.obj ⦋n⦌)) := by
  rw [← strongInnerAnodyneExtensions.cancel_right_of_respectsIso _
    (restrictedDiagonalCompactificationBisimplexIso n).hom]
  have := (weakRank.{u} n).isRegular
  rw [← diagonalToNerve_def, ← Subfunctor.toRange_ι (diagonalToNerve.{u} n),
    strongInnerAnodyneExtensions.cancel_left_of_respectsIso]
  exact (pairingCore.{u} n).pairing.strongInnerAnodyneExtensions

section Relative

variable {X : SSet.{u}} {A B : X.Subcomplex} (P : A.PairingCore)
  (hB : ∀ t : P.ι, X.δ (P.index t) (P.simplex t) ∈ B.obj _ → P.simplex t ∈ B.obj _)

/-- Restrict a pairing to the pairs outside a subcomplex closed under the pairing. -/
private def relativePairing : (A ⊔ B).PairingCore where
  ι := {t : P.ι // P.simplex t ∉ B.obj _}
  dim t := P.dim t.val
  simplex t := P.simplex t.val
  index t := P.index t.val
  nonDegenerate₁ t := P.nonDegenerate₁ t.val
  nonDegenerate₂ t := P.nonDegenerate₂ t.val
  notMem₁ t h := h.elim (P.notMem₁ t.val) t.property
  notMem₂ t h := h.elim (P.notMem₂ t.val) (mt (hB _) t.property)
  injective_type₁' h := Subtype.ext (P.injective_type₁' h)
  injective_type₂' h := Subtype.ext (P.injective_type₂' h)
  type₁_ne_type₂' t r := P.type₁_ne_type₂' t.val r.val
  surjective' x := by
    let y : A.N := .mk' x.toN (fun h => x.notMem (Or.inl h))
    have hy : y.simplex ∉ B.obj _ := fun h => x.notMem (Or.inr h)
    obtain ⟨t, ht | ht⟩ := P.surjective y
    · rw [ht] at hy
      exact ⟨⟨t, hy⟩, Or.inl (congrArg (fun z : A.N => z.toS) ht)⟩
    · rw [ht] at hy
      exact ⟨⟨t, fun h => hy (B.map (SimplexCategory.δ (P.index t)).op h)⟩,
        Or.inr (congrArg (fun z : A.N => z.toS) ht)⟩

private instance [P.IsInner] : (relativePairing P hB).IsInner where
  ne_zero t := Subcomplex.PairingCore.IsInner.ne_zero (h := P) t.val
  ne_last t := Subcomplex.PairingCore.IsInner.ne_last (h := P) t.val

private instance [P.IsRegular] : (relativePairing P hB).IsRegular where
  isUniquelyCodimOneFace t := P.isUniquelyCodimOneFace t.val
  wf := Subrelation.wf (fun h => ⟨mt Subtype.ext h.1, h.2⟩)
    (InvImage.wf Subtype.val (Subcomplex.PairingCore.IsRegular.wf P))

end Relative

private lemma homEquiv_postcomp_apply {k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌)
    (φ : compactificationBisimplex.{u}.obj ⦋m⦌ ⟶ compactificationBisimplex.obj ⦋n⦌)
    (j : Fin (m + 1)) :
    (homEquiv m k (φ ≫ compactificationBisimplex.map θ) j).val =
      (θ.toOrderHom (homEquiv m n φ j).val.1, θ.toOrderHom (homEquiv m n φ j).val.2) := by
  let v : (compactificationBisimplex.{u}.obj ⦋m⦌).obj (op ⦋0⦌, op ⦋0⦌) :=
    objEquiv.symm ⟨(SimplexCategory.const _ _ j, SimplexCategory.const _ _ j), fun _ _ => le_rfl⟩
  have h₁ : (objEquiv v).val.1.toOrderHom 0 = j := by simp [v]
  have h₂ : (objEquiv v).val.2.toOrderHom 0 = j := by simp [v]
  apply Prod.ext
  · rw [← h₁, homEquiv_apply_fst, homEquiv_apply_fst, NatTrans.comp_app, types_comp_apply,
      objEquiv_map_app_coe]
    rfl
  · rw [← h₂, homEquiv_apply_snd, homEquiv_apply_snd, NatTrans.comp_app, types_comp_apply,
      objEquiv_map_app_coe]
    rfl

private abbrev faceMap (i : Fin (n + 2)) :=
  restrictedDiagonalFunctor.map (compactificationBisimplex.{u}.map (SimplexCategory.δ i)) ≫
    (restrictedDiagonalCompactificationBisimplexIso (n + 1)).hom

private lemma faceMap_app_obj (i : Fin (n + 2))
    (φ : compactificationBisimplex.{u}.obj ⦋m⦌ ⟶ compactificationBisimplex.obj ⦋n⦌)
    (j : Fin (m + 1)) :
    (((faceMap i).app (op ⦋m⦌) φ).obj j).down.val =
      (i.succAbove (homEquiv m n φ j).val.1, i.succAbove (homEquiv m n φ j).val.2) := by
  change (((restrictedDiagonalCompactificationBisimplexIso (n + 1)).hom.app (op ⦋m⦌)
    (φ ≫ compactificationBisimplex.map (SimplexCategory.δ i))).obj j).down.val = _
  rw [restrictedDiagonalCompactificationBisimplexIso_hom_app_obj]
  exact homEquiv_postcomp_apply (SimplexCategory.δ i) φ j

private abbrev faceImage (i : Fin (n + 2)) := Subcomplex.range (faceMap.{u} i)

/-- The coface omitting an index consists of chains avoiding it in both coordinates. -/
private lemma mem_faceImage_iff (i : Fin (n + 2))
    (s : (nerve (Interval.{u} (n + 1))) _⦋m⦌) :
    s ∈ (faceImage i).obj _ ↔ ∀ v ∈ Set.range s.obj, left v ≠ i ∧ right v ≠ i := by
  constructor
  · rintro ⟨φ, rfl⟩ _ ⟨j, rfl⟩
    unfold left right
    erw [faceMap_app_obj i φ j]
    exact ⟨Fin.succAbove_ne i _, Fin.succAbove_ne i _⟩
  · intro h
    let a := SimplexCategory.mkHom (n := m) (m := n + 1)
      ⟨fun j => left (s.obj j), fun _ _ hj => (s.monotone hj).1⟩
    let b := SimplexCategory.mkHom (n := m) (m := n + 1)
      ⟨fun j => right (s.obj j), fun _ _ hj => (s.monotone hj).2⟩
    let f := SimplexCategory.σ (Fin.predAbove 0 i)
    let c : Fin (m + 1) →o {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
      ⟨fun j => ⟨(f.toOrderHom (a.toOrderHom j), f.toOrderHom (b.toOrderHom j)),
          f.toOrderHom.monotone (s.obj j).down.property⟩,
        fun _ _ hj => ⟨f.toOrderHom.monotone (a.toOrderHom.monotone hj),
          f.toOrderHom.monotone (b.toOrderHom.monotone hj)⟩⟩
    refine ⟨(homEquiv m n).symm c, nerve.ext_of_isThin (funext fun j =>
      ULift.ext (Subtype.ext ?_))⟩
    erw [faceMap_app_obj i ((homEquiv m n).symm c) j, Equiv.apply_symm_apply]
    exact Prod.ext
      (congrArg (fun g => g.toOrderHom j)
        (SimplexCategory.factor_δ_spec a i fun l => (h _ ⟨l, rfl⟩).1))
      (congrArg (fun g => g.toOrderHom j)
        (SimplexCategory.factor_δ_spec b i fun l => (h _ ⟨l, rfl⟩).2))

private lemma upperSimplex_mem_faces (x : Lower.{u} (n + 1))
    (h : x.val.simplex ∈ (⨆ i : Fin (n + 2), faceImage i).obj _) :
    upperSimplex x ∈ (⨆ i : Fin (n + 2), faceImage i).obj _ := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at h ⊢
  obtain ⟨i, hi⟩ := h
  rw [mem_faceImage_iff] at hi
  refine ⟨i, (mem_faceImage_iff _ _).2 ?_⟩
  change ∀ v ∈ vertices (upper x), _
  rw [vertices_upper]
  rintro v (rfl | hv)
  · exact ⟨(hi _ ⟨0, rfl⟩).2, (hi _ ⟨cut x.val, rfl⟩).2⟩
  · exact hi v hv

/-- The ordinary diagonal of a compactification bisimplex, together with the restricted
diagonals of all its cofaces, includes into the restricted diagonal by a strong inner
anodyne extension. -/
public theorem strongInnerAnodyneExtensions_relative_restrictedDiagonalMap (n : ℕ) :
    strongInnerAnodyneExtensions
      (Subcomplex.range (restrictedDiagonalMap (compactificationBisimplex.{u}.obj ⦋n + 1⦌)) ⊔
        ⨆ i : Fin (n + 2), Subcomplex.range (restrictedDiagonalFunctor.map
          (compactificationBisimplex.map (SimplexCategory.δ i)))).ι := by
  let B := ⨆ i : Fin (n + 2), faceImage.{u} i
  have hB : ∀ x : (pairingCore.{u} (n + 1)).ι,
      (nerve (Interval.{u} (n + 1))).δ ((pairingCore (n + 1)).index x)
        ((pairingCore (n + 1)).simplex x) ∈ B.obj _ →
      (pairingCore (n + 1)).simplex x ∈ B.obj _ := by
    change ∀ x : Lower.{u} (n + 1), (nerve (Interval.{u} (n + 1))).δ
      (cut x.val).castSucc (upperSimplex x) ∈ B.obj _ → upperSimplex x ∈ B.obj _
    intro x
    rw [δ_upperSimplex]
    exact upperSimplex_mem_faces x
  have := (weakRank.{u} (n + 1)).isRegular
  let P := relativePairing (pairingCore.{u} (n + 1)) hB
  refine (P.pairing.ofIso (restrictedDiagonalCompactificationBisimplexIso (n + 1))
    ?_).strongInnerAnodyneExtensions
  simp only [B, image, diagonalToNerve_def, faceImage, faceMap, Subcomplex.preimage_max,
    Subcomplex.preimage_iSup, Subcomplex.range_comp, Subcomplex.preimage_image]
  congr 1
  apply iSup_congr
  intro i
  erw [Subcomplex.range_comp, Subcomplex.preimage_image]
  rfl

/-- Retract the ordinal onto a nonempty subset by rounding down, using the least element
of the subset below the first breakpoint. -/
private lemma exists_retraction (S : Set (Fin (n + 1))) (hS : S.Nonempty) :
    ∃ r : ⦋n⦌ ⟶ ⦋n⦌, (∀ i ∈ S, r.toOrderHom i = i) ∧ ∀ j, r.toOrderHom j ∈ S := by
  classical
  let s := S.toFinset
  have hs : s.Nonempty := ⟨hS.choose, Set.mem_toFinset.mpr hS.choose_spec⟩
  let t (i : Fin (n + 1)) := s.filter (· ≤ max i (s.min' hs))
  have ht (i) : (t i).Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨s.min'_mem hs, le_max_right _ _⟩⟩
  have hm : Monotone fun i => (t i).max' (ht i) := by
    intro i j hij
    apply Finset.le_max'
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp ((t i).max'_mem (ht i))
    exact Finset.mem_filter.mpr ⟨h, h'.trans (max_le_max_right _ hij)⟩
  refine ⟨SimplexCategory.mkHom ⟨_, hm⟩, fun i hi => ?_, fun j => ?_⟩
  · have hi' : i ∈ s := Set.mem_toFinset.mpr hi
    refine ((t i).max'_eq_iff (ht i) i).2 ⟨Finset.mem_filter.mpr
      ⟨hi', le_max_left _ _⟩, fun j hj => ?_⟩
    exact (Finset.mem_filter.mp hj).2.trans (max_le le_rfl (s.min'_le i hi'))
  · exact Set.mem_toFinset.mp (Finset.mem_filter.mp ((t j).max'_mem (ht j))).1

/-- Every simplex of the restricted diagonal admits a common retraction. It fixes the
simplex and takes values in the fixed points of every endomorphism fixing the simplex.
Indeed, the latter condition is exactly pointwise fixation of both coordinates. -/
public theorem exists_common_retraction {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (x : (restrictedDiagonal (compactificationBisimplex.{u}.obj ⦋n⦌)).obj m) :
    ∃ r : ⦋n⦌ ⟶ ⦋n⦌,
      (restrictedDiagonalFunctor.map (compactificationBisimplex.map r)).app m x = x ∧
      ∀ f : ⦋n⦌ ⟶ ⦋n⦌,
        (restrictedDiagonalFunctor.map (compactificationBisimplex.map f)).app m x = x →
        r ≫ f = r := by
  change compactificationBisimplex.obj ⦋m.unop.len⦌ ⟶ compactificationBisimplex.obj ⦋n⦌ at x
  let c := homEquiv m.unop.len n x
  let S := Set.range (fun j => (c j).val.1) ∪ Set.range (fun j => (c j).val.2)
  have fixed (f : ⦋n⦌ ⟶ ⦋n⦌) :
      (restrictedDiagonalFunctor.map (compactificationBisimplex.map f)).app m x = x ↔
        ∀ i ∈ S, f.toOrderHom i = i := by
    change x ≫ compactificationBisimplex.map f = x ↔ _
    constructor
    · intro h
      have he (j) := homEquiv_postcomp_apply f x j
      rw [h] at he
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact congrArg Prod.fst (he j).symm
      · exact congrArg Prod.snd (he j).symm
    · intro h
      apply (homEquiv m.unop.len n).injective
      refine OrderHom.ext _ _ (funext fun j => Subtype.ext ?_)
      rw [homEquiv_postcomp_apply]
      exact Prod.ext (h _ (Or.inl ⟨j, rfl⟩)) (h _ (Or.inr ⟨j, rfl⟩))
  obtain ⟨r, hr, hr'⟩ := exists_retraction S ⟨_, Or.inl ⟨0, rfl⟩⟩
  refine ⟨r, (fixed r).2 hr, fun f hf => ?_⟩
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun j => (fixed f).1 hf _ (hr' j)))

end TauCeti.compactificationBisimplex
