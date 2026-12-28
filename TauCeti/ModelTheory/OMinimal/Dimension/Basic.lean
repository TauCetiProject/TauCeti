/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Existence
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Topology
import TauCeti.Topology.LocallyClosed

/-!
# Definable dimension

Let `S` be an o-minimal structure on `R`. The *dimension* of `A ⊆ Rⁿ` is the supremum of the
dimensions of the cells contained in `A`. It takes values in `WithBot ℕ∞`. The definition makes
sense for every subset of `Rⁿ`, but it is only meaningful for definable ones: `ℚ ⊆ ℝ` and its
complement have dimension `0`, while their union has dimension `1`.

Let `R` be a nonempty dense linear order without endpoints, with its order topology. Then cells are
nonempty, so `dim ∅ = ⊥`, and the dimension of a product is the sum of the dimensions also when a
factor is empty. Definable maps do not raise dimension, so dimension is invariant under definable
bijections, continuous or not. This rests on the fact that a definable map from a subset of `Rᵉ` to
`Rᵈ` has nowhere dense image when `e < d`. The proof is by induction on `e`. If the image had an
interior point, some vertical line would contain infinitely many points `f x` of the image. But for
each `i`, fixing the value of `x i` leaves a map in `e - 1` variables. By induction and the exchange
of quantifiers (`TauCeti.OMinimalStructure.Definable.isNowhereDense_setOf_infinite`), over a generic
point of `Rᵈ⁻¹` each coordinate `x i` takes only finitely many values on the preimage of the
vertical line. So the preimage is finite.

## Main definitions

* `TauCeti.OMinimalStructure.dim`: the dimension of a subset of `Rⁿ`.

## Main results

* `TauCeti.OMinimalStructure.DefinableMapOn.isNowhereDense_image`: the image of a definable map from
  a subset of `Rᵉ` to `Rᵈ` is nowhere dense when `e < d`.
* `TauCeti.OMinimalStructure.dim_image_le`, `TauCeti.OMinimalStructure.dim_image_of_injOn`:
  definable maps do not raise dimension, and injective ones preserve it.
* `TauCeti.OMinimalStructure.IsCell.dim_eq`: a cell of dimension `d` has dimension `d` as a set.
* `TauCeti.OMinimalStructure.dim_union`, `TauCeti.OMinimalStructure.dim_biUnion`: the dimension of a
  finite union of definable sets is the largest of their dimensions.
* `TauCeti.OMinimalStructure.dim_eq_iSup_of_isCellDecomposition`: the dimension of `A` can be read
  off from any cell decomposition partitioning `A`.
* `TauCeti.OMinimalStructure.dim_eq_iff_nonempty_interior`: a subset of `Rⁿ` has dimension `n`
  exactly when its interior is nonempty.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 4, §1.
-/

public section

open Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] {S : OMinimalStructure R} {m n d : ℕ}

/-- The **dimension** of a subset `A` of `Rⁿ`: the supremum of the dimensions of the cells contained
in `A` (van den Dries, Chapter 4, §1). If `R` is nonempty and densely ordered without endpoints,
then the empty set has dimension `⊥` (`TauCeti.OMinimalStructure.dim_empty`). -/
noncomputable def dim (S : OMinimalStructure R) {n : ℕ} (A : Set (Fin n → R)) : WithBot ℕ∞ :=
  ⨆ (d : ℕ) (C : Set (Fin n → R)) (_ : C ⊆ A) (_ : S.IsCell n d C), (d : WithBot ℕ∞)

section Order

variable {A B : Set (Fin n → R)}

/-- An upper bound for the dimension of `A` is a bound for the dimensions of the cells contained in
`A`. -/
theorem dim_le_iff {k : WithBot ℕ∞} :
    S.dim A ≤ k ↔
      ∀ (d : ℕ) (C : Set (Fin n → R)), C ⊆ A → S.IsCell n d C → (d : WithBot ℕ∞) ≤ k := by
  simp only [dim, iSup_le_iff]

/-- A set that contains a cell of dimension `d` has dimension at least `d`. -/
theorem IsCell.le_dim {C : Set (Fin n → R)} (h : S.IsCell n d C) (hC : C ⊆ A) :
    (d : WithBot ℕ∞) ≤ S.dim A :=
  dim_le_iff.1 le_rfl d C hC h

/-- Dimension is monotone. -/
@[gcongr]
theorem dim_mono (h : A ⊆ B) : S.dim A ≤ S.dim B :=
  dim_le_iff.2 fun _ _ hC hd => hd.le_dim (hC.trans h)

variable (S A) in
/-- A subset of `Rⁿ` has dimension at most `n`. -/
theorem dim_le : S.dim A ≤ n :=
  dim_le_iff.2 fun _ _ _ hd => mod_cast hd.dim_le

/-- The whole space `Rⁿ` has dimension `n`. -/
@[simp]
theorem dim_univ : S.dim (univ : Set (Fin n → R)) = n :=
  (S.dim_le _).antisymm ((S.isCell_univ n).le_dim subset_rfl)

/-- A set has dimension at least `d` exactly when it contains a cell of dimension at least `d`. -/
theorem natCast_le_dim_iff :
    (d : WithBot ℕ∞) ≤ S.dim A ↔ ∃ e ≥ d, ∃ C ⊆ A, S.IsCell n e C := by
  refine ⟨fun h => ?_, fun ⟨e, he, C, hC, h⟩ => le_trans (mod_cast he) (h.le_dim hC)⟩
  by_contra! hlt
  cases d with
  | zero =>
    have : S.dim A ≤ ⊥ := dim_le_iff.2 fun e C hC he => absurd he (hlt e e.zero_le C hC)
    exact absurd (h.trans this) (WithBot.bot_lt_coe _).not_ge
  | succ d =>
    have : S.dim A ≤ d := dim_le_iff.2 fun e C hC he => by
      by_contra! hde
      exact hlt e (mod_cast hde) C hC he
    exact absurd (h.trans this) (by exact_mod_cast d.lt_succ_self.not_ge)

/-- A nonempty set has dimension at least `0`. -/
theorem dim_nonneg (h : A.Nonempty) : 0 ≤ S.dim A :=
  h.elim fun a ha => mod_cast (S.isCell_singleton a).le_dim (singleton_subset_iff.2 ha)

/-- The dimension of a nonempty set is a natural number, and it is the dimension of a cell contained
in the set. -/
theorem exists_dim_eq_natCast (h : A.Nonempty) :
    ∃ d : ℕ, S.dim A = d ∧ ∃ C ⊆ A, S.IsCell n d C := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, S.dim A = d := by
    have h₀ : 0 ≤ S.dim A := dim_nonneg h
    have h₁ := S.dim_le A
    generalize S.dim A = x at h₀ h₁
    induction x with
    | bot => simp at h₀
    | coe x =>
      obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
        (WithBot.coe_le_coe.1 h₁))
      exact ⟨d, rfl⟩
  obtain ⟨e, he, C, hC, hCe⟩ := natCast_le_dim_iff.1 hd.ge
  obtain rfl : e = d := le_antisymm (mod_cast (hCe.le_dim hC).trans hd.le) he
  exact ⟨e, hd, C, hC, hCe⟩

end Order

section Images

variable [OrderTopology R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R]

omit [NoMinOrder R] [NoMaxOrder R] in
/-- The image of a map on a subset of `R⁰` is nowhere dense in `Rᵈ` for `d > 0`. -/
private theorem isNowhereDense_image_fin_zero [Nontrivial R] (hd : 0 < d)
    (f : (Fin 0 → R) → Fin d → R) (B : Set (Fin 0 → R)) (S : OMinimalStructure R) :
    IsNowhereDense (f '' B) :=
  ((S.isCell_singleton (f default)).isNowhereDense hd).mono <| by
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x default, mem_singleton_iff]

/-- **Definable maps do not raise dimension**, in its basic form: for `e < d`, the image of a
definable map from a subset of `Rᵉ` to `Rᵈ` is nowhere dense. -/
theorem DefinableMapOn.isNowhereDense_image {e : ℕ} (hed : e < d) {f : (Fin e → R) → Fin d → R}
    {B : Set (Fin e → R)} (hf : S.DefinableMapOn f B) : IsNowhereDense (f '' B) := by
  cases isEmpty_or_nonempty R
  · have := Fin.pos_iff_nonempty.1 (e.zero_le.trans_lt hed)
    simp [Set.eq_empty_of_isEmpty]
  induction e generalizing d with
  | zero => exact isNowhereDense_image_fin_zero hed f B S
  | succ e ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hed)
    have htail : S.DefinableMapOn (fun x => Fin.tail (f x)) B := by
      simpa only [Function.comp_def, Fin.tail_def] using
        (definableMapOn_precomp (S.definable_univ _) Fin.succ).comp hf (mapsTo_univ _ _)
    -- `W i` is the set of pairs `(x i, Fin.tail (f x))`.
    let W (i : Fin (e + 1)) : Set (Fin (d + 1) → R) :=
      (fun x => Fin.cons (x i) (Fin.tail (f x))) '' B
    have hW (i : Fin (e + 1)) : S.Definable (d + 1) (W i) :=
      ((OMinimalStructure.definableFunOn_apply hf.definable i).definableMapOn_finCons
        htail).definable_image
    -- Fixing the coordinate `x i`, the induction hypothesis applies.
    have hN (i : Fin (e + 1)) :
        IsNowhereDense {y : Fin d → R | {t | (Fin.cons t y : Fin (d + 1) → R) ∈ W i}.Infinite} := by
      refine (hW i).isNowhereDense_setOf_infinite fun t => ?_
      have hins :
          S.DefinableMapOn (fun x : Fin e → R => (i.insertNth t x : Fin (e + 1) → R)) univ := by
        refine (definableMapOn_iff_forall_definableFunOn (S.definable_univ e)).2
          (Fin.forall_iff_succAbove i |>.2 ⟨?_, fun j => ?_⟩)
        · simpa using definableFunOn_const (S.definable_univ e) t
        · simpa using OMinimalStructure.definableFunOn_apply (S.definable_univ e) j
      have hB := hins.definable_inter_preimage hf.definable
      refine (ih (Nat.lt_of_succ_lt_succ hed) (htail.comp (hins.mono hB inter_subset_left)
        fun _ hx => hx.2)).mono ?_
      rintro y ⟨x, hx, hxy⟩
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 hxy
      exact ⟨i.removeNth x, by simpa using hx, by simp⟩
    rw [hf.definable_image.isNowhereDense_iff]
    by_contra hne
    -- Near an interior point of the image there is a vertical line with infinitely many points of
    -- the image, whose preimages have finitely many values in each coordinate.
    obtain ⟨z, hz⟩ := ne_empty_iff_nonempty.1 hne
    have hU : IsOpen {y : Fin d → R | (Fin.cons (z 0) y : Fin (d + 1) → R) ∈ interior (f '' B)} :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨y, hy, hyN⟩ := (IsNowhereDense.iUnion hN).exists_mem_notMem hU
      ⟨Fin.tail z, by simpa using hz⟩
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_infinite] at hyN
    have hcont : Continuous fun t : R => (Fin.cons t y : Fin (d + 1) → R) := by fun_prop
    refine infinite_of_mem_nhds (z 0) (hcont.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 hy)) (((Finite.pi' hyN).image fun x => f x 0).subset ?_)
    rintro t ⟨x, hx, hxt⟩
    exact ⟨x, fun i => ⟨x, hx, by simp [hxt]⟩, by simp [hxt]⟩

variable [Nonempty R] {A B : Set (Fin n → R)}

/-- If a definable map sends `A` onto a subset of `Rᵈ` with nonempty interior, then `A` has
dimension at least `d`. -/
theorem DefinableMapOn.natCast_le_dim {f : (Fin n → R) → Fin d → R} (hf : S.DefinableMapOn f A)
    (h : (interior (f '' A)).Nonempty) : (d : WithBot ℕ∞) ≤ S.dim A := by
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hf.definable
  by_contra! hlt
  -- Otherwise the images of the cells contained in `A` are nowhere dense.
  have hcell : ∀ C ∈ {C ∈ 𝒟 | C ⊆ A}, IsNowhereDense (f '' C) := by
    rintro C ⟨hC, hCA⟩
    obtain ⟨e, he⟩ := h𝒟.exists_isCell hC
    obtain ⟨ι, -, -, -, g, hg, -, hgC⟩ := he.exists_isOpen_image_comp
    have hmaps : MapsTo g ((fun x => x ∘ ι) '' C) C := LeftInvOn.mapsTo hgC (surjOn_image _ _)
    refine (((hf.mono he.definable hCA).comp hg hmaps).isNowhereDense_image
      (by exact_mod_cast (he.le_dim hCA).trans_lt hlt)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, by simp [hgC x hx]⟩
  have hA : f '' A = ⋃ C ∈ (h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ A))).toFinset, f '' C := by
    conv_lhs => rw [← h𝒟.sUnion_sep_subset fun C hC => hsub C hC (), sUnion_eq_biUnion]
    simp [image_iUnion]
  have := IsNowhereDense.biUnion (u := (h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ A))).toFinset)
    (f := fun C => f '' C) (by simpa using hcell)
  rw [← hA, hf.definable_image.isNowhereDense_iff] at this
  exact h.ne_empty this

/-- **Definable maps do not raise dimension** (van den Dries, Chapter 4, (1.6)). -/
theorem dim_image_le {f : (Fin m → R) → Fin n → R} {A : Set (Fin m → R)}
    (hf : S.DefinableMapOn f A) : S.dim (f '' A) ≤ S.dim A := by
  refine dim_le_iff.2 fun d C hC hd => ?_
  obtain ⟨ι, -, -, hopen, -⟩ := hd.exists_isOpen_image_comp
  refine ((definableMapOn_precomp hf.definable_image ι).comp hf (mapsTo_image f A)).natCast_le_dim
    (((hd.nonempty.image _).mono (interior_maximal ?_ hopen)))
  rw [image_comp]
  exact image_mono hC

/-- **Invariance of dimension**: a definable map injective on `A` preserves the dimension of `A`
(van den Dries, Chapter 4, (1.3)). -/
theorem dim_image_of_injOn {f : (Fin m → R) → Fin n → R} {A : Set (Fin m → R)}
    (hf : S.DefinableMapOn f A) (hinj : InjOn f A) : S.dim (f '' A) = S.dim A := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_leftInvOn hinj
  refine (dim_image_le hf).antisymm ?_
  simpa [hgf.image_image] using dim_image_le hg

/-- A map that is definable and injective on `B` preserves the dimension of every subset of `B`,
definable or not. -/
theorem dim_image_of_subset_of_injOn {f : (Fin m → R) → Fin n → R} {A B : Set (Fin m → R)}
    (hf : S.DefinableMapOn f B) (hinj : InjOn f B) (hAB : A ⊆ B) : S.dim (f '' A) = S.dim A := by
  refine le_antisymm (dim_le_iff.2 fun d C hC hd => ?_) (dim_le_iff.2 fun d C hC hd => ?_)
  · have hCB : C = f '' (B ∩ f ⁻¹' C) := by
      rw [image_inter_preimage, inter_eq_right.2 (hC.trans (image_mono hAB))]
    have hsub : B ∩ f ⁻¹' C ⊆ A := by
      rintro x ⟨hx, hxC⟩
      obtain ⟨y, hy, hyx⟩ := hC hxC
      exact hinj (hAB hy) hx hyx ▸ hy
    have hdef := hf.definable_inter_preimage hd.definable
    refine (hd.le_dim subset_rfl).trans (le_trans ?_ (dim_mono hsub))
    conv_lhs => rw [hCB]
    exact dim_image_le (hf.mono hdef inter_subset_left)
  · have hCB := hC.trans hAB
    calc (d : WithBot ℕ∞) ≤ S.dim C := hd.le_dim subset_rfl
      _ = S.dim (f '' C) := (dim_image_of_injOn (hf.mono hd.definable hCB) (hinj.mono hCB)).symm
      _ ≤ S.dim (f '' A) := dim_mono (image_mono hC)

/-- Changes of coordinates `x ↦ x ∘ κ` with `κ` surjective, such as permutations of the coordinates,
preserve dimension. -/
theorem dim_image_comp_of_surjective {κ : Fin m → Fin n} (hκ : Function.Surjective κ)
    (A : Set (Fin n → R)) : S.dim ((fun x => x ∘ κ) '' A) = S.dim A :=
  dim_image_of_subset_of_injOn (definableMapOn_precomp (S.definable_univ n) κ)
    hκ.injective_comp_right.injOn (subset_univ A)

/-- Coordinate projections do not raise the dimension of a definable set. -/
theorem Definable.dim_image_comp_le (hA : S.Definable n A) (ι : Fin m → Fin n) :
    S.dim ((fun x => x ∘ ι) '' A) ≤ S.dim A :=
  dim_image_le (definableMapOn_precomp hA ι)

/-- A cell of dimension `d` has dimension `d` as a definable set. -/
theorem IsCell.dim_eq {C : Set (Fin n → R)} (h : S.IsCell n d C) : S.dim C = d := by
  obtain ⟨ι, -, -, -, g, hg, -, hgC⟩ := h.exists_isOpen_image_comp
  refine le_antisymm ?_ (h.le_dim subset_rfl)
  have hC : g '' ((fun x => x ∘ ι) '' C) = C := LeftInvOn.image_image hgC
  exact (hC ▸ dim_image_le hg).trans (S.dim_le _)

/-- A point has dimension `0`. -/
@[simp]
theorem dim_singleton (a : Fin n → R) : S.dim {a} = 0 :=
  mod_cast (S.isCell_singleton a).dim_eq

omit [OrderTopology R] in
/-- The empty set has dimension `⊥`. -/
@[simp]
theorem dim_empty : S.dim (∅ : Set (Fin n → R)) = ⊥ :=
  le_bot_iff.1 <| dim_le_iff.2 fun _ _ hC hd => absurd (subset_empty_iff.1 hC) hd.nonempty.ne_empty

omit [OrderTopology R] in
/-- A set has dimension `⊥` exactly when it is empty. -/
@[simp]
theorem dim_eq_bot_iff : S.dim A = ⊥ ↔ A = ∅ := by
  refine ⟨fun h => not_nonempty_iff_eq_empty.1 fun hA => ?_, fun h => h ▸ dim_empty⟩
  simpa [h] using dim_nonneg (S := S) hA

omit [OrderTopology R] in
/-- A set has dimension different from `⊥` exactly when it is nonempty. -/
theorem dim_ne_bot_iff : S.dim A ≠ ⊥ ↔ A.Nonempty :=
  dim_eq_bot_iff.not.trans ne_empty_iff_nonempty

/-- **Dimension of unions**: the dimension of the union of a definable set and any other set is the
larger of their dimensions. -/
theorem dim_union (hA : S.Definable n A) (B : Set (Fin n → R)) :
    S.dim (A ∪ B) = max (S.dim A) (S.dim B) := by
  refine le_antisymm (dim_le_iff.2 fun d C hC hd => ?_)
    (max_le (dim_mono subset_union_left) (dim_mono subset_union_right))
  -- One of the two parts of a cell `C` has a projection with nonempty interior.
  obtain ⟨ι, -, -, hopen, -⟩ := hd.exists_isOpen_image_comp
  have hCA := definableMapOn_precomp (hd.definable.inter hA) ι
  have hCB := definableMapOn_precomp (hd.definable.diff hA) ι
  have h : ¬ (IsNowhereDense ((· ∘ ι) '' (C ∩ A)) ∧ IsNowhereDense ((· ∘ ι) '' (C \ A))) := by
    rintro ⟨h₁, h₂⟩
    have h := h₁.union h₂
    rw [← image_union, inter_union_sdiff] at h
    obtain ⟨x, hx, hx'⟩ := h.exists_mem_notMem hopen (hd.nonempty.image _)
    exact hx' hx
  rw [hCA.definable_image.isNowhereDense_iff, hCB.definable_image.isNowhereDense_iff,
    not_and_or, ← ne_eq, ← ne_eq, ne_empty_iff_nonempty, ne_empty_iff_nonempty] at h
  refine h.elim (fun h => le_max_of_le_left ?_) fun h => le_max_of_le_right ?_
  · exact (hCA.natCast_le_dim h).trans (dim_mono inter_subset_right)
  · exact (hCB.natCast_le_dim h).trans (dim_mono fun x hx => (hC hx.1).resolve_left hx.2)

/-- The dimension of a finite union of definable sets is the largest of their dimensions. -/
theorem dim_biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set (Fin n → R)}
    (hs : ∀ i ∈ I, S.Definable n (s i)) : S.dim (⋃ i ∈ I, s i) = ⨆ i ∈ I, S.dim (s i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [biUnion_insert, iSup_insert, dim_union (hs _ (mem_insert _ _)),
      ih fun i hi => hs i (mem_insert_of_mem _ hi)]

/-- A nonempty finite union of definable sets has the dimension of one of them. -/
theorem exists_dim_biUnion_eq {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set (Fin n → R)}
    (hs : ∀ i ∈ I, S.Definable n (s i)) (hne : I.Nonempty) :
    ∃ i ∈ I, S.dim (⋃ i ∈ I, s i) = S.dim (s i) := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image I (fun i => S.dim (s i)) hI hne
  exact ⟨i, hi, (dim_biUnion hI hs).trans_le (iSup₂_le hmax) |>.antisymm
    (dim_mono (subset_biUnion_of_mem hi))⟩

/-- **Dimension from a cell decomposition**: if each cell of a decomposition is contained in `A` or
disjoint from `A`, then the dimension of `A` is the largest dimension of the cells of the
decomposition contained in `A`. -/
theorem dim_eq_iSup_of_isCellDecomposition {𝒟 : Set (Set (Fin n → R))}
    (h𝒟 : S.IsCellDecomposition n 𝒟) (hA : ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A) :
    S.dim A = ⨆ (C ∈ 𝒟) (_ : C ⊆ A) (d : ℕ) (_ : S.IsCell n d C), (d : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup₂_le fun C _ => iSup₂_le fun hC d => iSup_le fun hd => hd.le_dim hC)
  conv_lhs => rw [← h𝒟.sUnion_sep_subset hA, sUnion_eq_biUnion]
  rw [dim_biUnion (h𝒟.finite.subset (sep_subset _ _)) fun C hC => h𝒟.definable hC.1]
  refine iSup₂_le fun C hC => ?_
  obtain ⟨d, hd⟩ := h𝒟.exists_isCell hC.1
  exact hd.dim_eq.le.trans (le_iSup₂_of_le C hC.1 (le_iSup₂_of_le hC.2 d (le_iSup_of_le hd le_rfl)))

/-- A subset of `Rⁿ` has dimension `n` exactly when its interior is nonempty. -/
theorem dim_eq_iff_nonempty_interior : S.dim A = n ↔ (interior A).Nonempty := by
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ => (S.dim_le A).antisymm ?_⟩
  · obtain ⟨e, he, C, hC, hCe⟩ := natCast_le_dim_iff.1 h.ge
    obtain rfl : e = n := hCe.dim_le.antisymm he
    exact hCe.nonempty.mono (interior_maximal hC hCe.isOpen)
  · obtain ⟨t, ht, htdef, htA⟩ :=
      S.exists_mem_nhds_definable_subset (mem_interior_iff_mem_nhds.1 hz)
    refine le_trans ((definableMapOn_precomp htdef id).natCast_le_dim ⟨z, ?_⟩) (dim_mono htA)
    simpa using mem_interior_iff_mem_nhds.2 ht

/-- A nonempty finite set has dimension `0`. -/
theorem dim_eq_zero_of_finite (hA : A.Finite) (hne : A.Nonempty) : S.dim A = 0 := by
  refine le_antisymm ?_ (dim_nonneg hne)
  rw [← biUnion_of_singleton A, dim_biUnion hA fun a _ => S.definable_singleton a]
  exact iSup₂_le fun a _ => (dim_singleton a).le

end Images

end TauCeti.OMinimalStructure
