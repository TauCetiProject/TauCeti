/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Basis.Nesting
public import TauCeti.Algebra.Lie.Filtration.Basic
public import TauCeti.LinearAlgebra.Basis.Filtration

/-!
# Bases adapted to a filtration of a Lie algebra

A basis `e` of a Lie algebra `L` with weights `ω` is *adapted* to a natural-number filtration `F`
(`TauCeti.LieFiltration.IsAdapted`) when every weight is positive and each layer `F j`, `j ≥ 1`, is
spanned by the basis vectors of weight at least `j`. Equivalently, `x ∈ F j` exactly when the
coordinates of `x` of weight less than `j` vanish (`TauCeti.LieFiltration.isAdapted_iff`). Such
bases are the coordinates in which the polynomial sequences and Mal'cev coordinates of filtered
nilmanifolds are written down, following Green and Tao.

## Main results

* `TauCeti.LieFiltration.IsAdapted.repr_lie_eq_zero_of_lt`: in an adapted basis, the coordinate of
  `⁅e i, e j⁆` at `e l` vanishes unless `ω i + ω j ≤ ω l`.
* `TauCeti.LieFiltration.IsAdapted.isNesting`: an adapted basis with monotone weights has the
  nesting property `Module.Basis.IsNesting`.
* `TauCeti.LieFiltration.exists_isAdapted_isNesting`: a filtration of a finite-dimensional Lie
  algebra over a field with `F 1 = L` and `F (s + 1) = 0` has an adapted basis indexed by
  `Fin (finrank K L)`, with monotone weights in `[1, s]`; it has the nesting property.
* `TauCeti.LieFiltration.exists_isAdapted_isNesting_of_span_inter`: if moreover every layer is
  spanned by the vectors of a set `S` it contains, the adapted nesting basis can be drawn from `S`,
  for instance from the integer vectors of bounded size in a reference basis over `ℚ`.
* `TauCeti.exists_basis_weight_lowerCentralSeries`: a finite-dimensional nilpotent Lie algebra
  has a basis with positive bounded weights describing every term of the lower central series by
  coordinate vanishing, so brackets of basis vectors have no coordinates below the sum of their
  weights. This is the weight bound needed to straighten PBW monomials without lowering weight,
  and to construct finite weighted enveloping-algebra quotients.

## References

* B. Green and T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. 175 (2012), Appendix A.
* B. Green, T. Tao and T. Ziegler, *An inverse theorem for the Gowers U^{s+1}[N]-norm*,
  Ann. of Math. 176 (2012), §6.
-/

public section

open Module Set Submodule

namespace TauCeti

namespace LieFiltration

variable {ι R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A basis `e` with weights `ω` is *adapted* to a natural-number filtration `F` when every weight
is positive and, for `j ≥ 1`, the layer `F j` is spanned by the basis vectors `e i` with
`j ≤ ω i`. -/
structure IsAdapted (F : LieFiltration ℕ R L) (e : Basis ι R L) (ω : ι → ℕ) : Prop where
  /-- Every weight is positive. -/
  one_le : ∀ i, 1 ≤ ω i
  /-- For `j ≥ 1`, the layer `F j` is spanned by the basis vectors of weight at least `j`. -/
  layer_eq_span : ∀ j, 1 ≤ j → F.layer j = span R (e '' {i | j ≤ ω i})

variable {F : LieFiltration ℕ R L} {e : Basis ι R L} {ω : ι → ℕ}

/-- The degree-one layer of a filtration with an adapted basis is the whole Lie algebra. -/
theorem IsAdapted.layer_one_eq_top (h : F.IsAdapted e ω) : F.layer 1 = ⊤ := by
  have huniv : {i | 1 ≤ ω i} = univ := eq_univ_of_forall h.one_le
  rw [h.layer_eq_span 1 le_rfl, huniv, image_univ, e.span_eq]

/-- In an adapted basis, `x` lies in the layer `F j` exactly when its coordinates of weight less
than `j` vanish. -/
theorem IsAdapted.mem_layer_iff (h : F.IsAdapted e ω) {j : ℕ} {x : L} :
    x ∈ F.layer j ↔ ∀ i, ω i < j → e.repr x i = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [F.layer_zero_eq_top_of_layer_one_eq_top h.layer_one_eq_top]
  · simp only [h.layer_eq_span j hj, e.mem_span_image_iff_repr_eq_zero, mem_ofPred_eq, not_le]

/-- A basis with positive weights is adapted to `F` exactly when each layer `F j` consists of the
vectors whose coordinates of weight less than `j` vanish. -/
theorem isAdapted_iff :
    F.IsAdapted e ω ↔
      (∀ i, 1 ≤ ω i) ∧ ∀ j (x : L), x ∈ F.layer j ↔ ∀ i, ω i < j → e.repr x i = 0 := by
  refine ⟨fun h ↦ ⟨h.one_le, fun _ _ ↦ h.mem_layer_iff⟩, fun ⟨hω, hmem⟩ ↦ ⟨hω, fun j _ ↦ ?_⟩⟩
  ext x
  simp only [hmem, e.mem_span_image_iff_repr_eq_zero, mem_ofPred_eq, not_le]

/-- Each basis vector of an adapted basis lies in the layer of its weight. -/
theorem IsAdapted.basis_mem_layer (h : F.IsAdapted e ω) (i : ι) : e i ∈ F.layer (ω i) := by
  rw [h.layer_eq_span _ (h.one_le i)]
  exact subset_span ⟨i, by simp, rfl⟩

/-- In an adapted basis, the bracket `⁅e i, e j⁆` has no coordinate of weight less than
`ω i + ω j`. -/
theorem IsAdapted.repr_lie_eq_zero_of_lt (h : F.IsAdapted e ω) {i j l : ι}
    (hl : ω l < ω i + ω j) : e.repr ⁅e i, e j⁆ l = 0 :=
  h.mem_layer_iff.mp (F.lie_mem (h.basis_mem_layer i) (h.basis_mem_layer j)) l hl

/-- Over a nontrivial ring, a filtration with an adapted basis vanishes in degree `s + 1` exactly
when every weight is at most `s`. -/
theorem IsAdapted.layer_succ_eq_bot_iff [Nontrivial R] (h : F.IsAdapted e ω) {s : ℕ} :
    F.layer (s + 1) = ⊥ ↔ ∀ i, ω i ≤ s := by
  rw [h.layer_eq_span _ (Nat.le_add_left 1 s), span_eq_bot]
  refine ⟨fun hs i ↦ not_lt.mp fun hi ↦ e.ne_zero i (hs _ ⟨i, hi, rfl⟩), ?_⟩
  rintro hω _ ⟨i, hi, rfl⟩
  exact absurd (hω i) (not_le.mpr hi)

/-- An adapted basis whose weights are monotone in the index has the nesting property. -/
theorem IsAdapted.isNesting [LinearOrder ι] (h : F.IsAdapted e ω) (hω : Monotone ω) :
    e.IsNesting :=
  Basis.isNesting_iff.mpr fun i _ _ hl ↦
    h.repr_lie_eq_zero_of_lt (lt_add_of_pos_of_le (h.one_le i) (hω hl))

/-- **Adapted nesting bases drawn from a spanning set.** Let `F` be a filtration of a
finite-dimensional Lie algebra over a field with `F 1 = L` and `F (s + 1) = 0`, and let `S` be a
set such that every layer `F j`, `j ≥ 1`, is spanned by the vectors of `S` it contains. Then `S`
contains an adapted basis indexed by `Fin (finrank K L)`, with monotone weights at most `s`; such
a basis has the nesting property. -/
theorem exists_isAdapted_isNesting_of_span_inter {K : Type*} [Field K] [LieAlgebra K L]
    [FiniteDimensional K L] (F : LieFiltration ℕ K L) {s : ℕ} (h1 : F.layer 1 = ⊤)
    (hs : F.layer (s + 1) = ⊥) {S : Set L} (hS : ∀ j, 1 ≤ j → span K (S ∩ F.layer j) = F.layer j) :
    ∃ (e : Basis (Fin (finrank K L)) K L) (ω : Fin (finrank K L) → ℕ),
      (∀ i, e i ∈ S) ∧ Monotone ω ∧ (∀ i, ω i ≤ s) ∧ F.IsAdapted e ω ∧ e.IsNesting := by
  -- A basis drawn from `S` adapted to the shifted filtration `k ↦ F (k + 1)`.
  obtain ⟨e, ω, heS, hω, hωs, hmem⟩ := exists_basis_weight_of_antitone_of_span_inter
    (fun k ↦ F.layer (k + 1)) (fun _ _ hk ↦ F.antitone (Nat.add_le_add_right hk 1)) h1 s hs S
    (fun k ↦ hS (k + 1) (Nat.le_add_left 1 k))
  have hadapted : F.IsAdapted e ω := by
    refine isAdapted_iff.mpr ⟨fun i ↦ (hωs i).1, fun j x ↦ ?_⟩
    rcases j with _ | k
    · simp [F.layer_zero_eq_top_of_layer_one_eq_top h1]
    · simpa only [Nat.lt_succ_iff] using hmem k x
  exact ⟨e, ω, heS, hω, fun i ↦ (hωs i).2, hadapted, hadapted.isNesting hω⟩

/-- A filtration of a finite-dimensional Lie algebra over a field with full degree-one layer and
`F (s + 1) = 0` has an adapted basis indexed by `Fin (finrank K L)`, with monotone weights at
most `s`; such a basis has the nesting property. -/
theorem exists_isAdapted_isNesting {K : Type*} [Field K] [LieAlgebra K L] [FiniteDimensional K L]
    (F : LieFiltration ℕ K L) {s : ℕ} (h1 : F.layer 1 = ⊤) (hs : F.layer (s + 1) = ⊥) :
    ∃ (e : Basis (Fin (finrank K L)) K L) (ω : Fin (finrank K L) → ℕ),
      Monotone ω ∧ (∀ i, ω i ≤ s) ∧ F.IsAdapted e ω ∧ e.IsNesting := by
  obtain ⟨e, ω, -, hω⟩ := exists_isAdapted_isNesting_of_span_inter F h1 hs (S := Set.univ)
    (by simp)
  exact ⟨e, ω, hω⟩

end LieFiltration

section LowerCentralSeries

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieRing.IsNilpotent L]

open LieModule

/-- Every finite-dimensional nilpotent Lie algebra has a finite ordered basis with positive
bounded lower-central weights. Each central-series term is described exactly by coordinate
vanishing, and brackets of basis vectors have no coordinates below the sum of their weights. -/
theorem exists_basis_weight_lowerCentralSeries :
    ∃ (N : ℕ) (b : Basis (Fin (Module.finrank K L)) K L)
      (w : Fin (Module.finrank K L) → ℕ),
      (∀ i, 0 < w i ∧ w i ≤ N) ∧
      (∀ k x, x ∈ lowerCentralSeries K L L k ↔ ∀ i, w i ≤ k → b.repr x i = 0) ∧
      ∀ i j k, w k < w i + w j → b.repr ⁅b i, b j⁆ k = 0 := by
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent K L L
  -- An adapted basis for the lower central filtration, whose layer `k + 1` is `C k`.
  obtain ⟨b, w, -, hwN, hadapted, -⟩ := LieFiltration.exists_isAdapted_isNesting
    (LieFiltration.lowerCentral K L) (s := N) (by simp) (by simp [hN])
  refine ⟨N, b, w, fun i ↦ ⟨hadapted.one_le i, hwN i⟩, fun k x ↦ ?_,
    fun _ _ _ hk ↦ hadapted.repr_lie_eq_zero_of_lt hk⟩
  simpa [Nat.lt_add_one_iff] using hadapted.mem_layer_iff (j := k + 1) (x := x)

end LowerCentralSeries

end TauCeti
