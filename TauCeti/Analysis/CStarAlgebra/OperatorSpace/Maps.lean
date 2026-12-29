/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Basic

/-!
# Complete contractions, complete isometries and complete quotient maps

A linear map between operator spaces is a **complete contraction** when it does not increase the
norms of matrices, applied entrywise, a **complete isometry** when it preserves them, and a
**complete quotient map** when it maps the open unit ball of every matrix level onto the open unit
ball. It is enough to test square matrices, since a rectangular matrix can be completed by zeros
to a square one.

A C⋆-algebra is an operator space (`TauCeti.OperatorSpace.instCStarAlgebra`), so these are also
the complete contractions and complete isometries between C⋆-algebras; there they are tested on
the C⋆-norms of `CStarMatrix` (`LinearMap.isCompleteContraction_iff_norm_map_le`).

Every surjective star homomorphism of C⋆-algebras and the quotient map of an operator space by a
closed subspace are complete quotient maps.

## Main declarations

* `LinearMap.IsCompleteContraction`, `LinearMap.IsCompleteIsometry`.
* `LinearMap.IsCompleteContraction.matrixNorm_map_le`,
  `LinearMap.IsCompleteIsometry.matrixNorm_map`: the defining bounds for matrices over any finite
  index types; `norm_apply_le`, `norm_apply` and `LinearMap.IsCompleteIsometry.isometry` give the
  level-one consequences.
* `LinearMap.IsCompleteContraction.comp`, `LinearMap.IsCompleteIsometry.comp`: both classes are
  closed under composition and contain the identity.
* `LinearMap.IsCompleteIsometry.isCompleteContraction_comp_iff`,
  `LinearMap.IsCompleteIsometry.isCompleteIsometry_comp_iff`: for a complete isometry `v`, the
  composite `v ∘ₗ u` is a complete contraction, or a complete isometry, if and only if `u` is.
* `LinearMap.isCompleteContraction_iff_square`, `LinearMap.isCompleteIsometry_iff_square`: it is
  enough to test square matrices.
* `TauCeti.OperatorSpace.ext_of_square`: an operator space structure is determined by the norms of
  square matrices.
* `LinearMap.IsCompleteQuotient`: complete quotient maps; they are complete contractions
  (`LinearMap.IsCompleteQuotient.isCompleteContraction`), closed under composition, contain the
  identity, and may be tested on square matrices (`LinearMap.isCompleteQuotient_iff_square`).
* `LinearMap.IsCompleteQuotient.of_isCompleteContraction_of_exists_map_eq`: a complete
  contraction whose square amplifications lift the open unit ball is a complete quotient map.
* `LinearMap.IsCompleteQuotient.exists_map_eq`: a complete quotient map lifts open balls of
  matrices over any finite index types; `LinearMap.IsCompleteQuotient.exists_apply_eq` and
  `LinearMap.IsCompleteQuotient.surjective` give the level-one consequences.
* `LinearMap.IsCompleteQuotient.isCompleteContraction_comp_iff`,
  `LinearMap.IsCompleteQuotient.isCompleteQuotient_comp_iff`: for a complete quotient map `u`, the
  composite `v ∘ₗ u` is a complete contraction, or a complete quotient map, if and only if `v` is.

## References

* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §1.1, §1.2, §2.2 and §2.4.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 2.
-/

public section

open Matrix TauCeti.OperatorSpace

namespace LinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [sE : TauCeti.OperatorSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [sF : TauCeti.OperatorSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [TauCeti.OperatorSpace G]
  {m n : Type*} [Fintype m] [Fintype n]

/-- A linear map between operator spaces is a **complete contraction** when, applied entrywise,
it does not increase the norm of any rectangular matrix. -/
def IsCompleteContraction (u : E →ₗ[ℂ] F) : Prop :=
  ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x

/-- A linear map between operator spaces is a **complete isometry** when, applied entrywise, it
preserves the norm of every rectangular matrix. -/
def IsCompleteIsometry (u : E →ₗ[ℂ] F) : Prop :=
  ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) = matrixNorm x

theorem isCompleteContraction_def {u : E →ₗ[ℂ] F} : IsCompleteContraction u ↔
    ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x :=
  (Iff.rfl)

theorem isCompleteIsometry_def {u : E →ₗ[ℂ] F} : IsCompleteIsometry u ↔
    ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E), matrixNorm (x.map u) = matrixNorm x :=
  (Iff.rfl)

/-- A complete contraction does not increase the norms of matrices over any finite index
types. -/
theorem IsCompleteContraction.matrixNorm_map_le {u : E →ₗ[ℂ] F} (hu : IsCompleteContraction u)
    (x : Matrix m n E) : matrixNorm (x.map u) ≤ matrixNorm x := by
  simpa [← submatrix_map] using
    hu _ _ (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

/-- A complete isometry preserves the norms of matrices over any finite index types. -/
theorem IsCompleteIsometry.matrixNorm_map {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u)
    (x : Matrix m n E) : matrixNorm (x.map u) = matrixNorm x := by
  simpa [← submatrix_map] using
    hu _ _ (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

/-- A complete contraction is contractive. -/
theorem IsCompleteContraction.norm_apply_le {u : E →ₗ[ℂ] F} (hu : IsCompleteContraction u)
    (a : E) : ‖u a‖ ≤ ‖a‖ := by
  simpa using hu 1 1 (of fun _ _ ↦ a)

/-- A complete isometry is isometric. -/
theorem IsCompleteIsometry.norm_apply {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) (a : E) :
    ‖u a‖ = ‖a‖ := by
  simpa using hu 1 1 (of fun _ _ ↦ a)

/-- A complete isometry is an isometry. -/
theorem IsCompleteIsometry.isometry {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) : Isometry u :=
  AddMonoidHomClass.isometry_of_norm u hu.norm_apply

/-- A complete isometry is a complete contraction. -/
@[grind →]
theorem IsCompleteIsometry.isCompleteContraction {u : E →ₗ[ℂ] F} (hu : IsCompleteIsometry u) :
    IsCompleteContraction u := fun m n x ↦ (hu m n x).le

/-- The identity map is a complete isometry. -/
@[simp, grind .]
theorem isCompleteIsometry_id : IsCompleteIsometry (LinearMap.id : E →ₗ[ℂ] E) :=
  fun m n x ↦ by simp

/-- The identity map is a complete contraction. -/
@[simp, grind .]
theorem isCompleteContraction_id : IsCompleteContraction (LinearMap.id : E →ₗ[ℂ] E) :=
  isCompleteIsometry_id.isCompleteContraction

/-- The composite of complete contractions is a complete contraction. -/
@[grind ←]
theorem IsCompleteContraction.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteContraction v) (hu : IsCompleteContraction u) :
    IsCompleteContraction (v ∘ₗ u) := fun m n x ↦ by
  rw [coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

/-- The composite of complete isometries is a complete isometry. -/
@[grind ←]
theorem IsCompleteIsometry.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteIsometry v) (hu : IsCompleteIsometry u) :
    IsCompleteIsometry (v ∘ₗ u) := fun m n x ↦ by
  rw [coe_comp, ← Matrix.map_map]
  exact (hv m n _).trans (hu m n x)

/-- Complete contractivity of `u` may be tested after composing with a complete isometry `v`. -/
theorem IsCompleteIsometry.isCompleteContraction_comp_iff {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteIsometry v) : IsCompleteContraction (v ∘ₗ u) ↔ IsCompleteContraction u :=
  forall₃_congr fun m n x ↦ by rw [coe_comp, ← Matrix.map_map, hv]

/-- Complete isometry of `u` may be tested after composing with a complete isometry `v`. -/
theorem IsCompleteIsometry.isCompleteIsometry_comp_iff {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteIsometry v) : IsCompleteIsometry (v ∘ₗ u) ↔ IsCompleteIsometry u :=
  forall₃_congr fun m n x ↦ by rw [coe_comp, ← Matrix.map_map, hv]

/-- Completing a rectangular matrix by zeros gives a square matrix with the same norm, also after
applying any linear map entrywise, of which the original matrix is a submatrix. -/
private theorem exists_square {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    ∃ y : Matrix (Fin (m + n)) (Fin (m + n)) E, matrixNorm y = matrixNorm x ∧
      (∀ u : E →ₗ[ℂ] F, matrixNorm (y.map u) = matrixNorm (x.map u)) ∧
      ∃ (r : Fin m → Fin (m + n)) (c : Fin n → Fin (m + n)), r.Injective ∧ c.Injective ∧
        y.submatrix r c = x := by
  let f := (finCongr (add_comm m n)).trans finSumFinEquiv.symm
  refine ⟨(fromBlocks x 0 0 (0 : Matrix (Fin n) (Fin m) E)).submatrix finSumFinEquiv.symm f, ?_,
    fun u ↦ ?_, finSumFinEquiv ∘ Sum.inl, f.symm ∘ Sum.inl,
    finSumFinEquiv.injective.comp Sum.inl_injective, f.symm.injective.comp Sum.inl_injective, ?_⟩
  · rw [matrixNorm_submatrix_equiv]
    simp
  · rw [← submatrix_map, matrixNorm_submatrix_equiv, fromBlocks_map]
    simp [Matrix.map_zero _ (map_zero u)]
  · ext i j
    simp

/-- Complete contractivity may be tested on square matrices. -/
theorem isCompleteContraction_iff_square {u : E →ₗ[ℂ] F} : IsCompleteContraction u ↔
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E), matrixNorm (x.map u) ≤ matrixNorm x := by
  refine ⟨fun h n ↦ h n n, fun h m n x ↦ ?_⟩
  obtain ⟨y, hy, hyu, -⟩ := exists_square (F := F) x
  rw [← hy, ← hyu]
  exact h _ y

/-- Complete isometry may be tested on square matrices. -/
theorem isCompleteIsometry_iff_square {u : E →ₗ[ℂ] F} : IsCompleteIsometry u ↔
    ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E), matrixNorm (x.map u) = matrixNorm x := by
  refine ⟨fun h n ↦ h n n, fun h m n x ↦ ?_⟩
  obtain ⟨y, hy, hyu, -⟩ := exists_square (F := F) x
  rw [← hy, ← hyu]
  exact h _ y

/-- An operator space structure is determined by the norms of square matrices. -/
theorem _root_.TauCeti.OperatorSpace.ext_of_square {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s t : TauCeti.OperatorSpace E}
    (h : ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) E), s.matrixNorm x = t.matrixNorm x) : s = t := by
  -- The identity from `E` with the structure `t` to `E` with the structure `s`.
  have key := (isCompleteIsometry_iff_square (sE := t) (sF := s) (u := .id)).2 fun n x ↦ by
    simpa using h n x
  ext m n x
  rw [← s.matrixNorm_fin, ← t.matrixNorm_fin]
  simpa using key.matrixNorm_map (sE := t) (sF := s) x

/-- If, applied entrywise, a linear map sends the open unit ball of one matrix level onto that of
the target, it does not increase the norms at that level. -/
private theorem matrixNorm_map_le_of_image_eq {u : E →ₗ[ℂ] F}
    (h : (fun x : Matrix m n E ↦ x.map u) '' {x | matrixNorm x < 1} = {y | matrixNorm y < 1})
    (x : Matrix m n E) : matrixNorm (x.map u) ≤ matrixNorm x := by
  refine le_of_forall_gt fun t ht ↦ ?_
  have ht₀ : 0 < t := (matrixNorm_nonneg x).trans_lt ht
  have key (r : ℝ) : ‖(t⁻¹ : ℂ)‖ * r < 1 ↔ r < t := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht₀.le, inv_mul_lt_one₀ ht₀]
  have hx : (t⁻¹ : ℂ) • x ∈ {x : Matrix m n E | matrixNorm x < 1} := by
    rwa [Set.mem_ofPred_eq, matrixNorm_smul, key]
  have hmem := h ▸ Set.mem_image_of_mem (fun y : Matrix m n E ↦ y.map u) hx
  rwa [Set.mem_ofPred_eq, ← mapMatrix_apply, map_smul, mapMatrix_apply, matrixNorm_smul,
    key] at hmem

/-- A linear map between operator spaces is a **complete quotient map** when, applied entrywise,
it maps the open unit ball of every rectangular matrix level of `E` onto that of `F`. -/
def IsCompleteQuotient (u : E →ₗ[ℂ] F) : Prop :=
  ∀ m n : ℕ, (fun x : Matrix (Fin m) (Fin n) E ↦ x.map u) '' {x | matrixNorm x < 1} =
    {y | matrixNorm y < 1}

theorem isCompleteQuotient_def {u : E →ₗ[ℂ] F} : IsCompleteQuotient u ↔
    ∀ m n : ℕ, (fun x : Matrix (Fin m) (Fin n) E ↦ x.map u) '' {x | matrixNorm x < 1} =
      {y | matrixNorm y < 1} :=
  (Iff.rfl)

/-- A complete quotient map is a complete contraction. -/
@[grind →]
theorem IsCompleteQuotient.isCompleteContraction {u : E →ₗ[ℂ] F} (hu : IsCompleteQuotient u) :
    IsCompleteContraction u := fun m n ↦ matrixNorm_map_le_of_image_eq (hu m n)

/-- A complete contraction whose square amplifications lift the open unit ball is a complete
quotient map. -/
theorem IsCompleteQuotient.of_isCompleteContraction_of_exists_map_eq {u : E →ₗ[ℂ] F}
    (hle : IsCompleteContraction u)
    (hlift : ∀ (n : ℕ) (y : Matrix (Fin n) (Fin n) F), matrixNorm y < 1 →
      ∃ x : Matrix (Fin n) (Fin n) E, x.map u = y ∧ matrixNorm x < 1) :
    IsCompleteQuotient u := fun m n ↦ by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hle m n x).trans_lt hx, fun hy ↦ ?_⟩
  obtain ⟨z, hz, -, r, c, hr, hc, rfl⟩ := exists_square (F := F) y
  obtain ⟨x, hxz, hx⟩ := hlift _ z (hz.trans_lt hy)
  exact ⟨x.submatrix r c, (matrixNorm_submatrix_le x hr hc).trans_lt hx, by
    rw [← submatrix_map, hxz]⟩

/-- Being a complete quotient map may be tested on square matrices. -/
theorem isCompleteQuotient_iff_square {u : E →ₗ[ℂ] F} : IsCompleteQuotient u ↔
    ∀ n : ℕ, (fun x : Matrix (Fin n) (Fin n) E ↦ x.map u) '' {x | matrixNorm x < 1} =
      {y | matrixNorm y < 1} := by
  refine ⟨fun h n ↦ h n n, fun h ↦ .of_isCompleteContraction_of_exists_map_eq
    (isCompleteContraction_iff_square.2 fun n ↦ matrixNorm_map_le_of_image_eq (h n))
    fun n y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := (h n).symm ▸ (show y ∈ {y | matrixNorm y < 1} from hy)
  exact ⟨x, hxy, hx⟩

/-- A complete quotient map lifts open balls: a matrix over `F` of norm less than `c`, over any
finite index types, is the entrywise image of a matrix over `E` of norm less than `c`. -/
theorem IsCompleteQuotient.exists_map_eq {u : E →ₗ[ℂ] F} (hu : IsCompleteQuotient u)
    {y : Matrix m n F} {c : ℝ} (hy : matrixNorm y < c) :
    ∃ x : Matrix m n E, x.map u = y ∧ matrixNorm x < c := by
  have hc : 0 < c := (matrixNorm_nonneg y).trans_lt hy
  have hnorm : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  let e := Fintype.equivFin m
  let f := Fintype.equivFin n
  have hmem : (c⁻¹ : ℂ) • y.submatrix e.symm f.symm ∈ {y : Matrix _ _ F | matrixNorm y < 1} := by
    rwa [Set.mem_ofPred_eq, matrixNorm_smul, matrixNorm_submatrix_equiv, norm_inv, hnorm,
      inv_mul_lt_one₀ hc]
  rw [← hu] at hmem
  obtain ⟨x, hx, hxy : x.map u = _⟩ := hmem
  refine ⟨(c : ℂ) • x.submatrix e f, ?_, ?_⟩
  · rw [← mapMatrix_apply, map_smul, mapMatrix_apply, ← submatrix_map, hxy]
    ext i j
    simp [smul_smul, hc.ne']
  · rw [matrixNorm_smul, matrixNorm_submatrix_equiv, hnorm]
    exact mul_lt_of_lt_one_right hc hx

/-- A complete quotient map lifts open balls at level one: an element of norm less than `c` is the
image of an element of norm less than `c`. -/
theorem IsCompleteQuotient.exists_apply_eq {u : E →ₗ[ℂ] F} (hu : IsCompleteQuotient u) {b : F}
    {c : ℝ} (hb : ‖b‖ < c) : ∃ a, u a = b ∧ ‖a‖ < c := by
  obtain ⟨x, hx, hxc⟩ := hu.exists_map_eq (y := of fun _ _ : Unit ↦ b) (c := c) (by simpa using hb)
  exact ⟨x () (), by simpa using congr($hx () ()), by simpa using hxc⟩

/-- A complete quotient map is surjective. -/
theorem IsCompleteQuotient.surjective {u : E →ₗ[ℂ] F} (hu : IsCompleteQuotient u) :
    Function.Surjective u := fun b ↦
  (hu.exists_apply_eq (lt_add_one ‖b‖)).imp fun _ h ↦ h.1

/-- The identity map is a complete quotient map. -/
@[simp, grind .]
theorem isCompleteQuotient_id : IsCompleteQuotient (LinearMap.id : E →ₗ[ℂ] E) := fun m n ↦ by
  simp

/-- Complete contractivity descends along a complete quotient map `u`: a linear map `v` is a
complete contraction if and only if `v ∘ₗ u` is. -/
theorem IsCompleteQuotient.isCompleteContraction_comp_iff {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hu : IsCompleteQuotient u) : IsCompleteContraction (v ∘ₗ u) ↔ IsCompleteContraction v := by
  refine ⟨fun h m n y ↦ le_of_forall_gt fun c hc ↦ ?_, fun h ↦ h.comp hu.isCompleteContraction⟩
  obtain ⟨x, rfl, hx⟩ := hu.exists_map_eq hc
  rw [Matrix.map_map, ← coe_comp]
  exact (h m n x).trans_lt hx

/-- Being a complete quotient map descends along a complete quotient map `u`: a linear map `v` is a
complete quotient map if and only if `v ∘ₗ u` is. -/
theorem IsCompleteQuotient.isCompleteQuotient_comp_iff {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hu : IsCompleteQuotient u) : IsCompleteQuotient (v ∘ₗ u) ↔ IsCompleteQuotient v :=
  forall₂_congr fun m n ↦ by
    rw [show (fun x : Matrix (Fin m) (Fin n) E ↦ x.map (v ∘ₗ u)) =
        (fun y ↦ y.map v) ∘ fun x ↦ x.map u from funext fun x ↦ by simp [Matrix.map_map],
      Set.image_comp, hu m n]

/-- The composite of complete quotient maps is a complete quotient map. -/
@[grind ←]
theorem IsCompleteQuotient.comp {v : F →ₗ[ℂ] G} {u : E →ₗ[ℂ] F}
    (hv : IsCompleteQuotient v) (hu : IsCompleteQuotient u) :
    IsCompleteQuotient (v ∘ₗ u) :=
  hu.isCompleteQuotient_comp_iff.2 hv

end LinearMap
