/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Unimodular

/-!
# Elementary generation over a Euclidean domain

The Euclidean algorithm applied to pairs of coordinates gives elementary row operations taking
any vector to a multiple of a chosen standard basis vector
(`TauCeti.exists_mem_elementarySubgroup_mulVec_eq_single`). For a unimodular vector that multiple
is a unit, so every unimodular vector with at least two coordinates is a column of an elementary
matrix (`TauCeti.exists_mem_elementarySubgroup_mulVec_single_eq`). Applying this reduction to
successive columns of an invertible matrix gives
`TauCeti.elementarySubgroup_eq_ker_det_of_euclideanDomain`: in every finite size the elementary
subgroup consists exactly of the matrices of determinant one.

## References

* C. A. Weibel, *The K-book*, Chapter III, Exercise 1.5.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [EuclideanDomain R]

section Column

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- One run of the Euclidean algorithm on the coordinates `i` and `j` of a vector whose `j`-th
coordinate is `x`: elementary row operations at `i` and `j` make one of these two coordinates
vanish and leave all other coordinates unchanged. The induction is on `x` for the well-founded
relation of the Euclidean domain. -/
private theorem exists_mem_elementarySubgroup_mulVec_eq_zero_or (x : R) :
    ∀ {i j : n}, i ≠ j → ∀ v : n → R, v j = x →
      ∃ e ∈ elementarySubgroup n R,
        (((e : Matrix n n R) *ᵥ v) i = 0 ∨ ((e : Matrix n n R) *ᵥ v) j = 0) ∧
          ∀ k, k ≠ i → k ≠ j → ((e : Matrix n n R) *ᵥ v) k = v k := by
  induction x using (@EuclideanDomain.r_wellFounded R _).induction with
  | _ x ih => ?_
  intro i j hij v hv
  by_cases hx : x = 0
  · exact ⟨1, one_mem _, Or.inr (by simp [hv, hx]), fun k _ _ ↦ by simp⟩
  -- Replace the `i`-th coordinate by its remainder modulo `x`; then the roles of `i` and `j`
  -- are exchanged, with a smaller value at the new second index.
  have ht : (transvectionUnit hij (-(v i / x)) : Matrix n n R) *ᵥ v =
      Function.update v i (v i % x) := by
    rw [transvectionUnit_mulVec, hv, EuclideanDomain.mod_eq_sub_mul_div]
    congr 1
    ring
  obtain ⟨e, he, hzero, hfix⟩ := ih (v i % x) (EuclideanDomain.mod_lt _ hx) hij.symm
    (Function.update v i (v i % x)) (by simp)
  refine ⟨e * transvectionUnit hij (-(v i / x)),
    mul_mem he (transvectionUnit_mem_elementarySubgroup _ _), ?_, fun k hki hkj ↦ ?_⟩
  · rw [Units.val_mul, ← mulVec_mulVec, ht]
    exact hzero.symm
  · rw [Units.val_mul, ← mulVec_mulVec, ht, hfix k hkj hki, Function.update_of_ne hki]

/-- Elementary row operations at `i` and `j` make the `j`-th coordinate of a vector over a
Euclidean domain vanish and leave all coordinates other than the `i`-th and `j`-th unchanged. -/
private theorem exists_mem_elementarySubgroup_mulVec_eq_zero {i j : n} (hij : i ≠ j)
    (v : n → R) :
    ∃ e ∈ elementarySubgroup n R, ((e : Matrix n n R) *ᵥ v) j = 0 ∧
      ∀ k, k ≠ i → k ≠ j → ((e : Matrix n n R) *ᵥ v) k = v k := by
  obtain ⟨e, he, hzero | hzero, hfix⟩ :=
    exists_mem_elementarySubgroup_mulVec_eq_zero_or (v j) hij v rfl
  · -- The `i`-th coordinate vanishes: copy the `j`-th coordinate into it, then clear the `j`-th.
    refine ⟨transvectionUnit hij.symm (-1) * transvectionUnit hij 1 * e,
      mul_mem (mul_mem (transvectionUnit_mem_elementarySubgroup _ _)
        (transvectionUnit_mem_elementarySubgroup _ _)) he, ?_, fun k hki hkj ↦ ?_⟩
    · simp only [Units.val_mul, ← mulVec_mulVec, transvectionUnit_mulVec]
      simp [hzero, hij.symm]
    · simp only [Units.val_mul, ← mulVec_mulVec, transvectionUnit_mulVec]
      simp [hki, hkj, hfix k hki hkj]
  · exact ⟨e, he, hzero, hfix⟩

/-- **Column reduction over a Euclidean domain.** An elementary matrix carries any vector over a
Euclidean domain to a multiple of any chosen standard basis vector. -/
theorem exists_mem_elementarySubgroup_mulVec_eq_single (v : n → R) (p : n) :
    ∃ e ∈ elementarySubgroup n R, ∃ d : R, (e : Matrix n n R) *ᵥ v = Pi.single p d := by
  suffices h : ∀ s : Finset n, p ∉ s →
      ∃ e ∈ elementarySubgroup n R, ∀ k ∈ s, ((e : Matrix n n R) *ᵥ v) k = 0 by
    obtain ⟨e, he, hs⟩ := h (Finset.univ.erase p) (Finset.notMem_erase p _)
    refine ⟨e, he, ((e : Matrix n n R) *ᵥ v) p, funext fun k ↦ ?_⟩
    rcases eq_or_ne k p with rfl | hk
    · simp
    · simp [hk, hs k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)]
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨1, one_mem _, by simp⟩
  | insert j s hjs ih =>
    intro hp
    rw [Finset.mem_insert, not_or] at hp
    obtain ⟨e, he, hs⟩ := ih hp.2
    obtain ⟨e', he', hj, hfix⟩ :=
      exists_mem_elementarySubgroup_mulVec_eq_zero hp.1 ((e : Matrix n n R) *ᵥ v)
    refine ⟨e' * e, mul_mem he' he, fun k hk ↦ ?_⟩
    rw [Units.val_mul, ← mulVec_mulVec]
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hj
    · rw [hfix k (fun h ↦ hp.2 (h ▸ hk)) (fun h ↦ hjs (h ▸ hk)), hs k hk]

/-- **Transitivity on unimodular vectors over a Euclidean domain.** As soon as there are two
coordinates, every unimodular vector over a Euclidean domain is the `p`-th column of an
elementary matrix, for each index `p`. -/
theorem exists_mem_elementarySubgroup_mulVec_single_eq [Nontrivial n] {v : n → R}
    (hv : Module.IsUnimodular R v) (p : n) :
    ∃ e ∈ elementarySubgroup n R, (e : Matrix n n R) *ᵥ Pi.single p 1 = v := by
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨e, he, d, hd⟩ := exists_mem_elementarySubgroup_mulVec_eq_single v p
  -- The surviving entry `d` is a unit, since `Pi.single p d` is again unimodular.
  have hd' : IsUnit d := by
    rw [← GeneralLinearGroup.isUnimodular_mulVec_iff e, hd] at hv
    obtain ⟨c, hc⟩ := Module.isUnimodular_pi_iff.mp hv
    exact .of_mul_eq_one (c p) (by simpa [Pi.single_apply] using hc)
  obtain ⟨e', he', he'd⟩ :=
    exists_mem_elementarySubgroup_mulVec_single_eq_single_one hqp hd'.unit
  refine ⟨(e' * e)⁻¹, inv_mem (mul_mem he' he), ?_⟩
  rw [IsUnit.unit_spec, ← hd, mulVec_mulVec, ← Units.val_mul] at he'd
  rw [← he'd, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- Over a Euclidean domain, as soon as there is a second index, elementary row operations
reduce the `p`-th column of an invertible matrix to the `p`-th standard basis vector. -/
private theorem exists_mem_elementarySubgroup_mul_col_eq_single [Nontrivial n] (p : n)
    (g : GL n R) :
    ∃ e ∈ elementarySubgroup n R,
      ((e * g : GL n R) : Matrix n n R).col p = Pi.single p 1 := by
  have hp : Module.IsUnimodular R (Pi.single p 1 : n → R) :=
    Module.isUnimodular_pi_iff.mpr ⟨Pi.single p 1, by simp [Pi.single_apply]⟩
  obtain ⟨e, he, h⟩ := exists_mem_elementarySubgroup_mulVec_single_eq
    ((GeneralLinearGroup.isUnimodular_mulVec_iff g).mpr hp) p
  refine ⟨e⁻¹, inv_mem he, ?_⟩
  rw [← mulVec_single_one, Units.val_mul, ← mulVec_mulVec, ← h, mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mulVec]

end Column

/-- The inductive step of elementary generation: if every determinant-one matrix indexed by a
type `m` is elementary, so is every determinant-one matrix indexed by `m ⊕ Fin 1`. The
last column is cleared to a basis vector by row operations, the last row is then cleared by a
lower block unipotent matrix, and what remains is a determinant-one block `a ⊕ 1`. -/
private theorem mem_elementarySubgroup_sum_of_det_eq_one {m : Type*} [DecidableEq m] [Fintype m]
    (hm : ∀ g : GL m R, GeneralLinearGroup.det g = 1 → g ∈ elementarySubgroup m R)
    {g : GL (m ⊕ Fin 1) R} (hg : GeneralLinearGroup.det g = 1) :
    g ∈ elementarySubgroup (m ⊕ Fin 1) R := by
  rcases isEmpty_or_nonempty m with hempty | hne
  · have : Subsingleton (m ⊕ Fin 1) := (Equiv.emptySum m (Fin 1)).injective.subsingleton
    have hmem : g ∈ GeneralLinearGroup.det.ker := hg
    rw [GeneralLinearGroup.ker_det_eq_bot_of_subsingleton] at hmem
    exact bot_le (a := elementarySubgroup _ _) hmem
  have : Nontrivial (m ⊕ Fin 1) := ⟨⟨.inl (Classical.arbitrary m), .inr 0, Sum.inl_ne_inr⟩⟩
  obtain ⟨e, he, hcol⟩ := exists_mem_elementarySubgroup_mul_col_eq_single (Sum.inr (0 : Fin 1)) g
  set h := e * g with h_def
  set C : Matrix (Fin 1) m R := toBlocks₂₁ (h : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) R)
  set A : Matrix m m R := toBlocks₁₁ (h : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) R)
  have hh : (h : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) R) = fromBlocks A 0 C 1 := by
    ext (i | i) (j | j)
    · rfl
    · simpa [Matrix.col_apply, Fin.fin_one_eq_zero j] using congr_fun hcol (Sum.inl i)
    · rfl
    · simpa [Matrix.col_apply, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] using
        congr_fun hcol (Sum.inr 0)
  -- Clearing the last row leaves the block diagonal matrix `A ⊕ 1`.
  have hk : ((h * lowerBlockGL (-C) : GL (m ⊕ Fin 1) R) : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) R) =
      fromBlocks A 0 0 1 := by
    rw [Units.val_mul, coe_lowerBlockGL, hh, fromBlocks_multiply]
    simp
  have hL : lowerBlockGL (-C) ∈ elementarySubgroup (m ⊕ Fin 1) R :=
    lowerBlockGL_mem_elementarySubgroup _
  have hA : A.det = 1 := by
    have hdet : GeneralLinearGroup.det (h * lowerBlockGL (-C)) = 1 := by
      rw [h_def, map_mul, map_mul, hg, MonoidHom.mem_ker.1 (elementarySubgroup_le_ker_det he),
        MonoidHom.mem_ker.1 (elementarySubgroup_le_ker_det hL), mul_one, one_mul]
    have h' := congrArg Units.val hdet
    rw [GeneralLinearGroup.val_det_apply, hk, det_fromBlocks_zero₁₂] at h'
    simpa using h'
  set a := GeneralLinearGroup.mk'' A (by rw [hA]; exact isUnit_one)
  have ha : a ∈ elementarySubgroup m R :=
    hm a (Units.ext (by simp [a, GeneralLinearGroup.val_det_apply, hA]))
  have ha_coe : (a : Matrix m m R) = A := GeneralLinearGroup.val_mk'' _ _
  have hblock : h * lowerBlockGL (-C) = fromBlocksGL (a, 1) :=
    Units.ext (by rw [hk, coe_fromBlocksGL, ha_coe, Units.val_one])
  have hblock_mem : fromBlocksGL (a, 1) ∈ elementarySubgroup (m ⊕ Fin 1) R :=
    map_elementarySubgroup_le_elementarySubgroup ⟨a, ha, rfl⟩
  have hg' : g = e⁻¹ * (h * lowerBlockGL (-C)) * (lowerBlockGL (-C))⁻¹ := by
    rw [h_def]
    group
  rw [hg', hblock]
  exact mul_mem (mul_mem (inv_mem he) hblock_mem) (inv_mem hL)

/-- Elementary generation in the standard sizes `Fin m`, by induction on `m`. -/
private theorem mem_elementarySubgroup_fin_of_det_eq_one :
    ∀ (m : ℕ) {g : GL (Fin m) R}, GeneralLinearGroup.det g = 1 →
      g ∈ elementarySubgroup (Fin m) R
  | 0, g, _ => by
    rw [Subsingleton.elim g 1]
    exact one_mem _
  | m + 1, g, hg => by
    have hm := mem_elementarySubgroup_sum_of_det_eq_one
      (fun g' hg' ↦ mem_elementarySubgroup_fin_of_det_eq_one m hg')
      (g := (finSumFinEquiv (m := m) (n := 1)).symm.reindexGL R g) (by simp [hg])
    rw [← (finSumFinEquiv (m := m) (n := 1)).map_reindexGL_elementarySubgroup]
    exact ⟨_, hm, by simp⟩

variable {n : Type*} [DecidableEq n] [Fintype n]

/-- **Elementary generation over a Euclidean domain.** Over a Euclidean domain, an invertible
matrix is a product of elementary matrices exactly when its determinant is one, in every finite
size: `E n R = SL n R`. In particular this holds over `ℤ` and over every field. -/
theorem elementarySubgroup_eq_ker_det_of_euclideanDomain :
    elementarySubgroup n R = GeneralLinearGroup.det.ker := by
  refine le_antisymm elementarySubgroup_le_ker_det fun g hg ↦ ?_
  rw [← (Fintype.equivFin n).symm.map_reindexGL_elementarySubgroup]
  exact ⟨(Fintype.equivFin n).reindexGL R g, mem_elementarySubgroup_fin_of_det_eq_one _
    (by rw [Equiv.det_reindexGL]; exact MonoidHom.mem_ker.1 hg), by simp⟩

end TauCeti
