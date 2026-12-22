/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.LinearIndependent.Update
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# The isotropic subspace of a point high in a cusp

Let `V` be a hermitian space of dimension `n` over a CM field `E`, with an adelic frame of any
signs, `Λ_V` its lattice and `λ(V)` its first minimum (truncated at one). The determinant of the
frame has idele norm one, so Minkowski's second theorem over the adeles gives a basis of `E^n` in
`Λ_V`, ordered by length, the product of whose lengths is bounded in terms of `E` and `n` alone.
A shortest vector of `Λ_V` can be exchanged into this basis without increasing the product.

If `λ(V)` is small, the initial segments of such a basis span a nonzero isotropic subspace `A` and
its orthogonal complement, and the bounds for the lengths of the two spanning families have a
product less than `δ`, where `δ ^ n` is a constant times `λ(V)`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_prod_vectorLength_sq_le`: the basis with
  bounded product of lengths, starting with a shortest vector.
* `TauCeti.FramedHermitianSpace.exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one`: the
  isotropic subspace.

## Attribution

Adapted from `New.Space.exists_basis_prod_norm_le` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` and `New.Space.nonempty_cuspFrame`,
`New.Space.exists_height_le_or_cuspFrame` in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). There the shortest vector is kept apart from
the basis; here it is exchanged into the basis.
-/

public section

open IsDedekindDomain Matrix Module NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.FramedHermitianSpace

section FrameLength

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The frame as one matrix in `GL_n(𝔸)`. -/
private noncomputable abbrev frameGL : GL ι 𝔸[E] :=
  (GeneralLinearGroup.prodEquiv ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm V.frame

private theorem map_snd_frameGL :
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.frameGL = V.frame.2 := by
  ext i j : 2
  simp [GeneralLinearGroup.val_prodEquiv_symm_apply]

private theorem map_fst_frameGL :
    GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.frameGL = V.frame.1 := by
  ext i j : 2
  simp [GeneralLinearGroup.val_prodEquiv_symm_apply]

/-- The lattice of the frame in `GL_n(𝔸)` is `Λ_V`. -/
private theorem mem_frameLattice_frameGL_iff {ξ : ι → E} :
    ξ ∈ (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.frameGL).frameLattice ↔
      ξ ∈ V.lattice := by
  rw [map_snd_frameGL, GeneralLinearGroup.mem_frameLattice_iff, mem_lattice_iff]
  rfl

/-- The length of a rational vector at the frame in `GL_n(𝔸)` is its length in `V`. -/
private theorem frameLength_frameGL (ξ : ι → E) :
    GeneralLinearGroup.frameLength V.frameGL ξ = V.vectorLength ξ := by
  have hfst (i : ι) : (((↑V.frameGL⁻¹ : Matrix ι ι 𝔸[E]) *ᵥ (algebraMap E 𝔸[E] ∘ ξ)) i).1 =
      ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ ξ)) i := by
    rw [← map_fst_frameGL, ← map_inv]
    exact RingHom.map_mulVec (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) _ _ i
  rw [GeneralLinearGroup.frameLength_def, vectorLength_def, EuclideanSpace.norm_eq,
    Fintype.sum_prod_type]
  simp only [archCoords_apply, InfinitePlace.Completion.norm_extensionEmbedding, hfst]

end FrameLength

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

private theorem ideleNorm_det_frameGL : ideleNorm (GeneralLinearGroup.det V.frameGL) = 1 := by
  rw [← V.ideleNorm_det_frame]
  congr 1
  refine Units.ext (Prod.ext ?_ ?_)
  · refine (congrArg Units.val (GeneralLinearGroup.map_det
      (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.frameGL)).symm.trans ?_
    rw [map_fst_frameGL]
    simp
  · refine (congrArg Units.val (GeneralLinearGroup.map_det
      (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) V.frameGL)).symm.trans ?_
    rw [map_snd_frameGL]
    simp

/-- Minkowski's second theorem for the lattice of `V`, with the vectors indexed by `Fin (m + 1)`. -/
private theorem exists_linearIndependent_mem_lattice_prod_vectorLength_sq_le {m : ℕ}
    (hm : Fintype.card ι = m + 1) :
    ∃ v : Fin (m + 1) → ι → E, LinearIndependent E v ∧ (∀ j, v j ∈ V.lattice) ∧
      (∏ j, V.vectorLength (v j)) ^ 2 ≤
        (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι := by
  have hrd : 0 ≤ rootDiscr E := by
    rw [rootDiscr_def]
    positivity
  obtain ⟨v, hv, hmem, -, hprod⟩ :=
    GeneralLinearGroup.exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr
      V.frameGL
  let e : Fin (m + 1) ≃ Fin (Fintype.card ι) := finCongr hm.symm
  refine ⟨v ∘ e, hv.comp e e.injective, fun j ↦ V.mem_frameLattice_frameGL_iff.1 (hmem (e j)), ?_⟩
  simp only [ideleNorm_det_frameGL, Units.val_one, NNReal.coe_one, one_mul, frameLength_frameGL,
    Finset.prod_pow] at hprod
  rw [← e.prod_comp, pow_mul, mul_comm (Fintype.card (InfinitePlace E)) (Fintype.card ι),
    pow_mul] at hprod
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) Fintype.card_ne_zero).1 hprod

/-- **A lattice basis with bounded product of lengths.** Let `n = m + 1` be the dimension of `V`
and `f` the number of infinite places of `E`. The lattice of `V` contains a basis of `E^n` over
`E`, ordered by length, such that the square of the product of the lengths is at most
`(f n rd_E) ^ n`. If `λ(V) < 1`, its first member has length `λ(V)`. -/
theorem exists_basis_mem_lattice_prod_vectorLength_sq_le {m : ℕ} (hm : Fintype.card ι = m + 1) :
    ∃ b : Basis (Fin (m + 1)) E (ι → E), (∀ j, b j ∈ V.lattice) ∧
      Monotone (V.vectorLength ∘ b) ∧
      (V.firstMinimum < 1 → V.vectorLength (b 0) = V.firstMinimum) ∧
      (∏ j, V.vectorLength (b j)) ^ 2 ≤
        (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι := by
  have hfin : Fintype.card (Fin (m + 1)) = finrank E (ι → E) := by simp [hm]
  obtain ⟨v, hv, hmem, hprod⟩ :=
    V.exists_linearIndependent_mem_lattice_prod_vectorLength_sq_le hm
  -- exchange a shortest vector into the basis
  obtain ⟨u, hu, hu_mem, hu_min, hu_prod⟩ : ∃ u : Fin (m + 1) → ι → E, LinearIndependent E u ∧
      (∀ j, u j ∈ V.lattice) ∧
      (V.firstMinimum < 1 → ∃ i, V.vectorLength (u i) = V.firstMinimum) ∧
      ∏ j, V.vectorLength (u j) ≤ ∏ j, V.vectorLength (v j) := by
    by_cases hlt : V.firstMinimum < 1
    · obtain ⟨ξ, hξ, hξ_ne, hξ_len⟩ := V.exists_vectorLength_eq_firstMinimum hlt
      obtain ⟨i, hi⟩ := hv.exists_update_of_mem_span
        (hv.span_eq_top_of_card_eq_finrank' hfin ▸ Submodule.mem_top) hξ_ne
      refine ⟨_, hi, fun j ↦ ?_, fun _ ↦ ⟨i, by rw [Function.update_self, hξ_len]⟩,
        Finset.prod_le_prod₀ (fun _ _ ↦ V.vectorLength_nonneg _) fun j _ ↦ ?_⟩ <;>
      rcases eq_or_ne j i with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hmem j
      · rw [Function.update_self, hξ_len]
        exact V.firstMinimum_le_vectorLength (hmem j) (hv.ne_zero j)
      · rw [Function.update_of_ne hj]
    · exact ⟨v, hv, hmem, fun h ↦ (hlt h).elim, le_rfl⟩
  -- sort by length
  let σ := Tuple.sort (V.vectorLength ∘ u)
  have hσ : Monotone ((V.vectorLength ∘ u) ∘ σ) := Tuple.monotone_sort _
  let b := basisOfLinearIndependentOfCardEqFinrank (hu.comp σ σ.injective) hfin
  have hb : ⇑b = u ∘ σ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, fun j ↦ ?_, by rwa [hb], fun hlt ↦ ?_, ?_⟩
  · rw [hb]
    exact hu_mem _
  · obtain ⟨i, hi⟩ := hu_min hlt
    refine le_antisymm ?_ (V.firstMinimum_le_vectorLength (hb ▸ hu_mem _) (b.ne_zero 0))
    have h := hσ (Fin.zero_le (σ.symm i))
    rw [hb, ← hi]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  · have h : ∏ j, V.vectorLength (b j) = ∏ j, V.vectorLength (u j) := by
      rw [hb]
      exact Equiv.prod_comp σ fun j ↦ V.vectorLength (u j)
    rw [h]
    exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ V.vectorLength_nonneg _) hu_prod
      2).trans hprod

/-- If the first minimum of `V` is below one, the dimension of `V` is at least two: the lattice of
`V` contains a nonzero isotropic vector, and the form of `V` is nondegenerate. -/
theorem two_le_card_of_firstMinimum_lt_one (h : V.firstMinimum < 1) : 2 ≤ Fintype.card ι := by
  obtain ⟨x, -, hx, hiso, -⟩ := V.exists_isotropic_vectorLength_eq_firstMinimum h
  have hle : Submodule.span E {x} ≤ (Submodule.span E {x}).orthogonalBilin V.gramForm := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin_span]
    rintro _ rfl
    rwa [gramForm_apply]
  have hdim := (Submodule.span E {x}).finrank_add_finrank_orthogonalBilin V.nondegenerate_gramForm.1
  have hrank := Submodule.finrank_mono hle
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  rw [finrank_span_singleton hx] at hdim hrank
  omega

variable (E ι) in
/-- **The isotropic subspace of a point high in a cusp.** There is `κ > 0`, depending only on `E`
and `ι`, with the following property. Let `V` be a hermitian space with an adelic frame and
`κ λ(V) < 1`. Then there are `0 < δ ≤ 1` with `δ ^ n = κ λ(V)` and a nonzero isotropic subspace
`A` of `E^n` such that `A` is spanned by lattice vectors of length at most `r` and its orthogonal
complement by lattice vectors of length at most `R`, where `r R < δ`. -/
theorem exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
      ∃ (δ : ℝ) (A : Submodule E (ι → E)) (r R : ℝ), 0 < δ ∧ δ ≤ 1 ∧
        δ ^ Fintype.card ι = κ * V.firstMinimum ∧ A ≠ ⊥ ∧ A ≤ A.orthogonalBilin V.gramForm ∧
        r * R < δ ∧
        Submodule.span E {x ∈ A | x ∈ V.lattice ∧ V.vectorLength x ≤ r} = A ∧
        Submodule.span E {x ∈ A.orthogonalBilin V.gramForm |
          x ∈ V.lattice ∧ V.vectorLength x ≤ R} = A.orthogonalBilin V.gramForm := by
  set D : ℝ := (Fintype.card (InfinitePlace E) * Fintype.card ι * rootDiscr E) ^ Fintype.card ι
  refine ⟨max 1 √D, by positivity, fun {s} V hV ↦ ?_⟩
  set κ := max 1 √D
  have hmin := V.firstMinimum_pos
  have _ : 0 < κ := by positivity
  have hlt : V.firstMinimum < 1 :=
    (le_mul_of_one_le_left hmin.le (le_max_left 1 √D)).trans_lt hV
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (V.two_le_card_of_firstMinimum_lt_one hlt)
  obtain ⟨b, hb, hmono, hb₀, hprod⟩ := V.exists_basis_mem_lattice_prod_vectorLength_sq_le hn
  have hn₀ : Fintype.card ι ≠ 0 := by omega
  -- `δ` is the `n`-th root of `κ λ(V)`
  set δ : ℝ := (κ * V.firstMinimum) ^ ((Fintype.card ι : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hδ_pow : δ ^ Fintype.card ι = κ * V.firstMinimum :=
    Real.rpow_inv_natCast_pow (by positivity) hn₀
  have hδ₁ : δ < 1 := (pow_lt_one_iff_of_nonneg hδ.le hn₀).1 (hδ_pow ▸ hV)
  have hD : D ≤ κ ^ 2 := Real.sqrt_le_left (by positivity) |>.1 (le_max_right 1 √D)
  have hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3) :=
    calc _ = V.firstMinimum ^ 2 * (∏ j, V.vectorLength (b j)) ^ 2 := by rw [hb₀ hlt, mul_pow]
      _ ≤ V.firstMinimum ^ 2 * κ ^ 2 :=
        mul_le_mul_of_nonneg_left (hprod.trans hD) (sq_nonneg _)
      _ = δ ^ (Fintype.card ι * 2) := by rw [pow_mul, hδ_pow]; ring
      _ < δ ^ (n + 3) := pow_lt_pow_right_of_lt_one₀ hδ hδ₁ (by omega)
  obtain ⟨A, r, R, hA⟩ := V.exists_short_isotropic_subspace b hb hmono hδ.le hδ₁.le hsmall
  exact ⟨δ, A, r, R, hδ, hδ₁.le, hδ_pow, hA⟩

end TauCeti.FramedHermitianSpace
