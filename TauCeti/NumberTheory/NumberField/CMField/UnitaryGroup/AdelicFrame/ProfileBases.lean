/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.ProfileBases
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Rational bases of a dyadic profile for a hermitian space with an adelic frame

Let `E` be a CM field and `V = (J, x)` a hermitian space of dimension `n` with an adelic frame of
signs `s`. This file studies the rational bases `Y ∈ GL_n(E)` of a dyadic profile `x ∈ ℤ^n`
(`Matrix.GeneralLinearGroup.profileBases`) at the frame, as one matrix of `GL_n(𝔸)` with
`𝔸 = E_∞ × 𝔸_f` (`TauCeti.FramedHermitianSpace.adelicFrame`), through their Gram matrices
`Y* J Y`.

The frame pulls `J` back to the fixed matrices `diag(s)` and `1`, so for a compact set of bases the
entry `(i, j)` of `Y* J Y` is `2_∞ ^ (x i + x j)` times an element of a compact set of adeles. A
nonzero element of `E` is not small at all places, and `Y* J Y` is invertible. So `x i + x j` is
bounded below on the graph of a permutation, and if `∑ i, x i` is bounded above the profile is
symmetric about `0`, up to a constant and a permutation.

## Main results

* `TauCeti.FramedHermitianSpace.adelicFrame_smul`: the frame of the moved space `V · g` is `x g`.
* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_twoInf_zpow_mul_gram_mem`: the scaled
  entries of the Gram matrices lie in one compact set.
* `TauCeti.FramedHermitianSpace.exists_forall_exists_perm_natAbs_add_le`: the near symmetry of the
  profile.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* Adapted from `New.Core.exists_compact_gram_entry`, `New.Space.exists_isCompact_gram_entry_mem` and
  `New.Space.exists_perm_natAbs_add_le` in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

namespace FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-- The adelic frame of the moved space `V · g` is `x g`. -/
theorem adelicFrame_smul (V : FramedHermitianSpace E s) (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) :
    (g • V).adelicFrame = V.adelicFrame * adelicUnitaryGroup.toAdeleGL E s g.unop := by
  rw [adelicFrame_def, frame_smul, map_mul, adelicFrame_def, adelicUnitaryGroup.toAdeleGL_apply]

/-- The archimedean component of the matrix of the adelic frame is that of `x_∞`. -/
theorem coe_adelicFrame_map_fst (V : FramedHermitianSpace E s) :
    (V.adelicFrame : Matrix ι ι 𝔸[E]).map Prod.fst = V.frame.1 := by
  ext i j : 2
  simp [adelicFrame_def]

/-- The finite component of the matrix of the adelic frame is that of `x_f`. -/
theorem coe_adelicFrame_map_snd (V : FramedHermitianSpace E s) :
    (V.adelicFrame : Matrix ι ι 𝔸[E]).map Prod.snd = V.frame.2 := by
  ext i j : 2
  simp [adelicFrame_def]

/-- The adelic frame conjugates the rational embedding to the diagonal embedding:
`x (x⁻¹ γ x) = γ x`. -/
theorem adelicFrame_mul_toAdeleGL_rationalEmbedding (V : FramedHermitianSpace E s)
    (γ : unitaryGroupOf V.gram) :
    V.adelicFrame * adelicUnitaryGroup.toAdeleGL E s (V.rationalEmbedding γ) =
      GeneralLinearGroup.map (algebraMap E 𝔸[E]) (γ : GL ι E) * V.adelicFrame := by
  -- the diagonal image of `γ` has components the images of `γ`
  have h : GeneralLinearGroup.map (algebraMap E 𝔸[E]) (γ : GL ι E) =
      (prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
        (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (γ : GL ι E),
          GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) := by
    ext i j : 2
    exact Prod.ext (by simp) (by simp)
  rw [h, adelicFrame_def, adelicUnitaryGroup.toAdeleGL_apply, ← map_mul, ← map_mul,
    coe_rationalEmbedding]
  congr 1
  ext1 <;> simp [mul_assoc]

/-- Let `y* J y = S` over a star ring `R` over `E`, and let the rational matrix `Y` be `y A D` with
`D` diagonal and fixed by the involution. Then the Gram matrix `Y* J Y` is `D (A* S A) D`. -/
private theorem inv_mul_inv_mul_map_gram_apply {R : Type*} [CommRing R] [StarRing R]
    {φ : E →+* R} (hφ : ∀ a, φ (star a) = star (φ a)) {J : Matrix ι ι E} {y S A : Matrix ι ι R}
    (hy : yᴴ * J.map φ * y = S) {d : ι → Rˣ} (hd : ∀ i, star (d i : R) = d i) {Y : Matrix ι ι E}
    (hY : Y.map φ = y * A * diagonal fun i ↦ (d i : R)) (i j : ι) :
    ((d i)⁻¹ : Rˣ) * (((d j)⁻¹ : Rˣ) : R) * φ ((Yᴴ * J * Y) i j) = (Aᴴ * S * A) i j := by
  have hstar : (diagonal fun i ↦ (d i : R))ᴴ = diagonal fun i ↦ (d i : R) := by
    rw [diagonal_conjTranspose]
    exact congrArg _ (funext hd)
  have h : (Yᴴ * J * Y).map φ =
      diagonal (fun i ↦ (d i : R)) * (Aᴴ * S * A) * diagonal fun i ↦ (d i : R) := by
    rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map φ hφ, hY, ← hy]
    simp only [conjTranspose_mul, hstar, Matrix.mul_assoc]
  have hij := congrArg (fun T : Matrix ι ι R ↦ T i j) h
  simp only [map_apply, mul_diagonal, diagonal_mul] at hij
  rw [hij]
  calc _ = (((d i)⁻¹ : Rˣ) * (d i : R)) * (((d j)⁻¹ : Rˣ) * (d j : R)) * (Aᴴ * S * A) i j := by ring
    _ = _ := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul]

/-- **Gram matrices of bases of a given profile.** For a compact set `M ⊆ GL_n(𝔸)` and signs `s`
there is a compact set `S ⊆ 𝔸` with the following property: if `Y` is a rational basis of profile
`x` for `M` at the frame of a space `(J, y)` of signs `s`, then
`2_∞ ^ (-(x i + x j)) * (Y* J Y) i j ∈ S` for all `i`, `j`. -/
theorem exists_isCompact_forall_twoInf_zpow_mul_gram_mem (s : ι → ℤˣ) {M : Set (GL ι 𝔸[E])}
    (hM : IsCompact M) :
    ∃ S : Set 𝔸[E], IsCompact S ∧ ∀ (V : FramedHermitianSpace E s) (x : ι → ℤ) (Y : GL ι E),
      Y ∈ GeneralLinearGroup.profileBases M x V.adelicFrame → ∀ i j,
        ((twoInf E ^ (-(x i + x j)) : 𝔸[E]ˣ) : 𝔸[E]) *
          algebraMap E 𝔸[E] (((Y : Matrix ι ι E)ᴴ * V.gram * Y) i j) ∈ S := by
  -- `S` holds the entries of `A* diag(s) A` at infinity, paired with those of `A* A`
  let Φ (i j : ι) (A : GL ι 𝔸[E]) : 𝔸[E] :=
    ((((A : Matrix ι ι 𝔸[E]).map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      (A : Matrix ι ι 𝔸[E]).map Prod.fst : Matrix ι ι (InfiniteAdeleRing E)) i j,
    (((A : Matrix ι ι 𝔸[E]).map Prod.snd)ᴴ * (1 : Matrix ι ι 𝔸ᶠ[E]) *
      (A : Matrix ι ι 𝔸[E]).map Prod.snd : Matrix ι ι 𝔸ᶠ[E]) i j)
  have hΦ (i j : ι) : Continuous (Φ i j) := Continuous.prodMk (by fun_prop) (by fun_prop)
  refine ⟨⋃ i, ⋃ j, Φ i j '' M, isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
    hM.image (hΦ i j), fun V x Y hY i j ↦ Set.mem_iUnion₂.2
      ⟨i, j, _, GeneralLinearGroup.mem_profileBases.1 hY, ?_⟩⟩
  -- `Y = y A D(x)`, for `A = y⁻¹ Y D(x)⁻¹ ∈ M`, over `𝔸` and so over each factor
  set A := V.adelicFrame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y *
    (GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ x i)⁻¹
  have hYA : (Y : Matrix ι ι E).map (algebraMap E 𝔸[E]) = (V.adelicFrame : Matrix ι ι 𝔸[E]) * A *
      diagonal fun i ↦ ((twoInf E ^ x i : 𝔸[E]ˣ) : 𝔸[E]) := by
    have h : GeneralLinearGroup.map (algebraMap E 𝔸[E]) Y = V.adelicFrame * A *
        GeneralLinearGroup.diagonal fun i ↦ twoInf E ^ x i := by
      simp only [A]
      group
    exact congrArg Units.val h
  have hexp : (twoInf E ^ (-(x i + x j)) : 𝔸[E]ˣ) = (twoInf E ^ x i)⁻¹ * (twoInf E ^ x j)⁻¹ := by
    rw [neg_add, _root_.zpow_add, _root_.zpow_neg, _root_.zpow_neg]
  refine Prod.ext ?_ ?_
  · have h := inv_mul_inv_mul_map_gram_apply (φ := algebraMap E (InfiniteAdeleRing E))
      (fun x ↦ algebraMap_star_comm x) V.star_mul_gram_mul_fst
      (d := fun i ↦ Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) (twoInf E ^ x i))
      (A := (A : Matrix ι ι 𝔸[E]).map Prod.fst) (Y := Y) (fun i ↦ ?_) ?_ i j
    · rw [hexp]
      exact h.symm
    · rw [Units.coe_map, MonoidHom.coe_fst, coe_twoInf_zpow]
      simp only [← algebraMap_star_comm, star_zpow₀, star_ofNat]
    · rw [← coe_adelicFrame_map_fst]
      have h' := congrArg (fun B : Matrix ι ι 𝔸[E] ↦
        B.map (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])) hYA
      simp only [Matrix.map_mul, diagonal_map (map_zero _)] at h'
      exact h'
  · have h := inv_mul_inv_mul_map_gram_apply (φ := algebraMap E 𝔸ᶠ[E])
      (fun x ↦ algebraMap_star_comm x) V.star_mul_gram_mul_snd
      (d := fun i ↦ Units.map (MonoidHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]) (twoInf E ^ x i))
      (A := (A : Matrix ι ι 𝔸[E]).map Prod.snd) (Y := Y) (fun i ↦ ?_) ?_ i j
    · rw [hexp]
      exact h.symm
    · rw [Units.coe_map, MonoidHom.coe_snd, coe_twoInf_zpow]
      simp
    · rw [← coe_adelicFrame_map_snd]
      have h' := congrArg (fun B : Matrix ι ι 𝔸[E] ↦
        B.map (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E])) hYA
      simp only [Matrix.map_mul, diagonal_map (map_zero _)] at h'
      exact h'

/-- **Profiles are nearly symmetric.** For a compact set `M ⊆ GL_n(𝔸)`, signs `s` and `c ∈ ℤ`
there is a bound `B` with the following property: if a space of signs `s` has a rational basis of
profile `x` for `M` at its frame, and `∑ i, x i ≤ c`, then `|x (σ i) + x i| ≤ B` for all `i`, for
some permutation `σ`. -/
theorem exists_forall_exists_perm_natAbs_add_le (s : ι → ℤˣ) {M : Set (GL ι 𝔸[E])}
    (hM : IsCompact M) (c : ℤ) :
    ∃ B : ℕ, ∀ (V : FramedHermitianSpace E s) (x : ι → ℤ),
      (GeneralLinearGroup.profileBases M x V.adelicFrame).Nonempty → ∑ i, x i ≤ c →
        ∃ σ : Equiv.Perm ι, ∀ i, (x (σ i) + x i).natAbs ≤ B := by
  obtain ⟨S, hS, hgram⟩ := exists_isCompact_forall_twoInf_zpow_mul_gram_mem s hM
  obtain ⟨d, hd⟩ := exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem hS
  refine ⟨(2 * c - Fintype.card ι * d).toNat + d.natAbs, fun V x ⟨Y, hY⟩ hc ↦ ?_⟩
  -- the Gram matrix of `Y` is invertible, so for some `σ` its entries at `(σ i, i)` are nonzero
  have hdet : ((Y : Matrix ι ι E)ᴴ * V.gram * Y).det ≠ 0 :=
    ((((isUnit_conjTranspose _).2 Y.isUnit).mul V.isUnit_gram).mul Y.isUnit).map detMonoidHom
      |>.ne_zero
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ i, ((Y : Matrix ι ι E)ᴴ * V.gram * Y) (σ i) i ≠ 0 := by
    rw [det_apply] at hdet
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    exact ⟨σ, fun i ↦
      Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hσ) i (Finset.mem_univ i)⟩
  -- so `d ≤ x (σ i) + x i`; the sum of these numbers is at most `2 c`, so each is bounded above
  have hge (i : ι) : 0 ≤ x (σ i) + x i - d :=
    sub_nonneg.2 (le_of_not_gt fun h ↦ hσ i (hd _ h _ (hgram V x Y hY (σ i) i)))
  refine ⟨σ, fun i ↦ ?_⟩
  have hle : x (σ i) + x i - d ≤ ∑ j, x j + ∑ j, x j - Fintype.card ι * d := by
    simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ] using
      Finset.single_le_sum (fun j _ ↦ hge j) (Finset.mem_univ i)
  have := hge i
  omega

end FramedHermitianSpace

end TauCeti
