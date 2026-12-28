/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ArchObstruction.OfMatrix

/-!
# The height inequality at a diagonal tensor

Let `H` be a local price for the trivial absolute value of a number field `K` at a width function
`W` (`TauCeti.IsLocalPrice`), and let `D_S(c)` be the diagonal tensor with diagonal
`c = (c₁, …, c_q)` on a finite set `S` of sites (`TauCeti.CoordTensor.diagonal`), with entries in
the ring of integers, not all zero. If two sites `a ≠ b` of `S` carry the whole width of `S`, that
is `W S = W {a, b}`, then `H` satisfies the height inequality at `D_S(c)` with the bound
`(1/2) log₂ r`, where `r` is the number of nonzero `c_j`
(`TauCeti.IsLocalPrice.heightInequality_diagonal`).

The proof contracts the legs at the sites of `S` other than `a` and `b` with all-ones covectors,
which turns `D_S(c)` into the diagonal matrix `diag(c)` at `a` and `b`, padded to `S`
(`TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec`), and applies the height
inequality at a matrix (`TauCeti.IsLocalPrice.heightInequality_ofMatrix`):

* the contraction does not change the value of `H`, because `H(D_S(c)) = W S · log₂ r` and
  `H(diag(c)) = W {a, b} · log₂ r` (`TauCeti.IsLocalPrice.apply_diagonal_of_trivial`,
  `TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`), and the two widths agree;
* it does not raise the archimedean size, since the nonzero coordinates of the contracted tensor
  are coordinates of `D_S(c)` (`TauCeti.arch_comp_le`);
* its matrices have entries `0` and `1`, so the height inequality passes along it
  (`TauCeti.IsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec`), as does
  padding (`TauCeti.HeightInequality.pad`).

The archimedean obstruction at a diagonal tensor is not proved here: contracting with all-ones
covectors multiplies the error at an infinite place by a factor that grows with the power, so it
needs covectors of signs chosen for each power, and the obstruction at a matrix with an error
allowed to grow by a constant factor.

## Main results

* `TauCeti.IsLocalPrice.heightInequality_diagonal`: the height inequality at a diagonal tensor
  whose width is carried by two of its sites, with the bound `(1/2) log₂ r`.
-/

public section

namespace TauCeti

open CoordTensor NumberField Real

variable {K X : Type*} [Field K] [NumberField K] [DecidableEq K] [DecidableEq X]
  {W : Finset X → ℝ} {H : (S : Finset X) → CoordTensor K S → WithBot ℝ} {S : Finset X} {a b : X}

omit [DecidableEq K] in
/-- **Padding a diagonal tensor does not raise its archimedean size.** At two sites `a ≠ b` of
`S`, the diagonal tensor with diagonal `c` on `{a, b}`, padded to `S`, has at most the
archimedean size of the diagonal tensor with diagonal `c` on `S`: an index tuple of the padded
tensor is read, injectively, as one of the diagonal tensor on `S`, since the padded tensor has
one index at the sites of `S` other than `a` and `b`. -/
private theorem arch_coeff_pad_diagonal_le (hab : a ≠ b) (hsub : ({a, b} : Finset X) ⊆ S) {q : ℕ}
    {c : Fin q → K} (h0 : (pad hsub (diagonal (fun _ => q) c)).coeff ≠ 0) :
    arch (pad hsub (diagonal (fun _ => q) c)).coeff ≤
      arch (diagonal (fun _ : S => q) c).coeff := by
  have ha : a ∈ S := hsub (by simp)
  have hb : b ∈ S := hsub (by simp)
  have hdimU (s : S) (hs : (s : X) ∈ ({a, b} : Finset X)) :
      (pad hsub (diagonal (fun _ => q) c)).dim s = q := by
    rw [dim_pad_of_mem hsub _ hs, dim_diagonal]
  have hdimT (s : S) : (diagonal (fun _ : S => q) c).dim s = q := congrFun (dim_diagonal c) s
  set e : (∀ s : S, Fin ((pad hsub (diagonal (fun _ => q) c)).dim s)) →
      ∀ s : S, Fin ((diagonal (fun _ : S => q) c).dim s) :=
    fun x s => if (s : X) = b then
        Fin.cast ((hdimU ⟨b, hb⟩ (by simp)).trans (hdimT s).symm) (x ⟨b, hb⟩)
      else Fin.cast ((hdimU ⟨a, ha⟩ (by simp)).trans (hdimT s).symm) (x ⟨a, ha⟩) with he
  -- Outside `{a, b}` the padded tensor has one index, so `e` loses nothing.
  have hinj : Function.Injective e := by
    intro x y hxy
    funext s
    by_cases hs : (s : X) = b
    · have hb' := congrFun hxy ⟨b, hb⟩
      simp only [he, ite_true] at hb'
      have hsb : (⟨b, hb⟩ : S) = s := Subtype.ext hs.symm
      rw [← hsb]
      exact Fin.ext (by simpa using congrArg Fin.val hb')
    · by_cases hsa : (s : X) = a
      · have ha' := congrFun hxy ⟨a, ha⟩
        simp only [he, hab, ite_false] at ha'
        have hsa' : (⟨a, ha⟩ : S) = s := Subtype.ext hsa.symm
        rw [← hsa']
        exact Fin.ext (by simpa using congrArg Fin.val ha')
      · have h1 : (pad hsub (diagonal (fun _ => q) c)).dim s = 1 :=
          dim_pad_of_notMem hsub _ (by simp [hs, hsa])
        exact Fin.ext (by have := (x s).isLt.trans_eq h1; have := (y s).isLt.trans_eq h1; omega)
  have hcoeff : (pad hsub (diagonal (fun _ => q) c)).coeff =
      (diagonal (fun _ : S => q) c).coeff ∘ e := by
    funext x
    rw [Function.comp_apply, coeff_pad, coeff_diagonal, coeff_diagonal]
    refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun hx s => ?_, fun hx s => ?_⟩ rfl rfl
    · by_cases hs : (s : X) = b
      · simpa [he, hs] using hx ⟨b, by simp⟩
      · simpa [he, hs] using hx ⟨a, by simp⟩
    · rcases Finset.mem_insert.1 s.property with hs | hs
      · rw [(Subtype.ext hs : s = (⟨a, by simp⟩ : ({a, b} : Finset X)))]
        simpa [he, hab] using hx ⟨a, ha⟩
      · rw [(Subtype.ext (Finset.mem_singleton.1 hs) :
          s = (⟨b, by simp⟩ : ({a, b} : Finset X)))]
        simpa [he] using hx ⟨b, hb⟩
  rw [hcoeff]
  exact arch_comp_le hinj (hcoeff ▸ h0)

namespace IsLocalPrice

/-- **The height inequality at a diagonal tensor.** Let `H` be a local price for the trivial
absolute value of a number field at a width function `W`, let `S` be a finite set of sites with
two sites `a ≠ b` carrying its whole width, `W S = W {a, b}`, and let `c` be a nonzero diagonal
with entries in the ring of integers. Then `H` satisfies the height inequality at the diagonal
tensor `D_S(c)` with the bound `(1/2) log₂ r`, where `r` is the number of nonzero entries of `c`:
for every finite set `s` of finite places, all reals `β_v` and every `δ > 0`, if for infinitely
many `k` and every `v ∈ s` the power `D_S(c)^⊗k` is within `2^(k β_v)` at `v`, entrywise, of some
tensor `Z_v` with `H(Z_v) ≤ k (H(D_S(c)) - δ)`, then
`∑_(v ∈ s) β_v + arch D_S(c) ≥ (1/2) log₂ r`. -/
theorem heightInequality_diagonal (hH : IsLocalPrice AbsoluteValue.trivial W H) (hab : a ≠ b)
    (hsub : ({a, b} : Finset X) ⊆ S) (hW : W S = W {a, b}) {q : ℕ} {c : Fin q → K} (hc0 : c ≠ 0)
    (hci : ∀ j, IsIntegral ℤ (c j)) :
    HeightInequality H S (diagonal (fun _ => q) c)
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
  have ha : a ∈ S := hsub (by simp)
  -- The diagonal matrix of `c`, as a tensor at the two sites `a` and `b`.
  have hMi (i j : Fin q) : IsIntegral ℤ (Matrix.diagonal c i j) := by
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [hci i, isIntegral_zero]
  have hM0 : Matrix.diagonal c ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
    exact fun h => hj (by simpa using congrFun (congrFun h j) j)
  have hrank : (Matrix.diagonal c).rank = (Finset.univ.filter fun j => c j ≠ 0).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hdim : (ofMatrix hab (Matrix.diagonal c)).dim = fun _ => q :=
    funext fun s => by simp [dim_ofMatrix]
  -- The diagonal matrix of `c` at the two sites is the diagonal tensor of `c` on `{a, b}`.
  have hVdiag : ofMatrix hab (Matrix.diagonal c) = diagonal (fun _ => q) c := by
    rw [ofMatrix_eq_diagonal hab (Matrix.isRectDiag_iff_isDiag.2 (Matrix.isDiag_diagonal c)), hdim,
      Matrix.rectDiag_eq_diag, Matrix.diag_diagonal]
  -- The height inequality at the matrix, padded from the two sites to `S`.
  have hpad : HeightInequality H S (pad hsub (diagonal (fun _ => q) c))
      (1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card) := by
    rw [← hVdiag, ← hrank]
    exact (hH.heightInequality_ofMatrix hab _ hMi hM0).pad hH.toIsFlexiblePrice.map_pad hsub
  -- Contracting the legs at the sites of `S` other than `a` and `b` with all-ones covectors.
  refine hH.toIsFlexiblePrice.heightInequality_of_trivial_of_coeff_eq_kroneckerPi_mulVec
    (A := fun s : S => Matrix.of fun i j =>
      if (s : X) ∈ ({a, b} : Finset X) → (i : ℕ) = (j : ℕ) then (1 : K) else 0)
    (fun s i j => ?_) (coeff_pad_diagonal_eq_kroneckerPi_mulVec hsub c) ?_ ?_ hpad
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · -- The two values agree: both widths are `W {a, b}` and both ranks are `r`.
    refine le_of_eq (Eq.symm ?_)
    rw [hH.toIsFlexiblePrice.map_pad, ← hVdiag, hH.apply_ofMatrix_of_trivial hab hM0, hrank,
      hH.apply_diagonal_of_trivial ⟨a, ha⟩ _ hc0 fun j _ _ => j.isLt, hW]
  · -- The nonzero coordinates of the contraction are coordinates of the diagonal tensor.
    refine arch_coeff_pad_diagonal_le hab hsub fun h0 => hM0 ?_
    exact (coeff_ofMatrix_eq_zero_iff hab _).1 (hVdiag ▸ (coeff_pad_eq_zero_iff hsub _).1 h0)

end IsLocalPrice

end TauCeti
