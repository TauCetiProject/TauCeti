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

Let `E` be a CM field and `V = (J, x_V)` a hermitian space of dimension `n` with an adelic frame of
signs `s`. This file studies the rational bases `Y ∈ GL_n(E)` of a dyadic profile `x ∈ ℤ^n`
(`Matrix.GeneralLinearGroup.profileBases`) at the frame `x_V`, as one matrix of `GL_n(𝔸)` with
`𝔸 = E_∞ × 𝔸_f` (`TauCeti.FramedHermitianSpace.adelicFrame`), through their Gram matrices
`Y* J Y`.

The frame pulls `J` back to the fixed matrices `diag(s)` and `1`, so for a compact set of bases the
entry `(i, j)` of `Y* J Y` is `2_∞ ^ (x i + x j)` times an element of a compact set of adeles. A
nonzero element of `E` is not small at all places, and `Y* J Y` is invertible. So `x i + x j` is
bounded below on the graph of a permutation, and if `∑ i, x i` is bounded above the profile is
symmetric about `0`, up to a constant and a permutation.

## Main results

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

/-- Let `π` be a homomorphism from the adeles to a star ring `R` that respects the involution on
`E`, let `y* J y = S` over `R`, where `y` is the image of the adelic matrix `F`, and let the
rational matrix `Y` be `F A D` with `D = diag(d)` and `π (d i)` fixed by the involution. Then the
scaled Gram matrix `D⁻¹ (Y* J Y) D⁻¹` has image `A* S A`, with `A` read over `R`. -/
private theorem map_inv_mul_inv_mul_gram_apply {R : Type*} [CommRing R] [StarRing R]
    (π : 𝔸[E] →+* R)
    (hπ : ∀ a : E, π (algebraMap E 𝔸[E] (star a)) = star (π (algebraMap E 𝔸[E] a)))
    {J Y : Matrix ι ι E} {F A : Matrix ι ι 𝔸[E]} {y S : Matrix ι ι R} (hF : F.map π = y)
    (hy : yᴴ * J.map (π.comp (algebraMap E 𝔸[E])) * y = S) {d : ι → 𝔸[E]ˣ}
    (hd : ∀ i, star (π (d i)) = π (d i))
    (hY : Y.map (algebraMap E 𝔸[E]) = F * A * diagonal fun i ↦ (d i : 𝔸[E])) (i j : ι) :
    π (((d i)⁻¹ * (d j)⁻¹ : 𝔸[E]ˣ) * algebraMap E 𝔸[E] ((Yᴴ * J * Y) i j)) =
      ((A.map π)ᴴ * S * A.map π) i j := by
  have hstar : (diagonal fun i ↦ π (d i))ᴴ = diagonal fun i ↦ π (d i) := by
    rw [diagonal_conjTranspose]
    exact congrArg _ (funext hd)
  have hYπ : Y.map (π.comp (algebraMap E 𝔸[E])) = y * A.map π * diagonal fun i ↦ π (d i) := by
    rw [RingHom.coe_comp, ← Matrix.map_map, hY, Matrix.map_mul, Matrix.map_mul, hF,
      diagonal_map (map_zero π)]
  have h : (Yᴴ * J * Y).map (π.comp (algebraMap E 𝔸[E])) =
      diagonal (fun i ↦ π (d i)) * ((A.map π)ᴴ * S * A.map π) * diagonal fun i ↦ π (d i) := by
    rw [Matrix.map_mul, Matrix.map_mul,
      conjTranspose_map (π.comp (algebraMap E 𝔸[E])) fun a ↦ hπ a, hYπ, ← hy]
    simp only [conjTranspose_mul, hstar, Matrix.mul_assoc]
  have hij := congrArg (fun T : Matrix ι ι R ↦ T i j) h
  simp only [map_apply, mul_diagonal, diagonal_mul, RingHom.comp_apply] at hij
  have hinv (i : ι) : π ((d i)⁻¹ : 𝔸[E]ˣ) * π (d i) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_mul, Units.val_mul, map_mul, hij]
  linear_combination ((A.map π)ᴴ * S * A.map π) i j *
    (π ((d j)⁻¹ : 𝔸[E]ˣ) * π (d j) * hinv i + hinv j)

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
  rw [hexp]
  refine (Prod.ext ?_ ?_).symm
  · refine map_inv_mul_inv_mul_gram_apply (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (fun a ↦ algebraMap_star_comm a) (congrArg Units.val V.map_fst_adelicFrame)
      V.star_mul_gram_mul_fst (fun i ↦ ?_) hYA i j
    rw [RingHom.coe_fst, coe_twoInf_zpow]
    simp only [← algebraMap_star_comm, star_zpow₀, star_ofNat]
  · refine map_inv_mul_inv_mul_gram_apply (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E])
      (fun a ↦ algebraMap_star_comm a) (congrArg Units.val V.map_snd_adelicFrame)
      V.star_mul_gram_mul_snd (fun i ↦ ?_) hYA i j
    rw [RingHom.coe_snd, coe_twoInf_zpow]
    simp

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
