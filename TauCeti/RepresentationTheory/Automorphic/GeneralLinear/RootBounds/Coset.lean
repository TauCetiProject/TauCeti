/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RootBounds.Basic
import TauCeti.Analysis.Asymptotics.RapidDecay
import TauCeti.NumberTheory.Height.Counting
import TauCeti.NumberTheory.Height.Matrix

/-!
# Decay of a Whittaker function on `GLₙ₊₁(𝔸)` along `Nₙ(K) \ GLₙ(K)`

Let `K` be a number field with adele ring `𝔸`, let `N` be the group of upper-unitriangular matrices,
and let `ψ` be a nontrivial continuous character of `𝔸` trivial on `K`. Let `F` be a function on
`GLₙ₊₁(𝔸)` with `F(u g) = ψ(u₁₂ + ⋯ + uₙ,ₙ₊₁) F(g)` for `u ∈ N(𝔸)`. Then `F([[γ, 0], [0, 1]] g)`,
for `γ ∈ GLₙ(K)`, depends only on the coset of `γ` in `Nₙ(K) \ GLₙ(K)`. This file shows that it
decays rapidly in this coset if `F` has bounds along root subgroups
(`TauCeti.GlobalNumberFields.HasRootBounds`): there is a function `w ≥ 1` on the cosets, with
`∑ w⁻ʳ < ∞` for some `r`, such that `‖F([[γ, 0], [0, 1]] g)‖ w(γ)ᴿ` is at most a constant times a
power of the height of `g`, for every `R`. This is the estimate behind the absolute convergence of
the Fourier expansion of a cusp form on `GLₙ₊₁`.

The proof is by induction on `n`. A coset in `Nₙ₊₁(K) \ GLₙ₊₁(K)` is given by its last row `ξ ≠ 0`
and a coset in `Nₙ(K) \ GLₙ(K)` (`TauCeti.UpperUnitriangularQuotient.lastRowEquiv`), and `w` is the
product of the affine heights of the last rows. At `[[γ, 0], [0, 1]] g` the function `F` transforms
under the conjugates by `g⁻¹` of the root subgroups of the last column by the frequencies `ξⱼ`, so
it decays rapidly in the height of `ξ`, up to powers of the heights of `g` and of a representative
`γ`. Here the exponent for the height of `γ` is the one in the root bounds of `F`, whatever the rate
of decay. By induction it decays rapidly in the remaining coset, up to powers of the heights of `g`
and `ξ`. The two together give the decay in both variables
(`TauCeti.exists_mul_mul_pow_le_of_forall`).

## Main results

* `TauCeti.GlobalNumberFields.HasRootBounds.exists_norm_leftCornerGL_map_zero_mul_mul_pow_le`: the
  decay along the cosets.
* `TauCeti.GlobalNumberFields.HasRootBounds.exists_summable_norm_leftCornerGL_map_zero_mul_le`: a
  summable majorant over the cosets, uniform for `g` of bounded height.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

open Height Matrix Matrix.GeneralLinearGroup NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Heights of coset representatives -/

variable (K) in
/-- Nonzero vectors over `K` are the last rows of invertible matrices whose adelic height is bounded
by a power of the height of the vector. -/
private theorem exists_row_eq_hasModerateGrowth (i : ι) :
    ∃ s : {ξ : ι → K // ξ ≠ 0} → GL ι K, (∀ ξ, (s ξ).val.row i = ξ) ∧
      HasModerateGrowth (fun ξ ↦ mulHeightAff ξ.val)
        fun ξ ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (s ξ)) := by
  choose s hs hh using fun ξ : {ξ : ι → K // ξ ≠ 0} ↦
    exists_row_eq_mulHeight₁_entriesAndInv_le ξ.property i
  obtain ⟨C, hC, h⟩ := exists_adelicTupleHeight_algebraMap_le K ((ι × ι) ⊕ (ι × ι))
  refine ⟨s, hs, (HasModerateGrowth.iff_nat fun ξ ↦ one_le_mulHeightAff _).2
    ⟨C, 2 * Fintype.card ((ι × ι) ⊕ (ι × ι)), fun ξ ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, abs_dualAugmentedHeight, dualAugmentedHeight_def, entriesAndInv_map]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
  refine (mulHeightAff_le_prod_mulHeight₁ _).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ mulHeight₁_nonneg _) fun s _ ↦ hh ξ s).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, pow_mul]

/-- If the height of `σ p` is bounded by a power of `w p`, and that of `s q` by a power of the
height of its last row, then the height of `[[σ p, 0], [0, 1]] s q` is bounded by a power of the
product of the two. -/
private theorem hasModerateGrowth_leftCornerGL_zero_mul {m : ℕ}
    {P Q : Type*} {σ : P → GL (Fin m) K} {s : Q → GL (Fin (m + 1)) K} {w : P → ℝ}
    (hw : ∀ p, 1 ≤ w p)
    (hσ : HasModerateGrowth w fun p ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (σ p)))
    (hs : HasModerateGrowth (fun q ↦ mulHeightAff ((s q).val.row (Fin.last m)))
      fun q ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (s q))) :
    HasModerateGrowth (fun p : P × Q ↦ w p.1 * mulHeightAff ((s p.2).val.row (Fin.last m)))
      fun p ↦ dualAugmentedHeight
        (map (algebraMap K 𝔸[K]) (leftCornerGL (σ p.1) 0 * s p.2)) := by
  have hw0 (p) : 0 ≤ w p := zero_le_one.trans (hw p)
  have hy (q) : 1 ≤ mulHeightAff ((s q).val.row (Fin.last m)) := one_le_mulHeightAff _
  have hy0 (q) := zero_le_one.trans (hy q)
  have hv0 (p : P × Q) : 0 ≤ w p.1 * mulHeightAff ((s p.2).val.row (Fin.last m)) :=
    mul_nonneg (hw0 _) (hy0 _)
  obtain ⟨C, hC, h⟩ := exists_dualAugmentedHeight_leftCornerGL_zero_le K m
  have hfst := hσ.comp (φ := Prod.fst) ((HasModerateGrowth.height hv0).of_norm_le fun p ↦ by
    rw [Function.comp_apply, Real.norm_of_nonneg (hw0 _), Real.norm_of_nonneg (hv0 p)]
    exact le_mul_of_one_le_right (hw0 _) (hy _)) hv0
  have hsnd := hs.comp (φ := Prod.snd) ((HasModerateGrowth.height hv0).of_norm_le fun p ↦ by
    rw [Function.comp_apply, Real.norm_of_nonneg (hy0 _), Real.norm_of_nonneg (hv0 p)]
    exact le_mul_of_one_le_left (hy0 _) (hw _)) hv0
  refine (hfst.const_smul C).of_norm_le_mul hsnd hv0 fun p ↦ ?_
  simp only [map_mul, Pi.smul_apply, norm_smul, Function.comp_apply, Real.norm_eq_abs,
    abs_dualAugmentedHeight, abs_of_nonneg (zero_le_one.trans hC)]
  refine (dualAugmentedHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_
    (dualAugmentedHeight_pos _).le)
  simpa using h (map (algebraMap K 𝔸[K]) (σ p.1))

/-- If `E` raises the height at most polynomially, then so does `x ↦ E [[x, 0], [0, 1]]`. -/
private theorem hasModerateGrowth_comp_leftCornerGL_zero {m : ℕ}
    {E : GL (Fin (m + 1)) 𝔸[K] →* GL ι 𝔸[K]}
    (hE : HasModerateGrowth dualAugmentedHeight fun x ↦ dualAugmentedHeight (E x)) :
    HasModerateGrowth dualAugmentedHeight fun x ↦ dualAugmentedHeight (E (leftCornerGL x 0)) := by
  obtain ⟨C, -, h⟩ := exists_dualAugmentedHeight_leftCornerGL_zero_le K m
  exact hE.comp (φ := fun x ↦ leftCornerGL x 0) ((HasModerateGrowth.iff_nat
    one_le_dualAugmentedHeight).2 ⟨C, 1, fun x ↦ by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_dualAugmentedHeight, pow_one]
        using h x⟩)
      fun x ↦ (dualAugmentedHeight_pos x).le

/-! ### The induction

The induction on `m` is for a function `F` on a fixed group `GL_ι(𝔸)` and a homomorphism
`E : GLₘ₊₁(𝔸) → GL_ι(𝔸)`, which is in the end the embedding of `GLₘ₊₁` as the upper left block of
`GLₙ₊₁`. -/

variable {F : GL ι 𝔸[K] → ℂ} {M : ℕ} {ψ : AddChar 𝔸[K] Circle}

variable (F ψ) in
/-- What the induction uses of `E`: it raises the height at most polynomially, `F` transforms under
the image of the upper-unitriangular matrices by `ψ`, and `E` maps root subgroups to root
subgroups. -/
private structure IsWhittakerEmbedding {m : ℕ} (E : GL (Fin (m + 1)) 𝔸[K] →* GL ι 𝔸[K]) :
    Prop where
  growth : HasModerateGrowth dualAugmentedHeight fun x ↦ dualAugmentedHeight (E x)
  apply_mul : ∀ (u : upperUnitriangularGroup (Fin (m + 1)) 𝔸[K]) g,
    F (E u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * F g
  exists_map_transvectionUnit : ∀ {a b : Fin (m + 1)} (hab : a ≠ b),
    ∃ (a' b' : ι) (hab' : a' ≠ b'), ∀ t, E (transvectionUnit hab t) = transvectionUnit hab' t

/-- The conditions pass from `E` to its restriction `x ↦ E [[x, 0], [0, 1]]`. -/
private theorem IsWhittakerEmbedding.comp_stabilizeGL {m : ℕ}
    {E : GL (Fin (m + 2)) 𝔸[K] →* GL ι 𝔸[K]} (hE : IsWhittakerEmbedding F ψ E) :
    IsWhittakerEmbedding F ψ (E.comp (stabilizeGL 𝔸[K] (Nat.le_succ (m + 1)))) where
  growth := by
    simpa only [MonoidHom.comp_apply, ← leftCornerGL_zero] using
      hasModerateGrowth_comp_leftCornerGL_zero hE.growth
  apply_mul u g := by
    have := hE.apply_mul (UpperUnitriangularGroup.lastColumnEquiv (u, 0)) g
    rw [UpperUnitriangularGroup.adjacentChar_lastColumnEquiv] at this
    simpa [← leftCornerGL_zero] using this
  exists_map_transvectionUnit hab := by
    obtain ⟨a', b', hab', h⟩ :=
      hE.exists_map_transvectionUnit ((Fin.castLE_injective (Nat.le_succ (m + 1))).ne hab)
    exact ⟨a', b', hab', fun t ↦ by rw [MonoidHom.comp_apply, stabilizeGL_transvectionUnit, h]⟩

/-- **Decay in the last row.** The values of `F` at `E([[γ, 0], [0, 1]]) g` decay rapidly in the
height of the last row of `γ`, up to powers of the heights of `g` and `E([[γ, 0], [0, 1]]) g`. -/
private theorem HasRootBounds.exists_norm_mul_mulHeightAff_pow_le (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {m : ℕ}
    {E : GL (Fin (m + 2)) 𝔸[K] →* GL ι 𝔸[K]} (hE : IsWhittakerEmbedding F ψ E) (N : ℕ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (γ : GL (Fin (m + 1)) K) (g : GL ι 𝔸[K]),
      ‖F (E (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0) * g)‖ *
          mulHeightAff (γ.val.row (Fin.last m)) ^ N ≤
        C * dualAugmentedHeight g ^ A *
          dualAugmentedHeight (E (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0) * g) ^ M := by
  obtain ⟨C, A, hC, h⟩ := hF.exists_norm_mul_mulHeight₁_pow_le hψ h1 hK ((m + 1) * N)
  refine ⟨C, A, hC, fun γ g ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_mulHeightAff_le_mulHeight₁_pow_card (γ.val.row (Fin.last m))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeightAff_pos _).le hj N)
    (norm_nonneg _)).trans ?_
  rw [Fintype.card_fin, ← pow_mul, ← dualAugmentedHeight_inv g]
  obtain ⟨a', b', hab', hET⟩ := hE.exists_map_transvectionUnit (Fin.castSucc_ne_last j)
  refine h _ g⁻¹ hab' _ fun t ↦ ?_
  -- conjugating the transvection past `[[γ, 0], [0, 1]]` gives a translation of the last column
  have hconj : leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0 *
      transvectionUnit (Fin.castSucc_ne_last j) t =
        UpperUnitriangularGroup.lastColumnEquiv
            (1, (map (algebraMap K 𝔸[K]) γ).val *ᵥ Pi.single j t) *
          leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0 := by
    rw [transvectionUnit_castSucc_last_eq_leftCornerGL, UpperUnitriangularGroup.coe_lastColumnEquiv]
    simp
  have : E (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0) * g *
      (g⁻¹ * transvectionUnit hab' t * g⁻¹⁻¹) =
        E (UpperUnitriangularGroup.lastColumnEquiv
            (1, (map (algebraMap K 𝔸[K]) γ).val *ᵥ Pi.single j t) : GL _ _) *
          (E (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0) * g) := by
    rw [← mul_assoc (E _) _ g, ← map_mul E, ← hconj, map_mul, hET]
    group
  rw [this, hE.apply_mul, UpperUnitriangularGroup.adjacentChar_lastColumnEquiv, map_one, one_mul]
  simp [mul_comm]

/-- **The inductive step.** Rapid decay in `w p` at `E([[σ p, 0], [0, 1]])`, in size `m`, gives
rapid decay at `E([[σ p, 0], [0, 1]] s q)` in the product of `w p` and the height of the last row of
`s q`. -/
private theorem HasRootBounds.exists_norm_mul_pow_le_step (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {m : ℕ}
    {P Q : Type*} {σ : P → GL (Fin m) K} {s : Q → GL (Fin (m + 1)) K} {w : P → ℝ}
    (hw : ∀ p, 1 ≤ w p)
    (hσ : HasModerateGrowth w fun p ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (σ p)))
    (hs : HasModerateGrowth (fun q ↦ mulHeightAff ((s q).val.row (Fin.last m)))
      fun q ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (s q)))
    {E : GL (Fin (m + 2)) 𝔸[K] →* GL ι 𝔸[K]} (hE : IsWhittakerEmbedding F ψ E)
    (hdecay : ∀ N : ℕ, ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ p g,
      ‖F (E (leftCornerGL (leftCornerGL (map (algebraMap K 𝔸[K]) (σ p)) 0) 0) * g)‖ * w p ^ N ≤
        C * dualAugmentedHeight g ^ A) (R : ℕ) :
    ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ t : (P × Q) × GL ι 𝔸[K],
      ‖F (E (leftCornerGL (map (algebraMap K 𝔸[K])
          (leftCornerGL (σ t.1.1) 0 * s t.1.2)) 0) * t.2)‖ *
        (w t.1.1 * mulHeightAff ((s t.1.2).val.row (Fin.last m))) ^ R ≤
          C * dualAugmentedHeight t.2 ^ A := by
  have hy (q) : 1 ≤ mulHeightAff ((s q).val.row (Fin.last m)) := one_le_mulHeightAff _
  have hv (p : P × Q) : 1 ≤ w p.1 * mulHeightAff ((s p.2).val.row (Fin.last m)) :=
    one_le_mul_of_one_le_of_one_le (hw _) (hy _)
  have hEL := hasModerateGrowth_comp_leftCornerGL_zero hE.growth
  obtain ⟨C₁, n₁, hC₁, h₁⟩ := (hEL.comp hs fun q ↦ zero_le_one.trans (hy q)).exists_nonneg_nat hy
  obtain ⟨C₂, n₂, -, h₂⟩ := (hEL.comp (hasModerateGrowth_leftCornerGL_zero_mul hw hσ hs)
    fun p ↦ zero_le_one.trans (hv p)).exists_nonneg_nat hv
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_dualAugmentedHeight] at h₁ h₂
  refine exists_mul_mul_pow_le_of_forall (B := n₂ * M)
    (fun t : (P × Q) × GL ι 𝔸[K] ↦ zero_le_one.trans (hw t.1.1))
    (fun t ↦ (mulHeightAff_pos _).le) (fun t ↦ one_le_dualAugmentedHeight t.2) (fun N ↦ ?_)
    (fun N ↦ ?_) R
  · -- decay in `w`, from size `m`, applied at the point `E([[s q, 0], [0, 1]]) g`
    obtain ⟨C, A, hC, h⟩ := hdecay N
    refine ⟨C * C₁ ^ A, (n₁ + 1) * A, fun t ↦ ?_⟩
    have hz := one_le_dualAugmentedHeight t.2
    have hy0 := zero_le_one.trans (hy t.1.2)
    have hsplit :
        E (leftCornerGL (map (algebraMap K 𝔸[K]) (leftCornerGL (σ t.1.1) 0 * s t.1.2)) 0) * t.2 =
          E (leftCornerGL (leftCornerGL (map (algebraMap K 𝔸[K]) (σ t.1.1)) 0) 0) *
            (E (leftCornerGL (map (algebraMap K 𝔸[K]) (s t.1.2)) 0) * t.2) := by
      rw [← mul_assoc, ← map_mul E]
      simp
    rw [hsplit]
    refine (h t.1.1 _).trans ?_
    rw [mul_assoc, pow_mul, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dualAugmentedHeight_pos _).le ?_ _) hC
    refine (dualAugmentedHeight_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (h₁ t.1.2)
      (zero_le_one.trans hz)).trans ?_)
    rw [mul_assoc, mul_pow]
    gcongr
    · exact hy _
    · exact Nat.le_succ _
    · exact le_self_pow₀ hz n₁.succ_ne_zero
  · -- decay in the last row
    obtain ⟨C, A, hC, h⟩ := hF.exists_norm_mul_mulHeightAff_pow_le hψ h1 hK hE N
    refine ⟨C * C₂ ^ M, A + M, fun t ↦ ?_⟩
    have hz := (dualAugmentedHeight_pos t.2).le
    have h := h (leftCornerGL (σ t.1.1) 0 * s t.1.2) t.2
    have hrow : (leftCornerGL (σ t.1.1) 0 * s t.1.2).val.row (Fin.last m) =
        (s t.1.2).val.row (Fin.last m) := funext fun j ↦ by
      simp only [Matrix.row_apply, Units.val_mul, coe_leftCornerGL_mul_apply_last]
    rw [hrow] at h
    refine h.trans ?_
    have := pow_le_pow_left₀ (dualAugmentedHeight_pos _).le ((dualAugmentedHeight_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (h₂ t.1) hz)) M
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    simp only [mul_pow, pow_add, ← pow_mul]
    ring

/-- **Decay along the cosets**, for representatives of controlled height and a homomorphism `E`. The
representatives `σ` and the function `w` do not depend on `E`. -/
private theorem HasRootBounds.exists_repr_norm_mul_pow_le (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (m : ℕ) :
    ∃ (σ : UpperUnitriangularQuotient (Fin m) K → GL (Fin m) K)
      (w : UpperUnitriangularQuotient (Fin m) K → ℝ), (∀ q, Quotient.mk _ (σ q) = q) ∧
      (∀ q, 1 ≤ w q) ∧ (∃ r : ℕ, Summable fun q ↦ (w q ^ r)⁻¹) ∧
      HasModerateGrowth w (fun q ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (σ q))) ∧
      ∀ E : GL (Fin (m + 1)) 𝔸[K] →* GL ι 𝔸[K], IsWhittakerEmbedding F ψ E →
        ∀ R : ℕ, ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ q g,
          ‖F (E (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0) * g)‖ * w q ^ R ≤
            C * dualAugmentedHeight g ^ A := by
  induction m with
  | zero =>
    obtain ⟨C, hC, h⟩ := hF.exists_norm_le
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun q ↦ ?_, fun _ ↦ le_rfl, ⟨0, Summable.of_finite⟩, .const _,
      fun E _ R ↦ ⟨C, M, hC, fun q g ↦ by
        rw [map_one, leftCornerGL_one_zero, map_one, one_mul, one_pow, mul_one]
        exact h g⟩⟩
    induction q using Quotient.inductionOn with | h x => rw [Subsingleton.elim x 1]
  | succ m ih =>
    obtain ⟨σ, w, hσ, hw, ⟨r, hr⟩, hσw, hdecay⟩ := ih
    obtain ⟨s, hs, hsH⟩ := exists_row_eq_hasModerateGrowth K (Fin.last m)
    have hsH' : HasModerateGrowth (fun ξ ↦ mulHeightAff ((s ξ).val.row (Fin.last m)))
        fun ξ ↦ dualAugmentedHeight (map (algebraMap K 𝔸[K]) (s ξ)) := by simpa only [hs] using hsH
    obtain ⟨r', hr'⟩ := exists_summable_mulHeightAff_pow_inv K (Fin (m + 1))
    set e := UpperUnitriangularQuotient.lastRowEquiv s hs
    refine ⟨fun q ↦ leftCornerGL (σ (e.symm q).1) 0 * s (e.symm q).2,
      fun q ↦ w (e.symm q).1 * mulHeightAff (e.symm q).2.val, fun q ↦ ?_,
      fun q ↦ one_le_mul_of_one_le_of_one_le (hw _) (one_le_mulHeightAff _),
      ⟨r + r', e.summable_iff.1 ?_⟩, ?_, fun E hE R ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := e.surjective q
      beta_reduce
      rw [e.symm_apply_apply, ← UpperUnitriangularQuotient.lastRowEquiv_mk s hs, hσ]
    · simp only [Function.comp_def, e.symm_apply_apply]
      refine (hr.mul_of_nonneg (hr'.comp_injective (Subtype.val_injective (p := (· ≠ 0))))
        (fun p ↦ by have := hw p; positivity)
        fun ξ ↦ inv_nonneg.2 (pow_nonneg (mulHeightAff_pos _).le _)).of_nonneg_of_le
        (fun p ↦ by have := hw p.1; have := mulHeightAff_pos p.2.val; positivity) fun p ↦ ?_
      have h1 := hw p.1
      have h2 := one_le_mulHeightAff p.2.val
      rw [Function.comp_apply, ← mul_inv, mul_pow]
      gcongr <;> omega
    · have h0 (q) : 0 ≤ w (e.symm q).1 * mulHeightAff (e.symm q).2.val :=
        mul_nonneg (zero_le_one.trans (hw _)) (mulHeightAff_pos _).le
      have h := hasModerateGrowth_leftCornerGL_zero_mul hw hσw hsH'
      simp only [hs] at h
      exact h.comp (φ := e.symm) (.height h0) h0
    · -- the induction hypothesis for `x ↦ E([[x, 0], [0, 1]])`
      have hd := hdecay _ hE.comp_stabilizeGL
      simp only [MonoidHom.comp_apply, ← leftCornerGL_zero] at hd
      obtain ⟨C, A, hC, h⟩ := hF.exists_norm_mul_pow_le_step hψ h1 hK hw hσw hsH' hE hd R
      exact ⟨C, A, hC, fun q g ↦ by simpa only [hs] using h (e.symm q, g)⟩

/-! ### Decay along the cosets -/

variable {n : ℕ} {F : GL (Fin (n + 1)) 𝔸[K] → ℂ}

/-- **Rapid decay along `Nₙ(K) \ GLₙ(K)`.** Let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`, and let `F` be a function on `GLₙ₊₁(𝔸)` with root bounds and with
`F(u g) = ψ(u₁₂ + ⋯ + uₙ,ₙ₊₁) F(g)` for all upper-unitriangular `u` over `𝔸`. There is a function
`w ≥ 1` on `Nₙ(K) \ GLₙ(K)`, with `∑ w⁻ʳ` finite for some `r`, such that for every `R` there are `C`
and `A` with `‖F([[γ, 0], [0, 1]] g)‖ w(γ)ᴿ ≤ C ‖g‖ᴬ` for all `γ ∈ GLₙ(K)` and `g ∈ GLₙ₊₁(𝔸)`. -/
theorem HasRootBounds.exists_norm_leftCornerGL_map_zero_mul_mul_pow_le (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hFψ : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) g,
      F (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * F g) :
    ∃ w : UpperUnitriangularQuotient (Fin n) K → ℝ, (∀ q, 1 ≤ w q) ∧
      (∃ r : ℕ, Summable fun q ↦ (w q ^ r)⁻¹) ∧
      ∀ R : ℕ, ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧ ∀ (γ : GL (Fin n) K) (g : GL (Fin (n + 1)) 𝔸[K]),
        ‖F (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0 * g)‖ * w (Quotient.mk _ γ) ^ R ≤
          C * dualAugmentedHeight g ^ A := by
  obtain ⟨σ, w, hσ, hw, hr, -, hdecay⟩ := hF.exists_repr_norm_mul_pow_le hψ h1 hK n
  refine ⟨w, hw, hr, fun R ↦ ?_⟩
  obtain ⟨C, A, hC, h⟩ := hdecay (MonoidHom.id _)
    ⟨.height fun x ↦ (dualAugmentedHeight_pos x).le, hFψ, fun hab ↦ ⟨_, _, hab, fun _ ↦ rfl⟩⟩ R
  refine ⟨C, A, hC, fun γ g ↦ ?_⟩
  rw [UpperUnitriangularQuotient.apply_leftCornerGL_map_zero_mul_eq_of_mk_eq (F := F) (fun u g ↦ by
    rw [hFψ, UpperUnitriangularGroup.adjacentChar_map_eq_one (a := 1) hK fun _ ↦ one_mem _,
      Circle.coe_one, one_mul]) (hσ (Quotient.mk _ γ)).symm]
  exact h _ g

/-- **A summable majorant.** In the situation of
`HasRootBounds.exists_norm_leftCornerGL_map_zero_mul_mul_pow_le` there is, for every `B`, a summable
function `b` on `Nₙ(K) \ GLₙ(K)` with `‖F([[γ, 0], [0, 1]] g)‖ ≤ b(γ)` for all `γ ∈ GLₙ(K)` and all
`g ∈ GLₙ₊₁(𝔸)` of height at most `B`. -/
theorem HasRootBounds.exists_summable_norm_leftCornerGL_map_zero_mul_le (hF : HasRootBounds F M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hFψ : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) g,
      F (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * F g) (B : ℝ) :
    ∃ b : UpperUnitriangularQuotient (Fin n) K → ℝ, Summable b ∧
      ∀ (γ : GL (Fin n) K) (g : GL (Fin (n + 1)) 𝔸[K]), dualAugmentedHeight g ≤ B →
        ‖F (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0 * g)‖ ≤ b (Quotient.mk _ γ) := by
  obtain ⟨w, hw, ⟨r, hr⟩, hdecay⟩ :=
    hF.exists_norm_leftCornerGL_map_zero_mul_mul_pow_le hψ h1 hK hFψ
  obtain ⟨C, A, hC, h⟩ := hdecay r
  refine ⟨fun q ↦ C * B ^ A * (w q ^ r)⁻¹, hr.mul_left _, fun γ g hg ↦ ?_⟩
  beta_reduce
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans_le (hw _)) r)]
  have := (dualAugmentedHeight_pos g).le
  exact (h γ g).trans (by gcongr)

end TauCeti.GlobalNumberFields
