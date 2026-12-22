/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Terms
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Rational
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair.Absolute

/-!
# Data whose theta terms are integrable

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V` over `V₀`, and `T` a
second framed hermitian space. The theta kernel of the pair `(V, T)` is the sum of its terms
`θ_ξ(f; g, h)` at the rational `n′ × p` matrices `ξ` (`TauCeti.IsotropicSplitting.thetaTerm`). This
file gives a condition on the finite part of `f` under which the sum of the absolute values of the
terms decays rapidly in `h`, for fixed `g`. For such data the kernel may be integrated term by term
against every weight of moderate growth.

The condition concerns the columns of `(k | ι)`, which span the orthogonal complement of the
isotropic space spanned by `k`. In the coordinates of `V · g` they form the matrix
`B = (x_V g)⁻¹ (k | ι)`, with columns `b_j`. Let `φ` be a ring homomorphism from the finite adeles
to a nonzero semiring. If `f` is supported on finite adelic matrices `y` for which the transpose
`φ(y B)ᵀ` has a left inverse, the terms decay; if the semiring is commutative, the condition says
that `φ(y B)` has a right inverse. Each term is invariant under the Heisenberg translations by the
maps `z ⟨b_j, ·⟩`. When `h` has large height, the lattice of `T · h` has a short isotropic vector
`d ≠ 0`, and by the support condition the maps `d ⟨b_j, ·⟩` pair nontrivially with the support of
`f`: the `b_j` and `d` form a short pair (`TauCeti.WeilData.IsShortPair`) for all terms at once.

## Main results

* `TauCeti.IsotropicSplitting.exists_tsum_enorm_thetaTerm_mul_height_pow_le`: under the support
  condition, `(∑_ξ |θ_ξ(v ⊗ Ψ·f₀; g, h)|) ht_T(h)^N ≤ C M_M(v)` for all `h`.
* `TauCeti.IsotropicSplitting.hasIntegrableTerms_realIntegrated_schrodingerOp`: such data have
  integrable terms against weights of moderate growth, for every finite measure.
* `TauCeti.IsotropicSplitting.hasIntegrableTerms_localDatum`: the case of a local datum.
* `TauCeti.IsotropicSplitting.hasIntegrableTerms_localDatum_adelicUnipotent_mul_adelicLevi`: for
  `g = n(c, r) m(m, g₀)` in the parabolic subgroup of `D`, the support condition may be checked on
  the adelic frames of `D`, independently of `g`.

## Attribution

Ported from `New.Space.Splitting.exists_isShortPair_sum_homSlice`,
`New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le` and
`New.Space.Splitting.hasIntegrableTerms_integrated_schrodingerOp` in
`src/Lib/Weil/DualPair/ThetaIntegrals.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean). There the
sum of the terms is shown to be bounded in `h`; here it decays faster than every power of the
height, so that weights of moderate growth are allowed.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))

/-! ### A short pair for all terms -/

section ShortPair

variable {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  {R : Type*} [Semiring R] [Nontrivial R]

/-- **A short pair for all terms at once.** Let `Ψ` be supported on finite adelic `n′ × n` matrices
`y` for which `φ(y B)ᵀ` has a left inverse, where `B = (x_V g)⁻¹ (k | ι)`. Let `m ≠ 0` be such that
the multiples by `m` of the columns of `(k | ι)` lie in the lattice of `V · g` and have length at
most `Z`. If `T` has height greater than two at `h`, these multiples and a shortest vector of the
lattice of `T · h` form a short pair of size `2 Z / ht_T(h)` for every linear combination of the
forms `f ↦ θ₀(f[x_T⁻¹ ξ])`. -/
private theorem exists_isShortPair_sum_smul_homSlice
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ) (φ : 𝔸ᶠ[E] →+* R)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} {g : adelicUnitaryGroup E s} {h : adelicUnitaryGroup E s'}
    (h_supp : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' (p ⊕ n₀) R,
      L * ((of (Function.curry y) * ((↑(MulOpposite.op g • V).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) *
        (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E]))).map φ)ᵀ = 1)
    {m : ℕ} (hm : m ≠ 0) {Z : ℝ}
    (hmem : ∀ j, m • (D.k.fromCols D.ι).col j ∈ (MulOpposite.op g • V).lattice)
    (hlen : ∀ j, (MulOpposite.op g • V).vectorLength (m • (D.k.fromCols D.ι).col j) ≤ Z)
    (hh : 2 < T.height h) (I : Finset (Matrix n' p E)) (u : Matrix n' p E → ℂ) :
    ∃ (d : Unit → n' → E) (c : p ⊕ n₀ → n → E) (x y : ℝ),
      W.IsShortPair V T g h (∑ ξ ∈ I, u ξ • θ₀ ∘L D.homSlice T W μ θ θ₀
        (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
          ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)))
        Ψ d c x y (Z * 1 * (2 / T.height h)) := by
  obtain ⟨d, hd_mem, hd_ne, hd_iso, hd_len⟩ :=
    T.exists_isotropic_vectorLength_eq_inv_height (one_lt_two.trans hh)
  refine ⟨fun _ ↦ d, fun j ↦ m • (D.k.fromCols D.ι).col j, 2 / T.height h, Z,
    { mem_lattice_target := fun _ ↦ hd_mem
      vectorLength_target_le := fun _ ↦ hd_len.trans_le ?_
      mem_lattice_source := hmem
      vectorLength_source_le := hlen
      mul_le := by rw [mul_one, mul_comm]
      isotropic := .inl fun _ _ ↦ by rwa [FramedHermitianSpace.gramForm_apply]
      invariant := fun z f ↦ ?_
      support_or_mean_eq_zero := .inl fun y hy h_zero ↦ ?_ }⟩
  · rw [inv_eq_one_div]
    gcongr
    exact one_le_two
  · -- The translation is by the rational map `z (m (k | ι))ᴴ J`, which kills `k`.
    have h_vec : ∑ j, V.rankOneMap (z j) (m • (D.k.fromCols D.ι).col j) =
        vec ((of fun i j ↦ z j i) * ((m : E) • D.k.fromCols D.ι)ᴴ * V.gram)ᵀ := by
      ext q
      simp only [Finset.sum_apply, FramedHermitianSpace.rankOneMap_apply, vec, transpose_apply,
        Matrix.mul_assoc, Matrix.mul_apply (M := of _), of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp [vecMul, dotProduct, Matrix.mul_apply, nsmul_eq_mul]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, h_vec,
      D.apply_homSlice_dataHeisenbergRep_rationalVectors_frame T W μ θ₀ hθ]
  · -- The pairing of `d` with the unscaled columns is nonzero, and `m` is invertible.
    refine φ.conjTranspose_mul_mul_ne_zero_of_transpose (MulOpposite.op h • T).frame.2⁻¹
      hd_ne 1 (h_supp y hy) ?_
    have hm' : IsUnit (m : 𝔸ᶠ[E]) := by
      simpa using (IsUnit.mk0 (m : E) (Nat.cast_ne_zero.2 hm)).map (algebraMap E 𝔸ᶠ[E])
    have h_col : (of fun l j ↦ ((MulOpposite.op g • V).rationalVectors
        (m • (D.k.fromCols D.ι).col j)).2 l) = (m : 𝔸ᶠ[E]) •
          ((↑(MulOpposite.op g • V).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) *
            (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E])) := by
      ext l j
      simp [FramedHermitianSpace.rationalVectors_apply, Matrix.mul_apply, mulVec, dotProduct,
        Finset.mul_sum, nsmul_eq_mul, mul_left_comm]
    rw [h_col, Matrix.mul_smul, hm'.smul_eq_zero] at h_zero
    simpa only [FramedHermitianSpace.rationalVectors_apply, replicateCol, Units.val_one,
      Matrix.mul_one, Matrix.mul_assoc] using h_zero

end ShortPair

/-! ### Rapid decay of the sum of the terms -/

variable {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {P : Set (HeightOneSpectrum (𝓞 E))} {R : Type*} [Semiring R] [Nontrivial R]
  [μ.IsAddRightInvariant] (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **Rapid decay of the sum of the terms.** Fix `g ∈ G(s)`. Let `P` be disjoint from its conjugate,
`Ψ` Schwartz-Bruhat above `P` on finite adelic `n′ × n` matrices, and `f₀` a finite datum. Suppose
that, for a ring homomorphism `φ` from the finite adeles to a nonzero semiring, `φ(y B)ᵀ` has a left
inverse whenever `Ψ(y) ≠ 0`, where `B = (x_V g)⁻¹ (k | ι)`. For every `N` there are `M` and `C` with
`(∑_ξ |θ_ξ(v ⊗ Ψ·f₀; g, h)|) ht_T(h)^N ≤ C M_M(v)` for all `h ∈ G(s′)` and all Fock vectors `v` of
finite moment `M_M(v)`, the sum running over the rational `n′ × p` matrices `ξ`. Here `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for
a finite right-invariant measure on its core quotient, and `μ` is right-invariant. -/
theorem exists_tsum_enorm_thetaTerm_mul_height_pow_le (φ : 𝔸ᶠ[E] →+* R)
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ) (g : adelicUnitaryGroup E s)
    (h_supp : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' (p ⊕ n₀) R,
      L * ((of (Function.curry y) * ((↑(MulOpposite.op g • V).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) *
        (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E]))).map φ)ᵀ = 1)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N : ℕ) :
    ∃ (M : ℕ) (C : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (h : adelicUnitaryGroup E s'), Fock.moment M v ≠ ⊤ →
      (∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ (W.realIntegrated (pairSigns s' s) v
        (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀))
          g ξ h‖ₑ) * ENNReal.ofReal (T.height h ^ N) ≤
        ENNReal.ofReal (C * (Fock.moment M v).toReal) := by
  obtain ⟨m, hm, hmem⟩ := (MulOpposite.op g • V).exists_forall_nsmul_mem_lattice
    (D.k.fromCols D.ι).col
  obtain ⟨Z, hlen⟩ := Finite.exists_le fun j ↦
    (MulOpposite.op g • V).vectorLength (m • (D.k.fromCols D.ι).col j)
  obtain ⟨Y, hY, A, h_growth⟩ := D.exists_tsum_enorm_thetaTerm_le T W μ a b h₄ h₇ hθ hθ₀ g
  -- The estimate for the family of forms `f ↦ θ₀(f[x_T⁻¹ ξ])`, for `ρ = 1` and `H = ht_T(h)`.
  obtain ⟨C, h_decay⟩ := W.exists_tsum_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ hf₀ N A Y Z
    (Matrix n' p E) Unit (p ⊕ n₀)
  let ℓ (ξ : Matrix n' p E) : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ := θ₀ ∘L D.homSlice T W μ θ θ₀
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
  have hℓ (f : W.spaceOfData (pairSigns s' s)) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
      ℓ ξ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) = D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
    rw [thetaTerm_def, ContinuousLinearMap.comp_apply]
  refine ⟨N + A, C, fun v h hv ↦ ?_⟩
  have h_bound (f : W.spaceOfData (pairSigns s' s)) (I : Finset (Matrix n' p E)) :
      ∑ ξ ∈ I, ‖ℓ ξ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖ ≤
        Y * ‖f‖ * (1 * T.height h) ^ A := by
    have hh := (T.height_pos h).le
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [ofReal_norm, hℓ, one_mul]
    exact (sum_le_tsum I).trans (h_growth f h)
  obtain ⟨h_summable, h_le⟩ := h_decay V T v g h ℓ 1 (T.height h) hv le_rfl (T.height_pos h)
    h_bound fun hh I u _ ↦
      D.exists_isShortPair_sum_smul_homSlice T W μ θ₀ hθ φ h_supp hm hmem hlen hh I u
  simp only [hℓ, one_pow, mul_one] at h_summable h_le
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (h_summable _),
    ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h_le

/-! ### Data with integrable terms -/

variable [MeasurableSpace (adelicUnitaryGroup E s')] (ν : Measure (adelicUnitaryGroup E s'))
  [IsFiniteMeasure ν] {y : adelicUnitaryGroup E s' → ℂ} (hy : T.HasModerateGrowth y)

include hθ hθ₀ hy in
/-- **Data with integrable terms.** Under the support condition of
`TauCeti.IsotropicSplitting.exists_tsum_enorm_thetaTerm_mul_height_pow_le`, the datum `v ⊗ Ψ·f₀` of
a Fock vector `v` of finite moments has integrable terms at `g` against every weight `y` of moderate
growth, for every finite measure `ν` on `G(s′)`. -/
theorem hasIntegrableTerms_realIntegrated_schrodingerOp (φ : 𝔸ᶠ[E] →+* R)
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ) (g : adelicUnitaryGroup E s)
    (h_supp : ∀ y, Ψ y ≠ 0 → ∃ L : Matrix n' (p ⊕ n₀) R,
      L * ((of (Function.curry y) * ((↑(MulOpposite.op g • V).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) *
        (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E]))).map φ)ᵀ = 1)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s))
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν (W.realIntegrated (pairSigns s' s) v
      (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀))
        g y := by
  obtain ⟨K, B, hK⟩ := T.hasModerateGrowth_iff.1 hy
  obtain ⟨M, C, h_decay⟩ := D.exists_tsum_enorm_thetaTerm_mul_height_pow_le T W μ h₄ h₇ a b hθ hθ₀
    φ hc hΨ g h_supp hf₀ B
  rw [hasIntegrableTerms_iff]
  -- The integrand is at most `C M_M(v) |K|`, and the measure is finite.
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (C * (Fock.moment M v).toReal) *
    ENNReal.ofReal |K|) fun h ↦ ?_).trans_lt ?_
  · have h_y : ‖y h‖ₑ ≤ ENNReal.ofReal (T.height h ^ B) * ENNReal.ofReal |K| := by
      have hh := (T.height_pos h).le
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.ofReal_le_ofReal ((hK h).trans (by gcongr; exact le_abs_self K))
    simp only [eNorm_mul, ENNReal.tsum_mul_right]
    grw [h_y, ← mul_assoc, h_decay v h (hv.moment_ne_top M)]
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top ν _)

include hθ hθ₀ hy in
/-- **Local data with integrable terms.** Let `π : 𝔸_f → F` read the components at a set `A` of
places disjoint from its conjugate, and let `Ψ` be locally constant with compact support on the
`n′ × n` matrices over the nonzero ring `F`. If `(z π(B))ᵀ` has a left inverse whenever
`Ψ(z) ≠ 0`, where `B = (x_V g)⁻¹ (k | ι)`, then the local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock vector
`v` of finite moments has integrable terms at `g` against every weight of moderate growth, for every
finite measure on `G(s′)`. -/
theorem hasIntegrableTerms_localDatum {F : Type*} [Ring F] [Nontrivial F] [TopologicalSpace F]
    {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (hπ : ReadsAt O A π)
    (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ) (g : adelicUnitaryGroup E s)
    (h_supp : ∀ z, Ψ.val z ≠ 0 → ∃ L : Matrix n' (p ⊕ n₀) F,
      L * (of (Function.curry z) * ((↑(MulOpposite.op g • V).frame.2⁻¹ : Matrix n n 𝔸ᶠ[E]) *
        (D.k.fromCols D.ι).map (algebraMap E 𝔸ᶠ[E])).map π)ᵀ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν (W.localDatum (pairSigns s' s) hc hπ Ψ v) g y := by
  rw [localDatum_def]
  refine D.hasIntegrableTerms_realIntegrated_schrodingerOp T W μ h₄ h₇ a b hθ hθ₀ ν hy π hc
    (hπ.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property)) g (fun z hz ↦ ?_)
    (W.dataVacuum_mem_finitePart _) hv
  rw [Matrix.map_mul]
  exact h_supp (π ∘ z) hz

include hθ hθ₀ hy in
/-- **Local data with integrable terms on the parabolic subgroup.** Let `π`, `A` and `Ψ` be as in
`TauCeti.IsotropicSplitting.hasIntegrableTerms_localDatum`. If `(z π(K | I))ᵀ` has a left inverse
whenever `Ψ(z) ≠ 0`, where `K = x_V⁻¹ k` and `I = x_V⁻¹ ι x_{V₀}` are the finite adelic frames of
`D`, then the local datum `v ⊗ (Ψ ∘ π)·vac` of a Fock vector `v` of finite moments has integrable
terms at every point `n(c, r) m(m, g₀)` against every weight of moderate growth, for every finite
measure on `G(s′)`. For instance `Ψ` may be the standard datum, for the adapted frame of `D`, of a
function on `n′ × (p ⊕ n₀)` matrices supported on matrices with a right inverse. -/
theorem hasIntegrableTerms_localDatum_adelicUnipotent_mul_adelicLevi {F : Type*} [CommRing F]
    [Nontrivial F] [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
    {π : 𝔸ᶠ[E] →+* F} (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (hπ : ReadsAt O A π) (Ψ : LocallyConstant.compactlySupported ℂ (n' × n → F) ℂ)
    {j : Eˣ} (hj : star (j : E) = -j) (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (r : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀)
    (h_supp : ∀ z, Ψ.val z ≠ 0 → ∃ L : Matrix n' (p ⊕ n₀) F, L * (of (Function.curry z) *
      (D.finiteSplitting.k.fromCols D.finiteSplitting.ι).map π)ᵀ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))}
    (hv : Fock.HasFiniteMoments v) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν (W.localDatum (pairSigns s' s) hc hπ Ψ v)
      (D.adelicUnipotent hj c r * D.adelicLevi (m, g₀)) y := by
  refine D.hasIntegrableTerms_localDatum T W μ h₄ h₇ a b hθ hθ₀ ν hy hc hπ Ψ _ (fun z hz ↦ ?_) hv
  -- The frame at `n(c, r) m(m, g₀)` differs from `(K | I)` by a factor on the right.
  obtain ⟨L, hL⟩ := h_supp z hz
  rw [← D.inv_frame_snd_adelicUnipotent_mul_adelicLevi_smul_mul_fromCols_mul_fromBlocks
    hj c r m g₀, Matrix.map_mul, ← Matrix.mul_assoc, transpose_mul, ← Matrix.mul_assoc] at hL
  exact ⟨_, hL⟩

end IsotropicSplitting

end TauCeti
