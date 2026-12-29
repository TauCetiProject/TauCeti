/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.LinearAlgebra.LinearIndependent.Polynomial
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.PolynomialAction
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# Principal parts and the free `ℂ[J]`-module of weak forms

For a representation `ρ` and an exponent `η`, this file uses the existing space
`vectorWeakForms k ρ`, its gauged coefficients and its inclusive principal-part map
`gaugePrincipalMap k ρ η hη`. The principal part includes the coefficient at `q⁰`.
No normalization of the real parts of the complex exponents is assumed.

Under the explicit hypothesis that the principal-part map is bijective, its preimages
`X(j;n)` of `q⁻ⁿ eⱼ` form a complex basis. Multiplication by `jᵐ` shifts the lowest
Laurent degree by `-m` and preserves the coefficient there (`gaugeCoeff_X_pow_smul`).
The degree-zero preimages `X(j;0)` form a polynomial basis, with `X` acting as `j`, and
every weak form is `F(τ) = Ξ(τ) p(j(τ))` at every point of the upper half-plane.
The bijectivity of `gaugePrincipalMap k ρ η hη` is assumed; existence of an exponent and the
index formula are not proved.

## Main declarations

* `principalPartBasis`, `gaugePrincipalMap_principalPartBasis`, `principalPartBasis_repr_apply`:
  the complex basis and its principal-part coordinates.
* `gaugeCoeff_X_pow_smul`: the shift of the lowest gauged Laurent coefficient.
* `polynomialFundamentalBasis`: the degree-zero preimages form a basis over `ℂ[X]`.
* `fundamentalMatrix`, `fundamentalMatrix_def`, `fundamentalMatrix_col`: the basis frame matrix.
* `coe_eq_fundamentalMatrix_mulVec_iff`: polynomial coordinates characterize reconstruction.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, equation (23), equation (27) and Theorem 3.3(a).
-/

public noncomputable section

open Complex Filter Function Matrix
open scoped MatrixGroups Topology UpperHalfPlane Manifold

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℤ}
  {ρ : SL(2, ℤ) →* GL ι ℂ} (F : vectorWeakForms w ρ) {η : ι → ℂ}

/-- Multiplication by a polynomial in `j` multiplies the gauged Laurent expansion by the
Laurent expansion of that polynomial in `j`. -/
theorem laurentQExpansion_gaugeComponent_smul (hη : IsExponent ρ η)
    (P : Polynomial ℂ) (i : ι) :
    UpperHalfPlane.laurentQExpansion 1 (gaugeComponent η (P • F : vectorWeakForms w ρ) i) =
      UpperHalfPlane.laurentQExpansion 1 (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) P) *
        UpperHalfPlane.laurentQExpansion 1 (gaugeComponent η F i) := by
  have hfun : gaugeComponent η (P • F : vectorWeakForms w ρ) i =
      (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) P) * gaugeComponent η F i := by
    funext τ
    simp only [gaugeComponent_apply, coe_smul_polynomial, Pi.smul_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  rw [hfun, UpperHalfPlane.laurentQExpansion_mul
    (Polynomial.meromorphicAt_cuspFunction_aeval_j P)
    (IsVectorWeakForm.meromorphicAt_cuspFunction_gaugeComponent
      (mem_vectorWeakForms_iff.mp F.property) hη i)]

/-- **The principal-part preimages.** If `P_η = gaugePrincipalMap w ρ η hη` is bijective, the
forms `X(j;n) = P_η⁻¹(q⁻ⁿ eⱼ)` are a complex basis of the weak forms. -/
def principalPartBasis
    (hη : IsExponent ρ η)
    (hbij : Bijective (gaugePrincipalMap w ρ η hη)) :
    Module.Basis (Σ _ : ι, ℕ) ℂ (vectorWeakForms w ρ) :=
  (Pi.basis fun _ : ι ↦ Finsupp.basisSingleOne).map
    (LinearEquiv.ofBijective _ hbij).symm

/-- The principal part of `X(j;n)` is the single coefficient `1` at `q⁻ⁿ` in row `j`. -/
@[simp]
theorem gaugePrincipalMap_principalPartBasis
    (hη : IsExponent ρ η)
    (hbij : Bijective (gaugePrincipalMap w ρ η hη)) (j : ι) (n : ℕ) :
    gaugePrincipalMap w ρ η hη (principalPartBasis hη hbij ⟨j, n⟩) =
      Pi.single j (Finsupp.single n 1) := by
  rw [principalPartBasis, Module.Basis.map_apply]
  have h := (LinearEquiv.ofBijective _ hbij).apply_symm_apply
    ((Pi.basis fun _ : ι ↦ Finsupp.basisSingleOne) ⟨j, n⟩)
  rw [LinearEquiv.ofBijective_apply] at h
  rw [h]
  simp [Pi.basis_apply]

/-- The complex basis coordinate of a weak form is its inclusive principal-part coefficient. -/
@[simp] theorem principalPartBasis_repr_apply
    (hη : IsExponent ρ η)
    (hbij : Bijective (gaugePrincipalMap w ρ η hη)) (j : ι) (n : ℕ) :
    (principalPartBasis hη hbij).repr F ⟨j, n⟩ = gaugePrincipalMap w ρ η hη F j n := by
  simp [principalPartBasis, Module.Basis.map_repr, Pi.basis_repr]

/-- **Multiplication by `jᵐ` shifts the lower exponent bound by `-m`.** If the gauged
coefficients of `Fᵢ` vanish below `N`, those of `jᵐ Fᵢ` vanish below `N - m`, with the same
coefficient at the new bound. -/
theorem gaugeCoeff_X_pow_smul
    (hη : IsExponent ρ η)
    (m : ℕ) (i : ι) {N : ℤ} (hF : ∀ n < N, gaugeCoeff η F i n = 0) :
    (∀ n < N - m,
      gaugeCoeff η ((Polynomial.X ^ m : Polynomial ℂ) • F : vectorWeakForms w ρ) i n = 0) ∧
      gaugeCoeff η ((Polynomial.X ^ m : Polynomial ℂ) • F : vectorWeakForms w ρ) i (N - m) =
        gaugeCoeff η F i N := by
  have hF' : ∀ n < N,
      (UpperHalfPlane.laurentQExpansion 1 (gaugeComponent η F i)).coeff n = 0 := by
    simpa only [gaugeCoeff_def] using hF
  have hjm : UpperHalfPlane.laurentQExpansion 1
      (fun τ : ℍ ↦ Polynomial.aeval (ModularForm.j τ) (Polynomial.X ^ m : Polynomial ℂ)) =
      UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m := by
    rw [Polynomial.laurentQExpansion_aeval_j, Polynomial.eval₂_X_pow]
  have hj : ∀ n ∈ (UpperHalfPlane.laurentQExpansion 1 ModularForm.j).support, -1 ≤ n :=
    fun n hn ↦ WithTop.coe_le_coe.mp (ModularForm.orderTop_laurentQExpansion_j.ge.trans
      (HahnSeries.orderTop_le_of_coeff_ne_zero hn))
  have hjCoeff : (UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ m).coeff (-(m : ℤ)) = 1 := by
    simpa [ModularForm.laurentQExpansion_j_coeff_neg_one] using
      HahnSeries.coeff_pow_nsmul_of_forall_le hj m
  have hFsupp : ∀ n ∈ (UpperHalfPlane.laurentQExpansion 1
      (gaugeComponent η F i)).support, N ≤ n :=
    fun n hn ↦ not_lt.mp fun h ↦ hn (hF' n h)
  have hsum : N - m = -(m : ℤ) + N := by ring
  simp only [gaugeCoeff_def, laurentQExpansion_gaugeComponent_smul F hη, hjm]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · by_contra h
    have hle := HahnSeries.add_le_of_mem_support_mul
      (HahnSeries.nsmul_le_of_mem_support_pow hj m) hFsupp n h
    simp only [nsmul_eq_mul] at hle
    omega
  · rw [hsum, HahnSeries.coeff_mul_add_of_forall_le
      (fun n hn ↦ by simpa using HahnSeries.nsmul_le_of_mem_support_pow hj m n hn)
      hFsupp, hjCoeff, one_mul]

section Generation

variable (hη : IsExponent ρ η)
  (hbij : Bijective (gaugePrincipalMap w ρ η hη))

/-- The principal part of `X(j;0)` is `eⱼ` in degree `0`. -/
private theorem gaugePrincipalMap_basis_zero (j i : ι) (n : ℕ) :
    gaugePrincipalMap w ρ η hη (principalPartBasis hη hbij ⟨j, 0⟩) i n =
      if i = j ∧ n = 0 then 1 else 0 := by
  rw [gaugePrincipalMap_principalPartBasis]
  by_cases hij : i = j
  · subst hij
    by_cases hn : n = 0 <;> simp [hn]
  · simp [hij]

/-- The degree-zero principal-part preimage lies in the weak forms with no negative
gauged coefficients. -/
private theorem principalPartBasis_zero_mem_boundedWeakForms (j : ι) :
    principalPartBasis hη hbij ⟨j, 0⟩ ∈ boundedWeakForms w ρ η hη 0 := by
  apply gaugePrincipalMap_mem_cutoffParts_iff.mp
  apply mem_cutoffParts_iff.mpr
  intro i n hn
  rw [gaugePrincipalMap_basis_zero hη hbij j i n]
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hn
  simp [hn0]

/-- `jᵐ X(j;0)` has principal part `eⱼ q⁻ᵐ` in degrees at least `m`. -/
private theorem gaugePrincipalMap_X_pow_smul_basis (m : ℕ) (j i : ι) (n : ℕ) (hn : m ≤ n) :
    gaugePrincipalMap w ρ η hη
      ((Polynomial.X ^ m : Polynomial ℂ) • principalPartBasis hη hbij ⟨j, 0⟩) i n =
      if i = j ∧ n = m then 1 else 0 := by
  have hg := gaugeCoeff_X_pow_smul (principalPartBasis hη hbij ⟨j, 0⟩) hη m i (N := 0)
    fun k hk ↦ mem_boundedWeakForms_iff.mp
      (principalPartBasis_zero_mem_boundedWeakForms hη hbij j) i k (by simpa using hk)
  rw [gaugePrincipalMap_apply]
  rcases hn.lt_or_eq with hlt | heq
  · rw [hg.1 _ (by omega)]
    simp [show n ≠ m by omega]
  · subst heq
    rw [show -(m : ℤ) = 0 - m by ring, hg.2]
    have h0 := gaugePrincipalMap_basis_zero hη hbij j i 0
    rw [gaugePrincipalMap_apply, Nat.cast_zero, neg_zero] at h0
    rw [h0]
    simp

/-- The principal part of `∑ cⱼ jᵐ X(j;0)` in degrees at least `m`. -/
private theorem gaugePrincipalMap_sum_X_pow_smul_basis (m : ℕ) (c : ι → ℂ) (i : ι) (n : ℕ)
    (hn : m ≤ n) :
    gaugePrincipalMap w ρ η hη (∑ j, c j • ((Polynomial.X ^ m : Polynomial ℂ) •
      principalPartBasis hη hbij ⟨j, 0⟩)) i n = if n = m then c i else 0 := by
  simp only [map_sum, map_smul, Finset.sum_apply, FunLike.coe_sum, Pi.smul_apply, smul_apply,
    smul_eq_mul, gaugePrincipalMap_X_pow_smul_basis hη hbij m _ i n hn]
  by_cases h : n = m <;> simp [h]

/-- One step of the pole-degree induction: subtracting `∑ cⱼ jᴺ X(j;0)` from a weak form whose
principal part vanishes above degree `N` leaves one vanishing in degree `N` and above. -/
private theorem exists_lower_principalPart (N : ℕ) (F : vectorWeakForms w ρ)
    (hF : ∀ i n, N < n → gaugePrincipalMap w ρ η hη F i n = 0) :
    ∃ G : vectorWeakForms w ρ, (∀ i n, N ≤ n → gaugePrincipalMap w ρ η hη G i n = 0) ∧
      (G ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩) →
      F ∈ Submodule.span (Polynomial ℂ)
        (Set.range fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩)) := by
  set S := Submodule.span (Polynomial ℂ)
    (Set.range fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩)
  set c : ι → ℂ := fun j ↦ gaugePrincipalMap w ρ η hη F j N
  set H : vectorWeakForms w ρ :=
    ∑ j, c j • ((Polynomial.X ^ N : Polynomial ℂ) • principalPartBasis hη hbij ⟨j, 0⟩)
  have hHS : H ∈ S := S.sum_mem fun j _ ↦ by
    rw [← C_smul]
    rw [smul_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨F - H, fun i n hn ↦ ?_, fun hGS ↦ ?_⟩
  · rw [map_sub, Pi.sub_apply, sub_apply]
    rw [gaugePrincipalMap_sum_X_pow_smul_basis hη hbij N c i n hn]
    rcases hn.lt_or_eq with hlt | heq
    · rw [hF i n hlt]
      simp [show n ≠ N by omega]
    · subst heq
      simp [c]
  · exact sub_add_cancel F H ▸ S.add_mem hGS hHS

/-- Weak forms whose principal part vanishes above degree `N` lie in the `ℂ[X]`-span of the
`X(j;0)`. -/
private theorem mem_span_of_principalPart_eq_zero (N : ℕ) (F : vectorWeakForms w ρ)
    (hF : ∀ i n, N < n → gaugePrincipalMap w ρ η hη F i n = 0) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩) := by
  induction N generalizing F with
  | zero =>
    obtain ⟨G, hG, hGF⟩ := exists_lower_principalPart hη hbij 0 F hF
    have hG0 : G = 0 := hbij.1 (by
      rw [map_zero]
      funext i
      ext n
      exact hG i n (Nat.zero_le n))
    exact hGF (hG0 ▸ Submodule.zero_mem _)
  | succ N ih =>
    obtain ⟨G, hG, hGF⟩ := exists_lower_principalPart hη hbij (N + 1) F hF
    exact hGF (ih G fun i n hn ↦ hG i n hn)

/-- Every weak form lies in the polynomial span of the degree-zero principal-part preimages. -/
theorem mem_span_range_principalPartBasis_zero (F : vectorWeakForms w ρ) :
    F ∈ Submodule.span (Polynomial ℂ)
      (Set.range fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩) := by
  obtain ⟨N, hN⟩ := exists_mem_cutoffParts (gaugePrincipalMap w ρ η hη F)
  have hN' := mem_cutoffParts_iff.mp hN
  refine mem_span_of_principalPart_eq_zero hη hbij (Finset.univ.sup N) F fun i n hn ↦ ?_
  exact hN' i n (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hn)

include hbij in
/-- A nonzero weak form acquires a nonzero positive principal-part degree after multiplication
by `j`. -/
private theorem exists_gaugePrincipalMap_X_smul_ne_zero (y : vectorWeakForms w ρ) (hy : y ≠ 0) :
    ∃ i n, 0 < n ∧ gaugePrincipalMap w ρ η hη ((Polynomial.X : Polynomial ℂ) • y) i n ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, gaugePrincipalMap w ρ η hη y i ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    apply hbij.1
    simp only [map_zero]
    funext i
    exact h i
  let s := (gaugePrincipalMap w ρ η hη y i).support
  have hs : s.Nonempty := Finsupp.support_nonempty_iff.mpr hi
  let n := s.max' hs
  have hn : gaugePrincipalMap w ρ η hη y i n ≠ 0 := Finsupp.mem_support_iff.mp (s.max'_mem hs)
  have hbelow : ∀ k < -(n : ℤ), gaugeCoeff η y i k = 0 := by
    intro k hk
    have hkn : n < (-k).toNat := by omega
    have hzero : gaugePrincipalMap w ρ η hη y i (-k).toNat = 0 := by
      by_contra hne
      exact (not_le.mpr hkn) (s.le_max' _ (Finsupp.mem_support_iff.mpr hne))
    rw [gaugePrincipalMap_apply, Int.toNat_of_nonneg (by omega), neg_neg] at hzero
    exact hzero
  have hx := (gaugeCoeff_X_pow_smul y hη 1 i hbelow).2
  rw [Nat.cast_one] at hx
  refine ⟨i, n + 1, Nat.succ_pos _, ?_⟩
  rw [gaugePrincipalMap_apply, ← pow_one (Polynomial.X : Polynomial ℂ),
    show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, hx]
  rwa [gaugePrincipalMap_apply] at hn

/-- The degree-zero principal-part preimages are linearly independent over `ℂ[X]`. -/
theorem linearIndependent_principalPartBasis_zero :
    LinearIndependent (Polynomial ℂ) fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩ := by
  have hli : LinearIndependent ℂ fun j : ι ↦ principalPartBasis hη hbij ⟨j, 0⟩ :=
    (principalPartBasis hη hbij).linearIndependent.comp (fun j ↦ ⟨j, 0⟩)
      (fun _ _ h ↦ Sigma.mk.inj_iff.mp h |>.1)
  refine hli.polynomial (fun y _ hy ↦ ?_) (fun z hz y _ hzy ↦ ?_)
  · by_contra hy0
    obtain ⟨i, n, _, hn⟩ := exists_gaugePrincipalMap_X_smul_ne_zero hη hbij y hy0
    exact hn (by rw [hy, map_zero]; simp)
  · have hzmem : z ∈ boundedWeakForms w ρ η hη 0 :=
      (Submodule.span_le.mpr (by
        rintro _ ⟨j, rfl⟩
        exact principalPartBasis_zero_mem_boundedWeakForms hη hbij j)) hz
    have hzcut := gaugePrincipalMap_mem_cutoffParts_iff.mpr hzmem
    have hz0 : ∀ i n, 0 < n → gaugePrincipalMap w ρ η hη z i n = 0 :=
      mem_cutoffParts_iff.mp hzcut
    by_cases hy : y = 0
    · rw [hzy, hy, smul_zero]
    · obtain ⟨i, n, hn, hne⟩ := exists_gaugePrincipalMap_X_smul_ne_zero hη hbij y hy
      exact False.elim (hne (hzy ▸ hz0 i n hn))


/-- **The free `ℂ[J]`-module structure.** If the principal part is bijective, the principal-part
preimages `X(j;0)` are a `ℂ[X]`-basis of the weak forms, `X` acting as multiplication by `j`. -/
def polynomialFundamentalBasis : Module.Basis (ι) (Polynomial ℂ) (vectorWeakForms w ρ) :=
  Module.Basis.mk (linearIndependent_principalPartBasis_zero hη hbij)
    fun F _ ↦ mem_span_range_principalPartBasis_zero hη hbij F

/-- A polynomial basis element is the corresponding degree-zero principal-part preimage. -/
@[simp]
theorem polynomialFundamentalBasis_apply (j : ι) :
    polynomialFundamentalBasis hη hbij j = principalPartBasis hη hbij ⟨j, 0⟩ :=
  Module.Basis.mk_apply _ _ j

/-- The fundamental matrix `Ξ(τ)` whose columns are the principal-part preimages `X(j;0)`. -/
def fundamentalMatrix (τ : ℍ) : Matrix ι ι ℂ :=
  frameMatrix (fun j ↦ (principalPartBasis hη hbij ⟨j, 0⟩ : vectorWeakForms w ρ).val) τ

/-- The fundamental matrix is the frame matrix of the degree-zero principal-part preimages. -/
theorem fundamentalMatrix_def (τ : ℍ) :
    fundamentalMatrix hη hbij τ =
      frameMatrix (fun j ↦ (principalPartBasis hη hbij ⟨j, 0⟩).val) τ := (rfl)

/-- A column of the fundamental matrix is the corresponding principal-part preimage. -/
@[simp]
theorem fundamentalMatrix_col (τ : ℍ) (j : ι) :
    (fundamentalMatrix hη hbij τ).col j = (principalPartBasis hη hbij ⟨j, 0⟩).val τ := by
  rw [fundamentalMatrix_def, frameMatrix_col]

/-- An entry of the fundamental matrix is the corresponding degree-zero basis component. -/
@[simp] theorem fundamentalMatrix_apply (τ : ℍ) (i j : ι) :
    fundamentalMatrix hη hbij τ i j = (principalPartBasis hη hbij ⟨j, 0⟩).val τ i := by
  rw [fundamentalMatrix_def, frameMatrix_apply]

/-- A polynomial expansion in the fundamental matrix characterizes the basis coordinates. -/
theorem coe_eq_fundamentalMatrix_mulVec_iff {hη : IsExponent ρ η}
    {hbij : Bijective (gaugePrincipalMap w ρ η hη)} {F : vectorWeakForms w ρ}
    {p : ι → Polynomial ℂ} :
    (∀ τ, F.val τ = fundamentalMatrix hη hbij τ *ᵥ fun j ↦
      Polynomial.aeval (ModularForm.j τ) (p j)) ↔
      ⇑((polynomialFundamentalBasis hη hbij).repr F) = p := by
  have hsum (τ : ℍ) :
      (∑ j, p j • polynomialFundamentalBasis hη hbij j : vectorWeakForms w ρ).val τ =
        fundamentalMatrix hη hbij τ *ᵥ fun j ↦ Polynomial.aeval (ModularForm.j τ) (p j) := by
    funext i
    simp only [Submodule.coe_sum, coe_smul_polynomial, polynomialFundamentalBasis_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fundamentalMatrix_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro h
    have hF : F = ∑ j, p j • polynomialFundamentalBasis hη hbij j :=
      Subtype.ext <| funext fun τ ↦ (h τ).trans (hsum τ).symm
    rw [hF]
    exact (polynomialFundamentalBasis hη hbij).repr_sum_self p
  · intro hp τ
    have hcoord (j : ι) : (polynomialFundamentalBasis hη hbij).repr F j = p j :=
      congrFun hp j
    have hF : F = ∑ j, p j • polynomialFundamentalBasis hη hbij j := by
      simpa only [hcoord] using ((polynomialFundamentalBasis hη hbij).sum_repr F).symm
    exact (congrArg (fun G : vectorWeakForms w ρ ↦ G.val τ) hF).trans (hsum τ)

/-- **Every weak form is `Ξ p(J)`.** With `p` the coordinates of `F` in
`polynomialFundamentalBasis`, `F(τ) = Ξ(τ) p(j(τ))` at every point of the upper half-plane,
including the elliptic points. -/
theorem coe_eq_fundamentalMatrix_mulVec (F : vectorWeakForms w ρ) (τ : ℍ) :
    F.val τ = fundamentalMatrix hη hbij τ *ᵥ fun j ↦
      Polynomial.aeval (ModularForm.j τ) ((polynomialFundamentalBasis hη hbij).repr F j) :=
  (coe_eq_fundamentalMatrix_mulVec_iff (hη := hη) (hbij := hbij)
    (F := F) (p := fun j ↦ (polynomialFundamentalBasis hη hbij).repr F j)).mpr rfl τ

end Generation

end TauCeti.PrincipalPartsOfVectorValuedModularForms
