/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FinitePointIntegrality
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FourierInversion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus.Coefficient

/-!
# Expanding periodic vectors in data modulo an ideal

Let `E` be a CM field with Weil data `W`, `𝔪` a conjugation-free modulus with support `S`,
represented by a finite idele `t`, `R_𝔪 = Ô / 𝔪 Ô` its residues, `ψ_𝔪` the primitive character of
`R_𝔪`, and `D_a = modDatum (δ_a) vac` the datum modulo `𝔪` of the point mass `δ_a` at `a ∈ R_𝔪ⁿ`
and the Fock vacuum. A finite translate `ϱ_f(x) vac` of the vacuum with `t x^*` integral and `x`
integral away from the conjugates of the places of `S` is `∑_a c_a D_a`, with coefficients that
are units for every valuation of `ℂ`: up to an integral translation, which moves the vacuum by a
unit, `x` is the conjugate of the part above `S` of `t⁻¹ u` for an integral `u`, whose translate
of the vacuum is the datum of the character `x ↦ ψ_𝔪(x·u)`.

Combined with Fourier inversion on the standard space of data
(`TauCeti.WeilData.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp`) and the integrality of
finite sums of translates (`TauCeti.WeilData.valuation_le_one_of_eq_sum_semichar_smul`), this
writes `N ^ r φ`, for `φ` with periodic entire theta function and integral finite-point values,
as `∑_{i,a} c_i d_{i,a} D_a` where `c_i` times every finite-point value of the vacuum is integral
and every `d_{i,a}` is a unit. Hence for every linear form `L` one datum `D_a` dominates:
`v(N ^ r L(φ) ev(ϱ(finVec y) vac)) ≤ v(L(D_a))`.

## Main results

* `TauCeti.WeilData.modDatum_eq_sum_single`: the datum modulo `𝔪` of `Ψ` is `∑_a Ψ(a) D_a`.
* `TauCeti.WeilData.dataHeisenbergRep_finVec_dataVacuum_eq_sum`: the translate of the vacuum by
  `y^*`, for `y` the part above `S` of `t⁻¹ u`, is `∑_a ψ_𝔪(a·u) D_a`.
* `TauCeti.WeilData.exists_finHeisenbergOp_dataVacuum_eq_sum`: the expansion of `ϱ_f(x) vac`.
* `TauCeti.WeilData.exists_valuation_le_valuation_modDatum`: one datum modulo `𝔪` dominates a
  periodic vector with integral finite-point values.

## Attribution

`TauCeti.WeilData.exists_finHeisenbergOp_dataVacuum_eq_sum` follows
`New.exists_rho_finVec_vacElem_eq_sum_modDatum` in `grh/src/Lib/General/Algebra/LevelModulus.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (Apache 2.0, Copyright
2026 Anthropic, PBC). `TauCeti.WeilData.exists_valuation_le_valuation_modDatum` is adapted from
`New.Data.exists_smul_eq_sum_indicatorDatum` and `New.Data.exists_norm_le_norm_indicatorDatum` in
`src/New/Derivatives/Sharpness/BoundAttained.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean). There the space is that of the `12 × 1` matrices, `𝔪 = (π_M)`,
`δ = star π_M`, the finite-point values are those of the function `F`, and valuations are norms
after an embedding `ℂ → ℂ_p`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {𝔪 : Modulus E} {t : (𝔸ᶠ[E])ˣ} (ht : toFractionalIdeal t = FractionalIdeal.mk0 E
    ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_bot⟩)

include ht in
/-- The values of `ψ_𝔪` are units for every valuation. -/
theorem valuation_completedIdealAddChar {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation ℂ Γ₀) (b : integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) :
    v (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
      𝔪.finitePart_ne_bot ht b : ℂ) = 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [completedIdealAddChar_mk, valuation_selfDualAddChar]

variable [DecidableEq (InfinitePlace E)] (h𝔪 : 𝔪.IsConjFree)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
  [DecidableEq (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]

section Fintype

variable [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]

/-- The datum modulo `𝔪` is a finite sum over the point masses. -/
theorem modDatum_eq_sum_single
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = ∑ a, Ψ a • W.modDatum h𝔪 (Pi.single a 1) v := by
  conv_lhs => rw [← Finset.univ_sum_single Ψ]
  induction (Finset.univ : Finset (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart))
    using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, modDatum_add_left, ih]
    congr 1
    rw [← modDatum_smul_left]
    congr 1
    ext b
    simp [Pi.single_apply]

/-- The translate of the vacuum by `y^*`, for `y` the part above the support of `𝔪` of `t⁻¹ u`
with `u` integral, is the sum over the residues `a` of `ψ_𝔪(a·u)` times the datum of the point
mass at `a`. -/
theorem dataHeisenbergRep_finVec_dataVacuum_eq_sum (u : ι → integralAdeles (𝓞 E) E) :
    W.dataHeisenbergRep ε (W.finVec (star (projectPlaces (𝔪.support : Set _)
        fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * u i))) (W.dataVacuum ε) =
      ∑ a, (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
          𝔪.finitePart_ne_bot ht (a ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ) •
        W.modDatum (ε := ε) h𝔪 (Pi.single a 1) ReproducingModel.vacuum := by
  rw [← W.modDatum_completedIdealAddChar_dotProduct_vacuum h𝔪 ht, modDatum_eq_sum_single]

include ht in
/-- A finite translate `ϱ_f(x) vac` of the vacuum, where `t x^*` is integral and `x` is integral
away from the conjugates of the places of `𝔪`, is a combination of the data of the point masses
modulo `𝔪` with coefficients that are units for every valuation. -/
theorem exists_finHeisenbergOp_dataVacuum_eq_sum {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation ℂ Γ₀) (x : ι → 𝔸ᶠ[E])
    (hx : ∀ i, ((t : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * star (x i) ∈ integralAdeles (𝓞 E) E)
    (hw : ∀ i, (1 - star (indicatorOne (K := E) (𝔪.support : Set _))) * x i ∈
      integralAdeles (𝓞 E) E) :
    ∃ c : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ, (∀ a, v (c a) = 1) ∧
      W.finHeisenbergOp ε x (W.dataVacuum ε) =
        ∑ a, c a • W.modDatum (ε := ε) h𝔪 (Pi.single a 1) ReproducingModel.vacuum := by
  set e := indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
  let u : ι → integralAdeles (𝓞 E) E := fun i ↦ ⟨_, hx i⟩
  set z := star (projectPlaces (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))
    fun i ↦ ((t⁻¹ : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) * (u i : 𝔸ᶠ[E])) with hz
  have hzx (i : ι) : x i - z i = (1 - star e) * x i := by
    simp only [hz, u, projectPlaces_eq_smul, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      Units.inv_mul_cancel_left, star_mul, star_star]
    ring
  have hint : -(x - z) ∈ piIntegralAdeles (𝓞 E) E ι := by
    rw [mem_piIntegralAdeles]
    intro i
    rw [Pi.neg_apply, Pi.sub_apply, hzx]
    exact neg_mem (hw i)
  obtain ⟨k, hk, h⟩ : ∃ k : ℂ, v k = 1 ∧
      W.finHeisenbergOp ε x (W.dataVacuum ε) = k • W.finHeisenbergOp ε z (W.dataVacuum ε) := by
    have h := W.finHeisenbergOp_dataVacuum_eq_smul_add ε x hint
    have hk := W.valuation_finHeisenbergOp_scalar v x (-(x - z))
    rw [show x + -(x - z) = z by abel] at h hk
    exact ⟨_, hk, h⟩
  rw [W.finHeisenbergOp_apply ε z, W.dataHeisenbergRep_finVec_dataVacuum_eq_sum ht h𝔪 u,
    Finset.smul_sum, Finset.smul_sum] at h
  refine ⟨fun a ↦ k * (W.semichar z : ℂ) *
      (completedIdealAddChar W.selfDualAddChar W.forall_selfDualAddChar_mul_eq_one_iff
        𝔪.finitePart_ne_bot ht (a ⬝ᵥ (Ideal.Quotient.mk _ ∘ u)) : ℂ), fun a ↦ ?_, ?_⟩
  · rw [map_mul, map_mul, hk, valuation_semichar, W.valuation_completedIdealAddChar ht, one_mul,
      one_mul]
  · rw [h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, smul_smul]

include ht in
/-- A translate `ϱ(finVec(α⁻¹ y)) vac` of the vacuum, where `δ y ∈ 𝔞₀ⁿ`, `t = star δ` and `δ` is a
unit away from the conjugates of the places of `𝔪`, is a combination of the data of the point
masses modulo `𝔪` with coefficients that are units for every valuation. -/
theorem exists_dataHeisenbergRep_finVec_finImage_dataVacuum_eq_sum {Γ₀ : Type*}
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation ℂ Γ₀) {δ : E} (hδ0 : δ ≠ 0)
    (htδ : ((t : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = star (algebraMap E 𝔸ᶠ[E] δ))
    (hδu : (1 - star (indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))))) *
      algebraMap E 𝔸ᶠ[E] δ⁻¹ ∈ integralAdeles (𝓞 E) E)
    {Y : ι → E} (hY : δ • Y ∈ W.idealLattice ι) :
    ∃ d : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ,
      (∀ a, v (d a) = 1) ∧ W.dataHeisenbergRep 1 (W.finVec (W.finImage Y)) (W.dataVacuum 1) =
        ∑ a, d a • W.modDatum (ε := 1) h𝔪 (Pi.single a 1) ReproducingModel.vacuum := by
  have hδY := (W.mem_idealLattice.1 hY)
  rw [finImage_smul, mem_piIntegralAdeles] at hδY
  obtain ⟨d, hd, heq⟩ := W.exists_finHeisenbergOp_dataVacuum_eq_sum ht h𝔪 v (W.finImage Y)
    (fun j ↦ by
      rw [htδ, ← star_mul, NumberField.IsCMField.star_mem_integralAdeles_iff, mul_comm]
      exact hδY j)
    (fun j ↦ by
      have h := mul_mem hδu (hδY j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_assoc _ (algebraMap E _ δ⁻¹),
        ← map_mul, inv_mul_cancel₀ hδ0, map_one, mul_one] at h)
  refine ⟨fun a ↦ (((W.semichar (W.finImage Y))⁻¹ : Circle) : ℂ) * d a, fun a ↦ ?_, ?_⟩
  · rw [map_mul, valuation_semichar_inv, hd, one_mul]
  · rw [dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, heq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]

end Fintype

include ht in
/-- **A residue datum dominates a periodic vector.** Let `δ ∈ E` be finite-integral with
`δ * star δ = N`, let `θ` be a lattice-invariant form with `W.entireThetaHom θ` injective, and let
`Θ_φ` be entire and fixed by the signed translations along `star δ • 𝔞₀ⁿ`. Let `𝔪` be represented
by `t = star δ`, with `δ` a unit away from the conjugates of the places of `𝔪`, and let the
finite-point values `ev(ϱ(finVec x) φ)` be integral for a valuation `v`. Then for every linear
form `L` and every `y` there is a residue class `a` with
`v(N ^ r L(φ) ev(ϱ(finVec y) vac)) ≤ v(L(modDatum (δ_a) vac))`, where `r = #(InfinitePlace E × n)`
and `δ_a` is the point mass at `a`. -/
theorem exists_valuation_le_valuation_modDatum {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀]
    (v : Valuation ℂ Γ₀) [Nonempty ι]
    [Finite (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    {θ : W.spaceOfData (1 : ι → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E ι).rationalVectors θ)
    (hinj : Function.Injective (W.entireThetaHom θ))
    {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N)
    (htδ : ((t : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) = star (algebraMap E 𝔸ᶠ[E] δ))
    (hδu : (1 - star (indicatorOne (K := E) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))))) *
      algebraMap E 𝔸ᶠ[E] δ⁻¹ ∈ integralAdeles (𝓞 E) E)
    {φ : W.spaceOfData 1} (hφ_diff : Differentiable ℂ (W.entireTheta θ φ))
    (hφ_inv : ∀ z ∈ star δ • W.idealLattice ι,
      (W.semichar (W.finImage z) : ℂ) •
        (W.thetaDatum ι).twistedTranslate (W.realImage z) (W.entireTheta θ φ) =
          W.entireTheta θ φ)
    (ev : W.spaceOfData (1 : ι → ℤˣ) →ₗ[ℂ] ℂ)
    (hφ_int : ∀ x, v (ev (W.dataHeisenbergRep 1 (W.finVec x) φ)) ≤ 1)
    (L : W.spaceOfData (1 : ι → ℤˣ) →ₗ[ℂ] ℂ) (y : ι → 𝔸ᶠ[E]) :
    ∃ a : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart,
      v ((N : ℂ) ^ Fintype.card (InfinitePlace E × ι) * L φ *
          ev (W.dataHeisenbergRep 1 (W.finVec y) (W.dataVacuum 1))) ≤
        v (L (W.modDatum (ε := 1) h𝔪 (Pi.single a 1) ReproducingModel.vacuum)) := by
  let := Fintype.ofFinite (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)
  have hr : Fintype.card (InfinitePlace E × ι) ≠ 0 := Fintype.card_ne_zero
  rcases eq_or_ne δ 0 with rfl | hδ0
  · refine ⟨0, ?_⟩
    rw [zero_mul] at hN
    obtain rfl : N = 0 := by exact_mod_cast hN.symm
    rw [Nat.cast_zero, zero_pow hr, zero_mul, zero_mul, map_zero]
    exact zero_le
  obtain ⟨Y, Γ, c, hY, -, hc, hsum⟩ :=
    W.exists_fin_smul_dataVacuum_eq_sum_finHeisenbergOp hθ hinj hδ hN hφ_diff hφ_inv
  have hx (i) := W.exists_dataHeisenbergRep_finVec_finImage_dataVacuum_eq_sum ht h𝔪 v hδ0 htδ hδu
    (hY i)
  choose d hd hdx using hx
  -- The coefficients of the expansion of the vacuum are integral against `ev(ϱ(finVec y) vac)`.
  have hcy (i) : v (c i * ev (W.dataHeisenbergRep 1 (W.finVec y) (W.dataVacuum 1))) ≤ 1 := by
    have h := W.valuation_le_one_of_eq_sum_semichar_smul v (W.dataHeisenbergRep 1) ev
      Finset.univ (fun j ↦ W.finImage (Γ j)) (fun _ ↦ W.finImage (-Y i)) hφ_int
      (g := c i • W.dataVacuum 1) (by simp only [hc i, finHeisenbergOp_apply]) y
    rwa [map_smul, map_smul, smul_eq_mul] at h
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a : ι → integralAdeles (𝓞 E) E ⧸
    completedIdeal E 𝔪.finitePart ↦
      v (L (W.modDatum (ε := 1) h𝔪 (Pi.single a 1) ReproducingModel.vacuum))
  refine ⟨a₀, ?_⟩
  have hexp : (N : ℂ) ^ Fintype.card (InfinitePlace E × ι) * L φ *
      ev (W.dataHeisenbergRep 1 (W.finVec y) (W.dataVacuum 1)) =
        ∑ i, ∑ a, c i * ev (W.dataHeisenbergRep 1 (W.finVec y) (W.dataVacuum 1)) * d i a *
          L (W.modDatum (ε := 1) h𝔪 (Pi.single a 1) ReproducingModel.vacuum) := by
    rw [show (N : ℂ) ^ Fintype.card (InfinitePlace E × ι) * L φ =
        L (((N ^ Fintype.card (InfinitePlace E × ι) : ℕ) : ℂ) • φ) by
      rw [map_smul, smul_eq_mul, Nat.cast_pow], ← hsum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hdx i, map_sum, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [hexp]
  refine v.map_sum_le fun i _ ↦ v.map_sum_le fun a _ ↦ ?_
  rw [map_mul, map_mul, hd, mul_one]
  exact (mul_le_of_le_one_left' (hcy i)).trans (ha₀ a)

end TauCeti.WeilData
