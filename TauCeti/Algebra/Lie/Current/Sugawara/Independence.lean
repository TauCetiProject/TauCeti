/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Symbol
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Independence of the Segal--Sugawara modes

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ_L`,
let `Û = lim_N U / I_N` be the completed enveloping algebra of the residue central extension of an
invariant symmetric form `Φ` on `L` at the central value `a`, and let `Sₙ ∈ Û` be the
Segal--Sugawara modes (`TauCeti.CurrentAlgebra.sugawaraMode`).

**The vanishing threshold.** If `2 ≠ 0` in `K` and `L` is nontrivial, then `Sₙ` vanishes in
`U / I_N` exactly when `n ≥ 2 N - 1`, at every level
(`TauCeti.CurrentAlgebra.sugawaraMode_mem_completedOrderLeftIdeal_iff`). In particular every `Sₙ`
is nonzero.

**The critical level.** If `2 a Φ = κ_L`, then the modes `Sₙ` are central. Since they tend to zero
as `n → ∞`, there is a continuous homomorphism

`lim_N K[q_j : j ≥ -N] → Z(Û)`, `q_j ↦ S_{-j-2}`,

from the coordinate algebra of the space of Laurent series `q = ∑ⱼ q_j tʲ` to the center of `Û`
(`TauCeti.CurrentAlgebra.sugawaraCenterHom`). The image of `x` vanishes in `U / I_N` exactly when
the projection of `x` to the polynomial ring `K[q_j : j ≥ -2 N]` is zero
(`TauCeti.CurrentAlgebra.sugawaraCenterHom_mem_centerOrderIdeal_iff`), so the homomorphism is
injective and a homeomorphism onto a closed subalgebra
(`TauCeti.CurrentAlgebra.isClosedEmbedding_sugawaraCenterHom`). In other words the Segal--Sugawara
modes are topologically free generators of a closed subalgebra of the critical center; in
particular they are algebraically independent
(`TauCeti.CurrentAlgebra.algebraicIndependent_sugawaraMode`). For `L = 𝔰𝔩₂` in characteristic zero
the theorem of Feigin and Frenkel says that this subalgebra is the whole center; up to
the normalisation of `Sₙ` by a nonzero scalar, the coordinate algebra is then the algebra of
functions on the projective connections `∂_t² - q(t)` on the punctured disc. Surjectivity is not
proved here; for simple `L` of higher rank it fails, since the center has further generators.

**Method.** The module `U / I_N` is induced from a character of the subalgebra of the currents of
order at least `N` and the central line, so its associated graded is the symmetric algebra of the
quotient `L((t)) / tᴺ L[[t]]`. The symbol of `Sₙ` there is the quadratic element
`∑ᵢ ∑ₘ (xᵢ tᵐ) (yᵢ tⁿ⁻ᵐ)` for dual bases `xᵢ`, `yᵢ`. Choose `v` in `L` with `κ_L(v, v) ≠ 0` and a
power series `f`. The specialisation `x tᵐ ↦ κ_L(v, x) f_{N-1-m}` sends the symbol of `Sₙ` to
`κ_L(v, v)` times the coefficient of `f ²` in degree `2 N - 2 - n`. Every power series with
nonzero constant coefficient over an algebraically closed field of characteristic not two is a
square, so these coefficients can be made algebraically independent.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraCenterHom`: the homomorphism `q_j ↦ S_{-j-2}` from the coordinate
  algebra of Laurent series to the center at the critical level.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraMode_mem_completedOrderLeftIdeal_iff`: `Sₙ` vanishes in `U / I_N`
  exactly when `n ≥ 2 N - 1`.
* `TauCeti.CurrentAlgebra.sugawaraMode_ne_zero`: every `Sₙ` is nonzero.
* `TauCeti.CurrentAlgebra.sugawaraCenterHom_mem_centerOrderIdeal_iff`,
  `TauCeti.CurrentAlgebra.isClosedEmbedding_sugawaraCenterHom`: the homomorphism from the coordinate
  algebra is a closed embedding, and matches the two filtrations.
* `TauCeti.CurrentAlgebra.algebraicIndependent_sugawaraMode`: at the critical level the modes `Sₙ`
  are algebraically independent.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.2 for the Segal--Sugawara modes and
  §4.3.2, in particular Lemma 4.3.5 and Proposition 4.3.4, for the description of the center of the
  completed enveloping algebra at the critical level as a completed polynomial algebra.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra MvPolynomial
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

namespace TauCeti.CurrentAlgebra

universe u

/-- A nonzero multiple of the square of a suitable power series has algebraically independent
coefficients: take a square root of a power series with independent coefficients over an
algebraically closed field. -/
private theorem exists_coeff_mul_self_algebraicIndependent (K : Type u) [Field K] [NeZero (2 : K)]
    {r : K} (hr : r ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (f : PowerSeries F),
      AlgebraicIndependent K fun p : ℕ ↦ algebraMap K F r * PowerSeries.coeff p (f * f) := by
  let F := AlgebraicClosure (FractionRing (MvPolynomial ℕ K))
  let φ : MvPolynomial ℕ K →ₐ[K] F := IsScalarTower.toAlgHom K _ F
  have hφ : Function.Injective φ :=
    (FaithfulSMul.algebraMap_injective (FractionRing (MvPolynomial ℕ K)) F).comp
      (IsFractionRing.injective (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K)))
  have hr' : algebraMap K F r ≠ 0 := (map_ne_zero _).2 hr
  let h : PowerSeries F := PowerSeries.mk fun p ↦ (algebraMap K F r)⁻¹ * φ (X p)
  have h0 : PowerSeries.constantCoeff h ≠ 0 := by
    simp [h, hr', map_eq_zero_iff φ hφ]
  have hu : IsUnit h := PowerSeries.isUnit_iff_constantCoeff.2 h0.isUnit
  have h2 : IsUnit (2 : F) := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
    exact this ▸ (IsUnit.mk0 (2 : K) two_ne_zero).map _
  obtain ⟨f, hf⟩ : IsSquare h := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    refine IsSquare.map (Units.coeHom _) ((isSquare_powerSeries_unit_iff_constantCoeff h2 u).2 ?_)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff h) two_pos
    have hz0 : z ≠ 0 := by rintro rfl; exact h0 (by simpa using hz.symm)
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa [hu, pow_two] using hz.symm)⟩
  refine ⟨F, inferInstance, inferInstance, f, ?_⟩
  have : (fun p : ℕ ↦ algebraMap K F r * PowerSeries.coeff p (f * f)) = φ ∘ X := by
    ext p
    rw [← hf, PowerSeries.coeff_mk, mul_inv_cancel_left₀ hr', Function.comp_apply]
  rw [this]
  exact (algebraicIndependent_X ℕ K).map' hφ

/-! ### The symbols of the modes -/

section Symbol

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs

/-- The mode `x ⊗ tᵐ` in the central extension, with central coordinate zero. -/
private def mode (x : L) (m : ℤ) : E := ofProd c (HahnSeries.single m (1 : K) ⊗ₜ[K] x, 0)

/-- The linear forms used to specialise symbols modulo the currents of order at least `N`. -/
private theorem exists_linearMap_mode {F : Type*} [CommRing F] [Algebra K F] (l : L →ₗ[K] K)
    (g : ℤ → F) (N : ℕ) : ∃ ψ : (E ⧸ (B N).toSubmodule) →ₗ[K] F, ∀ (x : L) (m : ℤ),
      ψ ((B N).toSubmodule.mkQ (mode Φ hΦ hΦs x m)) =
        if m < N then g m * algebraMap K F (l x) else 0 := by
  let ψ₀ : currentAlgebra K L →ₗ[K] F := LinearMap.mul' K F ∘ₗ
    TensorProduct.map ((AddMonoidAlgebra.basis ℤ K).constr K g) (Algebra.linearMap K F ∘ₗ l) ∘ₗ
      trunc K L N
  refine ⟨(B N).toSubmodule.liftQ (ψ₀ ∘ₗ (LieAlgebra.ofTwoCocycle.proj c).toLinearMap) ?_, ?_⟩
  · intro x hx
    have hx' : trunc K L N (LieAlgebra.ofTwoCocycle.proj c x) = 0 :=
      trunc_eq_zero_of_mem_orderSubmodule K L (by simpa using hx)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearMap.comp_apply,
      LinearMap.comp_apply, hx', map_zero, map_zero]
  · intro x m
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieAlgebra.ofTwoCocycle.proj_apply, mode, Equiv.symm_apply_apply]
    split_ifs with hm
    · have htrunc : LaurentSeries.trunc N (HahnSeries.single m (1 : K)) =
          AddMonoidAlgebra.basis ℤ K m := by
        ext n
        simp only [LaurentSeries.coeff_trunc, HahnSeries.coeff_single, AddMonoidAlgebra.basis_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> first | rfl | omega
      rw [LinearMap.comp_apply, LinearMap.comp_apply, trunc_tmul, htrunc, TensorProduct.map_tmul,
        LinearMap.mul'_apply, Module.Basis.constr_basis, LinearMap.comp_apply,
        Algebra.linearMap_apply]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, trunc_eq_zero_of_mem_orderSubmodule K L
        (single_tmul_mem_orderSubmodule K L (not_lt.1 hm) 1 x), map_zero, map_zero]

/-- The normally ordered product of two modes in `U(ĝ)`, in PBW filtration degree two. -/
private def modeProd (x y : L) (n m : ℤ) : pbwFiltration K E 2 :=
  if m < 0 then
    ⟨UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs x m) *
      UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs y (n - m)),
      mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E _) (ι_mem_pbwFiltration_one K E _)⟩
  else
    ⟨UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs y (n - m)) *
      UniversalEnvelopingAlgebra.ι K (mode Φ hΦ hΦs x m),
      mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E _) (ι_mem_pbwFiltration_one K E _)⟩

/-- The normally ordered product of two modes represents the normally ordered summand. -/
private theorem mk_modeProd (a : K) (x y : L) (n m : ℤ) :
    CentralQuotient.mk (centralElement c) a (modeProd Φ hΦ hΦs x y n m) =
      normalOrderedSummand Φ hΦ hΦs a 0 n m x y := by
  rw [normalOrderedSummand_apply, modeProd]
  split_ifs <;> simp [mode, envelopingι_apply, CentralQuotient.ι_apply]

/-- The symbol does not see the order of the two modes. -/
private theorem pbwSymbol_modeProd (x y : L) (n m : ℤ) :
    pbwSymbol K E 2 (modeProd Φ hΦ hΦs x y n m) =
      SymmetricAlgebra.ι K E (mode Φ hΦ hΦs x m) *
        SymmetricAlgebra.ι K E (mode Φ hΦ hΦs y (n - m)) := by
  have h (u v : E) : pbwSymbol K E 2 ⟨UniversalEnvelopingAlgebra.ι K u *
      UniversalEnvelopingAlgebra.ι K v, mul_mem_pbwFiltration K E (ι_mem_pbwFiltration_one K E u)
        (ι_mem_pbwFiltration_one K E v)⟩ = SymmetricAlgebra.ι K E u * SymmetricAlgebra.ι K E v := by
    rw [← pbwSymbol_ι, ← pbwSymbol_ι, ← pbwSymbol_mul]
  rw [modeProd]
  split_ifs
  · exact h _ _
  · rw [h, mul_comm]

/-- A representative of `Sₙ` modulo `I_N` in `U(ĝ)`, of filtration degree two: the finite sum
`∑ᵢ ∑ₘ :(xᵢ)ₘ (yᵢ)_{n-m}:` over the window `min (n + 1 - N) 0 ≤ m < N`. -/
private def sugawaraRepr [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (n : ℤ) (N : ℕ) :
    pbwFiltration K E 2 :=
  ∑ i, ∑ m ∈ Finset.Ico (min (n + 1 - N) 0) (N : ℤ),
    modeProd Φ hΦ hΦs (Module.finBasis K L i) (killingDualBasis (Module.finBasis K L) i) n m

variable [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- The representative `sugawaraRepr` has the class of `Sₙ` in `U / I_N`. -/
private theorem sugawaraMode_sub_mk_sugawaraRepr_mem (a : K) (n : ℤ) (N : ℕ) :
    sugawaraMode Φ hΦ hΦs a n - toCompletedEnveloping Φ hΦ hΦs a
      (CentralQuotient.mk (centralElement c) a (sugawaraRepr Φ hΦ hΦs n N)) ∈
        completedOrderLeftIdeal Φ hΦ hΦs a N := by
  rw [mem_completedOrderLeftIdeal, map_sub, limπ_toCompletedEnveloping,
    limπ_sugawaraMode (Module.finBasis K L), ← map_sub, ModuleTower.quotientsπ_eq_zero_iff]
  simp [sugawaraRepr, mk_modeProd]

/-- Specialising the symbol of `Sₙ` gives a coefficient of the square of a power series. -/
private theorem exists_algHom_symbol_sugawaraRepr {F : Type*} [CommRing F] [Algebra K F]
    (v : L) (f : PowerSeries F) (N : ℕ) :
    ∃ ψ : SymmetricAlgebra K (E ⧸ (B N).toSubmodule) →ₐ[K] F, ∀ n : ℤ, n ≤ 2 * N - 2 →
      ψ (SymmetricAlgebra.map K (B N).toSubmodule.mkQ
          (pbwSymbol K E 2 (sugawaraRepr Φ hΦ hΦs n N))) =
        algebraMap K F (killingForm K L v v) *
          PowerSeries.coeff (2 * N - 2 - n).toNat (f * f) := by
  obtain ⟨ψ, hψ⟩ := exists_linearMap_mode Φ hΦ hΦs (killingForm K L v)
    (fun m ↦ PowerSeries.coeff ((N : ℤ) - 1 - m).toNat f) N
  refine ⟨SymmetricAlgebra.lift ψ, fun n hn ↦ ?_⟩
  -- the sum over dual bases gives the value `κ(v, v)`
  have hdual : ∑ i, algebraMap K F (killingForm K L v (Module.finBasis K L i)) *
      algebraMap K F (killingForm K L v (killingDualBasis (Module.finBasis K L) i)) =
        algebraMap K F (killingForm K L v v) := by
    have h := congrArg (killingForm K L v) (LinearMap.BilinForm.sum_apply_smul_dualBasis
      (LieAlgebra.IsKilling.killingForm_nondegenerate K L) (Module.finBasis K L) v)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa only [← map_mul, ← map_sum] using congrArg (algebraMap K F) h
  have hterm (m : ℤ) (hm : m ∈ Finset.Ico (min (n + 1 - N) 0) (N : ℤ)) :
      ∑ i, SymmetricAlgebra.lift ψ (SymmetricAlgebra.map K (B N).toSubmodule.mkQ
        (pbwSymbol K E 2 (modeProd Φ hΦ hΦs (Module.finBasis K L i)
          (killingDualBasis (Module.finBasis K L) i) n m))) =
        if n + 1 - N ≤ m then algebraMap K F (killingForm K L v v) *
          (PowerSeries.coeff ((N : ℤ) - 1 - m).toNat f *
            PowerSeries.coeff ((N : ℤ) - 1 - (n - m)).toNat f) else 0 := by
    have hm' : n - m < N ↔ n + 1 - N ≤ m := by omega
    simp only [pbwSymbol_modeProd, map_mul, SymmetricAlgebra.map_apply_ι,
      SymmetricAlgebra.lift_ι_apply, hψ, (Finset.mem_Ico.1 hm).2, ↓reduceIte, hm']
    split_ifs
    · rw [← hdual, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp
  simp only [sugawaraRepr, map_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum,
    PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_nbij' (fun m ↦ (((N : ℤ) - 1 - m).toNat, ((N : ℤ) - 1 - (n - m)).toNat))
    (fun p ↦ (N : ℤ) - 1 - p.1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)
  · intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [Finset.mem_filter, Finset.mem_Ico]
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    dsimp only
    omega
  · rintro ⟨p, q⟩ hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact Prod.ext (by dsimp only at this ⊢; omega) (by dsimp only at this ⊢; omega)
  · exact fun _ _ ↦ rfl

/-- **The symbols of the Segal--Sugawara modes are independent.** Modulo the currents of order at
least `N`, the symbols of the modes `Sₙ` with `n ≤ 2 N - 2` are algebraically independent. -/
private theorem algebraicIndependent_symbol_sugawaraRepr [NeZero (2 : K)] [Nontrivial L] (N : ℕ) :
    AlgebraicIndependent K fun n : {n : ℤ // n ≤ 2 * N - 2} ↦
      SymmetricAlgebra.map K (B N).toSubmodule.mkQ
        (pbwSymbol K E 2 (sugawaraRepr Φ hΦ hΦs n N)) := by
  -- choose `v` with `κ(v, v) ≠ 0`
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ : ∃ v, killingForm K L v v ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : L)
    refine LinearMap.BilinForm.exists_bilinForm_self_ne_zero (fun h ↦ hw ?_)
      (LieModule.traceForm_isSymm K L L)
    exact (LieAlgebra.IsKilling.killingForm_nondegenerate K L).1 w fun y ↦ by simp [h]
  obtain ⟨F, _, _, f, hf⟩ := exists_coeff_mul_self_algebraicIndependent K hv
  obtain ⟨ψ, hψ⟩ := exists_algHom_symbol_sugawaraRepr Φ hΦ hΦs v f N
  refine .of_comp ψ ?_
  have hinj : Function.Injective fun n : {n : ℤ // n ≤ 2 * N - 2} ↦
      (2 * (N : ℤ) - 2 - n).toNat := fun m n h ↦ Subtype.ext <| by
    have := m.property
    have := n.property
    simp only at h
    omega
  convert hf.comp _ hinj using 1
  exact funext fun n ↦ hψ n n.property

end Symbol

/-! ### The vanishing threshold -/

section Threshold

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

/-- For `n ≥ 2 N - 1` the Segal--Sugawara mode `Sₙ` vanishes in `U / I_N`, at every level and
central value. -/
theorem sugawaraMode_mem_completedOrderLeftIdeal {n : ℤ} {N : ℕ} (h : 2 * (N : ℤ) - 1 ≤ n) :
    sugawaraMode Φ hΦ hΦs a n ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by
  rw [sugawaraMode_eq_sum (Module.finBasis K L)]
  exact Submodule.sum_mem _ fun _ _ ↦ normalOrderedMode_mem_completedOrderLeftIdeal h _ _

local notation "E" => LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear K L Φ hΦ hΦs)
local notation "UE" => UniversalEnvelopingAlgebra K E

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- An element of `U(ĝ)` whose image in `Û` vanishes in `U / I_N` lies in the left ideal induced
from the character of the currents of order at least `N`. -/
private theorem mem_span_of_toCompletedEnveloping_mk_mem {N : ℕ}
    {u : UE} (hu : toCompletedEnveloping Φ hΦ hΦs a (CentralQuotient.mk (centralElement _) a u) ∈
      completedOrderLeftIdeal Φ hΦ hΦs a N) :
    u ∈ Submodule.span UE (Set.range fun x : orderExtensionLieSubalgebra Φ hΦ hΦs N ↦
      UniversalEnvelopingAlgebra.ι K (x : E) -
        algebraMap K UE (orderCharacter Φ hΦ hΦs a N x)) :=
  (mk_mem_orderLeftIdeal_iff Φ hΦ hΦs a).1
    (toCompletedEnveloping_mem_completedOrderLeftIdeal_iff.1 hu)

variable [NeZero (2 : K)] [Nontrivial L]

/-- **The Segal--Sugawara modes which vanish in `U / I_N`.** Away from characteristic two, for
nontrivial `L`, the mode `Sₙ` lies in the kernel of `Û → U / I_N` exactly when `n ≥ 2 N - 1`, at
every level and central value. -/
theorem sugawaraMode_mem_completedOrderLeftIdeal_iff {n : ℤ} {N : ℕ} :
    sugawaraMode Φ hΦ hΦs a n ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ↔ 2 * (N : ℤ) - 1 ≤ n := by
  refine ⟨fun hS ↦ not_lt.1 fun hn ↦ ?_, sugawaraMode_mem_completedOrderLeftIdeal⟩
  -- otherwise the symbol of a representative of `Sₙ` would vanish
  have hu := sub_mem hS (sugawaraMode_sub_mk_sugawaraRepr_mem Φ hΦ hΦs a n N)
  rw [sub_sub_cancel] at hu
  replace hu := mem_span_of_toCompletedEnveloping_mk_mem hu
  exact (algebraicIndependent_symbol_sugawaraRepr Φ hΦ hΦs N).ne_zero ⟨n, by omega⟩
    ((LieCharacter.map_mkQ_pbwSymbol_eq_zero_iff _ _).2 (Submodule.mem_sup_left hu))

/-- **Every Segal--Sugawara mode is nonzero** in `Û` away from characteristic two, for nontrivial
`L`, at every level and central value. -/
theorem sugawaraMode_ne_zero (n : ℤ) : sugawaraMode Φ hΦ hΦs a n ≠ 0 := fun h0 ↦ by
  have h : 2 * ((-n).toNat + n.toNat + 1 : ℕ) - 1 ≤ n :=
    sugawaraMode_mem_completedOrderLeftIdeal_iff (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a).1
      (h0 ▸ zero_mem _)
  omega

end Threshold

/-! ### The critical level -/

section Critical

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

omit [FiniteDimensional K L] in
/-- At the critical level of a nontrivial Lie algebra with nondegenerate Killing form the
characteristic is not two, since `κ_L = 2 a Φ`. -/
private theorem neZero_two_of_smul_eq_killingForm [Nontrivial L]
    (h : (2 * a) • Φ = killingForm K L) : NeZero (2 : K) := by
  refine ⟨fun h2 ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_ne (0 : L)
  exact hw ((LieAlgebra.IsKilling.killingForm_nondegenerate K L).1 w fun y ↦ by simp [← h, h2])

/-- At the critical level the modes `S_{-j-2}` tend to zero in the center as `j → -∞`. -/
private theorem exists_sugawaraMode_mem_of_mem_nhds (h : (2 * a) • Φ = killingForm K L)
    (V : Set Z) (hV : V ∈ nhds 0) : ∃ N : ℕ, ∀ _ : Unit, ∀ j < -(N : ℤ),
      (⟨sugawaraMode Φ hΦ hΦs a (-j - 2), sugawaraMode_mem_center h _⟩ : Z) ∈ V := by
  obtain ⟨N, -, hN⟩ := (hasBasis_nhds_zero_center Φ hΦ hΦs a).mem_iff.1 hV
  refine ⟨2 * N, fun _ j hj ↦ hN (mem_centerOrderIdeal_iff_coe_mem.2 ?_)⟩
  push_cast at hj
  exact sugawaraMode_mem_completedOrderLeftIdeal (by omega)

/-- **The homomorphism to the critical center defined by the Segal--Sugawara modes.** At the
critical level `2 a Φ = κ_L`, the continuous homomorphism from the coordinate algebra
`lim_N K[q_j : j ≥ -N]` of the Laurent series `q = ∑ⱼ q_j tʲ` to the center of `Û` sending the
coordinate `q_j` to the mode `S_{-j-2}`. In other words, the series `∑ₙ Sₙ t^(-n-2)` is the generic
Laurent series. -/
def sugawaraCenterHom (h : (2 * a) • Φ = killingForm K L) :
    LaurentCoordinateAlgebra Unit K →ₐ[K] Z :=
  LaurentCoordinateAlgebra.lift
    (fun _ j ↦ ⟨sugawaraMode Φ hΦ hΦs a (-j - 2), sugawaraMode_mem_center h _⟩)
    (exists_sugawaraMode_mem_of_mem_nhds h)

variable (h : (2 * a) • Φ = killingForm K L)

/-- The coordinate `q_j` goes to the Segal--Sugawara mode `S_{-j-2}`. -/
@[simp]
theorem coe_sugawaraCenterHom_coord (j : ℤ) :
    (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h (LaurentCoordinateAlgebra.coord () j) : Û) =
      sugawaraMode Φ hΦ hΦs a (-j - 2) :=
  congrArg Subtype.val (LaurentCoordinateAlgebra.lift_coord _ () j)

/-- The homomorphism to the critical center is continuous. -/
theorem continuous_sugawaraCenterHom :
    Continuous (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  LaurentCoordinateAlgebra.continuous_lift _

variable [Nontrivial L]

/-- No nonzero polynomial in distinct modes `Sₙ` with `n ≤ 2 N - 2` vanishes in `U / I_N`. -/
private theorem aeval_sugawaraMode_mem_iff {σ : Type*} {n : σ → ℤ} (hn : Function.Injective n)
    {N : ℕ} (hnN : ∀ i, n i ≤ 2 * N - 2) {p : MvPolynomial σ K} :
    aeval (fun i ↦ (⟨sugawaraMode Φ hΦ hΦs a (n i), sugawaraMode_mem_center h _⟩ : Z)) p ∈
        centerOrderIdeal Φ hΦ hΦs a N ↔ p = 0 := by
  have := neZero_two_of_smul_eq_killingForm h
  rw [mem_centerOrderIdeal_iff_coe_mem]
  have hind := (algebraicIndependent_symbol_sugawaraRepr Φ hΦ hΦs N).comp
    (fun i ↦ ⟨n i, hnN i⟩) fun i j hij ↦ hn (Subtype.mk.inj hij)
  exact LieCharacter.aeval_mem_iff_eq_zero_of_algebraicIndependent (orderCharacter Φ hΦ hΦs a N)
    (f := (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement _) a))
    (I := completedOrderLeftIdeal Φ hΦ hΦs a N)
    (fun u hu ↦ mem_span_of_toCompletedEnveloping_mk_mem hu) _ (fun _ ↦ 2)
    (fun i ↦ sugawaraRepr Φ hΦ hΦs (n i) N)
    (fun i ↦ sugawaraMode_sub_mk_sugawaraRepr_mem Φ hΦ hΦs a (n i) N) hind

/-- **The filtration of the critical center on the Segal--Sugawara generators.** The image of `x`
in the center vanishes in `U / I_N` exactly when the projection of `x` to the polynomial ring
`K[q_j : j ≥ -2 N]` is zero. -/
theorem sugawaraCenterHom_mem_centerOrderIdeal_iff {N : ℕ} {x : LaurentCoordinateAlgebra Unit K} :
    sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔
      LaurentCoordinateAlgebra.proj (2 * N) x = 0 := by
  have hclosed : IsClosed (centerOrderIdeal Φ hΦ hΦs a N : Set Z) :=
    AddSubgroup.isClosed_of_isOpen _
      ((centerOrderIdeal Φ hΦ hΦs a N).toAddSubgroup.isOpen_of_mem_nhds
        ((hasBasis_nhds_zero_center Φ hΦ hΦs a).mem_of_mem trivial))
  -- modulo the closed ideal, the homomorphism is a substitution in the stage `2 N`
  have hsub := LaurentCoordinateAlgebra.lift_sub_aeval_proj_mem
    (exists_sugawaraMode_mem_of_mem_nhds (hΦ := hΦ) (hΦs := hΦs) h) hclosed (N := 2 * N)
    (fun _ j hj ↦ mem_centerOrderIdeal_iff_coe_mem.2
      (sugawaraMode_mem_completedOrderLeftIdeal (by push_cast at hj; omega))) x
  have hlift : sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔ _ :=
    ⟨fun hx ↦ (Submodule.sub_mem_iff_right _ hx).1 hsub,
      fun hx ↦ (Submodule.sub_mem_iff_left _ hx).1 hsub⟩
  refine hlift.trans (aeval_sugawaraMode_mem_iff h
    (n := fun i : LaurentCoordinateAlgebra.StageIndex Unit (2 * N) ↦ -i.val.2 - 2)
    (fun i j hij ↦ Subtype.ext (Prod.ext rfl ?_)) fun i ↦ ?_)
  · dsimp only at hij
    omega
  · have := i.property
    push_cast at this
    omega

/-- The homomorphism from the coordinate algebra to the critical center is injective. -/
theorem sugawaraCenterHom_injective :
    Function.Injective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ LaurentCoordinateAlgebra.ext fun N ↦ ?_
  rw [map_zero]
  exact LaurentCoordinateAlgebra.proj_eq_zero_of_le (Nat.le_mul_of_pos_left N two_pos)
    ((sugawaraCenterHom_mem_centerOrderIdeal_iff h).1 (hx ▸ zero_mem _))

/-- **The Segal--Sugawara modes are topologically free generators of a closed subalgebra of the
critical center.** The homomorphism from the coordinate algebra of Laurent series is a
homeomorphism onto its image, which is closed. -/
theorem isClosedEmbedding_sugawaraCenterHom :
    Topology.IsClosedEmbedding (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  have hind : Topology.IsInducing (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
    · simpa using ((continuous_sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h).tendsto 0).le_comap
    · refine (((hasBasis_nhds_zero_center Φ hΦ hΦs a).comap _).le_basis_iff
        LaurentCoordinateAlgebra.hasBasis_nhds_zero).2 fun N _ ↦ ⟨N, trivial, fun x hx ↦ ?_⟩
      exact LaurentCoordinateAlgebra.proj_eq_zero_of_le (Nat.le_mul_of_pos_left N two_pos)
        ((sugawaraCenterHom_mem_centerOrderIdeal_iff h).1 hx)
  have : IsUniformAddGroup Z := inferInstanceAs (IsUniformAddGroup (Z).toSubring.toAddSubgroup)
  exact ⟨⟨hind, sugawaraCenterHom_injective h⟩,
    (AddMonoidHom.isUniformInducing_of_isInducing hind).isComplete_range.isClosed⟩

/-- **The Segal--Sugawara modes are algebraically independent at the critical level.** -/
theorem algebraicIndependent_sugawaraMode :
    AlgebraicIndependent K fun n : ℤ ↦
      (⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ : Z) := by
  convert ((LaurentCoordinateAlgebra.algebraicIndependent_coord Unit K).map'
    (sugawaraCenterHom_injective (hΦ := hΦ) (hΦs := hΦs) h)).comp (fun n : ℤ ↦ ((), -n - 2))
    (fun m n hmn ↦ by have := congrArg Prod.snd hmn; dsimp only at this; omega) using 1
  exact funext fun n ↦ Subtype.ext (by simp)

end Critical

end TauCeti.CurrentAlgebra
