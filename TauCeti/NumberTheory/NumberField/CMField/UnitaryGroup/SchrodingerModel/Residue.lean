/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SchrodingerModel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
import Mathlib.Analysis.Normed.Ring.Finite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ModEq

/-!
# Residue expansion of a Schrödinger vacuum

When the selected places are disjoint from their conjugates, the modulus clears the projected
phase denominators, and the scalar residue ring is finite, the conjugate-side Schrödinger shift
of the integral box is a sum of its residue indicators with root-of-unity coefficients.
In an ultrametric norm, the linear-functional value of one residue indicator then dominates
that of the shifted box.

The expansion follows `New.exists_rho_finVec_vacElem_eq_sum_modDatum` in
`grh/src/Lib/General/Algebra/LevelModulus.lean`. The norm comparison is the finite-place step of
`New.Data.exists_norm_le_norm_indicatorDatum` in
`grh/src/New/Derivatives/Sharpness/BoundAttained.lean`.
Both are from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n]

local notation "O" => integralAdeles (𝓞 E) E
local notation "Q(" δ ")" => O ⧸ completedIdeal E (Ideal.span {δ})
local notation "red(" δ ")" => Ideal.Quotient.mk (completedIdeal E (Ideal.span {δ}))

/-- The character on integral vectors defined by `u` is constant on residue classes
modulo `δ` when each `δ * u i` is integral. -/
private theorem selfDualAddChar_eq_of_mk_eq_mk (δ : 𝓞 E) {u : n → 𝔸ᶠ[E]}
    (hu : ∀ i, algebraMap (𝓞 E) 𝔸ᶠ[E] δ * u i ∈ O) {x y : n → O}
    (heq : ∀ i, red(δ) (x i) = red(δ) (y i)) :
    W.selfDualAddChar (u ⬝ᵥ fun i ↦ (x i : 𝔸ᶠ[E])) =
      W.selfDualAddChar (u ⬝ᵥ fun i ↦ (y i : 𝔸ᶠ[E])) := by
  have hdiff : (u ⬝ᵥ fun i ↦ (x i : 𝔸ᶠ[E])) - (u ⬝ᵥ fun i ↦ (y i : 𝔸ᶠ[E])) ∈ O := by
    rw [← dotProduct_sub]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    obtain ⟨a, ha, he⟩ := modEq_iff.mp
      ((modEq_iff_sub_mem_completedIdeal (x i) (y i)).mpr (Ideal.Quotient.eq.mp (heq i)))
    rw [Pi.sub_apply, he, ← mul_assoc, mul_comm (u i)]
    exact mul_mem (hu i) ha
  rw [← sub_add_cancel (u ⬝ᵥ fun i ↦ (x i : 𝔸ᶠ[E])) (u ⬝ᵥ fun i ↦ (y i : 𝔸ᶠ[E])),
    AddChar.map_add_eq_mul, W.selfDualAddChar_eq_one_of_mem hdiff, one_mul]

/-- The descended phase evaluates to the original phase on every integral lift. -/
private theorem exists_residuePhase_apply_mk (δ : 𝓞 E) (u : n → 𝔸ᶠ[E])
    (hu : ∀ i, algebraMap (𝓞 E) 𝔸ᶠ[E] δ * u i ∈ O) :
    ∃ χ : AddChar (n → Q(δ)) Circle, ∀ z : n → O,
      χ (fun i ↦ red(δ) (z i)) = W.selfDualAddChar (u ⬝ᵥ fun i ↦ (z i : 𝔸ᶠ[E])) := by
  let q : (n → O) →+ (n → Q(δ)) := AddMonoidHom.piMap fun _ ↦ (red(δ)).toAddMonoidHom
  have hq : Function.Surjective q :=
    Function.Surjective.piMap fun _ ↦ Ideal.Quotient.mk_surjective
  let d : (n → O) →+ 𝔸ᶠ[E] :=
    (dotProductBilin 𝔸ᶠ[E] 𝔸ᶠ[E] u).toAddMonoidHom.comp
      (AddMonoidHom.piMap fun _ ↦ (O).val.toAddMonoidHom)
  let p := AddChar.toAddMonoidHomEquiv (W.selfDualAddChar.compAddMonoidHom d)
  have hq_apply (z : n → O) : q z = fun i ↦ red(δ) (z i) := by
    funext i
    rw [AddMonoidHom.piMap_apply]
    -- The quotient ring hom and its additive hom have the same underlying function.
    rfl
  have hd (z : n → O) : d z = u ⬝ᵥ fun i ↦ (z i : 𝔸ᶠ[E]) := by
    simp only [d, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      dotProductBilin_apply_apply]
    congr 1
  have hk : q.ker ≤ p.ker := by
    intro z hz
    have he := AddMonoidHom.mem_ker.mp hz
    rw [← map_zero q, hq_apply z, hq_apply 0] at he
    simp only [AddMonoidHom.mem_ker, p, AddChar.toAddMonoidHomEquiv_apply,
      AddChar.compAddMonoidHom_apply, hd, ofMul_eq_zero]
    rw [W.selfDualAddChar_eq_of_mk_eq_mk δ hu (congrFun he)]
    simp
  refine ⟨AddChar.toAddMonoidHomEquiv.symm (q.liftOfSurjective hq ⟨p, hk⟩), fun z ↦ ?_⟩
  rw [← hq_apply, AddChar.toAddMonoidHomEquiv_symm_apply,
    AddMonoidHom.liftOfRightInverse_comp_apply]
  simp only [p, AddChar.toAddMonoidHomEquiv_apply, AddChar.compAddMonoidHom_apply, hd, toMul_ofMul]

/-- When `S` is disjoint from its conjugate, `δ` clears the projected phase denominators,
and the scalar residue ring is finite, the conjugate-side shift of the integral box expands
in residue indicators, with coefficients of order dividing the scalar residue cardinality. -/
theorem exists_schrodingerAct_star_smul_indicator_integralBox_eq_finsum
    (S : Set (HeightOneSpectrum (𝓞 E))) (δ : 𝓞 E) [Finite (Q(δ))]
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (y : n → 𝔸ᶠ[E]) (hy : ∀ i, algebraMap (𝓞 E) 𝔸ᶠ[E] δ * (star y i * indicatorOne S) ∈ O) :
    ∃ c : (n → Q(δ)) → ℂ, (∀ a, c a ^ Nat.card (Q(δ)) = 1) ∧
      W.schrodingerAct (indicatorOne (K := E) S) (star (indicatorOne (K := E) S) • y)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator 1) =
        ∑ᶠ a, c a • integralBoxResidueIndicator (K := E) S (Ideal.span {δ}) a := by
  classical
  let := Fintype.ofFinite (Q(δ))
  let u : n → 𝔸ᶠ[E] := fun i ↦ star y i * indicatorOne S
  have hproj (x : n → 𝔸ᶠ[E]) : u ⬝ᵥ x = star y ⬝ᵥ projectPlaces S x := by
    have hu : u = indicatorOne (K := E) S • star y := by
      ext i
      exact mul_comm _ _
    rw [hu, projectPlaces_eq_smul, smul_dotProduct, dotProduct_smul]
  obtain ⟨χ, hχ⟩ := W.exists_residuePhase_apply_mk δ u hy
  have hpow (a : n → Q(δ)) : χ a ^ Fintype.card (Q(δ)) = 1 := by
    rw [← χ.map_nsmul_eq_pow]
    have h : Fintype.card (Q(δ)) • a = 0 := funext fun i ↦ card_nsmul_eq_zero (x := a i)
    rw [h, AddChar.map_zero_eq_one]
  refine ⟨fun a ↦ χ a, fun a ↦ by
    rw [Nat.card_eq_fintype_card, ← Circle.coe_pow, hpow a, Circle.coe_one], ?_⟩
  rw [finsum_eq_sum_of_fintype, W.schrodingerAct_star_smul hS (fun x ↦ ?_) y]
  · funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ integralBox (K := E) S
    · have hphase : χ (integralBoxResidue S (Ideal.span {δ}) ⟨x, hx⟩) =
          W.selfDualAddChar (star y ⬝ᵥ projectPlaces S x) := by
        rw [← hproj]
        simp_rw [funext (integralBoxResidue_apply S (Ideal.span {δ}) ⟨x, hx⟩), hχ, hproj,
          projectPlaces_projectPlaces]
      have hsum := congrFun
        (finsum_integralBoxResidueIndicator S (Ideal.span {δ}) (Set.toFinite _)) x
      rw [finsum_eq_sum_of_fintype] at hsum
      simp only [Finset.sum_apply] at hsum
      rw [← projectPlaces_eq_smul, ← hphase, ← hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : integralBoxResidue S (Ideal.span {δ}) ⟨x, hx⟩ = a
      · rw [ha]
      · rw [integralBoxResidueIndicator_of_integralBoxResidue_ne S _ a hx ha, mul_zero, mul_zero]
    · simp only [Set.indicator_of_notMem hx, mul_zero,
        integralBoxResidueIndicator_eq_zero_of_notMem_integralBox S _ _ hx, Finset.sum_const_zero]
  · simp only [Set.indicator_apply, SetLike.mem_coe, projectPlaces_mem_integralBox, Pi.one_apply]

/-- When `S` is disjoint from its conjugate, `δ` clears the projected phase denominators,
and the scalar residue ring is finite, the shifted box belongs to any submodule containing the
residue indicators. In an ultrametric realization of the scalars, its linear-functional value
is bounded in norm by the value on one of those indicators. -/
theorem exists_norm_map_schrodingerAct_star_smul_indicator_integralBox_le
    (S : Set (HeightOneSpectrum (𝓞 E))) (δ : 𝓞 E) [Finite (Q(δ))]
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (y : n → 𝔸ᶠ[E]) (hy : ∀ i, algebraMap (𝓞 E) 𝔸ᶠ[E] δ * (star y i * indicatorOne S) ∈ O)
    {M : Submodule ℂ ((n → 𝔸ᶠ[E]) → ℂ)}
    (hM : ∀ a : n → Q(δ), integralBoxResidueIndicator (K := E) S (Ideal.span {δ}) a ∈ M)
    (L : M →ₗ[ℂ] ℂ) {F : Type*} [NormedField F] [IsUltrametricDist F] (σ : ℂ →+* F) :
    ∃ (hf : W.schrodingerAct (indicatorOne (K := E) S) (star (indicatorOne (K := E) S) • y)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator 1) ∈ M) (a : n → Q(δ)),
      ‖σ (L ⟨_, hf⟩)‖ ≤ ‖σ (L ⟨_, hM a⟩)‖ := by
  classical
  let := Fintype.ofFinite (Q(δ))
  obtain ⟨c, hc, heq⟩ :=
    W.exists_schrodingerAct_star_smul_indicator_integralBox_eq_finsum S δ hS y hy
  let g (a : n → Q(δ)) : M := ⟨_, hM a⟩
  rw [finsum_eq_sum_of_fintype] at heq
  have heq' := heq.trans (Submodule.coe_sum M (fun a ↦ c a • g a) Finset.univ).symm
  refine ⟨heq' ▸ (∑ a, c a • g a).property, ?_⟩
  have hsum : (⟨_, heq' ▸ (∑ a, c a • g a).property⟩ : M) = ∑ a, c a • g a :=
    Subtype.ext heq'
  simp only [hsum, map_sum, map_smul, smul_eq_mul, map_mul]
  obtain ⟨a, _, ha⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    Finset.univ_nonempty (fun b ↦ σ (c b) * σ (L (g b)))
  have ha' : ‖σ (c a)‖ = 1 :=
    (σ.isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hc a⟩)).norm_eq_one
  exact ⟨a, by simpa only [norm_mul, ha', one_mul] using ha⟩

end TauCeti.WeilData
