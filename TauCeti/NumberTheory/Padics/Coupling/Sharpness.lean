/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.SelectedCoefficient
public import TauCeti.NumberTheory.Padics.Coupling.Substitution
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Scaling
public import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Weight

/-!
# The sharp coefficient of a coupling family

In the distinguished copy add a unit-norm multiple of the source variable to the partner variable.
In each other copy substitute a multiple of the source variable. For multiplicities `j`, the
selected degree has `p ^ e i * j i` at source `i` and counts `j i` at its partner.
The theorem computes the norm of the coefficient at these two degrees when the original
product of rescalings is integral. In additive valuations the answer is the total multiplicity
times the valuation of the scale, minus the valuation of the partner-degree factorial.

The distinguished-copy jet and coefficient calculation adapt
`New.exists_jet_prod_copySubst_couplingSubst` and `New.IsCouplingFamily.norm_coeff_pairExponent`
from [`Couplings.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean#L321-L407)
in `grh-lean` (Apache 2.0, copyright 2026 Anthropic, PBC).
-/

public section

open MvPowerSeries Finset

namespace MvPowerSeries
variable {R K X : Type*} [CommSemiring R] [CommRing K] [Algebra ℚ K]

private theorem exists_pderiv_map_mul_subst_exp
    (f : R →+* K) (W Ξ : MvPowerSeries X R) (c : K) (x : X)
    (hW : W ∣ pderiv x W) (hs : PowerSeries.HasSubst (c • Ξ.map f)) :
    ∃ B : MvPowerSeries X R,
      pderiv x (W.map f * (PowerSeries.substAlgHom hs) (PowerSeries.exp K)) =
        (c • (pderiv x Ξ).map f + B.map f) *
          (W.map f * (PowerSeries.substAlgHom hs) (PowerSeries.exp K)) := by
  simp only [PowerSeries.coe_substAlgHom]
  obtain ⟨B, hB⟩ := hW
  refine ⟨B, ?_⟩
  rw [Derivation.leibniz, pderiv_subst_exp hs, Derivation.map_smul, pderiv_map, pderiv_map, hB,
    map_mul, smul_eq_mul, smul_eq_mul]
  ring

end MvPowerSeries

namespace MvPowerSeries
variable {R K X : Type*} [CommRing R] [CommRing K] [Algebra ℚ K]

/-- The normalized jet of a product with one translated copy reduces to the product of first
derivatives of the exponent at the distinguished substitution, with source scale lifted by `a`. -/
theorem exists_normalized_jet_prod_copySubst {k I J : Type*} [CommSemiring k] [Fintype I]
    [DecidableEq I] (f : R →+* K) (r : R →+* k) {t : R} {c : K} (ht : r t = 0)
    (hc : c * f t = 1) (W Ξ : MvPowerSeries X R) (hs : PowerSeries.HasSubst (c • Ξ.map f))
    (F : MvPowerSeries X K) (hF : F = W.map f * (PowerSeries.substAlgHom hs) (PowerSeries.exp K))
    (δ : I → K) (i₀ : I) (a : R) (hδ : δ i₀ = f a) (y : J → X) (s : Finset J)
    (hW : ∀ j ∈ s, W ∣ pderiv (y j) W) :
    let G := ∏ i : I, copySubst (TauCeti.couplingSubst δ i₀ i) F
    ∃ g : MvPowerSeries (X × Fin 2) R,
      g.map r = ∏ i ∈ s, (copySubst ![a, (1 : R)] (pderiv (y i) Ξ)).map r ∧
      ∀ q : MvPolynomial (X × Fin 2) K,
        MvPolynomial.jetPairing (q * ∏ i ∈ s, MvPolynomial.X (y i, (1 : Fin 2))) G =
          c ^ s.card * MvPolynomial.jetPairing q (g.map f * G) := by
  intro G
  have hlog (j : J) (hj : j ∈ s) : ∃ B : MvPowerSeries (X × Fin 2) R,
      pderiv (y j, 1) G =
        (c • (copySubst ![a, (1 : R)] (pderiv (y j) Ξ)).map f + B.map f) * G := by
    obtain ⟨B, hB⟩ := exists_pderiv_map_mul_subst_exp f W Ξ c (y j) (hW j hj) hs
    rw [← hF] at hB
    refine ⟨copySubst ![a, (1 : R)] B, ?_⟩
    have hcopy : TauCeti.couplingSubst δ i₀ i₀ = fun k ↦ f (![a, (1 : R)] k) := by
      funext i
      fin_cases i <;> simp [hδ]
    rw [TauCeti.pderiv_prod_copySubst_couplingSubst_of_pderiv_eq_mul δ (Finset.mem_univ i₀) hB,
      hcopy]
    simp [map_copySubst, G]
  exact exists_normalized_jet_mul_prod_X f r ht hc (fun i ↦ (y i, 1)) _ s hlog

end MvPowerSeries

open MvPowerSeries Finsupp IsLocalRing Finset Function
namespace TauCeti.IsCouplingFamily

variable {K Φ B I : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] [Fintype I] [DecidableEq I]
  {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K}

private theorem isUnit_constantCoeff_of_prod_rescale_eq_map {X I K : Type*} [CommRing K] [Fintype I]
    (A : Subring K) (a : A) (U : MvPowerSeries X A) (F : MvPowerSeries X K) (δ : I → K)
    (ha : IsUnit a) (hz : constantCoeff F = A.subtype a)
    (hU : ∏ i : I, rescale (fun _ : X ↦ δ i) F = U.map A.subtype) : IsUnit (constantCoeff U) := by
  have hres (i : I) : constantCoeff (rescale (fun _ : X ↦ δ i) F) = A.subtype a := by
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, prod_zero_index, one_mul,
      coeff_zero_eq_constantCoeff_apply]
  have heq : a ^ Fintype.card I = constantCoeff U := by
    apply A.subtype_injective
    simpa only [map_prod, constantCoeff_map, hres, Finset.prod_const, Finset.card_univ, map_pow]
      using congrArg constantCoeff hU
  rw [← heq]
  exact ha.pow _

private theorem isUnit_coeff_mul_of_map_residue_eq {A X : Type*} [CommRing A] [IsLocalRing A]
    (U g P : MvPowerSeries X A) (α : X →₀ ℕ) (u : Aˣ)
    (hg : g.map (residue A) = (rescale (fun _ ↦ (u : A)) P).map (residue A))
    (h : IsUnit (coeff α (rescale (fun _ ↦ (↑u⁻¹ : A)) U * P))) : IsUnit (coeff α (g * U)) := by
  let V := rescale (fun _ : X ↦ (↑u⁻¹ : A)) U
  have hV : rescale (fun _ : X ↦ (u : A)) V = U := by
    simp [V, rescale_rescale, Pi.mul_def, ← Pi.one_def]
  have hcoeff : IsUnit (coeff α (rescale (fun _ : X ↦ (u : A)) (V * P))) := by
    rw [coeff_rescale, Finsupp.prod_pow_eq_pow_degree]
    exact (u.isUnit.pow _).mul h
  rw [map_mul, hV] at hcoeff
  rw [← residue_ne_zero_iff_isUnit, ← coeff_map, map_mul, hg, mul_comm, ← map_mul, coeff_map]
  exact (residue_ne_zero_iff_isUnit _).mpr hcoeff

/-- For a lowest-exponent family, the norm of the selected coefficient in the distinguished
two-copy substitution, multiplied by the norm of the partner-degree factorial, is the norm
of the exponential scale raised to the total multiplicity. The distinguished source scale can be
any scalar of norm one. -/
theorem norm_factorial_mul_coeff_prod_copySubst_couplingSum
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (F : MvPowerSeries (Φ × B) K)
    (hF : F = W.map (Subring.unitClosedBall K).subtype * (PowerSeries.exp K).subst
      (κ • (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    (δ : I → K) (i₀ : I) (hδ : ‖δ i₀‖ = 1)
    (hU : ∏ i : I, rescale (fun _ : Φ × B ↦ δ i) F = U.map (Subring.unitClosedBall K).subtype) :
    let α := ∑ i : s, j i • single (i.val, b) (p ^ e i)
    let β := ∑ i : s, j i • single (pr (e i) i, b) 1
    ‖β.prod (fun _ n ↦ (n.factorial : K))‖ *
      ‖coeff (α.embDomain (Embedding.sectL (Φ × B) (0 : Fin 2)) +
        β.embDomain (Embedding.sectL (Φ × B) 1)) (∏ i : I, copySubst (couplingSubst δ i₀ i) F)‖ =
        ‖κ‖ ^ ∑ i : s, j i := by
  classical
  intro α β
  let A := Subring.unitClosedBall K
  let a : A := ⟨δ i₀, Subring.mem_unitClosedBall.mpr hδ.le⟩
  let u := (isUnit_unitClosedBall_iff_norm_eq_one.mpr hδ : IsUnit a).unit
  let f := A.subtype
  let Ξ : MvPowerSeries (Φ × B) A := couplingSum p S pr l
  let t : A := ⟨κ⁻¹, Subring.mem_unitClosedBall.mpr
    ((norm_inv κ).trans_le (inv_le_one_of_one_le₀ hκ.le))⟩
  have ht : residue A t = 0 := by
    rw [residue_eq_zero_iff, maximalIdeal_unitClosedBall, mem_unitBallIdeal]
    exact (norm_inv κ).trans_lt (inv_lt_one_of_one_lt₀ hκ)
  have hc : κ * f t = 1 := mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans hκ))
  have hΞ : constantCoeff Ξ = 0 := constantCoeff_couplingSum (zero_lt_one.trans hp).ne'
  let T := (Finset.univ : Finset s).sigma fun i ↦ Finset.range (j i)
  let y (z : Σ _ : s, ℕ) : Φ × B := (pr (e z.1) z.1, b)
  let G := ∏ i : I, copySubst (couplingSubst δ i₀ i) F
  let ι₀ := Embedding.sectL (Φ × B) (0 : Fin 2)
  have hzero : constantCoeff (κ • Ξ.map f) = 0 := by simp [smul_eq_C_mul, hΞ]
  obtain ⟨g, hg, hj⟩ := exists_normalized_jet_prod_copySubst f (residue A) ht hc W Ξ
    (.of_constantCoeff_zero hzero) F (by simpa only [PowerSeries.coe_substAlgHom] using hF)
    δ i₀ (u : A) (by simp [u, f, a]) y T (fun _ _ ↦ hW.dvd)
  have hcard : T.card = ∑ i : s, j i := by simp [T]
  have hβ : ∑ z ∈ T, single (y z) 1 = β := by simp [T, y, β, Finset.sum_sigma]
  have hfac := factorial_mul_coeff_of_jetPairing_mul_prod_X T y α
    (fun ⦃_ _⦄ h ↦ mul_left_cancel₀ (α.prod_factorial_ne_zero (R := K)) h)
    (κ ^ T.card) G (g.map f * G) (hj _)
  dsimp only at hfac
  rw [hβ, hcard] at hfac
  have hg0 : (killCompl ι₀ g).map (residue A) =
      (rescale (fun _ ↦ (u : A)) (∏ i : s, pderiv (pr (e i) i, b) Ξ ^ j i)).map (residue A) := by
    rw [← killCompl_map, hg, map_prod]
    simp [ι₀, killCompl_map, killCompl_copySubst, T, y, Finset.prod_sigma]
  have hG0 : killCompl ι₀ G = U.map f := by
    simpa [G, ι₀, map_prod, killCompl_copySubst] using hU
  have hz : constantCoeff F = f (constantCoeff W) := by
    rw [hF, map_mul, constantCoeff_map, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hzero]
    simp [f]
  have hU0 := isUnit_constantCoeff_of_prod_rescale_eq_map A _ U F δ (hW.map constantCoeff) hz hU
  have hlead := isUnit_coeff_mul_of_map_residue_eq U _ _ α u hg0
    ((he.isUnit_coeff_mul_prod_pderiv_couplingSum_iff (l := l) hp hpK hS s b j _).2
      ⟨by rwa [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, prod_zero_index, one_mul,
          coeff_zero_eq_constantCoeff_apply], hl⟩)
  have hlast : ‖coeff α (killCompl ι₀ (g.map f * G))‖ = 1 := by
    rw [map_mul, killCompl_map, hG0, ← map_mul, coeff_map]
    exact isUnit_unitClosedBall_iff_norm_eq_one.mp hlead
  change ‖β.prod (fun _ n ↦ (n.factorial : K))‖ *
    ‖coeff (α.embDomain ι₀ + β.embDomain (Embedding.sectL (Φ × B) 1)) G‖ = _
  rw [← norm_mul, hfac, norm_mul, norm_pow, hlast, mul_one]

end TauCeti.IsCouplingFamily
