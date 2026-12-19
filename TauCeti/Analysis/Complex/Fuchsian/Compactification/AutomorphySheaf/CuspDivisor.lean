/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Divisor.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Automorphy.Section

/-!
# Sections of even weight vanishing at the cusps

Let `Γ ≤ PSL(2, ℝ)` be discrete with compact compactified quotient `X(Γ)`, let `Γ' ≤ SL(2, ℝ)`
have image `Γ`, and let `ω` be a `1`-form on `X(Γ)`, meromorphic and of finite order everywhere,
with `π^* ω = f(τ) dτ` on `ℍ`. A global section `F` of weight `2 n` vanishes at a cusp exactly
when the meromorphic function `F / f ^ n` on `X(Γ)` has order at least `1 - D_{2 n}(c)` at its
cusp orbit `c` (`Subgroup.CompactifiedQuotient.isZeroAt_iff_le_order_ofCusp`). Both say that the
coefficient `G` of `F` in the automorphy frame at the cusp vanishes at `q = 0`: the order of
`F / f ^ n` at `c` is the order of `G` at `0` minus `D_{2 n}(c)`
(`Subgroup.CompactifiedQuotient.order_ofCusp_automorphySectionsToMeromorphic`), and if the cusp
is that of a cusp datum `D` and `s` lifts `D.scaling`, then `F ∣[2 * n] s⁻¹` tends to `G 0` at
`i∞` (`TauCeti.Subgroup.CuspDatum.tendsto_slash_automorphySection`).

So `F` vanishes at every cusp exactly when `F / f ^ n` is a global section of `𝒪(D_{2 n} - C)`,
for the cusp divisor `C = Σ_c [c]` (`Subgroup.CompactifiedQuotient.forall_isZeroAt_iff`), which
only needs finitely many cusps. In weight `2` the floor corrections `⌊δ(x)⌋` in `D_2` are `1` at
the cusps and `0` elsewhere, so the divisor `D_2 - C` is `div ω`
(`Subgroup.CompactifiedQuotient.automorphyDivisor_one_sub_cuspDivisor`), a canonical divisor:
the sections of weight `2` vanishing at the cusps are the holomorphic `1`-forms on `X(Γ)`.

In odd weight the role of `C` is played by the divisor `C_reg` of the regular cusps
(`Subgroup.CompactifiedQuotient.regularCuspDivisor`).

## Main declarations

* `Subgroup.CompactifiedQuotient.cuspDivisor`: the cusp divisor `C`, of degree the number of
  cusps (`Subgroup.CompactifiedQuotient.degree_cuspDivisor`).
* `Subgroup.CompactifiedQuotient.regularCuspDivisor`: the divisor `C_reg` of the cusps that are
  regular for a subgroup `Γ'` of `SL(2, ℝ)` (`Subgroup.CuspOrbit.IsRegular`), supported on the
  regular cusps (`Subgroup.CompactifiedQuotient.support_regularCuspDivisor`), of degree the
  number of regular cusps (`Subgroup.CompactifiedQuotient.degree_regularCuspDivisor`).
* `Subgroup.CompactifiedQuotient.isZeroAt_iff_le_order_ofCusp`: vanishing at a cusp in terms of
  the order of `F / f ^ n`.
* `Subgroup.CompactifiedQuotient.forall_isZeroAt_iff`: the global sections of weight `2 n`
  vanishing at every cusp go to the global sections of `𝒪(D_{2 n} - C)`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §3.5, in particular the proof of Theorem 3.5.1.
-/

public noncomputable section

open Filter MulAction Set TauCeti UpperHalfPlane
open scoped MatrixGroups Topology
open TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)}

/-! ### The cusp divisor -/

section CuspDivisor

variable [Finite Γ.CuspOrbit]

variable (Γ) in
/-- **The cusp divisor** `C = Σ_c [c]` of `X(Γ)`, the sum of its finitely many cusps. -/
def cuspDivisor : WeilDivisor Γ.CompactifiedQuotient :=
  WeilDivisor.ofFinset (Set.finite_range ofCusp).toFinset

@[simp]
theorem cuspDivisor_ofQuotient (q : orbitRel.Quotient Γ ℍ) :
    cuspDivisor Γ (ofQuotient q) = 0 := by
  classical
  simp [cuspDivisor, ← WeilDivisor.coeff_eq_apply]

@[simp]
theorem cuspDivisor_ofCusp (C : Γ.CuspOrbit) : cuspDivisor Γ (ofCusp C) = 1 := by
  classical
  simp [cuspDivisor, ← WeilDivisor.coeff_eq_apply]

/-- The cusp divisor is effective. -/
theorem cuspDivisor_nonneg : 0 ≤ cuspDivisor Γ :=
  WeilDivisor.ofFinset_nonneg _

/-- The degree of the cusp divisor is the number of cusps. -/
theorem degree_cuspDivisor : WeilDivisor.degree (cuspDivisor Γ) = Nat.card Γ.CuspOrbit := by
  rw [cuspDivisor, WeilDivisor.degree_ofFinset,
    ← Set.ncard_eq_toFinset_card (range ofCusp) (Set.finite_range ofCusp),
    Set.ncard_range_of_injective fun _ _ h ↦ ofCusp.inj h]

end CuspDivisor

/-! ### The regular cusp divisor -/

section RegularCuspDivisor

variable [Finite Γ.CuspOrbit] {Γ' : _root_.Subgroup SL(2, ℝ)}

variable (Γ') in
/-- **The regular cusp divisor** `C_reg = Σ_c [c]` of `X(Γ)`, the sum of the cusps that are
regular for `Γ'` (`Subgroup.CuspOrbit.IsRegular`). -/
def regularCuspDivisor : WeilDivisor Γ.CompactifiedQuotient :=
  WeilDivisor.ofFinset (Set.toFinite (ofCusp '' {C : Γ.CuspOrbit | C.IsRegular Γ'})).toFinset

/-- The regular cusp divisor vanishes at the points of `Γ \ ℍ`. -/
@[simp]
theorem regularCuspDivisor_ofQuotient (q : orbitRel.Quotient Γ ℍ) :
    regularCuspDivisor Γ' (ofQuotient q) = 0 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply]

/-- The regular cusp divisor is `1` at a regular cusp. -/
@[simp]
theorem regularCuspDivisor_ofCusp_of_isRegular {C : Γ.CuspOrbit} (hC : C.IsRegular Γ') :
    regularCuspDivisor Γ' (ofCusp C) = 1 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply, hC]

/-- The regular cusp divisor is `0` at an irregular cusp. -/
@[simp]
theorem regularCuspDivisor_ofCusp_of_not_isRegular {C : Γ.CuspOrbit} (hC : ¬C.IsRegular Γ') :
    regularCuspDivisor Γ' (ofCusp C) = 0 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply, hC]

/-- The support of the regular cusp divisor is the set of regular cusps. -/
@[simp]
theorem support_regularCuspDivisor :
    (regularCuspDivisor Γ' (Γ := Γ)).support =
      (Set.toFinite (ofCusp '' {C : Γ.CuspOrbit | C.IsRegular Γ'})).toFinset :=
  WeilDivisor.support_ofFinset _

/-- A point is in the support of the regular cusp divisor exactly when it is a regular cusp.
`simp` reaches this through `support_regularCuspDivisor`; this form is not a simp lemma, as simp
normal form reads membership in a support as a nonzero coefficient. -/
theorem mem_support_regularCuspDivisor {x : Γ.CompactifiedQuotient} :
    x ∈ (regularCuspDivisor Γ').support ↔ ∃ C : Γ.CuspOrbit, C.IsRegular Γ' ∧ ofCusp C = x := by
  simp

/-- The regular cusp divisor is effective. -/
theorem regularCuspDivisor_nonneg : 0 ≤ regularCuspDivisor Γ' (Γ := Γ) :=
  WeilDivisor.ofFinset_nonneg _

/-- The degree of the regular cusp divisor is the number of regular cusps. -/
theorem degree_regularCuspDivisor :
    WeilDivisor.degree (regularCuspDivisor Γ' (Γ := Γ)) =
      Nat.card {C : Γ.CuspOrbit // C.IsRegular Γ'} := by
  rw [regularCuspDivisor, WeilDivisor.degree_ofFinset,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_image_of_injective _ fun _ _ h ↦ ofCusp.inj h, ← Nat.card_coe_set_eq, Set.coe_ofPred]

end RegularCuspDivisor

variable [DiscreteTopology Γ] [CompactSpace Γ.CompactifiedQuotient]

-- a compact `X(Γ)` has finitely many cusps, so its cusp divisor is defined
attribute [local instance] finite_cuspOrbit

variable (ω : OneForm Γ.CompactifiedQuotient)

/-- **The weight-`2` divisor minus the cusps is the divisor of `ω`**: `D_2 - C = div ω`. When `ω`
is meromorphic and of finite order everywhere, `D_2 - C` is therefore a canonical divisor. -/
theorem automorphyDivisor_one_sub_cuspDivisor :
    automorphyDivisor ω 1 - cuspDivisor Γ = ω.divisor := by
  refine Finsupp.ext fun x ↦ ?_
  rw [Finsupp.sub_apply, automorphyDivisor_apply]
  cases x with
  | ofQuotient q =>
    have he := cardStabilizerOnOrbit_pos q
    rw [floor_mul_orbifoldDefect_ofQuotient, cuspDivisor_ofQuotient,
      Int.ediv_eq_zero_of_lt (by positivity) (by omega)]
    simp
  | ofCusp C =>
    rw [floor_mul_orbifoldDefect_ofCusp, cuspDivisor_ofCusp]
    simp

/-! ### Vanishing at the cusps -/

variable {Γ' : _root_.Subgroup SL(2, ℝ)}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ) {n : ℕ}
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

/-- **Vanishing at a cusp, in terms of the order.** A global section `F` of weight `2 n` vanishes
at the cusp of `D` exactly when `F / f ^ n` has order at least `1 - D_{2 n}(c)` at its cusp
orbit `c`. -/
theorem isZeroAt_iff_le_order_ofCusp
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) (D : Γ.CuspDatum) :
    OnePoint.IsZeroAt D.cusp F (2 * n) ↔
      ((1 - automorphyDivisor ω n (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) ≤
        MeromorphicFunction.order (ofCusp D.cuspOrbit)
          (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective D.scaling
  have hG := analyticAt_automorphyDescent_zero_of_automorphySections hΓ F D hs
  obtain ⟨g, hgΓ', hg⟩ := D.exists_mem_coe_eq_generator hΓ
  have hF := isAutomorphySection_coe F
  have hk := TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n
  set G := TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F
  -- `F` is the local section with coefficient `G` on all of `ℍ`
  have hFG : (F : ℍ → ℂ) = TauCeti.Subgroup.CuspDatum.automorphySection D s (2 * n) 0 G :=
    funext fun τ ↦ by
      rw [TauCeti.Subgroup.CuspDatum.automorphySection_def]
      exact (TauCeti.Subgroup.CuspDatum.automorphyFrame_mul_automorphyDescent hs hg hk (A := 0)
        (fun σ _ ↦ hF.apply_smul g hgΓ' σ) two_pos
        ((TauCeti.Subgroup.CuspDatum.mem_horodisc D).mpr (D.scaling • τ).im_pos)).symm
  have hlim := TauCeti.Subgroup.CuspDatum.tendsto_slash_automorphySection (k := 2 * n) (r := 0) hs
    hG.continuousAt
  rw [pow_zero, one_mul] at hlim
  have hG0 : G 0 = 0 ↔ 0 < _root_.meromorphicOrderAt G 0 := by
    rw [← tendsto_zero_iff_meromorphicOrderAt_pos hG.meromorphicAt]
    have h := hG.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact ⟨fun h0 ↦ by rwa [h0] at h, fun h0 ↦ tendsto_nhds_unique h h0⟩
  rw [OnePoint.isZeroAt_iff (CuspDatum.mapGL_inv_smul_infty hs), hFG,
    order_ofCusp_automorphySectionsToMeromorphic ω hΓ hω hω₀ F D hs]
  refine (⟨fun h ↦ tendsto_nhds_unique hlim h, fun h ↦ by rwa [h] at hlim⟩ :
    IsZeroAtImInfty _ ↔ G 0 = 0).trans (hG0.trans ?_)
  generalize _root_.meromorphicOrderAt G 0 = a
  induction a with
  | top => simp
  | coe a =>
    norm_cast
    omega

/-- **The sections vanishing at the cusps are the sections of `𝒪(D_{2 n} - C)`.** A global
section `F` of weight `2 n` vanishes at every cusp exactly when `F / f ^ n` is a global section of
`𝒪(D_{2 n} - C)` for the cusp divisor `C`. -/
theorem forall_isZeroAt_iff
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) :
    (∀ D : Γ.CuspDatum, OnePoint.IsZeroAt D.cusp F (2 * n)) ↔
      automorphySectionsToMeromorphic ω hΓ hω hω₀ F ∈
        LinearMap.range
          (divisorSections.toMeromorphic (automorphyDivisor ω n - cuspDivisor Γ)) := by
  rw [divisorSections.mem_range_toMeromorphic_iff]
  refine ⟨fun h x ↦ ?_, fun h D ↦ ?_⟩
  · cases x with
    | ofQuotient p =>
      obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
      simpa using neg_automorphyDivisor_le_order_ofQuotient ω hΓ hω hω₀ F τ
    | ofCusp C =>
      obtain ⟨D, rfl⟩ : ∃ D : Γ.CuspDatum, D.cuspOrbit = C :=
        ⟨C.cuspDatum, C.cuspOrbit_cuspDatum⟩
      simpa [neg_sub] using (isZeroAt_iff_le_order_ofCusp ω hΓ hω hω₀ F D).mp (h D)
  · rw [isZeroAt_iff_le_order_ofCusp ω hΓ hω hω₀ F D]
    simpa [neg_sub] using h (ofCusp D.cuspOrbit)

end Subgroup.CompactifiedQuotient
