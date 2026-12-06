/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PadicInt

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.LocalField.Unramified.Factorization
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Constants
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PreTilt.TransitiveAction
import TauCeti.RingTheory.Perfectoid.UniformTilt.IsAlgClosed
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# Kummer chart properties of the Breuil–Kisin embedding for finite `p`-adic fields

Let `K` be a finite extension of `ℚ_p` embedded in `PadicAlgCl p`, with ramification index
`e = ramificationIndex ℚ_[p] K`, residue degree `f = inertiaDegree ℚ_[p] K`, and Galois group
`G_K = Gal(PadicAlgCl p / K) ⊆ G_p = Gal(PadicAlgCl p / ℚ_[p])`. For a uniformizer `π` of `𝒪[K]`
and a chart `c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f` with `θ(c.z) = π` (such as the
Breuil–Kisin chart constructed from an Eisenstein polynomial of `π` via
`TauCeti.Perfectoid.Chart.exists_of_isEisensteinAt`):

* An element `g ∈ G_p` fixes `c` (that is, fixes the constant ring `Λ = W(𝔽_{p^f})` pointwise and
  fixes `θ(c.z)`) if and only if `g` fixes `K` pointwise (`fixes_chart_iff_forall_apply_eq` and
  `fixes_chart_iff_mem_range_restrictScalars`).
* The index satisfies `e * f = [G_p : G_K]` (`ramificationIndex_mul_inertiaDegree_eq_index`).
* Because `X ^ (p ^ n) - π` is irreducible over `K`, compactness and transitivity on `p`-power
  roots of `π` give, for every `ε ∈ 𝒪_ℂ_[p]♭` with `ε♯ = 1` and every `l : ℕ`, an element
  `g ∈ G_K` with `g(c.z) = [ε]^l * c.z` (`exists_algEquiv_map_z_eq_teichmuller_pow_mul`).
* Extending the arithmetic Frobenius of `K^{ur}/K` to `PadicAlgCl p` produces an element of `G_K`
  that is a Frobenius for `p ^ f` on `𝒪[PadicAlgCl p]` (`exists_isFrob_inertiaDegree`).
* When `K / ℚ_[p]` is unramified, taking `π = -p` yields an unramified Kummer chart (`c.e = 1`,
  `c.E = c.z + p`) with `θ(c.z) = -p` (`exists_unramified_chart_of_isUnramified`).

## Main results

* `TauCeti.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap`: compatibility of
  `θ` on `W(𝓞_ℂ_[p]♭)` with `PadicComplex.integralCoefficientMap`.
* `TauCeti.PadicComplexInt.natCard_frobeniusFixedSubring_preTilt`: `𝔽_{p^f} ⊆ 𝓞_ℂ_[p]♭` has
  cardinality `p ^ f`.
* `TauCeti.PadicComplexInt.fixes_roots_iff_fixes_wittFrobeniusFixed`: `g ∈ G_p` fixes all
  `(p ^ f - 1)`-th roots of unity in `PadicAlgCl p` iff `g` fixes `W(𝔽_{p^f})` pointwise.
* `TauCeti.PadicComplexInt.fixes_unramifiedExtension_of_fixes_roots`: `g ∈ G_p` fixing all
  `(p ^ f - 1)`-th roots of unity fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise.
* `TauCeti.PadicComplexInt.fixes_chart_iff_forall_apply_eq`: `g ∈ G_p` fixes a uniformizer chart
  for `K` iff `g` fixes `K` pointwise.
* `TauCeti.PadicComplexInt.fixes_chart_iff_mem_range_restrictScalars`: equivalent membership form
  in `(AlgEquiv.restrictScalarsHom ℚ_[p]).range`.
* `TauCeti.PadicComplexInt.ramificationIndex_mul_inertiaDegree_eq_index`: `e * f = [G_p : G_K]`.
* `TauCeti.PadicComplexInt.exists_pow_sub_one_eq_one_residueField`: every nonzero element of
  `𝓀[PadicAlgCl p]` is a `((p ^ f) ^ m - 1)`-th root of unity for some `m ≠ 0`.
* `TauCeti.PadicComplexInt.exists_rootOfUnity_norm_sub_lt_one`: Teichmüller approximation of
  elements of `𝒪[PadicAlgCl p]` of norm `1` by `(q ^ m - 1)`-th roots of unity.
* `TauCeti.PadicComplexInt.norm_pow_sub_pow_lt_one_of_norm_sub_lt_one`: congruence modulo the
  maximal ideal of `𝒪[PadicAlgCl p]` is preserved by taking `n`-th powers.
* `TauCeti.PadicComplexInt.ringChar_residueField_eq_prime`: `ringChar 𝓀[K] = p` for any finite
  local field extension `K / ℚ_[p]`.
* `TauCeti.PadicComplexInt.exists_isFrob_inertiaDegree`: existence of a Frobenius for `p ^ f` in
  `G_K`.
* `TauCeti.PadicComplexInt.exists_algEquiv_apply_eq_of_pow_eq_uniformizer`: `G_K` acts
  transitively on the `p ^ n`-th roots of a uniformizer `π` in `PadicAlgCl p`.
* `TauCeti.PadicComplexInt.exists_algEquiv_map_z_eq_teichmuller_pow_mul`: Kummer transitivity
  `∃ g ∈ G_K, g(c.z) = [ε]^l * c.z`.
* `TauCeti.PadicComplexInt.exists_unramified_chart_of_isUnramified`: unramified Kummer chart
  with `θ(c.z) = -p`, `c.e = 1`, and `c.E = c.z + p` when `K / ℚ_[p]` is unramified.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §§1–2.
* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
-/

public section

open Ideal IsLocalRing Polynomial ValuativeRel _root_.WittVector
open scoped IntermediateField _root_.NormedField Valued

namespace TauCeti.PadicComplexInt

section PadicComplexHelpers

variable {p : ℕ} [hp : Fact p.Prime]

/-- Fontaine's `θ` restricted along `TauCeti.WittVector.padicIntHom` agrees with
`PadicComplex.integralCoefficientMap : ℤ_[p] →+* 𝓞_ℂ_[p]`. -/
theorem fontaineTheta_padicIntHom_eq_integralCoefficientMap (x : ℤ_[p]) :
    fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) x) =
      PadicComplex.integralCoefficientMap p x := by
  refine sub_eq_zero.mp <|
    IsHausdorff.haus' (I := Ideal.span {(p : 𝓞_ℂ_[p])}) (M := 𝓞_ℂ_[p]) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ : ((p : ℤ_[p]) ^ n) ∣ (x - (PadicInt.appr x n : ℤ_[p])) :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  refine ⟨(fontaineTheta 𝓞_ℂ_[p] p)
      (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) y) -
      PadicComplex.integralCoefficientMap p y, ?_⟩
  have hsub : x = (PadicInt.appr x n : ℤ_[p]) + (p : ℤ_[p]) ^ n * y := by
    linear_combination hy
  conv_lhs => rw [hsub]
  simp only [map_add, map_natCast, map_mul, map_pow]
  ring

/-- For `f ≠ 0`, the `p ^ f`-Frobenius-fixed subring of `PreTilt 𝓞_ℂ_[p] p` has cardinality
`p ^ f`. -/
theorem natCard_frobeniusFixedSubring_preTilt {f : ℕ} (hf : f ≠ 0) :
    Nat.card (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) = p ^ f := by
  let eInt : (NormedField.valuation (K := ℂ_[p])).integer ≃+* 𝓞_ℂ_[p] :=
    { toFun := fun x ↦ ⟨x.val, PadicComplexInt.mem_iff_norm_le_one.mpr
        (NNReal.coe_le_coe.mpr x.property)⟩
      invFun := fun x ↦ ⟨x.val, NNReal.coe_le_coe.mp
        (PadicComplexInt.mem_iff_norm_le_one.mp x.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have : Fact ¬IsUnit (p : (NormedField.valuation (K := ℂ_[p])).integer) :=
    ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
      (by simpa only [map_natCast] using h.map eInt.toRingHom)⟩
  have : TauCeti.IsAbsolutelyIntegrallyClosed
      (PreTilt (NormedField.valuation (K := ℂ_[p])).integer p) :=
    @PreTilt.instIsAbsolutelyIntegrallyClosed p _ ℂ_[p] _ _ _ _ _
  have : TauCeti.IsAbsolutelyIntegrallyClosed (PreTilt 𝓞_ℂ_[p] p) :=
    .of_surjective (PreTilt.map p eInt.toRingHom) fun u ↦
      ⟨PreTilt.map p eInt.symm.toRingHom u, by
        rw [← RingHom.comp_apply, ← PreTilt.map_comp, RingEquiv.toRingHom_eq_coe,
          RingEquiv.toRingHom_eq_coe, RingEquiv.comp_symm, PreTilt.map_id, RingHom.id_apply]⟩
  exact TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring p hf

/-- An automorphism `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes all `(p ^ f - 1)`-th roots of unity in
`PadicAlgCl p` if and only if `g` fixes the Witt constant ring `W(𝔽_{p^f}) ⊆ W(𝓞_ℂ_[p]♭)`
pointwise. -/
theorem fixes_roots_iff_fixes_wittFrobeniusFixed {f : ℕ} (hf : f ≠ 0)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
        WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) =
        WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a := by
  have hlift : ∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f),
      ∃ y : PadicAlgCl p, (algebraMap (PadicAlgCl p) ℂ_[p]) y =
        (𝓞_ℂ_[p]).subtype (TauCeti.Perfectoid.Chart.thetaConst p 𝓞_ℂ_[p] f a) := by
    refine TauCeti.Perfectoid.Chart.exists_thetaConst_lift hf
      (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype
      (algebraMap ℤ_[p] (PadicAlgCl p)) ?_
    ext x
    simp only [RingHom.comp_apply, TauCeti.Perfectoid.Chart.thetaConst_apply,
      TauCeti.WittVector.map_padicIntHom, fontaineTheta_padicIntHom_eq_integralCoefficientMap]
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
    exact (PadicComplex.integralCoefficientMap_coe p x).symm
  have hp_nil : ¬IsNilpotent (p : PadicAlgCl p) := fun hnil ↦
    hp.out.ne_zero (Nat.cast_eq_zero.mp (IsNilpotent.eq_zero hnil))
  exact TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq_of_lift
    (algebraMap (PadicAlgCl p) ℂ_[p]) (𝓞_ℂ_[p]).subtype hlift hf hp_nil
    (natCard_frobeniusFixedSubring_preTilt hf)
    g.toRingHom (MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ℂ_[p] g)
    (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])
    (fun x ↦ UniformSpace.Completion.algEquiv_smul_coe g x)
    (fun a ↦ (galoisEquiv_apply_coe g a).symm)

/-- Every nonzero element of the residue field of `PadicAlgCl p` is a `((p ^ f) ^ m - 1)`-th root
of unity for some `m ≠ 0`. -/
theorem exists_pow_sub_one_eq_one_residueField (f : ℕ)
    {y : ResidueField (Valued.integer (PadicAlgCl p))} (hy : y ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ y ^ ((p ^ f) ^ m - 1) = 1 := by
  let E : IntermediateField (ZMod p) (ResidueField (Valued.integer (PadicAlgCl p))) :=
    IntermediateField.adjoin (ZMod p) {y}
  have : FiniteDimensional (ZMod p) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have : Finite E := Module.finite_of_finite (ZMod p)
  let _ : Fintype E := Fintype.ofFinite E
  set m := Module.finrank (ZMod p) E
  have hm : m ≠ 0 := (Module.finrank_pos (R := ZMod p) (M := E)).ne'
  have hy_pow : y ^ p ^ m = y := by
    let yE : E := ⟨y, IntermediateField.subset_adjoin _ _ rfl⟩
    have hyE : yE ^ Fintype.card E = yE := FiniteField.pow_card yE
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := E),
      Nat.card_zmod] at hyE
    simpa only [yE, IntermediateField.coe_pow] using congrArg Subtype.val hyE
  have hy_q : y ^ ((p ^ f) ^ m) = y := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hiter : ∀ k : ℕ, y ^ (p ^ m) ^ k = y := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hy_pow]
    exact hiter f
  have hpos : 1 ≤ (p ^ f) ^ m := Nat.one_le_pow _ _ (pow_pos hp.out.pos f)
  exact ⟨m, hm, mul_right_cancel₀ hy
    (by rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]; exact hy_q)⟩

/-- **Teichmüller approximation in `𝒪[PadicAlgCl p]`.** Given `f ≠ 0` and `x : PadicAlgCl p` with
`‖x‖ = 1`, there exist `m ≠ 0` and a `(p ^ (f * m) - 1)`-th root of unity `ζ : PadicAlgCl p` with
`‖x - ζ‖ < 1`. -/
theorem exists_rootOfUnity_norm_sub_lt_one {f : ℕ} (hf : f ≠ 0) {x : PadicAlgCl p}
    (hx_le : ‖x‖ ≤ 1) (hx_not_lt : ¬‖x‖ < 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl p),
      m ≠ 0 ∧ ζ ^ ((p ^ f) ^ m - 1) = 1 ∧ ‖x - ζ‖ < 1 := by
  let x₀ : Valued.integer (PadicAlgCl p) := ⟨x, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hx_le⟩
  let y : ResidueField (Valued.integer (PadicAlgCl p)) := residue _ x₀
  have hy : y ≠ 0 := fun hy0 ↦ hx_not_lt <| NNReal.coe_lt_coe.mpr <|
    (Valuation.mem_maximalIdeal_iff (PadicAlgCl p) (NormedField.valuation (K := PadicAlgCl p))).mp
      ((IsLocalRing.residue_eq_zero_iff x₀).mp hy0)
  obtain ⟨m, hm, hy_root⟩ := exists_pow_sub_one_eq_one_residueField f hy
  have hpos : 1 ≤ (p ^ f) ^ m := Nat.one_le_pow _ _ (pow_pos hp.out.pos f)
  have hdiv : ¬ p ∣ ((p ^ f) ^ m - 1) := fun hdvd ↦ by
    have hp_dvd : p ∣ (p ^ f) ^ m := by
      rw [← pow_mul]; exact dvd_pow_self p (mul_ne_zero hf hm)
    exact hp.out.not_dvd_one ((Nat.dvd_sub_iff_right hpos hp_dvd).mp hdvd)
  let ζu : rootsOfUnity ((p ^ f) ^ m - 1) (ResidueField (Valued.integer (PadicAlgCl p))) :=
    ⟨Units.mk0 y hy, by ext; simpa using hy_root⟩
  let ζ : PadicAlgCl p :=
    (((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  have hζ_one : ζ ^ ((p ^ f) ^ m - 1) = 1 := by
    have hmem := ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu).property
    rw [mem_rootsOfUnity] at hmem
    simpa only [ζ, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : (PadicAlgCl p)ˣ ↦ (u : PadicAlgCl p)) hmem
  have hζ_le : ‖ζ‖ ≤ 1 := by
    have hn : (p ^ f) ^ m - 1 ≠ 0 := fun h0 ↦ hdiv (h0 ▸ dvd_zero p)
    have hnorm : ‖ζ‖ ^ ((p ^ f) ^ m - 1) = 1 := by rw [← norm_pow, hζ_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn).mp hnorm).le
  let ζ₀ : Valued.integer (PadicAlgCl p) := ⟨ζ, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hζ_le⟩
  have hres_eq : residue _ ζ₀ = y := by
    have : NeZero ((p ^ f) ^ m - 1) := ⟨fun h0 ↦ hdiv (h0 ▸ dvd_zero p)⟩
    have hval := congrArg (fun u : rootsOfUnity ((p ^ f) ^ m - 1)
      (ResidueField (Valued.integer (PadicAlgCl p))) ↦
        ((u : (ResidueField (Valued.integer (PadicAlgCl p)))ˣ) :
          ResidueField (Valued.integer (PadicAlgCl p))))
      ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).apply_symm_apply ζu)
    exact (Valued.coe_rootsOfUnityResidueEquiv_apply_of_coe_eq
      (IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
        (by rwa [ringChar.eq (ResidueField (Valued.integer (PadicAlgCl p))) p]))
      ((PadicAlgCl.rootsOfUnityResidueEquiv hdiv).symm ζu) (x := ζ₀) rfl).symm.trans hval
  have hmem : x₀ - ζ₀ ∈ maximalIdeal (Valued.integer (PadicAlgCl p)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres_eq, sub_self]
  exact ⟨m, ζ, hm, hζ_one, NNReal.coe_lt_coe.mpr
    ((Valuation.mem_maximalIdeal_iff (PadicAlgCl p)
      (NormedField.valuation (K := PadicAlgCl p))).mp hmem)⟩

/-- If `x, ζ ∈ 𝒪[PadicAlgCl p]` satisfy `‖x - ζ‖ < 1`, then `‖ζ ^ n - x ^ n‖ < 1` for every
`n : ℕ`. -/
theorem norm_pow_sub_pow_lt_one_of_norm_sub_lt_one {x ζ : PadicAlgCl p} (hx : ‖x‖ ≤ 1)
    (hζ : ‖ζ‖ ≤ 1) (hsub : ‖x - ζ‖ < 1) (n : ℕ) : ‖ζ ^ n - x ^ n‖ < 1 := by
  let x₀ : Valued.integer (PadicAlgCl p) := ⟨x, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hx⟩
  let ζ₀ : Valued.integer (PadicAlgCl p) := ⟨ζ, by
    rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]; exact hζ⟩
  have hsub_mem : x₀ - ζ₀ ∈ maximalIdeal (Valued.integer (PadicAlgCl p)) :=
    (Valuation.mem_maximalIdeal_iff (PadicAlgCl p)
      (NormedField.valuation (K := PadicAlgCl p))).mpr (NNReal.coe_lt_coe.mp hsub)
  have hres : residue _ ζ₀ = residue _ x₀ :=
    (sub_eq_zero.mp ((map_sub (residue _) x₀ ζ₀).symm.trans
      ((IsLocalRing.residue_eq_zero_iff _).mpr hsub_mem))).symm
  have hmem : ζ₀ ^ n - x₀ ^ n ∈ maximalIdeal (Valued.integer (PadicAlgCl p)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, map_pow, hres, sub_self]
  exact NNReal.coe_lt_coe.mpr
    ((Valuation.mem_maximalIdeal_iff (PadicAlgCl p)
      (NormedField.valuation (K := PadicAlgCl p))).mp hmem)

/-- An automorphism `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixing all `(p ^ f - 1)`-th roots of unity in
`PadicAlgCl p` fixes `unramifiedExtension ℚ_[p] (PadicAlgCl p) f` pointwise. -/
theorem fixes_unramifiedExtension_of_fixes_roots {f : ℕ} (hf : f ≠ 0)
    {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hζ : ∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ)
    {y : PadicAlgCl p} (hy : y ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f) : g y = y := by
  have hsub : unramifiedExtension ℚ_[p] (PadicAlgCl p) f ≤
      IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one hf, Padic.natCard_residueField,
      IntermediateField.adjoin_le_iff]
    intro ζ hζ'
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih => dsimp only at ih ⊢; rw [zpow_add_one, AlgEquiv.mul_apply, hζ ζ hζ', ih]
    | pred k ih =>
      dsimp only at ih ⊢
      have hg_inv : g⁻¹ ζ = ζ :=
        g.injective ((AlgEquiv.apply_symm_apply g ζ).trans (hζ ζ hζ').symm)
      rw [zpow_sub_one, AlgEquiv.mul_apply, hg_inv, ih]
  exact (IntermediateField.mem_fixedField_iff (Subgroup.zpowers g) _).mp (hsub hy) g
    (Subgroup.mem_zpowers g)

end PadicComplexHelpers

section ResidueChar

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]

/-- The residue field of a finite local-field extension `K / ℚ_[p]` has characteristic `p`. -/
theorem ringChar_residueField_eq_prime : ringChar 𝓀[K] = p := by
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
    rw [natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
  have : Finite 𝓀[K] :=
    Nat.finite_of_card_ne_zero (by rw [hq]; exact pow_ne_zero _ hp.out.ne_zero)
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  obtain ⟨q, _⟩ := CharP.exists 𝓀[K]
  have hq_prime : q.Prime :=
    (CharP.char_is_prime_or_zero 𝓀[K] q).resolve_right (CharP.char_ne_zero_of_finite 𝓀[K] q)
  obtain ⟨n, -, hcard_eq⟩ := FiniteField.card 𝓀[K] q
  rw [Fintype.card_eq_nat_card, hq] at hcard_eq
  rw [ringChar.eq 𝓀[K] q]
  exact (Nat.prime_dvd_prime_iff_eq hq_prime hp.out).mp
    (hq_prime.dvd_of_dvd_pow (hcard_eq ▸ dvd_pow_self q n.ne_zero))

end ResidueChar

section LocalField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Stabilizer of a Breuil–Kisin chart.** For a finite `p`-adic field `K` inside `PadicAlgCl p`,
a uniformizer `π` of `𝒪[K]`, and a chart `c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with
`θ(c.z) = π`, an automorphism `g ∈ Gal(PadicAlgCl p / ℚ_[p])` fixes `c` (that is, fixes
`Λ = W(𝔽_{p^f})` pointwise and fixes `θ(c.z)`) if and only if `g` fixes `K` pointwise. -/
theorem fixes_chart_iff_forall_apply_eq
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K))
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ((∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p (inertiaDegree ℚ_[p] K)),
        WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
            (inertiaDegree ℚ_[p] K)).subtype a) =
        WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
          (inertiaDegree ℚ_[p] K)).subtype a) ∧
      galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z) ↔
      ∀ x : K, g (algebraMap K (PadicAlgCl p) x) = algebraMap K (PadicAlgCl p) x := by
  have hθ_iff :
      galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z ↔
        g (algebraMap K (PadicAlgCl p) (π : K)) = algebraMap K (PadicAlgCl p) (π : K) :=
    ⟨fun hg ↦ UniformSpace.Completion.coe_inj.mp (by
      have h1 : g • ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
          ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) := by
        simpa only [← galoisEquiv_apply_coe] using congrArg Subtype.val hg
      rwa [hθ, UniformSpace.Completion.algEquiv_smul_coe] at h1),
     fun hg ↦ Subtype.ext (by
      rw [galoisEquiv_apply_coe, hθ, UniformSpace.Completion.algEquiv_smul_coe, hg])⟩
  rw [← fixes_roots_iff_fixes_wittFrobeniusFixed c.f_ne_zero g, hθ_iff]
  set f := inertiaDegree ℚ_[p] K
  set ιK : K →ₐ[ℚ_[p]] PadicAlgCl p := IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)
  set K₀ : IntermediateField ℚ_[p] K := unramifiedExtension ℚ_[p] K f
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] K K₀
  let _ := finiteIntermediateFieldTopology ℚ_[p] K K₀
  have : ValuativeExtension ℚ_[p] K₀ := finiteIntermediateField_valuativeExtension ℚ_[p] K K₀
  have : IsNonarchimedeanLocalField K₀ :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] K K₀
  have hK₀_eq : (ιK.comp K₀.val).fieldRange = unramifiedExtension ℚ_[p] (PadicAlgCl p) f := by
    have : IsUnramified ℚ_[p] K₀ := isUnramified_unramifiedExtension_inertiaDegree ℚ_[p] K
    have h1 := AlgHom.fieldRange_eq_unramifiedExtension (K := ℚ_[p]) (F := K₀)
      (Ω := PadicAlgCl p) (ιK.comp K₀.val)
    rwa [IsUnramified.inertiaDegree_eq_finrank (K := ℚ_[p]) (L := K₀),
      finrank_unramifiedExtension_inertiaDegree] at h1
  refine ⟨fun ⟨hζ, hπg⟩ x ↦ ?_, fun hg ↦ ⟨fun ζ hζ ↦ ?_, hg π⟩⟩
  · have htr : IsTotallyRamified K₀ K := isTotallyRamified_unramifiedExtension_inertiaDegree ℚ_[p] K
    let S_int : Subalgebra 𝒪[K₀] 𝒪[K] :=
      { carrier := {y : 𝒪[K] | g (ιK y) = ιK y}
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Subring.coe_mul, map_mul, map_mul, ha, hb]
        one_mem' := by simp only [Set.mem_ofPred_eq, OneMemClass.coe_one, map_one]
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [Subring.coe_add, map_add, map_add, ha, hb]
        zero_mem' := by simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        algebraMap_mem' := fun y ↦
          fixes_unramifiedExtension_of_fixes_roots c.f_ne_zero hζ
            (hK₀_eq ▸ ⟨⟨(y : K₀), y.val.property⟩, rfl⟩) }
    have hS_int : ∀ y : 𝒪[K], g (ιK y) = ιK y := fun y ↦
      (Algebra.adjoin_le_iff (S := S_int).mpr (by rintro _ rfl; exact hπg))
        (htr.adjoin_eq_top_of_irreducible hπ ▸ Algebra.mem_top)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) x
    rw [map_div₀, map_div₀]; exact congrArg₂ (· / ·) (hS_int a) (hS_int b)
  · have hmem : ζ ∈ unramifiedExtension ℚ_[p] (PadicAlgCl p) f := by
      rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one c.f_ne_zero, Padic.natCard_residueField]
      exact IntermediateField.subset_adjoin _ _ hζ
    obtain ⟨y, rfl⟩ := hK₀_eq ▸ hmem; exact hg y

/-- Equivalent subgroup-membership form of `fixes_chart_iff_forall_apply_eq`: `g ∈ G_p` fixes
the chart `c` if and only if `g ∈ (AlgEquiv.restrictScalarsHom ℚ_[p]).range`. -/
theorem fixes_chart_iff_mem_range_restrictScalars
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K))
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ((∀ a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p (inertiaDegree ℚ_[p] K)),
        WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
            (inertiaDegree ℚ_[p] K)).subtype a) =
        WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
          (inertiaDegree ℚ_[p] K)).subtype a) ∧
      galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z) ↔
      g ∈ (AlgEquiv.restrictScalarsHom ℚ_[p] :
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).range := by
  rw [fixes_chart_iff_forall_apply_eq c hπ hθ g]
  exact ⟨fun hg ↦ ⟨AlgEquiv.ofCommutes g.toRingEquiv hg, by ext x; rfl⟩,
    fun ⟨g', hg'⟩ x ↦ hg' ▸ g'.commutes x⟩

/-- **Index identity `e * f = [G_p : G_K]`.** The product of the ramification index and residue
degree of `K / ℚ_[p]` equals the index of `G_K` in `G_p`. -/
theorem ramificationIndex_mul_inertiaDegree_eq_index :
    ramificationIndex ℚ_[p] K * inertiaDegree ℚ_[p] K =
      (AlgEquiv.restrictScalarsHom ℚ_[p] :
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).range.index := by
  rw [ramificationIndex_mul_inertiaDegree]
  set M : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    (IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p)).fieldRange
  have hsub : (AlgEquiv.restrictScalarsHom ℚ_[p] :
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).range =
      M.fixingSubgroup := by
    ext g
    simp only [IntermediateField.mem_fixingSubgroup_iff, M, AlgHom.mem_fieldRange]
    exact ⟨fun ⟨g', hg'⟩ _ ⟨x, hx⟩ ↦ hx ▸ hg' ▸ g'.commutes x,
      fun hg ↦ ⟨AlgEquiv.ofCommutes g.toRingEquiv fun x ↦ hg _ ⟨x, rfl⟩, by ext y; rfl⟩⟩
  rw [hsub, ← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact LinearEquiv.finrank_eq
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ_[p] K (PadicAlgCl p))).toLinearEquiv

/-- **Frobenius element for `p ^ f` in `G_K`.** There exists `g ∈ Gal(PadicAlgCl p / K)` that
is a Frobenius element for `p ^ inertiaDegree ℚ_[p] K` on `𝒪[PadicAlgCl p]`. -/
theorem exists_isFrob_inertiaDegree :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K) g := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  let σ₀ := maximalUnramifiedFrobenius K (PadicAlgCl p)
  let g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p := σ₀.liftNormal (PadicAlgCl p)
  refine ⟨g, ValuationSubring.IsFrob.intro
    (A := PadicAlgCl.integerValuationSubring p) (Γ := PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (by
      rw [ValuationSubring.mem_decompositionGroup_iff]
      ext x; simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]) fun x hx ↦ ?_⟩
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
    rw [natCard_residueField ℚ_[p] K, Padic.natCard_residueField]
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt)
      (by
        rw [norm_neg, norm_pow]
        exact pow_lt_one₀ (norm_nonneg x) hx_lt (pow_ne_zero _ hp.out.ne_zero)))
  · obtain ⟨m, ζ, hm, hζ_one, hsub_lt⟩ := exists_rootOfUnity_norm_sub_lt_one
      (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hx_le hx_lt
    have hdiv : ¬p ∣ (Nat.card 𝓀[K] ^ m - 1) := fun hdvd ↦ hp.out.not_dvd_one <|
      (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ Nat.card_pos) (by
        rw [hq, ← pow_mul]
        exact dvd_pow_self p (mul_ne_zero (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hm))).mp
          hdvd
    have hζ_one' : ζ ^ (Nat.card 𝓀[K] ^ m - 1) = 1 := by rwa [hq]
    have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) :=
      mem_maximalUnramifiedExtension_of_pow_eq_one (K := K)
        (by rwa [ringChar_residueField_eq_prime (p := p) (K := K)]) hζ_one'
    have hζ_pow : (⟨ζ, hζ_mem⟩ : maximalUnramifiedExtension K (PadicAlgCl p)) ^ Nat.card 𝓀[K] ^ m =
        ⟨ζ, hζ_mem⟩ := Subtype.ext <| by
      rw [IntermediateField.coe_pow, ← Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.card_pos),
        pow_succ, hζ_one', one_mul]
    have hgζ : g • ζ = ζ ^ Nat.card 𝓀[K] := by
      have hlift_eq : g ζ = (σ₀ ⟨ζ, hζ_mem⟩ : PadicAlgCl p) :=
        AlgEquiv.liftNormal_commutes σ₀ (PadicAlgCl p) ⟨ζ, hζ_mem⟩
      rw [AlgEquiv.smul_def, hlift_eq]
      exact congrArg Subtype.val (maximalUnramifiedFrobenius_apply_of_pow_natCard_pow_eq_self
        (K := K) (Ω := PadicAlgCl p) hm hζ_pow)
    have hζ_le : ‖ζ‖ ≤ 1 := ((pow_eq_one_iff_of_nonneg (norm_nonneg ζ)
      (n := Nat.card 𝓀[K] ^ m - 1) (fun h0 ↦ hdiv (h0 ▸ dvd_zero p))).mp
        (by rw [← norm_pow, hζ_one', norm_one])).le
    have hgx_sub : ‖g • x - g • ζ‖ < 1 := by
      rw [AlgEquiv.smul_def, AlgEquiv.smul_def, ← map_sub, ← AlgEquiv.smul_def]
      simpa only [IsIsometricSMul.norm_smul] using hsub_lt
    have htri : g • x - x ^ Nat.card 𝓀[K] =
        (g • x - g • ζ) + (ζ ^ Nat.card 𝓀[K] - x ^ Nat.card 𝓀[K]) := by rw [hgζ]; ring
    rw [← hq, htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hgx_sub (norm_pow_sub_pow_lt_one_of_norm_sub_lt_one hx_le hζ_le hsub_lt _))

end LocalField

section Transitivity

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Transitivity on `p ^ n`-th roots of a uniformizer.** For a uniformizer `π` of `𝒪[K]` and any
`n : ℕ`, `Gal(PadicAlgCl p / K)` acts transitively on the `p ^ n`-th roots of `π` in
`PadicAlgCl p`. -/
theorem exists_algEquiv_apply_eq_of_pow_eq_uniformizer {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ)
    {x y : PadicAlgCl p} (hx : x ^ p ^ n = algebraMap K (PadicAlgCl p) (π : K))
    (hy : y ^ p ^ n = algebraMap K (PadicAlgCl p) (π : K)) :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, g x = y := by
  have : Algebra.IsAlgebraic K (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have hirr : Irreducible (X ^ p ^ n - C (π : K) : K[X]) :=
    TauCeti.X_pow_sub_C_irreducible_of_irreducible hπ (pow_ne_zero n hp.out.ne_zero)
  have hmon : (X ^ p ^ n - C (π : K) : K[X]).Monic :=
    Polynomial.monic_X_pow_sub_C (π : K) (pow_ne_zero n hp.out.ne_zero)
  have hmin : minpoly K x = minpoly K y := by
    rw [← minpoly.eq_of_irreducible_of_monic hirr
        (by simp only [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]) hmon,
      ← minpoly.eq_of_irreducible_of_monic hirr
        (by simp only [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]) hmon]
  have hmin_gen :
      minpoly K
          (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) x)).gen =
        minpoly K
          (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) y)).gen := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, IntermediateField.minpoly_gen]
    exact hmin
  let e : K⟮x⟯ ≃ₐ[K] K⟮y⟯ :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) x)).equivOfMinpoly
      (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) y)) hmin_gen
  let g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    AlgEquiv.ofBijective ((K⟮y⟯.val.comp e.toAlgHom).liftNormal (PadicAlgCl p))
      (Algebra.IsAlgebraic.algHom_bijective _)
  refine ⟨g, ?_⟩
  have hcomm := AlgHom.liftNormal_commutes (K⟮y⟯.val.comp e.toAlgHom) (PadicAlgCl p)
    (IntermediateField.AdjoinSimple.gen K x)
  have hegen : e (IntermediateField.AdjoinSimple.gen K x) =
      IntermediateField.AdjoinSimple.gen K y := by
    have hpb := (IntermediateField.adjoin.powerBasis
      (Algebra.IsIntegral.isIntegral (R := K) x)).equivOfMinpoly_gen
        (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) y)) hmin_gen
    simpa only [e, IntermediateField.adjoin.powerBasis_gen] using hpb
  simpa only [g, AlgEquiv.coe_ofBijective, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hegen,
    IntermediateField.coe_val, IntermediateField.AdjoinSimple.coe_gen, Algebra.algebraMap_self,
    RingHom.id_apply, IntermediateField.algebraMap_apply] using hcomm

/-- **Kummer transitivity on `[π♭]`.** For a uniformizer `π` of `𝒪[K]`, a chart `c` with
`θ(c.z) = π`, any `ε ∈ 𝒪_ℂ_[p]♭` with `ε♯ = 1`, and any `l : ℕ`, there exists `g ∈ G_K` such that
`g(c.z) = [ε]^l * c.z`. -/
theorem exists_algEquiv_map_z_eq_teichmuller_pow_mul {f : ℕ}
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) {π : 𝒪[K]} (hπ : Irreducible π)
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]))
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.untilt = 1) (l : ℕ) :
    ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
      WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) c.z =
        WittVector.teichmuller p ε ^ l * c.z := by
  have : CharZero K := ⟨fun a b h ↦ Nat.cast_injective
    ((algebraMap ℚ_[p] K).injective (by simpa only [map_natCast] using h))⟩
  have : Algebra.IsAlgebraic K (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) (L := K) (A := PadicAlgCl p)
  have : Normal K (PadicAlgCl p) := Normal.tower_top_of_normal ℚ_[p] K (PadicAlgCl p)
  have : IsGalois K (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit K (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  have hlift : ∀ (n : ℕ) (y : ℂ_[p]),
      y ^ (p ^ n * 1) = ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) →
      ∃ x : PadicAlgCl p, x ^ (p ^ n * 1) = algebraMap K (PadicAlgCl p) (π : K) ∧
        ((x : PadicAlgCl p) : ℂ_[p]) = y := fun n y hy ↦ by
    obtain ⟨P, hP_mon, hP_root⟩ :=
      (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (algebraMap K (PadicAlgCl p) (π : K))).map
        (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
    have hpow : y ^ p ^ n = ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) := by
      simpa only [mul_one] using hy
    obtain ⟨x, hx⟩ := PadicComplex.mem_range_coe_of_isIntegral (p := p) (x := y)
      ⟨P.comp (X ^ p ^ n), hP_mon.comp (monic_X_pow (p ^ n)) (by simp [hp.out.ne_zero]), by
        rw [eval₂_comp, eval₂_X_pow, hpow]; exact hP_root⟩
    have hpow_coe : ((x ^ (p ^ n * 1) : PadicAlgCl p) : ℂ_[p]) =
        ((x : PadicAlgCl p) : ℂ_[p]) ^ (p ^ n * 1) :=
      map_pow (algebraMap (PadicAlgCl p) ℂ_[p]) x (p ^ n * 1)
    exact ⟨x, UniformSpace.Completion.coe_inj.mp (hpow_coe.trans (hx.symm ▸ hy)), hx⟩
  obtain ⟨g, -, hg⟩ :=
    TauCeti.WittVector.exists_mem_map_teichmuller_eq_pow_mul_of_untilt_eq_one
      isCompact_univ (𝓞_ℂ_[p]).subtype Subtype.val_injective
      (fun a : PadicAlgCl p ↦ (a : ℂ_[p]))
      (fun g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦ (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      (fun g ↦ g)
      (fun g _ a b hab ↦ (UniformSpace.Completion.algEquiv_smul_coe g a).symm.trans
        ((congrArg (g • ·) hab).trans (galoisEquiv_apply_coe g b).symm))
      (by rw [pow_one, ← c.fontaineTheta_z]; exact hθ) hlift
      (fun n {_ _} hx hy ↦
        let ⟨g, hg⟩ := exists_algEquiv_apply_eq_of_pow_eq_uniformizer hπ n
          (by simpa only [mul_one] using hx) (by simpa only [mul_one] using hy.trans hx)
        ⟨g, Set.mem_univ g, hg⟩)
      (fun a y ↦ by
        rw [Set.univ_inter]
        have hset : {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | ((g a : PadicAlgCl p) : ℂ_[p]) = y} =
            {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p | g • ((a : PadicAlgCl p) : ℂ_[p]) = y} := by
          ext g; simp only [Set.mem_ofPred_eq, UniformSpace.Completion.algEquiv_smul_coe]
        exact hset ▸ isClosed_eq (continuous_smul.comp (continuous_id.prodMk continuous_const))
          continuous_const)
      hε l
  exact ⟨g, by simpa only [c.z_def] using hg⟩

end Transitivity

section Unramified

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Unramified Breuil–Kisin Kummer chart.** When `K / ℚ_[p]` is unramified, taking the
uniformizer `π = -p` gives an unramified chart `c : Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K)` with
`c.e = 1`, `c.E = c.z + p`, `θ(c.z) = -p`, stabilized in `G_p` precisely by `G_K`, satisfying
`c.e * inertiaDegree ℚ_[p] K = [G_p : G_K]`, and enjoying Kummer transitivity under `G_K`. -/
theorem exists_unramified_chart_of_isUnramified [IsUnramified ℚ_[p] K] :
    ∃ c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K),
      c.e = 1 ∧ c.E = c.z + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ∧
      fontaineTheta 𝓞_ℂ_[p] p c.z = -(p : 𝓞_ℂ_[p]) ∧
      (∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        ((∀ a : WittVector p
            (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p (inertiaDegree ℚ_[p] K)),
            WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
              (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
                (inertiaDegree ℚ_[p] K)).subtype a) =
            WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p
              (inertiaDegree ℚ_[p] K)).subtype a) ∧
          galoisEquiv g (fontaineTheta 𝓞_ℂ_[p] p c.z) = fontaineTheta 𝓞_ℂ_[p] p c.z) ↔
          ∀ x : K, g (algebraMap K (PadicAlgCl p) x) = algebraMap K (PadicAlgCl p) x) ∧
      c.e * inertiaDegree ℚ_[p] K =
        (AlgEquiv.restrictScalarsHom ℚ_[p] :
          (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →*
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)).range.index ∧
      (∀ {ε : PreTilt 𝓞_ℂ_[p] p}, ε.untilt = 1 → ∀ l : ℕ,
        ∃ g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
          WittVector.map (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) c.z =
            WittVector.teichmuller p ε ^ l * c.z) := by
  have hsurj : Function.Surjective fun x : 𝓞_ℂ_[p] ↦ x ^ p := fun y ↦ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ_[p]) hp.out.pos
    have hx_le : ‖x‖ ≤ 1 := by
      have hnorm : ‖x‖ ^ p ≤ 1 := by
        rw [← norm_pow, hx]
        exact PadicComplexInt.mem_iff_norm_le_one.mp y.property
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hnorm (one_lt_pow₀ hlt hp.out.ne_zero)
    exact ⟨⟨x, PadicComplexInt.mem_iff_norm_le_one.mpr hx_le⟩, Subtype.ext hx⟩
  obtain ⟨u, hu⟩ := PreTilt.untilt_surjective hsurj (-(p : 𝓞_ℂ_[p]))
  have hpow : u.untilt ^ 1 * (1 : (𝓞_ℂ_[p])ˣ) = -(p : 𝓞_ℂ_[p]) := by
    simpa only [pow_one, Units.val_one, mul_one] using hu
  have hcomplete : IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 1) (by
      rw [pow_one, hu]; exact dvd_neg.mpr dvd_rfl)
  let c := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg
    (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' hpow 1 (by simp)
  have hθ_int : fontaineTheta 𝓞_ℂ_[p] p c.z = -(p : 𝓞_ℂ_[p]) := by
    rw [c.fontaineTheta_z, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_uniformizer]
    exact hu
  have hπ : Irreducible (-(p : 𝒪[K])) := by
    have hpK : Irreducible (p : 𝒪[K]) := by
      simpa only [map_natCast] using
        IsUnramified.irreducible_algebraMap (K := ℚ_[p]) (L := K) (Padic.irreducible_natCast_self p)
    exact Associated.irreducible ⟨-1, by simp⟩ hpK
  have hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
      ((algebraMap K (PadicAlgCl p) ((-(p : 𝒪[K]) : 𝒪[K]) : K) : PadicAlgCl p) : ℂ_[p]) := by
    rw [hθ_int]
    simp only [NegMemClass.coe_neg, Subring.coe_natCast, map_neg, map_natCast,
      UniformSpace.Completion.coe_neg]
    exact congrArg (-·) (map_natCast (algebraMap (PadicAlgCl p) ℂ_[p]) p).symm
  have he : c.e = 1 := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_e _ _ _ _
  refine ⟨c, he, by simp [c, TauCeti.Perfectoid.Chart.E_def], hθ_int,
    fun g ↦ fixes_chart_iff_forall_apply_eq c hπ hθ g, ?_,
    fun hε l ↦ exists_algEquiv_map_z_eq_teichmuller_pow_mul c hπ hθ hε l⟩
  rw [he, ← IsUnramified.ramificationIndex_eq_one (K := ℚ_[p]) (L := K)]
  exact ramificationIndex_mul_inertiaDegree_eq_index

end Unramified

end TauCeti.PadicComplexInt
