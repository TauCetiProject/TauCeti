/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.RepresentationTheory.Invariants.Generalized

import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.FrobeniusResidue
import TauCeti.NumberTheory.Padics.Complex.PreTilt.Basic
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic

/-!
# Generalized invariants of the p-adic complex numbers

Let K be a finite extension of ℚ_p. For cyclotomic descent one takes ordinary invariants
under the kernel of the cyclotomic character before taking generalized invariants under
the quotient. This gives exactly K. The same holds for a further quotient, in particular
for the cyclotomic ℤ_p-extension. In nonzero Tate twists even the generalized invariants
for the full Galois group vanish.

The kernel-fixed condition matters in weight zero. The condition on products of Galois
differences alone admits an unramified additive period outside K. We construct one by
applying Fontaine's theta to a solution of the Artin–Schreier–Witt equation φ(w) − w = 1.
The difference under an inverse Frobenius lift detects this period.

## References

* J.-M. Fontaine, *Presque C_p-représentations* (2003), §2.5, pp. 308–309.
* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II:
  The C_st-conjecture* (2025), Proposition 2.7 and footnote 3. The product condition
  in the footnote on its own gives the larger space studied here.
-/

public section

open UniformSpace.Completion Representation
open TauCeti (padicAlgClContinuousCyclotomicCharacter padicComplexTateTwistContinuousRep)

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

local notation "G₀" => PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
local notation "Gₖ" => PadicAlgCl p ≃ₐ[K] PadicAlgCl p
local notation "H₀" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]))
local notation "Hₖ" =>
  MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (padicAlgClContinuousCyclotomicCharacter p K))
local notation "ρₖ" => ofDistribMulAction ℚ_[p] (Gₖ) ℂ_[p]

/-- If a Galois element translates the orbit of z by a constant fixed by the cyclotomic kernel, it
translates the sum over the orbit of z by the orbit size times that constant. -/
private theorem smul_sum_cyclotomic_orbit {z c : ℂ_[p]}
    (hfin : (MulAction.orbit H₀ z).Finite) (g : G₀)
    (hg : g • z - c ∈ MulAction.orbit H₀ z)
    (hc : ∀ h : H₀, (h.val : G₀) • c = c) :
    g • ∑ x ∈ hfin.toFinset, x =
      (∑ x ∈ hfin.toFinset, x) + hfin.toFinset.card • c := by
  let f (x : ℂ_[p]) := g • x - c
  have hm : Set.MapsTo f (MulAction.orbit H₀ z) (MulAction.orbit H₀ z) := by
    intro x hx
    obtain ⟨t, ht⟩ : g • x ∈ MulAction.orbit H₀ (g • z) := by
      rw [← MulAction.smul_orbit_eq_orbit_smul H₀ z g]
      exact Set.smul_mem_smul_set hx
    have hm := MulAction.mem_orbit_of_mem_orbit (α := ℂ_[p]) t hg
    dsimp only at ht
    rw [Subgroup.smul_def t (g • z)] at ht
    simpa only [Subgroup.smul_def, algEquiv_smul_sub, ht, hc, f] using hm
  have hi : Function.Injective f := by
    intro x y h
    have h' : g • x = g • y := sub_left_injective h
    simpa using congrArg (fun a : ℂ_[p] ↦ g⁻¹ • a) h'
  have hb := (hfin.injOn_iff_bijOn_of_mapsTo hm).mp hi.injOn
  have hs : ∑ x ∈ hfin.toFinset, f x = ∑ x ∈ hfin.toFinset, x := by
    rw [← Set.Finite.coe_toFinset hfin] at hb
    exact Finset.sum_nbij f (fun _ hx ↦ hb.mapsTo hx) hb.injOn hb.surjOn (fun _ _ ↦ rfl)
  rw [algEquiv_smul_sum, ← sub_eq_iff_eq_add]
  simpa only [f, Finset.sum_sub_distrib, Finset.sum_const] using hs

variable [FiniteDimensional ℚ_[p] K]

/-- Let K be a finite extension of ℚ_p. If z in ℂ_p is fixed by the kernel of the
cyclotomic character of G_K, then σ • z − z ≠ 1 for every σ in G_K. -/
theorem smul_sub_ne_one_of_forall_smul_eq
    (σ : Gₖ) {z : ℂ_[p]} (hz : ∀ τ ∈ Hₖ, τ • z = z) :
    σ • z - z ≠ 1 := by
  -- Average the finite orbit to apply Tate's normalized trace bound over ℚ_p.
  have hfin : (MulAction.orbit H₀ z).Finite := by
    apply (MulAction.finite_orbit_iff_finiteIndex_stabilizer (G := H₀) z).mpr
    apply Subgroup.finiteIndex_of_le (H := K.fixingSubgroup.subgroupOf H₀)
    intro τ hτ
    let t := K.fixingSubgroupEquiv ⟨τ.val, hτ⟩
    have ht : t.restrictScalars ℚ_[p] = τ.val := K.restrictScalars_fixingSubgroupEquiv _
    have ht' : t ∈ Hₖ := by
      have he := congrArg AlgEquiv.toRingEquiv ht
      rw [AlgEquiv.toRingEquiv_restrictScalars] at he
      have hq := MonoidHom.mem_ker.mp τ.property
      rw [MonoidHom.mem_ker]
      simpa [he] using hq
    have h := hz t ht'
    rw [← algEquiv_restrictScalars_smul (R := ℚ_[p]), ht] at h
    exact h
  intro h
  let s := hfin.toFinset
  have hn : (s.card : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨z, hfin.mem_toFinset.mpr (MulAction.mem_orbit_self (M := H₀) z)⟩)
  let a := (∑ x ∈ s, x) * (s.card : ℂ_[p])⁻¹
  have hcard (g : G₀) : g • (s.card : ℂ_[p]) = (s.card : ℂ_[p]) := by
    rw [algEquiv_smul_eq_toRingHom, map_natCast]
  have ha (g : G₀) (hg : cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv = 1) :
      g • a = a := by
    have hg' : g ∈ H₀ := by simpa using hg
    have hz' : g • z - 0 ∈ MulAction.orbit H₀ z := by
      rw [sub_zero]
      exact MulAction.mem_orbit z (⟨g, hg'⟩ : H₀)
    dsimp only [a, s]
    rw [algEquiv_smul_mul, algEquiv_smul_inv, hcard,
      smul_sum_cyclotomic_orbit hfin g hz' (fun _ ↦ algEquiv_smul_zero _), smul_zero, add_zero]
  apply smul_sub_ne_one_of_forall_smul_eq_ratPadic (σ.restrictScalars ℚ_[p]) ha
  rw [← algEquiv_restrictScalars_smul (R := ℚ_[p])] at h
  have hm : σ.restrictScalars ℚ_[p] • z - 1 ∈ MulAction.orbit H₀ z := by
    rw [sub_eq_iff_eq_add.mp h, add_sub_cancel_left]
    exact MulAction.mem_orbit_self (M := H₀) z
  dsimp only [a, s]
  rw [algEquiv_smul_mul, algEquiv_smul_inv, hcard,
    smul_sum_cyclotomic_orbit hfin _ hm (fun _ ↦ algEquiv_smul_one _),
    nsmul_eq_mul, mul_one, add_mul, add_sub_cancel_left, mul_inv_cancel₀ hn]

/-- For any cyclotomic quotient of the Galois group, the generalized invariants on
the kernel-fixed vectors of ℂ_p are precisely K. This includes the quotient by the
full cyclotomic kernel as well as its torsion-free quotient. -/
theorem mem_genInvariants_quotientToInvariants_iff_mem_range
    (N : Subgroup (Gₖ)) [N.Normal] (hN : Hₖ ≤ N)
    {x : invariants ((ρₖ).comp N.subtype)} :
    x ∈ ((ρₖ).quotientToInvariants N).genInvariants ↔
      (x : ℂ_[p]) ∈ Set.range fun a : K ↦ ((a : PadicAlgCl p) : ℂ_[p]) := by
  have hfixed (v : invariants ((ρₖ).comp N.subtype)) :
      v ∈ ((ρₖ).quotientToInvariants N).invariants ↔ ∀ g : Gₖ, g • v.val = v.val := by
    rw [mem_invariants, QuotientGroup.forall_mk]
    simp only [Subtype.ext_iff, coe_quotientToInvariants_mk_apply, ofDistribMulAction_apply_apply]
  have heq : ((ρₖ).quotientToInvariants N).genInvariants =
      ((ρₖ).quotientToInvariants N).invariants := by
    apply (genInvariants_eq_invariants_iff _).mpr
    intro v hv
    refine (hfixed v).mpr fun g ↦ ?_
    let y := ((ρₖ).quotientToInvariants N) (g : (Gₖ) ⧸ N) v - v
    have hy : y.val = g • v.val - v.val := by
      simp only [y, Submodule.coe_sub, coe_quotientToInvariants_mk_apply,
        ofDistribMulAction_apply_apply]
    have hfix := (hfixed y).mp (hv g)
    by_contra hne
    have hny : y.val ≠ 0 := by rw [hy]; exact sub_ne_zero.mpr hne
    apply smul_sub_ne_one_of_forall_smul_eq g (z := v.val * y.val⁻¹)
    · intro τ hτ
      have ht : τ • v.val = v.val := by
        simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, ofDistribMulAction_apply_apply]
          using (mem_invariants _ _).mp v.property ⟨τ, hN hτ⟩
      rw [algEquiv_smul_mul, ht, algEquiv_smul_inv, hfix]
    · rw [algEquiv_smul_mul, algEquiv_smul_inv, hfix, ← sub_mul, ← hy, mul_inv_cancel₀ hny]
  rw [heq, hfixed, ← fixedPoints_algEquiv_eq_range, MulAction.mem_fixedPoints]

/-- In every nonzero Tate twist even the full generalized invariant submodule vanishes. -/
@[simp]
theorem genInvariants_padicComplexTateTwistContinuousRep_eq_bot {i : ℤ} (hi : i ≠ 0) :
    (padicComplexTateTwistContinuousRep p K i).toRepresentation.genInvariants = ⊥ := by
  rw [genInvariants_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  apply eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := K) hi
  intro σ
  simpa only [TauCeti.ContinuousRep.coe_toRepresentation,
    TauCeti.padicComplexTateTwistContinuousRep_apply, Algebra.smul_def] using
    (mem_invariants _ _ |>.mp hx σ)

section Unramified

open TauCeti.PadicComplexInt
open TauCeti.WittVector (padicConstants map_padicConstants padicConstants_injective)
open WittVector (frobenius fontaineTheta)

local notation "A" => PreTilt 𝓞_ℂ_[p] p
local notation "𝕎" => WittVector p (A)

/-- The Galois differences of an integral solution of φ(w) − w = 1 are p-adic constants. -/
private theorem exists_padicConstants_eq_galois_sub {w : 𝕎} (hw : frobenius w = w + 1)
    (g : G₀) : ∃ a, padicConstants p (A) a =
      WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom) w - w := by
  apply TauCeti.WittVector.frobenius_eq_self_iff.mp
  rw [map_sub, ← WittVector.map_frobenius, hw, map_add, map_one, add_sub_add_right_eq_sub]

/-- If φ(w) = w + 1 and g⁻¹ lifts the p^n-power Frobenius, then g translates w by −n. -/
private theorem galois_sub_eq_neg_natCast {w : 𝕎} (hw : frobenius w = w + 1)
    {n : ℕ} {g : G₀}
    (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (G₀) (p ^ n) g⁻¹) :
    WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom) w - w = -(n : 𝕎) := by
  let u := WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom) w
  have hu : frobenius u = u + 1 := by
    dsimp only [u]
    rw [← WittVector.map_frobenius, hw, map_add, map_one]
  have hi (m : ℕ) : (frobenius (p := p))^[m] u = u + m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_add, hu, map_natCast, Nat.cast_succ]
      ac_rfl
  -- Residue specialization detects the difference because it is a p-adic constant.
  have hr := map_residue_iterate_frobenius_galoisEquiv hg w
  rw [← RingEquiv.toRingHom_eq_coe] at hr
  rw [hi n, map_add, map_natCast] at hr
  obtain ⟨a, ha⟩ := exists_padicConstants_eq_galois_sub hw g
  have he : a = -(n : ℤ_[p]) := by
    apply padicConstants_injective (p := p) (k := IsLocalRing.ResidueField 𝓞_ℂ_[p])
    rw [← map_padicConstants (PreTilt.residue 𝓞_ℂ_[p] p), ha, map_sub, map_neg, map_natCast]
    linear_combination hr
  rw [← ha, he, map_neg, map_natCast]

/-- There is an additive period in ℂ_p with all second differences zero and a nonzero
first difference over K. -/
theorem exists_forall_smul_smul_sub_eq_and_exists_smul_ne :
    ∃ x : ℂ_[p], (∀ g h : Gₖ, h • (g • x - x) = g • x - x) ∧
      ∃ g : Gₖ, g • x ≠ x := by
  obtain ⟨w, hw⟩ := WittVector.surjective_frobenius_sub_mul (1 : 𝕎) 1
  have hw' : frobenius w = w + 1 := eq_add_of_sub_eq' (by simpa only [one_mul] using hw)
  let θ := 𝓞_ℂ_[p].subtype.comp (fontaineTheta 𝓞_ℂ_[p] p)
  have hθ (g : G₀) (v : 𝕎) :
      g • θ v = θ (WittVector.map (PreTilt.map p (galoisEquiv g).toRingHom) v) := by
    rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.theta_natural]
    exact (galoisEquiv_apply_coe g _).symm
  refine ⟨θ w, ?_, ?_⟩
  · intro g h
    rw [← algEquiv_restrictScalars_smul (R := ℚ_[p]) g,
      ← algEquiv_restrictScalars_smul (R := ℚ_[p]) h, hθ, ← map_sub]
    obtain ⟨a, ha⟩ := exists_padicConstants_eq_galois_sub hw' (g.restrictScalars ℚ_[p])
    rw [← ha, hθ, map_padicConstants]
  · obtain ⟨n, φ, hn, hφ, hf, -⟩ := K.exists_isFrob_and_fixingSubgroup_subset_closure
    let g := K.fixingSubgroupEquiv ⟨φ⁻¹, K.fixingSubgroup.inv_mem hφ⟩
    have hg : g.restrictScalars ℚ_[p] = φ⁻¹ := K.restrictScalars_fixingSubgroupEquiv _
    have hdiff := galois_sub_eq_neg_natCast hw' (g := φ⁻¹) (n := n) (by
      rw [inv_inv, ← PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring]
      exact hf)
    refine ⟨g, sub_ne_zero.mp ?_⟩
    rw [← algEquiv_restrictScalars_smul (R := ℚ_[p]), hg, hθ, ← map_sub, hdiff,
      map_neg, map_natCast]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)

/-- The second simultaneous kernel on ℂ_p strictly contains the ordinary Galois
invariants for every finite extension K of ℚ_p. -/
theorem invariants_lt_genInvariantsFiltration_two :
    (ρₖ).invariants < (ρₖ).genInvariantsFiltration 2 := by
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · rw [← genInvariantsFiltration_one]
    exact (ρₖ).monotone_genInvariantsFiltration (by decide)
  · obtain ⟨x, hx, g, hg⟩ := exists_forall_smul_smul_sub_eq_and_exists_smul_ne (K := K)
    intro h
    have hx₂ : x ∈ (ρₖ).genInvariantsFiltration (1 + 1) := by
      rw [mem_genInvariantsFiltration_succ_iff, genInvariantsFiltration_one]
      simpa only [mem_invariants, ofDistribMulAction_apply_apply] using hx
    apply hg
    simpa only [ofDistribMulAction_apply_apply] using (mem_invariants _ _).mp (h hx₂) g

end Unramified

end PadicComplex
