/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Inertia
public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.NumberTheory.Padics.CupOrthogonality.TameType
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PreTilt.TransitiveAction
import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# Tame Kummer charts

A *tame chart* of a group `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` is a Kummer chart
(`TauCeti.PadicComplexInt.KummerChart`) with coordinate `z` and ramification index `e` prime to
`p`, whose subgroup `Γ′` is normal, together with an element `ϖ` of `PadicAlgCl p` with
`ϖ ^ e = p` and `θ(z) = ϖ`, and an element `s` of `Γ` mapping into inertia with `s(z) = [ξ] z`
for a constant `ξ ∈ Λ = W(𝔽_{p^f})` that is a primitive `e`-th root of unity modulo `p`.

## Main definitions and results

* `TauCeti.PadicComplexInt.exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq`: the
  automorphisms over `ℚ_p^{ur}` act transitively on the elements `u` of the tilt with
  `u♯ ^ e = p`.
* `TauCeti.PadicComplexInt.tameSubgroup`: the open normal subgroup of `Gal(PadicAlgCl p / ℚ_[p])`
  fixing the `(p ^ f - 1)`-th roots of unity and `ϖ`; its index is prime to `p` when `f` is
  (`TauCeti.PadicComplexInt.index_tameSubgroup_coprime`).
* `TauCeti.PadicComplexInt.TameChart`: tame charts.
* `TauCeti.PadicComplexInt.TameChart.apply_varpi`: `Γ′` fixes `ϖ`.
* `TauCeti.PadicComplexInt.TameChart.map_tameGen_pow_z`: `s ^ k (z) = [ξ] ^ k z`.
* `TauCeti.PadicComplexInt.TameChart.differentBound_le_one`: the different bound is at most `1`.
* `TauCeti.PadicComplexInt.exists_mem_inertiaGroup_preTiltMap_eq`: inertia is transitive on the
  elements `u` of the tilt with `u♯ ^ e = p`.
* `TauCeti.PadicComplexInt.TameChart.exists_eq`: if `j` is surjective, `f` is prime to `p` and `e`
  divides `p ^ f - 1`, there is a tame chart with residue degree `f` and ramification index `e`.
  `TauCeti.PadicComplexInt.TameChart.exists_e_eq_lcm` takes
  `e = TauCeti.Padics.CupOrthogonality.lcmPowSubOne p r` for `r < p`.

## Provenance

Adapted from `New.Lift.TameChart`, `New.Lift.exists_normal_fixer_index_coprime` and
`New.Lift.exists_tameChart` (`src/New/Congruences/Lifting/TameCharts.lean`) of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC. There a tame
chart is a class over a group with a map to `G_p`, the tame generator is a Weil pair of degree `0`
and the fixing of `Λ` by its powers is a field; here `j` and `ε` are parameters as in
`TauCeti.PadicComplexInt.KummerChart`, the generator lies in the inertia group, and the action of
its powers on `Λ` and `z` is proved (`TauCeti.PadicComplexInt.TameChart.map_tameGen_pow_z`).
-/

public section

open Topology _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `x ^ e = p` in `𝓞_ℂ_[p]`, then `e ≠ 0`. -/
theorem exponent_ne_zero_of_pow_eq_prime {x : 𝓞_ℂ_[p]} {e : ℕ} (hx : x ^ e = (p : 𝓞_ℂ_[p])) :
    e ≠ 0 := by
  rintro rfl
  rw [pow_zero] at hx
  exact (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p])) (by rw [← hx]; exact isUnit_one)

/-- Let `u` and `v` be elements of the tilt of `𝓞_ℂ_[p]` whose untilts have the same `e`-th
power `p`. Then some automorphism of `PadicAlgCl p` over the maximal unramified
extension of `ℚ_[p]` maps `u` to `v`. -/
theorem exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq {e : ℕ}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p]))
    (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ g : PadicAlgCl p ≃ₐ[maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)] PadicAlgCl p,
      PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  have he := exponent_ne_zero_of_pow_eq_prime hu
  set E := maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)
  have : IsGalois E (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[E] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit E (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  obtain ⟨g, -, hg⟩ :=
    isCompact_univ.exists_mem_preTilt_map_eq_of_transitive
      (π := (p : PadicAlgCl p)) (e := e)
      (Function.Embedding.subtype (· ∈ 𝓞_ℂ_[p])) (fun a : PadicAlgCl p ↦ (a : ℂ_[p]))
      (fun g : PadicAlgCl p ≃ₐ[E] PadicAlgCl p ↦ (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      (fun g ↦ g)
      (fun g _ a b hab ↦ by
        simp only [Function.Embedding.subtype_apply] at hab ⊢
        rw [← UniformSpace.Completion.algEquiv_smul_coe, hab, RingHom.coe_coe,
          galoisEquiv_apply_coe])
      (fun n y hy ↦ by
        rw [Function.Embedding.subtype_apply]
        apply PadicComplex.exists_coe_eq_of_pow_eq_coe
          (mul_ne_zero (pow_ne_zero n hp.out.ne_zero) he)
        rw [← SubmonoidClass.coe_pow, hy, hu]
        simp)
      (fun n {a b} ha hb ↦ by
        obtain ⟨g, hg⟩ := PadicAlgCl.exists_algEquiv_maximalUnramifiedExtension_apply_eq
          (isUniformizer_padicPrimeUnit p) (by rw [ha]; simp) (by rw [hb]; simp)
        refine ⟨?_, ⟨g, Set.mem_univ g⟩, congrArg (fun x : PadicAlgCl p ↦ (x : ℂ_[p])) hg⟩
        simp only [← UniformSpace.Completion.algEquiv_smul_coe]
        exact isClosed_eq (continuous_smul.comp (continuous_subtypeVal.prodMk continuous_const))
          continuous_const)
      hv
  exact ⟨g, hg⟩

/-- A *tame chart* of `Γ` with `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, relative to `ε`: a Kummer
chart with coordinate `z` and ramification index `e` prime to `p` and with normal subgroup `Γ′`,
an element `ϖ` with `ϖ ^ e = p` and `θ(z) = ϖ`, and a tame generator `s ∈ Γ` with image in inertia
such that `s(z) = [ξ] z` for a constant `ξ ∈ Λ = W(𝔽_{p^f})` whose reduction is a primitive
`e`-th root of unity. -/
structure TameChart {Γ : Type*} [Group Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (ε : PreTilt 𝓞_ℂ_[p] p) extends KummerChart j ε where
  /-- The constant `ξ ∈ Λ` by which the tame generator multiplies `z`. -/
  tameMultiplier : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)
  /-- Modulo `p`, `ξ` is a primitive `e`-th root of unity. -/
  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) chart.e
  /-- The tame generator `s`. -/
  tameGen : Γ
  /-- The image of `s` lies in inertia. -/
  tameGen_mem_inertiaGroup : j tameGen ∈
    (PadicAlgCl.integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
  /-- `s(z) = [ξ] z`. -/
  map_tameGen_z : WittVector.map (PreTilt.map p (galoisEquiv (j tameGen) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
      chart.z = WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype
        tameMultiplier * chart.z
  /-- The element `ϖ = θ(z)` of `PadicAlgCl p`. -/
  ϖ : PadicAlgCl p
  /-- `θ(z) = ϖ` in `ℂ_[p]`. -/
  coe_fontaineTheta_z : ((fontaineTheta 𝓞_ℂ_[p] p chart.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p])
  /-- `ϖ ^ e = p`. -/
  ϖ_pow : ϖ ^ chart.e = p
  /-- The ramification index `e` is prime to `p`. -/
  not_dvd_e : ¬p ∣ chart.e
  /-- The subgroup `Γ′` is normal. -/
  normal : subgroup.Normal

/-- `p` does not divide `p ^ f - 1` for `f ≠ 0`. -/
theorem not_dvd_prime_pow_sub_one {f : ℕ} (hf : f ≠ 0) : ¬p ∣ p ^ f - 1 := by
  intro h
  have h1 : p ∣ p ^ f - (p ^ f - 1) := Nat.dvd_sub (dvd_pow_self p hf) h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos)] at h1
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp h1)

namespace TameChart

variable {Γ : Type*} [Group Γ] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ε : PreTilt 𝓞_ℂ_[p] p} (d : TameChart j ε)

/-- Every element of `Γ′` fixes `ϖ`. -/
theorem apply_varpi {g : Γ} (hg : g ∈ d.subgroup) : j g d.ϖ = d.ϖ :=
  (galoisEquiv_eq_self_iff_apply_eq_of_coe_eq d.coe_fontaineTheta_z (j g)).mp
    ((fixesConstAndThetaZ_iff _ _).mp (d.fixes g hg)).2

/-- An element of inertia fixes the constants `Λ = W(𝔽_{p^f})`, `f ≠ 0`, pointwise. -/
theorem map_map_subtype_eq_of_mem_inertiaGroup {f : ℕ} (hf : f ≠ 0)
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (a : WittVector p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)) :
    WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f).subtype a :=
  (fixes_roots_iff_map_map_subtype_eq hf σ).mp
    (fun _ hζ ↦
      PadicAlgCl.apply_eq_self_of_mem_inertiaGroup hσ (not_dvd_prime_pow_sub_one hf) hζ) a

/-- The action on `W(𝓞_ℂ_[p]♭)` of a product is the composite of the actions. -/
theorem map_galoisEquiv_mul (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.map p (galoisEquiv (σ * τ) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) x =
      WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.map (PreTilt.map p (galoisEquiv τ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) x) := by
  refine WittVector.ext fun n ↦ ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← RingHom.comp_apply,
    ← PreTilt.map_comp]
  congr 2
  exact galoisEquiv_mul_toRingHom σ τ

/-- `s ^ k (z) = [ξ] ^ k z`. -/
theorem map_tameGen_pow_z (k : ℕ) :
    WittVector.map (PreTilt.map p (galoisEquiv (j (d.tameGen ^ k)) : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        d.chart.z =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p d.f).subtype
        (d.tameMultiplier ^ k) * d.chart.z := by
  induction k with
  | zero =>
    ext n
    simp
  | succ k ih =>
    rw [pow_succ', map_mul, map_galoisEquiv_mul, ih, map_mul,
      map_map_subtype_eq_of_mem_inertiaGroup d.chart.f_ne_zero d.tameGen_mem_inertiaGroup,
      d.map_tameGen_z, ← mul_assoc, ← map_mul, ← pow_succ]

/-- A tame chart has `differentBound ≤ 1`, since `p` does not divide its ramification index. -/
theorem differentBound_le_one : d.differentBound ≤ 1 := by
  rw [KummerChart.differentBound_def]
  split_ifs <;> simp [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd d.not_dvd_e]

end TameChart

section Existence

/-- The subgroup of `Gal(PadicAlgCl p / ℚ_[p])` fixing the `(p ^ f - 1)`-th roots of unity and
`ϖ`. -/
noncomputable def tameSubgroup (f : ℕ) (ϖ : PadicAlgCl p) :
    Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
  fixingSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ({ζ | ζ ^ (p ^ f - 1) = 1} ∪ {ϖ})

/-- An automorphism lies in `tameSubgroup f ϖ` exactly when it fixes the `(p ^ f - 1)`-th roots of
unity and `ϖ`. -/
theorem mem_tameSubgroup {f : ℕ} {ϖ : PadicAlgCl p}
    {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} :
    σ ∈ tameSubgroup f ϖ ↔ (∀ ζ : PadicAlgCl p, ζ ^ (p ^ f - 1) = 1 → σ ζ = ζ) ∧ σ ϖ = ϖ := by
  rw [and_comm]
  simp [tameSubgroup, mem_fixingSubgroup_iff, AlgEquiv.smul_def, or_imp, forall_and]

/-- The subgroup `tameSubgroup f ϖ` is open, for `f ≠ 0`. -/
theorem isOpen_tameSubgroup {f : ℕ} (hf : f ≠ 0) (ϖ : PadicAlgCl p) :
    IsOpen (tameSubgroup f ϖ : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) := by
  classical
  have hN : 0 < p ^ f - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hf hp.out.one_lt)
  let S : Set (PadicAlgCl p) :=
    ((Polynomial.nthRoots (p ^ f - 1) (1 : PadicAlgCl p)).toFinset : Set (PadicAlgCl p)) ∪ {ϖ}
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_)
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ_[p] S))
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  refine mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ hσ ζ (IntermediateField.subset_adjoin _ _ (Or.inl ?_)),
    hσ ϖ (IntermediateField.subset_adjoin _ _ (Or.inr rfl))⟩
  simp [Polynomial.mem_nthRoots hN, hζ]

/-- An element `ϖ` of `PadicAlgCl p` with `ϖ ^ e = p` is nonzero. -/
theorem ne_zero_of_pow_eq_prime {ϖ : PadicAlgCl p} {e : ℕ} (hϖ : ϖ ^ e = p) : ϖ ≠ 0 := by
  rintro rfl
  rcases eq_or_ne e 0 with rfl | he
  · rw [pow_zero] at hϖ
    exact hp.out.one_lt.ne (by exact_mod_cast hϖ)
  · rw [zero_pow he] at hϖ
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hϖ.symm

/-- If `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`, the subgroup `tameSubgroup f ϖ` is normal. -/
theorem tameSubgroup_normal {f e : ℕ} (he : e ∣ p ^ f - 1) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : (tameSubgroup f ϖ).Normal := by
  -- An element of the subgroup fixes every `e`-th root `x` of `p`, as `x / ϖ` is a root of unity.
  have hroot {n : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p} (hn : n ∈ tameSubgroup f ϖ)
      {x : PadicAlgCl p} (hx : x ^ e = p) : n x = x := by
    rw [mem_tameSubgroup] at hn
    have hq : (x / ϖ) ^ (p ^ f - 1) = 1 := by
      obtain ⟨c, hc⟩ := he
      rw [hc, pow_mul, div_pow, hx, hϖ, div_self (by simp [hp.out.ne_zero]), one_pow]
    have h1 := hn.1 _ hq
    rw [map_div₀, hn.2] at h1
    exact (div_left_inj₀ (ne_zero_of_pow_eq_prime hϖ)).mp h1
  refine ⟨fun n hn g ↦ mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ ?_, ?_⟩⟩
  · have h1 : (g⁻¹ ζ) ^ (p ^ f - 1) = 1 := by rw [← map_pow, hζ, map_one]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_tameSubgroup.mp hn).1 _ h1,
      AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  · have h1 : (g⁻¹ ϖ) ^ e = p := by rw [← map_pow, hϖ, map_natCast]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hroot hn h1, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]

/-- For every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])`, `σ ^ f` fixes the `(p ^ f - 1)`-th roots of
unity. -/
theorem pow_apply_eq_self_of_pow_prime_pow_sub_one_eq_one {f : ℕ}
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f - 1) = 1) :
    (σ ^ f) ζ = ζ := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [pow_zero, AlgEquiv.one_apply]
  -- `σ` raises the roots to a power `p ^ i`, and `ζ ^ p ^ f = ζ`.
  obtain ⟨i, -, hi⟩ := PadicAlgCl.exists_lt_forall_apply_eq_pow_prime_pow_of_pow_eq_one hf σ
  have hζp : ζ ^ p ^ f = ζ := by
    calc ζ ^ p ^ f = ζ ^ (p ^ f - 1 + 1) := by
          rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
      _ = ζ := by rw [pow_succ, hζ, one_mul]
  have hit (k : ℕ) : (σ ^ k) ζ = ζ ^ (p ^ i) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hi ζ hζ, map_pow, ih, ← pow_mul, pow_succ]
  have hq (k : ℕ) : ζ ^ (p ^ f) ^ k = ζ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, hζp]
  rw [hit, ← pow_mul, mul_comm, pow_mul, hq]

/-- Let `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`. Then `σ ^ (f * (p ^ f - 1))` lies in
`tameSubgroup f ϖ` for every `σ ∈ Gal(PadicAlgCl p / ℚ_[p])`. -/
theorem pow_mem_tameSubgroup {f e : ℕ} (he : e ∣ p ^ f - 1) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    σ ^ (f * (p ^ f - 1)) ∈ tameSubgroup f ϖ := by
  rw [pow_mul]
  set h := σ ^ f
  have hfix {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f - 1) = 1) : h ζ = ζ :=
    pow_apply_eq_self_of_pow_prime_pow_sub_one_eq_one σ hζ
  -- `h` multiplies `ϖ` by the root of unity `h ϖ / ϖ`, which it fixes.
  have hq : (h ϖ / ϖ) ^ (p ^ f - 1) = 1 := by
    obtain ⟨c, hc⟩ := he
    rw [hc, pow_mul, div_pow, ← map_pow, hϖ, map_natCast, div_self (by simp [hp.out.ne_zero]),
      one_pow]
  have hit (k : ℕ) : (h ^ k) ϖ = (h ϖ / ϖ) ^ k * ϖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hfix hq, pow_succ, mul_assoc,
        div_mul_cancel₀ _ (ne_zero_of_pow_eq_prime hϖ)]
  refine mem_tameSubgroup.mpr ⟨fun ζ hζ ↦ ?_, by rw [hit, hq, one_mul]⟩
  have hk (k : ℕ) : (h ^ k) ζ = ζ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hfix hζ, ih]
  exact hk _

/-- Let `f` be prime to `p` and `ϖ ^ e = p` for a divisor `e` of `p ^ f - 1`. Then the index of
`tameSubgroup f ϖ` is prime to `p`. -/
theorem index_tameSubgroup_coprime {f e : ℕ} (hpf : ¬p ∣ f) (he : e ∣ p ^ f - 1)
    {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) : (tameSubgroup f ϖ).index.Coprime p := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hpf (dvd_zero p)
  have : IsGalois ℚ_[p] (PadicAlgCl p) := IsGalois.mk
  have : CompactSpace (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    (InfiniteGalois.continuousMulEquivToLimit ℚ_[p] (PadicAlgCl p)).toHomeomorph.symm.compactSpace
  have : Finite ((PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ⧸ tameSubgroup f ϖ) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_tameSubgroup hf ϖ)
  have : (tameSubgroup f ϖ).Normal := tameSubgroup_normal he hϖ
  -- The finite quotient has exponent dividing `f * (p ^ f - 1)`, which is prime to `p`.
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hord : orderOf (g : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ⧸ tameSubgroup f ϖ) ∣
      f * (p ^ f - 1) :=
    orderOf_dvd_of_pow_eq_one (by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact pow_mem_tameSubgroup he hϖ g)
  rw [hx] at hord
  exact (hp.out.dvd_mul.mp hord).elim hpf (not_dvd_prime_pow_sub_one hf)

/-- For a chart `c` with `θ(z) = ϖ` in `ℂ_[p]`, an automorphism fixes `Λ` pointwise and fixes
`θ(z)` exactly when it lies in `tameSubgroup f ϖ`. -/
theorem fixesConstAndThetaZ_iff_mem_tameSubgroup {f : ℕ}
    (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) {ϖ : PadicAlgCl p}
    (hθ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]))
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    FixesConstAndThetaZ c σ ↔ σ ∈ tameSubgroup f ϖ := by
  rw [fixesConstAndThetaZ_iff, mem_tameSubgroup, ← fixes_roots_iff_map_map_subtype_eq c.f_ne_zero σ,
    galoisEquiv_eq_self_iff_apply_eq_of_coe_eq hθ σ]

/-- **Inertia is transitive on towers of roots of `p`.** If `u` and `v` in the tilt of `𝓞_ℂ_[p]`
satisfy `u♯ ^ e = p` and `v♯ ^ e = u♯ ^ e`, some element of the inertia group of `ℚ_[p]`
maps `u` to `v`. -/
theorem exists_mem_inertiaGroup_preTiltMap_eq {e : ℕ} {u v : PreTilt 𝓞_ℂ_[p] p}
    (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p])) (hv : v.untilt ^ e = u.untilt ^ e) :
    ∃ σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v := by
  obtain ⟨g, hg⟩ := exists_algEquiv_maximalUnramifiedExtension_preTiltMap_eq hu hv
  refine ⟨g.restrictScalars ℚ_[p], PadicAlgCl.restrictScalars_mem_inertiaGroup g, ?_⟩
  rw [AlgEquiv.galoisEquiv_restrictScalars]
  exact hg

/-- An element `σ` of inertia that maps `u` to `v` with `v♯ = u♯` lies in `tameSubgroup f ϖ`,
`f ≠ 0`, if `u♯ = ϖ` in `ℂ_[p]`. -/
theorem mem_tameSubgroup_of_preTiltMap_eq {f : ℕ} (hf : f ≠ 0) {ϖ : PadicAlgCl p}
    {u v : PreTilt 𝓞_ℂ_[p] p} (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]))
    (hv : v.untilt = u.untilt) {σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hσ : σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    (hσu : PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]) u = v) :
    σ ∈ tameSubgroup f ϖ := by
  refine mem_tameSubgroup.mpr ⟨fun _ hζ ↦
    PadicAlgCl.apply_eq_self_of_mem_inertiaGroup hσ (not_dvd_prime_pow_sub_one hf) hζ,
    (galoisEquiv_eq_self_iff_apply_eq_of_coe_eq hϖ σ).mp ?_⟩
  have h1 := congrArg PreTilt.untilt hσu
  rw [PreTilt.untilt_natural, hv] at h1
  simpa using h1

/-- Let `u` in the tilt of `𝓞_ℂ_[p]` satisfy `u♯ ^ e = p` and `u♯ = ϖ` in `ℂ_[p]`, and
let `ε♯ = 1`. Then every `[ε] ^ l [u]` is the image of `[u]` under an element of
`tameSubgroup f ϖ`, `f ≠ 0`. -/
theorem exists_mem_tameSubgroup_map_teichmuller_eq {f e : ℕ} (hf : f ≠ 0)
    {u : PreTilt 𝓞_ℂ_[p] p} (hu : u.untilt ^ e = (p : 𝓞_ℂ_[p])) {ϖ : PadicAlgCl p}
    (hϖ : ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p])) {ε : PreTilt 𝓞_ℂ_[p] p}
    (hε : ε.untilt = 1) (l : ℕ) :
    ∃ σ ∈ tameSubgroup f ϖ,
      WittVector.map (PreTilt.map p (galoisEquiv σ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
        (WittVector.teichmuller p u) =
      WittVector.teichmuller p ε ^ l * WittVector.teichmuller p u := by
  have hv : (ε ^ l * u).untilt = u.untilt := by rw [map_mul, map_pow, hε, one_pow, one_mul]
  obtain ⟨σ, hσ, hσu⟩ := exists_mem_inertiaGroup_preTiltMap_eq hu (by rw [hv])
  refine ⟨σ, mem_tameSubgroup_of_preTiltMap_eq hf hϖ hv hσ hσu, ?_⟩
  rw [WittVector.map_teichmuller, hσu, map_mul, map_pow]

/-- For `f ≠ 0` and `e ≠ 0` there are `u` in the tilt of `𝓞_ℂ_[p]` with `u♯ ^ e = p`, a chart
with residue degree `f`, ramification index `e` and coordinate `z = [u]`, and `ϖ ∈ PadicAlgCl p`
with `ϖ = u♯` in `ℂ_[p]`. -/
theorem exists_chart_z_eq_teichmuller {f e : ℕ} (hf : f ≠ 0) (he : e ≠ 0) :
    ∃ (u : PreTilt 𝓞_ℂ_[p] p) (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) (ϖ : PadicAlgCl p),
      u.untilt ^ e = (p : 𝓞_ℂ_[p]) ∧ c.e = e ∧ c.z = WittVector.teichmuller p u ∧
      fontaineTheta 𝓞_ℂ_[p] p c.z = u.untilt ∧
      ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]) ∧ ϖ ^ e = p := by
  obtain ⟨w, hw⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : 𝓞_ℂ_[p])
    (Nat.pos_of_ne_zero he)
  obtain ⟨u, hu⟩ := PreTilt.untilt_surjective
    (fun y : 𝓞_ℂ_[p] ↦ TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos) w
  have hue : u.untilt ^ e = (p : 𝓞_ℂ_[p]) := by rw [hu, hw]
  have hpow : u.untilt ^ e * ((-1 : (𝓞_ℂ_[p])ˣ) : 𝓞_ℂ_[p]) = -(p : 𝓞_ℂ_[p]) := by
    rw [hue]
    simp
  have : IsAdicComplete (Ideal.span {u}) (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := e) (by rw [hue])
  let c := TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg hf hpow (-1) (by simp)
  have hθ : fontaineTheta 𝓞_ℂ_[p] p c.z = u.untilt := by
    rw [c.fontaineTheta_z, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_uniformizer]
  obtain ⟨ϖ, hϖ, hϖc⟩ := PadicComplex.exists_coe_eq_of_pow_eq_coe he
    (a := (p : PadicAlgCl p)) (y := ((u.untilt : 𝓞_ℂ_[p]) : ℂ_[p])) (by
      rw [← SubmonoidClass.coe_pow, hue]
      simp)
  exact ⟨u, c, ϖ, hue, TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_e _ _ _ _,
    TauCeti.Perfectoid.Chart.ofUntiltPowMulEqNeg_z _ _ _ _, hθ, hϖc.symm, hϖ⟩

/-- The field `𝔽_{p^f}` of constants in the tilt contains a primitive `e`-th root of unity for
every divisor `e` of `p ^ f - 1`. -/
theorem exists_isPrimitiveRoot_frobeniusFixedSubring {f e : ℕ} (hf : f ≠ 0)
    (he : e ∣ p ^ f - 1) :
    ∃ a : frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f, IsPrimitiveRoot a e := by
  have hcard : Nat.card (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) = p ^ f :=
    TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring p hf
  have : Finite (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) :=
    finite_frobeniusFixedSubring _ p f hf
  let : Field (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f) :=
    (isField_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p hf).toField
  obtain ⟨g, hg⟩ :=
    IsCyclic.exists_ofOrder_eq_natCard (α := (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f)ˣ)
  rw [Nat.card_units, hcard] at hg
  obtain ⟨c, hc⟩ := he
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact (Nat.sub_pos_of_lt (Nat.one_lt_pow hf hp.out.one_lt)).ne' hc
  have hord : orderOf (g ^ c) = e := by
    rw [orderOf_pow_of_dvd hc0 (by rw [hg, hc]; exact dvd_mul_left c e), hg, hc,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hc0)]
  refine ⟨(g ^ c : _), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [← hord]
  exact IsPrimitiveRoot.orderOf _

/-- **Existence of tame charts.** Let `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` be surjective, let
`f` be prime to `p`, and let `e` divide `p ^ f - 1`. Then there is a tame chart with residue
degree `f` and ramification index `e`. -/
theorem TameChart.exists_eq {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Function.Surjective j)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) {f : ℕ} (hpf : ¬p ∣ f) {e : ℕ}
    (he : e ∣ p ^ f - 1) :
    ∃ d : TameChart j ε, d.f = f ∧ d.chart.e = e := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hpf (dvd_zero p)
  have he0 : e ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt (Nat.one_lt_pow hf hp.out.one_lt)).ne' he
  obtain ⟨u, c, ϖ, hue, hce, hcz, hθ, hϖc, hϖ⟩ := exists_chart_z_eq_teichmuller (p := p) hf he0
  have hθϖ : ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) = (ϖ : ℂ_[p]) := by
    rw [hθ]
    exact hϖc
  -- The tame generator multiplies `z = [u]` by `[a]`, for a primitive `e`-th root of unity `a`.
  obtain ⟨a, ha⟩ := exists_isPrimitiveRoot_frobeniusFixedSubring hf he
  have ha1 : (a : PreTilt 𝓞_ℂ_[p] p) ^ e = 1 := by
    rw [← SubmonoidClass.coe_pow, ha.pow_eq_one, OneMemClass.coe_one]
  obtain ⟨σ₀, hσ₀, hσ₀u⟩ := exists_mem_inertiaGroup_preTiltMap_eq hue
    (v := (a : PreTilt 𝓞_ℂ_[p] p) * u) (by rw [map_mul, mul_pow, ← map_pow, ha1, map_one, one_mul])
  obtain ⟨s, rfl⟩ := hj σ₀
  refine ⟨{
    isPrimitiveRootSystem := hε
    f := f
    chart := c
    subgroup := (tameSubgroup f ϖ).comap j
    index_coprime := by
      rw [Subgroup.index_comap_of_surjective _ hj]
      exact index_tameSubgroup_coprime hpf he hϖ
    fixes := fun g hg ↦ (fixesConstAndThetaZ_iff_mem_tameSubgroup c hθϖ (j g)).mpr hg
    exists_eq_of_fixes := fun σ hσ ↦ by
      obtain ⟨g, rfl⟩ := hj σ
      exact ⟨g, (fixesConstAndThetaZ_iff_mem_tameSubgroup c hθϖ _).mp hσ, rfl⟩
    -- `∀ᶠ g in comap j (𝓝 1), g ∈ H.comap j` unfolds to `j ⁻¹' H ∈ comap j (𝓝 1)`.
    eventually_mem :=
      Filter.preimage_mem_comap ((isOpen_tameSubgroup hf ϖ).mem_nhds (tameSubgroup f ϖ).one_mem)
    exists_map_z := fun l ↦ by
      obtain ⟨σ, hσ, hσu⟩ := exists_mem_tameSubgroup_map_teichmuller_eq hf hue hϖc
        hε.untilt_eq_one l
      obtain ⟨g, rfl⟩ := hj σ
      rw [hcz]
      exact ⟨g, hσ, hσu⟩
    tameMultiplier := WittVector.teichmuller p a
    isPrimitiveRoot_tameMultiplier := by rwa [WittVector.teichmuller_coeff_zero, hce]
    tameGen := s
    tameGen_mem_inertiaGroup := hσ₀
    map_tameGen_z := by
      rw [hcz, WittVector.map_teichmuller, hσ₀u, map_mul, WittVector.map_teichmuller,
        Subring.subtype_apply]
    ϖ := ϖ
    coe_fontaineTheta_z := hθϖ
    ϖ_pow := by rwa [hce]
    not_dvd_e := by rw [hce]; exact fun h ↦ not_dvd_prime_pow_sub_one hf (h.trans he)
    normal := (tameSubgroup_normal he hϖ).comap j }, rfl, hce⟩

/-- If `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])` is surjective and `r < p`, there is a tame chart whose
ramification index is the least common multiple of the `p ^ i - 1` for `1 ≤ i ≤ r`. -/
theorem TameChart.exists_e_eq_lcm {Γ : Type*} [Group Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Function.Surjective j)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) {r : ℕ} (hr : r < p) :
    ∃ d : TameChart j ε, d.chart.e = Padics.CupOrthogonality.lcmPowSubOne p r := by
  -- Take `f = r !`, which is prime to `p` and divisible by every `i ≤ r`.
  obtain ⟨d, -, hd⟩ := TameChart.exists_eq hj hε (f := r.factorial)
    (fun h ↦ hr.not_ge ((Nat.Prime.dvd_factorial hp.out).mp h))
    (Padics.CupOrthogonality.lcmPowSubOne_dvd_iff.mpr fun i hi ↦ Nat.pow_sub_one_dvd_pow_sub_one p
      (Nat.dvd_factorial (zero_lt_one.trans_le (Finset.mem_Icc.mp hi).1) (Finset.mem_Icc.mp hi).2))
  exact ⟨d, hd⟩

end Existence

end TauCeti.PadicComplexInt
