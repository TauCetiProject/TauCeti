/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding

/-!
# Decomposition and inertia groups via the local completion

Let `K` be a number field, `v` a finite place of `K` with completion `K_v`, and `Q` a prime ideal
of the integral closure of `𝓞 K` in `K^alg` lying over `v`. An embedding
`τ : Kˢ →ₐ[K] K_vˢ` of separable closures induces a map
`TauCeti.absoluteGaloisGroupMap τ : G_{K_v} → G_K` (read on Mathlib's absolute Galois groups
through `TauCeti.absoluteGaloisGroupRestrictEquiv`).

Choosing `τ` to match an embedding `K^alg →+* PadicAlgCl p` whose pullback of
`PadicAlgCl.integerValuationSubring p` is the valuation subring at `Q`, every element `g` of the
decomposition group `D_Q` arises as the image of some `σ ∈ G_{K_v}`, and if `g` lies in the
inertia group `I_Q` then `σ` lies in `TauCeti.inertiaSubgroup K_v`
(`IsDedekindDomain.HeightOneSpectrum.exists_separableClosure_hom_decompositionGroup`).

## Main results

* `TauCeti.mem_inertiaSubgroup_of_mem_inertiaGroup`: for a nonarchimedean local field `F` of
  residue characteristic `p` (i.e. `p ∣ Nat.card 𝓀[F]`), an element of `G_F` intertwined along a
  ring embedding `F^alg →+* PadicAlgCl p` with an element of the inertia group of
  `PadicAlgCl.integerValuationSubring p` lies in `TauCeti.inertiaSubgroup F`.
* `IsDedekindDomain.HeightOneSpectrum.exists_separableClosure_hom_decompositionGroup`: there is an
  embedding `τ : Kˢ →ₐ[K] K_vˢ` whose map on absolute Galois groups covers `D_Q` and sends
  `I_{K_v}` onto a subgroup covering `I_Q`.
-/

public section

noncomputable section

open NumberField PadicAlgCl ValuativeRel TauCeti TauCeti.GaloisRep

namespace TauCeti

/-- For a nonarchimedean local field `F` of residue characteristic `p` (`p ∣ Nat.card 𝓀[F]`), if
`σ ∈ G_F` is intertwined along `ψ : F^alg →+* PadicAlgCl p` with an element
`jg ∈ Gal(PadicAlgCl p / ℚ_p)` of the inertia group of `integerValuationSubring p`, then
`σ ∈ inertiaSubgroup F`. -/
theorem mem_inertiaSubgroup_of_mem_inertiaGroup {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ} [Fact p.Prime]
    (hp : p ∣ Nat.card 𝓀[F]) (ψ : AlgebraicClosure F →+* PadicAlgCl p)
    {jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hjI : jg ∈ (integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    {σ : Field.absoluteGaloisGroup F}
    (hσ : ∀ y, ψ (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ y) = jg (ψ y)) :
    σ ∈ inertiaSubgroup F := by
  rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
  intro y k hk hy
  by_cases hy0 : y = 0
  · subst hy0; exact map_zero _
  have hz0 : ψ y ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hy0
  let q := Nat.card 𝓀[F] ^ k
  have hq1 : 1 < q := one_lt_pow₀ Finite.one_lt_card hk
  have hzpow : ψ y ^ (q - 1) = 1 := mul_right_cancel₀ hz0 (by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, ← map_pow, hy])
  have hpq : p ∣ q := dvd_pow hp hk
  have hcop : (q - 1).Coprime p := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hd ↦
      (Fact.out : p.Prime).not_dvd_one (by
        have h1 : p ∣ q - (q - 1) := Nat.dvd_sub hpq hd
        rwa [Nat.sub_sub_self (by omega)] at h1)
  have hval_p : (integerValuationSubring p).valuation (p : PadicAlgCl p) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, PadicAlgCl.mem_nonunits_integerValuationSubring]
    exact PadicAlgCl.norm_p_lt_one p
  have hval_q1 : (integerValuationSubring p).valuation ((q - 1 : ℕ) : PadicAlgCl p) = 1 :=
    (integerValuationSubring p).valuation.map_natCast_eq_one_of_coprime hcop hval_p
  have hfix : jg (ψ y) = ψ y := by
    simpa only [AlgEquiv.smul_def] using
      ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (integerValuationSubring p) hjI hval_q1 hzpow
  exact ψ.injective ((hσ y).trans hfix)

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- **Decomposition and inertia groups arise from the local Galois group.** For a finite place `v`
of a number field `K` and a prime `Q` of the integral closure of `𝓞 K` in `K^alg` lying over `v`,
there is an embedding `τ : Kˢ →ₐ[K] K_vˢ` of separable closures such that every element of
`decompositionGroup K Q` is the image of some `σ ∈ Field.absoluteGaloisGroup K_v`, with
`σ ∈ inertiaSubgroup K_v` whenever `g ∈ inertiaGroup K Q`. -/
theorem exists_separableClosure_hom_decompositionGroup
    (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (integralClosure (𝓞 K) (AlgebraicClosure K))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ g ∈ decompositionGroup K Q,
        ∃ σ : Field.absoluteGaloisGroup (v.adicCompletion K),
          (absoluteGaloisGroupRestrictEquiv K).symm
            (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv _ σ)) = g ∧
          (g ∈ inertiaGroup K Q → σ ∈ inertiaSubgroup (v.adicCompletion K)) := by
  -- Realize `Q` via `e : K^alg →+* PadicAlgCl p`, extend to `K_v`, and factor through `K_v^alg`.
  obtain ⟨p, n, hn, hpv, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  let A := Q.valuationSubringAtPrime (AlgebraicClosure K)
  have hAQ : A.IsCenteredAt Q := Ideal.isCenteredAt_valuationSubringAtPrime
  have hAv : A.LiesOver v := by
    have hc : A.IsCenteredAt v.asIdeal := by
      rw [Ideal.LiesOver.over (P := Q) (p := v.asIdeal)]
      exact hAQ.under
    exact hc
  obtain ⟨e, he⟩ := hAv.exists_comap_integerValuationSubring_eq p hpv
  have hev : (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p = v :=
    ValuationSubring.LiesOver.unique _
      (ValuationSubring.liesOver_comap_integerValuationSubring (K := K) p e rfl) (he.symm ▸ hAv)
  obtain ⟨f, hf_cont, hf_ext, _⟩ :=
    RingHom.exists_continuous_ringHom_adicCompletion_padicAlgCl p
      (e.comp (algebraMap K (AlgebraicClosure K))) hev
  let : Algebra (v.adicCompletion K) (PadicAlgCl p) := f.toAlgebra
  let ψ : AlgebraicClosure (v.adicCompletion K) →ₐ[v.adicCompletion K] PadicAlgCl p :=
    IsAlgClosed.lift
  let : Algebra K (PadicAlgCl p) := (e.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  let : Algebra (AlgebraicClosure (v.adicCompletion K)) (PadicAlgCl p) := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure (v.adicCompletion K)) (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, RingHom.algebraMap_toAlgebra,
        IsScalarTower.algebraMap_apply K (v.adicCompletion K)
          (AlgebraicClosure (v.adicCompletion K)),
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, RingHom.algebraMap_toAlgebra]
      exact (hf_ext x).symm
  let eHom : AlgebraicClosure K →ₐ[K] PadicAlgCl p := { e with commutes' := fun _ ↦ rfl }
  obtain ⟨τ₀, hτ₀_comp, _⟩ := IsAlgClosed.existsUnique_algHom_comp_eq
    K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K)) (PadicAlgCl p) eHom
  have hψτ₀ (x : AlgebraicClosure K) : ψ (τ₀ x) = e x := DFunLike.congr_fun hτ₀_comp x
  let τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) :=
    (τ₀.comp (separableClosure K (AlgebraicClosure K)).val).codRestrict
      ((separableClosure (v.adicCompletion K)
        (AlgebraicClosure (v.adicCompletion K))).toSubalgebra.restrictScalars K)
      fun x ↦ Algebra.IsSeparable.isSeparable _ _
  have hτ_coe (x : SeparableClosure K) : (τ x : AlgebraicClosure (v.adicCompletion K)) = τ₀ x :=
    AlgHom.coe_codRestrict _ _ _ x
  -- Lift each `g ∈ D_Q` via `decompositionSubgroupEquiv K e` to `G_{K_v}` and check inertia.
  refine ⟨τ, fun g hg ↦ ?_⟩
  have hgA : g ∈ ((integerValuationSubring p).comap e).decompositionSubgroup K := by
    rw [he]; exact (decompositionGroup_eq_decompositionSubgroup Q).le hg
  let jg := TauCeti.PadicAlgCl.decompositionSubgroupEquiv K e ⟨g, hgA⟩
  have hfix : ∀ y : v.adicCompletion K, (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (f y) = f y :=
    (TauCeti.PadicAlgCl.mem_fixingSubgroup_adjoin_range_iff_of_denseRange K e
      (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) K v)
      hf_cont hf_ext).mp jg.property
  let Jg : PadicAlgCl p ≃ₐ[v.adicCompletion K] PadicAlgCl p :=
    AlgEquiv.ofCommutes (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toRingEquiv hfix
  let σ : Field.absoluteGaloisGroup (v.adicCompletion K) := AlgHom.restrictNormalHom ψ Jg
  have hσ_intertwine (y : AlgebraicClosure (v.adicCompletion K)) :
      ψ (DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)) σ y) =
        (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (ψ y) := by
    rw [AlgHom.restrictNormalHom_commutes ψ Jg y, AlgEquiv.ofCommutes_apply,
      AlgEquiv.coe_toRingEquiv]
  refine ⟨σ, ?_, fun hgI ↦ ?_⟩
  · apply (absoluteGaloisGroupRestrictEquiv K).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    ext x
    apply e.injective
    let σ' : AbsoluteGaloisGroup (v.adicCompletion K) :=
      absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ
    let y : SeparableClosure K := absoluteGaloisGroupMap τ σ' x
    have hy1 : e y.val = ψ (τ₀ y.val) := (hψτ₀ y.val).symm
    have hy2 : τ₀ y.val = (τ y).val := (hτ_coe y).symm
    have hy3 : τ y = σ' (τ x) := absoluteGaloisGroupMap_commutes τ σ' x
    have hy4 : (σ' (τ x) : AlgebraicClosure (v.adicCompletion K)) =
        DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K))
          σ (τ x).val := coe_absoluteGaloisGroupRestrictEquiv_apply (v.adicCompletion K) σ (τ x)
    have hy5 : ψ (DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K))
        σ (τ x).val) = (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x.val) := by
      rw [hσ_intertwine, hτ_coe, hψτ₀]
    have hy6 : (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x.val) =
        e ((absoluteGaloisGroupRestrictEquiv K g x).val) := by
      rw [coe_absoluteGaloisGroupRestrictEquiv_apply K g x]
      exact TauCeti.PadicAlgCl.decompositionSubgroupEquiv_apply_apply K e ⟨g, hgA⟩ x.val
    rw [hy1, hy2, hy3, hy4, hy5, hy6]
  · have hgIA : (⟨g, hgA⟩ : ((integerValuationSubring p).comap e).decompositionSubgroup K) ∈
        ((integerValuationSubring p).comap e).inertiaSubgroup K := by
      apply (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).mp
      have hmap : Subgroup.map
          (((integerValuationSubring p).comap e).decompositionSubgroup K).subtype
          (((integerValuationSubring p).comap e).inertiaSubgroup K) = inertiaGroup K Q := by
        rw [he, ← inertiaGroup_eq_map_inertiaSubgroup Q]
      exact hmap.symm ▸ hgI
    have hp_dvd : p ∣ Nat.card 𝓀[v.adicCompletion K] :=
      ((v.natCard_residueField_adicCompletion_eq_absNorm (K := K)).trans hnorm) ▸
        dvd_pow_self p hn.ne'
    exact mem_inertiaSubgroup_of_mem_inertiaGroup hp_dvd ψ.toRingHom
      ((TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff K e ⟨g, hgA⟩).mpr hgIA)
      hσ_intertwine

end IsDedekindDomain.HeightOneSpectrum
