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

* `IsDedekindDomain.HeightOneSpectrum.mem_inertiaSubgroup_of_mem_inertiaGroup`: an element of
  `G_{K_v}` intertwined along `K_v^alg →ₐ[K_v] PadicAlgCl p` with an element of the inertia group
  of `PadicAlgCl.integerValuationSubring p` lies in `TauCeti.inertiaSubgroup K_v`.
* `IsDedekindDomain.HeightOneSpectrum.exists_separableClosure_hom_decompositionGroup`: there is an
  embedding `τ : Kˢ →ₐ[K] K_vˢ` whose map on absolute Galois groups covers `D_Q` and sends
  `I_{K_v}` onto a subgroup covering `I_Q`.
-/

public section

noncomputable section

open NumberField PadicAlgCl ValuativeRel TauCeti TauCeti.GaloisRep

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K]

/-- If `σ ∈ G_{K_v}` is intertwined along `ψ : K_v^alg →ₐ[K_v] PadicAlgCl p` with an element
`jg ∈ Gal(PadicAlgCl p / ℚ_p)` of the inertia group of `integerValuationSubring p`, then
`σ ∈ inertiaSubgroup K_v`. -/
theorem mem_inertiaSubgroup_of_mem_inertiaGroup {p n : ℕ} [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) (hn : 0 < n) (hnorm : Ideal.absNorm v.asIdeal = p ^ n)
    [Algebra (v.adicCompletion K) (PadicAlgCl p)]
    (ψ : AlgebraicClosure (v.adicCompletion K) →ₐ[v.adicCompletion K] PadicAlgCl p)
    {jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    (hjI : jg ∈ (integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσ : ∀ y, ψ (DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K))
      σ y) = jg (ψ y)) :
    σ ∈ inertiaSubgroup (v.adicCompletion K) := by
  -- Show `σ` fixes every root of `X^{q^k} - X` (`k ≠ 0`) using ultrametric uniqueness.
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ.toRingHom
  rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
  intro y k hk hy
  let q := Nat.card 𝓀[v.adicCompletion K] ^ k
  have hcard_res : Nat.card 𝓀[v.adicCompletion K] = p ^ n := by
    rw [← hnorm, ← Nat.card_congr (v.residueFieldEquivAdicCompletion (K := K)).toEquiv,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hpq : p ∣ q := dvd_pow (hcard_res ▸ dvd_pow_self p hn.ne') hk
  let z := ψ y
  let w := ψ (DFunLike.coe (F := Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K)) σ y)
  have hw_eq : w = jg z := hσ y
  have hz : z ^ q = z := by simpa [z, q] using congrArg ψ hy
  have hw : w ^ q = w := by rw [hw_eq, ← map_pow, hz]
  have hznorm : ‖z‖ ≤ 1 := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hq1 : 1 < q := one_lt_pow₀ Finite.one_lt_card hk
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hpow' : ‖z‖ ^ (q - 1) = 1 := mul_right_cancel₀ hpos.ne' (by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), ← norm_pow, hz, one_mul])
      by_contra hgt; push Not at hgt
      have hqsub : q - 1 ≠ 0 := by omega
      linarith [one_lt_pow₀ hgt hqsub]
  have hdiff : ‖w - z‖ < 1 := by
    rw [hw_eq]
    simpa [pow_one, AlgEquiv.smul_def] using (TauCeti.PadicAlgCl.isFrob_iff.mp
      (((integerValuationSubring p).mem_inertiaGroup_iff _).mp hjI)) z hznorm
  apply hψ_inj
  by_contra hne
  set δ := w - z
  have hδ0 : 0 < ‖δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hδeq : δ = ∑ i ∈ Finset.range q,
      (q.choose (i + 1) : PadicAlgCl p) * z ^ (q - (i + 1)) * δ ^ (i + 1) := by
    have hbin := add_pow δ z q
    have hadd : δ + z = w := sub_add_cancel w z
    rw [hadd, hw, Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_zero, hz]
      at hbin
    exact ((eq_sub_of_add_eq hbin.symm).symm).trans (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hnat_le (m : ℕ) : ‖(m : PadicAlgCl p)‖ ≤ 1 :=
    mem_integerValuationSubring.mp (natCast_mem (integerValuationSubring p) m)
  have hterm (i : ℕ) (_ : i ∈ Finset.range q) :
      ‖(q.choose (i + 1) : PadicAlgCl p) * z ^ (q - (i + 1)) * δ ^ (i + 1)‖ < ‖δ‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hzp : ‖z‖ ^ (q - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg z) hznorm
    cases i with
    | zero =>
      simp only [zero_add, Nat.choose_one_right, pow_one]
      obtain ⟨m, hm⟩ := hpq
      have hpm : ‖(q : PadicAlgCl p)‖ < 1 := by
        rw [hm, Nat.cast_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_left (hnat_le m) (norm_nonneg _)).trans_lt
          (by linarith [PadicAlgCl.norm_p_lt_one p])
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzp (norm_nonneg _))
        (norm_nonneg _)).trans_lt (by rw [mul_one]; simpa using mul_lt_mul_of_pos_right hpm hδ0)
    | succ i =>
      have hδp : ‖δ‖ ^ (i + 2) < ‖δ‖ := by
        rw [pow_succ]
        simpa using mul_lt_mul_of_pos_right (pow_lt_one₀ (norm_nonneg δ) hdiff (by omega)) hδ0
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (hnat_le _) hzp
        (pow_nonneg (norm_nonneg _) _) zero_le_one) (pow_nonneg (norm_nonneg _) _)).trans_lt
        (by simpa using hδp)
  -- Ultrametric triangle inequality on the finite sum yields `‖δ‖ < ‖δ‖`.
  have hsum_lt : ∀ (s : Finset ℕ),
      (∀ i ∈ s, ‖(q.choose (i + 1) : PadicAlgCl p) * z ^ (q - (i + 1)) * δ ^ (i + 1)‖ < ‖δ‖) →
      ‖∑ i ∈ s, (q.choose (i + 1) : PadicAlgCl p) * z ^ (q - (i + 1)) * δ ^ (i + 1)‖ < ‖δ‖ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; simpa using hδ0
    | cons a s _ ih =>
      intro hs
      rw [Finset.sum_cons]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        (hs a (Finset.mem_cons_self a s)) (ih fun i hi ↦ hs i (Finset.mem_cons_of_mem hi)))
  have hlt : ‖δ‖ < ‖δ‖ := by
    conv_lhs => rw [hδeq]
    exact hsum_lt _ hterm
  exact lt_irrefl ‖δ‖ hlt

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
  have hAv : A.LiesOver v := (ValuationSubring.liesOver_iff A).mpr fun x ↦ by
    rw [IsScalarTower.algebraMap_apply (𝓞 K)
      (integralClosure (𝓞 K) (AlgebraicClosure K)) (AlgebraicClosure K),
      hAQ.algebraMap_mem_nonunits_iff, ← Ideal.mem_under (𝓞 K) Q,
      ← Ideal.LiesOver.over (P := Q) (p := v.asIdeal)]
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
  obtain ⟨τ, hτ_coe⟩ : ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
      ∀ x : SeparableClosure K, (τ x : AlgebraicClosure (v.adicCompletion K)) = τ₀ x :=
    ⟨{ toFun x := ⟨τ₀ x.val, Algebra.IsSeparable.isSeparable _ _⟩
       map_one' := Subtype.ext (map_one τ₀)
       map_mul' x y := Subtype.ext (map_mul τ₀ x.val y.val)
       map_zero' := Subtype.ext (map_zero τ₀)
       map_add' x y := Subtype.ext (map_add τ₀ x.val y.val)
       commutes' a := Subtype.ext (τ₀.commutes a) }, fun _ ↦ rfl⟩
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
      rw [AlgHom.restrictNormalHom_commutes ψ Jg, hτ_coe, hψτ₀]; rfl
    have hy6 : (jg : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (e x.val) =
        e ((absoluteGaloisGroupRestrictEquiv K g x).val) := by
      rw [coe_absoluteGaloisGroupRestrictEquiv_apply K g x]
      exact TauCeti.PadicAlgCl.decompositionSubgroupEquiv_apply_apply K e ⟨g, hgA⟩ x.val
    rw [hy1, hy2, hy3, hy4, hy5, hy6]
  · have hgIA : (⟨g, hgA⟩ : ((integerValuationSubring p).comap e).decompositionSubgroup K) ∈
        ((integerValuationSubring p).comap e).inertiaSubgroup K := by
      obtain ⟨g', hg'I, hg'eq⟩ := (inertiaGroup_eq_map_inertiaSubgroup Q).le hgI
      have hsub : ∀ {B : ValuationSubring (AlgebraicClosure K)} (_ : B = A)
          (hgB : g ∈ B.decompositionSubgroup K),
          (⟨g, hgB⟩ : B.decompositionSubgroup K) ∈ B.inertiaSubgroup K := by
        rintro B rfl hgB
        have hEq : (⟨g, hgB⟩ : A.decompositionSubgroup K) = g' := Subtype.ext hg'eq.symm
        exact hEq ▸ hg'I
      exact hsub he hgA
    exact v.mem_inertiaSubgroup_of_mem_inertiaGroup hn hnorm ψ
      ((TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff K e ⟨g, hgA⟩).mpr hgIA)
      (fun y ↦ AlgHom.restrictNormalHom_commutes ψ Jg y)

end IsDedekindDomain.HeightOneSpectrum
