/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData.ProductJets
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData.VacuumExpansion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import TauCeti.RingTheory.MvPowerSeries.Subst.Subring
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Jets of standard data as theta products

The jet series of a standard datum of level `δ₀`, read through `ι`, is a power of a product of
copies of `Θ` along linear forms times a series in the substituted coordinates `Y`, where `Θ` and
`Y` are the Taylor series at `0` of the translated theta function and of the translated `y` of a CM
lattice, read through `ι`. For a fixed series, the data whose jet series are multiples of it in
this sense form a submodule over the valuation ring (`TauCeti.WeilData.jetMultiples`). Suppose the
integral vacuum is a `v`-integral combination of rational translates of a resolution product, and
that the frame coordinates of the resulting rational translations are carried into the periods by
some `k₀ δ` with `‖ι k₀‖ = 1`, where `conj δ` is a degree-`N` self-isogeny of the CM lattice
with `δ ≠ 0`. Then for each point `x` with `δ₀ x` integral outside `S`, the
translate of the integral vacuum by `x` lies, for every sufficiently divisible `k` with
`‖ι k‖ = 1`, in the submodule attached to the series `(∏ᵢ Θ(Bᵢ) ^ m i.1) ^ (k² N)`, where `Bᵢ` is
the `i`-th row of `(a / conj (k δ)) • frameMatrix`. The series, and so the submodule, depend on
`k`, and the admissible `k` depend on `x`.

## Main definitions and results

* `TauCeti.WeilData.jetMultiples`: the data whose jet series are multiples of a fixed series.
* `TauCeti.WeilData.IsResolutionProduct.exists_map_jetSeries_translate_eq_prod_pow_mul_of_dvd`.
* `TauCeti.WeilData.exists_map_jetSeries_eq_prod_pow_mul_of_mem_standardData`.

## Attribution

Adapted from `New.Parameters.thetaMultiples`,
`New.Parameters.mem_thetaMultiples_of_jetSeries_eq_prod` and
`New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul` in
`src/New/Derivatives/Vacuum/StandardDataProducts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Complex Matrix NumberField PowerSeries TauCeti IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)
  {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K)

/-- The vectors `g` whose jet series at `a`, read through `ι`, is `P` times a series over the unit
ball `𝒪` of `K` in the series `Ys`. They form a module over the valuation ring of `v` when every
complex number of valuation at most one maps into `𝒪`. -/
def jetMultiples (hvι : ∀ z, v z ≤ 1 → ‖ι z‖ ≤ 1) (θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ)
    (a : ℂ) (P : MvPowerSeries (InfinitePlace E × n) K) {σ : Type*}
    {Ys : σ → MvPowerSeries (InfinitePlace E × n) K} (hYs : MvPowerSeries.HasSubst Ys) :
    Submodule v.valuationSubring (W.spaceOfData (1 : n → ℤˣ)) where
  carrier := {g | ∃ G ∈ MvPowerSeries.substSubring (Subring.unitClosedBall K) Ys hYs,
    (W.jetSeries θ a g).map ι = P * G}
  zero_mem' := ⟨0, zero_mem _, by simp only [map_zero, mul_zero]⟩
  add_mem' := by
    rintro g g' ⟨G, hG, hg⟩ ⟨G', hG', hg'⟩
    exact ⟨G + G', add_mem hG hG', by rw [map_add, map_add, hg, hg', mul_add]⟩
  smul_mem' := by
    rintro r g ⟨G, hG, hg⟩
    refine ⟨ι r • G, MvPowerSeries.smul_mem_substSubring (Subring.mem_unitClosedBall.2
      (hvι r ((Valuation.mem_valuationSubring_iff v r).1 r.property))) hG, ?_⟩
    -- `r` acts on the space of data through its image `(r : ℂ)`.
    change (W.jetSeries θ a ((r : ℂ) • g)).map ι = _
    rw [map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, hg,
      MvPowerSeries.smul_eq_C_mul]
    ring

/-- Membership in `jetMultiples`: the jet series at `a`, read through `ι`, is `P` times a series
over the unit ball `𝒪` of `K` in the series `Ys`. -/
@[simp] theorem mem_jetMultiples_iff {hvι : ∀ z, v z ≤ 1 → ‖ι z‖ ≤ 1}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {a : ℂ} {P : MvPowerSeries (InfinitePlace E × n) K}
    {σ : Type*} {Ys : σ → MvPowerSeries (InfinitePlace E × n) K} {hYs : MvPowerSeries.HasSubst Ys}
    {g : W.spaceOfData (1 : n → ℤˣ)} :
    g ∈ W.jetMultiples v ι hvι θ a P hYs ↔
      ∃ H : MvPowerSeries σ (Subring.unitClosedBall K),
        (W.jetSeries θ a g).map ι = P * MvPowerSeries.subst Ys H := by
  have hsub (H : MvPowerSeries σ (Subring.unitClosedBall K)) :
      MvPowerSeries.subst Ys H = (H.map (Subring.unitClosedBall K).subtype).subst Ys := by
    rw [← MvPowerSeries.coe_substAlgHom hYs, MvPowerSeries.substAlgHom_apply_eq_subst_map,
      Algebra.algebraMap_ofSubring]
  simp only [jetMultiples, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, MvPowerSeries.mem_substSubring_iff, hsub]
  constructor
  · rintro ⟨_, ⟨H, rfl⟩, hg⟩
    exact ⟨H, hg⟩
  · rintro ⟨H, hH⟩
    exact ⟨_, ⟨H, rfl⟩, hH⟩

section Resolution

variable {W} {I : Type*} [Fintype I] {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}
  {b : ℂ} {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
  {F : W.spaceOfData (1 : n → ℤˣ)} {δ : ℂ} {N : ℕ}

/-- **Jets of rational translates of a resolution product, at a fixed scale.** Let `F` be a
resolution product of the powers `L.translatedTheta t ^ m i.1` for a CM lattice `L`
(squarefree `d ≡ 7 mod 8`) along a frame `w` at scale `b`, and let `conj δ` be a degree-`N`
self-isogeny of `L` with `δ ≠ 0`. If `k₀ δ` takes
the rows of the frame matrix at the real image of `γ` into the periods of `L`, then for every
multiple `k` of `k₀` with `‖ι k‖ = 1`, the jet series at `a` of the translate of `F` by
`finImage γ`, read through `ι`, is `(∏ᵢ Θ(Bᵢ) ^ m i.1) ^ (k² N)` times a series over `𝒪` in the
`Y(Bᵢ)`, where `Bᵢ` is the `i`-th row of `(a / conj (k δ)) • frameMatrix` and `Θ`, `Y` are the
Taylor series at `0` of `L.translatedTheta t` and `L.translatedY t a₁` read through `ι`. -/
theorem IsResolutionProduct.exists_map_jetSeries_translate_eq_prod_pow_mul_of_dvd
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (m i.1) 0 0) F)
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0) {γ : n → E} {k₀ : ℕ}
    (hγ : ∀ i, (k₀ * δ) * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice) {k : ℕ}
    (hk : k₀ ∣ k) (hιk : ‖ι k‖ = 1) (a : ℂ) :
    ∃ H : MvPowerSeries (Σ i : I × n, Fin (m i.1)) (Subring.unitClosedBall K),
      (W.jetSeries θ a (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F)).map ι =
        (∏ i : I × n, (((taylorSeries (L.translatedTheta t) 0).map ι).subst
          (∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w i p) • MvPowerSeries.X p)) ^ m i.1) ^
            (k ^ 2 * N) *
        MvPowerSeries.subst (fun q : Σ i : I × n, Fin (m i.1) ↦
          ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
            (∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w q.1 p) • MvPowerSeries.X p)) H := by
  have hk0 : (k : ℂ) ≠ 0 := by
    rintro h0
    rw [h0, map_zero, norm_zero] at hιk
    exact zero_ne_one hιk
  have hkδ : k * δ ≠ 0 := mul_ne_zero hk0 hδ
  have hiso' : ZLattice.IsIsogeny L.lattice L.lattice (conj (k * δ)) (k ^ 2 * N) := by
    have := hiso.mul (ZLattice.isIsogeny_intCast (L := L.lattice) (k : ℤ))
    simpa only [map_mul, map_natCast, Int.cast_natCast, Int.natAbs_natCast] using this
  obtain ⟨r, rfl⟩ := hk
  have hγ' (i : I × n) : (↑(k₀ * r) * δ) * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈
      L.lattice := by
    have := L.lattice.smul_mem (r : ℤ) (hγ i)
    rw [zsmul_eq_mul, Int.cast_natCast] at this
    convert this using 1
    push_cast
    ring
  obtain ⟨H, hH⟩ := hF.exists_map_jetSeries_translate_eq_prod_pow_mul h hd hsq ι hiso' hkδ hγ'
    (a / conj (↑(k₀ * r) * δ))
  refine ⟨H, ?_⟩
  rwa [mul_div_cancel₀ _ ((map_ne_zero _).2 hkδ)] at hH

/-- **Jets of standard data are divisible by a power of a theta product.** Let `F` be a resolution
product of the powers `L.translatedTheta t ^ m i.1` for a CM lattice `L`
(squarefree `d ≡ 7 mod 8`) along a frame `w` at scale `b`, let `conj δ` be a degree-`N`
self-isogeny of `L` with `δ ≠ 0`, and let the integral vacuum of scale `c` be the combination
`∑ e j • ϱ(finVec (finImage (y j))) F` with `v (e j) ≤ 1`. Suppose that every complex number of
valuation at most one maps into the unit ball `𝒪` of `K` under `ι`, and that for every rational `γ`
with `finImage γ - finImage (y j)` integral after `δ₀` outside `S` some `k₀` with `‖ι k₀‖ = 1`
makes `k₀ δ` take the rows of the frame matrix at the real image of `γ` into the periods of `L`.
Then for every `f` in the standard data `𝒟(δ₀, S)` of scale `c ^ #n` there is `k` with
`‖ι k‖ = 1` such that the jet series of `f` at `a`, read through `ι`, is
`(∏ᵢ Θ(Bᵢ) ^ m i.1) ^ (k² N)` times a series over `𝒪` in the `Y(Bᵢ)`, where `Bᵢ` is the `i`-th
row of `(a / conj (k δ)) • frameMatrix` and `Θ`, `Y` are the Taylor series at `0` of
`L.translatedTheta t` and `L.translatedY t a₁` read through `ι`. -/
theorem exists_map_jetSeries_eq_prod_pow_mul_of_mem_standardData
    (hvι : ∀ z, v z ≤ 1 → ‖ι z‖ ≤ 1) (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d)
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (m i.1) 0 0) F)
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0) {c : ℂ}
    {J : Type*} [Fintype J] {y : J → n → E} {e : J → ℂ} (he : ∀ j, v (e j) ≤ 1)
    (hexp : W.integralVacuum c 1 =
      ∑ j, e j • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y j))) F)
    {δ₀ : 𝓞 E} {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    (htors : ∀ j (γ : n → E), W.finImage γ - W.finImage (y j) ∈ integralAfter (𝓞 E) E n δ₀ S →
      ∃ k₀ : ℕ, ‖ι k₀‖ = 1 ∧
        ∀ i, (k₀ * δ) * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice)
    (a : ℂ) {f : W.spaceOfData (1 : n → ℤˣ)}
    (hf : f ∈ W.standardData v 1 δ₀ S (c ^ Fintype.card n)) :
    ∃ k : ℕ, ‖ι k‖ = 1 ∧
      ∃ H : MvPowerSeries (Σ i : I × n, Fin (m i.1)) (Subring.unitClosedBall K),
        (W.jetSeries θ a f).map ι =
          (∏ i : I × n, (((taylorSeries (L.translatedTheta t) 0).map ι).subst
            (∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w i p) • MvPowerSeries.X p)) ^ m i.1) ^
              (k ^ 2 * N) *
          MvPowerSeries.subst (fun q : Σ i : I × n, Fin (m i.1) ↦
            ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
              (∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w q.1 p) • MvPowerSeries.X p)) H := by
  have hYs (k : ℕ) := h.isNormalizedPointed.hasSubst_subst_translatedY ι
    (σ := Σ i : I × n, Fin (m i.1))
    (b := fun q ↦ ∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w q.1 p) •
      (MvPowerSeries.X p : MvPowerSeries (InfinitePlace E × n) K)) fun _ ↦ by simp
  let M (k : ℕ) := W.jetMultiples v ι hvι θ a
    ((∏ i : I × n, (((taylorSeries (L.translatedTheta t) 0).map ι).subst
      (∑ p, ι (a / conj (k * δ) * W.frameMatrix n b w i p) • MvPowerSeries.X p)) ^ m i.1) ^
        (k ^ 2 * N)) (hYs k)
  suffices hsuff : ∃ k₀ : ℕ, ‖ι k₀‖ = 1 ∧ ∀ k : ℕ, k₀ ∣ k → ‖ι k‖ = 1 → f ∈ M k by
    obtain ⟨k₀, hk₀, hmem⟩ := hsuff
    exact ⟨k₀, hk₀, (W.mem_jetMultiples_iff v ι).1 (hmem k₀ dvd_rfl hk₀)⟩
  induction hf using W.standardData_induction with
  | mem x hx =>
    -- Each `ϱ_f(x) ϱ(finVec (finImage (y j))) F` is a translate of `F` by a rational vector.
    have hgen (j : J) : ∃ k₀ : ℕ, ‖ι k₀‖ = 1 ∧ ∀ k : ℕ, k₀ ∣ k → ‖ι k‖ = 1 →
        W.finHeisenbergOp 1 x (W.dataHeisenbergRep 1 (W.finVec (W.finImage (y j))) F) ∈ M k := by
      obtain ⟨e', he', hrep⟩ :=
        W.exists_finHeisenbergOp_dataHeisenbergRep_finVec_eq_smul v 1 x (W.finImage (y j)) F
      obtain ⟨γ, hγu, hγ⟩ := W.exists_finImage_approx hF.mem_finitePart (x + W.finImage (y j))
      have hmem : W.finImage γ - W.finImage (y j) ∈ integralAfter (𝓞 E) E n δ₀ S := by
        have := add_mem (piIntegralAdeles_le_integralAfter (𝓞 E) E n δ₀ S hγu) hx
        convert this using 1
        abel
      obtain ⟨k₀, hk₀, hγk⟩ := htors j γ hmem
      refine ⟨k₀, hk₀, fun k hk hιk ↦ ?_⟩
      rw [hrep, ← hγ]
      exact (M k).smul_mem (⟨e', (Valuation.mem_valuationSubring_iff v _).2 he'.le⟩ :
        v.valuationSubring) ((W.mem_jetMultiples_iff v ι).2
          (hF.exists_map_jetSeries_translate_eq_prod_pow_mul_of_dvd ι h hd hsq hiso hδ hγk hk
            hιk a))
    choose k₀ hk₀ hmem using hgen
    refine ⟨∏ j, k₀ j, ?_, fun k hk hιk ↦ ?_⟩
    · rw [Nat.cast_prod, map_prod, norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ hk₀ j
    · rw [← integralVacuum_def, hexp, map_sum]
      refine sum_mem fun j _ ↦ ?_
      rw [map_smul]
      exact (M k).smul_mem (⟨e j, (Valuation.mem_valuationSubring_iff v _).2 (he j)⟩ :
        v.valuationSubring)
          (hmem j k ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hk) hιk)
  | zero => exact ⟨1, by simp, fun k _ _ ↦ zero_mem _⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨k₁, hk₁, hg⟩ := hg
    obtain ⟨k₂, hk₂, hg'⟩ := hg'
    exact ⟨k₁ * k₂, by rw [Nat.cast_mul, map_mul, norm_mul, hk₁, hk₂, one_mul],
      fun k hk hιk ↦ add_mem (hg k (dvd_of_mul_right_dvd hk) hιk)
        (hg' k (dvd_of_mul_left_dvd hk) hιk)⟩
  | smul r g _ hg =>
    obtain ⟨k₀, hk₀, hg⟩ := hg
    exact ⟨k₀, hk₀, fun k hk hιk ↦ (M k).smul_mem r (hg k hk hιk)⟩

end Resolution

end TauCeti.WeilData
