/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.GaloisScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Lines
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Galois conjugation of jets

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, `𝒮(V)` the space of data of rank `#n`,
`θ` a continuous linear form on it and `J_a(f) = W.jetSeries θ a f` the jet series of `f` at
scale `a`. Let `σ` be a ring endomorphism of `ℂ` and `e` a permutation of the variables.

A `σ`-semilinear map `L` of `𝒮(V)` **conjugates jets** (`TauCeti.WeilData.IsJetConjugation`) from
the scale `a` to the scale `t`, scaling the finite translations by `b`, if it scales the finite
translations by `b` (`TauCeti.WeilData.ScalesTranslations`) and, for every `f` in the finite part,
applying `σ` to the coefficients of `J_a(f)` gives `J_t(L f)` with the variables renamed by `e`.

The first two results assume that the signs are all `+1` and that `θ` is a theta functional of the
rational vectors of a framed hermitian space `V`.

* `TauCeti.WeilData.map_selfDualAddChar_of_map_jetSeries`: let `n` be nonempty, `a ≠ 0`, and `F ≠ 0`
  and `F'` in the finite part. If `σ` maps the jets at scale `a` of the finite translates
  `ϱ(finVec x) F` to those at scale `t` of the `ϱ(finVec (b x)) F'`, with the variables renamed by
  `e`, then `σ(ψ₀(z)) = ψ₀(b * star b * z)` for every finite adele `z`.
* `TauCeti.WeilData.exists_isJetConjugation`: let `t ≠ 0` and `F'` in the finite part, let the
  translates of `F` span the finite part, and let `σ` map their jets as above. If
  `σ(ψ₀(z)) = ψ₀(b * star b * z)` for every `z`, some `σ`-semilinear map conjugates jets.
* `TauCeti.WeilData.IsJetConjugation.apply_dataHeisenbergRep_finVec`: such a map conjugates the
  theta values at finite points, `θ(ϱ(finVec (b x)) L f) = σ (θ(ϱ(finVec x) f))`.

The first proof compares `x` with `x + y` for a small unit `y` that fixes `F` and `F'`: the
Heisenberg relation `ϱ(x) ϱ(y) = β_f(x, y) ϱ(x + y)` turns the hypothesis into
`σ(β_f(x, y)) = β_f(b x, b y)`. The map of the second is a left inverse of the injective map
`f ↦ J_t(f)` on the finite part (`TauCeti.WeilData.eq_zero_of_jetSeries_eq_zero`), composed with
`f ↦ σ(J_a(f))`.

Such a map transfers theta values and jets of vectors of the finite part to their conjugates under
`σ`. That `σ` maps the jets of the translates of `F` to those of the translates of `F'` is taken as
a hypothesis.

## Provenance

Adapted from `New.Parameters.IsJetConjugation`, `New.Space.map_selfDualAddChar_of_isJetConjugate`,
`New.Parameters.exists_isJetConjugation` and `New.Parameters.IsJetConjugation.map_apply_finVec` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the translates come from the fixed
parameters; here they are hypotheses, for any Weil data.
-/

public section

noncomputable section

open NumberField MeasureTheory IsDedekindDomain
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

variable [DecidableEq (InfinitePlace E)]

/-- A `σ`-semilinear map `L` of the space of data **conjugates jets** from the scale `a` to the
scale `t`, with the variables renamed by `e`, if it scales the finite translations by `b` and, for
every `f` in the finite part, applying `σ` to the coefficients of `J_a(f)` gives `J_t(L f)` with
the variables renamed by `e`. -/
structure IsJetConjugation (s : n → ℤˣ) (θ : W.spaceOfData s →L[ℂ] ℂ) (σ : ℂ →+* ℂ)
    (e : InfinitePlace E × n ≃ InfinitePlace E × n) (a t : ℂ) (b : 𝔸ᶠ[E])
    (L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s) : Prop where
  /-- `L` scales the finite translations by `b`. -/
  scalesTranslations : W.ScalesTranslations s σ b L
  /-- On the finite part, `σ` maps the jets of `f` at scale `a` to those of `L f` at scale `t`. -/
  map_jetSeries {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    MvPowerSeries.map σ (W.jetSeries θ a f) = MvPowerSeries.rename e (W.jetSeries θ t (L f))

variable {W}

section Construction

variable {V : FramedHermitianSpace E (1 : n → ℤˣ)}
  {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
  [MeasurableAdd (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)]
  [IsFiniteMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}

/-- On the finite part, `f ↦ J_a(f)` is injective for `a ≠ 0`. -/
private theorem jetSeries_ne_zero (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ)
    {a : ℂ} (ha : a ≠ 0) {f : W.spaceOfData 1} (hf : f ∈ W.finitePart 1) (hf0 : f ≠ 0) :
    W.jetSeries θ a f ≠ 0 :=
  fun h ↦ hf0 (W.eq_zero_of_jetSeries_eq_zero V hθ (W.projReal_eq_self_of_mem_finitePart 1 hf) ha h)

omit [DecidableEq (InfinitePlace E)] in
/-- A unit `y₀` of the finite adeles such that translating by `y₀` at the coordinate `i` fixes `F`
and translating by `b y₀` there fixes `F'`, for `F` and `F'` in the finite part. -/
private theorem exists_isUnit_star_fixed {F F' : W.spaceOfData 1} (hF : F ∈ W.finitePart 1)
    (hF' : F' ∈ W.finitePart 1) (i : n) (b : 𝔸ᶠ[E]) :
    ∃ y₀ : 𝔸ᶠ[E], IsUnit (star y₀) ∧
      W.dataHeisenbergRep 1 (W.finVec (Pi.single i y₀)) F = F ∧
      W.dataHeisenbergRep 1 (W.finVec (b • Pi.single i y₀)) F' = F' := by
  have hU : {y : 𝔸ᶠ[E] | W.dataHeisenbergRep 1 (W.finVec (Pi.single i y)) F = F ∧
      W.dataHeisenbergRep 1 (W.finVec (b • Pi.single i y)) F' = F'} ∈ nhds 0 := by
    have h₁ := ((isLocallyConstant_dataHeisenbergRep_finVec W hF).comp_continuous
      (continuous_single i)).eventually_eq 0
    have h₂ := ((isLocallyConstant_dataHeisenbergRep_finVec W hF').comp_continuous
      ((continuous_single i).const_smul b : Continuous fun y ↦ b • Pi.single i y)).eventually_eq 0
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    simp only [Function.comp_apply, Pi.smul_apply, Pi.single_zero, smul_zero, finVec_zero,
      HeisenbergDatum.Representation.zero_apply] at hy₁ hy₂
    exact ⟨hy₁, hy₂⟩
  -- The neighbourhood contains `t Ô` for some finite idele `t`, hence `t` itself.
  obtain ⟨t, htU⟩ := FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero hU
  refine ⟨t, t.isUnit.star, htU ?_⟩
  rw [SetLike.mem_coe, FiniteAdeleRing.mem_finiteAdelicIdeal_iff t rfl, Units.inv_mul]
  exact one_mem _

/-- **The Galois law of the self-dual character from jets.** Let the signs be all `+1` and `θ` a
theta functional of the rational vectors of `V`. Let `F ≠ 0` and `F'` lie in the finite
part, `a ≠ 0`, and suppose that for every finite `x`, applying `σ` to the coefficients of the jet
series of `ϱ(finVec x) F` at scale `a` gives that of `ϱ(finVec (b x)) F'` at scale `t`, with the
variables renamed by `e`. If `n` is nonempty, then `σ(ψ₀(z)) = ψ₀(b * star b * z)` for every finite
adele `z`. -/
theorem map_selfDualAddChar_of_map_jetSeries
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {σ : ℂ →+* ℂ}
    {e : InfinitePlace E × n ≃ InfinitePlace E × n} {a t : ℂ} (ha : a ≠ 0) {b : 𝔸ᶠ[E]}
    {F F' : W.spaceOfData 1} (hF : F ∈ W.finitePart 1) (hF' : F' ∈ W.finitePart 1)
    (hF0 : F ≠ 0) (i : n)
    (hconj : ∀ x : n → 𝔸ᶠ[E], MvPowerSeries.map σ
      (W.jetSeries θ a (W.dataHeisenbergRep 1 (W.finVec x) F)) =
        MvPowerSeries.rename e (W.jetSeries θ t (W.dataHeisenbergRep 1 (W.finVec (b • x)) F')))
    (z : 𝔸ᶠ[E]) : σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z) := by
  obtain ⟨y₀, hy₀, hy₁, hy₂⟩ := exists_isUnit_star_fixed hF hF' i b
  -- Compare the hypothesis at `x` and at `x + y`, with `x = w` at `i`.
  set w : 𝔸ᶠ[E] := hy₀.unit⁻¹ * (algebraMap E 𝔸ᶠ[E] 2 * z)
  set x : n → 𝔸ᶠ[E] := Pi.single i w
  set y : n → 𝔸ᶠ[E] := Pi.single i y₀
  have hz : algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star y ⬝ᵥ x) = z := by
    simp only [x, y, w, Pi.star_single, single_dotProduct, Pi.single_eq_same, ← mul_assoc,
      IsUnit.mul_val_inv, one_mul, ← map_mul, inv_mul_cancel₀ (two_ne_zero' E), map_one]
  have hy₁' : W.dataHeisenbergRep 1 (W.finVec y) F = F := hy₁
  have hy₂' : W.dataHeisenbergRep 1 (W.finVec (b • y)) F' = F' := hy₂
  have hJ := hconj (x + y)
  have hx := hconj x
  rw [← hy₁', dataHeisenbergRep_finVec_dataHeisenbergRep_finVec] at hx
  rw [← hy₂', dataHeisenbergRep_finVec_dataHeisenbergRep_finVec, ← smul_add] at hx
  -- A coefficient of the jet series of `ϱ(finVec (x + y)) F` that does not vanish.
  obtain ⟨μ, hμ⟩ : ∃ μ, MvPowerSeries.coeff μ
      (W.jetSeries θ a (W.dataHeisenbergRep 1 (W.finVec (x + y)) F)) ≠ 0 := by
    by_contra! h
    refine jetSeries_ne_zero hθ ha (W.dataHeisenbergRep_finVec_mem_finitePart 1 _ hF) ?_
      (MvPowerSeries.ext h)
    rwa [Ne, ← norm_eq_zero, HeisenbergDatum.Representation.norm_apply, norm_eq_zero]
  have h₁ := congrArg (MvPowerSeries.coeff μ) hJ
  have h₂ := congrArg (MvPowerSeries.coeff μ) hx
  simp only [map_smul, MvPowerSeries.coeff_map, smul_eq_mul, map_mul] at h₁ h₂
  rw [← h₁] at h₂
  have h₃ := mul_right_cancel₀ ((map_ne_zero σ).2 hμ) h₂
  rwa [finiteDatum_apply, hz, finiteDatum_smul_smul, hz] at h₃

/-- **Galois conjugation of jets.** Let the signs be all `+1` and `θ` a theta functional of the
rational vectors of `V`. Let `t ≠ 0`, let `F'` lie in the finite part, let the finite
translates `ϱ(finVec x) F` span the finite part, and let `σ(ψ₀(z)) = ψ₀(b * star b * z)` for every
finite adele `z`. If, for every finite `x`, applying `σ` to the coefficients of the jet series of
`ϱ(finVec x) F` at scale `a` gives that of `ϱ(finVec (b x)) F'` at scale `t` with the variables
renamed by `e`, then some `σ`-semilinear map conjugates jets from the scale `a` to the scale `t`,
scaling the finite translations by `b`. -/
theorem exists_isJetConjugation
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) {σ : ℂ →+* ℂ}
    {e : InfinitePlace E × n ≃ InfinitePlace E × n} {a t : ℂ} (ht : t ≠ 0) {b : 𝔸ᶠ[E]}
    {F F' : W.spaceOfData 1} (hF' : F' ∈ W.finitePart 1)
    (hspan : W.finitePart 1 ≤ Submodule.span ℂ
      (Set.range fun x : n → 𝔸ᶠ[E] ↦ W.dataHeisenbergRep 1 (W.finVec x) F))
    (hχ : ∀ z, σ (W.selfDualAddChar z) = W.selfDualAddChar (b * star b * z))
    (hconj : ∀ x : n → 𝔸ᶠ[E], MvPowerSeries.map σ
      (W.jetSeries θ a (W.dataHeisenbergRep 1 (W.finVec x) F)) =
        MvPowerSeries.rename e (W.jetSeries θ t (W.dataHeisenbergRep 1 (W.finVec (b • x)) F'))) :
    ∃ L : W.spaceOfData 1 →ₛₗ[σ] W.spaceOfData 1, W.IsJetConjugation 1 θ σ e a t b L := by
  -- On the finite part, `f ↦ J_t(f)` with the variables renamed is injective.
  let R : W.finitePart 1 →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ :=
    ((MvPowerSeries.rename e).toLinearMap ∘ₗ W.jetSeries θ t).domRestrict (W.finitePart 1)
  have hR : LinearMap.ker R = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f hf ↦ ?_
    by_contra h
    refine jetSeries_ne_zero hθ ht f.property (fun h' ↦ h (Subtype.ext h')) ?_
    have hinj : Function.Injective (MvPowerSeries.rename (R := ℂ) e) := by
      simpa using MvPowerSeries.rename_injective (R := ℂ) e.toEmbedding
    exact hinj (by simpa [R] using hf)
  -- `f ↦ σ(J_a(f))` is `σ`-semilinear.
  let C : W.spaceOfData 1 →ₛₗ[σ] MvPowerSeries (InfinitePlace E × n) ℂ :=
    { toFun := fun f ↦ MvPowerSeries.map σ (W.jetSeries θ a f)
      map_add' := by simp
      map_smul' := fun c f ↦ by ext μ; simp [MvPowerSeries.coeff_map] }
  let L : W.spaceOfData 1 →ₛₗ[σ] W.spaceOfData 1 := (W.finitePart 1).subtype ∘ₛₗ R.leftInverse ∘ₛₗ C
  have hL (x : n → 𝔸ᶠ[E]) : L (W.dataHeisenbergRep 1 (W.finVec x) F) =
      W.dataHeisenbergRep 1 (W.finVec (b • x)) F' := by
    have h : C (W.dataHeisenbergRep 1 (W.finVec x) F) =
        R ⟨_, W.dataHeisenbergRep_finVec_mem_finitePart 1 (b • x) hF'⟩ := hconj x
    simp only [L, LinearMap.comp_apply, h, LinearMap.leftInverse_apply_of_inj hR,
      Submodule.subtype_apply]
  -- Both laws hold on the translates of `F`, hence on their span.
  have key {f : W.spaceOfData 1} (hf : f ∈ Submodule.span ℂ
      (Set.range fun x : n → 𝔸ᶠ[E] ↦ W.dataHeisenbergRep 1 (W.finVec x) F)) :
      (∀ x, L (W.dataHeisenbergRep 1 (W.finVec x) f) =
        W.dataHeisenbergRep 1 (W.finVec (b • x)) (L f)) ∧
      MvPowerSeries.map σ (W.jetSeries θ a f) =
        MvPowerSeries.rename e (W.jetSeries θ t (L f)) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, rfl⟩ := hf
      refine ⟨fun x ↦ ?_, by rw [hL]; exact hconj w⟩
      rw [dataHeisenbergRep_finVec_dataHeisenbergRep_finVec, map_smulₛₗ, hL, hL,
        dataHeisenbergRep_finVec_dataHeisenbergRep_finVec, smul_add, finiteDatum_apply, hχ,
        finiteDatum_smul_smul]
    | zero => simp
    | add f g _ _ hf hg =>
      exact ⟨fun x ↦ by simp only [map_add, hf.1, hg.1], by simp only [map_add, hf.2, hg.2]⟩
    | smul c f _ hf =>
      refine ⟨fun x ↦ by simp only [map_smul, map_smulₛₗ, hf.1], ?_⟩
      rw [map_smulₛₗ L, map_smul (W.jetSeries θ t), map_smul (MvPowerSeries.rename (R := ℂ) e),
        ← hf.2]
      exact C.map_smulₛₗ c f
  exact ⟨L, { map_selfDualAddChar := hχ
              mapsTo_finitePart := fun f _ ↦ (R.leftInverse (C f)).property
              map_dataHeisenbergRep_finVec := fun hf x ↦ (key (hspan hf)).1 x },
    fun hf ↦ (key (hspan hf)).2⟩

end Construction

variable {s : n → ℤˣ} {θ : W.spaceOfData s →L[ℂ] ℂ} {σ : ℂ →+* ℂ}
  {e : InfinitePlace E × n ≃ InfinitePlace E × n} {a t : ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

/-- **A conjugation of jets conjugates the theta values at finite points**: for `f` in the finite
part, `θ(ϱ(finVec (b x)) L f) = σ (θ(ϱ(finVec x) f))`. -/
theorem IsJetConjugation.apply_dataHeisenbergRep_finVec (hL : W.IsJetConjugation s θ σ e a t b L)
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) (x : n → 𝔸ᶠ[E]) :
    θ (W.dataHeisenbergRep s (W.finVec (b • x)) (L f)) =
      σ (θ (W.dataHeisenbergRep s (W.finVec x) f)) := by
  have hg := W.dataHeisenbergRep_finVec_mem_finitePart s x hf
  have h := congrArg MvPowerSeries.constantCoeff (hL.map_jetSeries hg)
  rw [hL.scalesTranslations.map_dataHeisenbergRep_finVec hf] at h
  have hLg := W.dataHeisenbergRep_finVec_mem_finitePart s (b • x)
    (hL.scalesTranslations.mapsTo_finitePart hf)
  simp only [MvPowerSeries.constantCoeff_rename, constantCoeff_jetSeries,
    W.projReal_eq_self_of_mem_finitePart s hLg] at h
  rw [← h, MvPowerSeries.constantCoeff_map, constantCoeff_jetSeries,
    W.projReal_eq_self_of_mem_finitePart s hg]

end TauCeti.WeilData
