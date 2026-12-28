/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.MeasureTheory.Group.OpenSubgroup.FiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The adelic Weil representation on the vacuum projections and the finite part

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, let `s` be signs on a finite set `n`, and let `ω_V` be the adelic Weil representation of
`G(s)` on the space of data `𝒮(V)` (`TauCeti.WeilData.dataWeilRep`). Write `ϱ_f` for the finite
Heisenberg operators, `vac` for the vacuum, `P^S` for the vacuum projection above a set `S` of
finite places (`TauCeti.WeilData.projOn`), `pr_∞` for the real projection, `𝒮_f(V)` for the
finite part, `Δ_f` for the finite multiplier, `Ôⁿ` for the integral vectors and `K₀` for the
integral subgroup of the finite unitary group `G_f`. An element `g ∈ G_f` acts as `(1, g) ∈ G(s)`.

`ω_V(g)` moves the finite Heisenberg operators: `ω_V(g) ϱ_f(z) = ϱ_f(g_f z) ω_V(g)`
(`TauCeti.WeilData.dataWeilRep_finHeisenbergOp`). If `g_w` is integral at every place `w ∈ S`,
then `g_f` permutes the integral vectors above `S ∪ conj S` averaged by `P^S`, so `ω_V(g)` commutes
with `P^S`. If `g ∈ G_f` is `1` outside `S ∪ conj S`, then on the image of `P^S` the compression
`P^S ω_V(g)` is computed through the vacuum: it is the scalar `(conj Δ_f(g))⁻¹ = Δ_f(g⁻¹)⁻¹`. If
moreover `g ∈ K₀`, then `ω_V(g)` itself acts trivially on the image of `P^S`.

Averaging over `y ∈ Ôⁿ` gives `ω_V(g) vac = Δ_f(g) · ∫_{Ôⁿ} ϱ_f(g y) vac`, and the integrand only
depends on the class of `y` modulo `Ôⁿ ∩ g⁻¹Ôⁿ`, so
`ω_V(g) vac = (Δ_f(g) / |Δ_f(g)|²) · Σ_q ϱ_f(g y_q) vac` over representatives `y_q` of
`Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`. Hence `𝒮_f(V)` is stable under `G_f`, its vectors are fixed by a
neighbourhood of `1` in `G_f`, and a vector of `𝒮_f(V)` fixed by every `ϱ_f(g y)`, `y ∈ Ôⁿ`, is a
multiple of `ω_V(g) vac`.

## Main results

* `TauCeti.WeilData.dataWeilRep_projOn`: `ω_V(g) P^S = P^S ω_V(g)` if `g_w ∈ GL_n(𝒪_w)` for
  every `w ∈ S`.
* `TauCeti.WeilData.finHeisenbergOp_projectPlaces_smul_dataWeilRep`: if `P^S f = f`, then
  `ω_V(g) f` is fixed by `ϱ_f` of `g_f y` cut to `S ∪ conj S`, for every `y ∈ Ôⁿ`.
* `TauCeti.WeilData.selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero`: for vacua `f`, `f′`
  above `A` with `⟨ϱ_f(e) ω_V(γ) f, ω_V(γ′) f′⟩ ≠ 0`, `ψ₀(e* y′) = 1` for the cut `y′` to
  `A ∪ conj A` of every `y` with `γ_f⁻¹ y` and `γ′_f⁻¹ y` integral.
* `TauCeti.WeilData.projOn_dataWeilRep_ofFinite`: if `g ∈ G_f` is `1` outside `S ∪ conj S` and
  `P^S f = f`, then `P^S ω_V(g) f = (conj Δ_f(g))⁻¹ · f`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_eq_self`: if moreover `g ∈ K₀`, then `ω_V(g) f = f`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup`:
  `K₀` fixes the vacuum.
* `TauCeti.WeilData.dataWeilRep_ofFinite_dataVacuum_eq_finsum`: `ω_V(g) vac` as a sum over
  `Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`.
* `TauCeti.WeilData.exists_dataWeilRep_ofFinite_dataVacuum_eq_sum`: `ω_V(g) vac` as a nonzero
  multiple of the sum over any finite family of representatives of `g Ôⁿ` modulo `Ôⁿ`.
* `TauCeti.WeilData.mem_map_piIntegralAdeles_iff_selfDualAddChar`: for `g ∈ G_f`, the unitary
  translate `g Ôⁿ` is self-dual under `TauCeti.WeilData.selfDualAddChar`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_dataVacuum_eq_finsum_units_smul`: the same sum with the
  representatives multiplied by a unit of `Ô`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum`:
  `ω_V(g) (ϱ_f(x) (c • vac))` as `Δ_f(g⁻¹)⁻¹ • ϱ_f(g x) (Σ_q ϱ_f(g (r q)) (c • vac))`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_mem_finitePart`,
  `TauCeti.WeilData.eventually_dataWeilRep_ofFinite_eq_self`,
  `TauCeti.WeilData.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum`: `𝒮_f(V)` is stable under
  `G_f`, its vectors are smooth, and the vectors fixed by `ϱ_f(g Ôⁿ)` are multiples of
  `ω_V(g) vac`.

## Attribution

Ported from `New.Space.omega_projOn`, `New.Space.projOn_omega`,
`New.Space.omega_eq_self_of_mem_stdLevel`, `New.Space.omega_vacElem_sum`,
`New.Space.omega_mem_finitePart`, `New.Space.exists_eq_smul_omega_vacElem` and
`New.Space.eventually_omega_eq_self`, with their auxiliary lemmas, in
`src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `ω` integral at `S` commutes with `P^S`
through the component of `g` on `S ∪ conj S`; here through the cut of `g_f` along `S ∪ conj S`
(`TauCeti.finiteAdelicUnitaryGroup.cut`), and the sum over the cosets is computed with
`MeasureTheory.card_smul_setIntegral_eq_measureReal_smul_sum`.

`dataWeilRep_ofFinite_dataVacuum_eq_finsum_units_smul` is adapted from
`New.Space.finsum_finHeisenbergOp_unit_smul` in `src/Lib/Weil/DualPair/GaloisLaw.lean` of the
community Riemann Hypothesis repository at the same commit.

`exists_dataWeilRep_ofFinite_dataVacuum_eq_sum` and `mem_map_piIntegralAdeles_iff_selfDualAddChar`
are adapted from `New.Seesaw.exists_omega_vacElem_eq_sum` and
`New.Seesaw.mem_map_stdLattice_iff_selfDualAddChar` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`finHeisenbergOp_projectPlaces_smul_dataWeilRep` is adapted from
`New.SiegelWeil.finHeisenbergOp_omega_of_projOn` in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean`
of the community Riemann Hypothesis repository at the same commit, and
`selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero` from a step of
`New.SiegelWeil.exists_dualDatum` in the same file, generalized to two vacua.

`dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum` is adapted from
`New.Parameters.omega_finHeisenbergOp_intVacuum` in
`grh/src/New/Derivatives/Vacuum/JetIntegrality.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from the integral vacuum to any scalar multiple `c • W.dataVacuum s`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix Filter Topology
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-! ### `ω_V` and the vacuum projections -/

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- **`ω_V` commutes with the vacuum projections at integral places**: if `g_w ∈ GL_n(𝒪_w)` for
every `w ∈ S`, then `ω_V(g) P^S = P^S ω_V(g)`. -/
theorem dataWeilRep_projOn {S : Set (HeightOneSpectrum (𝓞 E))} {g : adelicUnitaryGroup E s}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n S)
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.projOn s S f) = W.projOn s S (W.dataWeilRep s h₄ h₇ g f) := by
  -- on the vectors above `T = S ∪ conj S`, `g_f` acts as an element `k` of `K₀`
  obtain ⟨k, hk, hmove⟩ :=
    finiteAdelicUnitaryGroup.exists_mem_smul_projectPlaces_eq_of_mem_integralOn hg
  set T := S ∪ conjPlace ⁻¹' S with hTdef
  -- `k` preserves `Ôⁿ` and the measure
  have hpre : (k • · : (n → 𝔸ᶠ[E]) → n → 𝔸ᶠ[E]) ⁻¹' (Ôⁿ : Set (n → 𝔸ᶠ[E])) = Ôⁿ := by
    ext y
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe,
      ← finiteAdelicUnitaryGroup.mem_comap_piIntegralAdeles_iff,
      comap_piIntegralAdeles_eq_of_mem_range_integralGL
        (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk)]
  have hmp := finiteAdelicUnitaryGroup.measurePreserving_smul k (finiteVectorMeasure (𝓞 E) E n)
  rw [W.map_projOn (W.dataWeilRep s h₄ h₇ g), projOn_apply, ← hTdef]
  simp_rw [dataWeilRep_finHeisenbergOp, hmove]
  -- `y ↦ k y` is a homeomorphism, with inverse `y ↦ k⁻¹ y`
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb
    (Homeomorph.smul (α := n → 𝔸ᶠ[E]) (k : GL n 𝔸ᶠ[E])).measurableEmbedding
    (fun y ↦ W.finHeisenbergOp s (projectPlaces T y) (W.dataWeilRep s h₄ h₇ g f)) _

/-- **Moved vacua are fixed by moved integral vectors**: if `P^S f = f`, then for every `g ∈ G(s)`
and every integral vector `y`, `ω_V(g) f` is fixed by `ϱ_f` of `g_f y` cut to `S ∪ conj S`. -/
theorem finHeisenbergOp_projectPlaces_smul_dataWeilRep {S : Set (HeightOneSpectrum (𝓞 E))}
    {f : W.spaceOfData s} (hf : W.projOn s S f = f) (g : adelicUnitaryGroup E s) {y : n → 𝔸ᶠ[E]}
    (hy : y ∈ Ôⁿ) :
    W.finHeisenbergOp s
        (projectPlaces (S ∪ conjPlace ⁻¹' S) (adelicUnitaryGroup.finitePart E s g • y))
        (W.dataWeilRep s h₄ h₇ g f) =
      W.dataWeilRep s h₄ h₇ g f := by
  have h_fix : W.finHeisenbergOp s (projectPlaces (S ∪ conjPlace ⁻¹' S) y) f = f := by
    rw [← hf, W.finHeisenbergOp_projOn hy]
  conv_rhs => rw [← h_fix]
  rw [dataWeilRep_finHeisenbergOp, projectPlaces_eq_smul, projectPlaces_eq_smul,
    Subgroup.smul_def, Subgroup.smul_def, Units.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
    Matrix.smul_eq_mulVec, Matrix.mulVec_smul]

/-- **Heisenberg characters at a nonzero coefficient of moved vacua.** Let `P^A f = f`,
`P^A f′ = f′` and `⟨ϱ_f(e) ω_V(γ) f, ω_V(γ′) f′⟩ ≠ 0`. If `γ_f⁻¹ y` and `γ′_f⁻¹ y` are integral,
then `ψ₀(e* y′) = 1` for `y′` the vector `y` cut to `A ∪ conj A`. -/
theorem selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero
    {A : Set (HeightOneSpectrum (𝓞 E))} {f f' : W.spaceOfData s} (hf : W.projOn s A f = f)
    (hf' : W.projOn s A f' = f') {γ γ' : adelicUnitaryGroup E s} {e : n → 𝔸ᶠ[E]}
    (h_ne : ReproducingModel.innerSL (W.finHeisenbergOp s e (W.dataWeilRep s h₄ h₇ γ f))
      (W.dataWeilRep s h₄ h₇ γ' f') ≠ 0)
    {y : n → 𝔸ᶠ[E]} (hy : (adelicUnitaryGroup.finitePart E s γ)⁻¹ • y ∈ Ôⁿ)
    (hy' : (adelicUnitaryGroup.finitePart E s γ')⁻¹ • y ∈ Ôⁿ) :
    W.selfDualAddChar (star e ⬝ᵥ projectPlaces (A ∪ conjPlace ⁻¹' A) y) = 1 := by
  have h := W.finHeisenbergOp_projectPlaces_smul_dataWeilRep h₄ h₇ hf γ hy
  have h' := W.finHeisenbergOp_projectPlaces_smul_dataWeilRep h₄ h₇ hf' γ' hy'
  rw [smul_inv_smul] at h h'
  exact W.selfDualAddChar_eq_one_of_innerSL_ne_zero h h' h_ne

/-- If `g ∈ G_f` is `1` outside `S ∪ conj S`, then `P^S ω_V(g) vac = (conj Δ_f(g))⁻¹ · vac`. -/
theorem projOn_dataWeilRep_ofFinite_dataVacuum {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S)) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
      (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹ • W.dataVacuum s := by
  classical
  set T := S ∪ conjPlace ⁻¹' S
  -- `g` is integral off `T`, so `P^{Tᶜ}` fixes `u`
  have hcompl : W.projOn s Tᶜ
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) := by
    rw [← dataWeilRep_projOn, projOn_dataVacuum]
    refine finiteAdelicUnitaryGroup.mem_integralOn_iff.2 fun w hw ↦ ?_
    rw [adelicUnitaryGroup.finitePart_ofFinite,
      finiteAdelicUnitaryGroup.mem_supportedOn_iff.1 hg w hw]
    exact one_mem _
  -- `g` commutes with `pr_∞`, which fixes the vacuum
  have hreal : W.projReal s (W.projOn s S
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))) =
        W.projOn s S
          (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) := by
    rw [projReal_projOn, projReal_apply, ← dataWeilRep_ofFinite_realIntegrated, ← projReal_apply,
      projReal_dataVacuum]
  have huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' Set.univ =
      (S ∪ Tᶜ) ∪ conjPlace ⁻¹' (S ∪ Tᶜ) := by
    ext w
    simp only [T, Set.mem_union, Set.mem_univ, Set.mem_preimage, Set.mem_compl_iff,
      conjPlace_conjPlace, true_or, true_iff]
    tauto
  have h := W.innerSL_dataVacuum_smul_dataVacuum
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))
  rw [innerSL_dataVacuum_dataWeilRep_dataVacuum, weilMultiplier_ofFinite, projOn_congr W huniv,
    projOn_union, hcompl, hreal] at h
  exact h.symm

/-- **The action on the image of a vacuum projection**: if `g ∈ G_f` is `1` outside `S ∪ conj S`
and `P^S f = f`, then `P^S ω_V(g) f = (conj Δ_f(g))⁻¹ · f`, where `conj Δ_f(g) = Δ_f(g⁻¹)`. -/
theorem projOn_dataWeilRep_ofFinite {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {f : W.spaceOfData s} (hf : W.projOn s S f = f) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) =
      (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹ • f := by
  classical
  set T := S ∪ conjPlace ⁻¹' S
  set c := (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹
  refine sub_eq_zero.1 (W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero hf
    (L := W.projOn s S ∘L W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) -
      c • ContinuousLinearMap.id ℂ _) fun P y hy ↦ ?_)
  -- `g` is `1` above the places where `y` is not zero
  have hgy : g • y = y := by
    have hy' : (1 - indicatorOne (K := E) T) • y = y := by
      rw [sub_smul, one_smul, ← projectPlaces_eq_smul, hy, sub_zero]
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec,
      ← finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hg, ← hy',
      (isIdempotentElem_indicatorOne (K := E) T).val_cutGL_mulVec_one_sub_smul]
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero,
    dataWeilRep_ofFinite_realIntegrated, dataWeilRep_finHeisenbergOp,
    adelicUnitaryGroup.finitePart_ofFinite, hgy, projOn_realIntegrated,
    W.projOn_finHeisenbergOp_of_projectPlaces_eq_zero hy,
    projOn_dataWeilRep_ofFinite_dataVacuum W h₄ h₇ hg, map_smul, map_smul]

/-- **Integral elements act trivially on the image of a vacuum projection**: if `g ∈ K₀` is `1`
outside `S ∪ conj S` and `P^S f = f`, then `ω_V(g) f = f`. -/
theorem dataWeilRep_ofFinite_eq_self {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    (hk : g ∈ integralAdelicUnitaryGroup E n) {f : W.spaceOfData s} (hf : W.projOn s S f = f) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f = f := by
  have hint : adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) ∈
      finiteAdelicUnitaryGroup.integralOn E n S := by
    rw [adelicUnitaryGroup.finitePart_ofFinite]
    exact finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S hk
  calc W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f
      = W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.projOn s S f) := by rw [hf]
    _ = W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) :=
        W.dataWeilRep_projOn h₄ h₇ hint f
    _ = f := by
        rw [W.projOn_dataWeilRep_ofFinite h₄ h₇ hg hf, W.finMultiplier_eq_one_of_mem hk, map_one,
          inv_one, one_smul]

/-- **`K₀` fixes the vacuum**: `ω_V(g) vac = vac` for `g ∈ K₀`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_self_of_mem_integralAdelicUnitaryGroup
    {g : finiteAdelicUnitaryGroup E n} (hg : g ∈ integralAdelicUnitaryGroup E n) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) = W.dataVacuum s :=
  W.dataWeilRep_ofFinite_eq_self h₄ h₇ (S := Set.univ)
    (by simp only [Set.preimage_univ, Set.union_self,
      finiteAdelicUnitaryGroup.supportedOn_univ, Subgroup.mem_top]) hg W.projOn_dataVacuum

/-! ### The moved vacuum -/

/-- **The moved vacuum as a mean**: `ω_V(g) vac = Δ_f(g) · ∫_{Ôⁿ} ϱ_f(g y) vac dλ(y)` for
`g ∈ G_f`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_integral (g : finiteAdelicUnitaryGroup E n) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) •
        ∫ y in (Ôⁿ : Set (n → 𝔸ᶠ[E])), W.finHeisenbergOp s (g • y) (W.dataVacuum s)
          ∂finiteVectorMeasure (𝓞 E) E n := by
  -- `vac = Δ_f(g) · P^{all} ω_V(g⁻¹) vac`
  have h := W.projOn_dataWeilRep_ofFinite_dataVacuum (s := s) h₄ h₇
    (S := Set.univ) (g := g⁻¹) (by simp)
  rw [Subgroup.coe_inv, finMultiplier_coe_inv, Complex.conj_conj] at h
  have hvac : W.dataVacuum s = W.finMultiplier (g : GL n 𝔸ᶠ[E]) •
      W.projOn s Set.univ (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)
        (W.dataVacuum s)) := by
    rw [h, smul_smul, mul_inv_cancel₀ (W.finMultiplier_ne_zero _), one_smul]
  conv_lhs => rw [hvac]
  rw [map_smul, W.map_projOn]
  congr 1
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun y _ ↦ ?_
  rw [Set.univ_union, projectPlaces_univ, dataWeilRep_finHeisenbergOp,
    adelicUnitaryGroup.finitePart_ofFinite, map_inv, dataWeilRep_dataWeilRep_inv]

/-- **The moved vacuum as a sum over a finite quotient**: for `g ∈ G_f` and representatives
`r q ∈ Ôⁿ` of the classes `q ∈ Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`,
`ω_V(g) vac = (Δ_f(g) / |Δ_f(g)|²) · Σ_q ϱ_f(g (r q)) vac`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_finsum (g : finiteAdelicUnitaryGroup E n)
    {r : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ → Ôⁿ}
    (hr : ∀ q, (r q : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ) = q) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
      (W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
          ((‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ)) •
        ∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s) := by
  have hcard := finiteAdelicUnitaryGroup.natCard_quotient_comap_addSubgroupOf_eq_relIndexLattice g
  generalize hK : (Ôⁿ.comap ((g : GL n 𝔸ᶠ[E]) :
    Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ = K at r hr hcard
  have hmemK (x : Ôⁿ) : x ∈ K ↔ g • (x : n → 𝔸ᶠ[E]) ∈ Ôⁿ := by
    rw [← hK, AddSubgroup.mem_addSubgroupOf,
      finiteAdelicUnitaryGroup.mem_comap_piIntegralAdeles_iff]
  have : Finite (Ôⁿ ⧸ K) :=
    Nat.finite_of_card_ne_zero (hcard ▸ finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g)
  let := Fintype.ofFinite (Ôⁿ ⧸ K)
  -- `ϱ_f(g y) vac` only depends on the class of `y ∈ Ôⁿ` modulo `Ôⁿ ∩ g⁻¹Ôⁿ`
  have hconst (x y : n → 𝔸ᶠ[E]) (hx : x ∈ Ôⁿ) (hy : y ∈ Ôⁿ) (hgy : g • y ∈ Ôⁿ) :
      W.finHeisenbergOp s (g • (x + y)) (W.dataVacuum s) =
        W.finHeisenbergOp s (g • x) (W.dataVacuum s) := by
    have h := congrArg (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g))
      (W.finHeisenbergOp_finHeisenbergOp_of_mem s hx hy
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) (W.dataVacuum s)))
    simp only [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite,
      map_inv, dataWeilRep_dataWeilRep_inv, W.finHeisenbergOp_dataVacuum s hgy] at h
    exact h.symm
  -- the quotient map is locally constant, as `Ôⁿ ∩ g⁻¹Ôⁿ` is the preimage of the open `Ôⁿ`
  -- under the action of `g`, which is that of its coercion to `GL n 𝔸ᶠ[E]`
  have hKset : (K : Set Ôⁿ) = (fun x : Ôⁿ ↦ (g : GL n 𝔸ᶠ[E]) • (x : n → 𝔸ᶠ[E])) ⁻¹' Ôⁿ :=
    Set.ext fun x ↦ by simp only [SetLike.mem_coe, Set.mem_preimage, hmemK, Subgroup.smul_def]
  have hopen : IsOpen (K : Set Ôⁿ) := hKset ▸ (isOpen_piIntegralAdeles _ _ _).preimage
    ((continuous_const_smul (g : GL n 𝔸ᶠ[E])).comp continuous_subtypeVal)
  have hπ : IsLocallyConstant (QuotientAddGroup.mk' K) :=
    (QuotientAddGroup.mk' K).isLocallyConstant_of_isOpen_ker (by rwa [QuotientAddGroup.ker_mk'])
  have hrep (x : Ôⁿ) : W.finHeisenbergOp s (g • (x : n → 𝔸ᶠ[E])) (W.dataVacuum s) =
      W.finHeisenbergOp s (g • (r (QuotientAddGroup.mk' K x) : n → 𝔸ᶠ[E])) (W.dataVacuum s) := by
    have hq : -x + r (QuotientAddGroup.mk' K x) ∈ K := QuotientAddGroup.eq.1 (hr _).symm
    have hq' : g • (-(x : n → 𝔸ᶠ[E]) + r (QuotientAddGroup.mk' K x)) ∈ Ôⁿ := by
      simpa only [AddSubgroup.coe_add, AddSubgroup.coe_neg] using (hmemK _).1 hq
    have h := hconst x (-(x : n → 𝔸ᶠ[E]) + r (QuotientAddGroup.mk' K x)) x.property
      (add_mem (neg_mem x.property) (r _).property) hq'
    rwa [add_neg_cancel_left, eq_comm] at h
  have hsum : Fintype.card (Ôⁿ ⧸ K) • ∫ y in (Ôⁿ : Set (n → 𝔸ᶠ[E])),
        W.finHeisenbergOp s (g • y) (W.dataVacuum s) ∂finiteVectorMeasure (𝓞 E) E n =
      (finiteVectorMeasure (𝓞 E) E n).real (Ôⁿ : Set (n → 𝔸ᶠ[E])) •
        ∑ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s) :=
    card_smul_setIntegral_eq_measureReal_smul_sum (isOpen_piIntegralAdeles _ _ _)
      ((finiteVectorMeasure_piIntegralAdeles _ _ _).trans_ne ENNReal.one_ne_top)
      (QuotientAddGroup.mk'_surjective K) hπ hrep
  rw [measureReal_piIntegralAdeles, one_smul, ← Nat.card_eq_fintype_card, hcard] at hsum
  rw [W.dataWeilRep_ofFinite_dataVacuum_eq_integral h₄ h₇, finsum_eq_sum_of_fintype, ← hsum,
    norm_finMultiplier_sq_eq_relIndexLattice, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Complex.ofReal_natCast, div_mul_cancel₀ _
      (Nat.cast_ne_zero.2 (finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g))]

/-- **The moved vacuum as a sum over representatives of `g Ôⁿ` modulo `Ôⁿ`**: for `g ∈ G_f` and a
finite family `r : R → n → 𝔸ᶠ[E]` of representatives of `g Ôⁿ` modulo `g Ôⁿ ∩ Ôⁿ`, `ω_V(g) vac` is
a nonzero multiple of `∑ a, ϱ_f(r a) vac`. -/
theorem exists_dataWeilRep_ofFinite_dataVacuum_eq_sum (g : finiteAdelicUnitaryGroup E n)
    {R : Type*} [Fintype R] {r : R → n → 𝔸ᶠ[E]}
    (hr_mem : ∀ a : R, r a ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g))
    (hr_rep : ∀ z ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g),
      ∃! a : R, z - r a ∈ Ôⁿ) :
    ∃ c ≠ (0 : ℂ),
      W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
        c • ∑ a : R, W.finHeisenbergOp s (r a) (W.dataVacuum s) := by
  let K : AddSubgroup Ôⁿ := (Ôⁿ.comap ((g : GL n 𝔸ᶠ[E]) :
    Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ
  have hpre (a : R) : ∃ x : Ôⁿ, g • (x : n → 𝔸ᶠ[E]) = r a := by
    obtain ⟨x, hx, hgx⟩ := hr_mem a
    exact ⟨⟨x, hx⟩, hgx⟩
  choose x hx using hpre
  have hclass (a : R) (z : Ôⁿ) :
      (x a : Ôⁿ ⧸ K) = z ↔ g • (z : n → 𝔸ᶠ[E]) - r a ∈ Ôⁿ := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf,
      finiteAdelicUnitaryGroup.mem_comap_piIntegralAdeles_iff, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, smul_add, smul_neg, hx, neg_add_eq_sub]
  have hbij : Function.Bijective fun a : R ↦ (x a : Ôⁿ ⧸ K) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    simpa only [hclass] using hr_rep (g • (z : n → 𝔸ᶠ[E])) ⟨z, z.property, rfl⟩
  let e : R ≃ Ôⁿ ⧸ K := Equiv.ofBijective _ hbij
  refine ⟨W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ),
    div_ne_zero (W.finMultiplier_ne_zero _) (by simp [W.finMultiplier_ne_zero]), ?_⟩
  rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g (r := fun q ↦ x (e.symm q))
    (fun q ↦ e.apply_symm_apply q), ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  simp only [Equiv.symm_apply_apply, hx]

omit h₄ h₇ in
/-- **Unimodularity of unitary translates of `Ôⁿ`**: for `g ∈ G_f`, the lattice `g Ôⁿ` is its own
dual under `TauCeti.WeilData.selfDualAddChar`. -/
theorem mem_map_piIntegralAdeles_iff_selfDualAddChar (g : finiteAdelicUnitaryGroup E n)
    {w : n → 𝔸ᶠ[E]} :
    w ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔
      ∀ x ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g),
        W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸ᶠ[E], g • v = w := MulAction.surjective g w
  have hg_mul : ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᴴ *
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property)
  have hdot (y : n → 𝔸ᶠ[E]) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hg_mul, one_mulVec]
  have hsymm (a b : n → 𝔸ᶠ[E]) :
      W.selfDualAddChar (star a ⬝ᵥ b) = 1 ↔ W.selfDualAddChar (star b ⬝ᵥ a) = 1 := by
    rw [← star_star b, star_dotProduct_star, W.selfDualAddChar_star, AddChar.map_neg_eq_inv,
      inv_eq_one, star_star]
  have hmem : g • v ∈ Ôⁿ.map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔ v ∈ Ôⁿ :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [hmem, ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff]
  constructor
  · rintro hv _ ⟨y, hy, rfl⟩
    rw [DistribSMul.toAddMonoidHom_apply, hdot, hsymm]
    exact hv y hy
  · intro hv y hy
    rw [← hsymm, ← hdot y]
    exact hv (g • y) ⟨y, hy, rfl⟩

/-- **The moved vacuum as a sum over scaled representatives**: for `g ∈ G_f`, a unit `a` of `Ô`,
and representatives `r q ∈ Ôⁿ` of the classes `q ∈ Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`,
`ω_V(g) vac = (Δ_f(g) / |Δ_f(g)|²) · Σ_q ϱ_f(g (a (r q))) vac`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_finsum_units_smul (g : finiteAdelicUnitaryGroup E n)
    (a : (integralAdeles (𝓞 E) E)ˣ)
    {r : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ → Ôⁿ}
    (hr : ∀ q, (r q : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ) = q) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
      (W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
          ((‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ)) •
        ∑ᶠ q, W.finHeisenbergOp s (g • a • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s) := by
  let K := (Ôⁿ.comap ((g : GL n 𝔸ᶠ[E]) :
    Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ
  -- multiplication by `a` is an automorphism of `Ôⁿ` that keeps `Ôⁿ ∩ g⁻¹Ôⁿ`
  let e : Ôⁿ ≃+ Ôⁿ :=
    { toFun x := ⟨a • (x : n → 𝔸ᶠ[E]), (a.smul_mem_piIntegralAdeles_iff _).2 x.property⟩
      invFun x := ⟨a⁻¹ • (x : n → 𝔸ᶠ[E]), (a⁻¹.smul_mem_piIntegralAdeles_iff _).2 x.property⟩
      left_inv x := Subtype.ext (inv_smul_smul a _)
      right_inv x := Subtype.ext (smul_inv_smul a _)
      map_add' x y := Subtype.ext (smul_add a _ _) }
  have he (x : Ôⁿ) : (e x : n → 𝔸ᶠ[E]) = a • (x : n → 𝔸ᶠ[E]) := rfl
  have hmem (x : Ôⁿ) : e x ∈ K ↔ x ∈ K := by
    have hcomm : g • a • (x : n → 𝔸ᶠ[E]) = a • g • (x : n → 𝔸ᶠ[E]) := by
      simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Subalgebra.smul_def,
        mulVec_smul]
    simp only [K, AddSubgroup.mem_addSubgroupOf, he,
      finiteAdelicUnitaryGroup.mem_comap_piIntegralAdeles_iff, hcomm,
      a.smul_mem_piIntegralAdeles_iff]
  have hK : K.map (e : Ôⁿ →+ Ôⁿ) = K := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm x, (hmem _).1 (by rwa [e.apply_symm_apply]),
      e.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hmem y).2 hy
  -- so it permutes the classes, and `a (r q)` represents the image of the class `q`
  let π : Ôⁿ ⧸ K ≃+ Ôⁿ ⧸ K := QuotientAddGroup.congr K K e hK
  have hπ (q : Ôⁿ ⧸ K) : (e (r q) : Ôⁿ ⧸ K) = π q := by
    conv_rhs => rw [← hr q]
    exact (QuotientAddGroup.congr_mk K K e hK (r q)).symm
  rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g (r := fun q ↦ e (r (π.symm q)))
    fun q ↦ by rw [hπ, π.apply_symm_apply], ← finsum_comp_equiv π.toEquiv]
  refine congrArg _ (finsum_congr fun q ↦ ?_)
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, π.symm_apply_apply, he]

/-- **The Weil operator on a Heisenberg translate of a scaled vacuum**: for `g ∈ G_f`,
`x ∈ 𝔸_fⁿ`, `c ∈ ℂ`, and representatives `r q ∈ Ôⁿ` of the classes `q ∈ Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`,
`ω_V(g) (ϱ_f(x) (c • vac)) = Δ_f(g⁻¹)⁻¹ • ϱ_f(g x) (Σ_q ϱ_f(g (r q)) (c • vac))`. -/
theorem dataWeilRep_ofFinite_finHeisenbergOp_smul_dataVacuum_eq_finsum
    (g : finiteAdelicUnitaryGroup E n) (x : n → 𝔸ᶠ[E]) (c : ℂ)
    {r : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ → Ôⁿ}
    (hr : ∀ q, (r q : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ) = q) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (c • W.dataVacuum s)) =
      (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ •
        W.finHeisenbergOp s (g • x)
          (∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (c • W.dataVacuum s)) := by
  have hcoeff : W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ) =
      (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ := by
    rw [W.inv_finMultiplier_coe_inv, W.norm_finMultiplier_sq_eq_relIndexLattice,
      Complex.ofReal_natCast]
  calc W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s x (c • W.dataVacuum s))
      = W.finHeisenbergOp s (g • x)
          (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (c • W.dataVacuum s)) := by
        rw [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite]
    _ = W.finHeisenbergOp s (g • x)
          (c • ((W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ •
            ∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s))) := by
        rw [map_smul, W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g hr, hcoeff]
    _ = (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ • W.finHeisenbergOp s (g • x)
          (c • ∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s)) := by
        rw [smul_comm c, map_smul]
    _ = (W.finMultiplier (g : GL n 𝔸ᶠ[E])⁻¹)⁻¹ • W.finHeisenbergOp s (g • x)
          (∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (c • W.dataVacuum s)) := by
        congr 2
        simp only [smul_finsum, map_smul]

/-! ### The finite part -/

/-- **The finite part is stable under `G_f`**: `ω_V(g) f ∈ 𝒮_f(V)` for `g ∈ G_f` and
`f ∈ 𝒮_f(V)`. -/
theorem dataWeilRep_ofFinite_mem_finitePart (g : finiteAdelicUnitaryGroup E n)
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈ W.finitePart s := by
  classical
  -- `ω_V(g) vac` is a finite combination of translates of the vacuum
  have hvac : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) ∈
      W.finitePart s := by
    rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g (r := Quotient.out)
      fun q ↦ Quotient.out_eq q]
    exact Submodule.smul_mem _ _ (finsum_induction (· ∈ W.finitePart s) (zero_mem _)
      (fun _ _ ↦ add_mem) fun q ↦ W.finHeisenbergOp_vacuum_mem_finitePart s _)
  rw [finitePart_def] at hf
  refine Submodule.span_le (p := (W.finitePart s).comap
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)).toLinearMap)
    |>.2 (Set.range_subset_iff.2 fun z ↦ ?_) hf
  simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    dataWeilRep_finHeisenbergOp]
  exact W.finHeisenbergOp_mem_finitePart s _ hvac

/-- **The vectors of the finite part are smooth**: for `f ∈ 𝒮_f(V)`, `ω_V(k) f = f` for all `k`
in a neighbourhood of `1` in `G_f`. -/
theorem eventually_dataWeilRep_ofFinite_eq_self {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    ∀ᶠ k in 𝓝 (1 : finiteAdelicUnitaryGroup E n),
      W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s k) f = f := by
  rw [finitePart_def] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    -- near `1`, `k ∈ K₀` fixes the vacuum and `ϱ_f(k z) vac = ϱ_f(z) vac`
    have hcont : Continuous fun k : finiteAdelicUnitaryGroup E n ↦ k • z := by
      refine ((adelicUnitaryGroup.continuous_ofFinite (E := E) s).smul
        (continuous_const (y := z))).congr fun k ↦ ?_
      rw [Pi.smul_apply', adelicUnitaryGroup.smul_finite_def,
        adelicUnitaryGroup.finitePart_ofFinite]
    have hloc := (W.isLocallyConstant_finHeisenbergOp_dataVacuum s).comp_continuous hcont
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hloc 1,
      (isOpen_integralAdelicUnitaryGroup E n).mem_nhds (one_mem _)] with k hkz hk
    rw [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite,
      W.dataWeilRep_ofFinite_eq_self h₄ h₇
        (S := Set.univ) (g := k) (by simp) hk
        W.projOn_dataVacuum]
    simpa using hkz
  | zero => exact Eventually.of_forall fun _ ↦ map_zero _
  | add f g _ _ hf hg =>
    filter_upwards [hf, hg] with k hkf hkg
    rw [map_add, hkf, hkg]
  | smul a f _ hf =>
    filter_upwards [hf] with k hk
    rw [map_smul, hk]

/-- **Vectors fixed by a moved lattice are multiples of the moved vacuum**: if `f ∈ 𝒮_f(V)` is
fixed by `ϱ_f(g y)` for every `y ∈ Ôⁿ`, where `g ∈ G_f`, then `f = c · ω_V(g) vac` for some
`c ∈ ℂ`. -/
theorem exists_eq_smul_dataWeilRep_ofFinite_dataVacuum {g : finiteAdelicUnitaryGroup E n}
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s)
    (hfix : ∀ y ∈ Ôⁿ, W.finHeisenbergOp s (g • y) f = f) :
    ∃ c : ℂ,
      f = c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) := by
  -- `ω_V(g⁻¹) f` is fixed by `Ôⁿ` and by `pr_∞`, hence a multiple of the vacuum
  have hfin : W.projOn s Set.univ
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f) =
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f := by
    refine W.map_projOn_eq_const (.id ℂ _) fun y hy ↦ ?_
    rw [Set.univ_union, projectPlaces_univ, ContinuousLinearMap.id_apply]
    have h := congrArg (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)) (hfix y hy)
    rwa [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite, inv_smul_smul] at h
  have hreal := W.projReal_eq_self_of_mem_finitePart s
    (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ g⁻¹ hf)
  have hvac := W.innerSL_dataVacuum_smul_dataVacuum
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f)
  rw [hfin, hreal] at hvac
  refine ⟨ReproducingModel.innerSL (W.dataVacuum s)
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f), ?_⟩
  rw [← map_smul, hvac, map_inv, dataWeilRep_dataWeilRep_inv]

end TauCeti.WeilData
