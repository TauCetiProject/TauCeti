/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization

/-!
# Pseudolocality of pseudodifferential operators

Let `a` be a symbol of order `m` on `ℝⁿ` with compact spatial support, acting as the bounded
operator `Op(a) : H^t → H^{t - m}` on the Bessel-potential spaces `H^t = H^{t,2}(ℝⁿ; V)`
(`TauCeti.Symbol.quantizeSobolev`). Regularity of a distribution `v ∈ H^t` near a set `K` is
measured with cutoffs: `v` is `H^s` near `K` when `χ v ∈ H^s` for a compactly supported Schwartz
function `χ` equal to `1` on a neighbourhood of `K`.

A pseudodifferential operator is *pseudolocal*: near every point, `Op(a) v` is as regular as `v`,
up to the `m` derivatives that `Op(a)` loses. Its kernel is singular only on the diagonal, so
`Op(a)` creates no new singularities and does not move the existing ones. Since a
distribution lying in every `H^s` is a smooth function, `Op(a)` does not enlarge the singular
support. This file proves these statements on the Bessel-potential spaces:

* `TauCeti.Symbol.memSobolev_toDistr_quantizeSobolev_of_memSobolev_smulLeftCLM`: **locality**.
  If the symbol `c` vanishes at positions outside `K`, `χ = 1` on a neighbourhood of `K` and
  `χ v ∈ H^s`, then `Op(c) v ∈ H^{s - m}`, however irregular `v` is away from `K`.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_quantizeSobolev_of_memSobolev_smulLeftCLM`:
  **pseudolocality**. If `χ = 1` on a neighbourhood of the support of `ψ` and `χ v ∈ H^s`, then
  `ψ Op(a) v ∈ H^{s - m}`: if `v` is `H^s` near a point, then `Op(a) v` is `H^{s - m}` near it.
* `TauCeti.Symbol.exists_norm_smulLeftCLM_quantizeSobolev_le`: the corresponding estimate
  `‖ψ Op(a) v‖_{H^{t - m}} ≤ C (‖χ v‖_{H^t} + ‖v‖_{H^r})` on `H^t`, for every `r ≤ t`.
* `TauCeti.Symbol.exists_contDiff_smulLeftCLM_quantizeSobolev_of_forall_memSobolev`: if `χ v`
  lies in every `H^s`, then `ψ Op(a) v` is a smooth function. So `Op(a) v` is smooth wherever `v`
  is.

**Separated cutoffs.** If the compactly supported Schwartz functions `ψ` and `χ` have disjoint
supports, the operator `v ↦ ψ Op(a) (χ v)` sees only the part of the kernel of `Op(a)` away from
the diagonal, so it maps every `H^s` into every `H^t`. The bound is uniform over symbols with
bounded seminorms:

* `TauCeti.Symbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le`: **uniform
  pseudolocality**. For a family of symbols `a i` with every seminorm bounded uniformly in `i`,
  the operators `ψ Op(a i) χ : H^s → H^t` have norms bounded uniformly in `i`, for all real `s`
  and `t`. This is what makes the parts of local parametrices away from their localization
  harmless uniformly in a parameter, for instance in the spectral parameter of a resolvent.
* `TauCeti.Symbol.exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le`,
  `TauCeti.Symbol.quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial`: the same operators as
  quantizations of symbols of arbitrarily low order, the remainders `R_N(ψ a i, χ)` of the
  composition expansion of `(ψ a i) # χ`, with uniformly bounded Sobolev norms. On Schwartz
  functions `Op(R_N(ψ a, χ)) v = ψ Op(a) (χ v)`.

The qualitative statement for a single symbol, that `ψ Op(a) χ` is the quantization of a smoothing
symbol, is the case of the identity change of coordinates of
`TauCeti.Symbol.exists_isSmoothing_smul_quantizeSchwartzValue_comp_eq`.

## Proof outline

Locality modulo smoothing operators
(`TauCeti.Symbol.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add`)
writes `Op(c) v = Op(c) (χ v) + Op(e) v` with `e` smoothing. The first term lies in `H^{s - m}`
since `χ v ∈ H^s`, and the second one in every `H^r`. For pseudolocality, multiplication by `ψ`
is the quantization of the symbol `ψ(x)`, so `ψ Op(a) = Op(ψ # a)` by the composition theorem,
and `ψ # a = ψ a` vanishes at positions outside the support of `ψ`.

For separated cutoffs, `ψ Op(a) χ = Op((ψ a) # χ)`, and `(ψ a) # χ = R_N(ψ a, χ)`
(`TauCeti.Symbol.coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder`) is a symbol of
order `m - N` whose seminorms are bounded by those of `a`
(`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`). The operator norm of its quantization
`H^s → H^{s - m + N}` is bounded by finitely many of its seminorms
(`TauCeti.Symbol.exists_norm_quantizeSobolev_le_sum_seminorm`), and `N` is taken so large that
`s - m + N ≥ t`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators are pseudolocal).
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 8.
-/

public section

noncomputable section

open scoped SchwartzMap BesselPotentialSpace ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Locality.** Let the symbol `c` with compact spatial support vanish at positions outside `K`,
and let the compactly supported Schwartz function `χ` equal `1` on a neighbourhood of `K`. If
`χ v ∈ H^s` for some `v ∈ H^t`, then `Op(c) v ∈ H^{s - m}`. -/
theorem memSobolev_toDistr_quantizeSobolev_of_memSobolev_smulLeftCLM {c : Symbol n V W m}
    (hc : c.HasCompactSpatialSupport) {K : Set (CoordinateSpace n)}
    (hcK : ∀ x ∉ K, ∀ ξ, c.coefficient (x, ξ) = 0) {χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχ : HasCompactSupport χ) (hχK : ∀ᶠ x in 𝓝ˢ K, χ x = 1) {s t : ℝ}
    {v : H^{t}(CoordinateSpace n, V)}
    (hv : (BesselPotentialSpace.smulLeftCLM t χ v).toDistr.MemSobolev s 2) :
    (c.quantizeSobolev hc t v).toDistr.MemSobolev (s - m) 2 := by
  obtain ⟨e, he, hsm, hdec⟩ :=
    exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_smulLeftCLM_add hc hcK hχ
      hχK
  rw [hdec t v, toDistr_quantizeSobolev_congr rfl hc hc (v := hv.toBesselPotentialSpace)
    hv.toBesselPotentialSpace_toDistr.symm]
  exact (BesselPotentialSpace.memSobolev_toDistr _).add
    (hsm.memSobolev_toDistr_quantizeSobolev he t _ v)

/-- **Pseudolocality.** Let `a` be a symbol of order `m` with compact spatial support, and let the
compactly supported Schwartz function `χ` equal `1` on a neighbourhood of the support of `ψ`. If
`χ v ∈ H^s` for some `v ∈ H^t`, then `ψ Op(a) v ∈ H^{s - m}`: where `v` is `H^s`, `Op(a) v` is
`H^{s - m}`. -/
theorem memSobolev_smulLeftCLM_quantizeSobolev_of_memSobolev_smulLeftCLM {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ψ χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport χ)
    (hχψ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), χ x = 1) {s t : ℝ} {v : H^{t}(CoordinateSpace n, V)}
    (hv : (BesselPotentialSpace.smulLeftCLM t χ v).toDistr.MemSobolev s 2) :
    (BesselPotentialSpace.smulLeftCLM (t - m) ψ (a.quantizeSobolev ha t v)).toDistr.MemSobolev
      (s - m) 2 := by
  have hψ : HasCompactSupport ψ :=
    hχ.of_forall_mem_support_eq_one fun x hx ↦ hχψ.self_of_nhdsSet x (subset_tsupport ψ hx)
  have hF := hasCompactSpatialSupport_ofSpatial_smul_id (V := W) hψ
  -- `ψ Op(a) = Op(ψ # a)`, and `ψ # a` vanishes outside the support of `ψ`.
  have h := memSobolev_toDistr_quantizeSobolev_of_memSobolev_smulLeftCLM (hF.sharp ha)
    (fun _ hx ↦ coefficient_ofSpatial_smul_id_sharp_eq_zero_of_notMem_tsupport ha hx) hχ hχψ hv
  rw [BesselPotentialSpace.toDistr_smulLeftCLM]
  rwa [← smulLeftCLM_toDistr_quantizeSobolev ha hF, zero_add] at h

/-- **The pseudolocal estimate.** Let `a` be a symbol of order `m` with compact spatial support,
and let the Schwartz function `χ` equal `1` on a neighbourhood of the support of `ψ`. For all real
`r ≤ t` there is a constant `C` with `‖ψ Op(a) v‖_{H^{t - m}} ≤ C (‖χ v‖_{H^t} + ‖v‖_{H^r})` for
every `v ∈ H^t`. -/
theorem exists_norm_smulLeftCLM_quantizeSobolev_le {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ψ χ : 𝓢(CoordinateSpace n, ℂ)}
    (hχψ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), χ x = 1) {r t : ℝ} (hrt : r ≤ t) :
    ∃ C, ∀ v : H^{t}(CoordinateSpace n, V),
      ‖BesselPotentialSpace.smulLeftCLM (t - m) ψ (a.quantizeSobolev ha t v)‖ ≤
        C * (‖BesselPotentialSpace.smulLeftCLM t χ v‖ +
          ‖BesselPotentialSpace.inclusion hrt v‖) := by
  obtain ⟨U, hU, hψU, hUχ⟩ := eventually_nhdsSet_iff_exists.1 hχψ
  -- `χ` tends to `0` at infinity, so `χ = 1` only on a compact set, which contains `tsupport ψ`.
  obtain ⟨K, hK, hKχ⟩ :=
    Filter.mem_cocompact.1 (χ.tendsto_cocompact.eventually (eventually_ne_nhds zero_ne_one))
  have hψ : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) fun x hx ↦
    by_contra fun hxK ↦ hKχ hxK (hUχ x (hψU hx))
  -- Replace `χ` by a compactly supported cutoff `η` with `χ η = η`.
  obtain ⟨η, hη, hηU, hηψ⟩ := hψ.isCompact.exists_schwartzMap_cutoff hU hψU
  have hχη : (χ : CoordinateSpace n → ℂ) * η = η := funext fun x ↦ by
    by_cases hx : x ∈ tsupport η
    · simp [hUχ x (hηU hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hc := ha.smulLeft (ψ.smooth ⊤)
  -- `ψ a` vanishes at positions outside the support of `ψ`.
  obtain ⟨C, hC⟩ := exists_norm_quantizeSobolev_le_smulLeftCLM hc
    (fun x hx ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) hη hηψ hrt
  set M := ‖(BesselPotentialSpace.smulLeftCLM t η : H^{t}(CoordinateSpace n, V) →L[ℂ] _)‖
  refine ⟨|C| * (M + 1), fun v ↦ ?_⟩
  have hηv : ‖BesselPotentialSpace.smulLeftCLM t η v‖ ≤
      M * ‖BesselPotentialSpace.smulLeftCLM t χ v‖ := by
    have h : BesselPotentialSpace.smulLeftCLM t η v =
        BesselPotentialSpace.smulLeftCLM t η (BesselPotentialSpace.smulLeftCLM t χ v) :=
      BesselPotentialSpace.ext (by simp [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        χ.hasTemperateGrowth η.hasTemperateGrowth, hχη])
    rw [h]
    exact ContinuousLinearMap.le_opNorm _ _
  rw [← ContinuousLinearMap.comp_apply,
    smulLeftCLM_comp_quantizeSobolev_eq_quantizeSobolev_smulLeft ha hψ, mul_assoc]
  refine (hC v).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)))
  nlinarith [norm_nonneg (BesselPotentialSpace.smulLeftCLM t χ v),
    norm_nonneg (BesselPotentialSpace.inclusion hrt v), norm_nonneg
      (BesselPotentialSpace.smulLeftCLM t η : H^{t}(CoordinateSpace n, V) →L[ℂ] _)]

/-- **Pseudodifferential operators do not enlarge the singular support.** Let `a` have compact
spatial support, and let the compactly supported Schwartz function `χ` equal `1` on a neighbourhood
of the support of `ψ`. If `χ v` lies in every `H^s`, then `ψ Op(a) v` is a smooth function `g`: it
pairs with every Schwartz function `φ` as `∫ φ • g`. -/
theorem exists_contDiff_smulLeftCLM_quantizeSobolev_of_forall_memSobolev {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ψ χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport χ)
    (hχψ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), χ x = 1) {t : ℝ} {v : H^{t}(CoordinateSpace n, V)}
    (hv : ∀ s, (BesselPotentialSpace.smulLeftCLM t χ v).toDistr.MemSobolev s 2) :
    ∃ g : CoordinateSpace n → W, ContDiff ℝ ∞ g ∧ ∀ φ : 𝓢(CoordinateSpace n, ℂ),
      (BesselPotentialSpace.smulLeftCLM (t - m) ψ (a.quantizeSobolev ha t v)).toDistr φ =
        ∫ x, φ x • g x :=
  TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev fun s ↦ by
    simpa using memSobolev_smulLeftCLM_quantizeSobolev_of_memSobolev_smulLeftCLM ha hχ hχψ
      (hv (s + m))

/-! ### Cutoffs with separated supports -/

section Separated

variable {ψ χ : 𝓢(CoordinateSpace n, ℂ)}

/-- **The separated composition `(ψ a) # χ` as a symbol of low order, uniformly.** Let `ψ` and `χ`
be compactly supported Schwartz functions with disjoint supports, and let `a i` be a family of
symbols of order `m` with every seminorm bounded uniformly in `i`. For every `N`, the remainders
`R_N(ψ a i, χ)` of the composition expansion, symbols of order `m - N` whose coefficients are those
of `(ψ a i) # χ` (`TauCeti.Symbol.coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder`), have
compact spatial support, and their quantizations `H^s → H^{s - m + N}` have operator norms
bounded uniformly in `i`. -/
theorem exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le {ι : Type*}
    {a : ι → Symbol n V W m}
    (ha : ∀ K α β, BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (a i)))
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ)
    (hψχ : Disjoint (tsupport ψ) (tsupport χ)) (N : ℕ) (s : ℝ) :
    ∃ C, ∀ i, ∃ hc : ((smulLeft (ψ.smooth ⊤) (a i)).sharpRemainder _
        (hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ) N).HasCompactSpatialSupport,
      ‖quantizeSobolev _ hc s‖ ≤ C := by
  have hb := hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ
  set b := ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) ((χ.smooth ⊤).smul contDiff_const)
  set c := fun i ↦ (smulLeft (ψ.smooth ⊤) (a i)).sharpRemainder b hb N
  -- The remainders vanish at the positions outside the support of `ψ`, like `ψ a i`, since they
  -- are the compositions `(ψ a i) # χ`.
  set K : TopologicalSpace.Compacts (CoordinateSpace n) := ⟨tsupport ψ, hψ⟩
  have hcK (i : ι) : ∀ x ∉ K, ∀ ξ, (c i).coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
    rw [← coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder (a i) (ψ.smooth ⊤)
      (χ.smooth ⊤) hb hψχ N, coefficient_sharp_of_coefficient_eq_smul
        (a := smulLeft (ψ.smooth ⊤) (a i)) (t := 0) hb
        (fun η ↦ by simp [image_eq_zero_of_notMem_tsupport hx]), zero_smul]
  have hc (i : ι) : (c i).HasCompactSpatialSupport :=
    hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, hcK i⟩
  -- Their seminorms are bounded uniformly in `i`.
  obtain ⟨u, D, hD, hop⟩ :=
    exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W) (m := m + 0 - N) K s
  choose M hM using fun α : List (Fin n) ↦ bddAbove_seminorm_sharpRemainder
    (fun K ↦ bddAbove_seminorm_smulLeft (ha K) (ψ.smooth ⊤)) hb N K α []
  exact ⟨D * ∑ α ∈ u, M α, fun i ↦ ⟨hc i, (hop _ (hc i) (hcK i)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hM α ⟨i, rfl⟩) hD)⟩⟩

/-- **The separated composition on Schwartz functions.** If `ψ` and `χ` have disjoint supports,
the remainder `R_N(ψ a, χ)` of the composition expansion of `(ψ a) # χ` quantizes to
`ψ Op(a) χ`: for Schwartz functions `v` and `w` with `w = χ v`,
`Op(R_N(ψ a, χ)) v = ψ Op(a) w`. -/
theorem quantizeSchwartzValue_sharpRemainder_smulLeft_ofSpatial (a : Symbol n V W m)
    (hχ : HasCompactSupport χ) (hψχ : Disjoint (tsupport ψ) (tsupport χ)) (N : ℕ)
    {v w : 𝓢(CoordinateSpace n, V)} (hw : ∀ x, w x = χ x • v x) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((smulLeft (ψ.smooth ⊤) a).sharpRemainder _
        (hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ) N).coefficient v x =
      ψ x • quantizeSchwartzValue a.coefficient w x := by
  have hb := hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ
  rw [quantizeSchwartzValue_congr_left (b := ((smulLeft (ψ.smooth ⊤) a).sharp _ hb).coefficient)
      (fun ξ ↦ congrFun (coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder a (ψ.smooth ⊤)
        (χ.smooth ⊤) hb hψχ N).symm (x, ξ)) v,
    quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue, quantizeSchwartzValue_smulLeft]
  -- `Op(χ) v` is multiplication by `χ`, which is `w`.
  congr 2
  ext y
  rw [HasCompactSupport.toSchwartzMap_toFun, quantizeSchwartzValue_ofSpatial, hw]
  simp

/-- **Uniform pseudolocality.** Let `ψ` and `χ` be compactly supported Schwartz functions with
disjoint supports, and let `a i` be a family of symbols of order `m` with every seminorm bounded
uniformly in `i`. Then for all real `s` and `t` the operators `v ↦ ψ Op(a i) (χ v)` map `H^s` into
`H^t`, with operator norms bounded uniformly in `i`: there are bounded operators
`T i : H^s → H^t` with `‖T i‖ ≤ C` and `T i v = Op(ψ a i) (χ v)` as tempered distributions.

The operator `ψ Op(a i) χ` is the quantization of `(ψ a i) # χ`, which is the remainder of its
composition expansion after any number `N` of terms
(`TauCeti.Symbol.coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder`), a symbol of order
`m - N` whose seminorms are controlled by those of `a i`. -/
theorem exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le {ι : Type*}
    {a : ι → Symbol n V W m}
    (ha : ∀ K α β, BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (a i)))
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ)
    (hψχ : Disjoint (tsupport ψ) (tsupport χ)) (s t : ℝ) :
    ∃ C, ∀ i, ∃ T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{t}(CoordinateSpace n, W), ‖T‖ ≤ C ∧
      ∀ v, (T v).toDistr = ((smulLeft (ψ.smooth ⊤) (a i)).quantizeSobolev
        (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ (a i)) s
          (BesselPotentialSpace.smulLeftCLM s χ v)).toDistr := by
  have hb := hasCompactSpatialSupport_ofSpatial_smul_id (V := V) hχ
  obtain ⟨N, hN⟩ := exists_nat_ge (t - s + m)
  have hst : t ≤ s - (m + 0 - N) := by linarith
  obtain ⟨C, hC⟩ :=
    exists_norm_quantizeSobolev_sharpRemainder_smulLeft_ofSpatial_le ha hψ hχ hψχ N s
  choose hc hCi using hC
  set E := ‖(BesselPotentialSpace.inclusion hst : H^{s - (m + 0 - N)}(CoordinateSpace n, W) →L[ℂ]
    H^{t}(CoordinateSpace n, W))‖
  refine ⟨E * C, fun i ↦ ⟨BesselPotentialSpace.inclusion hst ∘L quantizeSobolev _ (hc i) s,
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hCi i) (norm_nonneg _)), fun v ↦ ?_⟩⟩
  -- `Op(R_N) = Op((ψ a i) # χ) = Op(ψ a i) ∘ Op(χ)`, and `Op(χ)` is multiplication by `χ`.
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    toDistr_quantizeSobolev_congr (coefficient_smulLeft_sharp_ofSpatial_eq_sharpRemainder (a i)
      (ψ.smooth ⊤) (χ.smooth ⊤) hb hψχ N).symm (hc i)
      ((hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ (a i)).sharp hb) rfl,
    toDistr_quantizeSobolev_sharp (hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ (a i)) hb]
  exact toDistr_quantizeSobolev_congr rfl _ _ (toDistr_quantizeSobolev_ofSpatial_smul_id χ hb s v)

end Separated

end Symbol

end TauCeti
