/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding.Bounded
import TauCeti.Analysis.Sobolev.BesselPotential.FractionalLeibniz
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import TauCeti.MeasureTheory.Function.Lp.Closed

/-!
# Products in Bessel-potential spaces of real order above `n / p`

Let `E` be a real inner product space of dimension `n`, let `1 < p < ∞` and let `s` be a real
order with `s p > n`. This file proves that the Bessel-potential space `H^{s,p}(E)` is closed under
pointwise products of vector-valued functions: if `F` is a finite-dimensional complex normed
space, `G` a complex Banach space, `K` a complex Hilbert space, `B : F →L[ℂ] G →L[ℂ] K` is complex
bilinear, and `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)` are `Lᵖ` functions, then
`x ↦ B (u x) (v x)` is again an `Lᵖ` function in `H^{s,p}(E, K)`
(`TemperedDistribution.MemSobolev.exists_memSobolev_complexBilin`). The product is a bounded
bilinear map `H^{s,p}(E, F) × H^{s,p}(E, G) → H^{s,p}(E, K)`
(`BesselPotentialSpace.complexBilinOfFinrankLtL`), so that

`‖B (u, v)‖_{H^{s,p}} ≤ C ‖u‖_{H^{s,p}} ‖v‖_{H^{s,p}}`.

For `B` the multiplication of `ℂ` this is the algebra property of `H^{s,p}(E)`, for every order
`s > n / p`. This includes the orders `0 < s < 1`, which satisfy `s p > n` only for `p > n`.

## The argument

On Schwartz functions `f : E → ℂ` and `g : E → K`, the fractional Leibniz rule
(`TauCeti.exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le`) gives

`‖J^s (f g)‖_p ≤ C (‖f‖_∞ ‖J^s g‖_p + ‖J^s f‖_p ‖g‖_∞)`,

and the embedding `H^{s,p} ⊆ L^∞` (`SchwartzMap.exists_eLpNorm_top_le`) bounds both suprema by the
`H^{s,p}` norms. So the product of Schwartz functions is bounded bilinear for the `H^{s,p}` norms,
and extends by density of the Schwartz functions (`LinearMap.extendOfNorm`, once in each
argument) to a bounded bilinear map. The pointwise product relation is closed in `Lᵖ`
(`TauCeti.isClosed_setOf_ae_eq_apply_apply`), so the extension is the pointwise product
everywhere. A general complex bilinear `B` is a finite sum of such scalar products, through the
coordinates of a basis of `F`.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39.
-/

public section

noncomputable section

open MeasureTheory Module TauCeti SchwartzMap
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

/-- An order `s` with `s p > n`, where `n` is the dimension of `E`, is positive. -/
theorem TauCeti.pos_of_finrank_lt_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℝ}
    {p : ℝ≥0} (hsp : (finrank ℝ E : ℝ) < s * p) : 0 < s :=
  pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hsp) p.coe_nonneg

namespace BesselPotentialSpace

section Scalar

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The product of Schwartz functions is bounded bilinear for the `H^{s,p}` norms, `s p > n`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_pairing_le (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    ∃ C : ℝ≥0, ∀ (f : 𝓢(E, ℂ)) (g : 𝓢(E, G)),
      ‖toBesselPotentialSpaceCLM s p (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f g)‖ ≤
        C * ‖toBesselPotentialSpaceCLM s p f‖ * ‖toBesselPotentialSpaceCLM s p g‖ := by
  obtain ⟨A, hA⟩ := exists_eLpNorm_fourierMultiplierCLM_smulLeftCLM_le (V := E) (F := G)
    (pos_of_finrank_lt_mul hsp) (p := p) (by exact_mod_cast hp) ENNReal.coe_ne_top
  obtain ⟨Bf, hBf⟩ := exists_eLpNorm_top_le (E := E) (F := ℂ) hp hsp
  obtain ⟨Bg, hBg⟩ := exists_eLpNorm_top_le (E := E) (F := G) hp hsp
  refine ⟨A * (Bf + Bg), fun f g ↦ ?_⟩
  have hpair : pairing (ContinuousLinearMap.lsmul ℂ ℂ) f g = smulLeftCLM G (f : E → ℂ) g := by
    ext x
    simp [smulLeftCLM_apply_apply f.hasTemperateGrowth]
  set Jf := eLpNorm (fourierMultiplierCLM ℂ (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f)
    p volume
  set Jg := eLpNorm (fourierMultiplierCLM G (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) g)
    p volume
  have hJf : Jf ≠ ∞ := ((fourierMultiplierCLM ℂ _ f).memLp p volume).eLpNorm_ne_top
  have hJg : Jg ≠ ∞ := ((fourierMultiplierCLM G _ g).memLp p volume).eLpNorm_ne_top
  have key : eLpNorm (fourierMultiplierCLM G (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
      (smulLeftCLM G (f : E → ℂ) g)) p volume ≤ ((A * (Bf + Bg) : ℝ≥0) : ℝ≥0∞) * Jf * Jg :=
    calc _ ≤ A * (eLpNorm f ∞ volume * Jg + Jf * eLpNorm g ∞ volume) := hA f g
      _ ≤ A * (Bf * Jf * Jg + Jf * (Bg * Jg)) := by
          gcongr
          exacts [hBf f, hBg g]
      _ = _ := by
          push_cast
          ring
  rw [norm_toBesselPotentialSpaceCLM_eq_eLpNorm, norm_toBesselPotentialSpaceCLM_eq_eLpNorm,
    norm_toBesselPotentialSpaceCLM_eq_eLpNorm, hpair]
  calc _ ≤ (((A * (Bf + Bg) : ℝ≥0) : ℝ≥0∞) * Jf * Jg).toReal :=
        ENNReal.toReal_mono (by finiteness) key
    _ = _ := by
        simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
        rfl

/-- The product of Schwartz functions extends to a bounded bilinear map
`H^{s,p}(E, ℂ) × H^{s,p}(E, G) → H^{s,p}(E, G)`, `s p > n`. -/
private theorem exists_bilin_toBesselPotentialSpaceCLM_eq (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) :
    ∃ Φ : H^{s, p}(E, ℂ) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, G), ∀ f g,
      Φ (toBesselPotentialSpaceCLM s p f) (toBesselPotentialSpaceCLM s p g) =
        toBesselPotentialSpaceCLM s p (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f g) := by
  obtain ⟨C, hC⟩ := exists_norm_toBesselPotentialSpaceCLM_pairing_le (G := G) hp hsp
  have hdX := denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) s (p := p) ENNReal.coe_ne_top
  have hdY := denseRange_toBesselPotentialSpaceCLM (E := E) (F := G) s (p := p) ENNReal.coe_ne_top
  -- For a Schwartz function `f`, extend `g ↦ f g` from the Schwartz functions to `H^{s,p}`.
  let Ψ (f : 𝓢(E, ℂ)) : H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, G) :=
    ((toBesselPotentialSpaceCLM s p).toLinearMap ∘ₗ
      (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f).toLinearMap).extendOfNorm
        (toBesselPotentialSpaceCLM (F := G) s p).toLinearMap
  have hΨ (f : 𝓢(E, ℂ)) (g : 𝓢(E, G)) : Ψ f (toBesselPotentialSpaceCLM s p g) =
      toBesselPotentialSpaceCLM s p (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f g) :=
    LinearMap.extendOfNorm_eq hdY ⟨_, hC f⟩ g
  have hΨn (f : 𝓢(E, ℂ)) : ‖Ψ f‖ ≤ C * ‖toBesselPotentialSpaceCLM s p f‖ :=
    LinearMap.opNorm_extendOfNorm_le hdY (by positivity) (hC f)
  -- `f ↦ Ψ f` is linear, and extends from the Schwartz functions to `H^{s,p}`.
  let L : 𝓢(E, ℂ) →ₗ[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, G) :=
    { toFun := Ψ
      map_add' f f' := continuousLinearMap_ext ENNReal.coe_ne_top fun g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, hΨ, map_add]
      map_smul' c f := continuousLinearMap_ext ENNReal.coe_ne_top fun g ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, hΨ, map_smul, RingHom.id_apply] }
  refine ⟨L.extendOfNorm (toBesselPotentialSpaceCLM s p).toLinearMap, fun f g ↦ ?_⟩
  have h := LinearMap.extendOfNorm_eq (f := L) hdX ⟨_, hΨn⟩ f
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h]
  exact hΨ f g

/-- The pointwise product of an element of `H^{s,p}(E, ℂ)` and one of `H^{s,p}(E, G)`, `s p > n`,
lies in `H^{s,p}(E, G)`, read through their `Lᵖ` functions. -/
private theorem exists_inclusionLp_ae_eq_smul (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (u : H^{s, p}(E, ℂ)) (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, G), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ inclusionLp (pos_of_finrank_lt_mul hsp).le u x •
        inclusionLp (pos_of_finrank_lt_mul hsp).le v x := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  obtain ⟨Φ, hΦ⟩ := exists_bilin_toBesselPotentialSpaceCLM_eq (G := G) hp hsp
  refine ⟨Φ u v, ?_⟩
  -- The product relation holds on Schwartz functions and is closed.
  refine ((denseRange_toBesselPotentialSpaceCLM s ENNReal.coe_ne_top).prodMap
    (denseRange_toBesselPotentialSpaceCLM s ENNReal.coe_ne_top)).induction_on
      (p := fun uv : H^{s, p}(E, ℂ) × H^{s, p}(E, G) ↦ inclusionLp hs (Φ uv.1 uv.2) =ᵐ[volume]
        fun x ↦ inclusionLp hs uv.1 x • inclusionLp hs uv.2 x) (u, v) ?_ fun fg ↦ ?_
  · exact (isClosed_setOf_ae_eq_apply_apply _ _ _ continuous_smul).preimage
      (((inclusionLp hs).continuous.comp continuous_fst).prodMk
        (((inclusionLp hs).continuous.comp continuous_snd).prodMk
          ((inclusionLp hs).continuous.comp Φ.continuous₂)))
  · obtain ⟨f, g⟩ := fg
    simp only [Prod.map_apply, hΦ, inclusionLp_toBesselPotentialSpaceCLM]
    filter_upwards [(pairing (ContinuousLinearMap.lsmul ℂ ℂ) f g).coeFn_toLp p volume,
      f.coeFn_toLp p volume, g.coeFn_toLp p volume] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, pairing_apply_apply, ContinuousLinearMap.lsmul_apply]

end Scalar

section Bilin

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The products of elements of `H^{s,p}(E, F)` and `H^{s,p}(E, G)`, `s p > n`, lie in
`H^{s,p}(E, K)`, read through their `Lᵖ` functions: in a basis `(e_j)` of `F` with coordinates
`c_j`, `B (u, v) = ∑ⱼ c_j u • B (e_j, v)`. -/
private theorem exists_inclusionLp_ae_eq_complexBilin (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    ∃ w : H^{s, p}(E, K), inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
      fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  set b := Module.finBasis ℂ F
  choose w hw using fun j ↦ exists_inclusionLp_ae_eq_smul (G := K) hp hsp
    (postcomp E s p (b.coord j).toContinuousLinearMap u) (postcomp E s p (B (b j)) v)
  refine ⟨∑ j, w j, ?_⟩
  filter_upwards [coeFn_inclusionLp_sum_ae_eq hs Finset.univ fun j _ ↦ hw j,
    Filter.eventually_all.2 fun j ↦
      (b.coord j).toContinuousLinearMap.coeFn_compLp (inclusionLp hs u),
    Filter.eventually_all.2 fun j ↦ (B (b j)).coeFn_compLp (inclusionLp hs v)] with x hx hu hv
  simp only [inclusionLp_postcomp, hu, hv, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply] at hx
  rw [hx]
  conv_rhs => rw [← b.sum_repr (inclusionLp hs u x)]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]

variable (s) in
/-- **Multiplication in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and
`s p > n`, where `n` is the dimension of `E`. A complex bilinear map `B : F × G → K`, with `F`
finite-dimensional and `K` a Hilbert space, acts on `H^{s,p}(E, F) × H^{s,p}(E, G)` by pointwise
application, `(u, v) ↦ (x ↦ B (u x) (v x))`, as a bounded complex bilinear map into
`H^{s,p}(E, K)`. It is characterized by
`BesselPotentialSpace.coeFn_inclusionLp_complexBilinOfFinrankLtL` and
`BesselPotentialSpace.eq_complexBilinOfFinrankLtL_iff`. -/
def complexBilinOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) : H^{s, p}(E, F) →L[ℂ] H^{s, p}(E, G) →L[ℂ] H^{s, p}(E, K) :=
  ContinuousLinearMap.bilinOfAeEq B (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp (pos_of_finrank_lt_mul hsp).le)
    (inclusionLp_injective (pos_of_finrank_lt_mul hsp).le)
    (exists_inclusionLp_ae_eq_complexBilin hp hsp B)

/-- The `Lᵖ` function of the product `complexBilinOfFinrankLtL s hp hsp B u v` is the pointwise
application of `B` to the `Lᵖ` functions of `u` and `v`. -/
theorem coeFn_inclusionLp_complexBilinOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    inclusionLp (pos_of_finrank_lt_mul hsp).le (complexBilinOfFinrankLtL s hp hsp B u v)
      =ᵐ[volume] fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
        (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) :=
  ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_complexBilin hp hsp B) u v

/-- The product `complexBilinOfFinrankLtL s hp hsp B u v` is the unique element of `H^{s,p}(E, K)`
whose `Lᵖ` function is the pointwise application of `B` to those of `u` and `v`. -/
theorem eq_complexBilinOfFinrankLtL_iff (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    (B : F →L[ℂ] G →L[ℂ] K) {u : H^{s, p}(E, F)} {v : H^{s, p}(E, G)} {w : H^{s, p}(E, K)} :
    w = complexBilinOfFinrankLtL s hp hsp B u v ↔
      inclusionLp (pos_of_finrank_lt_mul hsp).le w =ᵐ[volume]
        fun x ↦ B (inclusionLp (pos_of_finrank_lt_mul hsp).le u x)
          (inclusionLp (pos_of_finrank_lt_mul hsp).le v x) :=
  ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := inclusionLp_injective _)
    (h := exists_inclusionLp_ae_eq_complexBilin hp hsp B)

/-- Exchanging the factors: the product of `v` and `u` for the flipped map `B.flip` is the product
of `u` and `v` for `B`. -/
theorem complexBilinOfFinrankLtL_flip [FiniteDimensional ℂ G] (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{s, p}(E, F))
    (v : H^{s, p}(E, G)) :
    complexBilinOfFinrankLtL s hp hsp B.flip v u = complexBilinOfFinrankLtL s hp hsp B u v :=
  (eq_complexBilinOfFinrankLtL_iff hp hsp B).2 <| by
    simpa using coeFn_inclusionLp_complexBilinOfFinrankLtL hp hsp B.flip v u

/-- At an integer order `k`, the product `complexBilinOfFinrankLtL k hp hkp B` is the product
`bilinOfFinrankLtL k hp hkp` of the underlying real bilinear map. -/
theorem complexBilinOfFinrankLtL_natCast [FiniteDimensional ℂ G] {k : ℕ} (hp : 1 < p)
    (hkp : (finrank ℝ E : ℝ) < k * p) (B : F →L[ℂ] G →L[ℂ] K) (u : H^{k, p}(E, F))
    (v : H^{k, p}(E, G)) :
    complexBilinOfFinrankLtL k hp hkp B u v =
      bilinOfFinrankLtL k hp hkp (B.bilinearRestrictScalars ℝ) u v :=
  ((eq_complexBilinOfFinrankLtL_iff hp hkp B).2 <| by
    simpa using coeFn_inclusionLp_bilinOfFinrankLtL hp hkp (B.bilinearRestrictScalars ℝ) u v).symm

/-- The products of two orders and exponents agree: if `u₀ ∈ H^{s₀,p₀}` and `u₁ ∈ H^{s₁,p₁}` are
the same tempered distribution, and so are `v₀` and `v₁`, then so are the products
`complexBilinOfFinrankLtL s₀ hp₀ hsp₀ B u₀ v₀` and
`complexBilinOfFinrankLtL s₁ hp₁ hsp₁ B u₁ v₁`. -/
theorem toDistr_complexBilinOfFinrankLtL_eq_toDistr_complexBilinOfFinrankLtL {s₀ s₁ : ℝ}
    {p₀ p₁ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] [Fact (1 ≤ (p₁ : ℝ≥0∞))] (hp₀ : 1 < p₀)
    (hsp₀ : (finrank ℝ E : ℝ) < s₀ * p₀) (hp₁ : 1 < p₁) (hsp₁ : (finrank ℝ E : ℝ) < s₁ * p₁)
    (B : F →L[ℂ] G →L[ℂ] K) {u₀ : H^{s₀, p₀}(E, F)} {u₁ : H^{s₁, p₁}(E, F)}
    {v₀ : H^{s₀, p₀}(E, G)} {v₁ : H^{s₁, p₁}(E, G)} (hu : u₀.toDistr = u₁.toDistr)
    (hv : v₀.toDistr = v₁.toDistr) :
    (complexBilinOfFinrankLtL s₀ hp₀ hsp₀ B u₀ v₀).toDistr =
      (complexBilinOfFinrankLtL s₁ hp₁ hsp₁ B u₁ v₁).toDistr := by
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq (pos_of_finrank_lt_mul hsp₀).le
    (pos_of_finrank_lt_mul hsp₁).le] at hu hv ⊢
  filter_upwards [coeFn_inclusionLp_complexBilinOfFinrankLtL hp₀ hsp₀ B u₀ v₀,
    coeFn_inclusionLp_complexBilinOfFinrankLtL hp₁ hsp₁ B u₁ v₁, hu, hv] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

end Bilin

end BesselPotentialSpace

namespace TemperedDistribution

open BesselPotentialSpace

variable {E F G K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- **Products in Bessel-potential spaces of real order `s > n / p`.** Let `1 < p` and `s p > n`,
where `n` is the dimension of `E`. Let `B` be a complex bilinear map from a finite-dimensional
complex normed space `F` and a complex Banach space `G` to a complex Hilbert space `K`. For `Lᵖ`
functions `u ∈ H^{s,p}(E, F)` and `v ∈ H^{s,p}(E, G)`, the function `x ↦ B (u x) (v x)` is an
`Lᵖ` function in `H^{s,p}(E, K)`. -/
theorem MemSobolev.exists_memSobolev_complexBilin (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) (B : F →L[ℂ] G →L[ℂ] K) {u : Lp F p (volume : Measure E)}
    {v : Lp G p (volume : Measure E)} (hu : MemSobolev s p (u : 𝓢'(E, F)))
    (hv : MemSobolev s p (v : 𝓢'(E, G))) :
    ∃ w : Lp K p (volume : Measure E), (w =ᵐ[volume] fun x ↦ B (u x) (v x)) ∧
      MemSobolev s p (w : 𝓢'(E, K)) := by
  set hs := (pos_of_finrank_lt_mul hsp).le
  set w := complexBilinOfFinrankLtL s hp hsp B hu.toBesselPotentialSpace hv.toBesselPotentialSpace
  refine ⟨inclusionLp hs w, ?_, memSobolev_inclusionLp hs w⟩
  have hw := coeFn_inclusionLp_complexBilinOfFinrankLtL hp hsp B hu.toBesselPotentialSpace
    hv.toBesselPotentialSpace
  rwa [(inclusionLp_eq_iff hs).2 hu.toBesselPotentialSpace_toDistr.symm,
    (inclusionLp_eq_iff hs).2 hv.toBesselPotentialSpace_toDistr.symm] at hw

end TemperedDistribution
