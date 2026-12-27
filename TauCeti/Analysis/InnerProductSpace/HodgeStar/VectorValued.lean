/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.Comass
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
import TauCeti.Order.Hom.PowersetCard

/-!
# Vector-valued forms: Hodge star, pairing and self-duality

Let `E` be a finite-dimensional oriented real inner product space and `V` a real vector space.
A `V`-valued `k`-form on `E` is recorded here as a linear map `F : ⋀ᵏ E →ₗ[ℝ] V` on the
`k`-vectors of `E`; its coefficients in a frame `(eᵢ)` are `F (e_{i₁} ∧ ⋯ ∧ e_{iₖ})`. Continuous
alternating maps `E [⋀^Fin k]→L[ℝ] V` correspond to these linear maps through
`exteriorPower.continuousAlternatingMapLinearEquiv`. The typical `V` is the Lie algebra `𝔤` of a
compact structure group, carrying an `Ad`-invariant inner product given as a bilinear form `B`
on `V`: the curvature of a connection is a `𝔤`-valued two-form.

* The **Hodge star** `Orientation.vectorFormHodgeStar` acts on `V`-valued forms by precomposition
  with the inverse of the Hodge star of `⋀ˡ E`. On real-valued forms it is the Hodge star of forms
  `Orientation.formHodgeStar`
  (`Orientation.vectorFormHodgeStar_continuousAlternatingMapLinearEquiv`), and it commutes with
  every linear map `V → W` (`Orientation.vectorFormHodgeStar_comp`), so it is the Hodge star
  applied to each coefficient.
* For a real topological vector space `F`, the **Hodge star of continuous `F`-valued forms**
  `Orientation.valuedFormHodgeStar` is this star transported along
  `exteriorPower.continuousAlternatingMapLinearEquiv`. It acts coefficientwise, `⋆(a x) = (⋆a) x`
  for a real form `a` and `x ∈ F` (`Orientation.valuedFormHodgeStar_smulRight`), commutes with
  continuous linear maps of the coefficients, and squares to `(-1) ^ (k l)`. For a continuous
  bilinear pairing `μ : F₁ × F₂ → F₃` it has the **wedge characterization**
  `α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol` for every orthonormal basis `(cᵢ)` of `⋀ᵏ E`
  (`Orientation.pairedWedge_valuedFormHodgeStar_apply`); for real forms and multiplication this is
  `α ∧ ⋆β = ⟨α, β⟩ vol` (`Orientation.wedge_formHodgeStar_apply`).
* The **pairing** `LinearMap.BilinForm.vectorFormInner B k` is `⟨F, G⟩ = ∑ᵢ B (F cᵢ) (G cᵢ)` for
  any orthonormal basis `(cᵢ)` of `⋀ᵏ E` (`LinearMap.BilinForm.vectorFormInner_eq_sum`). In an
  orthonormal frame of `E` it is `∑_{i₁ < ⋯ < iₖ} B (F_I, G_I)`
  (`LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard`), so for two-forms
  `|F|² = ∑_{j < k} ⟨F_jk, F_jk⟩`, and `2 ⟨F, G⟩ = ∑ᵢ ∑ⱼ B (F_ij, G_ij)` summed over all ordered
  pairs (`LinearMap.BilinForm.two_mul_vectorFormInner_two_eq_sum`). For real-valued forms it is the
  inner product of forms `TauCeti.alternatingFormInner`. For values in a real inner product space
  `G` and continuous alternating maps, where the fibres of bundles of forms live, it is the
  symmetric positive definite bilinear form `TauCeti.valuedFormInner`.

In an even middle degree `k + k = dim E`, for instance two-forms in dimension four, the star is an
involution, self-adjoint for every pairing. A form splits as `F = F⁺ + F⁻` into its self-dual part
`F⁺ = (F + ⋆F) / 2` and anti-self-dual part `F⁻ = (F - ⋆F) / 2`, which are orthogonal, so
`|F|² = |F⁺|² + |F⁻|²`. The density `⟨F, ⋆F⟩` is `|F⁺|² - |F⁻|²`. For forms `X α` and `Y β` with
real-valued `α`, `β` it is `B (X, Y)` times the coefficient of `α ∧ β` on a positively oriented
orthonormal frame (`Orientation.vectorFormInner_smulRight_vectorFormHodgeStar_smulRight`); by
bilinearity `⟨F, ⋆F⟩` is therefore the density `⋆⟨F ∧ F⟩` of the wedge square of `F` paired by
`B`, the integrand of the characteristic number of a curvature form. When `B` is
positive semidefinite this gives the pointwise **Bogomol'nyi inequality** `|⋆⟨F ∧ F⟩| ≤ |F|²`,
with equality, for `B` positive definite, exactly when `F` is self-dual or anti-self-dual. A linear
map `T : V → W`, such as `Ad(g)` on `𝔤`, commutes with `⋆` and with both projections, and
preserves the pairing when it preserves `B`; reversing the orientation exchanges `F⁺` and `F⁻`.

## Main definitions

* `Orientation.vectorFormHodgeStar`: the Hodge star of `V`-valued forms.
* `Orientation.valuedFormHodgeStar`: the Hodge star of continuous forms with values in a real
  topological vector space.
* `LinearMap.BilinForm.vectorFormInner`: the pairing of `V`-valued forms induced by a bilinear form
  on `V`.
* `TauCeti.valuedFormInner`: the inner product of continuous forms with values in a real inner
  product space.
* `Orientation.vectorFormSelfDualPart`, `Orientation.vectorFormAntiSelfDualPart`: the maps
  `F ↦ (F ± ⋆F) / 2`.

## Main results

* `Orientation.pairedWedge_valuedFormHodgeStar_apply`: `α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol`.
* `Orientation.vectorFormHodgeStar_vectorFormHodgeStar`,
  `Orientation.valuedFormHodgeStar_valuedFormHodgeStar`: `⋆⋆α = (-1) ^ (k l) α`.
* `Orientation.vectorFormInner_vectorFormHodgeStar`: the Hodge star preserves the pairing.
* `Orientation.vectorFormInner_vectorFormHodgeStar_left`: in an even middle degree it is
  self-adjoint.
* `Orientation.vectorFormAntiSelfDualPart_eq_zero_iff`,
  `Orientation.vectorFormSelfDualPart_eq_zero_iff`: `F⁻ = 0 ↔ ⋆F = F` and `F⁺ = 0 ↔ ⋆F = -F`.
* `Orientation.vectorFormInner_eq_add`: `⟨F, G⟩ = ⟨F⁺, G⁺⟩ + ⟨F⁻, G⁻⟩`.
* `Orientation.vectorFormInner_vectorFormHodgeStar_right_eq_sub`: `⟨F, ⋆G⟩ = ⟨F⁺, G⁺⟩ - ⟨F⁻, G⁻⟩`.
* `Orientation.abs_vectorFormInner_vectorFormHodgeStar_le`: the Bogomol'nyi inequality
  `|⟨F, ⋆F⟩| ≤ ⟨F, F⟩`, and `Orientation.abs_vectorFormInner_vectorFormHodgeStar_eq_iff`: its
  equality case.
* `Orientation.vectorFormSelfDualPart_neg_orientation`: reversing the orientation exchanges the two
  parts.
* `TauCeti.valuedFormInner_eq_sum_powersetCard`, `TauCeti.two_mul_valuedFormInner_two_eq_sum`:
  the inner product of valued forms in an orthonormal frame.
* `ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner`: the
  Hilbert–Schmidt energy of a two-form with values in an inner product space is twice its pairing
  with itself.
* `LinearMap.BilinForm.vectorFormInner_two_eq_sum_fin_four`: the pairing of two-forms in a `Fin 4`
  frame, `⟨F, G⟩ = ∑_{i < j} B (F_ij, G_ij)`, and
  `Orientation.vectorFormInner_vectorFormHodgeStar_fin_four`: `⟨F, ⋆G⟩` in a positive `Fin 4`
  frame.
* `Orientation.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self`,
  `Orientation.apply_ιMulti_two_of_vectorFormHodgeStar_eq_neg`: in a positive `Fin 4` frame a
  self-dual or anti-self-dual two-form is determined by `F₀₁`, `F₀₂` and `F₀₃`.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. Roy. Soc. London Ser. A 362 (1978), 425–461.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 1.31 (the
  computation `⋆⟨F ∧ F⟩ = |F⁺|² - |F⁻|²`).
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.9 (the self-dual splitting and the Bogomol'nyi inequality).
* E. B. Bogomol'nyi, *The stability of classical solutions*, Sov. J. Nucl. Phys. 24 (1976)
  (the Bogomol'nyi inequality).
-/

public section

noncomputable section

open Module exteriorPower Set
open scoped RealInnerProductSpace

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

namespace LinearMap.BilinForm

open TauCeti

/-! ### The pairing of vector-valued forms -/

/-- The pairing `⟨F, G⟩ = ∑ᵢ B (F cᵢ) (G cᵢ)` of `V`-valued `k`-forms `F, G : ⋀ᵏ E →ₗ[ℝ] V`
induced by a bilinear form `B` on `V`, where `(cᵢ)` is any orthonormal basis of `⋀ᵏ E`
(`LinearMap.BilinForm.vectorFormInner_eq_sum`): the metric trace of the bilinear form
`B (F ·) (G ·)` on `⋀ᵏ E`. In an orthonormal frame of `E` it is the sum of `B` over the coefficients
with increasing indices (`LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard`). -/
def vectorFormInner (B : LinearMap.BilinForm ℝ V) (k : ℕ) :
    LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V) :=
  LinearMap.mk₂ ℝ (fun F G ↦ BilinMap.metricTrace (B.compl₁₂ F G))
    (fun _ _ _ ↦ by
      rw [← map_add]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, map_smul])
    (fun _ _ _ ↦ by
      rw [← map_add]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.add_apply, map_add])
    (fun _ _ _ ↦ by
      rw [← map_smul]
      exact congrArg _ <| LinearMap.ext₂ fun _ _ ↦ by
        simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, map_smul])

variable {B : LinearMap.BilinForm ℝ V} {k : ℕ}

/-- The pairing is the metric trace of the bilinear form `B (F ·) (G ·)` on `⋀ᵏ E`. -/
theorem vectorFormInner_apply (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = BilinMap.metricTrace (B.compl₁₂ F G) :=
  (rfl)

/-- **The pairing in an orthonormal basis** `(cᵢ)` of `⋀ᵏ E`:
`⟨F, G⟩ = ∑ᵢ B (F cᵢ) (G cᵢ)`. -/
theorem vectorFormInner_eq_sum {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k E))
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = ∑ i, B (F (c i)) (G (c i)) := by
  rw [vectorFormInner_apply, BilinMap.metricTrace_eq_sum _ c]
  simp

/-- **The pairing in an orthonormal frame** `(eᵢ)` of `E` indexed by a linear order:
`⟨F, G⟩ = ∑ B (F (e_{i₁} ∧ ⋯ ∧ e_{iₖ})) (G (e_{i₁} ∧ ⋯ ∧ e_{iₖ}))`, the sum running over the
increasing `k`-tuples `i₁ < ⋯ < iₖ`. For two-forms with coefficients `F_jk` this is
`∑_{j < k} B (F_jk, G_jk)`. -/
theorem vectorFormInner_eq_sum_powersetCard {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G = ∑ s : powersetCard ι k,
      B (F (ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm s)))
        (G (ιMulti ℝ k (b ∘ powersetCard.ofFinEmbEquiv.symm s))) := by
  rw [vectorFormInner_eq_sum (b.exteriorPower k)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, basis_apply,
    ιMulti_family, OrthonormalBasis.coe_toBasis]

/-- **The pairing of two-forms in a frame**: for an orthonormal basis `e` indexed by `Fin 4`,
`⟨F, G⟩ = ∑_{i < j} B (F (eᵢ ∧ eⱼ), G (eᵢ ∧ eⱼ))`. -/
theorem vectorFormInner_two_eq_sum_fin_four (B : LinearMap.BilinForm ℝ V)
    (e : OrthonormalBasis (Fin 4) ℝ E) (F G : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    vectorFormInner B 2 F G =
      B (F (ιMulti ℝ 2 ![e 0, e 1])) (G (ιMulti ℝ 2 ![e 0, e 1])) +
        B (F (ιMulti ℝ 2 ![e 0, e 2])) (G (ιMulti ℝ 2 ![e 0, e 2])) +
        B (F (ιMulti ℝ 2 ![e 0, e 3])) (G (ιMulti ℝ 2 ![e 0, e 3])) +
        B (F (ιMulti ℝ 2 ![e 1, e 2])) (G (ιMulti ℝ 2 ![e 1, e 2])) +
        B (F (ιMulti ℝ 2 ![e 1, e 3])) (G (ιMulti ℝ 2 ![e 1, e 3])) +
        B (F (ιMulti ℝ 2 ![e 2, e 3])) (G (ιMulti ℝ 2 ![e 2, e 3])) := by
  rw [vectorFormInner_eq_sum e.wedgeTwoBasis]
  simp [Fin.sum_univ_six]

/-- **The pairing of two-forms as a sum over all ordered pairs**: for an orthonormal basis `(eᵢ)` of
`E`, `2 ⟨F, G⟩ = ∑ᵢ ∑ⱼ B (F (eᵢ ∧ eⱼ), G (eᵢ ∧ eⱼ))`. Each unordered pair `i ≠ j` is counted twice,
and the diagonal terms vanish. -/
theorem two_mul_vectorFormInner_two_eq_sum {ι : Type*} [Fintype ι] (B : LinearMap.BilinForm ℝ V)
    (b : OrthonormalBasis ι ℝ E) (F G : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    2 * vectorFormInner B 2 F G =
      ∑ i, ∑ j, B (F (ιMulti ℝ 2 ![b i, b j])) (G (ιMulti ℝ 2 ![b i, b j])) := by
  classical
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hswap (u v : E) : ιMulti ℝ 2 ![u, v] = -ιMulti ℝ 2 ![v, u] := by
    simpa using (ιMulti ℝ 2 : E [⋀^Fin 2]→ₗ[ℝ] ⋀[ℝ]^2 E).map_swap ![v, u] (i := 0) (j := 1)
      (by decide)
  have hdiag (u : E) : ιMulti ℝ 2 ![u, u] = 0 :=
    (ιMulti ℝ 2 : E [⋀^Fin 2]→ₗ[ℝ] ⋀[ℝ]^2 E).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl
      (by decide)
  rw [powersetCard.sum_sum_eq_two_nsmul_sum_of_symm_of_diag_eq_zero _
      (fun i j ↦ by
        rw [hswap (b i), map_neg, map_neg, map_neg, LinearMap.neg_apply, map_neg, neg_neg])
      (fun i ↦ by simp [hdiag]),
    vectorFormInner_eq_sum_powersetCard b, nsmul_eq_mul, Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hb (e : Fin 2 → ι) : b ∘ e = ![b (e 0), b (e 1)] := (FinVec.etaExpand_eq _).symm
  rw [hb]

/-- The pairing of `T ∘ F` and `T ∘ G` for a linear map `T : V → W` is the pairing of `F` and `G`
for the pulled-back form `B (T ·) (T ·)`. In particular a linear map preserving the bilinear forms
preserves the pairing. -/
@[simp]
theorem vectorFormInner_comp_comp (B : LinearMap.BilinForm ℝ W) (T : V →ₗ[ℝ] W)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (T ∘ₗ F) (T ∘ₗ G) = vectorFormInner (B.compl₁₂ T T) k F G := by
  simp [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E))]

/-- The pairing of the decomposable forms `X f` and `Y g`, with `f, g` real-valued and `X, Y ∈ V`,
is `B (X, Y)` times the pairing of `f` and `g`. -/
theorem vectorFormInner_smulRight_smulRight (f g : ⋀[ℝ]^k E →ₗ[ℝ] ℝ) (X Y : V) :
    vectorFormInner B k (f.smulRight X) (g.smulRight Y) =
      B X Y * vectorFormInner (LinearMap.mul ℝ ℝ) k f g := by
  simp only [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E)), LinearMap.smulRight_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.mul_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For the real-valued forms `⟪ω, ·⟫` and `⟪η, ·⟫` defined by `k`-vectors, the pairing for the
product of real numbers is `⟪ω, η⟫`. -/
@[simp]
theorem vectorFormInner_mul_innerₗ_innerₗ (ω η : ⋀[ℝ]^k E) :
    vectorFormInner (LinearMap.mul ℝ ℝ) k (innerₗ (⋀[ℝ]^k E) ω) (innerₗ (⋀[ℝ]^k E) η) =
      ⟪ω, η⟫ := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  rw [vectorFormInner_eq_sum c, ← c.sum_inner_mul_inner ω η]
  simp [real_inner_comm η]

/-- The pairing of the decomposable forms `X ⟪ω, ·⟫` and `Y ⟪η, ·⟫`, with `ω, η` `k`-vectors and
`X, Y ∈ V`, is `B (X, Y) ⟪ω, η⟫`. -/
theorem vectorFormInner_smulRight_innerₗ_smulRight_innerₗ (ω η : ⋀[ℝ]^k E) (X Y : V) :
    vectorFormInner B k ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) ((innerₗ (⋀[ℝ]^k E) η).smulRight Y) =
      B X Y * ⟪ω, η⟫ := by
  rw [vectorFormInner_smulRight_smulRight, vectorFormInner_mul_innerₗ_innerₗ]

/-- For real-valued forms, read as linear maps on `⋀ᵏ E`, the pairing for the product of real
numbers is the inner product of forms `TauCeti.alternatingFormInner`. -/
@[simp]
theorem vectorFormInner_mul_continuousAlternatingMapLinearEquiv
    (α β : E [⋀^Fin k]→L[ℝ] ℝ) :
    vectorFormInner (LinearMap.mul ℝ ℝ) k (continuousAlternatingMapLinearEquiv ℝ E k ℝ α)
        (continuousAlternatingMapLinearEquiv ℝ E k ℝ β) =
      alternatingFormInner E k α β := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv E k).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv E k).surjective β
  rw [continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv]
  exact vectorFormInner_mul_innerₗ_innerₗ a b

/-- The pairing is symmetric when `B` is. -/
theorem isSymm_vectorFormInner (hB : B.IsSymm) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsSymm :=
  ⟨fun F G ↦ by simp only [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E)), hB.eq (F _)]⟩

/-- The pairing is nonnegative when `B` is. -/
theorem isNonneg_vectorFormInner (hB : B.IsNonneg) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsNonneg :=
  ⟨fun F ↦ by
    rw [vectorFormInner_eq_sum (stdOrthonormalBasis ℝ (⋀[ℝ]^k E))]
    exact Finset.sum_nonneg fun _ _ ↦ hB.nonneg _⟩

/-- The pairing is definite when `B` is positive definite: `⟨F, F⟩ = 0` only for `F = 0`. -/
theorem vectorFormInner_self_eq_zero (hB : B.toQuadraticMap.PosDef) {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    vectorFormInner B k F F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  have hnonneg (X : V) : 0 ≤ B X X := hB.nonneg X
  rw [vectorFormInner_eq_sum c, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnonneg _] at h
  refine c.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
  exact hB.anisotropic _ (h i (Finset.mem_univ i))

/-- The pairing is positive definite when `B` is. -/
theorem posDef_vectorFormInner (hB : B.toQuadraticMap.PosDef) :
    (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).toQuadraticMap.PosDef :=
  fun F hF ↦ lt_of_le_of_ne ((isNonneg_vectorFormInner ⟨hB.nonneg⟩).nonneg F)
    (Ne.symm ((vectorFormInner_self_eq_zero hB).not.mpr hF))

end LinearMap.BilinForm

/-- **The Hilbert–Schmidt energy of a two-form** is twice the pairing
`LinearMap.BilinForm.vectorFormInner (innerₗ G) 2 F' F'`, where `F' : ⋀² E →ₗ[ℝ] G` is the
continuous bilinear map `F` read on `⋀² E` (`F' (v ∧ w) = F v w`). Halved, both sides are
`|F|² = ½ ∑_{j,k} |F_jk|² = ∑_{j < k} |F_jk|²`. -/
theorem ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {F : E →L[ℝ] E →L[ℝ] G} {F' : ⋀[ℝ]^2 E →ₗ[ℝ] G}
    (hF : ∀ v w, F' (ιMulti ℝ 2 ![v, w]) = F v w) :
    F.bilinearHilbertSchmidtEnergy =
      2 * LinearMap.BilinForm.vectorFormInner (innerₗ G) 2 F' F' := by
  let b := stdOrthonormalBasis ℝ E
  rw [F.bilinearHilbertSchmidtEnergy_eq_sum b b,
    LinearMap.BilinForm.two_mul_vectorFormInner_two_eq_sum _ b]
  simp only [hF, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

namespace TauCeti

/-! ### The inner product of forms with values in an inner product space -/

section ValuedFormInner

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {k : ℕ}

variable (E G k) in
/-- The inner product `⟨φ, ψ⟩ = ∑_{i₁ < ⋯ < iₖ} ⟪φ (e_{i₁}, …, e_{iₖ}), ψ (e_{i₁}, …, e_{iₖ})⟫` of
continuous `G`-valued `k`-forms on `E`, for any orthonormal basis `(eᵢ)` of `E`, as a bilinear form:
the pairing `LinearMap.BilinForm.vectorFormInner` for the inner product of `G`
(`TauCeti.valuedFormInner_eq_sum_powersetCard`). The topology of `E [⋀^Fin k]→L[ℝ] G` comes from
the operator norm, so this is a bilinear form and not an inner product space structure. -/
def valuedFormInner : LinearMap.BilinForm ℝ (E [⋀^Fin k]→L[ℝ] G) :=
  (LinearMap.BilinForm.vectorFormInner (innerₗ G) k).compl₁₂
    (continuousAlternatingMapLinearEquiv ℝ E k G).toLinearMap
    (continuousAlternatingMapLinearEquiv ℝ E k G).toLinearMap

/-- `TauCeti.valuedFormInner` is the pairing `LinearMap.BilinForm.vectorFormInner` of the linear
maps on `⋀ᵏ E` corresponding to the two forms. -/
theorem valuedFormInner_apply (φ ψ : E [⋀^Fin k]→L[ℝ] G) :
    valuedFormInner E G k φ ψ = LinearMap.BilinForm.vectorFormInner (innerₗ G) k
      (continuousAlternatingMapLinearEquiv ℝ E k G φ)
      (continuousAlternatingMapLinearEquiv ℝ E k G ψ) :=
  (rfl)

/-- **The inner product of `G`-valued forms in an orthonormal frame** `(eᵢ)` of `E` indexed by a
linear order: `⟨φ, ψ⟩ = ∑ ⟪φ (e_{i₁}, …, e_{iₖ}), ψ (e_{i₁}, …, e_{iₖ})⟫`, the sum running over the
increasing `k`-tuples `i₁ < ⋯ < iₖ`. -/
theorem valuedFormInner_eq_sum_powersetCard {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (φ ψ : E [⋀^Fin k]→L[ℝ] G) :
    valuedFormInner E G k φ ψ = ∑ s : powersetCard ι k,
      ⟪φ (b ∘ powersetCard.ofFinEmbEquiv.symm s), ψ (b ∘ powersetCard.ofFinEmbEquiv.symm s)⟫ := by
  simp [valuedFormInner_apply, LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard b]

/-- The inner product of `G`-valued forms is symmetric. -/
theorem valuedFormInner_comm (φ ψ : E [⋀^Fin k]→L[ℝ] G) :
    valuedFormInner E G k φ ψ = valuedFormInner E G k ψ φ :=
  (LinearMap.BilinForm.isSymm_vectorFormInner
    ⟨fun x y ↦ by simp [real_inner_comm x y]⟩).eq _ _

/-- The inner product of `G`-valued forms is nonnegative on the diagonal. -/
theorem valuedFormInner_self_nonneg (φ : E [⋀^Fin k]→L[ℝ] G) : 0 ≤ valuedFormInner E G k φ φ :=
  (LinearMap.BilinForm.isNonneg_vectorFormInner ⟨fun x ↦ by simp⟩).nonneg _

/-- The inner product of `G`-valued forms is definite. -/
@[simp]
theorem valuedFormInner_self_eq_zero_iff {φ : E [⋀^Fin k]→L[ℝ] G} :
    valuedFormInner E G k φ φ = 0 ↔ φ = 0 := by
  rw [valuedFormInner_apply, LinearMap.BilinForm.vectorFormInner_self_eq_zero,
    EmbeddingLike.map_eq_zero_iff]
  exact fun x hx ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply]
    exact real_inner_self_pos.2 hx

/-- **The inner product of two-forms** is half the sum over all ordered pairs of vectors of an
orthonormal basis: `2 ⟨φ, ψ⟩ = ∑ᵢ ∑ⱼ ⟪φ (eᵢ, eⱼ), ψ (eᵢ, eⱼ)⟫`. -/
theorem two_mul_valuedFormInner_two_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ ψ : E [⋀^Fin 2]→L[ℝ] G) :
    2 * valuedFormInner E G 2 φ ψ = ∑ i, ∑ j, ⟪φ ![b i, b j], ψ ![b i, b j]⟫ := by
  simp [valuedFormInner_apply, LinearMap.BilinForm.two_mul_vectorFormInner_two_eq_sum _ b]

end ValuedFormInner

end TauCeti

namespace Orientation

open TauCeti LinearMap.BilinForm

variable {n : ℕ} [_i : Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))

/-! ### The Hodge star of vector-valued forms -/

/-- The Hodge star of `V`-valued forms, `k`-forms to `l`-forms for `k + l = finrank ℝ E`: a form
`F : ⋀ᵏ E →ₗ[ℝ] V` is sent to `F ∘ ⋆⁻¹`. On real-valued forms it is the Hodge star of forms
(`Orientation.vectorFormHodgeStar_continuousAlternatingMapLinearEquiv`), and it commutes with
linear maps of the values (`Orientation.vectorFormHodgeStar_comp`), so it acts coefficientwise. -/
def vectorFormHodgeStar {k l : ℕ} (hkl : k + l = finrank ℝ E) :
    (⋀[ℝ]^k E →ₗ[ℝ] V) ≃ₗ[ℝ] ⋀[ℝ]^l E →ₗ[ℝ] V :=
  (o.hodgeStar hkl).arrowCongr (LinearEquiv.refl ℝ V)

variable {k l : ℕ}

/-- The Hodge star of `F` evaluates on an `l`-vector `x` as `F (⋆⁻¹ x)`. -/
@[simp]
theorem vectorFormHodgeStar_apply (hkl : k + l = finrank ℝ E) (F : ⋀[ℝ]^k E →ₗ[ℝ] V)
    (x : ⋀[ℝ]^l E) : o.vectorFormHodgeStar hkl F x = F ((o.hodgeStar hkl).symm x) := by
  simp [vectorFormHodgeStar]

/-- The inverse Hodge star of an `l`-form `G` evaluates on a `k`-vector `y` as `G (⋆y)`. -/
@[simp]
theorem vectorFormHodgeStar_symm_apply (hkl : k + l = finrank ℝ E) (G : ⋀[ℝ]^l E →ₗ[ℝ] V)
    (y : ⋀[ℝ]^k E) : (o.vectorFormHodgeStar hkl).symm G y = G (o.hodgeStar hkl y) := by
  simp [vectorFormHodgeStar]

/-- The Hodge star of `V`-valued forms commutes with every linear map `T : V → W` of the values. -/
@[simp]
theorem vectorFormHodgeStar_comp (hkl : k + l = finrank ℝ E) (T : V →ₗ[ℝ] W)
    (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkl (T ∘ₗ F) = T ∘ₗ o.vectorFormHodgeStar hkl F := by
  ext x
  simp

/-- The Hodge star of a decomposable form `X f`, with `f` real-valued, is `X ⋆f`. -/
@[simp]
theorem vectorFormHodgeStar_smulRight (hkl : k + l = finrank ℝ E) (f : ⋀[ℝ]^k E →ₗ[ℝ] ℝ)
    (X : V) :
    o.vectorFormHodgeStar hkl (f.smulRight X) = (o.vectorFormHodgeStar hkl f).smulRight X := by
  refine LinearMap.ext fun x ↦ ?_
  simp

/-- The Hodge star of the real-valued form `⟪ω, ·⟫` defined by a `k`-vector `ω` is `⟪⋆ω, ·⟫`. -/
@[simp]
theorem vectorFormHodgeStar_innerₗ (hkl : k + l = finrank ℝ E) (ω : ⋀[ℝ]^k E) :
    o.vectorFormHodgeStar hkl (innerₗ (⋀[ℝ]^k E) ω) = innerₗ (⋀[ℝ]^l E) (o.hodgeStar hkl ω) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [vectorFormHodgeStar_apply, innerₗ_apply_apply, innerₗ_apply_apply,
    ← o.inner_hodgeStar_hodgeStar hkl, LinearEquiv.apply_symm_apply]

/-- The pairing of the decomposable form `X ⟪ω, ·⟫` with the Hodge star of `Y ⟪η, ·⟫` is
`B (X, Y) ⟪ω, ⋆η⟫`. -/
theorem vectorFormInner_smulRight_innerₗ_vectorFormHodgeStar_smulRight_innerₗ
    (B : LinearMap.BilinForm ℝ V) (hkl : k + l = finrank ℝ E) (ω : ⋀[ℝ]^l E) (η : ⋀[ℝ]^k E)
    (X Y : V) :
    vectorFormInner B l ((innerₗ (⋀[ℝ]^l E) ω).smulRight X)
        (o.vectorFormHodgeStar hkl ((innerₗ (⋀[ℝ]^k E) η).smulRight Y)) =
      B X Y * ⟪ω, o.hodgeStar hkl η⟫ := by
  rw [vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ,
    vectorFormInner_smulRight_innerₗ_smulRight_innerₗ]

/-- On real-valued forms, read as linear maps on `⋀ᵏ E`, the Hodge star of vector-valued forms is
the Hodge star of forms. -/
@[simp]
theorem vectorFormHodgeStar_continuousAlternatingMapLinearEquiv (hkl : k + l = finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ E k ℝ α) =
      continuousAlternatingMapLinearEquiv ℝ E l ℝ (o.formHodgeStar hkl α) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv E k).surjective α
  rw [formHodgeStar_alternatingFormEquiv, continuousAlternatingMapLinearEquiv_alternatingFormEquiv,
    continuousAlternatingMapLinearEquiv_alternatingFormEquiv]
  exact o.vectorFormHodgeStar_innerₗ hkl a

/-- Reversing the orientation negates the Hodge star of vector-valued forms. -/
@[simp]
theorem vectorFormHodgeStar_neg_orientation (hkl : k + l = finrank ℝ E)
    (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormHodgeStar hkl F = -o.vectorFormHodgeStar hkl F := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : ((-o).hodgeStar hkl).symm x = -(o.hodgeStar hkl).symm x := by
    rw [LinearEquiv.symm_apply_eq, hodgeStar_neg_orientation, map_neg, neg_neg,
      LinearEquiv.apply_symm_apply]
  simp [hx]

/-- **The square of the Hodge star of vector-valued forms**: `⋆⋆F = (-1) ^ (k l) F` for a
`V`-valued `k`-form `F`. -/
theorem vectorFormHodgeStar_vectorFormHodgeStar (hkl : k + l = finrank ℝ E)
    (hlk : l + k = finrank ℝ E) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hlk (o.vectorFormHodgeStar hkl F) = (-1 : ℝ) ^ (k * l) • F := by
  refine LinearMap.ext fun x ↦ ?_
  rw [vectorFormHodgeStar_apply, vectorFormHodgeStar_apply, o.hodgeStar_symm_apply hlk hkl,
    map_smul, LinearEquiv.symm_apply_apply, map_smul, mul_comm l k, LinearMap.smul_apply]

/-- **The Hodge star preserves the pairing** of vector-valued forms. -/
@[simp]
theorem vectorFormInner_vectorFormHodgeStar (B : LinearMap.BilinForm ℝ V)
    (hkl : k + l = finrank ℝ E) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B l (o.vectorFormHodgeStar hkl F) (o.vectorFormHodgeStar hkl G) =
      vectorFormInner B k F G := by
  set c := stdOrthonormalBasis ℝ (⋀[ℝ]^k E)
  rw [vectorFormInner_eq_sum (c.map (o.hodgeStarIsometry hkl)), vectorFormInner_eq_sum c]
  simp [hodgeStarIsometry_apply]

/-! ### The Hodge star of forms with values in a topological vector space -/

section Valued

open ContinuousAlternatingMap

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [ContinuousAdd G] [ContinuousSMul ℝ G]

/-- The **Hodge star of `F`-valued forms**, `k`-forms to `l`-forms for `k + l = finrank ℝ E`, for a
real topological vector space `F`: the Hodge star `Orientation.vectorFormHodgeStar` of the induced
linear maps on `⋀ᵏ E`, which precomposes with the inverse `⋆⁻¹ : ⋀ˡ E → ⋀ᵏ E` of the Hodge star
`⋆ : ⋀ᵏ E → ⋀ˡ E`. It acts on the coefficients of a form, `⋆(a x) = (⋆a) x`
(`Orientation.valuedFormHodgeStar_smulRight`). -/
def valuedFormHodgeStar (hkl : k + l = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) ≃ₗ[ℝ] E [⋀^Fin l]→L[ℝ] F :=
  ((continuousAlternatingMapLinearEquiv ℝ E k F).trans (o.vectorFormHodgeStar hkl)).trans
    (continuousAlternatingMapLinearEquiv ℝ E l F).symm

/-- The linear map on `⋀ˡ E` induced by `⋆α` is the Hodge star of the one induced by `α`. -/
@[simp]
theorem continuousAlternatingMapLinearEquiv_valuedFormHodgeStar (hkl : k + l = finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] F) :
    continuousAlternatingMapLinearEquiv ℝ E l F (o.valuedFormHodgeStar hkl α) =
      o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ E k F α) := by
  simp [valuedFormHodgeStar]

/-- The Hodge star of `α` evaluates on `(v₁, …, vₗ)` as `α` on `⋆⁻¹(v₁ ∧ ⋯ ∧ vₗ)`. -/
theorem valuedFormHodgeStar_apply (hkl : k + l = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F)
    (v : Fin l → E) :
    o.valuedFormHodgeStar hkl α v =
      continuousAlternatingMapLinearEquiv ℝ E k F α ((o.hodgeStar hkl).symm (ιMulti ℝ l v)) := by
  rw [← continuousAlternatingMapLinearEquiv_apply_ιMulti,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar, vectorFormHodgeStar_apply]

/-- The Hodge star of the decomposable form `a x`, with `a` real-valued, is `(⋆a) x`. -/
@[simp]
theorem valuedFormHodgeStar_smulRight (hkl : k + l = finrank ℝ E) (a : E [⋀^Fin k]→L[ℝ] ℝ)
    (x : F) : o.valuedFormHodgeStar hkl (a.smulRight x) = (o.formHodgeStar hkl a).smulRight x := by
  apply (continuousAlternatingMapLinearEquiv ℝ E l F).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_smulRight, continuousAlternatingMapLinearEquiv_smulRight,
    vectorFormHodgeStar_smulRight, vectorFormHodgeStar_continuousAlternatingMapLinearEquiv]

/-- The Hodge star of `F`-valued forms commutes with continuous linear maps of the coefficients,
`⋆(T ∘ α) = T ∘ ⋆α`. -/
@[simp]
theorem valuedFormHodgeStar_compContinuousAlternatingMap (hkl : k + l = finrank ℝ E)
    (T : F →L[ℝ] G) (α : E [⋀^Fin k]→L[ℝ] F) :
    o.valuedFormHodgeStar hkl (T.compContinuousAlternatingMap α) =
      T.compContinuousAlternatingMap (o.valuedFormHodgeStar hkl α) := by
  apply (continuousAlternatingMapLinearEquiv ℝ E l G).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_compContinuousAlternatingMap,
    continuousAlternatingMapLinearEquiv_compContinuousAlternatingMap,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar, vectorFormHodgeStar_comp]

/-- The Hodge star of `F`-valued forms commutes with scalars acting on the coefficients, such as
complex scalars on a complex vector space. -/
@[simp]
theorem valuedFormHodgeStar_smul (hkl : k + l = finrank ℝ E) {S : Type*} [Monoid S]
    [DistribMulAction S F] [ContinuousConstSMul S F] [SMulCommClass ℝ S F] (c : S)
    (α : E [⋀^Fin k]→L[ℝ] F) :
    o.valuedFormHodgeStar hkl (c • α) = c • o.valuedFormHodgeStar hkl α := by
  ext v
  simp [valuedFormHodgeStar_apply]

/-- On real-valued forms the Hodge star of vector-valued forms is the Hodge star of forms. -/
@[simp]
theorem valuedFormHodgeStar_eq_formHodgeStar (hkl : k + l = finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] ℝ) : o.valuedFormHodgeStar hkl α = o.formHodgeStar hkl α := by
  apply (continuousAlternatingMapLinearEquiv ℝ E l ℝ).injective
  rw [continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    vectorFormHodgeStar_continuousAlternatingMapLinearEquiv]

/-- **The square of the Hodge star of vector-valued forms**: `⋆⋆α = (-1) ^ (k l) α` for an
`F`-valued `k`-form `α`. -/
theorem valuedFormHodgeStar_valuedFormHodgeStar (hkl : k + l = finrank ℝ E)
    (hlk : l + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F) :
    o.valuedFormHodgeStar hlk (o.valuedFormHodgeStar hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  apply (continuousAlternatingMapLinearEquiv ℝ E k F).injective
  rw [map_smul, continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    continuousAlternatingMapLinearEquiv_valuedFormHodgeStar,
    vectorFormHodgeStar_vectorFormHodgeStar]

end Valued

section Wedge

open ContinuousAlternatingMap

variable {F₁ F₂ F₃ : Type*}
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousAdd F₁] [ContinuousSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousAdd F₂] [ContinuousSMul ℝ F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousSMul ℝ F₃]

/-- **The wedge characterization of the Hodge star of vector-valued forms**: for a continuous
bilinear pairing `μ`, an `F₁`-valued `k`-form `α` and an `F₂`-valued `k`-form `β`,
`α ∧_μ ⋆β = (∑ᵢ μ (α cᵢ) (β cᵢ)) vol` for every orthonormal basis `(cᵢ)` of `⋀ᵏ E`, where `α cᵢ`
is the value of the linear map on `⋀ᵏ E` induced by `α`, and `vol` is the volume form of the
orientation read in degree `k + l = finrank ℝ E`. -/
theorem pairedWedge_valuedFormHodgeStar_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (hkl : k + l = finrank ℝ E)
    {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℝ (⋀[ℝ]^k E)) (α : E [⋀^Fin k]→L[ℝ] F₁)
    (β : E [⋀^Fin k]→L[ℝ] F₂) (v : Fin (k + l) → E) :
    pairedWedge μ hμ α (o.valuedFormHodgeStar hkl β) v =
      o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) •
        ∑ i, μ (continuousAlternatingMapLinearEquiv ℝ E k F₁ α (c i))
          (continuousAlternatingMapLinearEquiv ℝ E k F₂ β (c i)) := by
  classical
  -- Expand both forms in the basis; the pairing of the real forms of `cᵢ` and `cⱼ` is `δᵢⱼ`.
  conv_lhs =>
    rw [← sum_smulRight_alternatingFormEquiv c α, ← sum_smulRight_alternatingFormEquiv c β]
  rw [_root_.map_sum, pairedWedge_sum_left, _root_.sum_apply]
  simp_rw [pairedWedge_sum_right, _root_.sum_apply, valuedFormHodgeStar_smulRight,
    pairedWedge_smulRight_smulRight, smulRight_apply, ← wedge_def, wedge_formHodgeStar_apply,
    alternatingFormInner_alternatingFormEquiv, c.inner_eq_ite]
  simp [ite_smul, Finset.smul_sum]

end Wedge

/-! ### The even middle degree -/

section Even

variable (hk : Even k) (hkk : k + k = finrank ℝ E)
include hk

/-- In an even middle degree the Hodge star of vector-valued forms is precomposition with `⋆`. -/
theorem vectorFormHodgeStar_apply_of_even (F : ⋀[ℝ]^k E →ₗ[ℝ] V) (x : ⋀[ℝ]^k E) :
    o.vectorFormHodgeStar hkk F x = F (o.hodgeStar hkk x) := by
  rw [vectorFormHodgeStar_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq, o.hodgeStar_hodgeStar_of_even hk]

/-- In an even middle degree the Hodge star of vector-valued forms is an involution. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormHodgeStar_of_even (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormHodgeStar hkk F) = F := by
  refine LinearMap.ext fun x ↦ ?_
  rw [o.vectorFormHodgeStar_apply_of_even hk, o.vectorFormHodgeStar_apply_of_even hk,
    o.hodgeStar_hodgeStar_of_even hk]

/-- In an even middle degree the Hodge star is self-adjoint for every pairing:
`⟨⋆F, G⟩ = ⟨F, ⋆G⟩`. -/
theorem vectorFormInner_vectorFormHodgeStar_left (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormHodgeStar hkk F) G =
      vectorFormInner B k F (o.vectorFormHodgeStar hkk G) := by
  conv_lhs => rw [← o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk hkk G]
  exact o.vectorFormInner_vectorFormHodgeStar B hkk F _

/-- **The density of the wedge square on decomposable forms**: for real-valued forms `α`, `β`,
vectors `X, Y ∈ V` and a positively oriented orthonormal basis `b`, in an even middle degree,
`⟨X α, ⋆(Y β)⟩ = B (X, Y) (α ∧ β)(b₁, …, bₙ)`. So `⟨F, ⋆G⟩` is the coefficient on `b` of the
wedge of `F` and `G` paired by `B`. -/
theorem vectorFormInner_smulRight_vectorFormHodgeStar_smulRight (B : LinearMap.BilinForm ℝ V)
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : b.toBasis.orientation = o)
    (α β : E [⋀^Fin k]→L[ℝ] ℝ) (X Y : V) :
    vectorFormInner B k ((continuousAlternatingMapLinearEquiv ℝ E k ℝ α).smulRight X)
        (o.vectorFormHodgeStar hkk ((continuousAlternatingMapLinearEquiv ℝ E k ℝ β).smulRight Y)) =
      B X Y * α.wedge β (b ∘ finCongr (hkk.trans _i.out)) := by
  rw [vectorFormHodgeStar_smulRight, vectorFormInner_smulRight_smulRight,
    vectorFormHodgeStar_continuousAlternatingMapLinearEquiv,
    vectorFormInner_mul_continuousAlternatingMapLinearEquiv,
    o.wedge_apply_orthonormalBasis hk hkk b hb]

/-! ### Self-dual and anti-self-dual parts -/

omit hk

/-- The **self-dual part** `F⁺ = (F + ⋆F) / 2` of a middle-degree vector-valued form. -/
def vectorFormSelfDualPart : (⋀[ℝ]^k E →ₗ[ℝ] V) →ₗ[ℝ] ⋀[ℝ]^k E →ₗ[ℝ] V :=
  (2⁻¹ : ℝ) • (LinearMap.id + (o.vectorFormHodgeStar hkk).toLinearMap)

/-- The **anti-self-dual part** `F⁻ = (F - ⋆F) / 2` of a middle-degree vector-valued form. -/
def vectorFormAntiSelfDualPart : (⋀[ℝ]^k E →ₗ[ℝ] V) →ₗ[ℝ] ⋀[ℝ]^k E →ₗ[ℝ] V :=
  (2⁻¹ : ℝ) • (LinearMap.id - (o.vectorFormHodgeStar hkk).toLinearMap)

/-- The self-dual part is `F⁺ = (F + ⋆F) / 2`. -/
theorem vectorFormSelfDualPart_apply (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F = (2⁻¹ : ℝ) • (F + o.vectorFormHodgeStar hkk F) :=
  (rfl)

/-- The anti-self-dual part is `F⁻ = (F - ⋆F) / 2`. -/
theorem vectorFormAntiSelfDualPart_apply (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk F = (2⁻¹ : ℝ) • (F - o.vectorFormHodgeStar hkk F) :=
  (rfl)

/-- The self-dual part of the decomposable form `X ⟪ω, ·⟫` is `X ⟪(ω + ⋆ω) / 2, ·⟫`. -/
theorem vectorFormSelfDualPart_smulRight_innerₗ (ω : ⋀[ℝ]^k E) (X : V) :
    o.vectorFormSelfDualPart hkk ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) =
      (innerₗ (⋀[ℝ]^k E) ((2⁻¹ : ℝ) • (ω + o.hodgeStar hkk ω))).smulRight X := by
  rw [vectorFormSelfDualPart_apply, vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    innerₗ_apply_apply, real_inner_smul_left, inner_add_left]
  module

/-- The anti-self-dual part of the decomposable form `X ⟪ω, ·⟫` is `X ⟪(ω - ⋆ω) / 2, ·⟫`. -/
theorem vectorFormAntiSelfDualPart_smulRight_innerₗ (ω : ⋀[ℝ]^k E) (X : V) :
    o.vectorFormAntiSelfDualPart hkk ((innerₗ (⋀[ℝ]^k E) ω).smulRight X) =
      (innerₗ (⋀[ℝ]^k E) ((2⁻¹ : ℝ) • (ω - o.hodgeStar hkk ω))).smulRight X := by
  rw [vectorFormAntiSelfDualPart_apply, vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
    innerₗ_apply_apply, real_inner_smul_left, inner_sub_left]
  module

/-- A middle-degree form is the sum of its self-dual and anti-self-dual parts, `F = F⁺ + F⁻`. -/
@[simp]
theorem vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F + o.vectorFormAntiSelfDualPart hkk F = F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply]
  module

/-- The difference of the two parts is the Hodge star, `F⁺ - F⁻ = ⋆F`. -/
@[simp]
theorem vectorFormSelfDualPart_sub_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk F - o.vectorFormAntiSelfDualPart hkk F =
      o.vectorFormHodgeStar hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply]
  module

/-- The anti-self-dual part vanishes exactly when the form is self-dual: `F⁻ = 0 ↔ ⋆F = F`. -/
theorem vectorFormAntiSelfDualPart_eq_zero_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormAntiSelfDualPart hkk F = 0 ↔ o.vectorFormHodgeStar hkk F = F := by
  rw [vectorFormAntiSelfDualPart_apply, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero),
    sub_eq_zero, eq_comm]

/-- The self-dual part vanishes exactly when the form is anti-self-dual: `F⁺ = 0 ↔ ⋆F = -F`. -/
theorem vectorFormSelfDualPart_eq_zero_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormSelfDualPart hkk F = 0 ↔ o.vectorFormHodgeStar hkk F = -F := by
  rw [vectorFormSelfDualPart_apply, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero),
    add_eq_zero_iff_eq_neg']

/-- A form equals its self-dual part exactly when it is self-dual: `F⁺ = F ↔ ⋆F = F`. -/
theorem vectorFormSelfDualPart_eq_self_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormSelfDualPart hkk F = F ↔ o.vectorFormHodgeStar hkk F = F := by
  rw [← vectorFormAntiSelfDualPart_eq_zero_iff]
  nth_rw 2 [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  exact left_eq_add

/-- A form equals its anti-self-dual part exactly when it is anti-self-dual:
`F⁻ = F ↔ ⋆F = -F`. -/
theorem vectorFormAntiSelfDualPart_eq_self_iff {F : ⋀[ℝ]^k E →ₗ[ℝ] V} :
    o.vectorFormAntiSelfDualPart hkk F = F ↔ o.vectorFormHodgeStar hkk F = -F := by
  rw [← vectorFormSelfDualPart_eq_zero_iff]
  nth_rw 2 [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  exact right_eq_add

include hk

/-- The self-dual part is self-dual, `⋆F⁺ = F⁺`. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormSelfDualPart hkk F) =
      o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, map_smul, map_add,
    o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk, add_comm]

/-- The anti-self-dual part is anti-self-dual, `⋆F⁻ = -F⁻`. -/
@[simp]
theorem vectorFormHodgeStar_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormHodgeStar hkk (o.vectorFormAntiSelfDualPart hkk F) =
      -o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormAntiSelfDualPart_apply, map_smul, map_sub,
    o.vectorFormHodgeStar_vectorFormHodgeStar_of_even hk, ← smul_neg, neg_sub]

/-- The self-dual part of a self-dual part is itself, `(F⁺)⁺ = F⁺`. -/
@[simp]
theorem vectorFormSelfDualPart_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (o.vectorFormSelfDualPart hkk F) =
      o.vectorFormSelfDualPart hkk F :=
  (o.vectorFormSelfDualPart_eq_self_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)

/-- The anti-self-dual part of a self-dual part vanishes, `(F⁺)⁻ = 0`. -/
@[simp]
theorem vectorFormAntiSelfDualPart_vectorFormSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (o.vectorFormSelfDualPart hkk F) = 0 :=
  (o.vectorFormAntiSelfDualPart_eq_zero_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)

/-- The anti-self-dual part of an anti-self-dual part is itself, `(F⁻)⁻ = F⁻`. -/
@[simp]
theorem vectorFormAntiSelfDualPart_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (o.vectorFormAntiSelfDualPart hkk F) =
      o.vectorFormAntiSelfDualPart hkk F :=
  (o.vectorFormAntiSelfDualPart_eq_self_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)

/-- The self-dual part of an anti-self-dual part vanishes, `(F⁻)⁺ = 0`. -/
@[simp]
theorem vectorFormSelfDualPart_vectorFormAntiSelfDualPart (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (o.vectorFormAntiSelfDualPart hkk F) = 0 :=
  (o.vectorFormSelfDualPart_eq_zero_iff hkk).mpr
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)

/-- A self-dual form and an anti-self-dual form are orthogonal for every pairing. -/
theorem vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq (B : LinearMap.BilinForm ℝ V)
    {F G : ⋀[ℝ]^k E →ₗ[ℝ] V} (hF : o.vectorFormHodgeStar hkk F = F)
    (hG : o.vectorFormHodgeStar hkk G = -G) : vectorFormInner B k F G = 0 := by
  have h := o.vectorFormInner_vectorFormHodgeStar_left hk hkk B F G
  rw [hF, hG, map_neg] at h
  linarith

/-- An anti-self-dual form and a self-dual form are orthogonal for every pairing. -/
theorem vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq_neg (B : LinearMap.BilinForm ℝ V)
    {F G : ⋀[ℝ]^k E →ₗ[ℝ] V} (hF : o.vectorFormHodgeStar hkk F = -F)
    (hG : o.vectorFormHodgeStar hkk G = G) : vectorFormInner B k F G = 0 := by
  have h := o.vectorFormInner_vectorFormHodgeStar_left hk hkk B F G
  rw [hF, hG, map_neg, LinearMap.neg_apply] at h
  linarith

/-- The self-dual part of `F` is orthogonal to the anti-self-dual part of `G`. -/
@[simp]
theorem vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart
    (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormAntiSelfDualPart hkk G) =
      0 :=
  o.vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq hk hkk B
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk F)
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk G)

/-- The anti-self-dual part of `F` is orthogonal to the self-dual part of `G`. -/
@[simp]
theorem vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart
    (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) =
      0 :=
  o.vectorFormInner_eq_zero_of_vectorFormHodgeStar_eq_neg hk hkk B
    (o.vectorFormHodgeStar_vectorFormAntiSelfDualPart hk hkk F)
    (o.vectorFormHodgeStar_vectorFormSelfDualPart hk hkk G)

/-- **The self-dual splitting is orthogonal**: `⟨F, G⟩ = ⟨F⁺, G⁺⟩ + ⟨F⁻, G⁻⟩`; in particular
`|F|² = |F⁺|² + |F⁻|²`. -/
theorem vectorFormInner_eq_add (B : LinearMap.BilinForm ℝ V) (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F G =
      vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) +
        vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F)
          (o.vectorFormAntiSelfDualPart hkk G) := by
  conv_lhs => rw [← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F,
    ← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk G]
  simp only [map_add, LinearMap.add_apply,
    o.vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart hk,
    o.vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart hk]
  ring

/-- **The density of the wedge square through the self-dual splitting**:
`⟨F, ⋆G⟩ = ⟨F⁺, G⁺⟩ - ⟨F⁻, G⁻⟩`; in particular `⋆⟨F ∧ F⟩ = ⟨F, ⋆F⟩ = |F⁺|² - |F⁻|²`. -/
theorem vectorFormInner_vectorFormHodgeStar_right_eq_sub (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    vectorFormInner B k F (o.vectorFormHodgeStar hkk G) =
      vectorFormInner B k (o.vectorFormSelfDualPart hkk F) (o.vectorFormSelfDualPart hkk G) -
        vectorFormInner B k (o.vectorFormAntiSelfDualPart hkk F)
          (o.vectorFormAntiSelfDualPart hkk G) := by
  conv_lhs => rw [← o.vectorFormSelfDualPart_sub_vectorFormAntiSelfDualPart hkk G,
    ← o.vectorFormSelfDualPart_add_vectorFormAntiSelfDualPart hkk F]
  simp only [map_add, map_sub, LinearMap.add_apply,
    o.vectorFormInner_vectorFormSelfDualPart_vectorFormAntiSelfDualPart hk,
    o.vectorFormInner_vectorFormAntiSelfDualPart_vectorFormSelfDualPart hk]
  ring

/-- **The pointwise Bogomol'nyi inequality** `|⋆⟨F ∧ F⟩| ≤ |F|²`: for a positive semidefinite
`B`, `|⟨F, ⋆F⟩| ≤ ⟨F, F⟩`. -/
theorem abs_vectorFormInner_vectorFormHodgeStar_le {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsNonneg) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    |vectorFormInner B k F (o.vectorFormHodgeStar hkk F)| ≤ vectorFormInner B k F F := by
  have h₁ := (isNonneg_vectorFormInner (k := k) (E := E) hB).nonneg (o.vectorFormSelfDualPart hkk F)
  have h₂ := (isNonneg_vectorFormInner (k := k) (E := E) hB).nonneg
    (o.vectorFormAntiSelfDualPart hkk F)
  rw [o.vectorFormInner_vectorFormHodgeStar_right_eq_sub hk hkk,
    o.vectorFormInner_eq_add hk hkk B F F, abs_le]
  constructor <;> linarith

/-- **The equality case of the Bogomol'nyi inequality**: for a positive definite `B`,
`|⟨F, ⋆F⟩| = ⟨F, F⟩` exactly when `F` is anti-self-dual (`F⁺ = 0`) or self-dual (`F⁻ = 0`). -/
theorem abs_vectorFormInner_vectorFormHodgeStar_eq_iff {B : LinearMap.BilinForm ℝ V}
    (hB : B.toQuadraticMap.PosDef) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    |vectorFormInner B k F (o.vectorFormHodgeStar hkk F)| = vectorFormInner B k F F ↔
      o.vectorFormSelfDualPart hkk F = 0 ∨ o.vectorFormAntiSelfDualPart hkk F = 0 := by
  have hB' : (vectorFormInner B k : LinearMap.BilinForm ℝ (⋀[ℝ]^k E →ₗ[ℝ] V)).IsNonneg :=
    isNonneg_vectorFormInner ⟨hB.nonneg⟩
  have h₁ := hB'.nonneg (o.vectorFormSelfDualPart hkk F)
  have h₂ := hB'.nonneg (o.vectorFormAntiSelfDualPart hkk F)
  rw [o.vectorFormInner_vectorFormHodgeStar_right_eq_sub hk hkk,
    o.vectorFormInner_eq_add hk hkk B F F,
    ← vectorFormInner_self_eq_zero hB (F := o.vectorFormSelfDualPart hkk F),
    ← vectorFormInner_self_eq_zero hB (F := o.vectorFormAntiSelfDualPart hkk F)]
  constructor
  · intro h
    rcases (abs_eq (add_nonneg h₁ h₂)).mp h with h | h
    · right
      linarith
    · left
      linarith
  · rintro (h | h) <;> rw [h]
    · rw [zero_sub, zero_add, abs_neg, abs_of_nonneg h₂]
    · rw [sub_zero, add_zero, abs_of_nonneg h₁]

omit hk

/-- The self-dual part commutes with every linear map of the values, such as `Ad(g)` on a Lie
algebra. -/
@[simp]
theorem vectorFormSelfDualPart_comp (T : V →ₗ[ℝ] W) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormSelfDualPart hkk (T ∘ₗ F) = T ∘ₗ o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormSelfDualPart_apply, vectorFormHodgeStar_comp,
    LinearMap.comp_smul, LinearMap.comp_add]

/-- The anti-self-dual part commutes with every linear map of the values, such as `Ad(g)` on a Lie
algebra. -/
@[simp]
theorem vectorFormAntiSelfDualPart_comp (T : V →ₗ[ℝ] W) (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    o.vectorFormAntiSelfDualPart hkk (T ∘ₗ F) = T ∘ₗ o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormAntiSelfDualPart_apply, vectorFormAntiSelfDualPart_apply, vectorFormHodgeStar_comp,
    LinearMap.comp_smul, LinearMap.comp_sub]

/-- Reversing the orientation turns the self-dual part into the anti-self-dual part. -/
@[simp]
theorem vectorFormSelfDualPart_neg_orientation (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormSelfDualPart hkk F = o.vectorFormAntiSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply,
    vectorFormHodgeStar_neg_orientation, ← sub_eq_add_neg]

/-- Reversing the orientation turns the anti-self-dual part into the self-dual part. -/
@[simp]
theorem vectorFormAntiSelfDualPart_neg_orientation (F : ⋀[ℝ]^k E →ₗ[ℝ] V) :
    (-o).vectorFormAntiSelfDualPart hkk F = o.vectorFormSelfDualPart hkk F := by
  rw [vectorFormSelfDualPart_apply, vectorFormAntiSelfDualPart_apply,
    vectorFormHodgeStar_neg_orientation, sub_neg_eq_add]

end Even

end Orientation

/-! ### Two-forms in a four-dimensional frame -/

namespace Orientation

open LinearMap.BilinForm

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
include he

/-- **The pairing with a Hodge star in a positive frame**: for a positively oriented orthonormal
basis `e` in dimension four, with `F_ij = F (eᵢ ∧ eⱼ)`, `⟨F, ⋆G⟩` is
`B (F₀₁, G₂₃) - B (F₀₂, G₁₃) + B (F₀₃, G₁₂) + B (F₁₂, G₀₃) - B (F₁₃, G₀₂) + B (F₂₃, G₀₁)`. -/
theorem vectorFormInner_vectorFormHodgeStar_fin_four (B : LinearMap.BilinForm ℝ V)
    (F G : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    vectorFormInner B 2 F (o.vectorFormHodgeStar hkl G) =
      B (F (ιMulti ℝ 2 ![e 0, e 1])) (G (ιMulti ℝ 2 ![e 2, e 3])) -
        B (F (ιMulti ℝ 2 ![e 0, e 2])) (G (ιMulti ℝ 2 ![e 1, e 3])) +
        B (F (ιMulti ℝ 2 ![e 0, e 3])) (G (ιMulti ℝ 2 ![e 1, e 2])) +
        B (F (ιMulti ℝ 2 ![e 1, e 2])) (G (ιMulti ℝ 2 ![e 0, e 3])) -
        B (F (ιMulti ℝ 2 ![e 1, e 3])) (G (ιMulti ℝ 2 ![e 0, e 2])) +
        B (F (ιMulti ℝ 2 ![e 2, e 3])) (G (ιMulti ℝ 2 ![e 0, e 1])) := by
  simp only [B.vectorFormInner_two_eq_sum_fin_four e, o.vectorFormHodgeStar_apply_of_even even_two,
    o.hodgeStar_ιMulti_zero_one hkl he, o.hodgeStar_ιMulti_zero_two hkl he,
    o.hodgeStar_ιMulti_zero_three hkl he, o.hodgeStar_ιMulti_one_two hkl he,
    o.hodgeStar_ιMulti_one_three hkl he, o.hodgeStar_ιMulti_two_three hkl he, map_neg]
  ring

/-- **The coefficients of a self-dual form in a positive frame**: for a positively oriented
orthonormal basis `e` in dimension four and `⋆ω = ω`, `ω₂₃ = ω₀₁`, `ω₁₃ = -ω₀₂` and `ω₁₂ = ω₀₃`,
where `ω_ij = ω (eᵢ ∧ eⱼ)`. -/
theorem apply_ιMulti_two_of_vectorFormHodgeStar_eq_self {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V}
    (hω : o.vectorFormHodgeStar hkl ω = ω) :
    ω (ιMulti ℝ 2 ![e 2, e 3]) = ω (ιMulti ℝ 2 ![e 0, e 1]) ∧
      ω (ιMulti ℝ 2 ![e 1, e 3]) = -ω (ιMulti ℝ 2 ![e 0, e 2]) ∧
      ω (ιMulti ℝ 2 ![e 1, e 2]) = ω (ιMulti ℝ 2 ![e 0, e 3]) := by
  have h (x : ⋀[ℝ]^2 E) : ω (o.hodgeStar hkl x) = ω x := by
    rw [← o.vectorFormHodgeStar_apply_of_even even_two hkl, hω]
  refine ⟨?_, ?_, ?_⟩
  · rw [← o.hodgeStar_ιMulti_zero_one hkl he, h]
  · rw [← neg_neg (ιMulti ℝ 2 ![e 1, e 3]), ← o.hodgeStar_ιMulti_zero_two hkl he, map_neg, h]
  · rw [← o.hodgeStar_ιMulti_zero_three hkl he, h]

/-- **The coefficients of an anti-self-dual form in a positive frame**: for a positively oriented
orthonormal basis `e` in dimension four and `⋆F = -F`, `F₂₃ = -F₀₁`, `F₁₃ = F₀₂` and
`F₁₂ = -F₀₃`, where `F_ij = F (eᵢ ∧ eⱼ)`. -/
theorem apply_ιMulti_two_of_vectorFormHodgeStar_eq_neg {F : ⋀[ℝ]^2 E →ₗ[ℝ] V}
    (hF : o.vectorFormHodgeStar hkl F = -F) :
    F (ιMulti ℝ 2 ![e 2, e 3]) = -F (ιMulti ℝ 2 ![e 0, e 1]) ∧
      F (ιMulti ℝ 2 ![e 1, e 3]) = F (ιMulti ℝ 2 ![e 0, e 2]) ∧
      F (ιMulti ℝ 2 ![e 1, e 2]) = -F (ιMulti ℝ 2 ![e 0, e 3]) := by
  have h (x : ⋀[ℝ]^2 E) : F (o.hodgeStar hkl x) = -F x := by
    rw [← o.vectorFormHodgeStar_apply_of_even even_two hkl, hF, LinearMap.neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← o.hodgeStar_ιMulti_zero_one hkl he, h]
  · rw [← neg_neg (ιMulti ℝ 2 ![e 1, e 3]), ← o.hodgeStar_ιMulti_zero_two hkl he, map_neg, h,
      neg_neg]
  · rw [← o.hodgeStar_ιMulti_zero_three hkl he, h]

/-- **The pairing of a self-dual form with itself in a positive frame**: for a positively oriented
orthonormal basis `e` in dimension four and `⋆ω = ω`,
`⟨ω, ω⟩ = 2 (B (ω₀₁, ω₀₁) + B (ω₀₂, ω₀₂) + B (ω₀₃, ω₀₃))`. -/
theorem vectorFormInner_self_of_vectorFormHodgeStar_eq_self (B : LinearMap.BilinForm ℝ V)
    {ω : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hω : o.vectorFormHodgeStar hkl ω = ω) :
    vectorFormInner B 2 ω ω =
      2 * (B (ω (ιMulti ℝ 2 ![e 0, e 1])) (ω (ιMulti ℝ 2 ![e 0, e 1])) +
        B (ω (ιMulti ℝ 2 ![e 0, e 2])) (ω (ιMulti ℝ 2 ![e 0, e 2])) +
        B (ω (ιMulti ℝ 2 ![e 0, e 3])) (ω (ιMulti ℝ 2 ![e 0, e 3]))) := by
  obtain ⟨h23, h13, h12⟩ := o.apply_ιMulti_two_of_vectorFormHodgeStar_eq_self hkl he hω
  rw [B.vectorFormInner_two_eq_sum_fin_four e, h23, h13, h12]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  ring

end Orientation
