/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.CompletionRepresentation
public import TauCeti.Analysis.HeisenbergModel.VacuumVector
import TauCeti.Analysis.HeisenbergModel.Unitary

/-!
# Stone–von Neumann uniqueness for representations with a vacuum vector

Let `e` be a vacuum for a Heisenberg datum `β` and a measure `μ` on `W`, `ℋ` the Hilbert space
completion of the reproducing model `M(β, e)` (`TauCeti.ReproducingModel.HilbertCompletion`), with
the embedding `j : M(β, e) → ℋ`, and `ϱ` a representation of `β` on a complex Hilbert space `H`
with a *vacuum vector* `ξ`: `⟪ξ, ϱ y ξ⟫ = e y` for every `y`.

The map `v ↦ ∫ v y • ϱ y ξ dμ(y)` turns the inner product `⟨·, ·⟩` of the model into that of `H`
(`TauCeti.HeisenbergDatum.Representation.inner_integrated_eq_innerSL`), so it extends to a linear
isometry `V : ℋ → H` with `V (j e) = ξ`. For translation invariant `μ`, `V` intertwines the
Heisenberg representation `ϱ_ℋ` of `ℋ` (`TauCeti.ReproducingModel.hilbertHeisenbergRep`) with `ϱ`,
and it is the only bounded operator `T : ℋ → H` with `T ϱ_ℋ(y) = ϱ(y) T` and `T (j e) = ξ`.

Suppose moreover that every bounded operator of `H` commuting with all `ϱ y` is a scalar. Then:
* every bounded operator `T : ℋ → H` with `T ϱ_ℋ(y) = ϱ(y) T` is the multiple `⟪ξ, T (j e)⟫ • V`;
* `V` is onto: it is a unitary isomorphism `ℋ ≃ H` carrying `ϱ_ℋ` to `ϱ`. This is the uniqueness
  theorem of Stone and von Neumann for an irreducible representation with a vacuum vector, with
  irreducibility in the form that the commutant consists of scalars;
* for a multiplier `Δ` whose cocycle is `1`, a bounded operator `A` of `H` satisfies
  `A ϱ(y) = ϱ(g • y) A` for every `y` and `⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹` exactly when it is the
  transport `V ω_ℋ(g) V⁻¹` of the Weil operator `ω_ℋ(g)` of `ℋ`
  (`TauCeti.ReproducingModel.hilbertWeilRep`).
* these transports form the *Weil representation* `ω_H` of `G` on `H`, a homomorphism to the
  unitary operators of `H`, strongly continuous when `G` is first countable. It extends the Weil
  representation `ω` of the model: if the coefficient `v = (y ↦ ⟪ϱ y ξ, φ⟫)` of `φ ∈ H` is
  integrable, then the coefficient of `ω_H(g) φ` is `ω(g) v`, and so it is integrable too.

The finite and the smooth forms of the Stone–von Neumann theorem, for Heisenberg groups of finite
and of locally constant data, are in `TauCeti.RepresentationTheory.Heisenberg.StoneVonNeumann` and
`TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Uniqueness.Basic`.

## Main definitions

* `TauCeti.HeisenbergDatum.Representation.vacuumIsometry`: the linear isometry `V : ℋ → H`.
* `TauCeti.HeisenbergDatum.Representation.vacuumEquiv`: when the commutant of `ϱ` consists of
  scalars, `V` as a linear isometry equivalence `ℋ ≃ H`.
* `TauCeti.HeisenbergDatum.Representation.vacuumWeilRep`: for a multiplier whose cocycle is `1`,
  the Weil representation `ω_H : g ↦ V ω_ℋ(g) V⁻¹` of `G` on `H`.
* `TauCeti.HeisenbergDatum.Representation.vacuumWeilStrongUnitary`: `ω_H` with values in
  `TauCeti.StrongUnitary ℂ H`.

## Main results

* `TauCeti.HeisenbergDatum.Representation.vacuumIsometry_toHilbertCompletion`,
  `TauCeti.HeisenbergDatum.Representation.vacuumIsometry_vacuum`: `V (j v) = ∫ v y • ϱ y ξ dμ(y)`
  and `V (j e) = ξ`.
* `TauCeti.HeisenbergDatum.Representation.vacuumIsometry_hilbertHeisenbergRep`: for translation
  invariant `μ`, `V ϱ_ℋ(y) = ϱ(y) V`.
* `TauCeti.HeisenbergDatum.Representation.eq_vacuumIsometry_of_intertwines`: for translation
  invariant `μ`, a bounded operator `T` with `T ϱ_ℋ(y) = ϱ(y) T` and `T (j e) = ξ` is `V`.
* `TauCeti.HeisenbergDatum.Representation.eq_smul_vacuumIsometry_of_intertwines`: for translation
  invariant `μ` and scalar commutant, such a `T` is `⟪ξ, T (j e)⟫ • V`.
* `TauCeti.HeisenbergDatum.Representation.vacuumIsometry_surjective`: for translation invariant
  `μ` and scalar commutant, `V` is onto.
* `TauCeti.HeisenbergDatum.Representation.vacuumEquiv_symm_apply_of_integrable`: for translation
  invariant `μ` and scalar commutant, `V⁻¹ φ = j (y ↦ ⟪ϱ y ξ, φ⟫)` when this coefficient of `φ` is
  integrable.
* `TauCeti.HeisenbergDatum.Representation.eq_conjStarAlgEquiv_hilbertWeilRep_iff`: for translation
  invariant `μ` and scalar commutant, `V ω_ℋ(g) V⁻¹` is the only bounded operator `A` of `H` with
  `A ϱ(y) = ϱ(g • y) A` and `⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹`, and it has these two properties.
* `TauCeti.HeisenbergDatum.Representation.eq_vacuumWeilRep_iff`: `ω_H(g)` is the only bounded
  operator `A` of `H` with `A ϱ(y) = ϱ(g • y) A` and `⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹`.
* `TauCeti.HeisenbergDatum.Representation.vacuumWeilRep_apply_apply`,
  `TauCeti.HeisenbergDatum.Representation.inner_vacuumWeilRep`: `ω_H(g)` has these two
  properties.
* `TauCeti.HeisenbergDatum.Representation.inner_apply_vacuumWeilRep_of_integrable`,
  `TauCeti.HeisenbergDatum.Representation.integrable_inner_apply_vacuumWeilRep`: if the
  coefficient `v` of `φ` is integrable, then `⟪ϱ x ξ, ω_H(g) φ⟫ = (ω(g) v)(x)`, and this
  coefficient of `ω_H(g) φ` is integrable.
* `TauCeti.HeisenbergDatum.Representation.continuous_vacuumWeilStrongUnitary`: for first
  countable `G`, `ω_H` is strongly continuous.

## References

* The vacuum vectors and the integrated action are those of
  `TauCeti.Analysis.HeisenbergModel.VacuumVector`; the completion `ℋ`, its Heisenberg and Weil
  representations and Schur's lemma on `ℋ` are those of
  `TauCeti.Analysis.HeisenbergModel.CompletionRepresentation`.
* The Weil representation `ω` of the model is that of
  `TauCeti.Analysis.HeisenbergModel.WeilOperators`.
-/

public noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel
open ContinuousLinearMap (denseRange_toHilbertCompletion ext_toHilbertCompletion
  inner_toHilbertCompletion)

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [β.IsVacuum μ e]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ϱ : β.Representation H) {ξ : H} (hξ : ∀ y, ⟪ξ, ϱ y ξ⟫_ℂ = e y)

/-! ### The vacuum isometry -/

variable (μ) in
/-- The *vacuum isometry* of a vacuum vector `ξ` (`⟪ξ, ϱ y ξ⟫ = e y` for every `y`): the linear
isometry `V` of the Hilbert space completion `ℋ` of the model into `H` with
`V (j v) = ∫ v y • ϱ y ξ dμ(y)` (`vacuumIsometry_toHilbertCompletion`). -/
def vacuumIsometry : HilbertCompletion β μ e →ₗᵢ[ℂ] H :=
  innerSL.fromHilbertCompletionIsometry (conj_innerSL · ·) re_innerSL_self_pos
    ((ϱ.integrated μ e).flip ξ : ReproducingModel β μ e →ₗ[ℂ] H) fun v w ↦ by
      simpa using ϱ.inner_integrated_eq_innerSL hξ v w

/-- The vacuum isometry sends `j v` to `∫ v y • ϱ y ξ dμ(y)`. -/
@[simp]
theorem vacuumIsometry_toHilbertCompletion (v : ReproducingModel β μ e) :
    ϱ.vacuumIsometry μ hξ (toHilbertCompletion v) = ϱ.integrated μ e v ξ := by
  simp [vacuumIsometry]

/-- The vacuum isometry sends `j e` to the vacuum vector `ξ`. -/
theorem vacuumIsometry_vacuum :
    ϱ.vacuumIsometry μ hξ (toHilbertCompletion (vacuum : ReproducingModel β μ e)) = ξ := by
  rw [vacuumIsometry_toHilbertCompletion, ϱ.integrated_vacuum_apply_of_inner_apply hξ]

/-! ### Intertwining operators -/

section Invariant

variable [μ.IsAddLeftInvariant]

/-- For translation invariant `μ`, the vacuum isometry intertwines the Heisenberg representation
of the completion with `ϱ`: `V (ϱ_ℋ(y) f) = ϱ(y) (V f)`. -/
@[simp]
theorem vacuumIsometry_hilbertHeisenbergRep (y : W) (f : HilbertCompletion β μ e) :
    ϱ.vacuumIsometry μ hξ (hilbertHeisenbergRep β μ e y f) = ϱ y (ϱ.vacuumIsometry μ hξ f) := by
  refine denseRange_toHilbertCompletion.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simp

/-- The inner product between two copies of the model factors through the inner product
of their vacuum vectors. In particular, orthogonal vacuum vectors give orthogonal copies. -/
theorem inner_vacuumIsometry {a b : H}
    (ha : ∀ y, ⟪a, ϱ y a⟫_ℂ = e y) (hb : ∀ y, ⟪b, ϱ y b⟫_ℂ = e y)
    (v w : HilbertCompletion β μ e) :
    ⟪ϱ.vacuumIsometry μ ha v, ϱ.vacuumIsometry μ hb w⟫_ℂ = ⟪a, b⟫_ℂ * ⟪v, w⟫_ℂ := by
  let A := (ϱ.vacuumIsometry μ ha).toContinuousLinearMap
  let B := (ϱ.vacuumIsometry μ hb).toContinuousLinearMap
  let σ := hilbertHeisenbergRep β μ e
  have hcomm (y : W) : Commute (A.adjoint ∘L B) (σ y) := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (σ y), adjoint_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    simp only [A, B, σ, LinearIsometry.coe_toContinuousLinearMap,
      vacuumIsometry_hilbertHeisenbergRep]
    rw [← ϱ.adjoint_apply y, ContinuousLinearMap.adjoint_inner_left]
  have h := eq_smul_one_of_commute_hilbertHeisenbergRep _ hcomm
  simpa [A, B, ContinuousLinearMap.adjoint_inner_right, vacuumIsometry_vacuum,
    -vacuumIsometry_toHilbertCompletion, inner_smul_right] using
    congrArg (inner ℂ v) (DFunLike.congr_fun h w)

/-- A bounded operator `T` from the completion that intertwines its Heisenberg representation with
`ϱ`, composed with `j`, is `v ↦ ∫ v y • ϱ y (T (j e)) dμ(y)`. -/
private theorem comp_toHilbertCompletion_of_intertwines
    {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f)) :
    T ∘L toHilbertCompletion =
      (ϱ.integrated μ e).flip (T (toHilbertCompletion vacuum)) := by
  have h := ϱ.eq_flip_integrated_of_intertwines (T ∘L toHilbertCompletion)
    fun y v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ← hilbertHeisenbergRep_toHilbertCompletion, hT]
  rwa [ContinuousLinearMap.comp_apply] at h

/-- For translation invariant `μ`, a bounded operator `T` from the completion that intertwines its
Heisenberg representation with `ϱ` (`T ϱ_ℋ(y) = ϱ(y) T`) and sends `j e` to the vacuum vector `ξ`
is the vacuum isometry. -/
theorem eq_vacuumIsometry_of_intertwines {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f))
    (hTξ : T (toHilbertCompletion vacuum) = ξ) :
    T = (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap := by
  refine ext_toHilbertCompletion fun v ↦ ?_
  simpa [hTξ] using congr($(ϱ.comp_toHilbertCompletion_of_intertwines hT) v)

/-! ### Representations with scalar commutant -/

variable (hϱ : ∀ A : H →L[ℂ] H, (∀ y, Commute A (ϱ y)) → ∃ c : ℂ, A = c • 1)
include hϱ

/-- For translation invariant `μ`, if every bounded operator of `H` that commutes with all `ϱ y` is
a scalar, then a bounded operator `T` from the completion with `T ϱ_ℋ(y) = ϱ(y) T` is the multiple
`⟪ξ, T (j e)⟫ • V` of the vacuum isometry `V`. -/
theorem eq_smul_vacuumIsometry_of_intertwines {T : HilbertCompletion β μ e →L[ℂ] H}
    (hT : ∀ y f, T (hilbertHeisenbergRep β μ e y f) = ϱ y (T f)) :
    T = ⟪ξ, T (toHilbertCompletion vacuum)⟫_ℂ • (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap := by
  have hTj := ϱ.comp_toHilbertCompletion_of_intertwines hT
  -- `T (j e)` and `ξ` are fixed by the integrated action of the vacuum vector, so `T (j e)` is a
  -- multiple `c • ξ`, and `c = ⟪ξ, T (j e)⟫` as `‖ξ‖ = 1`.
  have hP : ϱ.integrated μ e vacuum (T (toHilbertCompletion vacuum)) =
      T (toHilbertCompletion vacuum) := by
    simpa using congr($hTj vacuum).symm
  have hξ1 := ϱ.norm_eq_one_of_inner_apply μ hξ
  obtain ⟨c, hc⟩ := ϱ.exists_eq_smul_of_integrated_vacuum hϱ hP
    (ϱ.integrated_vacuum_apply_of_inner_apply hξ) (ne_zero_of_norm_ne_zero (by simp [hξ1]))
  refine ext_toHilbertCompletion fun v ↦ ?_
  have hv := congr($hTj v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at hv
  simp [hv, hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ1]

/-- **Stone–von Neumann uniqueness**: for translation invariant `μ`, if every bounded operator of
`H` that commutes with all `ϱ y` is a scalar, then the vacuum isometry of a vacuum vector is onto.
-/
theorem vacuumIsometry_surjective : Function.Surjective (ϱ.vacuumIsometry μ hξ) := by
  set V := (ϱ.vacuumIsometry μ hξ).toContinuousLinearMap
  -- The adjoint `V*` also intertwines, so `V V*` commutes with every `ϱ y` and is a scalar `c`.
  have hV (y : W) : V ∘L hilbertHeisenbergRep β μ e y = ϱ y ∘L V :=
    ContinuousLinearMap.ext (ϱ.vacuumIsometry_hilbertHeisenbergRep hξ y)
  have hVadj (y : W) : V.adjoint ∘L ϱ y = hilbertHeisenbergRep β μ e y ∘L V.adjoint := by
    have h := congr(ContinuousLinearMap.adjoint $(hV (-y)))
    simp only [ContinuousLinearMap.adjoint_comp, adjoint_apply, neg_neg] at h
    exact h.symm
  have hcomm (y : W) : Commute (V ∘L V.adjoint) (ϱ y) := by
    ext f
    have h1 := congr($(hVadj y) f)
    have h2 := congr($(hV y) (V.adjoint f))
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    simp [ContinuousLinearMap.mul_def, h1, h2]
  obtain ⟨c, hc⟩ := hϱ _ hcomm
  -- `V V*` fixes `ξ = V (j e)` because `V* V = 1`, so the scalar `c` is `1`.
  have hξ0 : ξ ≠ 0 :=
    ne_zero_of_norm_ne_zero (by simp [ϱ.norm_eq_one_of_inner_apply μ hξ])
  have hξc : ξ = c • ξ := by
    have h := congr($hc (V (toHilbertCompletion vacuum)))
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply V.adjoint,
      LinearIsometry.adjoint_comp_self] at h
    simpa [V, ϱ.integrated_vacuum_apply_of_inner_apply hξ] using h
  have hc1 : c = 1 := smul_left_injective ℂ hξ0 (hξc.symm.trans (one_smul ℂ ξ).symm)
  exact fun f ↦ ⟨V.adjoint f, by simpa [hc1, V] using congr($hc f)⟩

variable (μ) in
/-- For translation invariant `μ` and scalar commutant, the vacuum isometry as a linear isometry
equivalence of the completion onto `H`. -/
def vacuumEquiv : HilbertCompletion β μ e ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective _ (ϱ.vacuumIsometry_surjective hξ hϱ)

/-- The vacuum equivalence acts as the vacuum isometry. -/
@[simp]
theorem vacuumEquiv_apply (f : HilbertCompletion β μ e) :
    ϱ.vacuumEquiv μ hξ hϱ f = ϱ.vacuumIsometry μ hξ f := by
  rw [vacuumEquiv]
  exact congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) f

/-- The inverse of the vacuum equivalence sends `ξ` to `j e`. -/
@[simp]
theorem vacuumEquiv_symm_apply_self :
    (ϱ.vacuumEquiv μ hξ hϱ).symm ξ = toHilbertCompletion vacuum := by
  rw [LinearIsometryEquiv.symm_apply_eq, vacuumEquiv_apply, vacuumIsometry_vacuum]

/-- The inverse of the vacuum equivalence sends a vector `φ` whose coefficient
`y ↦ ⟪ϱ y ξ, φ⟫` is integrable to `j` of that coefficient, which lies in the model by the
reproducing identity `integral_inner_apply_mul_kernel`. -/
theorem vacuumEquiv_symm_apply_of_integrable (φ : H) (hφ : Integrable (fun y ↦ ⟪ϱ y ξ, φ⟫_ℂ) μ) :
    (ϱ.vacuumEquiv μ hξ hϱ).symm φ =
      toHilbertCompletion (ReproducingModel.mk _ hφ (ϱ.integral_inner_apply_mul_kernel hξ φ)) := by
  -- Both sides have the same inner product `∫ conj (w y) * ⟪ϱ y ξ, φ⟫ dμ(y)` with every `j w`,
  -- and these are dense in the completion.
  refine denseRange_toHilbertCompletion.eq_of_inner_right ℂ fun w ↦ ?_
  rw [← (ϱ.vacuumEquiv μ hξ hϱ).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    vacuumEquiv_apply, vacuumIsometry_toHilbertCompletion, inner_integrated_left,
    inner_toHilbertCompletion, innerSL_apply]
  simp only [ReproducingModel.mk_apply]

/-- The vacuum isometry undoes the inverse of the vacuum equivalence. -/
@[simp]
theorem vacuumIsometry_vacuumEquiv_symm_apply (f : H) :
    ϱ.vacuumIsometry μ hξ ((ϱ.vacuumEquiv μ hξ hϱ).symm f) = f := by
  rw [← vacuumEquiv_apply ϱ hξ hϱ, LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of the vacuum equivalence undoes the vacuum isometry. -/
@[simp]
theorem vacuumEquiv_symm_vacuumIsometry_apply (f : HilbertCompletion β μ e) :
    (ϱ.vacuumEquiv μ hξ hϱ).symm (ϱ.vacuumIsometry μ hξ f) = f := by
  rw [← vacuumEquiv_apply ϱ hξ hϱ, LinearIsometryEquiv.symm_apply_apply]

/-- The inverse of the vacuum equivalence intertwines `ϱ` with the Heisenberg representation of
the completion: `ϱ_ℋ(y) (V⁻¹ f) = V⁻¹ (ϱ(y) f)`. -/
@[simp]
theorem hilbertHeisenbergRep_vacuumEquiv_symm (y : W) (f : H) :
    hilbertHeisenbergRep β μ e y ((ϱ.vacuumEquiv μ hξ hϱ).symm f) =
      (ϱ.vacuumEquiv μ hξ hϱ).symm (ϱ y f) := by
  rw [eq_comm, LinearIsometryEquiv.symm_apply_eq]
  simp

/-! ### The Weil operators -/

variable {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  (Δ : β.Multiplier μ G) (hc : ∀ g h, Δ.cocycle e g h = 1)

/-- **Uniqueness of the Weil operators on `H`**: for translation invariant `μ` and scalar
commutant, a bounded operator `A` of `H` satisfies `A ϱ(y) = ϱ(g • y) A` for every `y` and
`⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹` exactly when it is the transport `V ω_ℋ(g) V⁻¹` of the Weil operator
`ω_ℋ(g)` of the completion by the vacuum equivalence `V`. -/
theorem eq_conjStarAlgEquiv_hilbertWeilRep_iff {g : G} {A : H →L[ℂ] H} :
    A = (ϱ.vacuumEquiv μ hξ hϱ).conjStarAlgEquiv (hilbertWeilRep Δ hc g) ↔
      (∀ y f, A (ϱ y f) = ϱ (g • y) (A f)) ∧ ⟪ξ, A ξ⟫_ℂ = (conj (Δ g))⁻¹ := by
  refine ⟨?_, fun ⟨hA, hAξ⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨fun y f ↦ ?_, ?_⟩
    · simp [← hilbertHeisenbergRep_vacuumEquiv_symm, hilbertWeilRep_hilbertHeisenbergRep]
    · have h := (ϱ.vacuumEquiv μ hξ hϱ).inner_map_map (toHilbertCompletion vacuum)
        ((hilbertWeilRep Δ hc g : HilbertCompletion β μ e →L[ℂ] HilbertCompletion β μ e)
          (toHilbertCompletion vacuum))
      rw [inner_vacuum_hilbertWeilRep] at h
      simpa [ϱ.integrated_vacuum_apply_of_inner_apply hξ] using h
  · -- `V⁻¹ A V` has the two properties on the completion, so it is `ω_ℋ(g)`.
    rw [← StarAlgEquiv.symm_apply_eq]
    refine eq_hilbertWeilRep Δ hc (fun y f ↦ ?_) ?_
    · simp [hA]
    · simpa [hAξ, ϱ.integrated_vacuum_apply_of_inner_apply hξ] using
        (ϱ.vacuumEquiv μ hξ hϱ).symm.inner_map_map ξ (A ξ)

variable (μ) in
/-- The *Weil representation* `ω_H` of `H`, for translation invariant `μ`, scalar commutant and a
multiplier `Δ` whose cocycle is `1`: the homomorphism `g ↦ V ω_ℋ(g) V⁻¹` from `G` to the unitary
operators of `H`, where `ω_ℋ` is the Weil representation of the completion
(`TauCeti.ReproducingModel.hilbertWeilRep`) and `V` is the vacuum equivalence. The operator
`ω_H(g)` is the only bounded operator `A` of `H` with `A ϱ(y) = ϱ(g • y) A` for every `y` and
`⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹` (`eq_vacuumWeilRep_iff`), and it has these two properties
(`vacuumWeilRep_apply_apply`, `inner_vacuumWeilRep`). -/
def vacuumWeilRep : G →* unitary (H →L[ℂ] H) :=
  (Unitary.map (StarMonoidHom.ofClass (ϱ.vacuumEquiv μ hξ hϱ).conjStarAlgEquiv)).toMonoidHom.comp
    (hilbertWeilRep Δ hc)

/-- `ω_H(g)` is the transport `V ω_ℋ(g) V⁻¹` of the Weil operator of the completion by the vacuum
equivalence `V`. -/
theorem coe_vacuumWeilRep (g : G) :
    (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) =
      (ϱ.vacuumEquiv μ hξ hϱ).conjStarAlgEquiv (hilbertWeilRep Δ hc g) := by
  simp [vacuumWeilRep]

/-- **Characterization of the Weil operators of `H`**: a bounded operator `A` of `H` is `ω_H(g)` if
and only if `A ϱ(y) = ϱ(g • y) A` for every `y` and `⟪ξ, A ξ⟫ = (conj (Δ g))⁻¹`. -/
theorem eq_vacuumWeilRep_iff {g : G} {A : H →L[ℂ] H} :
    A = (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) ↔
      (∀ y f, A (ϱ y f) = ϱ (g • y) (A f)) ∧ ⟪ξ, A ξ⟫_ℂ = (conj (Δ g))⁻¹ := by
  rw [coe_vacuumWeilRep, eq_conjStarAlgEquiv_hilbertWeilRep_iff]

/-- **The Weil operators move the operators of `ϱ`**: `ω_H(g) ϱ(y) = ϱ(g • y) ω_H(g)`. -/
theorem vacuumWeilRep_apply_apply (g : G) (y : W) (f : H) :
    (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) (ϱ y f) =
      ϱ (g • y) ((ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) f) :=
  ((ϱ.eq_vacuumWeilRep_iff hξ hϱ Δ hc).1 rfl).1 y f

/-- **The vacuum coefficient of `ω_H`**: `⟪ξ, ω_H(g) ξ⟫ = (conj (Δ g))⁻¹`. -/
theorem inner_vacuumWeilRep (g : G) :
    ⟪ξ, (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) ξ⟫_ℂ = (conj (Δ g))⁻¹ :=
  ((ϱ.eq_vacuumWeilRep_iff hξ hϱ Δ hc).1 rfl).2

/-- **`ω_H` extends the Weil operators of the model**: if the coefficient `v = (y ↦ ⟪ϱ y ξ, φ⟫)` of
`φ` is integrable, so that it is a vector of the model, then the coefficient of `ω_H(g) φ` is
`ω(g) v`: `⟪ϱ x ξ, ω_H(g) φ⟫ = (ω(g) v)(x)` for every `x`. -/
theorem inner_apply_vacuumWeilRep_of_integrable (g : G) {φ : H}
    (hφ : Integrable (fun y ↦ ⟪ϱ y ξ, φ⟫_ℂ) μ) (x : W) :
    ⟪ϱ x ξ, (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) φ⟫_ℂ =
      weilRep e Δ hc g (ReproducingModel.mk _ hφ (ϱ.integral_inner_apply_mul_kernel hξ φ)) x := by
  -- `V⁻¹ φ = j v`, so `ω_H(g) φ = V (j (ω(g) v)) = ∫ (ω(g) v) y • ϱ y ξ dμ(y)`, and the
  -- coefficients of this vector are the values of `ω(g) v`.
  rw [coe_vacuumWeilRep, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    vacuumEquiv_symm_apply_of_integrable ϱ hξ hϱ φ hφ]
  simp [ϱ.inner_apply_integrated hξ]

/-- If the coefficient `y ↦ ⟪ϱ y ξ, φ⟫` of `φ` is integrable, so is the coefficient
`x ↦ ⟪ϱ x ξ, ω_H(g) φ⟫` of `ω_H(g) φ`. -/
theorem integrable_inner_apply_vacuumWeilRep (g : G) {φ : H}
    (hφ : Integrable (fun y ↦ ⟪ϱ y ξ, φ⟫_ℂ) μ) :
    Integrable (fun x ↦ ⟪ϱ x ξ, (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) φ⟫_ℂ) μ := by
  simpa only [ϱ.inner_apply_vacuumWeilRep_of_integrable hξ hϱ Δ hc g hφ] using
    (weilRep e Δ hc g _).integrable

variable (μ) in
/-- The Weil representation `ω_H` as a homomorphism to the unitary group of `H` with the strong
operator topology. -/
def vacuumWeilStrongUnitary : G →* StrongUnitary ℂ H :=
  StrongUnitary.mulEquivUnitary.symm.toMonoidHom.comp (ϱ.vacuumWeilRep μ hξ hϱ Δ hc)

/-- `vacuumWeilStrongUnitary` acts as `ω_H(g)`. -/
@[simp]
theorem vacuumWeilStrongUnitary_apply (g : G) (f : H) :
    ϱ.vacuumWeilStrongUnitary μ hξ hϱ Δ hc g f =
      (ϱ.vacuumWeilRep μ hξ hϱ Δ hc g : H →L[ℂ] H) f := by
  simp [vacuumWeilStrongUnitary]

/-- **The Weil representation of `H` is strongly continuous**: for a first countable group `G`,
`ω_H` is continuous into the unitary group of `H` with the strong operator topology. -/
theorem continuous_vacuumWeilStrongUnitary [FirstCountableTopology G] :
    Continuous (ϱ.vacuumWeilStrongUnitary μ hξ hϱ Δ hc) := by
  -- The orbit of `f` is `g ↦ V (ω_ℋ(g) (V⁻¹ f))`, and the orbits of `ω_ℋ` are continuous.
  refine StrongUnitary.continuous_iff_forall_continuous.2 fun f ↦ ?_
  have h := StrongUnitary.continuous_iff_forall_continuous.1
    (continuous_hilbertWeilStrongUnitary Δ hc) ((ϱ.vacuumEquiv μ hξ hϱ).symm f)
  simp only [hilbertWeilStrongUnitary_apply] at h
  simp only [vacuumWeilStrongUnitary_apply, coe_vacuumWeilRep,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact (ϱ.vacuumEquiv μ hξ hϱ).continuous.comp h

end Invariant

end TauCeti.HeisenbergDatum.Representation
