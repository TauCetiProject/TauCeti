/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
public import TauCeti.Geometry.Symplectic.Cotangent.Reflexive
public import TauCeti.Geometry.Symplectic.Polarization.Basic
public import TauCeti.Geometry.Symplectic.Polarization.Section
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The vertical polarization of the linear cotangent space

On the linear cotangent space `V × V*`, with `V* = StrongDual ℝ V` and the canonical symplectic
form `ω((q, α), (q', β)) = β(q) - α(q')` (`TauCeti.strongDualCotangentSmoothForm`), the
Liouville form `λ_(q, α)(δq, δα) = α(δq)` is a primitive, `ω = -dλ`. Its exact prequantum line
`d + iλ/ℏ` (`TauCeti.exactPrequantumConnection`) therefore has curvature `-iω/ℏ`
(`TauCeti.curvatureOperator_exactPrequantumConnection_of_mextDeriv_eq_neg`). The vertical
distribution, the cotangent fibre `0 × V*` at every point, is a real polarization: the
**Schrödinger** or vertical polarization. Since the cotangent bundle of a finite-dimensional space
`Q` is globally `Q × Q*` (`TauCeti.CotangentBundle.mpullback_modelSpaceDiffeomorph_constSmooth`),
this is the coordinate description of the vertical polarization of `T*Q` for Euclidean `Q`.

This file identifies the polarized sections and the action of the position and momentum
observables on them.

* The Liouville form vanishes on vertical vectors, so along them the connection is the ordinary
  derivative. A differentiable section is therefore polarized exactly when it is constant along
  each cotangent fibre, and the polarized differentiable sections are exactly the functions
  `φ ∘ Prod.fst` of the position, for differentiable `φ : V → ℂ`: quantum states are wave
  functions on the configuration space.
* For `a ∈ V*`, the Hamiltonian vector field of the position coordinate `a(q)` is the vertical
  field `(0, -a)`, so `Q_{a(q)}` acts on polarized sections by multiplication by `a(q)`.
* For `b ∈ V`, the Hamiltonian vector field of the momentum coordinate `α(b)` is `(b, 0)`, and the
  Liouville term cancels the function term: `Q_{α(b)} = iℏ ∂_b` on all sections. On a wave
  function, `Q_{α(b)} (φ ∘ Prod.fst) = iℏ (∂_b φ) ∘ Prod.fst`.
* The position and momentum coordinates have Poisson bracket `{a(q), α(b)} = a(b)`, and the
  operators satisfy the canonical commutation relation `[Q_{a(q)}, Q_{α(b)}] = -iℏ a(b)` on `C²`
  sections.

## Main declarations

* `TauCeti.cotangentLiouvilleSmoothForm`: the Liouville form as a smooth one-form on the model
  manifold `V × V*`, with `TauCeti.mextDeriv_cotangentLiouvilleSmoothForm` (`dλ = -ω`).
* `TauCeti.isRealPolarization_strongDualCotangentFiber`: the vertical polarization.
* `TauCeti.isPolarizedSection_strongDualCotangentFiber_iff` and
  `TauCeti.mem_complexPolarizedSections_strongDualCotangentFiber_iff`: polarized sections are the
  functions of the position.
* `TauCeti.hamiltonianVectorField_strongDualCotangentSmoothForm_position`,
  `TauCeti.hamiltonianVectorField_strongDualCotangentSmoothForm_momentum` and
  `TauCeti.poissonBracket_strongDualCotangentSmoothForm_position_momentum`: the Hamiltonian
  vector fields and the canonical Poisson bracket of the coordinates.
* `TauCeti.prequantumOperator_position_of_isPolarizedSection`,
  `TauCeti.prequantumOperator_momentum_apply`, `TauCeti.prequantumOperator_momentum_comp_fst` and
  `TauCeti.prequantumOperator_position_momentum_commutator`: the Schrödinger representation of the
  position and momentum observables and its canonical commutation relation.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Example 7.3 and
  Section 9.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Section 5.4.
-/

public noncomputable section

open Bundle NormedSpace VectorField
open scoped ContDiff Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The Liouville form as a smooth form -/

variable (V) in
/-- The Liouville form `λ_(q, α)(δq, δα) = α(δq)` (`TauCeti.cotangentLiouvilleForm`) as a smooth
one-form on the model manifold `V × V*`. -/
def cotangentLiouvilleSmoothForm :
    SmoothForm 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) ℝ 1 :=
  ⟨cotangentLiouvilleForm, IsSmoothForm.mem_smoothBundleForms <|
    isSmoothForm_modelSpace_iff.2 contDiff_cotangentLiouvilleForm⟩

/-- The underlying rough form of the smooth Liouville form is `TauCeti.cotangentLiouvilleForm`. -/
theorem cotangentLiouvilleSmoothForm_val :
    (cotangentLiouvilleSmoothForm V).val =
      (cotangentLiouvilleForm : RoughForm 𝓘(ℝ, V × StrongDual ℝ V) (V × StrongDual ℝ V) ℝ 1) :=
  (rfl)

/-- The smooth Liouville form evaluates a tangent vector `(δq, δα)` at `(q, α)` to `α(δq)`. -/
@[simp]
theorem cotangentLiouvilleSmoothForm_apply (x : V × StrongDual ℝ V)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x) :
    (cotangentLiouvilleSmoothForm V).val x v = x.2 (fromTangentSpace x (v 0)).1 := by
  rw [cotangentLiouvilleSmoothForm_val, fromTangentSpace_apply]
  -- The tangent vectors of the model manifold are elements of `V × V*` by definition.
  exact cotangentLiouvilleForm_apply x v

/-- **The Liouville form is a primitive of the canonical form**: `dλ = -ω`. -/
theorem mextDeriv_cotangentLiouvilleSmoothForm (x : V × StrongDual ℝ V) :
    mextDeriv (cotangentLiouvilleSmoothForm V).val x =
      -(strongDualCotangentSmoothForm V).val x := by
  ext v
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  rw [mextDeriv_eq_extDeriv, cotangentLiouvilleSmoothForm_val, neg_apply, ← hv,
    strongDualCotangentSmoothForm_apply, fromTangentSpace_apply, fromTangentSpace_apply]
  -- The goal is stated on the tangent space of the model manifold, which Mathlib identifies with
  -- `V × V*` by definition, so the linear identity closes it as a term.
  exact neg_eq_iff_eq_neg.1 (neg_extDeriv_cotangentLiouvilleForm_apply x ![v 0, v 1])

/-- The Liouville form vanishes on vertical vectors. -/
theorem cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber
    {x : V × StrongDual ℝ V} {v : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x}
    (hv : v ∈ strongDualCotangentFiber) :
    (cotangentLiouvilleSmoothForm V).val x ![v] = 0 := by
  rw [cotangentLiouvilleSmoothForm_apply, Matrix.cons_val_zero, fromTangentSpace_apply,
    (mem_strongDualCotangentFiber_iff v).1 hv, map_zero]

/-! ### The vertical polarization -/

/-- **The vertical polarization.** On a finite-dimensional space `V`, the cotangent fibre `0 × V*`,
taken at every point of `V × V*`, is a real polarization of the canonical symplectic form. -/
theorem isRealPolarization_strongDualCotangentFiber [FiniteDimensional ℝ V] :
    (isNondegenerate_strongDualCotangentSmoothForm (V := V)).IsRealPolarization
      fun _ ↦ strongDualCotangentFiber := by
  have h := SymplecticForm.isRealPolarization_const (V := V × StrongDual ℝ V)
    (isLagrangian_strongDualCotangentFiber (V := V))
  -- The canonical form is the constant form, and the polarization predicate depends on the
  -- nondegeneracy proof only through the form.
  generalize isNondegenerate_strongDualCotangentSmoothForm (V := V) = hσ
  revert hσ
  rw [strongDualCotangentSmoothForm_eq_constSmooth]
  exact fun _ ↦ h

/-! ### Polarized sections are wave functions -/

/-- Along a vertical vector, the connection `d + iλ/ℏ` of the Liouville form is the ordinary
derivative. -/
theorem exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem (ℏ : ℝ)
    (s : V × StrongDual ℝ V → ℂ) {x : V × StrongDual ℝ V}
    {v : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x}
    (hv : v ∈ strongDualCotangentFiber) :
    exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ s x v = fderiv ℝ s x v := by
  rw [exactPrequantumConnection_apply,
    cotangentLiouvilleSmoothForm_apply_of_mem_strongDualCotangentFiber hv, zero_div, zero_smul,
    add_zero, mvfderiv_eq_fderiv_apply]

/-- **Polarized sections are constant along the fibres.** A differentiable section of the exact
prequantum line of the Liouville form is polarized along the vertical polarization exactly when
it is constant on each cotangent fibre. -/
theorem isPolarizedSection_strongDualCotangentFiber_iff (ℏ : ℝ) {s : V × StrongDual ℝ V → ℂ}
    (hs : Differentiable ℝ s) :
    (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).IsPolarizedSection
        (fun _ ↦ strongDualCotangentFiber) s ↔
      ∀ (q : V) (α β : StrongDual ℝ V), s (q, α) = s (q, β) := by
  constructor
  · intro hP q
    -- Test polarization against the constant vertical field `(0, β)`.
    have hd (α β : StrongDual ℝ V) : fderiv ℝ s (q, α) (0, β) = 0 := by
      let Z : Π y : V × StrongDual ℝ V, TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) y := fun _ ↦ (0, β)
      have hZ (y : V × StrongDual ℝ V) : Z y ∈ strongDualCotangentFiber :=
        (mem_strongDualCotangentFiber_iff (0, β)).2 rfl
      rw [← exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem ℏ s (hZ (q, α))]
      exact hP.apply_eq_zero isOpen_univ (contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const)
        (fun y _ ↦ hZ y) (Set.mem_univ _)
    -- Restricted to the fibre over `q`, `s` has zero derivative, so it is constant there.
    refine is_const_of_fderiv_eq_zero
      (hs.comp ((differentiable_const q).prodMk differentiable_id)) fun α ↦ ?_
    ext β
    rw [(show HasFDerivAt (fun α ↦ s (q, α)) _ α from
      (hs (q, α)).hasFDerivAt.comp α (hasFDerivAt_prodMk_right q α)).fderiv]
    simpa using hd α β
  · intro hconst
    refine CovariantDerivative.isPolarizedSection_of_forall_mem fun x v hv ↦ ?_
    rw [exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem ℏ s hv]
    -- `s` factors through the linear projection `L(q, α) = (q, 0)`, which kills vertical vectors.
    let L := (ContinuousLinearMap.inl ℝ V (StrongDual ℝ V)).comp
      (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))
    have hsL : s ∘ L = s := funext fun y ↦ hconst y.1 0 y.2
    rw [← hsL, fderiv_comp x (hs (L x)) L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply]
    obtain ⟨β, rfl⟩ : ∃ β : StrongDual ℝ V, v = (0, β) :=
      ⟨v.2, Prod.ext ((mem_strongDualCotangentFiber_iff v).1 hv) rfl⟩
    simp [L, Prod.mk_zero_zero]

/-- **Polarized sections are wave functions on the configuration space.** The differentiable
sections of the exact prequantum line of the Liouville form that are polarized along the vertical
polarization are exactly the functions `φ ∘ Prod.fst` of the position, for differentiable
`φ : V → ℂ`. -/
theorem mem_complexPolarizedSections_strongDualCotangentFiber_iff (ℏ : ℝ)
    {s : V × StrongDual ℝ V → ℂ} :
    s ∈ (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).complexPolarizedSections
        (fun _ ↦ strongDualCotangentFiber)
        (fun c t ↦ exactPrequantumConnection_const_smul _ ℏ t c) ↔
      ∃ φ : V → ℂ, Differentiable ℝ φ ∧ s = φ ∘ Prod.fst := by
  refine (CovariantDerivative.mem_complexPolarizedSections_iff _).trans ?_
  rw [mdifferentiable_iff_differentiable]
  constructor
  · rintro ⟨hs, hP⟩
    refine ⟨fun q ↦ s (q, 0), hs.comp ((differentiable_id).prodMk (differentiable_const 0)),
      funext fun x ↦ ?_⟩
    exact (isPolarizedSection_strongDualCotangentFiber_iff ℏ hs).1 hP x.1 x.2 0
  · rintro ⟨φ, hφ, rfl⟩
    have hs : Differentiable ℝ (φ ∘ Prod.fst) :=
      hφ.comp (differentiable_fst : Differentiable ℝ (Prod.fst : V × StrongDual ℝ V → V))
    exact ⟨hs, (isPolarizedSection_strongDualCotangentFiber_iff ℏ hs).2 fun _ _ _ ↦ rfl⟩

/-! ### Position and momentum -/

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The Hamiltonian vector field of the position coordinate `(q, α) ↦ a(q)` is the vertical
field `(0, -a)`. -/
theorem hamiltonianVectorField_strongDualCotangentSmoothForm_position (a : StrongDual ℝ V)
    (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).hamiltonianVectorField (fun y ↦ a y.1) x =
      (fromTangentSpace x).symm (0, -a) := by
  have h := isHamiltonianVectorField_strongDualCotangentSmoothForm a 0
  simp only [map_zero, add_zero] at h
  exact congrFun (isNondegenerate_strongDualCotangentSmoothForm.isHamiltonianVectorField_iff_eq.1
    h).symm x

/-- The Hamiltonian vector field of the momentum coordinate `(q, α) ↦ α(b)` is the horizontal
field `(b, 0)`. -/
theorem hamiltonianVectorField_strongDualCotangentSmoothForm_momentum (b : V)
    (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).hamiltonianVectorField (fun y ↦ y.2 b) x =
      (fromTangentSpace x).symm (b, 0) := by
  have h := isHamiltonianVectorField_strongDualCotangentSmoothForm 0 b
  simp only [zero_apply, zero_add, neg_zero] at h
  exact congrFun (isNondegenerate_strongDualCotangentSmoothForm.isHamiltonianVectorField_iff_eq.1
    h).symm x

/-- **The canonical Poisson bracket** of the position coordinate `a(q)` and the momentum
coordinate `α(b)` is the constant `a(b)`. -/
theorem poissonBracket_strongDualCotangentSmoothForm_position_momentum (a : StrongDual ℝ V)
    (b : V) :
    (strongDualCotangentSmoothForm V).poissonBracket (fun y ↦ a y.1) (fun y ↦ y.2 b) =
      fun _ ↦ a b := by
  funext x
  rw [SmoothTwoForm.poissonBracket_def,
    hamiltonianVectorField_strongDualCotangentSmoothForm_position,
    hamiltonianVectorField_strongDualCotangentSmoothForm_momentum,
    eval₂_strongDualCotangentSmoothForm_position_momentum]

/-- **Position acts by multiplication.** On a section polarized along the vertical polarization,
the prequantum operator of the position coordinate `a(q)` is multiplication by `a(q)`. -/
theorem prequantumOperator_position_of_isPolarizedSection (ℏ : ℝ) (a : StrongDual ℝ V)
    {s : V × StrongDual ℝ V → ℂ}
    (hs : (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).IsPolarizedSection
      (fun _ ↦ strongDualCotangentFiber) s) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1) s x =
      a x.1 * s x := by
  have hv : (fromTangentSpace (𝕜 := ℝ) x).symm (0, -a) ∈ strongDualCotangentFiber :=
    (mem_strongDualCotangentFiber_iff _).2 rfl
  rw [SmoothTwoForm.prequantumOperator_def,
    hamiltonianVectorField_strongDualCotangentSmoothForm_position,
    hs.apply_eq_zero_of_mem isRealPolarization_strongDualCotangentFiber.isContMDiffDistribution hv,
    mul_zero, zero_add]

/-- **Momentum acts by differentiation.** For `ℏ ≠ 0`, the prequantum operator of the momentum
coordinate `α(b)` is `iℏ ∂_b`: the Liouville term of the connection cancels the function term. -/
theorem prequantumOperator_momentum_apply {ℏ : ℝ} (hℏ : ℏ ≠ 0) (b : V)
    (s : V × StrongDual ℝ V → ℂ) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b) s x =
      Complex.I * ℏ * fderiv ℝ s x (b, 0) := by
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  rw [SmoothTwoForm.prequantumOperator_def,
    hamiltonianVectorField_strongDualCotangentSmoothForm_momentum, exactPrequantumConnection_apply,
    cotangentLiouvilleSmoothForm_apply, mvfderiv_eq_fderiv_apply]
  simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.apply_symm_apply]
  simp only [fromTangentSpace_symm_apply, Complex.real_smul, Complex.ofReal_div]
  field_simp
  linear_combination (x.2 b : ℂ) * s x * Complex.I_sq

/-- **Momentum on wave functions.** For `ℏ ≠ 0` and a function `φ` on the configuration space,
differentiable at `q`, the momentum coordinate `α(b)` acts on `φ ∘ Prod.fst` at `(q, α)` by
`iℏ ∂_b φ(q)`. -/
theorem prequantumOperator_momentum_comp_fst {ℏ : ℝ} (hℏ : ℏ ≠ 0) (b : V) {φ : V → ℂ}
    {x : V × StrongDual ℝ V} (hφ : DifferentiableAt ℝ φ x.1) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b)
        (φ ∘ Prod.fst) x =
      Complex.I * ℏ * fderiv ℝ φ x.1 b := by
  rw [prequantumOperator_momentum_apply hℏ, fderiv_comp x hφ differentiableAt_fst, fderiv_fst,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

/-- **The canonical commutation relation.** On `C²` sections of the exact prequantum line of the
Liouville form, the prequantum operators of the position coordinate `a(q)` and the momentum
coordinate `α(b)` satisfy `[Q_{a(q)}, Q_{α(b)}] = -iℏ a(b)`. -/
theorem prequantumOperator_position_momentum_commutator (ℏ : ℝ) (a : StrongDual ℝ V) (b : V)
    {s : V × StrongDual ℝ V → ℂ} (hs : ContDiff ℝ 2 s) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
          (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1)
          ((strongDualCotangentSmoothForm V).prequantumOperator
            (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b) s)
          x -
        (strongDualCotangentSmoothForm V).prequantumOperator
          (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b)
          ((strongDualCotangentSmoothForm V).prequantumOperator
            (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1) s)
          x =
      -(Complex.I * ℏ) * (a b * s x) := by
  have hq : ContDiff ℝ 2 fun y : V × StrongDual ℝ V ↦ a y.1 := a.contDiff.comp contDiff_fst
  have hp : ContDiff ℝ 2 fun y : V × StrongDual ℝ V ↦ y.2 b :=
    (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp contDiff_snd
  rw [(strongDualCotangentSmoothForm V).prequantumOperator_exactPrequantumConnection_commutator ℏ
      isSymplectic_strongDualCotangentSmoothForm _ (mextDeriv_cotangentLiouvilleSmoothForm x)
      hq.contMDiff hp.contMDiff hs.contMDiff,
    poissonBracket_strongDualCotangentSmoothForm_position_momentum,
    SmoothTwoForm.prequantumOperator_const]

end FiniteDimensional

end TauCeti
