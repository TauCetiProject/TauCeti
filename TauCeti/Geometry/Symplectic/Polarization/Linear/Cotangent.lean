/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Polarization.Basic
public import TauCeti.Geometry.Symplectic.Polarization.Section
public import TauCeti.Geometry.Symplectic.Prequantization.StrongDualCotangent

/-!
# The vertical polarization of the linear cotangent space

On the linear cotangent space `V × V*`, with `V* = StrongDual ℝ V` and the canonical symplectic
form `ω((q, α), (q', β)) = β(q) - α(q')` (`TauCeti.strongDualCotangentSmoothForm`), the
Liouville form `λ_(q, α)(δq, δα) = α(δq)` (`TauCeti.cotangentLiouvilleSmoothForm`) is a primitive,
`ω = -dλ`. Its exact prequantum line `d + iλ/ℏ` (`TauCeti.exactPrequantumConnection`) therefore
has curvature `-iω/ℏ` (`TauCeti.curvatureOperator_exactPrequantumConnection_of_mextDeriv_eq_neg`).
The vertical distribution, the cotangent fibre `0 × V*` at every point, is a real polarization:
the **Schrödinger** or vertical polarization. Since the cotangent bundle of a finite-dimensional
space `Q` is globally `Q × Q*`, with its canonical form and Liouville form
(`TauCeti.CotangentBundle.mpullback_modelSpaceDiffeomorph_constSmooth`,
`TauCeti.CotangentBundle.mpullback_modelSpaceDiffeomorph_cotangentLiouvilleSmoothForm`), this is
the coordinate description of the vertical polarization of `T*Q` for Euclidean `Q`.

This file identifies the polarized sections and the action of the position and momentum
observables on them.

* Along vertical vectors the connection is the ordinary derivative. A differentiable section is
  therefore polarized exactly when it is constant along each cotangent fibre, and the polarized
  `C^n` sections, `n ≥ 1`, are exactly the functions `φ ∘ Prod.fst` of the position, for `C^n`
  functions `φ : V → ℂ`: quantum states are wave functions on the configuration space.
* The Hamiltonian vector field of the position coordinate `a(q)` is vertical, so `Q_{a(q)}` acts on
  polarized sections by multiplication by `a(q)`.
* On a reflexive space and for `ℏ ≠ 0`, the momentum coordinate `α(b)` acts on a wave function by
  `Q_{α(b)} (φ ∘ Prod.fst) = iℏ (∂_b φ) ∘ Prod.fst`.

The formulas for the position and momentum operators on all sections, and their canonical
commutation relation, are in `TauCeti.Geometry.Symplectic.Prequantization.StrongDualCotangent`.

## Main declarations

* `TauCeti.isRealPolarization_strongDualCotangentFiber`: the vertical polarization.
* `TauCeti.isPolarizedSection_strongDualCotangentFiber_iff`,
  `TauCeti.mem_complexPolarizedSections_strongDualCotangentFiber_iff` and
  `TauCeti.contDiff_and_isPolarizedSection_strongDualCotangentFiber_iff`: polarized sections are
  the functions of the position.
* `TauCeti.prequantumOperator_position_of_isPolarizedSection` and
  `TauCeti.prequantumOperator_momentum_comp_fst`: the Schrödinger representation of the position
  and momentum observables.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Example 7.3 and
  Section 9.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Section 5.4.
-/

public noncomputable section

open Bundle Function NormedSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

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

/-- A section polarized along the vertical polarization has zero covariant derivative along every
vertical vector. -/
private theorem exactPrequantumConnection_apply_eq_zero_of_isPolarizedSection {ℏ : ℝ}
    {s : V × StrongDual ℝ V → ℂ}
    (hs : (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).IsPolarizedSection
      (fun _ ↦ strongDualCotangentFiber) s)
    {x : V × StrongDual ℝ V} {v : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) x}
    (hv : v ∈ strongDualCotangentFiber) :
    exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ s x v = 0 :=
  -- Test polarization against the constant vertical field `v`.
  hs.apply_eq_zero (Z := fun _ ↦ v) isOpen_univ
    (contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const) (fun _ _ ↦ hv) (Set.mem_univ x)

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
    -- Along the vertical vector `(0, β)` the connection is the derivative of `s`.
    have hd (α β : StrongDual ℝ V) : fderiv ℝ s (q, α) (0, β) = 0 := by
      have hv : ((0, β) : TangentSpace 𝓘(ℝ, V × StrongDual ℝ V) (q, α)) ∈
          strongDualCotangentFiber := (mem_strongDualCotangentFiber_iff (0, β)).2 rfl
      rw [← exactPrequantumConnection_cotangentLiouvilleSmoothForm_apply_of_mem ℏ s hv]
      exact exactPrequantumConnection_apply_eq_zero_of_isPolarizedSection hP hv
    -- Restricted to the fibre over `q`, `s` has zero derivative, so it is constant there.
    refine is_const_of_fderiv_eq_zero
      (hs.comp ((differentiable_const q).prodMk differentiable_id)) fun α ↦ ?_
    ext β
    -- The chain rule along the inclusion `β ↦ (q, β)` of the fibre.
    have hfd : HasFDerivAt (fun α ↦ s (q, α))
        ((fderiv ℝ s (q, α)).comp (ContinuousLinearMap.inr ℝ V (StrongDual ℝ V))) α :=
      (hs (q, α)).hasFDerivAt.comp α (hasFDerivAt_prodMk_right q α)
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      zero_apply]
    exact hd α β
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
    -- The wave function is the restriction of `s` to the zero section.
    refine ⟨fun q ↦ s (q, 0), hs.comp ((differentiable_id).prodMk (differentiable_const 0)),
      funext fun x ↦ ?_⟩
    exact (isPolarizedSection_strongDualCotangentFiber_iff ℏ hs).1 hP x.1 x.2 0
  · rintro ⟨φ, hφ, rfl⟩
    have hs : Differentiable ℝ (φ ∘ Prod.fst) :=
      hφ.comp (differentiable_fst : Differentiable ℝ (Prod.fst : V × StrongDual ℝ V → V))
    exact ⟨hs, (isPolarizedSection_strongDualCotangentFiber_iff ℏ hs).2 fun _ _ _ ↦ rfl⟩

/-- **Polarized `C^n` sections are `C^n` wave functions.** For `1 ≤ n`, the `C^n` sections of the
exact prequantum line of the Liouville form that are polarized along the vertical polarization are
exactly the functions `φ ∘ Prod.fst` of the position, for `C^n` functions `φ : V → ℂ`. -/
theorem contDiff_and_isPolarizedSection_strongDualCotangentFiber_iff (ℏ : ℝ) {n : WithTop ℕ∞}
    (hn : 1 ≤ n) {s : V × StrongDual ℝ V → ℂ} :
    ContDiff ℝ n s ∧
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).IsPolarizedSection
          (fun _ ↦ strongDualCotangentFiber) s ↔
      ∃ φ : V → ℂ, ContDiff ℝ n φ ∧ s = φ ∘ Prod.fst := by
  have hn₀ : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  constructor
  · rintro ⟨hs, hP⟩
    -- The wave function is the restriction of `s` to the zero section.
    refine ⟨fun q ↦ s (q, 0), hs.comp (contDiff_id.prodMk contDiff_const), funext fun x ↦ ?_⟩
    exact (isPolarizedSection_strongDualCotangentFiber_iff ℏ (hs.differentiable hn₀)).1 hP x.1 x.2 0
  · rintro ⟨φ, hφ, rfl⟩
    have hs : ContDiff ℝ n (φ ∘ Prod.fst) :=
      hφ.comp (contDiff_fst : ContDiff ℝ n (Prod.fst : V × StrongDual ℝ V → V))
    exact ⟨hs, (isPolarizedSection_strongDualCotangentFiber_iff ℏ (hs.differentiable hn₀)).2
      fun _ _ _ ↦ rfl⟩

/-! ### Position and momentum on polarized sections -/

/-- **Position acts by multiplication.** On a section polarized along the vertical polarization,
the prequantum operator of the position coordinate `a(q)` is multiplication by `a(q)`. -/
theorem prequantumOperator_position_of_isPolarizedSection (ℏ : ℝ) (a : StrongDual ℝ V)
    {s : V × StrongDual ℝ V → ℂ}
    (hs : (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ).IsPolarizedSection
      (fun _ ↦ strongDualCotangentFiber) s) (x : V × StrongDual ℝ V) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ a y.1) s x =
      a x.1 * s x := by
  -- The field `X_{a(q)}` is `(0, -a)` on a reflexive space and `0` otherwise: vertical either way.
  have hX : (strongDualCotangentSmoothForm V).hamiltonianVectorField (fun y ↦ a y.1) x ∈
      strongDualCotangentFiber := by
    by_cases hV : Surjective (inclusionInDoubleDual ℝ V)
    · rw [hamiltonianVectorField_strongDualCotangentSmoothForm_position hV]
      exact (mem_strongDualCotangentFiber_iff _).2 (by rw [fromTangentSpace_symm_apply])
    · rw [hamiltonianVectorField_strongDualCotangentSmoothForm_eq_zero hV, Pi.zero_apply]
      exact zero_mem _
  rw [SmoothTwoForm.prequantumOperator_def,
    exactPrequantumConnection_apply_eq_zero_of_isPolarizedSection hs hX, mul_zero, zero_add]

/-- **Momentum on wave functions.** On a reflexive space, for `ℏ ≠ 0` and a function `φ` on the
configuration space, differentiable at `q`, the momentum coordinate `α(b)` acts on `φ ∘ Prod.fst`
at `(q, α)` by `iℏ ∂_b φ(q)`. -/
@[simp high]
theorem prequantumOperator_momentum_comp_fst (hV : Surjective (inclusionInDoubleDual ℝ V))
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (b : V) {φ : V → ℂ} {x : V × StrongDual ℝ V}
    (hφ : DifferentiableAt ℝ φ x.1) :
    (strongDualCotangentSmoothForm V).prequantumOperator
        (exactPrequantumConnection (cotangentLiouvilleSmoothForm V) ℏ) ℏ (fun y ↦ y.2 b)
        (φ ∘ Prod.fst) x =
      Complex.I * ℏ * fderiv ℝ φ x.1 b := by
  rw [prequantumOperator_momentum_apply hV hℏ, fderiv_comp x hφ differentiableAt_fst, fderiv_fst,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

end TauCeti
