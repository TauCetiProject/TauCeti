/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map

/-!
# Coefficient maps of classical symbols

A continuous real-linear map on coefficient spaces acts term by term on a classical symbol and
commutes with spatial and frequency differentiation. Applications include scalar symbols acting
by the identity and pointwise adjoints of symbols between complex Hilbert spaces.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5
  and Proposition 18.1.3.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.17) and (4.1)–(4.6).
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2, §2.9, Lemma 2.5.
-/

public section

noncomputable section

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

open HomogeneousSymbol

namespace ClassicalSymbol

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))

/-- The image `(x, ξ) ↦ Φ (a(x, ξ))` of a classical symbol under a continuous real-linear map `Φ`
of the coefficient spaces is classical of the same order, with the images `Φ ∘ a_{m-j}` of the
homogeneous terms of `a`. -/
def map (a : ClassicalSymbol n V W m) : ClassicalSymbol n V' W' m where
  toSymbol := a.toSymbol.map Φ
  term j := (a.term j).map Φ
  exists_remainder' := ⟨default, fun N => ⟨(a.remainder default N).map Φ, fun p => by
    simp [map_sum, map_smul]⟩⟩

variable (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_map : (a.map Φ).toSymbol = a.toSymbol.map Φ :=
  (rfl)

@[simp]
theorem term_map (j : ℕ) : (a.map Φ).term j = (a.term j).map Φ :=
  (rfl)

@[simp]
theorem principal_map : (a.map Φ).principal = a.principal.map Φ :=
  HomogeneousSymbol.ext_of_ne_zero fun x ξ _ => by simp

/-- The remainders of the image of a classical symbol under a continuous real-linear map `Φ` of the
coefficient spaces are the images of its remainders. -/
@[simp]
theorem remainder_map (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    (a.map Φ).remainder χ N = (a.remainder χ N).map Φ :=
  Symbol.ext <| funext fun p => by simp [coefficient_remainder, map_sum]

/-- Spatial derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem spatialDeriv_map (j : Fin n) : spatialDeriv j (a.map Φ) = (spatialDeriv j a).map Φ := by
  apply ext
  simp only [toSymbol_spatialDeriv, toSymbol_map, Symbol.spatialDeriv_map]

/-- Frequency derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem frequencyDeriv_map (j : Fin n) :
    frequencyDeriv j (a.map Φ) = (frequencyDeriv j a).map Φ := by
  apply ext
  simp only [toSymbol_frequencyDeriv, toSymbol_map, Symbol.frequencyDeriv_map]

/-- If every value of the full symbol of a classical symbol commutes with an operator `T`, so does
every value of each of its homogeneous terms. The images of `a` under left and right composition
with `T` have the same full symbol, hence the same terms. -/
theorem commute_coefficient_term {a : ClassicalSymbol n V V m} {T : V →L[ℂ] V}
    (h : ∀ p, Commute (a.toSymbol.coefficient p) T) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) : Commute ((a.term j).coefficient p) T := by
  have hterm := congrArg (fun b : HomogeneousSymbol _ _ V V (m - j) => b.coefficient p)
    (term_eq_of_toSymbol_eq
      (a := a.map (((ContinuousLinearMap.compL ℂ V V V).flip T).restrictScalars ℝ))
      (b := a.map ((ContinuousLinearMap.compL ℂ V V V T).restrictScalars ℝ))
      (Symbol.map_compL_flip_eq_map_compL h) j)
  simpa [commute_iff_eq, ContinuousLinearMap.mul_def] using hterm

end Map

/-! ### Scalar symbols times the identity -/

section Scalar

variable (V) in
/-- The classical symbol `p · Id_V` with values in the endomorphisms of `V`, for a scalar classical
symbol `p`, as a linear map. Its full symbol and its homogeneous terms are those of `p` times the
identity (`TauCeti.ClassicalSymbol.coefficient_toSymbol_scalar`,
`TauCeti.ClassicalSymbol.coefficient_term_scalar`). -/
def scalar : ClassicalSymbol n ℂ ℂ m →ₗ[ℂ] ClassicalSymbol n V V m where
  toFun p := p.map
    (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
      (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ)
  map_add' p q := ext <| Symbol.ext <| funext fun z => by simp [add_smul]
  map_smul' c p := ext <| Symbol.ext <| funext fun z => by simp [smul_smul]

variable (p : ClassicalSymbol n ℂ ℂ m)

@[simp]
theorem coefficient_toSymbol_scalar (z : CoordinateSpace n × CoordinateSpace n) :
    (scalar V p).toSymbol.coefficient z =
      p.toSymbol.coefficient z 1 • ContinuousLinearMap.id ℂ V := by
  simp [scalar]

@[simp]
theorem coefficient_term_scalar (j : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    ((scalar V p).term j).coefficient z =
      (p.term j).coefficient z 1 • ContinuousLinearMap.id ℂ V := by
  simp [scalar]

@[simp]
theorem spatialDeriv_scalar (j : Fin n) :
    spatialDeriv j (scalar V p) = scalar V (spatialDeriv j p) := by
  simp [scalar]

@[simp]
theorem frequencyDeriv_scalar (j : Fin n) :
    frequencyDeriv j (scalar V p) = scalar V (frequencyDeriv j p) := by
  simp [scalar]

/-- Every value of `p · Id_V` commutes with every operator on `V`. -/
theorem commute_coefficient_toSymbol_scalar (z : CoordinateSpace n × CoordinateSpace n)
    (T : V →L[ℂ] V) : Commute ((scalar V p).toSymbol.coefficient z) T := by
  rw [coefficient_toSymbol_scalar, ← ContinuousLinearMap.one_def]
  exact (Commute.one_left T).smul_left _

/-- If `p` vanishes for positions outside a compact set, so does `p · Id_V`. -/
theorem hasCompactSpatialSupport_toSymbol_scalar (hp : p.toSymbol.HasCompactSpatialSupport) :
    (scalar V p).toSymbol.HasCompactSpatialSupport := by
  simpa [scalar] using hp.map _

end Scalar

/-! ### The pointwise adjoint -/

section PointwiseAdjoint

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The pointwise adjoint `(x, ξ) ↦ a(x, ξ)†` of a classical symbol between Hilbert spaces: a
classical symbol of the same order, whose homogeneous terms are the pointwise adjoints of those of
`a`. Its quantization is not the formal adjoint of `Op(a)`; that is the quantization of
`TauCeti.ClassicalSymbol.adjoint`, of which `a†` is the leading term. -/
def pointwiseAdjoint (a : ClassicalSymbol n V W m) : ClassicalSymbol n W V m :=
  a.map adjointRealCLM

variable (a b : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_pointwiseAdjoint : a.pointwiseAdjoint.toSymbol = a.toSymbol.map adjointRealCLM :=
  toSymbol_map _ a

@[simp]
theorem term_pointwiseAdjoint (j : ℕ) : a.pointwiseAdjoint.term j = (a.term j).adjoint := by
  ext1
  funext z
  simp [pointwiseAdjoint, adjointRealCLM_apply]

/-- The principal symbol of `a†` is the pointwise adjoint of the principal symbol of `a`. -/
@[simp]
theorem principal_pointwiseAdjoint : a.pointwiseAdjoint.principal = a.principal.adjoint := by
  ext1
  funext z
  simp

@[simp]
theorem pointwiseAdjoint_pointwiseAdjoint : a.pointwiseAdjoint.pointwiseAdjoint = a :=
  ext <| Symbol.ext <| funext fun p => by simp [adjointRealCLM_apply]

@[simp]
theorem pointwiseAdjoint_zero : (0 : ClassicalSymbol n V W m).pointwiseAdjoint = 0 :=
  ext <| Symbol.ext <| funext fun p => by simp [adjointRealCLM_apply]

@[simp]
theorem pointwiseAdjoint_add : (a + b).pointwiseAdjoint = a.pointwiseAdjoint + b.pointwiseAdjoint :=
  ext <| Symbol.ext <| funext fun p => by simp [adjointRealCLM_apply]

@[simp]
theorem pointwiseAdjoint_neg : (-a).pointwiseAdjoint = -a.pointwiseAdjoint :=
  ext <| Symbol.ext <| funext fun p => by simp [adjointRealCLM_apply]

@[simp]
theorem pointwiseAdjoint_sub : (a - b).pointwiseAdjoint = a.pointwiseAdjoint - b.pointwiseAdjoint :=
  ext <| Symbol.ext <| funext fun p => by simp [adjointRealCLM_apply]

/-- The pointwise adjoint is conjugate linear. -/
@[simp]
theorem pointwiseAdjoint_smul (c : ℂ) :
    (c • a).pointwiseAdjoint = (starRingEnd ℂ c) • a.pointwiseAdjoint :=
  ext <| Symbol.ext <| funext fun p => by
    simpa [adjointRealCLM_apply] using map_smulₛₗ ContinuousLinearMap.adjoint c _


end PointwiseAdjoint

end ClassicalSymbol

end TauCeti
