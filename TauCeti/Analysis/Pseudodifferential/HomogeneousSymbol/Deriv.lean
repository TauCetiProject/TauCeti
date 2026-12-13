/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Spatial and frequency derivatives of homogeneous symbols

Differentiating a homogeneous symbol `a : HomogeneousSymbol X E V W m` in a position direction `v`
preserves homogeneity of degree `m`, while differentiating in a frequency direction `w` lowers the
degree by `1`. This file defines these two directional derivatives as homogeneous symbols and
records their basic properties:

* `TauCeti.HomogeneousSymbol.spatialDeriv`: the derivative in a position direction `v`, of degree
  `m`;
* `TauCeti.HomogeneousSymbol.frequencyDeriv`: the derivative in a frequency direction `w`, of degree
  `m - 1`;
* linearity in both the symbol and the direction, and commutation with
  `TauCeti.HomogeneousSymbol.castDegree`;
* commutation with `TauCeti.HomogeneousSymbol.map` (`TauCeti.HomogeneousSymbol.spatialDeriv_map`,
  `TauCeti.HomogeneousSymbol.frequencyDeriv_map`);
* the product rule for `TauCeti.HomogeneousSymbol.comp`
  (`TauCeti.HomogeneousSymbol.spatialDeriv_comp`,
  `TauCeti.HomogeneousSymbol.frequencyDeriv_comp`).

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
-/

public section

open scoped ContDiff

namespace TauCeti

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

/-! ### Spatial and frequency derivatives -/

section Deriv

variable (a : HomogeneousSymbol X E V W m)

/-- Differentiating the homogeneity relation: the derivative at `(x, t • ξ)` in the direction
`(u, t • w)` is `t ^ m` times the derivative at `(x, ξ)` in the direction `(u, w)`. -/
theorem fderiv_coefficient_smul {x : X} {ξ : E} {t : ℝ} (ht : 0 < t) (u : X) (w : E) :
    fderiv ℝ a.coefficient (x, t • ξ) (u, t • w) =
      t ^ m • fderiv ℝ a.coefficient (x, ξ) (u, w) := by
  -- Differentiate `a ∘ L = t ^ m • a` for the linear map `L (x, ξ) = (x, t • ξ)`.
  set L : (X × E) →L[ℝ] (X × E) :=
    (ContinuousLinearMap.id ℝ X).prodMap (t • ContinuousLinearMap.id ℝ E)
  have hL : ∀ p, L p = (p.1, t • p.2) := fun _ ↦ by simp [L, Prod.map]
  have hcomp : a.coefficient ∘ L = t ^ m • a.coefficient := by
    funext p
    simp [hL, a.homogeneous p.1 p.2 t ht]
  have key := congrArg (fun g ↦ fderiv ℝ g (x, ξ) (u, w)) hcomp
  -- At the zero frequency the coefficient need not be differentiable; then both sides vanish.
  by_cases hdiff : DifferentiableAt ℝ a.coefficient (x, ξ)
  swap
  · have hξ : ξ = 0 := by
      by_contra hξ
      exact hdiff (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
    simp [hξ, fderiv_zero_of_not_differentiableAt (hξ ▸ hdiff)]
  have hd : DifferentiableAt ℝ a.coefficient (L (x, ξ)) := by
    rcases eq_or_ne ξ 0 with hξ | hξ
    · simpa [hL, hξ] using hdiff
    · exact a.differentiableAt_coefficient (p := (x, t • ξ)) (smul_ne_zero ht.ne' hξ)
  rw [fderiv_comp _ hd L.differentiableAt, L.fderiv, fderiv_const_smul hdiff] at key
  simpa [hL] using key

/-- Every directional derivative of a homogeneous symbol is smooth away from the zero
frequency. -/
theorem contDiffOn_fderiv_coefficient_apply (q : X × E) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ a.coefficient p q) {p | p.2 ≠ 0} :=
  (a.contDiffOn_coefficient.fderiv_of_isOpen (isOpen_compl_singleton.preimage continuous_snd)
    (by simp)).clm_apply contDiffOn_const

/-- The derivative of a homogeneous symbol in the spatial direction `v`; it is homogeneous of the
same degree. -/
noncomputable def spatialDeriv (v : X) : HomogeneousSymbol X E V W m :=
  mk' (fun p ↦ fderiv ℝ a.coefficient p (v, 0)) (a.contDiffOn_fderiv_coefficient_apply (v, 0))
    fun x ξ _ t ht ↦ by simpa using a.fderiv_coefficient_smul (x := x) (ξ := ξ) ht v 0

/-- The derivative of a homogeneous symbol of degree `m` in the frequency direction `w`; it is
homogeneous of degree `m - 1`. -/
noncomputable def frequencyDeriv (w : E) : HomogeneousSymbol X E V W (m - 1) :=
  mk' (fun p ↦ fderiv ℝ a.coefficient p (0, w)) (a.contDiffOn_fderiv_coefficient_apply (0, w))
    fun x ξ _ t ht ↦ by
      have h := a.fderiv_coefficient_smul (x := x) (ξ := ξ) ht 0 w
      have h0 : ((0 : X), t • w) = t • ((0 : X), w) := by simp
      rw [h0, ContinuousLinearMap.map_smul] at h
      simp [Real.rpow_sub_one ht.ne', div_eq_inv_mul, mul_smul, ← h, ht.ne']

/-- The spatial derivative is the derivative of the coefficient in the direction `(v, 0)`. At the
zero frequency both sides vanish, since the coefficient is zero along `ξ = 0`. -/
theorem coefficient_spatialDeriv_eq_fderiv (v : X) {x : X} {ξ : E} :
    (a.spatialDeriv v).coefficient (x, ξ) = fderiv ℝ a.coefficient (x, ξ) (v, 0) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · by_cases hd : DifferentiableAt ℝ a.coefficient (x, 0)
    · simpa using congrArg (fun L ↦ L v) (fderiv_slice_left hd)
    · simp [fderiv_zero_of_not_differentiableAt hd]
  · exact coefficient_mk'_of_ne_zero _ _ _ hξ

/-- At a nonzero frequency, the frequency derivative is the derivative of the coefficient in the
direction `(0, w)`. -/
theorem coefficient_frequencyDeriv_eq_fderiv (w : E) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (a.frequencyDeriv w).coefficient (x, ξ) = fderiv ℝ a.coefficient (x, ξ) (0, w) :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- The spatial derivative is the partial derivative in the position. At the zero frequency both
sides vanish, since the coefficient is zero along `ξ = 0`. -/
@[simp]
theorem coefficient_spatialDeriv (v : X) {x : X} {ξ : E} :
    (a.spatialDeriv v).coefficient (x, ξ) = fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x v := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rw [coefficient_spatialDeriv_eq_fderiv _ _,
    fderiv_slice_left (a.differentiableAt_coefficient (p := (x, ξ)) hξ)]
  rfl

/-- At a nonzero frequency, the frequency derivative is the partial derivative in the
frequency. -/
@[simp]
theorem coefficient_frequencyDeriv (w : E) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (a.frequencyDeriv w).coefficient (x, ξ) = fderiv ℝ (fun η ↦ a.coefficient (x, η)) ξ w := by
  have h : HasFDerivAt (fun η ↦ a.coefficient (x, η))
      ((fderiv ℝ a.coefficient (x, ξ)).comp (ContinuousLinearMap.inr ℝ X E)) ξ :=
    (a.differentiableAt_coefficient (p := (x, ξ)) hξ).hasFDerivAt.comp ξ
      (hasFDerivAt_prodMk_right x ξ)
  rw [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, h.fderiv]
  simp

/-! The spatial and frequency derivatives are linear in the symbol and in the direction. -/

@[simp]
theorem add_spatialDeriv (b : HomogeneousSymbol X E V W m) (v : X) :
    (a + b).spatialDeriv v = a.spatialDeriv v + b.spatialDeriv v :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _,
      fderiv_add (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
        (b.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem smul_spatialDeriv {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R) (v : X) :
    (c • a).spatialDeriv v = c • a.spatialDeriv v :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _,
      fderiv_const_smul (a.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem neg_spatialDeriv (v : X) : (-a).spatialDeriv v = -a.spatialDeriv v :=
  ext_of_ne_zero fun x ξ _ ↦ by simp [coefficient_spatialDeriv_eq_fderiv _ _, fderiv_neg]

@[simp]
theorem sub_spatialDeriv (b : HomogeneousSymbol X E V W m) (v : X) :
    (a - b).spatialDeriv v = a.spatialDeriv v - b.spatialDeriv v :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _,
      fderiv_sub (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
        (b.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem zero_spatialDeriv (v : X) : (0 : HomogeneousSymbol X E V W m).spatialDeriv v = 0 :=
  ext_of_ne_zero fun x ξ _ ↦ by simp [coefficient_spatialDeriv_eq_fderiv _ _]

@[simp]
theorem spatialDeriv_add (v v' : X) :
    a.spatialDeriv (v + v') = a.spatialDeriv v + a.spatialDeriv v' :=
  ext_of_ne_zero fun x ξ _ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _, ← map_add]

@[simp]
theorem spatialDeriv_smul (c : ℝ) (v : X) : a.spatialDeriv (c • v) = c • a.spatialDeriv v :=
  ext_of_ne_zero fun x ξ _ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _, ← map_smul]

@[simp]
theorem spatialDeriv_zero : a.spatialDeriv 0 = 0 :=
  ext_of_ne_zero fun x ξ _ ↦ by simp [coefficient_spatialDeriv_eq_fderiv _ _, Prod.mk_zero_zero]

@[simp]
theorem add_frequencyDeriv (b : HomogeneousSymbol X E V W m) (w : E) :
    (a + b).frequencyDeriv w = a.frequencyDeriv w + b.frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
      fderiv_add (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
        (b.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem smul_frequencyDeriv {R : Type*} [Semiring R] [Module R (V →L[ℂ] W)]
    [SMulCommClass ℝ R (V →L[ℂ] W)] [ContinuousConstSMul R (V →L[ℂ] W)] (c : R) (w : E) :
    (c • a).frequencyDeriv w = c • a.frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
      fderiv_const_smul (a.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem neg_frequencyDeriv (w : E) : (-a).frequencyDeriv w = -a.frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, fderiv_neg]

@[simp]
theorem sub_frequencyDeriv (b : HomogeneousSymbol X E V W m) (w : E) :
    (a - b).frequencyDeriv w = a.frequencyDeriv w - b.frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ,
      fderiv_sub (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
        (b.differentiableAt_coefficient (p := (x, ξ)) hξ)]

@[simp]
theorem zero_frequencyDeriv (w : E) :
    (0 : HomogeneousSymbol X E V W m).frequencyDeriv w = 0 :=
  ext_of_ne_zero fun x ξ hξ ↦ by simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ]

@[simp]
theorem frequencyDeriv_add (w w' : E) :
    a.frequencyDeriv (w + w') = a.frequencyDeriv w + a.frequencyDeriv w' :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, ← map_add]

@[simp]
theorem frequencyDeriv_smul (c : ℝ) (w : E) :
    a.frequencyDeriv (c • w) = c • a.frequencyDeriv w :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, ← map_smul]

@[simp]
theorem frequencyDeriv_zero : a.frequencyDeriv 0 = 0 :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, Prod.mk_zero_zero]

/-! The derivatives commute with transport along an equality of degrees. -/

@[simp]
theorem spatialDeriv_castDegree (h : m = m') (v : X) :
    (a.castDegree h).spatialDeriv v = (a.spatialDeriv v).castDegree h := by
  subst h; simp

@[simp]
theorem frequencyDeriv_castDegree (h : m = m') (w : E) :
    (a.castDegree h).frequencyDeriv w = (a.frequencyDeriv w).castDegree (by rw [h]) := by
  subst h; simp

end Deriv

/-! ### Derivatives and images under coefficient maps -/

section MapDeriv

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : HomogeneousSymbol X E V W m)

/-- Function-level form of `HomogeneousSymbol.coefficient_map`, matching
`ContinuousLinearMap.fderiv_comp_left`. -/
private theorem coefficient_map_eq_comp : (a.map Φ).coefficient = Φ ∘ a.coefficient :=
  funext (coefficient_map Φ a)

/-- Spatial derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem spatialDeriv_map (v : X) : (a.map Φ).spatialDeriv v = (a.spatialDeriv v).map Φ :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_spatialDeriv_eq_fderiv, coefficient_map, coefficient_spatialDeriv_eq_fderiv,
      coefficient_map_eq_comp, Φ.fderiv_comp_left (a.differentiableAt_coefficient hξ),
      ContinuousLinearMap.comp_apply]

/-- Frequency derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem frequencyDeriv_map (w : E) : (a.map Φ).frequencyDeriv w = (a.frequencyDeriv w).map Φ :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    rw [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, coefficient_map,
      coefficient_frequencyDeriv_eq_fderiv _ _ hξ, coefficient_map_eq_comp,
      Φ.fderiv_comp_left (a.differentiableAt_coefficient hξ), ContinuousLinearMap.comp_apply]

end MapDeriv

/-! ### The product rule for composition -/

section CompDeriv

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m)

/-- The product rule: away from the zero frequency, the derivative of the composition `b ∘ a` in
the direction `q` is `b' q ∘ a + b ∘ a' q`. -/
theorem fderiv_coefficient_comp {p : X × E} (hp : p.2 ≠ 0) (q : X × E) :
    fderiv ℝ (b.comp a).coefficient p q =
      (fderiv ℝ b.coefficient p q).comp (a.coefficient p) +
        (b.coefficient p).comp (fderiv ℝ a.coefficient p q) := by
  -- Composition of `ℂ`-linear maps, viewed as a continuous `ℝ`-bilinear map.
  have h := ((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).fderiv_of_bilinear
    (b.differentiableAt_coefficient hp) (a.differentiableAt_coefficient hp)
  rw [funext (coefficient_comp b a)]
  simpa [add_comm] using congrArg (fun L ↦ L q) h

/-- The product rule for the spatial derivative of a composition. -/
theorem spatialDeriv_comp (v : X) :
    (b.comp a).spatialDeriv v = (b.spatialDeriv v).comp a + b.comp (a.spatialDeriv v) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_spatialDeriv_eq_fderiv _ _, fderiv_coefficient_comp b a (p := (x, ξ)) hξ]

/-- The product rule for the frequency derivative of a composition. The degrees `m' - 1 + m`
and `m' + (m - 1)` of the two terms are transported to the degree `m' + m - 1` of the left side,
since they are equal but not definitionally so. -/
theorem frequencyDeriv_comp (w : E) :
    (b.comp a).frequencyDeriv w =
      ((b.frequencyDeriv w).comp a).castDegree (by ring) +
        (b.comp (a.frequencyDeriv w)).castDegree (by ring) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    simp [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, fderiv_coefficient_comp b a (p := (x, ξ)) hξ]

end CompDeriv

end HomogeneousSymbol

end TauCeti
