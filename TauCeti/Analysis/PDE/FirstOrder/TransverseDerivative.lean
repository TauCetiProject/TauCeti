/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.LieDeriv.Transverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Transverse derivatives of quasilinear first-order operators

A quasilinear first-order operator is `𝒫 U = P(U) (D U)`, where `P` maps values of the field to
linear maps on derivatives. Its symbol at the value `U` and the covector `ζ` is
`Y ↦ P(U) (ζ ⊗ Y)`.

Let `C` be a hypersurface in a region `s`, or in its boundary, let `u` be a transverse vector field
and `ζ` the conormal of `C` with `ζ(u) = 1`. The transverse derivatives of a field along `C` are
its iterated Lie derivatives `L_u^k U`. Suppose that two fields `U` and `V` have the same transverse
derivatives of order less than `k` on `C`, where `k ≥ 1`, and let `W = L_u^k V - L_u^k U`. Then, at
the points of `C`,

    L_u^(k-1) (𝒫 V - 𝒫 U) = P(U) (ζ ⊗ W),
    L_u^k (𝒫 V - 𝒫 U) = P(U) (D W - k (ζ ∘ D u) ⊗ W) + k (P'(U) L_u U) (ζ ⊗ W) + (P'(U) W) (D V).

So if both fields are solutions of `𝒫 U = 0`, then `W` is in the kernel of the symbol, and it solves
a first-order equation. For `k ≥ 2` the derivative `D V` on `C` is equal to `D U`, and the equation
is linear in `W`. For `k = 1` it is `D U + ζ ⊗ W`, and the equation has the quadratic term
`(P'(U) W) (ζ ⊗ W)`. On a characteristic hypersurface a covector in the left kernel of the symbol
removes the transverse derivative of `W`, and what remains is a transport equation along the
hypersurface.

## Main declarations

* `TauCeti.lieDerivWithin_quasilinear`: the first Lie derivative of `𝒫 U`.
* `TauCeti.IsTransverseConormal.iteratedLieDerivWithin_quasilinear_sub_eq_symbol`: the formula at
  the order `k - 1`.
* `TauCeti.IsTransverseConormal.iteratedLieDerivWithin_quasilinear_sub`: the formula at the
  order `k`.
-/

public section

open Set
open scoped ContDiff

universe v

namespace TauCeti

-- The three spaces lie in one universe because `iteratedLieDerivWithin_comp_sub_comp` is applied
-- to the map `P` from `S` to a space of operators.
variable {E S S' : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S']
  {C s : Set E} {u : E → E} {ζ : E → E →L[ℝ] ℝ} {O : Set S} {P : S → (E →L[ℝ] S) →L[ℝ] S'}
  {U V : E → S} {k : ℕ} {x : E}

/-- **The Lie derivative of a quasilinear first-order operator**:
`L_u (𝒫 U) = P(U) (D (L_u U) - D U ∘ D u) + (P'(U) L_u U) (D U)`. -/
theorem lieDerivWithin_quasilinear (hs : UniqueDiffOn ℝ s) (hsi : s ⊆ closure (interior s))
    (hP : DifferentiableAt ℝ P (U x)) (hU : ContDiffOn ℝ 2 U s)
    (hu : DifferentiableWithinAt ℝ u s x) (hx : x ∈ s) :
    lieDerivWithin ℝ (fun y ↦ P (U y) (fderivWithin ℝ U s y)) u s x =
      P (U x) (fderivWithin ℝ (lieDerivWithin ℝ U u s) s x -
          (fderivWithin ℝ U s x).comp (fderivWithin ℝ u s x)) +
        fderiv ℝ P (U x) (lieDerivWithin ℝ U u s x) (fderivWithin ℝ U s x) := by
  have hDU : DifferentiableWithinAt ℝ (fderivWithin ℝ U s) s x :=
    (hU.fderivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero x hx
  have hUx : DifferentiableWithinAt ℝ U s x := hU.differentiableOn two_ne_zero x hx
  rw [lieDerivWithin_clm_apply (A := fun y ↦ P (U y)) (hs x hx)
      (hP.comp_differentiableWithinAt x hUx) hDU,
    lieDerivWithin_fderivWithin (hs x hx) hDU hu
      ((hU x hx).isSymmSndFDerivWithinAt (by simp) hs (hsi hx) hx),
    lieDerivWithin_comp (hs x hx) hP hUx]

namespace IsTransverseConormal

/-- On the region, `𝒫 V - 𝒫 U = P(U) (D (V - U)) + (P(V) - P(U)) (D V)`. -/
private theorem quasilinear_sub_eqOn (hs : UniqueDiffOn ℝ s) (hU : DifferentiableOn ℝ U s)
    (hV : DifferentiableOn ℝ V s) :
    EqOn (fun y ↦ P (V y) (fderivWithin ℝ V s y) - P (U y) (fderivWithin ℝ U s y))
      (fun y ↦ P (U y) (fderivWithin ℝ (fun z ↦ V z - U z) s y) +
        (P (V y) - P (U y)) (fderivWithin ℝ V s y)) s := by
  intro y hy
  simp only [fderivWithin_fun_sub (hs y hy) (hV y hy) (hU y hy),
    sub_apply, map_sub]
  abel

/-- The two terms of `quasilinear_sub_eqOn` are differentiated separately. -/
private theorem iteratedLieDerivWithin_quasilinear_sub_eq_add (hs : UniqueDiffOn ℝ s)
    (hP : ContDiffOn ℝ k P O) (hU : ContDiffOn ℝ (k + 1 : ℕ) U s)
    (hV : ContDiffOn ℝ (k + 1 : ℕ) V s) (hu : ContDiffOn ℝ k u s) (hUO : MapsTo U s O)
    (hVO : MapsTo V s O) (hx : x ∈ s) :
    iteratedLieDerivWithin ℝ k
        (fun y ↦ P (V y) (fderivWithin ℝ V s y) - P (U y) (fderivWithin ℝ U s y)) u s x =
      iteratedLieDerivWithin ℝ k
          (fun y ↦ P (U y) (fderivWithin ℝ (fun z ↦ V z - U z) s y)) u s x +
        iteratedLieDerivWithin ℝ k 
          (fun y ↦ (P (V y) - P (U y)) (fderivWithin ℝ V s y)) u s x := by
  have hk₀ : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk₁ : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hPU : ContDiffOn ℝ k (fun y ↦ P (U y)) s := hP.comp (hU.of_le hk₁) hUO
  have hPV : ContDiffOn ℝ k (fun y ↦ P (V y)) s := hP.comp (hV.of_le hk₁) hVO
  rw [iteratedLieDerivWithin_congr
    (quasilinear_sub_eqOn hs (hU.differentiableOn h1) (hV.differentiableOn h1)) k hx]
  exact iteratedLieDerivWithin_add (hPU.clm_apply ((hV.sub hU).fderivWithin hs hk₀))
    ((hPV.sub hPU).clm_apply (hV.fderivWithin hs hk₀)) hu hs k.le_succ hx

/-- The transverse derivatives of `V - U`. -/
private theorem iteratedLieDerivWithin_sub_eq_zero (hs : UniqueDiffOn ℝ s) (hC : C ⊆ s) {m n : ℕ}
    (hU : ContDiffOn ℝ m U s) (hV : ContDiffOn ℝ m V s) (hu : ContDiffOn ℝ n u s) (hmn : m ≤ n + 1)
    (h₀ : ∀ j < k, EqOn (iteratedLieDerivWithin ℝ j V u s) (iteratedLieDerivWithin ℝ j U u s) C)
    (hkm : k ≤ m + 1) (j : ℕ) (hj : j < k) (y : E) (hy : y ∈ C) :
    iteratedLieDerivWithin ℝ j (fun z ↦ V z - U z) u s y = 0 := by
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast (by omega : j ≤ m)
  rw [iteratedLieDerivWithin_sub (hV.of_le hjm) (hU.of_le hjm) hu hs (by omega) (hC hy),
    h₀ j hj hy, sub_self]

/-- **The first transverse derivative of a quasilinear operator which sees the difference of two
fields.** If `U` and `V` have the same transverse derivatives of order at most `k` on `C`, then
`L_u^k (𝒫 V - 𝒫 U) = P(U) (ζ ⊗ (L_u^(k+1) V - L_u^(k+1) U))` on `C`. -/
theorem iteratedLieDerivWithin_quasilinear_sub_eq_symbol (hζ : IsTransverseConormal C u ζ)
    (hs : UniqueDiffOn ℝ s) (hsi : s ⊆ closure (interior s)) (hC : C ⊆ s) (hO : IsOpen O)
    (hP : ContDiffOn ℝ k P O) (hU : ContDiffOn ℝ (k + 1 : ℕ) U s)
    (hV : ContDiffOn ℝ (k + 1 : ℕ) V s) (hu : ContDiffOn ℝ k u s) (hUO : MapsTo U s O)
    (hVO : MapsTo V s O)
    (h₀ : ∀ j < k + 1,
      EqOn (iteratedLieDerivWithin ℝ j V u s) (iteratedLieDerivWithin ℝ j U u s) C)
    (hx : x ∈ C) :
    iteratedLieDerivWithin ℝ k
        (fun y ↦ P (V y) (fderivWithin ℝ V s y) - P (U y) (fderivWithin ℝ U s y)) u s x =
      P (U x) ((ζ x).smulRight (iteratedLieDerivWithin ℝ (k + 1) V u s x -
        iteratedLieDerivWithin ℝ (k + 1) U u s x)) := by
  have hk₀ : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk₁ : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have hPU : ContDiffOn ℝ k (fun y ↦ P (U y)) s := hP.comp (hU.of_le hk₁) hUO
  have hPV : ContDiffOn ℝ k (fun y ↦ P (V y)) s := hP.comp (hV.of_le hk₁) hVO
  have hVU := hV.sub hU
  have hUV : EqOn V U C := by simpa only [iteratedLieDerivWithin_zero] using h₀ 0 k.succ_pos
  have hz := iteratedLieDerivWithin_sub_eq_zero hs hC hU hV hu le_rfl h₀ (by omega)
  have hz' (j : ℕ) (hj : j < k) (y : E) (hy : y ∈ C) :
      iteratedLieDerivWithin ℝ j (fderivWithin ℝ (fun z ↦ V z - U z) s) u s y = 0 := by
    rw [hζ.iteratedLieDerivWithin_fderivWithin_eq_smulRight hs hsi hC
      (hVU.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 1)))
      (hu.of_le (by exact_mod_cast hj.le)) (fun i hi ↦ hz i (by omega)) hy,
      hz (j + 1) (by omega) y hy, ContinuousLinearMap.smulRight_zero]
  -- The difference of the coefficients does not contribute.
  have hcoef (j : ℕ) (hj : j ≤ k) (y : E) (hy : y ∈ C) :
      iteratedLieDerivWithin ℝ j (fun z ↦ P (V z) - P (U z)) u s y = 0 := by
    rcases eq_or_ne j 0 with rfl | hj₀
    · simp only [iteratedLieDerivWithin_zero, hUV hy, sub_self]
    · have hjk : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
      rw [iteratedLieDerivWithin_comp_sub_comp hs hC hO (hP.of_le hjk)
        (hV.of_le (hjk.trans hk₁)) (hU.of_le (hjk.trans hk₁)) (hu.of_le hjk) hVO hUO hj₀
        (fun i hi ↦ h₀ i (by omega)) hy, h₀ j (by omega) hy, sub_self, map_zero]
  rw [iteratedLieDerivWithin_quasilinear_sub_eq_add hs hP hU hV hu hUO hVO (hC hx),
    iteratedLieDerivWithin_clm_apply_of_vanish hs hC hPU (hVU.fderivWithin hs hk₀) hu hz' hx,
    iteratedLieDerivWithin_clm_apply_of_vanish_left hs hC (hPV.sub hPU) (hV.fderivWithin hs hk₀)
      hu (fun j hj ↦ hcoef j hj.le) hx,
    hcoef k le_rfl x hx, zero_apply, add_zero,
    hζ.iteratedLieDerivWithin_fderivWithin_eq_smulRight hs hsi hC hVU hu hz hx,
    iteratedLieDerivWithin_sub hV hU hu hs le_rfl (hC hx)]

/-- **The transport equation for the difference of transverse derivatives.** If `U` and `V` have the
same transverse derivatives of order less than `k` on `C`, where `k ≥ 1`, then
`W = L_u^k V - L_u^k U` satisfies
`L_u^k (𝒫 V - 𝒫 U) = P(U) (D W - k (ζ ∘ D u) ⊗ W) + k (P'(U) L_u U) (ζ ⊗ W) + (P'(U) W) (D V)`
on `C`. -/
theorem iteratedLieDerivWithin_quasilinear_sub (hζ : IsTransverseConormal C u ζ)
    (hs : UniqueDiffOn ℝ s) (hsi : s ⊆ closure (interior s)) (hC : C ⊆ s) (hO : IsOpen O)
    (hP : ContDiffOn ℝ k P O) (hU : ContDiffOn ℝ (k + 1 : ℕ) U s)
    (hV : ContDiffOn ℝ (k + 1 : ℕ) V s) (hu : ContDiffOn ℝ k u s) (hUO : MapsTo U s O)
    (hVO : MapsTo V s O) (hk : k ≠ 0)
    (h₀ : ∀ j < k, EqOn (iteratedLieDerivWithin ℝ j V u s) (iteratedLieDerivWithin ℝ j U u s) C)
    (hx : x ∈ C) :
    iteratedLieDerivWithin ℝ k
        (fun y ↦ P (V y) (fderivWithin ℝ V s y) - P (U y) (fderivWithin ℝ U s y)) u s x =
      P (U x) (fderivWithin ℝ (fun y ↦ iteratedLieDerivWithin ℝ k V u s y -
            iteratedLieDerivWithin ℝ k U u s y) s x -
          (k : ℝ) • ((ζ x).comp (fderivWithin ℝ u s x)).smulRight
            (iteratedLieDerivWithin ℝ k V u s x - iteratedLieDerivWithin ℝ k U u s x)) +
        (k : ℝ) • fderiv ℝ P (U x) (lieDerivWithin ℝ U u s x)
          ((ζ x).smulRight (iteratedLieDerivWithin ℝ k V u s x -
            iteratedLieDerivWithin ℝ k U u s x)) +
        fderiv ℝ P (U x) (iteratedLieDerivWithin ℝ k V u s x - iteratedLieDerivWithin ℝ k U u s x)
          (fderivWithin ℝ V s x) := by
  have hk₀ : ((k : ℕ∞ω) + 1) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast le_rfl
  have hk₁ : (k : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast k.le_succ
  have hk₂ : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hPU : ContDiffOn ℝ k (fun y ↦ P (U y)) s := hP.comp (hU.of_le hk₁) hUO
  have hVU := hV.sub hU
  have hDVU := hVU.fderivWithin hs hk₀
  have hz := iteratedLieDerivWithin_sub_eq_zero hs hC hU hV hu le_rfl h₀ (by omega)
  have hsub : EqOn (iteratedLieDerivWithin ℝ k (fun z ↦ V z - U z) u s)
      (fun y ↦ iteratedLieDerivWithin ℝ k V u s y - iteratedLieDerivWithin ℝ k U u s y) s :=
    fun y hy ↦ iteratedLieDerivWithin_sub (hV.of_le hk₁) (hU.of_le hk₁) hu hs k.le_succ hy
  -- The first term: the Leibniz rule one order above the order of vanishing of `D (V - U)`.
  have hfirst : iteratedLieDerivWithin ℝ k
      (fun y ↦ P (U y) (fderivWithin ℝ (fun z ↦ V z - U z) s y)) u s x =
      P (U x) (iteratedLieDerivWithin ℝ k (fderivWithin ℝ (fun z ↦ V z - U z) s) u s x) +
        (k : ℝ) • fderiv ℝ P (U x) (lieDerivWithin ℝ U u s x)
          ((ζ x).smulRight (iteratedLieDerivWithin ℝ k (fun z ↦ V z - U z) u s x)) := by
    have hL : lieDerivWithin ℝ (fun y ↦ P (U y)) u s x =
        fderiv ℝ P (U x) (lieDerivWithin ℝ U u s x) :=
      lieDerivWithin_comp (hs x (hC hx))
        ((hP.contDiffAt (hO.mem_nhds (hUO (hC hx)))).differentiableAt hk₂)
        (hU.differentiableOn h1 x (hC hx))
    have hsymbol (j : ℕ) (hj : j < k) (y : E) (hy : y ∈ C) :
        iteratedLieDerivWithin ℝ j (fderivWithin ℝ (fun z ↦ V z - U z) s) u s y =
          (ζ y).smulRight (iteratedLieDerivWithin ℝ (j + 1) (fun z ↦ V z - U z) u s y) :=
      hζ.iteratedLieDerivWithin_fderivWithin_eq_smulRight hs hsi hC
        (hVU.of_le (by exact_mod_cast (by omega : j + 1 ≤ k + 1)))
        (hu.of_le (by exact_mod_cast hj.le)) (fun i hi ↦ hz i (by omega)) hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
    rw [iteratedLieDerivWithin_succ_clm_apply_of_vanish hs hC hPU hDVU
      (hu.of_le (by exact_mod_cast m.le_succ)) (fun j hj y hy ↦ by
        rw [hsymbol j (by omega) y hy, hz (j + 1) (by omega) y hy,
          ContinuousLinearMap.smulRight_zero]) hx, hsymbol m m.lt_succ_self x hx]
    rw [hL]
  -- The second term: the chain rule for the coefficients.
  have hsecond := iteratedLieDerivWithin_comp_sub_comp_clm_apply (A := fderivWithin ℝ V s) hs hC hO
    hP (hV.of_le hk₁) (hU.of_le hk₁) (hV.fderivWithin hs hk₀) hu hVO hUO hk h₀ hx
  rw [iteratedLieDerivWithin_quasilinear_sub_eq_add hs hP hU hV hu hUO hVO (hC hx), hfirst, hsecond,
    hζ.iteratedLieDerivWithin_fderivWithin_of_vanish hs hsi hC hVU hu hz hx, hsub (hC hx),
    _root_.fderivWithin_congr hsub (hsub (hC hx))]

end IsTransverseConormal

end TauCeti
