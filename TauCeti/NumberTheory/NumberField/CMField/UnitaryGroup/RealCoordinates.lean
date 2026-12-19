/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates

/-!
# The real and finite coordinates of Weil data

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `n` be a finite set.
The signature operator `ε_s` is `diag(s)` at infinity and the identity at finite places.
The adelic Heisenberg datum `β_s(x, y) = ψ(½ j · y* ε_s x)` of signature `s` lives on
`𝔸^n = E_∞^n × 𝔸_f^n` (`TauCeti.adelicHeisenbergDatum`). Weil data fix coordinates on this group:

* the **real coordinates** `y ∈ ℂ^{Φ × n} ↦ (κ_w y_{w,i})_{i,w} ∈ E_∞^n`, where `κ_w` is the real
  scale `(2π Im Φ_w(j))^{−1/2}` (`TauCeti.WeilData.realScale`) and a complex number is read as a
  component at `w` through the embedding `Φ_w` of `Φ` above `w`
  (`TauCeti.CMType.completionRingEquiv`);
* the **finite coordinates** `z ∈ 𝔸_f^n ↦ α z`.

Together they identify `ℂ^{Φ × n} × 𝔸_f^n` with `𝔸^n` (`TauCeti.WeilData.coordEquiv`). The real
vector of `y` and the finite vector of `z` are `realVec(y) = (κ y, 0)` and `finVec(z) = (0, α z)`;
the finite image of a rational vector `γ ∈ E^n` is `α⁻¹ γ ∈ 𝔸_f^n`, so that
`finVec(α⁻¹ γ) = (0, γ)`.
The measure `μ` on `𝔸^n` is the image under these coordinates of `π^{−|Φ × n|}` times Lebesgue
measure on `ℂ^{Φ × n}` times the Haar measure `λ` on `𝔸_f^n` with `λ(Ô^n) = 1`
(`TauCeti.WeilData.vacuumMeasure`); it is an additive Haar measure.

The coordinates are chosen to split the Heisenberg datum and the adelic vacuum:

* in real coordinates, the infinite part `ψ_∞(½ j · (κ y)* ε_s (κ x))` of the datum is the Fock
  datum
  `exp((y* ε x − x* ε y)/2)` on `ℂ^{Φ × n}` for the signs `ε(w, i) = s_i`
  (`TauCeti.WeilData.infiniteAdeleAddChar_realCoord`), as `Im Φ_w(j) κ_w² = (2π)⁻¹`;
* for coordinate inputs `(u, z)` and `(v, z′)`, `β_s` is the Fock datum of `u, v` times
  `ψ_f(½ j · (α z′)* (α z))` (`TauCeti.WeilData.adelicHeisenbergDatum_coordEquiv`), and on real
  vectors it is the Fock datum (`TauCeti.WeilData.adelicHeisenbergDatum_realVec`);
* the adelic vacuum at `(κ y, α z)` is the Gaussian `exp(−|y|²/2)` times `semi(z)` on `Ô^n` and `0`
  off it (`TauCeti.WeilData.vacuum_adelicVectorEquiv_coordEquiv`), because
  `ψ_f(−¼ (α z)* (α z)) = semi(z)` for every `z`
  (`TauCeti.WeilData.semichar_eq_finiteAdeleAddChar`).

## Main definitions

* `TauCeti.WeilData.realCoord`, `TauCeti.WeilData.finCoord`, `TauCeti.WeilData.coordEquiv`: the
  real, finite and adelic coordinates.
* `TauCeti.WeilData.realVec`, `TauCeti.WeilData.finVec`, `TauCeti.WeilData.finImage`: real and
  finite vectors and the finite image of a rational vector.
* `TauCeti.WeilData.realImage`: the real image `u_γ = (κ_w⁻¹ Φ_w(γ_i))_{w,i}` of a rational vector
  `γ ∈ E^n`, the real coordinates of the infinite adele `γ`.
* `TauCeti.WeilData.mixedCoord`: the real coordinates `ℂ^{Φ × n} ≃ E_∞^n` read in the mixed space
  of `E`; it sends real images to mixed embeddings (`TauCeti.WeilData.mixedCoord_realImage`).
* `TauCeti.WeilData.vacuumMeasure`: the measure `μ` on `𝔸^n`.

## Main results

* `TauCeti.WeilData.denseRange_finImage`, `TauCeti.WeilData.realImage_injective`: finite images
  of rational vectors are dense in `𝔸_f^n`, and a rational vector is determined by its real image.
* `TauCeti.WeilData.infiniteAdeleAddChar_realCoord`,
  `TauCeti.WeilData.adelicHeisenbergDatum_coordEquiv`,
  `TauCeti.WeilData.adelicHeisenbergDatum_realVec`: the Heisenberg datum in coordinates.
* `TauCeti.WeilData.norm_realCoord_symm_le`: componentwise bounds of `x ∈ E_∞^n` bound its real
  coordinates.
* `TauCeti.WeilData.semichar_eq_finiteAdeleAddChar`: `semi(z) = ψ_f(−¼ (α z)* (α z))`.
* `TauCeti.WeilData.semichar_finImage_eq_numberFieldTraceChar`,
  `TauCeti.WeilData.semichar_finImage_eq_circleExp`: for a rational vector `γ ∈ E^n`,
  `semi(α⁻¹ γ) = exp (2πi Tr_{E/ℚ}(−¼ γ* γ)) = exp (−πi k)` with `k = Σ_{w,i} |Φ_w(γ_i)|²`, as
  `Tr_{E/ℚ}(γ* γ) = 2 k`.
* `TauCeti.WeilData.semichar_finImage_sq_eq_one_iff`,
  `TauCeti.WeilData.coe_semichar_finImage_eq_neg_one_zpow`: `semi(α⁻¹ γ)² = 1` exactly when `k`
  is an integer, and then `semi(α⁻¹ γ) = (−1)^k`.
* `TauCeti.WeilData.vacuum_adelicVectorEquiv_coordEquiv`: the adelic vacuum in coordinates.
* `TauCeti.WeilData.measurePreserving_coordEquiv`: the coordinates carry the product measure to
  `μ`.

The index set `Φ × n` of the real coordinates is written `InfinitePlace E × n`: a CM type picks
exactly one embedding `Φ_w` above each infinite place `w` (`TauCeti.CMType.embedding`).

## Attribution

The coordinates and the measure correspond to `New.realVec`, `New.finVec` and `New.vacuumMeasure`
in `src/Lib/Weil/Construction/AdelicRepresentation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The statements
and proofs here, through the identification `E_w ≅ ℂ` of a CM type and the Fock datum, were
written independently.

`TauCeti.WeilData.realImage` is adapted from `New.realImageHom` in
`src/Lib/Weil/Construction/ThetaDictionary.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

`TauCeti.WeilData.semichar_finImage_eq_circleExp` and
`TauCeti.WeilData.coe_semichar_finImage_eq_neg_one_zpow` adapt `New.semichar_finiteImage_eq_exp`
and `New.exists_semichar_finiteImage_eq_neg_one_zpow` in
`grh/src/Lib/Weil/Construction/ThetaDictionary.lean` of https://github.com/lsernau/grh-lean at
revision `72fead102f` (Apache 2.0). There the value of the semicharacter at a rational vector is
read off a canonical multiplier; here it is computed from the trace character of `E`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open NumberField.InfinitePlace.Completion MeasureTheory Measure Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}

namespace TauCeti

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {n : Type*}

/-! ### The coordinates -/

/-- The **real coordinates** `ℂ^{Φ × n} ≃ E_∞^n`, `y ↦ (κ_w y_{w,i})_{i,w}`, a complex number
being read as a component at `w` through the embedding `Φ_w` of `Φ` above `w`. -/
def realCoord : (InfinitePlace E × n → ℂ) ≃ₜ+ (n → InfiniteAdeleRing E) :=
  ContinuousAddEquiv.mk'
    (((Homeomorph.piCongrLeft (Equiv.prodComm (InfinitePlace E) n)).trans
      Homeomorph.piCurry).trans (Homeomorph.piCongrRight fun _ : n ↦
        Homeomorph.piCongrRight fun w : InfinitePlace E ↦
          (ContinuousAddEquiv.mulLeft
            (Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w))).toHomeomorph.trans
            { toEquiv := (Φ.completionRingEquiv w).symm.toEquiv
              continuous_toFun := Φ.continuous_completionRingEquiv_symm w
              continuous_invFun := by
                -- The inverse of `RingEquiv.symm.toEquiv` reduces to the original ring
                -- equivalence; `change` exposes that map in this anonymous homeomorphism,
                -- before an evaluation lemma for the homeomorphism can be stated.
                change Continuous fun z ↦ Φ.completionRingEquiv w z
                simp_rw [CMType.completionRingEquiv_apply]
                exact Φ.continuous_completionEmbedding w }))
    (fun x y ↦ funext₂ fun i w ↦ by
      -- the composite homeomorphism is, by definition, `y ↦ Φ_w⁻¹ (κ_w y_{w,i})` at `(i, w)`;
      -- `change` exposes this formula, as `realCoord_apply` is not yet available
      change (Φ.completionRingEquiv w).symm (W.realScale w * (x (w, i) + y (w, i))) =
        (Φ.completionRingEquiv w).symm (W.realScale w * x (w, i)) +
          (Φ.completionRingEquiv w).symm (W.realScale w * y (w, i))
      rw [mul_add, map_add])

/-- The defining formula of the real coordinates: the component at `w` of the `i`-th coordinate
of `realCoord y` is the complex number `κ_w y_{w,i}` read in `E_w` through `Φ_w`. -/
theorem realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n) (w : InfinitePlace E) :
    W.realCoord y i w = (Φ.completionRingEquiv w).symm (W.realScale w * y (w, i)) :=
  (rfl)

/-- The real coordinates read through `Φ_w`: the component at `w` of the `i`-th coordinate of
`realCoord y` is `κ_w y_{w,i}`. -/
@[simp]
theorem completionEmbedding_realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n)
    (w : InfinitePlace E) :
    Φ.completionEmbedding w (W.realCoord y i w) = W.realScale w * y (w, i) := by
  rw [← CMType.completionRingEquiv_apply, realCoord_apply, RingEquiv.apply_symm_apply]

/-- The inverse of the real coordinates: `x ↦ (κ_w⁻¹ Φ_w(x_{i,w}))_{w,i}`. -/
@[simp]
theorem realCoord_symm_apply (x : n → InfiniteAdeleRing E) (p : InfinitePlace E × n) :
    W.realCoord.symm x p = (W.realScale p.1 : ℂ)⁻¹ * Φ.completionEmbedding p.1 (x p.2 p.1) := by
  -- the inverse of the composite homeomorphism is, by definition, `x ↦ κ_w⁻¹ Φ_w(x_{i,w})` at
  -- `p = (w, i)`; `change` exposes this formula
  change (W.realScale p.1 : ℂ)⁻¹ * Φ.completionRingEquiv p.1 (x p.2 p.1) = _
  rw [CMType.completionRingEquiv_apply]

/-- The norm of a real coordinate: `‖(κ y)_{i,w}‖ = κ_w ‖y_{w,i}‖`. -/
theorem norm_realCoord_apply (y : InfinitePlace E × n → ℂ) (i : n) (w : InfinitePlace E) :
    ‖W.realCoord y i w‖ = W.realScale w * ‖y (w, i)‖ := by
  rw [← Φ.norm_completionEmbedding, completionEmbedding_realCoord_apply, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (W.realScale_pos w).le]

/-- If every component of `x ∈ E_∞^n` has norm at most `B ≥ 0`, then the real coordinates
`κ⁻¹ x` have norm at most `(∑_w κ_w⁻¹) B`. -/
theorem norm_realCoord_symm_le [Fintype n] {x : n → InfiniteAdeleRing E} {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i w, ‖x i w‖ ≤ B) :
    ‖W.realCoord.symm x‖ ≤ (∑ w : InfinitePlace E, (W.realScale w)⁻¹) * B := by
  have h_scale (w : InfinitePlace E) : 0 ≤ (W.realScale w)⁻¹ := (inv_pos.2 (W.realScale_pos w)).le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun w _ ↦ h_scale w)
    hB)).2 fun ⟨w, i⟩ ↦ ?_
  rw [realCoord_symm_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos w).le, Φ.norm_completionEmbedding]
  exact (mul_le_mul_of_nonneg_left (hx i w) (h_scale w)).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun w _ ↦ h_scale w) (Finset.mem_univ w)) hB)

/-- The **finite coordinates** `𝔸_f^n ≃ 𝔸_f^n`, `z ↦ α z`. -/
def finCoord : (n → 𝔸ᶠ[E]) ≃ₜ+ (n → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mulLeft (MulEquiv.piUnits.symm (fun _ : n ↦ W.α))

@[simp]
theorem finCoord_apply (z : n → 𝔸ᶠ[E]) : W.finCoord z = W.α • z :=
  (rfl)

@[simp]
theorem finCoord_symm_apply (x : n → 𝔸ᶠ[E]) : W.finCoord.symm x = W.α⁻¹ • x :=
  (rfl)

/-- The **coordinates** `ℂ^{Φ × n} × 𝔸_f^n ≃ 𝔸^n = E_∞^n × 𝔸_f^n`, `(y, z) ↦ (κ y, α z)`. -/
def coordEquiv : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E]) ≃ₜ+
    (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  ContinuousAddEquiv.mk' (W.realCoord.toHomeomorph.prodCongr W.finCoord.toHomeomorph)
    (fun x y ↦ by exact Prod.ext (map_add W.realCoord x.1 y.1) (map_add W.finCoord x.2 y.2))

@[simp]
theorem coordEquiv_apply (x : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E])) :
    W.coordEquiv x = (W.realCoord x.1, W.finCoord x.2) :=
  (rfl)

@[simp]
theorem coordEquiv_symm_apply (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.coordEquiv.symm x = (W.realCoord.symm x.1, W.finCoord.symm x.2) :=
  (rfl)

/-- The finite coordinate `z` is recovered from the finite part of `(κ y, α z)`:
`α⁻¹ (α z) = z`. -/
theorem inv_smul_coordEquiv_snd (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.α⁻¹ • (W.coordEquiv (y, z)).2 = z := by
  rw [coordEquiv_apply, finCoord_apply, inv_smul_smul]

/-- The **real vector** `realVec(y) = (κ y, 0)` of `y ∈ ℂ^{Φ × n}`. -/
def realVec (y : InfinitePlace E × n → ℂ) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  W.coordEquiv (y, 0)

/-- The **finite vector** `finVec(z) = (0, α z)` of `z ∈ 𝔸_f^n`. -/
def finVec (z : n → 𝔸ᶠ[E]) : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  W.coordEquiv (0, z)

theorem realVec_apply (y : InfinitePlace E × n → ℂ) : W.realVec y = (W.realCoord y, 0) := by
  simp [realVec]

theorem finVec_apply (z : n → 𝔸ᶠ[E]) : W.finVec z = (0, W.α • z) := by
  simp [finVec]

/-- The finite vector of `z` is the adelic vector with real coordinate `0` and finite
coordinate `z`. -/
theorem finVec_eq_coordEquiv (z : n → 𝔸ᶠ[E]) : W.finVec z = W.coordEquiv (0, z) := by
  simp [finVec_apply]

/-- The real vector of `y` is the adelic vector with real coordinate `y` and finite
coordinate `0`. -/
theorem realVec_eq_coordEquiv (y : InfinitePlace E × n → ℂ) :
    W.realVec y = W.coordEquiv (y, 0) := by
  simp [realVec_apply]

@[simp]
theorem realVec_zero : W.realVec (0 : InfinitePlace E × n → ℂ) = 0 := by
  simp [realVec]

@[simp]
theorem realVec_add (x y : InfinitePlace E × n → ℂ) :
    W.realVec (x + y) = W.realVec x + W.realVec y := by
  simp [realVec, ← map_add, Prod.mk_add_mk]

/-- The coordinate insertion is continuous. -/
@[fun_prop]
theorem continuous_realVec : Continuous (W.realVec (n := n)) := by
  unfold realVec
  fun_prop

@[simp]
theorem finVec_zero : W.finVec (0 : n → 𝔸ᶠ[E]) = 0 := by
  simp [finVec]

@[simp]
theorem finVec_add (x y : n → 𝔸ᶠ[E]) :
    W.finVec (x + y) = W.finVec x + W.finVec y := by
  simp [finVec, Prod.mk_add_mk]

/-- The finite coordinate insertion commutes with negation. -/
@[simp]
theorem finVec_neg (x : n → 𝔸ᶠ[E]) : W.finVec (-x) = -W.finVec x := by
  simp [finVec]

/-- The coordinate insertion is continuous. -/
@[fun_prop]
theorem continuous_finVec : Continuous (W.finVec (n := n)) := by
  unfold finVec
  fun_prop

/-- A real vector plus a finite vector is the adelic vector with those coordinates:
`realVec(y) + finVec(z) = (κ y, α z)`. -/
theorem realVec_add_finVec (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.realVec y + W.finVec z = W.coordEquiv (y, z) := by
  rw [realVec, finVec, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The **finite image** `α⁻¹ γ ∈ 𝔸_f^n` of a rational vector `γ ∈ E^n`. -/
def finImage (γ : n → E) : n → 𝔸ᶠ[E] := W.finCoord.symm fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)

theorem finImage_def (γ : n → E) :
    W.finImage γ = W.α⁻¹ • fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i) :=
  W.finCoord_symm_apply _

/-- The finite coordinates of the finite image of `γ ∈ E^n` are the finite adele `γ`. -/
@[simp]
theorem smul_finImage (γ : n → E) :
    W.α • W.finImage γ = fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i) := by
  rw [← finCoord_apply, finImage, ContinuousAddEquiv.apply_symm_apply]

/-- The finite vector of the finite image of `γ ∈ E^n` is `(0, γ)`. -/
@[simp]
theorem finVec_finImage (γ : n → E) :
    W.finVec (W.finImage γ) = (0, fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)) := by
  rw [finVec_apply, smul_finImage]

@[simp]
theorem finImage_zero : W.finImage (0 : n → E) = 0 := by
  ext i
  simp [finImage_def]

@[simp]
theorem finImage_add (x y : n → E) : W.finImage (x + y) = W.finImage x + W.finImage y := by
  ext i
  simp [finImage_def, smul_add]

/-- The finite image of `c γ`, for `c ∈ E`, is `c` times the finite image of `γ`. -/
@[simp]
theorem finImage_smul (c : E) (γ : n → E) :
    W.finImage (c • γ) = algebraMap E 𝔸ᶠ[E] c • W.finImage γ := by
  ext i
  simp only [finImage_def, Pi.smul_apply, smul_eq_mul, map_mul, Units.smul_def]
  exact mul_left_comm _ _ _

/-- Finite images of rational vectors are dense in `𝔸_f^n`. -/
theorem denseRange_finImage : DenseRange (W.finImage (n := n)) := by
  have h := (W.finCoord (n := n)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ ↦ denseRange_algebraMap (𝓞 E) E) (W.finCoord (n := n)).symm.continuous
  convert h using 1
  funext γ i
  rw [Function.comp_apply, finCoord_symm_apply, finImage_def, Pi.smul_apply, Pi.smul_apply,
    Pi.map_apply]

/-- The **real image** `u_γ = (κ_w⁻¹ Φ_w(γ_i))_{w,i} ∈ ℂ^{Φ × n}` of a rational vector `γ ∈ E^n`:
the real coordinates of the infinite adelic vector `γ`. -/
def realImage : (n → E) →+ InfinitePlace E × n → ℂ :=
  W.realCoord.symm.toAddEquiv.toAddMonoidHom.comp
    ((algebraMap E (InfiniteAdeleRing E)).toAddMonoidHom.compLeft n)

/-- The real image of `γ` is `realCoord.symm` of the infinite adele `γ`. -/
theorem realImage_def (γ : n → E) :
    W.realImage γ = W.realCoord.symm fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i) :=
  (rfl)

/-- The real coordinates of the real image of `γ` are the infinite adele `γ`. -/
@[simp]
theorem realCoord_realImage (γ : n → E) :
    W.realCoord (W.realImage γ) = fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i) := by
  rw [realImage_def, ContinuousAddEquiv.apply_symm_apply]

/-- The entries of the real image: `(u_γ)_{w,i} = κ_w⁻¹ Φ_w(γ_i)`. -/
@[simp]
theorem realImage_apply (γ : n → E) (p : InfinitePlace E × n) :
    W.realImage γ p = (W.realScale p.1 : ℂ)⁻¹ * Φ.embedding p.1 (γ p.2) := by
  simp [realImage_def]

/-- The real image of `c γ`, for `c ∈ E`, is `Φ_w(c)` times the real image of `γ` at the places
`w`: `(u_{c γ})_{w,i} = Φ_w(c) (u_γ)_{w,i}`. -/
theorem realImage_smul (c : E) (γ : n → E) :
    W.realImage (c • γ) = (fun p ↦ Φ.embedding p.1 c) * W.realImage γ := by
  funext p
  rw [Pi.mul_apply, realImage_apply, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_left_comm _ _ _

/-- A rational vector is determined by its real image. -/
theorem realImage_injective : Function.Injective (W.realImage (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun γ hγ ↦ funext fun i ↦ ?_
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h := congrFun hγ (w, i)
  rw [realImage_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, map_eq_zero] at h
  exact h.resolve_left (W.ofReal_realScale_ne_zero w)

/-- In coordinates, the real and finite images of a rational vector `γ ∈ E^n` recover the
diagonal adelic vector `(γ, γ) ∈ E_∞^n × 𝔸_f^n`. -/
theorem coordEquiv_realImage_finImage (γ : n → E) :
    W.coordEquiv (W.realImage γ, W.finImage γ) =
      (fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i), fun i ↦ algebraMap E 𝔸ᶠ[E] (γ i)) := by
  rw [coordEquiv_apply, realCoord_realImage, finCoord_apply, smul_finImage]

variable (n) in
/-- The real coordinates `ℂ^{Φ × n} ≃ E_∞ⁿ`, read in the mixed space of `E`. -/
def mixedCoord : (InfinitePlace E × n → ℂ) ≃L[ℝ] (n → mixedEmbedding.mixedSpace E) :=
  -- `E_∞` is not a real vector space, so the two factors are composed as continuous additive
  -- equivalences before passing to real linear ones.
  let e := InfiniteAdeleRing.continuousAddEquivMixedSpace E
  let h := W.realCoord.toHomeomorph.trans (Homeomorph.piCongrRight fun _ : n ↦ e.toHomeomorph)
  (W.realCoord.toAddEquiv.trans (AddEquiv.piCongrRight fun _ ↦ e.toAddEquiv)).toRealLinearEquiv
    h.continuous h.symm.continuous

/-- The mixed coordinates are the real coordinates read in the mixed space. -/
@[simp]
theorem mixedCoord_apply (x : InfinitePlace E × n → ℂ) (i : n) :
    W.mixedCoord n x i = InfiniteAdeleRing.ringEquiv_mixedSpace E (W.realCoord x i) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace_apply E _

/-- The inverse of the mixed coordinates. -/
@[simp]
theorem mixedCoord_symm_apply (y : n → mixedEmbedding.mixedSpace E) :
    (W.mixedCoord n).symm y =
      W.realCoord.symm fun i ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm (y i) :=
  congrArg W.realCoord.symm <| funext fun i ↦
    InfiniteAdeleRing.continuousAddEquivMixedSpace_symm_apply E (y i)

/-- The mixed coordinates of a real image are the mixed embedding of the vector. -/
theorem mixedCoord_realImage (γ : n → E) :
    W.mixedCoord n (W.realImage γ) = fun i ↦ mixedEmbedding E (γ i) := by
  funext i
  rw [mixedCoord_apply, realCoord_realImage, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-! ### The Heisenberg datum in coordinates -/

variable [Fintype n]

/-- The infinite trace of the infinite datum in real coordinates. With
`H = Σ_{w,i} s_i conj(y_{w,i}) x_{w,i}`, the infinite adele `½ j · (κ y)* ε_s (κ x)` has trace
`−Im H / (2π)`. -/
private theorem infiniteAdeleTrace_realCoord [DecidableEq n] (s : n → ℤˣ)
    (x y : InfinitePlace E × n → ℂ) :
    infiniteAdeleTrace E (algebraMap E (InfiniteAdeleRing E) (W.j / 2) *
        (star (W.realCoord y) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
          W.realCoord x)) =
      -(∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (y p) * x p)).im / (2 * π) := by
  have hc := (CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩)
  rw [infiniteAdeleTrace_apply, Fintype.sum_prod_type, Complex.im_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(hc.isComplex w).mult_eq_two, ← Φ.re_completionEmbedding]
  -- read the component at `w` in `ℂ` through `Φ_w`
  have hj : Φ.embedding w W.j = Complex.I * (w W.j : ℂ) := by
    apply Complex.ext <;> simp [W.re_embedding_j, W.im_embedding_j]
  have hκ := W.apply_j_mul_realScale_sq w
  -- evaluation at `w` followed by `Φ_w`, as a ring homomorphism `E_∞ →+* ℂ`
  set φ := Φ.infiniteAdeleToComplex w
  have hφ (a : InfiniteAdeleRing E) : Φ.completionEmbedding w (a w) = φ a :=
    (Φ.infiniteAdeleToComplex_apply w a).symm
  have hstar (a : InfiniteAdeleRing E) : φ (star a) = conj (φ a) :=
    Φ.infiniteAdeleToComplex_star w a
  have hR (v : InfinitePlace E × n → ℂ) (i : n) :
      φ (W.realCoord v i) = W.realScale w * v (w, i) := by
    rw [← hφ, completionEmbedding_realCoord_apply]
  have ht : φ (algebraMap E (InfiniteAdeleRing E) (W.j / 2)) = Complex.I * (w W.j : ℂ) / 2 := by
    rw [Φ.infiniteAdeleToComplex_algebraMap, map_div₀, hj, map_ofNat]
  rw [hφ]
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_mul, _root_.map_sum, map_intCast,
    hstar, hR, ht, Complex.conj_ofReal]
  simp only [Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- collect the real factor `|j|_w κ_w² = (2π)⁻¹`
  have h : Complex.I * (w W.j : ℂ) / 2 * (W.realScale w * conj (y (w, i)) *
      (((s i : ℤ) : ℂ) * (W.realScale w * x (w, i)))) =
      ((w W.j * W.realScale w ^ 2 : ℝ) : ℂ) *
        (Complex.I * (((s i : ℤ) : ℂ) * (conj (y (w, i)) * x (w, i)))) / 2 := by
    push_cast
    ring
  rw [h, hκ, Complex.div_ofNat_re, Complex.re_ofReal_mul, Complex.I_mul_re]
  field_simp
  push_cast
  ring

/-- **The infinite datum in real coordinates is the Fock datum.** For signs `s` on `n`, the
infinite part `ψ_∞(½ j · (κ y)* ε_s (κ x))` of the adelic Heisenberg datum is the Fock datum
`exp((y* ε x − x* ε y)/2)` on `ℂ^{Φ × n}` for the signs `ε(w, i) = s_i`. -/
theorem infiniteAdeleAddChar_realCoord [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : InfinitePlace E × n → ℂ) :
    (infiniteAdeleAddChar E (algebraMap E (InfiniteAdeleRing E) (W.j / 2) *
        (star (W.realCoord y) ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
          W.realCoord x)) : ℂ) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y := by
  set H := ∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (y p) * x p)
  have hconj : ∑ p : InfinitePlace E × n, ((s p.2 : ℤ) : ℂ) * (conj (x p) * y p) = conj H := by
    simpa [Fock.star_dotProduct_signMatrix_mulVec, Fock.blockSign, H] using
      (Fock.conj_star_dotProduct_signMatrix_mulVec
        (ε := Fock.blockSign (InfinitePlace E) s) y x).symm
  rw [infiniteAdeleAddChar_apply, W.infiniteAdeleTrace_realCoord, Real.fourierChar_apply,
    Fock.heisenbergDatum_apply, Fock.star_dotProduct_signMatrix_mulVec,
    Fock.star_dotProduct_signMatrix_mulVec]
  simp only [Fock.blockSign]
  rw [hconj, Complex.sub_conj]
  congr 1
  push_cast
  field_simp

/-- **The adelic Heisenberg datum in coordinates.** In the coordinates `(y, z) ↦ (κ y, α z)`, the
adelic Heisenberg datum `β_s(x, y) = ψ(½ j · y* ε_s x)`, with `ε_s = diag(s)` at infinity
and the identity at finite places, is the Fock datum of the real
coordinates, for the signs `(w, i) ↦ s_i`, times the finite datum
`ψ_f(½ j · (α z′)* (α z)) = ψ₀(½ z′* z)` of the finite coordinates. -/
theorem adelicHeisenbergDatum_coordEquiv [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : (InfinitePlace E × n → ℂ) × (n → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.coordEquiv x)
        (W.coordEquiv y) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x.1 y.1 *
        W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] (2⁻¹ : E) * (star y.2 ⬝ᵥ x.2)) := by
  rw [adelicHeisenbergDatum_apply, coordEquiv_apply, coordEquiv_apply,
    infiniteAdeleAddChar_realCoord, selfDualAddChar_apply, coe_scaleIdele]
  congr 2
  simp only [finCoord_apply, Units.smul_def]
  rw [Matrix.star_smul_dotProduct_smul, div_eq_mul_inv, map_mul (algebraMap E 𝔸ᶠ[E])]
  congr 1
  ring

/-- The adelic Heisenberg datum on real vectors is the Fock datum, for the signs
`(w, i) ↦ s_i`. -/
theorem adelicHeisenbergDatum_realVec [DecidableEq n] [DecidableEq (InfinitePlace E)]
    (s : n → ℤˣ) (x y : InfinitePlace E × n → ℂ) :
    adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (W.realVec x) (W.realVec y) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y := by
  rw [realVec, realVec, adelicHeisenbergDatum_coordEquiv]
  simp

/-! ### The vacuum in coordinates -/

/-- The quadratic form `π Σ_{i,w} |j|_w ‖(κ y)_{i,w}‖²` of the infinite vacuum in real
coordinates is `|y|²/2`. -/
private theorem pi_mul_sum_norm_realCoord_sq (y : InfinitePlace E × n → ℂ) :
    π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖W.realCoord y i w‖ ^ 2 =
      (∑ p : InfinitePlace E × n, ‖y p‖ ^ 2) / 2 := by
  have h (i : n) (w : InfinitePlace E) :
      w W.j * ‖W.realCoord y i w‖ ^ 2 = (2 * π)⁻¹ * ‖y (w, i)‖ ^ 2 := by
    rw [norm_realCoord_apply, mul_pow, ← mul_assoc, apply_j_mul_realScale_sq]
  simp only [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  field_simp

open scoped Classical in
/-- **The adelic vacuum in coordinates**: at `(κ y, α z)` the adelic vacuum is the Gaussian
`exp(−|y|²/2)` of the Fock model (`TauCeti.Fock.gaussian`) times `semi(z)` if `z ∈ Ô^n`, and `0`
otherwise. -/
theorem vacuum_adelicVectorEquiv_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    W.vacuum (adelicVectorEquiv (𝓞 E) E n (W.coordEquiv (y, z))) =
      Fock.gaussian (InfinitePlace E × n) y *
        if ∀ i, z i ∈ integralAdeles (𝓞 E) E then (W.semichar z : ℂ) else 0 := by
  set x : n → AdeleRing (𝓞 E) E := adelicVectorEquiv (𝓞 E) E n (W.coordEquiv (y, z))
  have hx₁ (i : n) : (x i).1 = W.realCoord y i := by
    simp only [x, adelicVectorEquiv_apply, coordEquiv_apply]
  have hx₂ (i : n) : (x i).2 = W.α • z i := by
    simp only [x, adelicVectorEquiv_apply, coordEquiv_apply, finCoord_apply, Pi.smul_apply]
  have hiff : (∀ i, W.α⁻¹ • (x i).2 ∈ integralAdeles (𝓞 E) E) ↔
      ∀ i, z i ∈ integralAdeles (𝓞 E) E := by
    simp only [hx₂, inv_smul_smul]
  have hexp : (Real.exp (-(π * ∑ i, ∑ w : InfinitePlace E, w W.j * ‖(x i).1 w‖ ^ 2)) : ℂ) =
      Fock.gaussian (InfinitePlace E × n) y := by
    simp only [hx₁]
    rw [W.pi_mul_sum_norm_realCoord_sq, Fock.gaussian_apply, Complex.ofReal_exp]
    push_cast
    rw [neg_div]
  by_cases h : ∀ i, z i ∈ integralAdeles (𝓞 E) E
  · rw [W.vacuum_of_forall_mem (hiff.mpr h), hexp, W.semichar_eq_finiteAdeleAddChar]
    simp only [h, implies_true, ↓reduceIte, hx₂]
  · rw [W.vacuum_of_not_forall_mem (hiff.not.mpr h)]
    simp only [h, ↓reduceIte, mul_zero]

/-! ### The semicharacter at rational vectors -/

/-- **The semicharacter at a rational vector, as a trace**: for `γ ∈ Eⁿ`,
`semi(α⁻¹ γ) = exp (2πi Tr_{E/ℚ}(-¼ γ* γ))`, the trace character of `E` at `-¼ γ* γ`. -/
theorem semichar_finImage_eq_numberFieldTraceChar (γ : n → E) :
    W.semichar (W.finImage γ) = numberFieldTraceChar E (-4⁻¹ * ∑ i, star (γ i) * γ i) := by
  have h (i : n) : W.α • W.finImage γ i = algebraMap E 𝔸ᶠ[E] (γ i) := by
    simpa only [Pi.smul_apply] using congrFun (W.smul_finImage γ) i
  simp only [semichar_eq_finiteAdeleAddChar, h, ← algebraMap_star_comm, ← map_mul, ← _root_.map_sum,
    finiteAdeleAddChar_algebraMap]

/-- **The semicharacter at a rational vector**: for `γ ∈ Eⁿ`, `semi(α⁻¹ γ) = exp (-πi k)` with
`k = Σ_{w,i} |Φ_w(γ_i)|²`, the sum over the infinite places `w` of `E` and the coordinates `i`,
where `|Φ_w(γ_i)| = w(γ_i)`. Indeed `Tr_{E/ℚ}(γ* γ) = 2 k` is twice the squared length of `γ`
in the standard space. -/
theorem semichar_finImage_eq_circleExp (γ : n → E) :
    W.semichar (W.finImage γ) =
      Circle.exp (-(π * ∑ p : InfinitePlace E × n, p.1 (γ p.2) ^ 2)) := by
  classical
  have h_trace : (Algebra.trace ℚ E (∑ i, star (γ i) * γ i) : ℝ) =
      2 * ∑ p : InfinitePlace E × n, p.1 (γ p.2) ^ 2 := by
    have h := (FramedHermitianSpace.standard E n).trace_gram_self_eq_two_mul_vectorLength_sq γ
    rw [FramedHermitianSpace.gram_standard, one_mulVec,
      FramedHermitianSpace.vectorLength_sq_eq_sum_norm_archCoordsAt_sq] at h
    simp only [dotProduct, Pi.star_apply, EuclideanSpace.norm_sq_eq,
      FramedHermitianSpace.archCoordsAt_apply,
      (FramedHermitianSpace.standard E n).archCoords_apply_eq_embedding (by simp),
      InfinitePlace.norm_embedding_eq] at h
    rw [h, Fintype.sum_prod_type]
  have h_smul : (-4⁻¹ : E) * ∑ i, star (γ i) * γ i = (-4⁻¹ : ℚ) • ∑ i, star (γ i) * γ i := by
    rw [Rat.smul_def, Rat.cast_neg, Rat.cast_inv, Rat.cast_ofNat]
  rw [semichar_finImage_eq_numberFieldTraceChar, numberFieldTraceChar_apply,
    Real.fourierChar_apply']
  refine congrArg Circle.exp ?_
  simp only [h_smul, map_smul, smul_eq_mul, Rat.cast_mul, h_trace]
  push_cast
  ring

/-- **The semicharacter at a rational vector is a sign exactly when `k` is an integer**: for
`γ ∈ Eⁿ`, `semi(α⁻¹ γ)² = 1` if and only if `k = Σ_{w,i} |Φ_w(γ_i)|²` is an integer. -/
theorem semichar_finImage_sq_eq_one_iff (γ : n → E) :
    W.semichar (W.finImage γ) ^ 2 = 1 ↔
      ∃ k : ℤ, ∑ p : InfinitePlace E × n, p.1 (γ p.2) ^ 2 = k := by
  set S := ∑ p : InfinitePlace E × n, p.1 (γ p.2) ^ 2
  rw [semichar_finImage_eq_circleExp, ← Circle.exp_nsmul, nsmul_eq_mul,
    show ((2 : ℕ) : ℝ) * -(π * S) = 2 * π * -S by push_cast; ring, ← Real.fourierChar_apply',
    Real.fourierChar_eq_one_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by push_cast; linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

/-- **The sign of the semicharacter**: if `k = Σ_{w,i} |Φ_w(γ_i)|²` is an integer, then
`semi(α⁻¹ γ) = (-1)^k`. By `TauCeti.WeilData.exists_intCast_sum_sq_apply` this is the case for
every `γ ∈ 𝔞₀ⁿ`. -/
theorem coe_semichar_finImage_eq_neg_one_zpow {γ : n → E} {k : ℤ}
    (hk : ∑ p : InfinitePlace E × n, p.1 (γ p.2) ^ 2 = k) :
    (W.semichar (W.finImage γ) : ℂ) = (-1) ^ k := by
  rw [semichar_finImage_eq_circleExp, hk, show -(π * k) = 2 * π * ((k : ℝ) * (-1 + 1 / 2)) by ring,
    ← Real.fourierChar_apply']
  exact fourierChar_halfInteger k ⟨-1, by norm_num⟩

/-! ### The measure -/

variable (n) in
/-- The **measure `μ` of the adelic vacuum** on `𝔸^n = E_∞^n × 𝔸_f^n`: the image under the
coordinates `(y, z) ↦ (κ y, α z)` of `π^{−|Φ × n|}` times Lebesgue measure on `ℂ^{Φ × n}`
(`TauCeti.Fock.measure`) times the Haar measure `λ` on `𝔸_f^n` with `λ(Ô^n) = 1`, the product of
the Haar measures on `𝔸_f` giving `Ô` mass one. -/
def vacuumMeasure : Measure ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :=
  ((Fock.measure (InfinitePlace E × n)).prod
    (finiteVectorMeasure (𝓞 E) E n)).map
      W.coordEquiv

theorem vacuumMeasure_def :
    W.vacuumMeasure n = ((Fock.measure (InfinitePlace E × n)).prod
      (finiteVectorMeasure (𝓞 E) E n)).map
        W.coordEquiv :=
  (rfl)

/-- The coordinates carry `π^{−|Φ × n|}` Lebesgue measure times `λ` to `μ`. -/
theorem measurePreserving_coordEquiv :
    MeasurePreserving W.coordEquiv ((Fock.measure (InfinitePlace E × n)).prod
      (finiteVectorMeasure (𝓞 E) E n))
      (W.vacuumMeasure n) :=
  ⟨W.coordEquiv.continuous.measurable, W.vacuumMeasure_def.symm⟩

/-- `μ` is an additive Haar measure on `𝔸^n`. -/
instance isAddHaarMeasure_vacuumMeasure : (W.vacuumMeasure n).IsAddHaarMeasure := by
  rw [vacuumMeasure_def]
  exact W.coordEquiv.isAddHaarMeasure_map _

end WeilData

end TauCeti
