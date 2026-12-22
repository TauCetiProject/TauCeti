/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.NamedVacuum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.HasLaw
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Slices of local data at an adapted point

Let `E` be a CM field with Weil data `W`, `A` a set of finite places disjoint from its conjugate,
and `π : 𝔸_f → F` a ring homomorphism reading `A` (`TauCeti.ReadsAt O A π`), for instance the
projection to the product `F` of the completions at a finite set `A`, with integers `O`. For a
Fock vector `v` of the real coordinates and a locally constant function `Ψ` with compact support on
`Fⁿ`, the **local datum** `v ⊗ ((Ψ ∘ π)·vac)` (`TauCeti.WeilData.localDatum`) is the real
insertion of `v` into the vacuum named by `x ↦ Ψ (π ∘ x)` above `A`.

Let `D` be an isotropic splitting of `V` over `V₀` along `p`, `g` adapted to `t ∈ GL_p(𝔸)` with
frames `F` seen from `g` and scaled by `t`, and `T_ξ` a family with the mixed law of `D`, `T_0 ≠ 0`,
with `T_0(ω(g) vac) = c vac₀`. If `Ψ` factors in the finite frames read through `π`, that is
`Ψ(F_f^π(π z, w, y)) = Π_i 1_O(w_i) f_i(w_i) · Ψ₀(y)`, then the slice of the local datum at the
point `κ(a, z)` of `𝔸^p` is a scalar times the local datum of `Ψ₀` and of the value `v[a]` of `v` in
the real mixed model of `g`:

`T_{(t⁻¹)* κ(a, z)}(ω(g)(v ⊗ (Ψ ∘ π)·vac)) =
  c_z Π_i ∫_O ψ_F(π(star z_i) w) f_i(w) dμ(w) · v[a] ⊗ (Ψ₀ ∘ π)·vac₀`,

where `c_z = c` if `z` is integral at every place outside `A ∪ conj A` and `0` otherwise,
`ψ_F = ψ₀ ∘ σ` is the character of `F` induced by `π` (`TauCeti.ReadsAt.addChar`), and `μ` is any
left invariant measure on `F` with `μ O = 1`. The integral over the frame variable in the
slice of a named datum (`TauCeti.IsotropicSplitting.sliceDatum`) is carried to `F^p` by `π`
(`TauCeti.ReadsAt.measurePreserving_comp`), where it factors over the coordinates.

## Main definitions

* `TauCeti.WeilData.localDatum`: the local datum `v ⊗ ((Ψ ∘ π)·vac)`.

## Main results

* `TauCeti.WeilData.localDatum_eq_smul_realIntegrated_dataVacuum`: the local datum of `v` and of
  `c` times the indicator function of `Oⁿ` is `c · (v ⊗ vac)`.
* `TauCeti.WeilData.localDatum_of_isEmpty`: on the zero space the local datum of `v` and `Ψ` is
  `v(0) Ψ(0) · vac`.
* `TauCeti.IsotropicSplitting.sliceDatum_comp_apply_eq_prod_setIntegral_mul`: the value at `y` of
  the slice of the function `x ↦ Ψ (π ∘ x)`, when `Ψ` factors at the points with last part `π ∘ y`.
* `TauCeti.IsotropicSplitting.sliceDatum_comp_eq_prod_setIntegral_smul`: the slice of the function
  `x ↦ Ψ (π ∘ x)` is `Π_i ∫_O ψ_F(π(star z_i) w) f_i(w) dμ(w)` times `x ↦ Ψ₀ (π ∘ x)`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_localDatum`: the slice of a local datum.

## References

Ported from `New.Exchange.localDatum` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` and
`New.Exchange.ReadsAt.sliceDatum_eq_prod_setIntegral_smul` and `New.Exchange.slice_localDatum` in
`src/Lib/Weil/MixedModel/Slices.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean). The source
treats the slices at the point `1` for the fixed volume on a semilocal field; here `T` is any family
with the mixed law at any adapted point, and `μ` any left invariant measure with
`μ O = 1`. The source factors the function for every last part `y`; the value at one `y`
(`TauCeti.IsotropicSplitting.sliceDatum_comp_apply_eq_prod_setIntegral_mul`) only needs the
factorization at that `y`, as for the standard row data of the terms along a line in
`New.Exchange.exists_lineTerm_localDatum` (`src/Lib/SiegelWeil/Tower/LineGaussSums.lean`).

The local datum of the indicator function of `Oⁿ` is adapted from
`New.Exchange.namedVector_det_star_eq_vacElem` in `src/New/Determinant/Exchange/LargeTriple.lean` of
the same repository and commit, which is Copyright 2026 Anthropic, PBC. There the function is the
inverse of a character at a determinant.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]
  {F : Type*} [Ring F] [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F}

variable (s : n → ℤˣ) in
/-- The **local datum** `v ⊗ ((Ψ ∘ π)·vac)`: the real insertion of the Fock vector `v` into the
vacuum named by the function `x ↦ Ψ (π ∘ x)` above `A`, for `π` reading `A`, `A` disjoint from
its conjugate and `Ψ` locally constant with compact support on `Fⁿ`. -/
def localDatum (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (h : ReadsAt O A π) (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) : W.spaceOfData s :=
  W.realIntegrated s v (W.schrodingerOp s hc
    ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (W.dataVacuum s))

variable (s : n → ℤˣ) in
/-- The defining formula of `TauCeti.WeilData.localDatum`. -/
theorem localDatum_def (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
    (h : ReadsAt O A π) (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = W.realIntegrated s v (W.schrodingerOp s hc
      ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ (W.dataVacuum s)) :=
  (rfl)

variable (s : n → ℤˣ) (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0)
  (h : ReadsAt O A π)

/-- The local datum of the Fock vector `0` is `0`. -/
@[simp]
theorem localDatum_zero_right (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ) :
    W.localDatum s hc h Ψ 0 = 0 := by
  simp [localDatum_def]

/-- The local datum is additive in the Fock vector. -/
theorem localDatum_add_right (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ (v + v') = W.localDatum s hc h Ψ v + W.localDatum s hc h Ψ v' := by
  simp [localDatum_def]

/-- The local datum is homogeneous in the Fock vector. -/
theorem localDatum_smul_right (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ) (c : ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ (c • v) = c • W.localDatum s hc h Ψ v := by
  simp [localDatum_def]

/-- The local datum of the function `0` is `0`. -/
@[simp]
theorem localDatum_zero_left (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h 0 v = 0 := by
  calc W.localDatum s hc h 0 v = W.realIntegrated s v (W.schrodingerOp s hc 0 (W.dataVacuum s)) :=
        -- The function named by `0` is, by definition, the zero of the range.
        (rfl)
    _ = 0 := by simp

/-- The local datum is additive in the function `Ψ`. -/
theorem localDatum_add_left (Ψ Ψ' : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h (Ψ + Ψ') v = W.localDatum s hc h Ψ v + W.localDatum s hc h Ψ' v := by
  rw [localDatum_def, localDatum_def, localDatum_def, ← map_add]
  -- The function named by `Ψ + Ψ'` is, by definition, the sum of the ones named by `Ψ` and
  -- `Ψ'`, and a sum `T + T'` of operators sends the vacuum to `T vac + T' vac`.
  exact congrArg (W.realIntegrated s v)
    (congrArg (fun T ↦ T (W.dataVacuum s)) ((W.schrodingerOp s hc).map_add
      ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩
      ⟨fun x ↦ Ψ'.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ'.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ'.property))⟩))

/-- The local datum is homogeneous in the function `Ψ`. -/
theorem localDatum_smul_left (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ) (c : ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h (c • Ψ) v = c • W.localDatum s hc h Ψ v := by
  rw [localDatum_def, localDatum_def, ← map_smul]
  -- The function named by `c • Ψ` is, by definition, `c` times the one named by `Ψ`, and a
  -- multiple `c • T` of an operator sends the vacuum to `c • T vac`.
  exact congrArg (W.realIntegrated s v)
    (congrArg (fun T ↦ T (W.dataVacuum s)) ((W.schrodingerOp s hc).map_smul c
      ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩))

open scoped Classical in
/-- **The local datum of the integral points.** If `Ψ` is `c` on `Oⁿ` and `0` elsewhere, the local
datum of `Ψ` and `v` is `c` times the real insertion `v ⊗ vac` of `v` into the vacuum. -/
theorem localDatum_eq_smul_realIntegrated_dataVacuum {c : ℂ}
    {Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ}
    (hΨ : ∀ x, Ψ.val x = if ∀ i, x i ∈ O then c else 0)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = c • W.realIntegrated s v (W.dataVacuum s) := by
  have h_box : (integralBox (K := E) (ι := n) A : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
      LinearMap.range (W.schrodingerCombination A) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox (K := E) (ι := n) _)
  have hx (x : n → 𝔸ᶠ[E]) : x ∈ integralBox (K := E) A ↔ ∀ i, π (x i) ∈ O := by
    simp only [mem_integralBox_iff, h.mem_iff, projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
  -- The function on finite adelic vectors is `c` times the indicator function of the box above `A`.
  have h_name : (⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc
      (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
        (LocallyConstant.mem_compactlySupported.1 Ψ.property))⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) A)) = c • ⟨_, h_box⟩ :=
    Subtype.ext (funext fun x ↦ by simp [hΨ, Set.indicator_apply, hx])
  rw [localDatum_def, h_name, map_smul, _root_.smul_apply, schrodingerOp_indicator,
    projOn_dataVacuum, map_smul]

/-- On the zero space the local datum of the Fock vector `v` and the function `Ψ` is `v 0 Ψ 0`
times the vacuum. -/
@[simp]
theorem localDatum_of_isEmpty [IsEmpty n] (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.localDatum s hc h Ψ v = (v 0 * Ψ.val 0) • W.dataVacuum s := by
  simp only [localDatum_def, schrodingerOp_of_isEmpty, realIntegrated_of_isEmpty, smul_smul,
    Subsingleton.elim (π ∘ (0 : n → 𝔸ᶠ[E])) 0]

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} (W : WeilData Φ)
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  {F : Type*} [Ring F] [TopologicalSpace F] [IsTopologicalRing F] [MeasurableSpace F]
  [BorelSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))}
  {π : 𝔸ᶠ[E] →+* F} (μ : Measure F) [μ.IsAddLeftInvariant]

open scoped Classical in
/-- **The slice of a function read through `π`, at one point.** Let `π` read `A`, and `μ` be a
left invariant measure on `F` with `μ O = 1`. Suppose that the continuous function `Ψ` on `Fⁿ`
factors in the finite frames `F_f` of `D` seen from `g` and scaled by `t`, read through `π`, at the
points with first part `π ∘ x` and last part `π ∘ y`:
`Ψ(F_f^π(π ∘ x, w, π ∘ y)) = Π_i 1_O(w_i) f_i(w_i) · c`. Then the slice of `u ↦ Ψ (π ∘ u)` at `x`
takes the value `Π_i ∫_O ψ_F(π(star x_i) w) f_i(w) dμ(w) · c` at `y`, with `ψ_F` the character of
`F` induced by `π`. -/
theorem sliceDatum_comp_apply_eq_prod_setIntegral_mul (h : ReadsAt O A π) (hμ : μ O = 1)
    {Ψ : (n → F) → ℂ} (hΨ : Continuous Ψ) (f : p → F → ℂ) (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E])
    (c : ℂ) (h_prod : ∀ w : p → F,
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x) w) (π ∘ y)) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * c) :
    D.sliceDatum g t W A (fun u ↦ Ψ (π ∘ u)) x y =
      (∏ i, ∫ w in (O : Set F), (h.addChar W.selfDualAddChar (π (star (x i)) * w) : ℂ) * f i w ∂μ) *
        c := by
  -- `μ` is σ-finite, `O` being open with finite mass.
  have := h.secondCountableTopology
  have := h.isTopologicalAddGroup
  have := h.sigmaFinite μ (by rw [hμ]; exact ENNReal.one_ne_top)
  set ψ := h.addChar W.selfDualAddChar
  set M := (D.adelicFramesAt g t).2.map π
  -- The integrand of the slice is `G ∘ (π ∘ ·)`, with `G` continuous on `F^p`.
  set G : (p → F) → ℂ := fun w ↦ (∏ i, (ψ (π (star (x i)) * w i) : ℂ)) *
    Ψ (M *ᵥ Sum.elim (Sum.elim (π ∘ x) w) (π ∘ y))
  have hψ : Continuous fun a : F ↦ (ψ a : ℂ) :=
    continuous_subtypeVal.comp (h.continuous_addChar _ W.continuous_selfDualAddChar)
  have hG : Continuous G := by
    refine (continuous_finsetProd _ fun i _ ↦
      hψ.comp (continuous_const.mul (continuous_apply i))).mul (hΨ.comp ?_)
    refine continuous_const.matrix_mulVec (continuous_pi fun j ↦ ?_)
    rcases j with (j | j) | j
    · exact continuous_const
    · exact continuous_apply j
    · exact continuous_const
  have h_integrand (b : p → 𝔸ᶠ[E]) :
      (W.selfDualAddChar (indicatorOne A * (star x ⬝ᵥ b)) : ℂ) *
        Ψ (π ∘ D.finFrameVector g t x y b) = G (π ∘ b) := by
    have h_frame : π ∘ D.finFrameVector g t x y b =
        M *ᵥ Sum.elim (Sum.elim (π ∘ x) (π ∘ b)) (π ∘ y) := by
      ext j
      rw [Function.comp_apply, finFrameVector_def, RingHom.map_mulVec, Sum.comp_elim,
        Sum.comp_elim]
    have h_char : (W.selfDualAddChar (indicatorOne A * (star x ⬝ᵥ b)) : ℂ) =
        ∏ i, (ψ (π (star (x i)) * π (b i)) : ℂ) := by
      simp only [dotProduct, Finset.mul_sum, AddChar.map_sum_eq_prod, Circle.coe_prod, ψ,
        ← map_mul, h.addChar_apply_map, Pi.star_apply]
    rw [h_frame, h_char]
    -- The two sides agree by unfolding the local definition `G`.
    rfl
  -- `G` factors over the coordinates by `h_prod`.
  have h_factor (w : p → F) : G w = (∏ i, (O : Set F).indicator
      (fun a ↦ (ψ (π (star (x i)) * a) : ℂ) * f i a) (w i)) * c := by
    simp only [G, M, h_prod, Set.indicator_apply, SetLike.mem_coe, mul_ite, mul_zero, ← mul_assoc,
      ← Finset.prod_mul_distrib]
  calc D.sliceDatum g t W A (fun u ↦ Ψ (π ∘ u)) x y
      = ∫ b in (integralBox (K := E) (ι := p) Aᶜ : Set (p → 𝔸ᶠ[E])), G (π ∘ b)
          ∂finiteVectorMeasure (𝓞 E) E p := by
        simp only [sliceDatum_apply, h_integrand]
    _ = ∫ w, G w ∂Measure.pi fun _ : p ↦ μ :=
        (h.measurePreserving_comp μ hμ).hasLaw.integral_comp hG.aestronglyMeasurable
    _ = _ := by
        simp only [h_factor, integral_mul_const, integral_fintype_prod_eq_prod,
          integral_indicator h.isOpen.measurableSet]

open scoped Classical in
/-- **The slice of a function read through `π`.** Let `π` read `A`, and `μ` be a left invariant
measure on `F` with `μ O = 1`. Suppose that the continuous function `Ψ` on `Fⁿ` factors
in the finite frames `F_f` of `D` seen from `g` and scaled by `t`, read through `π`, at the points
with first part `π ∘ x`: `Ψ(F_f^π(π ∘ x, w, y)) = Π_i 1_O(w_i) f_i(w_i) · Ψ₀(y)`. Then the slice
of `u ↦ Ψ (π ∘ u)` at `x` is `Π_i ∫_O ψ_F(π(star x_i) w) f_i(w) dμ(w)` times `y ↦ Ψ₀ (π ∘ y)`, with
`ψ_F` the character of `F` induced by `π`. -/
theorem sliceDatum_comp_eq_prod_setIntegral_smul (h : ReadsAt O A π) (hμ : μ O = 1)
    {Ψ : (n → F) → ℂ} (hΨ : Continuous Ψ) (Ψ₀ : (n₀ → F) → ℂ) (f : p → F → ℂ) (x : p → 𝔸ᶠ[E])
    (h_prod : ∀ (y : n₀ → F) (w : p → F),
      Ψ ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ x) w) y) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * Ψ₀ y) :
    D.sliceDatum g t W A (fun u ↦ Ψ (π ∘ u)) x =
      (∏ i, ∫ w in (O : Set F), (h.addChar W.selfDualAddChar (π (star (x i)) * w) : ℂ) * f i w ∂μ) •
        fun y ↦ Ψ₀ (π ∘ y) := by
  ext y
  rw [Pi.smul_apply, smul_eq_mul]
  exact sliceDatum_comp_apply_eq_prod_setIntegral_mul W μ h hμ hΨ f x y _ (h_prod (π ∘ y))

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

include h₄ h₇ in
open scoped Classical in
/-- **The slice of a local datum.** Let `T` have the mixed law of `D`, `T_0 ≠ 0`, `g` be adapted to
`t`, and `T_0(ω(g) vac) = c vac₀`. Let `π` read `A`, with `A` disjoint from its conjugate, and `μ`
be a left invariant measure on `F` with `μ O = 1`. Suppose that `Ψ` factors in the finite
frames `F_f` of `D` seen from `g` and scaled by `t`, read through `π`, at the points with first
part `π ∘ z`: `Ψ(F_f^π(π ∘ z, w, y)) = Π_i 1_O(w_i) f_i(w_i) · Ψ₀(y)`. Then
`T_{(t⁻¹)* κ(a, z)}(ω(g)(v ⊗ (Ψ ∘ π)·vac))` is
`c_z Π_i ∫_O ψ_F(π(star z_i) w) f_i(w) dμ(w)` times the local datum `v[a] ⊗ (Ψ₀ ∘ π)·vac₀`, where
`c_z = c` if `z` is integral at every place outside `A ∪ conj A` and `0` otherwise, `ψ_F` is the
character of `F` induced by `π`, and `v[a]` is the value of `v` at `a` in the real mixed model
of `g`. -/
theorem IsAdapted.apply_dataWeilRep_localDatum [DecidableEq (InfinitePlace E)]
    (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t) (hT0 : T 0 ≠ 0)
    (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)
    (hμ : μ O = 1) {c : ℂ}
    (hcD : T 0 (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) = c • W.dataVacuum s₀)
    (Ψ : LocallyConstant.compactlySupported ℂ (n → F) ℂ)
    (Ψ₀ : LocallyConstant.compactlySupported ℂ (n₀ → F) ℂ) (f : p → F → ℂ)
    (a : InfinitePlace E × p → ℂ) (z : p → 𝔸ᶠ[E])
    (h_prod : ∀ (y : n₀ → F) (w : p → F),
      Ψ.val ((D.adelicFramesAt g t).2.map π *ᵥ Sum.elim (Sum.elim (π ∘ z) w) y) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * Ψ₀.val y)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    T ((adelicInvStar t).adelicMulVec (W.coordEquiv (a, z)))
        (W.dataWeilRep s h₄ h₇ g (W.localDatum s hc h Ψ v)) =
      ((if z ∈ integralBox (K := E) (A ∪ conjPlace ⁻¹' A)ᶜ then c else 0) *
          ∏ i, ∫ w in (O : Set F),
            (h.addChar W.selfDualAddChar (π (star (z i)) * w) : ℂ) * f i w ∂μ) •
        W.localDatum s₀ hc h Ψ₀ ((hg.mixedModel W h₄ h₇ hT hT0).slice a v) := by
  set k := ∏ i, ∫ w in (O : Set F),
    (h.addChar W.selfDualAddChar (π (star (z i)) * w) : ℂ) * f i w ∂μ
  have hΨ := h.isSchwartzBruhatAbove_comp (Φ := Ψ.val) Ψ.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  -- The named vacuum lies in the finite part, so the real mixed model splits off `v[a]`.
  have h_fin := W.projReal_eq_self_of_mem_finitePart s (W.schrodingerOp_mem_finitePart hc
    ⟨fun x ↦ Ψ.val (π ∘ x), W.mem_range_schrodingerCombination hc hΨ⟩
    (W.dataVacuum_mem_finitePart s))
  -- The real coordinate of `κ(a, z)` is `a` and its finite part is that of `finVec z`.
  have h_re : W.realCoord.symm (W.coordEquiv (a, z)).1 = a := by
    rw [coordEquiv_apply, ContinuousAddEquiv.symm_apply_apply]
  have h_idx : ((0 : p → InfiniteAdeleRing E), (W.coordEquiv (a, z)).2) = W.finVec z := by
    rw [finVec_eq_coordEquiv, coordEquiv_apply, coordEquiv_apply, map_zero]
  -- The slice of the function `x ↦ Ψ (π ∘ x)` is `k` times `x ↦ Ψ₀ (π ∘ x)`.
  have h_slice : (⟨D.sliceDatum g t W A (fun x ↦ Ψ.val (π ∘ x)) z,
      W.mem_range_schrodingerCombination hc (hg.isSchwartzBruhatAbove_sliceDatum W A hc hΨ z)⟩ :
        LinearMap.range (W.schrodingerCombination (n := n₀) A)) =
      k • ⟨fun x ↦ Ψ₀.val (π ∘ x), W.mem_range_schrodingerCombination hc
        (h.isSchwartzBruhatAbove_comp Ψ₀.val.isLocallyConstant
          (LocallyConstant.mem_compactlySupported.1 Ψ₀.property))⟩ :=
    Subtype.ext (sliceDatum_comp_eq_prod_setIntegral_smul W μ h hμ Ψ.val.continuous
      (fun y ↦ Ψ₀.val y) f z h_prod)
  -- The real mixed model splits off `v[a]`; the named vacuum then has slice `k` times that of
  -- `Ψ₀`.
  rw [localDatum_def, hg.apply_dataWeilRep_realIntegrated W h₄ h₇ hT hT0, h_re, h_fin, h_idx,
    hg.apply_dataWeilRep_schrodingerOp_dataVacuum W h₄ h₇ hT hc hcD hΨ, h_slice]
  simp only [map_smul, _root_.smul_apply, smul_smul, localDatum_def]

end IsotropicSplitting

end TauCeti
