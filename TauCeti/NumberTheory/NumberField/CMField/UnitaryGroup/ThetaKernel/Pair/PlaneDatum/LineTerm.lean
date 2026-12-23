/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaussSum.Local
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.IntegralFrame
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# The term along a line on the plane datum

Let `D` split a framed hermitian space `S′` over `S` and `X` split `T′` over `T`, both along lines
and base-adapted, let `π : 𝔸_f → F` read a set `P` of finite places disjoint from its conjugate,
and let `χ` be a tame character of the units of `O`: `χ⁻¹` is inflated from a primitive character
of a finite quotient `R = O / ϖ O`. This file evaluates the term `λ₊(α)` along the line of `X`
(`TauCeti.IsotropicSplitting.lineTerm`) on the plane datum of a Fock vector `v` and an integral
`b × n` matrix `y` (`TauCeti.WeilData.planeDatum`).

The term is the zero slice of the splitting of `Hom(S, T′)` induced by `X` after the slice at
`z = κ⁻¹ k_X α_f` of the splitting of `Hom(S′, T′)` induced by `D`
(`TauCeti.IsotropicSplitting.lineTerm_realIntegrated_schrodingerOp_dataVacuum`). In the frame
variable of the first slice, written in the adapted frame of `X`, the plane row datum factors over
the coordinates (`TauCeti.IsotropicSplitting.exists_planeRowDatum_homSource_toGL_eq`): the
character pairs `k_X a` only with the coordinate of the last line, where the integral is a tame
Gauss sum `γ χ(ϖ π(ā))`
(`TauCeti.ReadsAt.exists_inv_mul_setIntegral_invExtend_mul_addChar_eq`), and the other
coordinates contribute `1`. The second slice then reads the standard row datum of `y`
(`TauCeti.IsotropicSplitting.sliceDatum_homTarget_zero_apply`).

## Main results

* `TauCeti.ReadsAt.exists_inv_mul_setIntegral_invExtend_mul_addChar_eq`: up to the value of a
  tame `χ` at a unit, the integral of `χ⁻¹(w) ψ_F(t w)` over `O` is a tame Gauss sum.
* `TauCeti.IsotropicSplitting.exists_sliceDatum_homSource_planeRowDatum_eq_setIntegral`: the
  first slice of `λ₊` on the plane row datum is an integral over `O` times the standard row datum.
* `TauCeti.IsotropicSplitting.exists_sliceDatum_homSource_planeRowDatum_eq`: for tame `χ`, that
  integral is a tame Gauss sum.
* `TauCeti.IsotropicSplitting.exists_lineTerm_planeDatum_eq`: `λ₊(α)` on the plane datum is a
  tame Gauss sum times the local datum of the real line term and the standard row datum.

## References

Ported from `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source computes both slices as one
integral over the frame of the composite splitting `New.Exchange.lineTermSplitting`; here they
are computed one after the other, the first in the adapted frame of `X` and the second by
`TauCeti.IsotropicSplitting.sliceDatum_homTarget_zero_apply`. The source states the Gauss sum
factor through `New.Exchange.tameGaussSum`; here it is any `γ` with `‖γ‖² = 1 / #R` given by
`TauCeti.exists_setIntegral_inv_mulChar_subring_mul_addChar_eq`, through
`TauCeti.ReadsAt.exists_inv_mul_setIntegral_invExtend_mul_addChar_eq`, which the dual term in
`PlaneDatum/DualLineTerm.lean` uses as well.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace ReadsAt

variable {E : Type} [Field E] [NumberField E] {F : Type*} [CommRing F] [TopologicalSpace F]
  {O : Subring F} {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}

/-- **A product of integrals over `O` with one nontrivial factor.** Let `π` read `P`, let `ψ_F`
be the character of `F` induced by a character `ψ₀` of `𝔸_f`, and let `μ` be a measure on `F`
with `μ O = 1`. For a finite family of `t_j ∈ F` and functions `f_j` on `F` with `t_j = 0` and
`f_j = 1` for `j ≠ j₀`, the product over `j` of `∫_O ψ_F(t_j w) f_j(w) dμ(w)` is
`∫_O f_{j₀}(w) ψ_F(t_{j₀} w) dμ(w)`. -/
theorem prod_setIntegral_addChar_mul_eq_of_ne (h : ReadsAt O P π) (ψ₀ : AddChar 𝔸ᶠ[E] Circle)
    [MeasurableSpace F] {μ : Measure F} (hμ : μ O = 1) {ι : Type*} [Fintype ι] (j₀ : ι)
    {t : ι → F} {f : ι → F → ℂ} (ht : ∀ j ≠ j₀, t j = 0) (hf : ∀ j ≠ j₀, f j = 1) :
    ∏ j, ∫ w in (O : Set F), (h.addChar ψ₀ (t j * w) : ℂ) * f j w ∂μ =
      ∫ w in (O : Set F), f j₀ w * (h.addChar ψ₀ (t j₀ * w) : ℂ) ∂μ := by
  rw [Fintype.prod_eq_single j₀ fun j hj ↦ by simp [ht j hj, hf j hj, measureReal_def, hμ]]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)

open scoped Classical in
/-- **The tame Gauss sum of `ψ_F`, up to a unit.** Let `π` read `P`, let `ψ₀` be a character of
`𝔸_f` for which `Ô` is self-dual, with induced character `ψ_F` of `F`, and let `μ` be a left
invariant measure on `F` with `μ O = 1`. Let `χ` be tame: `χ⁻¹` is inflated on the units of `O`
from a primitive character `η` of a finite quotient `R = O / ϖ O`. For every unit `u` of `O`
there is `γ` with `‖γ‖² = 1 / #R` such that, for every `t ∈ F`,
`χ(u)⁻¹ ∫_O χ⁻¹(w) ψ_F(t w) dμ(w)` is `γ χ(ϖ t)` when `ϖ t ∈ O`, and `0` otherwise. Here `χ⁻¹`
is extended by zero off `O`. -/
theorem exists_inv_mul_setIntegral_invExtend_mul_addChar_eq (h : ReadsAt O P π)
    {ψ₀ : AddChar 𝔸ᶠ[E] Circle}
    (hψ₀ : ∀ z, (∀ u ∈ integralAdeles (𝓞 E) E, ψ₀ (z * u) = 1) ↔ z ∈ integralAdeles (𝓞 E) E)
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1)
    (χ : MulChar O ℂ) {R : Type*} [CommRing R] [Fintype R] {ϖ : Fˣ} (hϖ : (ϖ : F) ∈ O)
    {πR : O →+* R} [IsLocalHom πR] (hπR : Function.Surjective πR)
    (hker : RingHom.ker πR = Ideal.span {⟨ϖ, hϖ⟩}) {η : MulChar R ℂ}
    (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    (hχη : ∀ x : O, IsUnit x → η (πR x) = χ⁻¹ x) (u : Oˣ) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧ ∀ t : F,
      (χ u)⁻¹ * ∫ w in (O : Set F), O.invExtend χ w * (h.addChar ψ₀ (t * w) : ℂ) ∂μ =
        if ht : (ϖ : F) * t ∈ O then γ * χ ⟨_, ht⟩ else 0 := by
  have := h.isTopologicalRing
  obtain ⟨γ₀, hγ₀, h_gauss⟩ := exists_setIntegral_inv_mulChar_subring_mul_addChar_eq (μ := μ)
    h.isOpen hμ hϖ hπR hker hη hχη (ψ := Circle.coeHom.compAddChar (h.addChar ψ₀)) fun z ↦ by
      simp only [MonoidHom.coe_compAddChar, Function.comp_apply]
      exact (forall₂_congr fun x _ ↦ Circle.coe_eq_one).trans
        (h.forall_addChar_mul_eq_one_iff ψ₀ hψ₀ z)
  -- `χ` takes values of norm one at units, being inflated from a character of a finite ring.
  have hχu : ‖(χ u)⁻¹‖ = 1 := by
    rw [← MulChar.inv_apply_eq_inv', ← hχη _ u.isUnit, ← IsUnit.unit_spec (u.isUnit.map πR),
      ← MulChar.coe_equivToUnitHom]
    exact Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity _)
  refine ⟨(χ u)⁻¹ * γ₀, by rw [norm_mul, mul_pow, hχu, one_pow, one_mul, hγ₀], fun t ↦ ?_⟩
  -- `Circle.coeHom.compAddChar ψ` is `ψ` followed by the coercion of `Circle` to `ℂ` only up to
  -- unfolding `Circle`: `Circle.coeHom_apply` does not rewrite, being typed in the unit sphere.
  rw [show (∫ w in (O : Set F), O.invExtend χ w * (h.addChar ψ₀ (t * w) : ℂ) ∂μ) = _ from
    h_gauss (O.invExtend χ) (O.invExtend_coe χ) t]
  split_ifs <;> ring

end ReadsAt

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D)
  {X : IsotropicSplitting T'.gram T.gram Unit} (hX : IsBaseAdapted T' T X) (h : ReadsAt O P π)
  (σ : b ⊕ m' ≃ n') (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
  {μ : Measure (((m' × Unit → InfiniteAdeleRing E) × (m' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × Unit)).rationalVectors.range)}
  {μ' : Measure (((Unit × n → InfiniteAdeleRing E) × (Unit × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

/-- The point `k_X a` of the first slice pairs, through `π`, with the column `j` of the frame
matrix `V ∈ GL_{m′ × 1}(O)` of the adapted frame of `X` (`TauCeti.IntegralFrame.toGL`) to `π(ā)`
if `e` sends `j` to the last line, and to `0` otherwise. -/
theorem sum_star_finiteSplitting_k_mul_toGL (e : m' × Unit ≃ Unit ⊕ (m ⊕ Unit)) (a : 𝔸ᶠ[E])
    (j : m' × Unit) :
    ∑ i, π (star (X.finiteSplitting.k i.1 () * a)) *
        (((adaptedFrame hX h).toGL (Equiv.prodPUnit m') e :
          Matrix (m' × Unit) (m' × Unit) O) i j : F) =
      if e j = .inr (.inr ()) then π (star a) else 0 := by
  set PX := adaptedFrame hX h
  have h_dual : PX.dualL * fromCols PX.K (fromCols PX.I PX.L) = fromCols 0 (fromCols 0 1) := by
    simp [mul_fromCols]
  calc ∑ i, π (star (X.finiteSplitting.k i.1 () * a)) *
        ((PX.toGL (Equiv.prodPUnit m') e : Matrix (m' × Unit) (m' × Unit) O) i j : F)
      = π (star a) * (PX.dualL * fromCols PX.K (fromCols PX.I PX.L)) () (e j) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← (Equiv.prodPUnit m').sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul', map_mul, ← adaptedFrame_dualL_apply hX h, IntegralFrame.coe_toGL_apply]
        simp only [Equiv.prodPUnit_apply]
        ring
    _ = _ := by
        rw [h_dual]
        rcases e j with _ | _ | _ <;> simp

open scoped Classical in
include hD in
/-- **The first slice of the term along a line on the plane row datum, as an integral.** Let `D`
split `S′` over `S` and `X` split `T′` over `T` along lines, both base-adapted, and let `μ` be a
left invariant measure on `F` with `μ O = 1`. There is a unit `u` of `O` such that, for every
integral `b × n` matrix `y`, every finite adele `a` and every `y′` read through `π` as `K r + I Y`
in the adapted frame `(K | I | L)` of `X`, the slice at `k_X a` of the splitting of `Hom(S′, T′)`
induced by `D` sends the plane row datum of `y` (read through `π`) at `y′` to
`χ(u)⁻¹ χ⁻¹(π a) ∫_O χ⁻¹(w) ψ_F(π(ā) w) dμ(w)` times the standard row datum of `y` at `Y` (both
read in coordinates `σ_X : b ⊕ m ≃ n` of `S`) when `r` is integral, and to `0` otherwise. Here
`χ⁻¹` is extended by zero off `O` and `ψ_F` is the character of `F` induced by `π`. -/
theorem exists_sliceDatum_homSource_planeRowDatum_eq_setIntegral [MeasurableSpace F]
    [BorelSpace F] (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1) (σX : b ⊕ m ≃ n) :
    ∃ u : Oˣ, ∀ (y : Matrix b n O) (a : 𝔸ᶠ[E]) (r : n → F) (Y : Matrix m n F)
      (y' : m' × n → 𝔸ᶠ[E]),
      π ∘ y' = (fun q ↦ ((adaptedFrame hX h).K * of (fun _ j ↦ r j) +
        (adaptedFrame hX h).I * Y : Matrix m' n F) q.1 q.2) →
      (D.homSource T').sliceDatum 1 (T'.homScaling Unit) W P
          (fun u ↦ (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (π ∘ u))
          (fun q ↦ X.finiteSplitting.k q.1 () * a) y' =
        (χ u)⁻¹ * ((if ∀ j, r j ∈ O then 1 else 0) * O.invExtend χ (π a) *
          O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) *
          ∫ w in (O : Set F), O.invExtend χ w *
            (h.addChar W.selfDualAddChar (π (star a) * w) : ℂ) ∂μ := by
  have := h.isTopologicalRing
  have := h.secondCountableTopology
  set PX := adaptedFrame hX h
  -- Coordinates of the frame variable in the frame of `X`.
  have h_card : Fintype.card (m' × Unit) = Fintype.card (Unit ⊕ (m ⊕ Unit)) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, mul_one, X.card_eq]
    omega
  set e := Fintype.equivOfCardEq h_card
  obtain ⟨u, hu⟩ := exists_planeRowDatum_homSource_toGL_eq hD h σ χ hχ T' PX σX e
  refine ⟨u, fun y a r Y y' hy' ↦ ?_⟩
  set f : m' × Unit → F → ℂ := fun i w ↦ if e i = .inr (.inr ()) then O.invExtend χ w else 1
  set c := (χ u)⁻¹ * ((if ∀ j, r j ∈ O then 1 else 0) * O.invExtend χ (π a) *
    O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)))
  have h_x : π ∘ (fun q : m' × Unit ↦ X.finiteSplitting.k q.1 () * a) =
      fun q ↦ PX.K q.1 () * π a := by
    ext q
    simp [PX, adaptedFrame_K]
  have h_prod (w : m' × Unit → F) :
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
        (((D.homSource T').adelicFramesAt 1 (T'.homScaling Unit)).2.map π *ᵥ
          Sum.elim (Sum.elim (π ∘ fun q ↦ X.finiteSplitting.k q.1 () * a)
            ((PX.toGL (Equiv.prodPUnit m') e : Matrix (m' × Unit) (m' × Unit) O).map
              O.subtype *ᵥ w)) (π ∘ y')) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * c := by
    rw [h_x, hy', hu]
  rw [sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec W μ h hμ
    (planeRowDatum hD h σ y χ hχ).val.continuous.measurable _ f _ y' c h_prod]
  -- The character pairs `k_X a` with the frame variable only along the last line.
  have hj (j : m' × Unit) : e j = .inr (.inr ()) ↔ j = e.symm (.inr (.inr ())) :=
    e.eq_symm_apply.symm
  rw [h.prod_setIntegral_addChar_mul_eq_of_ne W.selfDualAddChar hμ (e.symm (.inr (.inr ())))
    (fun j hj' ↦ by rw [sum_star_finiteSplitting_k_mul_toGL hX h e a j]; simp [hj, hj'])
    (fun j hj' ↦ funext fun w ↦ by simp [f, hj, hj']), sum_star_finiteSplitting_k_mul_toGL]
  simp only [f, c, Equiv.apply_symm_apply, ↓reduceIte, ReadsAt.addChar_apply]
  ring

open scoped Classical in
include hD hX in
/-- **The first slice of the term along a line on the plane row datum.** Let `D` split `S′` over
`S` and `X` split `T′` over `T` along lines, both base-adapted, and let `χ` be tame: `χ⁻¹` is
inflated on the units of `O` from a primitive character `η` of a finite quotient `R = O / ϖ O`.
There is `γ` with `‖γ‖² = 1 / #R`, independent of `y`, such that, for every integral `b × n`
matrix `y`, every finite adele `a` and every `y′` read through `π` as `K r + I Y` in the adapted
frame `(K | I | L)` of `X`, the slice at `k_X a` of the splitting of `Hom(S′, T′)` induced by `D`
sends the plane row datum of `y` (read through `π`) to `χ⁻¹(π a) γ χ(ϖ π(ā))` times the
standard row datum of `y` at `Y` (both read in coordinates `σ_X : b ⊕ m ≃ n` of `S`) at `y′`
when `r` is integral and `ϖ π(ā) ∈ O`, and to `0` otherwise. Here `χ⁻¹` is extended by zero off
`O`. -/
theorem exists_sliceDatum_homSource_planeRowDatum_eq {R : Type*} [CommRing R] [Fintype R]
    {ϖ : Fˣ} (hϖ : (ϖ : F) ∈ O) {πR : O →+* R} [IsLocalHom πR]
    (hπR : Function.Surjective πR) (hker : RingHom.ker πR = Ideal.span {⟨ϖ, hϖ⟩})
    {η : MulChar R ℂ} (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    (hχη : ∀ x : O, IsUnit x → η (πR x) = χ⁻¹ x) (σX : b ⊕ m ≃ n) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧ ∀ (y : Matrix b n O) (a : 𝔸ᶠ[E]) (r : n → F)
      (Y : Matrix m n F) (y' : m' × n → 𝔸ᶠ[E]),
      π ∘ y' = (fun q ↦ ((adaptedFrame hX h).K * of (fun _ j ↦ r j) +
        (adaptedFrame hX h).I * Y : Matrix m' n F) q.1 q.2) →
      (D.homSource T').sliceDatum 1 (T'.homScaling Unit) W P
          (fun u ↦ (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (π ∘ u))
          (fun q ↦ X.finiteSplitting.k q.1 () * a) y' =
        (if ∀ j, r j ∈ O then 1 else 0) * O.invExtend χ (π a) *
          (if hu : (ϖ : F) * π (star a) ∈ O then γ * χ ⟨_, hu⟩ else 0) *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)) := by
  have := h.isTopologicalRing
  borelize F
  -- Integrate against an additive Haar measure giving `O` mass one.
  obtain ⟨μ, _, hμ⟩ := h.exists_isAddHaarMeasure_eq_one
  obtain ⟨u, hu⟩ :=
    exists_sliceDatum_homSource_planeRowDatum_eq_setIntegral hD hX h σ χ hχ W μ hμ σX
  -- The integral is a tame Gauss sum on the coordinate of the last line.
  obtain ⟨γ, hγ, h_gauss⟩ := h.exists_inv_mul_setIntegral_invExtend_mul_addChar_eq
    W.forall_selfDualAddChar_mul_eq_one_iff μ hμ χ hϖ hπR hker hη hχη u
  refine ⟨γ, hγ, fun y a r Y y' hy' ↦ ?_⟩
  rw [hu y a r Y y' hy']
  linear_combination ((if ∀ j, r j ∈ O then 1 else 0) * O.invExtend χ (π a) *
    O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) *
      h_gauss (π (star a))

open scoped Classical in
include hD hX in
/-- **The term along a line on the plane datum.** Let `D` split `S′` over `S` and `X` split `T′`
over `T` along lines, both base-adapted, and let the slices of the splittings of `Hom(S′, T′)` and
`Hom(S, T′)` induced by `D` and `X` have the mixed law, be nonzero at `0`, and send the vacuum to
`c₁ vac` and `c₂ vac` at `0`. Let `π` read a set `P` of finite places disjoint from its conjugate,
and let `χ` be tame: `χ⁻¹` is inflated on the units of `O` from a primitive character of a finite
quotient `R = O / ϖ O`. There is `γ` with `‖γ‖² = 1 / #R`, independent of `y`, such that for
every integral `b × n` matrix `y`, `λ₊(α)` sends the plane datum of `v` and `y` to
`c_z c₂ χ⁻¹(π a) γ χ(ϖ π(ā))` times the local datum of `λ^ℝ₊(α_∞) v` and the standard row datum
of `y` (read in coordinates `σ_X : b ⊕ m ≃ n` of `S`) when `ϖ π(ā) ∈ O`, and to `0` otherwise.
Here `a = κ⁻¹ α_f` with `κ` the scaling idele of `W`, `χ⁻¹` is extended by zero
off `O`, and `c_z = c₁` if `z = κ⁻¹ k_X α_f` is integral at every place outside `P ∪ conj P` and
`0` otherwise. -/
theorem exists_lineTerm_planeDatum_eq [DecidableEq (InfinitePlace E)] {R : Type*} [CommRing R]
    [Fintype R] {ϖ : Fˣ} (hϖ : (ϖ : F) ∈ O) {πR : O →+* R}
    [IsLocalHom πR] (hπR : Function.Surjective πR)
    (hker : RingHom.ker πR = Ideal.span {⟨ϖ, hϖ⟩}) {η : MulChar R ℂ}
    (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    (hχη : ∀ x : O, IsUnit x → η (πR x) = χ⁻¹ x) (σX : b ⊕ m ≃ n)
    (hT₁ : (D.homSource T').IsMixedLaw W ((D.homSource T').slice W μ θ θ₁))
    (hT₁0 : (D.homSource T').slice W μ θ θ₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W ((X.homTarget S).slice W μ' θ₁ θ₀))
    (hT₂0 : (X.homTarget S).slice W μ' θ₁ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (D.homSource T').slice W μ θ θ₁ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (X.homTarget S).slice W μ' θ₁ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧
      ∀ (y : Matrix b n O) (α : Matrix Unit Unit (InfiniteAdeleRing E) ×
        Matrix Unit Unit 𝔸ᶠ[E])
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.lineTerm X W μ μ' θ θ₁ θ₀ α (W.planeDatum hD hc h σ y χ hχ v) =
          ((if W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ ∈
              integralBox (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)ᶜ
            then c₁ * c₂ else 0) *
            (O.invExtend χ (π (↑W.α⁻¹ * α.2 () ())) *
              if hu : (ϖ : F) * π (star (↑W.α⁻¹ * α.2 () ())) ∈ O then γ * χ ⟨_, hu⟩
              else 0)) •
            W.localDatum _ hc h (h.standardRowSchwartzBruhat χ hχ σX y)
              (D.realLineTerm X W h₄ h₇ hD hX hT₁ hT₁0 hT₂ hT₂0 α.1 v) := by
  obtain ⟨γ, hγ, h_inner⟩ :=
    exists_sliceDatum_homSource_planeRowDatum_eq hD hX h σ χ hχ W hϖ hπR hker hη hχη σX
  refine ⟨γ, hγ, fun y α v ↦ ?_⟩
  have := h.isTopologicalRing
  set Ψ := planeRowDatum hD h σ y χ hχ
  set Ψ₀ := h.standardRowSchwartzBruhat χ hχ σX y
  set a : 𝔸ᶠ[E] := ↑W.α⁻¹ * α.2 () ()
  set C := O.invExtend χ (π a) *
    if hu : (ϖ : F) * π (star a) ∈ O then γ * χ ⟨_, hu⟩ else 0
  have hΨ := h.isSchwartzBruhatAbove_comp (Φ := Ψ.val) Ψ.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  have hΨ₀ := h.isSchwartzBruhatAbove_comp (Φ := Ψ₀.val) Ψ₀.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ₀.property)
  -- The slice index of the first slice is `k_X a`.
  have h_z : W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ = fun q ↦ X.finiteSplitting.k q.1 () * a := by
    ext ⟨i, ⟨⟩⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    simp only [vec, transpose_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, a]
    exact mul_left_comm _ _ _
  -- The two slices send the plane row datum to `C` times the standard row datum.
  have h_slice : (⟨(X.homTarget S).sliceDatum 1 (S.homTargetScaling Unit) W P
      ((D.homSource T').sliceDatum 1 (T'.homScaling Unit) W P (fun x ↦ Ψ.val (π ∘ x))
        (W.α⁻¹ • vec (X.finiteSplitting.k * α.2)ᵀ)) 0,
      W.mem_range_schrodingerCombination hc
        ((isAdapted_homTarget X S hX).isSchwartzBruhatAbove_sliceDatum W P hc
          ((isAdapted_homSource D T' hD).isSchwartzBruhatAbove_sliceDatum W P hc hΨ _) 0)⟩ :
        LinearMap.range (W.schrodingerCombination (n := m × n) P)) =
      C • ⟨fun x ↦ Ψ₀.val (π ∘ x), W.mem_range_schrodingerCombination hc hΨ₀⟩ := by
    refine Subtype.ext (funext fun y₀ ↦ ?_)
    dsimp only
    rw [h_z, sliceDatum_homTarget_zero_apply hX h W _ (fun Y ↦ C * O.standardRowDatum χ
      (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) ?_ y₀]
    · simp [Ψ₀, submatrix]
    · intro r Y y' hy'
      have h_r : (of fun (c : Unit) j ↦ r (c, j) : Matrix Unit n F) = of fun _ j ↦ r ((), j) := by
        ext c j
        -- `c = ()` by eta for `Unit`.
        rfl
      rw [h_inner y a (fun j ↦ r ((), j)) Y y' (by rw [hy', h_r])]
      simp only [C, Prod.forall, Unique.forall_iff]
      split_ifs <;> ring
  rw [planeDatum_def, localDatum_def, D.lineTerm_realIntegrated_schrodingerOp_dataVacuum X W h₄ h₇
    hD hX hT₁ hT₁0 hT₂ hT₂0 hc₁ hc₂ hc hΨ α v, h_slice]
  simp only [map_smul, _root_.smul_apply, smul_smul, localDatum_def]

end IsotropicSplitting

end TauCeti
