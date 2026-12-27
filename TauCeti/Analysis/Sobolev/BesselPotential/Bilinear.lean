/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.KatoPonce
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Sobolev.BesselPotential.TameProduct

/-!
# Products and commutators of matrix fields on `H^s(ℝⁿ)`

Let `B : F →L[ℂ] G →L[ℂ] H` be a continuous bilinear map whose first argument ranges over a
finite-dimensional complex normed space `F`, with `G` a complex Banach space and `H` a complex
Hilbert space. The main instance is a matrix field acting on a vector
field: for finite-dimensional complex inner product spaces `V` and `W`, the identity map of
`F = V →L[ℂ] W`, read as a bilinear map `F →L[ℂ] V →L[ℂ] W`, sends `(A, w)` to `A w`. This file
proves the product and commutator estimates on the Bessel-potential spaces `H^s = H^{s,2}` for
such products `B (A x) (w x)`, in the form in which the energy estimates for quasilinear symmetric
hyperbolic systems use them: the coefficient matrix is a constant `Ā` plus a field `Ã` in `H^s`.

* **The tame product estimate, `s > 0`.** If `u ∈ H^s(E, F)` and `v ∈ H^s(E, G)` are bounded, then
  `B (u x) (v x)` lies in `H^s(E, H)` (`TemperedDistribution.MemSobolev.bilin_of_ae_eq`), and

  `‖B (u, v)‖_{H^s} ≤ C ‖B‖ (‖u‖_∞ ‖v‖_{H^s} + ‖u‖_{H^s} ‖v‖_∞)`

  (`TemperedDistribution.exists_norm_toBesselPotentialSpace_bilin_of_ae_eq_le`). For a coefficient
  `Ā + u` with a constant `Ā ∈ F`, the constant costs exactly `‖B Ā‖ ‖v‖_{H^s}`
  (`TemperedDistribution.exists_norm_toBesselPotentialSpace_const_add_bilin_of_ae_eq_le`).
* **The Kato–Ponce commutator estimate, `s > 0`.** For a bounded `K`-Lipschitz field `f` with
  values in `F` and a bounded field `g` with values in `G`,

  `‖J^s B (f, g) - B (f, J^s g)‖₂ ≤ C ‖B‖ (K ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`

  (`TemperedDistribution.exists_besselPotential_bilin_eq_and_norm_sub_bilin_le`). A constant
  added to `f` commutes with `J^s` and does not enter the bound
  (`TemperedDistribution.exists_besselPotential_const_add_bilin_eq_and_norm_sub_bilin_le`). With
  `g = ∂ⱼ w` this is the commutator `[J^s, A] ∂ⱼ w` of the energy estimates, for `w ∈ H^{s+1}`
  with `∂ⱼ w` bounded, and `‖J^{s-1} ∂ⱼ w‖₂ ≤ 2π ‖w‖_{H^s}`.

For `s > n / 2` no boundedness hypothesis is needed in the product estimate: the product is then
the bounded bilinear map `BesselPotentialSpace.complexBilinOfFinrankLtL` at exponent `p = 2`, so
`‖B (u, v)‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}`.

The constants depend only on `E`, `F`, `H` and `s`, not on `B`. Products are stated for
an `L²` (or `L^∞`) function `w` that agrees almost everywhere with the pointwise product, as in
`w =ᵐ[volume] fun x ↦ B (u x) (v x)`, so that any representative of the product can be used.

## The argument

Expand the first factor in a basis `(bᵢ)` of `F`, with coordinate functionals `(cᵢ)`:

`B (u x) (v x) = ∑ᵢ cᵢ (u x) • B (bᵢ) (v x)`.

Each summand is the product of the scalar field `cᵢ ∘ u` with the field `B (bᵢ) ∘ v`, and applying
the fixed operators `cᵢ` and `B (bᵢ)` to the values preserves `H^s` and `L^∞` with norm at most
`‖cᵢ‖` and `‖B‖ ‖bᵢ‖`, and commutes with `J^s`. So the scalar tame product estimate
`TemperedDistribution.exists_norm_toBesselPotentialSpace_smul_le` and the scalar Kato–Ponce
estimate `TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le` apply to each
summand, and the bounds add up.

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
  Applied Mathematical Sciences 53, Springer, 1984, Section 2.1.
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Section 3.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ}

namespace TemperedDistribution

omit [CompleteSpace F] in
/-- Expansion of a linear map in a basis of its domain. -/
private theorem sum_coord_smul_apply {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Fintype ι] (b : Basis ι ℂ F) (T : F →L[ℂ] X) (y : F) :
    ∑ i, (b.coord i).toContinuousLinearMap y • T (b i) = T y := by
  conv_rhs => rw [← b.sum_repr y]
  simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, map_sum, map_smul]

omit [CompleteSpace F] [CompleteSpace G] in
/-- Expansion of a bilinear map in a basis of its first argument. -/
private theorem sum_coord_smul_apply_apply {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Fintype ι] (b : Basis ι ℂ F) (B : F →L[ℂ] G →L[ℂ] X) (y : F) (z : G) :
    ∑ i, (b.coord i).toContinuousLinearMap y • B (b i) z = B y z := by
  conv_rhs => rw [← sum_coord_smul_apply b B y]
  simp only [_root_.sum_apply, _root_.smul_apply]

omit [CompleteSpace F] [CompleteSpace G] in
/-- An `L^r` function almost everywhere equal to `x ↦ B (f x) (g x)` is the sum, over a basis `b`
of `F`, of the products of the coordinates `bᵢ^* ∘ f` with the fields `B (b i) ∘ g`. -/
private theorem eq_sum_coord_compLp_smul_compLp {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Fintype ι] (b : Basis ι ℂ F) (B : F →L[ℂ] G →L[ℂ] X) {p q r : ℝ≥0∞}
    [p.HolderTriple q r] {f : Lp F p (volume : Measure E)} {g : Lp G q (volume : Measure E)}
    {w : Lp X r (volume : Measure E)} (hw : w =ᵐ[volume] fun x ↦ B (f x) (g x)) :
    w = ∑ i, ((b.coord i).toContinuousLinearMap.compLp f • (B (b i)).compLp g :
      Lp X r (volume : Measure E)) := by
  have hae : ∀ᵐ x ∂(volume : Measure E), ∀ i,
      ((b.coord i).toContinuousLinearMap.compLp f • (B (b i)).compLp g :
        Lp X r (volume : Measure E)) x =
        (b.coord i).toContinuousLinearMap (f x) • B (b i) (g x) := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    filter_upwards [Lp.coeFn_lpSMul (r := r) ((b.coord i).toContinuousLinearMap.compLp f)
      ((B (b i)).compLp g), (b.coord i).toContinuousLinearMap.coeFn_compLp f,
      (B (b i)).coeFn_compLp g] with x h₁ h₂ h₃
    rw [h₁, Pi.smul_apply', h₂, h₃]
  refine Lp.ext ?_
  filter_upwards [hw, Lp.coeFn_fun_finsetSum Finset.univ
    (fun i ↦ ((b.coord i).toContinuousLinearMap.compLp f • (B (b i)).compLp g :
      Lp X r (volume : Measure E))), hae] with x h₁ h₂ h₃
  rw [h₁, h₂]
  simp only [h₃]
  exact (sum_coord_smul_apply_apply b B (f x) (g x)).symm

section Tame

/-- The tame product estimate for a bilinear map, with the product realized as an element of
`H^s(E, H)`. -/
private theorem exists_besselPotentialSpace_toDistr_eq_bilin_and_norm_le (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : F →L[ℂ] G →L[ℂ] H) {u : Lp F 2 (volume : Measure E)}
      {v : Lp G 2 (volume : Measure E)} {w : Lp H 2 (volume : Measure E)}
      (hu : MemSobolev s 2 (u : 𝓢'(E, F))) (hv : MemSobolev s 2 (v : 𝓢'(E, G)))
      {f : Lp F ∞ (volume : Measure E)} {g : Lp G ∞ (volume : Measure E)},
      u =ᵐ[volume] f → v =ᵐ[volume] g → (w =ᵐ[volume] fun x ↦ B (u x) (v x)) →
      ∃ z : H^{s, 2}(E, H), z.toDistr = (w : 𝓢'(E, H)) ∧
        ‖z‖ ≤ C * ‖B‖ *
          (‖f‖ * ‖hv.toBesselPotentialSpace‖ + ‖hu.toBesselPotentialSpace‖ * ‖g‖) := by
  let b := Module.finBasis ℂ F
  let c : Fin (finrank ℂ F) → F →L[ℂ] ℂ := fun i ↦ (b.coord i).toContinuousLinearMap
  obtain ⟨C, hC, hCw⟩ := exists_norm_toBesselPotentialSpace_smul_le (E := E) (H := H) hs
  refine ⟨C * ∑ i, ‖c i‖ * ‖b i‖, by positivity, fun B u v w hu hv f g hf hg hw ↦ ?_⟩
  -- The summands `cᵢ (u x) • B (bᵢ) (v x)` of the expansion of `B (u x) (v x)` in the basis `b`.
  have hu' i := hu.compLp (c i)
  have hv' i := hv.compLp (B (b i))
  have hf' i : ((c i).compLp u : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      ((c i).compLp f : Lp ℂ ∞ (volume : Measure E)) := by
    filter_upwards [(c i).coeFn_compLp u, (c i).coeFn_compLp f, hf] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hg' i : ((B (b i)).compLp v : Lp H 2 (volume : Measure E)) =ᵐ[volume]
      ((B (b i)).compLp g : Lp H ∞ (volume : Measure E)) := by
    filter_upwards [(B (b i)).coeFn_compLp v, (B (b i)).coeFn_compLp g, hg] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  refine ⟨∑ i, ((hu' i).smul_of_ae_eq hs (hv' i) (hf' i) (hg' i)).toBesselPotentialSpace, ?_, ?_⟩
  · have hw' : w =ᵐ[volume] fun x ↦ B (u x) (g x) := by
      filter_upwards [hw, hg] with x h₁ h₂
      rw [h₁, h₂]
    rw [BesselPotentialSpace.toDistr_sum, eq_sum_coord_compLp_smul_compLp b B hw',
      Lp.toTemperedDistribution_sum]
    simp only [MemSobolev.toBesselPotentialSpace_toDistr]
    -- The two sums agree after unfolding the local abbreviation `c` of the coordinates.
    rfl
  · set X := ‖f‖ * ‖hv.toBesselPotentialSpace‖ + ‖hu.toBesselPotentialSpace‖ * ‖g‖
    calc _ ≤ ∑ i, ‖((hu' i).smul_of_ae_eq hs (hv' i) (hf' i) (hg' i)).toBesselPotentialSpace‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, C * (‖c i‖ * ‖b i‖ * ‖B‖ * X) := by
          gcongr with i
          refine (hCw (hu' i) (hv' i) (hf' i) (hg' i)).trans ?_
          have hBi : ‖B (b i)‖ ≤ ‖B‖ * ‖b i‖ := B.le_opNorm _
          have h₁ := (c i).norm_compLp_le f
          have h₂ := (hv.norm_toBesselPotentialSpace_compLp_le (B (b i))).trans
            (mul_le_mul_of_nonneg_right hBi (norm_nonneg _))
          have h₃ := hu.norm_toBesselPotentialSpace_compLp_le (c i)
          have h₄ := ((B (b i)).norm_compLp_le g).trans
            (mul_le_mul_of_nonneg_right hBi (norm_nonneg _))
          calc C * (‖(c i).compLp f‖ * ‖(hv' i).toBesselPotentialSpace‖ +
                ‖(hu' i).toBesselPotentialSpace‖ * ‖(B (b i)).compLp g‖) ≤
              C * (‖c i‖ * ‖f‖ * (‖B‖ * ‖b i‖ * ‖hv.toBesselPotentialSpace‖) +
                ‖c i‖ * ‖hu.toBesselPotentialSpace‖ * (‖B‖ * ‖b i‖ * ‖g‖)) := by
                gcongr
            _ = C * (‖c i‖ * ‖b i‖ * ‖B‖ * X) := by ring
      _ = C * (∑ i, ‖c i‖ * ‖b i‖) * ‖B‖ * X := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
          ring

/-- **Bilinear products of bounded `H^s` functions, `s > 0`, are in `H^s`.** Let
`B : F →L[ℂ] G →L[ℂ] H` be a continuous bilinear map with `F` finite-dimensional and `H` a complex
Hilbert space. If `u ∈ H^s(E, F)` and `v ∈ H^s(E, G)` are `L²` functions that are almost everywhere
equal to `L^∞` functions `f` and `g`, then every `L²` function `w` that is almost everywhere equal
to `x ↦ B (u x) (v x)` lies in `H^s(E, H)`. -/
theorem MemSobolev.bilin_of_ae_eq (hs : 0 < s) (B : F →L[ℂ] G →L[ℂ] H)
    {u : Lp F 2 (volume : Measure E)} {v : Lp G 2 (volume : Measure E)}
    {w : Lp H 2 (volume : Measure E)} (hu : MemSobolev s 2 (u : 𝓢'(E, F)))
    (hv : MemSobolev s 2 (v : 𝓢'(E, G))) {f : Lp F ∞ (volume : Measure E)}
    {g : Lp G ∞ (volume : Measure E)} (hf : u =ᵐ[volume] f) (hg : v =ᵐ[volume] g)
    (hw : w =ᵐ[volume] fun x ↦ B (u x) (v x)) : MemSobolev s 2 (w : 𝓢'(E, H)) := by
  obtain ⟨z, hz, -⟩ :=
    (exists_besselPotentialSpace_toDistr_eq_bilin_and_norm_le (E := E) (H := H) hs).choose_spec.2
      B hu hv hf hg hw
  exact hz ▸ z.memSobolev_toDistr

/-- **The tame product estimate for bilinear maps, `s > 0`.** There is a constant `C`, depending
only on `E`, `F`, `H` and `s`, with the following property. Let `B : F →L[ℂ] G →L[ℂ] H` be a
continuous bilinear map, let `u ∈ H^s(E, F)` and `v ∈ H^s(E, G)` be `L²` functions that are almost
everywhere equal to `L^∞` functions `f` and `g`, and let `w` be an `L²` function almost everywhere
equal to `x ↦ B (u x) (v x)`. Then

`‖w‖_{H^s} ≤ C ‖B‖ (‖f‖_∞ ‖v‖_{H^s} + ‖u‖_{H^s} ‖g‖_∞)`.

For a matrix field `u` acting on a vector field `v`, `B` is the identity of `F = V →L[ℂ] W`. -/
theorem exists_norm_toBesselPotentialSpace_bilin_of_ae_eq_le (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : F →L[ℂ] G →L[ℂ] H) {u : Lp F 2 (volume : Measure E)}
      {v : Lp G 2 (volume : Measure E)} {w : Lp H 2 (volume : Measure E)}
      (hu : MemSobolev s 2 (u : 𝓢'(E, F))) (hv : MemSobolev s 2 (v : 𝓢'(E, G)))
      {f : Lp F ∞ (volume : Measure E)} {g : Lp G ∞ (volume : Measure E)}
      (hf : u =ᵐ[volume] f) (hg : v =ᵐ[volume] g) (hw : w =ᵐ[volume] fun x ↦ B (u x) (v x)),
      ‖(hu.bilin_of_ae_eq hs B hv hf hg hw).toBesselPotentialSpace‖ ≤
        C * ‖B‖ * (‖f‖ * ‖hv.toBesselPotentialSpace‖ + ‖hu.toBesselPotentialSpace‖ * ‖g‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_besselPotentialSpace_toDistr_eq_bilin_and_norm_le (E := E) (F := F) (G := G) (H := H) hs
  refine ⟨C, hC, fun B u v w hu hv f g hf hg hw ↦ ?_⟩
  obtain ⟨z, hz, hzn⟩ := h B hu hv hf hg hw
  rwa [(hu.bilin_of_ae_eq hs B hv hf hg hw).toBesselPotentialSpace_eq_of_toDistr_eq hz.symm]

/-- **The tame product estimate for a constant plus a bounded `H^s` coefficient, `s > 0`.** There
is a constant `C`, depending only on `E`, `F`, `H` and `s`, with the following property. Let
`B : F →L[ℂ] G →L[ℂ] H` be a continuous bilinear map and `a₀ ∈ F` a constant, let `u ∈ H^s(E, F)`
and `v ∈ H^s(E, G)` be `L²` functions that are almost everywhere equal to `L^∞` functions `f` and
`g`, and let `w` be an `L²` function almost everywhere equal to `x ↦ B (a₀ + u x) (v x)`. Then `w`
lies in `H^s(E, H)`, and

`‖w‖_{H^s} ≤ ‖B a₀‖ ‖v‖_{H^s} + C ‖B‖ (‖f‖_∞ ‖v‖_{H^s} + ‖u‖_{H^s} ‖g‖_∞)`.

For a matrix field `A = Ā + Ã`, this is `‖A v‖_{H^s} ≤ ‖Ā‖ ‖v‖_{H^s} + C (‖Ã‖_∞ ‖v‖_{H^s} +
‖Ã‖_{H^s} ‖v‖_∞)`. -/
theorem exists_norm_toBesselPotentialSpace_const_add_bilin_of_ae_eq_le (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : F →L[ℂ] G →L[ℂ] H) (a₀ : F) {u : Lp F 2 (volume : Measure E)}
      {v : Lp G 2 (volume : Measure E)} {w : Lp H 2 (volume : Measure E)}
      (hu : MemSobolev s 2 (u : 𝓢'(E, F))) (hv : MemSobolev s 2 (v : 𝓢'(E, G)))
      {f : Lp F ∞ (volume : Measure E)} {g : Lp G ∞ (volume : Measure E)},
      u =ᵐ[volume] f → v =ᵐ[volume] g → (w =ᵐ[volume] fun x ↦ B (a₀ + u x) (v x)) →
      ∃ hw' : MemSobolev s 2 (w : 𝓢'(E, H)), ‖hw'.toBesselPotentialSpace‖ ≤
        ‖B a₀‖ * ‖hv.toBesselPotentialSpace‖ +
          C * ‖B‖ * (‖f‖ * ‖hv.toBesselPotentialSpace‖ + ‖hu.toBesselPotentialSpace‖ * ‖g‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_toBesselPotentialSpace_bilin_of_ae_eq_le (E := E) (F := F) (G := G) (H := H) hs
  refine ⟨C, hC, fun B a₀ u v w hu hv f g hf hg hw ↦ ?_⟩
  -- Split off the constant part `B a₀ ∘ v` of the product.
  have hw₁ : (w - (B a₀).compLp v : Lp H 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ B (u x) (v x) := by
    filter_upwards [Lp.coeFn_sub w ((B a₀).compLp v), (B a₀).coeFn_compLp v, hw] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, map_add, _root_.add_apply, add_sub_cancel_left]
  have h₁ := hu.bilin_of_ae_eq hs B hv hf hg hw₁
  have h₀ := hv.compLp (B a₀)
  have hsplit : (w : 𝓢'(E, H)) = ((B a₀).compLp v : Lp H 2 (volume : Measure E)) +
      ((w - (B a₀).compLp v : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) := by
    rw [Lp.toTemperedDistribution_sub, add_sub_cancel]
  have hmem := h₀.add h₁
  rw [← hsplit] at hmem
  refine ⟨hmem, ?_⟩
  have heq : hmem.toBesselPotentialSpace =
      h₀.toBesselPotentialSpace + h₁.toBesselPotentialSpace :=
    hmem.toBesselPotentialSpace_eq_of_toDistr_eq (by
      rw [BesselPotentialSpace.toDistr_add, MemSobolev.toBesselPotentialSpace_toDistr,
        MemSobolev.toBesselPotentialSpace_toDistr, ← hsplit])
  rw [heq]
  exact (norm_add_le _ _).trans
    (add_le_add (hv.norm_toBesselPotentialSpace_compLp_le (B a₀)) (h B hu hv hf hg hw₁))

end Tame

section KatoPonce

/-- **The Kato–Ponce commutator estimate for bilinear maps.** Let `s > 0`. There is `C ≥ 0`,
depending only on `E`, `F`, `H` and `s`, with the following property. Let
`B : F →L[ℂ] G →L[ℂ] H` be a continuous bilinear map, with `F` finite-dimensional and `H` a complex
Hilbert space. Let `f` and `g` be bounded functions on `E` with values in `F` and `G`, whose Bessel
potentials `J^s f = fs`, `J^s g = gs` and `J^{s-1} g = gs'` are `L²` functions, and let `f` be
`K`-Lipschitz. Let `p` be a bounded function almost everywhere equal to `x ↦ B (f x) (g x)` and
`q` an `L²` function almost everywhere equal to `x ↦ B (f x) (gs x)`. Then `J^s p` is an `L²`
function, and

`‖J^s p - q‖₂ ≤ C ‖B‖ (K ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`.

So `J^s B (f, g) - B (f, J^s g)`, the commutator of `J^s` with multiplication by the matrix field
`f` when `B` is matrix application, costs no derivative of `g` beyond `s - 1`. -/
theorem exists_besselPotential_bilin_eq_and_norm_sub_bilin_le (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : F →L[ℂ] G →L[ℂ] H) {f : Lp F ∞ (volume : Measure E)}
      {g : Lp G ∞ (volume : Measure E)} {a : E → F} {K : ℝ≥0}
      {fs : Lp F 2 (volume : Measure E)} {gs gs' : Lp G 2 (volume : Measure E)}
      {p : Lp H ∞ (volume : Measure E)} {q : Lp H 2 (volume : Measure E)},
      LipschitzWith K a → f =ᵐ[volume] a → besselPotential E F s (f : 𝓢'(E, F)) = fs →
      besselPotential E G s (g : 𝓢'(E, G)) = gs →
      besselPotential E G (s - 1) (g : 𝓢'(E, G)) = gs' →
      (p =ᵐ[volume] fun x ↦ B (f x) (g x)) → (q =ᵐ[volume] fun x ↦ B (f x) (gs x)) →
      ∃ w : Lp H 2 (volume : Measure E), besselPotential E H s (p : 𝓢'(E, H)) = w ∧
        ‖w - q‖ ≤ C * ‖B‖ * (K * ‖gs'‖ + ‖fs‖ * ‖g‖) := by
  let b := Module.finBasis ℂ F
  let c : Fin (finrank ℂ F) → F →L[ℂ] ℂ := fun i ↦ (b.coord i).toContinuousLinearMap
  obtain ⟨C, hC, hCw⟩ :=
    exists_besselPotential_smul_eq_and_norm_sub_smul_le (E := E) (H := H) hs
  refine ⟨C * ∑ i, ‖c i‖ * ‖b i‖, by positivity,
    fun B f g a K fs gs gs' p q ha hfa hfs hgs hgs' hp hq ↦ ?_⟩
  -- The scalar estimate for the summands `cᵢ (f x) • B (bᵢ) (g x)` of `B (f x) (g x)`.
  have hfa' i : ((c i).compLp f : Lp ℂ ∞ (volume : Measure E)) =ᵐ[volume] (c i ∘ a) := by
    filter_upwards [(c i).coeFn_compLp f, hfa] with x h₁ h₂
    rw [h₁, Function.comp_apply, h₂]
  choose w hw hwn using fun i ↦ hCw ((c i).lipschitzWith.comp ha) (hfa' i)
    (besselPotential_compLp s hfs (c i)) (besselPotential_compLp s hgs (B (b i)))
    (besselPotential_compLp (s - 1) hgs' (B (b i)))
  refine ⟨∑ i, w i, ?_, ?_⟩
  · rw [eq_sum_coord_compLp_smul_compLp b B hp, Lp.toTemperedDistribution_sum, map_sum,
      Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  · rw [eq_sum_coord_compLp_smul_compLp b B hq]
    set X := (K : ℝ) * ‖gs'‖ + ‖fs‖ * ‖g‖
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i, ‖w i - (c i).compLp f • (B (b i)).compLp gs‖ := norm_sum_le _ _
      _ ≤ ∑ i, C * (‖c i‖ * ‖b i‖ * ‖B‖ * X) := by
          gcongr with i
          refine (hwn i).trans ?_
          have hBi : ‖B (b i)‖ ≤ ‖B‖ * ‖b i‖ := B.le_opNorm _
          have h₁ := ((B (b i)).norm_compLp_le gs').trans
            (mul_le_mul_of_nonneg_right hBi (norm_nonneg _))
          have h₂ := (c i).norm_compLp_le fs
          have h₃ := ((B (b i)).norm_compLp_le g).trans
            (mul_le_mul_of_nonneg_right hBi (norm_nonneg _))
          calc C * (((‖c i‖₊ * K : ℝ≥0) : ℝ) * ‖(B (b i)).compLp gs'‖ +
                ‖(c i).compLp fs‖ * ‖(B (b i)).compLp g‖) ≤
              C * (‖c i‖ * K * (‖B‖ * ‖b i‖ * ‖gs'‖) +
                ‖c i‖ * ‖fs‖ * (‖B‖ * ‖b i‖ * ‖g‖)) := by
                push_cast
                gcongr
            _ = C * (‖c i‖ * ‖b i‖ * ‖B‖ * X) := by ring
      _ = C * (∑ i, ‖c i‖ * ‖b i‖) * ‖B‖ * X := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
          ring

/-- **The Kato–Ponce commutator estimate for a constant plus a Lipschitz coefficient.** Let
`s > 0`. There is `C ≥ 0`, depending only on `E`, `F`, `H` and `s`, with the following property.
Let `B : F →L[ℂ] G →L[ℂ] H` be a continuous bilinear map and `a₀ ∈ F` a constant, and let `f`, `g`,
`fs = J^s f`, `gs = J^s g` and `gs' = J^{s-1} g` be as in
`TemperedDistribution.exists_besselPotential_bilin_eq_and_norm_sub_bilin_le`, with `f`
`K`-Lipschitz. Let `p` be a bounded function almost everywhere equal to `x ↦ B (a₀ + f x) (g x)`
and `q` an `L²` function almost everywhere equal to `x ↦ B (a₀ + f x) (gs x)`. Then `J^s p` is an
`L²` function, and

`‖J^s p - q‖₂ ≤ C ‖B‖ (K ‖J^{s-1} g‖₂ + ‖J^s f‖₂ ‖g‖_∞)`.

The constant `a₀` commutes with `J^s`, so it does not enter the bound: for a matrix field
`A = Ā + Ã`, the commutator `[J^s, A] g = [J^s, Ã] g` is controlled by `Ã` alone. -/
theorem exists_besselPotential_const_add_bilin_eq_and_norm_sub_bilin_le (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : F →L[ℂ] G →L[ℂ] H) (a₀ : F) {f : Lp F ∞ (volume : Measure E)}
      {g : Lp G ∞ (volume : Measure E)} {a : E → F} {K : ℝ≥0}
      {fs : Lp F 2 (volume : Measure E)} {gs gs' : Lp G 2 (volume : Measure E)}
      {p : Lp H ∞ (volume : Measure E)} {q : Lp H 2 (volume : Measure E)},
      LipschitzWith K a → f =ᵐ[volume] a → besselPotential E F s (f : 𝓢'(E, F)) = fs →
      besselPotential E G s (g : 𝓢'(E, G)) = gs →
      besselPotential E G (s - 1) (g : 𝓢'(E, G)) = gs' →
      (p =ᵐ[volume] fun x ↦ B (a₀ + f x) (g x)) → (q =ᵐ[volume] fun x ↦ B (a₀ + f x) (gs x)) →
      ∃ w : Lp H 2 (volume : Measure E), besselPotential E H s (p : 𝓢'(E, H)) = w ∧
        ‖w - q‖ ≤ C * ‖B‖ * (K * ‖gs'‖ + ‖fs‖ * ‖g‖) := by
  obtain ⟨C, hC, h⟩ :=
    exists_besselPotential_bilin_eq_and_norm_sub_bilin_le (E := E) (F := F) (G := G) (H := H) hs
  refine ⟨C, hC, fun B a₀ f g a K fs gs gs' p q ha hfa hfs hgs hgs' hp hq ↦ ?_⟩
  -- Split off the constant parts `B a₀ ∘ g` and `B a₀ ∘ gs` of the two products.
  have hsub {r : ℝ≥0∞} [Fact (1 ≤ r)] {y : Lp G r (volume : Measure E)}
      {z : Lp H r (volume : Measure E)} (hz : z =ᵐ[volume] fun x ↦ B (a₀ + f x) (y x)) :
      (z - (B a₀).compLp y : Lp H r (volume : Measure E)) =ᵐ[volume] fun x ↦ B (f x) (y x) := by
    filter_upwards [Lp.coeFn_sub z ((B a₀).compLp y), (B a₀).coeFn_compLp y, hz]
      with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, map_add, _root_.add_apply, add_sub_cancel_left]
  obtain ⟨w, hw, hwn⟩ := h B ha hfa hfs hgs hgs' (hsub hp) (hsub hq)
  refine ⟨(B a₀).compLp gs + w, ?_, ?_⟩
  · rw [Lp.toTemperedDistribution_add, ← hw, Lp.toTemperedDistribution_sub, map_sub,
      besselPotential_compLp s hgs (B a₀), add_sub_cancel]
  · rwa [show (B a₀).compLp gs + w - q = w - (q - (B a₀).compLp gs) by abel]

end KatoPonce

end TemperedDistribution
