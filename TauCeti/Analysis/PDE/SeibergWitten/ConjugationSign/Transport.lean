/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Complex
public import TauCeti.Analysis.Fredholm.DeterminantLine.Naturality
public import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign

/-!
# The point-pairing sign of charge conjugation along the zero-order homotopy

Let `X` be a closed oriented four-manifold with Betti numbers `b₀`, `b₁` and `b⁺`, and `s` a `Spinᶜ`
structure. The gauge-fixed linearization `L` of the Seiberg–Witten equations at a configuration is
joined, by a homotopy through Fredholm operators removing its terms of order zero, to the direct
sum `T ⊕ D` of the real deformation operator `T` on imaginary one-forms and the complex Dirac
operator `D`. The determinant line of `L` is oriented by an orientation `x` of `det T`, given by a
homology orientation, and the complex orientation of `det D`, transported along this homotopy.
Charge conjugation intertwines the whole homotopy with the corresponding homotopy, from `T' ⊕ D'`,
for the conjugate `Spinᶜ` structure. On imaginary forms it is `-1` followed by the identification
`(e₁, e₂)` of `T` and `T'`, which are the same operator with values in two models of the self-dual
two-forms, and on spinors it is a conjugate-linear intertwiner `(j₁, j₂)` of the Dirac operators.

At the split end, transport of determinant lines along `(-e₁ × j₁, -e₂ × j₂)`, multiplied by the
sign `(-1) ^ k` of `k` point insertions when the expected dimension is `2k`, carries `x ⊗ z` to
`(-1) ^ ((b₀ - b₁ + b⁺) / 2)` times `x' ⊗ z'`, for complex positive `z` and `z'` and the transport
`x'` of `x` along `(e₁, e₂)`
(`TauCeti.SeibergWitten.exists_neg_one_pow_smul_detLineCongr_eq`). This file carries that
comparison to the other end of the homotopy. Kernels and cokernels jump along it, so the
comparison of the orientations at the two ends is not a statement about any single pair of
finite-dimensional spaces: it is the naturality of orientation transport under isomorphisms
intertwining two paths of Fredholm operators
(`TauCeti.detLineOrientationTransport_map_detLineCongr`). Hence the conjugation sign of the point
pairing at `L` is the topological sign `(-1) ^ ((b₀ - b₁ + b⁺) / 2)`
(`TauCeti.SeibergWitten.neg_one_pow_smul_map_detLineCongr_detLineOrientationTransport_eq`).

The paths need only be continuous and Fredholm on `[0, 1]`, split at time `0` and intertwined by
charge conjugation at every time; no compactness of the terms of order zero is used.

## Main results

* `TauCeti.SeibergWitten.neg_one_pow_smul_map_detLineCongr_detLineOrientationTransport_eq`:
  along paths of Fredholm operators from `T ⊕ D` and from `T' ⊕ D'` intertwined by
  `(-e₁ × j₁, -e₂ × j₂)`, the transport of the orientation of `x ⊗ z`, multiplied by `(-1) ^ k`,
  is carried to `(-1) ^ ((c_T - k_T) / 2)` times the transport of the orientation of `x' ⊗ z'`,
  where `k_T` and `c_T` are the dimensions of the kernel and of the cokernel of `T`.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

open Set Module TensorProduct Complex LinearMap

namespace TauCeti.SeibergWitten

variable {M N M' N' P Q P' Q' : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup M'] [NormedSpace ℝ M'] [CompleteSpace M']
  [NormedAddCommGroup N'] [NormedSpace ℝ N'] [CompleteSpace N']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [Module ℂ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [Module ℂ Q] [IsScalarTower ℝ ℂ Q]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P'] [Module ℂ P']
  [IsScalarTower ℝ ℂ P'] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q']
  [Module ℂ Q'] [IsScalarTower ℝ ℂ Q']
  {T : M →L[ℝ] N} [FiniteDimensional ℝ (LinearMap.ker (T : M →ₗ[ℝ] N))]
  [FiniteDimensional ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N))]
  {T' : M' →L[ℝ] N'} [FiniteDimensional ℝ (LinearMap.ker (T' : M' →ₗ[ℝ] N'))]
  [FiniteDimensional ℝ (N' ⧸ LinearMap.range (T' : M' →ₗ[ℝ] N'))]
  {D : P →L[ℂ] Q} [FiniteDimensional ℂ (LinearMap.ker (D : P →ₗ[ℂ] Q))]
  [FiniteDimensional ℂ (Q ⧸ LinearMap.range (D : P →ₗ[ℂ] Q))]
  {D' : P' →L[ℂ] Q'} [FiniteDimensional ℂ (LinearMap.ker (D' : P' →ₗ[ℂ] Q'))]
  [FiniteDimensional ℂ (Q' ⧸ LinearMap.range (D' : P' →ₗ[ℂ] Q'))]
  {L : ℝ → M × P →L[ℝ] N × Q} {L' : ℝ → M' × P' →L[ℝ] N' × Q'}

/-- **Charge conjugation along the zero-order homotopy.** Let `T` be an operator whose kernel has
dimension `k_T` and whose cokernel has dimension `c_T`, intertwined with `T'` by isomorphisms `e₁`
and `e₂`, and let `D` and `D'` be complex-linear operators with finite-dimensional kernels and
cokernels, and `j₁` and `j₂` real isomorphisms anticommuting with `I`. Suppose
`2 ind_ℂ D - (c_T - k_T) = 2k`. Let `L` and `L'` be paths of Fredholm operators, continuous on
`[0, 1]`, starting at `L 0 = T ⊕ D` and `L' 0 = T' ⊕ D'`, and intertwined by `c₁ = (-e₁ × j₁)` and
`c₂ = (-e₂ × j₂)` at every time: `L' t ∘ c₁ = c₂ ∘ L t`. At time `0` this says that `j₁` and `j₂`
intertwine `D` and `D'`: `D' ∘ j₁ = j₂ ∘ D`.

Then for every nonzero `x ∈ det T`, with transport `x' ∈ det T'` along `(e₁, e₂)`, and every complex
positive `z ∈ det D` and `z' ∈ det D'`, the transport along `L' 1 ∘ c₁ = c₂ ∘ L 1` of the
orientation of `det L 1` transported along `L` from that of `x ⊗ z`, multiplied by `(-1) ^ k`, is
`(-1) ^ ((c_T - k_T) / 2)` times the orientation of `det L' 1` transported along `L'` from that of
`x' ⊗ z'`. -/
theorem neg_one_pow_smul_map_detLineCongr_detLineOrientationTransport_eq
    (e₁ : M ≃L[ℝ] M') (e₂ : N ≃L[ℝ] N')
    (he : (T' : M' →ₗ[ℝ] N') ∘ₗ e₁.toLinearEquiv.toLinearMap =
      e₂.toLinearEquiv.toLinearMap ∘ₗ (T : M →ₗ[ℝ] N))
    (j₁ : P ≃L[ℝ] P') (j₂ : Q ≃L[ℝ] Q')
    (hj₁ : ∀ x, j₁ (I • x) = -(I • j₁ x)) (hj₂ : ∀ y, j₂ (I • y) = -(I • j₂ y))
    (hL : ContinuousOn L (uIcc 0 1)) (hLF : ∀ t ∈ uIcc (0 : ℝ) 1, (L t).IsFredholm)
    (hL' : ContinuousOn L' (uIcc 0 1)) (hL'F : ∀ t ∈ uIcc (0 : ℝ) 1, (L' t).IsFredholm)
    (hL₀ : (T : M →ₗ[ℝ] N).prodMap ((D : P →ₗ[ℂ] Q).restrictScalars ℝ) = (L 0 : M × P →ₗ[ℝ] N × Q))
    (hL'₀ : (T' : M' →ₗ[ℝ] N').prodMap ((D' : P' →ₗ[ℂ] Q').restrictScalars ℝ) =
      (L' 0 : M' × P' →ₗ[ℝ] N' × Q'))
    (hLL : ∀ t, (L' t : M' × P' →ₗ[ℝ] N' × Q') ∘ₗ
      (((LinearEquiv.neg ℝ).trans e₁.toLinearEquiv).prodCongr j₁.toLinearEquiv).toLinearMap =
        (((LinearEquiv.neg ℝ).trans e₂.toLinearEquiv).prodCongr j₂.toLinearEquiv).toLinearMap ∘ₗ
          (L t : M × P →ₗ[ℝ] N × Q))
    {kT cT k : ℕ} (hT₁ : finrank ℝ (LinearMap.ker (T : M →ₗ[ℝ] N)) = kT)
    (hT₂ : finrank ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N)) = cT)
    (hd : 2 * ((finrank ℂ (LinearMap.ker (D : P →ₗ[ℂ] Q)) : ℤ) -
      finrank ℂ (Q ⧸ LinearMap.range (D : P →ₗ[ℂ] Q))) - (cT - kT) = 2 * k)
    {x : (T : M →ₗ[ℝ] N).detLine} (hx : x ≠ 0) {z : ((D : P →ₗ[ℂ] Q).restrictScalars ℝ).detLine}
    (hz : (D : P →ₗ[ℂ] Q).IsComplexPositiveDetLine z)
    {z' : ((D' : P' →ₗ[ℂ] Q').restrictScalars ℝ).detLine}
    (hz' : (D' : P' →ₗ[ℂ] Q').IsComplexPositiveDetLine z') :
      (-1 : ℝˣ) ^ k • Module.Ray.map ((L 1 : M × P →ₗ[ℝ] N × Q).detLineCongr
          (((LinearEquiv.neg ℝ).trans e₁.toLinearEquiv).prodCongr j₁.toLinearEquiv)
          (((LinearEquiv.neg ℝ).trans e₂.toLinearEquiv).prodCongr j₂.toLinearEquiv) (hLL 1))
          (detLineOrientationTransport 0 1 hL hLF (rayOfNeZero ℝ (detLineCongrOfEq hL₀
            ((detLineProdMapEquiv _ _).symm (x ⊗ₜ z)))
            ((LinearEquiv.map_ne_zero_iff _).2 (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx
              hz.ne_zero)))) =
        (-1 : ℝˣ) ^ ((cT - kT : ℤ) / 2) •
          detLineOrientationTransport 0 1 hL' hL'F (rayOfNeZero ℝ (detLineCongrOfEq hL'₀
            ((detLineProdMapEquiv _ _).symm
              ((T : M →ₗ[ℝ] N).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv he x ⊗ₜ z')))
            ((LinearEquiv.map_ne_zero_iff _).2 (detLineProdMapEquiv_symm_tmul_ne_zero _ _
              ((LinearEquiv.map_ne_zero_iff _).2 hx) hz'.ne_zero))) := by
  -- At time `0` the intertwining `hLL` restricts to `D' ∘ j₁ = j₂ ∘ D` on the second factor.
  have hj' : (D' : P' →ₗ[ℂ] Q').restrictScalars ℝ ∘ₗ j₁.toLinearEquiv.toLinearMap =
      j₂.toLinearEquiv.toLinearMap ∘ₗ (D : P →ₗ[ℂ] Q).restrictScalars ℝ := by
    refine LinearMap.ext fun v ↦ ?_
    have h := congrArg Prod.snd (LinearMap.congr_fun (hLL 0) (0, v))
    rw [← hL₀, ← hL'₀] at h
    simpa using h
  -- The comparison at the split end of the homotopy.
  obtain ⟨w, hw, h⟩ := exists_neg_one_pow_smul_detLineCongr_eq (T := (T : M →ₗ[ℝ] N))
    e₁.toLinearEquiv e₂.toLinearEquiv he j₁.toLinearEquiv j₂.toLinearEquiv hj' hj₁ hj₂ hT₁ hT₂ hd
    x hz
  -- Two complex positive elements of `det D'` differ by a positive factor.
  obtain ⟨c, hc, rfl⟩ := hw.exists_pos_smul_eq hz'
  have hx' := (LinearEquiv.map_ne_zero_iff
    ((T : M →ₗ[ℝ] N).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv he)).2 hx
  simp only [TensorProduct.tmul_smul, map_smul, ray_pos_smul ((LinearEquiv.map_ne_zero_iff
    (detLineCongrOfEq hL'₀)).2 (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx' hw.ne_zero)) hc]
  -- Transport along `L'` is transport along `L` conjugated by `(-e₁ × j₁, -e₂ × j₂)`.
  set c₁ := ((ContinuousLinearEquiv.neg ℝ (M := M)).trans e₁).prodCongr j₁
  set c₂ := ((ContinuousLinearEquiv.neg ℝ (M := N)).trans e₂).prodCongr j₂
  have hc₁ : c₁.toLinearEquiv =
      ((LinearEquiv.neg ℝ).trans e₁.toLinearEquiv).prodCongr j₁.toLinearEquiv :=
    LinearEquiv.ext fun _ ↦ rfl
  have hc₂ : c₂.toLinearEquiv =
      ((LinearEquiv.neg ℝ).trans e₂.toLinearEquiv).prodCongr j₂.toLinearEquiv :=
    LinearEquiv.ext fun _ ↦ rfl
  have hLc (t : ℝ) : (L' t : M' × P' →ₗ[ℝ] N' × Q') ∘ₗ c₁.toLinearEquiv.toLinearMap =
      c₂.toLinearEquiv.toLinearMap ∘ₗ (L t : M × P →ₗ[ℝ] N × Q) := by
    rw [hc₁, hc₂]
    exact hLL t
  have hnat (o : Module.Ray ℝ (L 0 : M × P →ₗ[ℝ] N × Q).detLine) :=
    detLineOrientationTransport_map_detLineCongr (e₁ := fun _ ↦ c₁) (e₂ := fun _ ↦ c₂) hL hLF hL'
      hL'F continuousOn_const continuousOn_const hLc o
  simp only [detLineCongr_congr hc₁ hc₂ (hLc 0) (hLL 0),
    detLineCongr_congr hc₁ hc₂ (hLc 1) (hLL 1)] at hnat
  rw [← hnat, Module.Ray.map_apply, ← detLineOrientationTransport_units_smul,
    ← detLineOrientationTransport_units_smul]
  congr 1
  simp only [smul_rayOfNeZero]
  congr 1
  -- At time `0` this is the comparison at the split end.
  rw [← detLineCongrOfEq_detLineCongr hL₀ hL'₀ _ _
      (prodMap_comp_prodCongr_eq_of_comp_eq
        (comp_trans_eq_of_comp_eq (comp_neg_eq_neg_comp _) he) hj'),
    Units.smul_def, Units.smul_def, ← map_smul (detLineCongrOfEq hL'₀),
    ← map_smul (detLineCongrOfEq hL'₀)]
  congr 1
  simp [h, ← Int.cast_negOnePow ℝ]

end TauCeti.SeibergWitten
