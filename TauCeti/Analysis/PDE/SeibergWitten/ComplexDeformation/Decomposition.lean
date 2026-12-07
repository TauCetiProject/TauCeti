/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Fredholm
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Adjoint
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Orientation
public import TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Section
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# The Hodge decomposition along the homotopy from `δ₀` to `δ_ω`

On a closed oriented Riemannian four-manifold `(M, g, o)` with a compatible almost complex
structure `J`, the operators `δ_t = (1 - t) δ₀ + t δ_ω : Ω¹(M) → Ω⁰(M) × Ω⁺(M)` of the straight
path from the Atiyah–Hitchin–Singer operator `δ₀` to Taubes's complex-linear operator `δ_ω`
(`TauCeti.SeibergWitten.deformationHomotopy`) all have the commutator of `δ₀`
(`TauCeti.SeibergWitten.hasAsdDeformationCommutator_deformationHomotopy`), and
`δ_t* = (1 - t) δ₀* + t δ_ω*` is a formal adjoint of `δ_t` for the Gram inner products of forms
(`TauCeti.SeibergWitten.isGramFormalAdjoint_deformationHomotopyFormalAdjoint`, from Green's
formula `integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint`).
So the Fredholm alternative for such operators
(`TauCeti.SeibergWitten.HasAsdDeformationCommutator.isCompl_range_ker_of_isGramFormalAdjoint`)
applies to every `δ_t`:

`Ω⁰ × Ω⁺ = δ_t Ω¹ ⊕ ker δ_t*`,

with `ker δ_t` and `ker δ_t*` finite-dimensional. Read on the copies of `Λ¹` and `Λ⁰ ⊕ Λ⁺`
carrying the Gram metrics, `δ_t*` is a formal adjoint of `δ_t` for the Riemannian volume measure
(`TauCeti.SeibergWitten.isFormalAdjoint_deformationOperatorGramSection`), which is the form in
which the path is realized on Sobolev spaces.

At `t = 1` this is the decomposition for `δ_ω`: `ker δ_ω*` complements the range of `δ_ω`, and it
is stable under the complex structure `J′` of `Ω⁰ × Ω⁺`, since `δ_ω*` is complex-linear
(`TauCeti.SeibergWitten.isComplexLinearMap_complexDeformationFormalAdjoint`). When the Kähler
form `ω` is closed, `ker δ_ω*` contains `(g, 0)` for every closed function `g`, such as `g = 1`
(`TauCeti.SeibergWitten.mk_zero_mem_ker_complexDeformationFormalAdjoint`): `δ₀*(g, 0) = -dg = 0`,
and `J′(g, 0) = (0, (√2 / 2) g ω)` is a closed self-dual form. These are the hypotheses `hC`, `hCJ`
and `hg` on the complement `C` of the Kähler calibration of the complex orientation of `δ_ω`
(`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul`, in
`TauCeti.SeibergWitten`), so for symplectic `ω` the calibration holds with `C = ker δ_ω*`, the
cokernel model given by the Hodge decomposition
(`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`). The
remaining hypotheses fix the frames: the ranks `2 k` of `ker δ_ω` and `2 c + 2` of `ker δ_ω*`,
and the families `a`, `u` and the functional `φ`.

## Main results

* `TauCeti.SeibergWitten.isGramFormalAdjoint_deformationHomotopyFormalAdjoint`,
  `TauCeti.SeibergWitten.isGramFormalAdjoint_complexDeformationFormalAdjoint`: Green's formulas
  for `δ_t` and `δ_ω` in the form of `TauCeti.SeibergWitten.IsGramFormalAdjoint`.
* `TauCeti.SeibergWitten.isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint`:
  `Ω⁰ × Ω⁺ = δ_t Ω¹ ⊕ ker δ_t*` for every `t`.
* `TauCeti.SeibergWitten.finiteDimensional_ker_deformationHomotopy`,
  `TauCeti.SeibergWitten.finiteDimensional_ker_deformationHomotopyFormalAdjoint`: `ker δ_t` and
  `ker δ_t*` are finite-dimensional.
* `isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint`, in
  `TauCeti.SeibergWitten`: `Ω⁰ × Ω⁺ = δ_ω Ω¹ ⊕ ker δ_ω*`.
* `TauCeti.SeibergWitten.finiteDimensional_ker_complexDeformationOperator`,
  `TauCeti.SeibergWitten.finiteDimensional_ker_complexDeformationFormalAdjoint`: `ker δ_ω` and
  `ker δ_ω*` are finite-dimensional.
* `TauCeti.SeibergWitten.mk_zero_mem_ker_complexDeformationFormalAdjoint`: if `ω` is closed,
  `(g, 0) ∈ ker δ_ω*` for every closed function `g`.
* `isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul`, in
  `TauCeti.SeibergWitten`: if `ω` is closed, the Kähler calibration of the complex orientation of
  `δ_ω`, read in the complement `ker δ_ω*`.

## References

* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the complex-linear deformation operator and the canonical homology orientation.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6: orientations of determinant lines through harmonic forms.
-/

public section

open Bundle LinearMap Module Real exteriorPower
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 + 2)))
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
  (hJo : J.IsCompatibleOrientation o)

/-! ### The homotopy `δ_t` -/

/-- **Green's formula for `δ_t`**: `δ_t* = (1 - t) δ₀* + t δ_ω*` is a formal adjoint of
`δ_t = (1 - t) δ₀ + t δ_ω` for the Gram inner products of forms, on a closed oriented Riemannian
four-manifold. -/
theorem isGramFormalAdjoint_deformationHomotopyFormalAdjoint (t : ℝ) :
    IsGramFormalAdjoint (deformationHomotopy o J hJo t)
      (deformationHomotopyFormalAdjoint o J hJo t) :=
  isGramFormalAdjoint_iff.2
    (integralTopForm_inner_deformationHomotopy_eq_inner_deformationHomotopyFormalAdjoint o J hJo t)

/-- **The kernel of `δ_t` is finite-dimensional** on a closed oriented Riemannian four-manifold,
for every `t`. -/
instance finiteDimensional_ker_deformationHomotopy (t : ℝ) :
    FiniteDimensional ℝ (ker (deformationHomotopy o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t).finiteDimensional_ker

/-- **The Hodge decomposition along the homotopy from `δ₀` to `δ_ω`.** On a closed oriented
Riemannian four-manifold with a compatible almost complex structure, the range of
`δ_t = (1 - t) δ₀ + t δ_ω` and the kernel of its formal adjoint `(1 - t) δ₀* + t δ_ω*` are
complementary, for every `t`. -/
theorem isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint (t : ℝ) :
    IsCompl (range (deformationHomotopy o J hJo t))
      (ker (deformationHomotopyFormalAdjoint o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t
    ).isCompl_range_ker_of_isGramFormalAdjoint
    (isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo t)

/-- **The kernel of the formal adjoint of `δ_t` is finite-dimensional** on a closed oriented
Riemannian four-manifold, for every `t`. -/
instance finiteDimensional_ker_deformationHomotopyFormalAdjoint (t : ℝ) :
    FiniteDimensional ℝ (ker (deformationHomotopyFormalAdjoint o J hJo t)) :=
  (hasAsdDeformationCommutator_deformationHomotopy o J hJo t
    ).finiteDimensional_ker_of_isGramFormalAdjoint
    (isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo t)

/-! ### Taubes's complex-linear operator `δ_ω` -/

/-- **Green's formula for `δ_ω`**: `δ_ω*` is a formal adjoint of `δ_ω` for the Gram inner
products of forms, on a closed oriented Riemannian four-manifold. -/
theorem isGramFormalAdjoint_complexDeformationFormalAdjoint :
    IsGramFormalAdjoint (complexDeformationOperator o J hJo)
      (complexDeformationFormalAdjoint o J hJo) := by
  rw [← deformationHomotopy_one, ← deformationHomotopyFormalAdjoint_one]
  exact isGramFormalAdjoint_deformationHomotopyFormalAdjoint o J hJo 1

/-- **The kernel of `δ_ω` is finite-dimensional** on a closed oriented Riemannian four-manifold
with a compatible almost complex structure. -/
instance finiteDimensional_ker_complexDeformationOperator :
    FiniteDimensional ℝ (ker (complexDeformationOperator o J hJo)) := by
  rw [← deformationHomotopy_one]
  exact finiteDimensional_ker_deformationHomotopy o J hJo 1

/-- **The Hodge decomposition for `δ_ω`.** On a closed oriented Riemannian four-manifold with a
compatible almost complex structure, the range of Taubes's complex-linear operator `δ_ω` and the
kernel of its formal adjoint `δ_ω*` are complementary: `Ω⁰ × Ω⁺ = δ_ω Ω¹ ⊕ ker δ_ω*`. -/
theorem isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint :
    IsCompl (range (complexDeformationOperator o J hJo))
      (ker (complexDeformationFormalAdjoint o J hJo)) := by
  rw [← deformationHomotopy_one, ← deformationHomotopyFormalAdjoint_one]
  exact isCompl_range_deformationHomotopy_ker_deformationHomotopyFormalAdjoint o J hJo 1

/-- **The kernel of `δ_ω*` is finite-dimensional** on a closed oriented Riemannian four-manifold
with a compatible almost complex structure. -/
instance finiteDimensional_ker_complexDeformationFormalAdjoint :
    FiniteDimensional ℝ (ker (complexDeformationFormalAdjoint o J hJo)) := by
  rw [← deformationHomotopyFormalAdjoint_one]
  exact finiteDimensional_ker_deformationHomotopyFormalAdjoint o J hJo 1

/-! ### The complex orientation of `δ_ω` read in `ker δ_ω*` -/

/-- **Closed functions lie in `ker δ_ω*` when `ω` is closed.** On a closed oriented Riemannian
four-manifold with a compatible almost complex structure whose Kähler form `ω` is closed, `(g, 0)`
lies in the kernel of `δ_ω*` for every closed function `g`, such as `g = 1`. Indeed
`δ₀*(g, 0) = -dg` vanishes, and `J′(g, 0) = (0, (√2 / 2) g ω)` is a closed self-dual form, which
`δ₀*` also annihilates. -/
theorem mk_zero_mem_ker_complexDeformationFormalAdjoint
    (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed)
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hg : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 g = 0) :
    ((g, 0) : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0 ×
      SmoothForm.selfDualForms (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) o) ∈
      ker (complexDeformationFormalAdjoint o J hJo) := by
  have hdω := (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω
  -- `d (ω ∧ g) = dω ∧ g + ω ∧ dg = 0`.
  have hd : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 2
      (SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g) = 0 := by
    have h := SmoothForm.mextDerivₗ_wedge (J.kahlerTwoForm hJo.inner_apply_apply) g
    simp only [hdω, hg, map_zero, LinearMap.zero_apply, smul_zero, add_zero] at h
    exact h
  rw [mem_ker, complexDeformationFormalAdjoint_apply,
    (asdDeformationFormalAdjoint_eq_zero_iff o _).2 ⟨hg, by simp⟩,
    (asdDeformationFormalAdjoint_eq_zero_iff o _).2 ⟨?_, ?_⟩]
  · simp
  · simp
  · simp [hd]

/-- **The Kähler calibration of the complex orientation of `δ_ω`, read in `ker δ_ω*`.** On a closed
oriented Riemannian four-manifold with a compatible almost complex structure whose Kähler form `ω`
is closed, take the complement `C = ker δ_ω*` of the range of `δ_ω` given by the Hodge
decomposition. Let the kernel of `δ_ω` have dimension `2 k` and `ker δ_ω*` dimension `2 c + 2`,
and let `g` be a closed function, so that `(g, 0) ∈ ker δ_ω*`; put `η = (√2 / 2) g ω`. For a family
`a` of `k` vectors of the kernel whose complex frame `(a₀, J₁ a₀, …)` is linearly independent, a
family `u` of `c` vectors of `ker δ_ω*`, and a functional `φ` positive on
`(g, 0) ∧ (0, η) ∧ u₀ ∧ J′ u₀ ∧ ⋯`, the element `(a₀ ∧ J₁ a₀ ∧ ⋯) ⊗ φ` of the determinant line lies
in the complex orientation of `δ_ω`. This is
`isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul` with its
complement hypotheses discharged. -/
theorem isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_ker_symm_tmul
    (hω : (J.kahlerTwoForm hJo.inner_apply_apply).IsClosed) {k c : ℕ}
    (hK : finrank ℝ (ker (complexDeformationOperator o J hJo)) = 2 * k)
    (hCc : finrank ℝ (ker (complexDeformationFormalAdjoint o J hJo)) = 2 * c + 2)
    {a : Fin k → ker (complexDeformationOperator o J hJo)}
    (ha : LinearIndependent ℝ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
      (isComplexLinearMap_complexDeformationOperator o J hJo).apply_apply_eq_zero_of_apply_eq_zero
        hx).complexRealFrame a))
    {g : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 0}
    (hg : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) 0 g = 0)
    {η : SmoothForm.selfDualForms (I := 𝓘(ℝ, CoordinateSpace n)) (M := M) o}
    (hη : (η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ 2) =
      (√2 / 2 : ℝ) • SmoothForm.wedge (J.kahlerTwoForm hJo.inner_apply_apply) g)
    {u : Fin c → ker (complexDeformationFormalAdjoint o J hJo)}
    {φ : Dual ℝ (detLine ℝ (ker (complexDeformationFormalAdjoint o J hJo)))}
    (hφ : 0 < φ (ιMulti ℝ _ ((Fin.cons ⟨(g, 0), mk_zero_mem_ker_complexDeformationFormalAdjoint
        o J hJo hω hg⟩ (Fin.cons ⟨(0, η), zero_mk_mem_of_mk_zero_mem o J hJo
          (fun _ hp ↦
            (isComplexLinearMap_complexDeformationFormalAdjoint o J
              hJo).apply_apply_eq_zero_of_apply_eq_zero hp)
          (mk_zero_mem_ker_complexDeformationFormalAdjoint o J hJo hω hg) hη⟩
        (((deformationTargetComplexStructure o J hJo).restrict _
          (fun _ hp ↦
            (isComplexLinearMap_complexDeformationFormalAdjoint o J
              hJo).apply_apply_eq_zero_of_apply_eq_zero hp)).complexRealFrame u)) :
          Fin (2 * c + 1 + 1) → ker (complexDeformationFormalAdjoint o J hJo)) ∘
            Fin.cast hCc))) :
    (isComplexLinearMap_complexDeformationOperator o J hJo).IsComplexPositiveDetLine
      ((LinearMap.detLineEquivOfIsCompl
          (isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint
            o J hJo)).symm
        (ιMulti ℝ _ ((J.covectorComplexStructure.restrict _ fun _ hx ↦
          (isComplexLinearMap_complexDeformationOperator o J hJo
            ).apply_apply_eq_zero_of_apply_eq_zero hx).complexRealFrame a ∘ Fin.cast hK) ⊗ₜ
              φ)) :=
  isComplexPositiveDetLine_complexDeformationOperator_detLineEquivOfIsCompl_symm_tmul o J hJo
    (isCompl_range_complexDeformationOperator_ker_complexDeformationFormalAdjoint o J hJo)
    (fun _ hp ↦ (isComplexLinearMap_complexDeformationFormalAdjoint o J hJo
      ).apply_apply_eq_zero_of_apply_eq_zero hp)
    hK hCc ha (mk_zero_mem_ker_complexDeformationFormalAdjoint o J hJo hω hg) hη hφ

end TauCeti.SeibergWitten
