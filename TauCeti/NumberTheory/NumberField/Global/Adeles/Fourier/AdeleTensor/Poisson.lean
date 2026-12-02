/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Pi

/-!
# Poisson summation on an adelic vector space

Let `K` be a number field with adele ring `𝔸` and standard character `ψ`, let `V` be a
finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`, and let `B` be a nondegenerate bilinear
form on `V`. For `f` in the Schwartz–Bruhat space `S(V_𝔸)` (`adeleTensorSchwartzBruhat`) and its
transform `f̂ (y) = ∫ ψ (-B_𝔸 x y) f x dx` for the self-dual measure `adeleTensorSelfDualHaar K V`,
this file proves **Poisson summation** over the lattice `V ⊂ V_𝔸`, embedded as `v ↦ 1 ⊗ v`: both
`v ↦ f (1 ⊗ v)` and `v ↦ f̂ (1 ⊗ v)` are absolutely summable over `V`, and
`∑_{v ∈ V} f̂ (1 ⊗ v) = ∑_{v ∈ V} f (1 ⊗ v)` (`tsum_fourierIntegral_one_tmul`).

For a basis `b` of `V` and its `B`-dual basis `c`, the transform read in the coordinates of `b` is
the transform `adelePiFourier` of `f` read in the coordinates of `c`
(`fourierIntegral_baseChange_eq_adelePiFourier`). Both bases identify `V` with `K^n`, so the
statement is Poisson summation on `𝔸^n` (`tsum_adelePiFourier_algebraMap`).

## Main results

* `TauCeti.GlobalNumberFields.summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.summable_norm_fourierIntegral_one_tmul`: absolute convergence.
* `TauCeti.GlobalNumberFields.tsum_fourierIntegral_one_tmul`: Poisson summation over `V`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

omit [FiniteDimensional K V] [Fintype ι] in
/-- The coordinates of `1 ⊗ v` in the basis `b ⊗ 1` of `V_𝔸` are those of `v` in `b`. -/
private theorem equivFun_baseChange_one_tmul [Finite ι] (b : Basis ι K V) (v : V) :
    (b.baseChange 𝔸[K]).equivFun (1 ⊗ₜ v) = fun i ↦ algebraMap K 𝔸[K] (b.equivFun v i) := by
  funext i
  simp [Algebra.smul_def]

omit [FiniteDimensional K V] [Fintype ι] in
/-- Reading `f` in the coordinates of `b ⊗ 1`, the points `1 ⊗ v` of `V` become the points of
`K^ι`. -/
private theorem comp_equivFun_symm_algebraMap [Finite ι] (b : Basis ι K V) (f : 𝔸[K] ⊗[K] V → ℂ)
    (γ : ι → K) :
    (f ∘ (b.baseChange 𝔸[K]).equivFun.symm) (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      f (1 ⊗ₜ b.equivFun.symm γ) := by
  rw [comp_apply, ← b.equivFun.apply_symm_apply γ, ← equivFun_baseChange_one_tmul,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

/-- **Schwartz–Bruhat functions on `V_𝔸` are absolutely summable over `V`.** -/
theorem summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) : Summable fun v : V ↦ ‖f (1 ⊗ₜ v)‖ := by
  set b := Module.finBasis K V
  have h := summable_algebraMap_of_mem_adelePiSchwartzBruhat
    ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
  simp only [comp_equivFun_symm_algebraMap] at h
  exact summable_norm_iff.2 ((b.equivFun.symm.toEquiv.summable_iff
    (f := fun v : V ↦ f (1 ⊗ₜ v))).1 h)

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] {B : LinearMap.BilinForm K V}

/-- On `V`, the transform is the transform `adelePiFourier` of `f` read in the coordinates of the
`B`-dual basis of `b`, at the coordinates of `v` in `b`. -/
private theorem fourierIntegral_one_tmul [DecidableEq ι] (hB : B.Nondegenerate) (b : Basis ι K V)
    (f : 𝔸[K] ⊗[K] V → ℂ) (γ : ι → K) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (1 ⊗ₜ b.equivFun.symm γ) =
      adelePiFourier K ι (f ∘ ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun.symm)
        (fun i ↦ algebraMap K 𝔸[K] (γ i)) := by
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, equivFun_baseChange_one_tmul,
    LinearEquiv.apply_symm_apply]

/-- **The transform of a Schwartz–Bruhat function on `V_𝔸` is absolutely summable over `V`.** -/
theorem summable_norm_fourierIntegral_one_tmul (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    Summable fun v : V ↦ ‖VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (1 ⊗ₜ v)‖ := by
  classical
  set b := Module.finBasis K V
  have h := summable_adelePiFourier_algebraMap
    ((mem_adeleTensorSchwartzBruhat_iff (B.dualBasis hB b)).1 hf)
  simp only [← fourierIntegral_one_tmul hB b] at h
  exact summable_norm_iff.2 ((b.equivFun.symm.toEquiv.summable_iff
    (f := fun v : V ↦ VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f (1 ⊗ₜ v))).1 h)

/-- **Poisson summation on `V_𝔸`.** For a nondegenerate bilinear form `B` on `V`, `f ∈ S(V_𝔸)` and
its transform `f̂ (y) = ∫ ψ (-B_𝔸 x y) f x dx` for the self-dual measure,
`∑_{v ∈ V} f̂ (1 ⊗ v) = ∑_{v ∈ V} f (1 ⊗ v)`; both series converge absolutely
(`summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat`,
`summable_norm_fourierIntegral_one_tmul`). -/
theorem tsum_fourierIntegral_one_tmul (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f (1 ⊗ₜ v) =
      ∑' v : V, f (1 ⊗ₜ v) := by
  classical
  set b := Module.finBasis K V
  set c := B.dualBasis hB b
  rw [← b.equivFun.symm.toEquiv.tsum_eq, ← c.equivFun.symm.toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv, fourierIntegral_one_tmul hB b]
  rw [tsum_adelePiFourier_algebraMap ((mem_adeleTensorSchwartzBruhat_iff c).1 hf)]
  simp only [comp_equivFun_symm_algebraMap]

end TauCeti.GlobalNumberFields
