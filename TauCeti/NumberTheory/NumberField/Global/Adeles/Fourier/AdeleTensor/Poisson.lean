/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.LinearAlgebra.Dual.Contragredient.Pairing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.Dilation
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

The **dilated form**: for an `𝔸`-linear automorphism `g` of `V_𝔸`,
`∑_{v ∈ V} f (g (1 ⊗ v)) = |det g|_𝔸⁻¹ ∑_{v ∈ V} f̂ (g^* (1 ⊗ v))`, where `g^*` is the inverse of
the `B_𝔸`-adjoint of `g` (`LinearMap.pairingContragredient`), i.e. `B_𝔸 (g x) (g^* y) = B_𝔸 x y`
(`tsum_comp_linearEquiv_one_tmul`). It is the undilated form for `f ∘ g`, which lies in `S(V_𝔸)`
(`comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff`), with the transform of `f ∘ g` from
`fourierIntegral_comp_linearEquiv`. For an idele `a` acting by scalars, `det g = a ^ dim V` and
`g^*` is multiplication by `a⁻¹`, so `∑_{v ∈ V} f (a ⊗ v) = |a|_𝔸^(-dim V) ∑_{v ∈ V} f̂ (a⁻¹ ⊗ v)`
(`tsum_tmul_eq_tsum_fourierIntegral_inv_tmul`).

## Main results

* `TauCeti.GlobalNumberFields.summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.summable_norm_fourierIntegral_one_tmul`: absolute convergence.
* `TauCeti.GlobalNumberFields.tsum_fourierIntegral_one_tmul`: Poisson summation over `V`.
* `TauCeti.GlobalNumberFields.tsum_comp_linearEquiv_one_tmul`: Poisson summation over `V` dilated
  by `g ∈ GL(V_𝔸)`, with `summable_norm_comp_linearEquiv_one_tmul` and
  `summable_norm_fourierIntegral_pairingContragredient_one_tmul` for absolute convergence.
* `TauCeti.GlobalNumberFields.tsum_tmul_eq_tsum_fourierIntegral_inv_tmul`: the case of an idele
  acting by scalars.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory NumberField
open scoped NumberField.AdeleRing TensorProduct NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

omit [FiniteDimensional K V] [Fintype ι] in
/-- Reading `f` in the coordinates of `b ⊗ 1`, the points `1 ⊗ v` of `V` become the points of
`K^ι`. -/
private theorem comp_equivFun_symm_algebraMap [Finite ι] (b : Basis ι K V) (f : 𝔸[K] ⊗[K] V → ℂ)
    (γ : ι → K) :
    (f ∘ (b.baseChange 𝔸[K]).equivFun.symm) (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      f (1 ⊗ₜ b.equivFun.symm γ) := by
  rw [comp_apply, ← b.equivFun.apply_symm_apply γ,
    ← funext (Basis.baseChange_equivFun_one_tmul b (b.equivFun.symm γ)),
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

/-- **Schwartz–Bruhat functions on `V_𝔸` dilated by `g ∈ GL(V_𝔸)` are absolutely summable over
`V`.** -/
theorem summable_norm_comp_linearEquiv_one_tmul {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    Summable fun v : V ↦ ‖f (g (1 ⊗ₜ v))‖ :=
  summable_norm_one_tmul_of_mem_adeleTensorSchwartzBruhat
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)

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
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b,
    funext (Basis.baseChange_equivFun_one_tmul b (b.equivFun.symm γ)), LinearEquiv.apply_symm_apply]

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

/-! ### Dilated Poisson summation -/

/-- The transform of `f ∘ g` is `|det g|_𝔸⁻¹` times the transform of `f` at `g^* y`, specialized
from `fourierIntegral_comp_linearEquiv` to the pairing `B_𝔸` and the self-dual measure. -/
private theorem fourierIntegral_comp_linearEquiv_baseChange (hB : B.Nondegenerate)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (f : 𝔸[K] ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) (f ∘ g) y =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f
          ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g y) :=
  fourierIntegral_comp_linearEquiv _ _ _ _ g f y

/-- **The transform of a Schwartz–Bruhat function on `V_𝔸`, dilated by the contragredient `g^*` of
`g ∈ GL(V_𝔸)`, is absolutely summable over `V`.** -/
theorem summable_norm_fourierIntegral_pairingContragredient_one_tmul (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    Summable fun v : V ↦ ‖VectorFourier.fourierIntegral (adeleAddChar K)
      (adeleTensorSelfDualHaar K V) (B.baseChange 𝔸[K]) f
      ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g
        (1 ⊗ₜ v))‖ := by
  have h := (summable_norm_fourierIntegral_one_tmul hB
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)).mul_left
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)
  refine h.congr fun v ↦ ?_
  rw [fourierIntegral_comp_linearEquiv_baseChange hB, norm_smul, norm_inv, Real.norm_eq_abs,
    NNReal.abs_eq, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 (Units.ne_zero _))]

/-- **Dilated Poisson summation on `V_𝔸`.** For a nondegenerate bilinear form `B` on `V`,
`f ∈ S(V_𝔸)` with transform `f̂` for `ψ (B_𝔸 (·, ·))` and the self-dual measure, and an `𝔸`-linear
automorphism `g` of `V_𝔸`,
`∑_{v ∈ V} f (g (1 ⊗ v)) = |det g|_𝔸⁻¹ ∑_{v ∈ V} f̂ (g^* (1 ⊗ v))`, where `g^*` is the
contragredient of `g` for `B_𝔸`: `B_𝔸 (g x) (g^* y) = B_𝔸 x y`, so `g^*` is the inverse of the
adjoint of `g`. Both series converge absolutely (`summable_norm_comp_linearEquiv_one_tmul`,
`summable_norm_fourierIntegral_pairingContragredient_one_tmul`). -/
theorem tsum_comp_linearEquiv_one_tmul (hB : B.Nondegenerate) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) :
    ∑' v : V, f (g (1 ⊗ₜ v)) =
      ((ideleNorm (LinearEquiv.det g) : ℝ≥0) : ℝ)⁻¹ •
        ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f
          ((B.baseChange 𝔸[K]).pairingContragredient (B.bijective_flip_baseChange hB) g
            (1 ⊗ₜ v)) := by
  have h := tsum_fourierIntegral_one_tmul hB
    ((comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff g).2 hf)
  simp only [fourierIntegral_comp_linearEquiv_baseChange hB, comp_apply] at h
  rw [← h, tsum_const_smul'']

/-- Multiplication by a unit `a` on a free module of rank `n` has determinant `aⁿ` (in infinite
rank both sides are `1`). -/
private theorem det_smulOfUnit {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] (a : Rˣ) :
    LinearEquiv.det (LinearEquiv.smulOfUnit a : M ≃ₗ[R] M) = a ^ finrank R M := by
  ext
  have h : (LinearEquiv.smulOfUnit a : M ≃ₗ[R] M).toLinearMap = (a : R) • LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [LinearEquiv.coe_det, h, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Units.val_pow_eq_pow_val]

/-- **Dilated Poisson summation on `V_𝔸` for an idele acting by scalars.** For a nondegenerate
bilinear form `B` on `V`, `f ∈ S(V_𝔸)` and an idele `a`,
`∑_{v ∈ V} f (a ⊗ v) = |a|_𝔸^(-dim V) ∑_{v ∈ V} f̂ (a⁻¹ ⊗ v)`. -/
theorem tsum_tmul_eq_tsum_fourierIntegral_inv_tmul (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) (a : IdeleGroup (𝓞 K) K) :
    ∑' v : V, f ((a : 𝔸[K]) ⊗ₜ v) =
      ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ ^ finrank K V •
        ∑' v : V, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f ((a⁻¹ : IdeleGroup (𝓞 K) K) ⊗ₜ v) := by
  -- `𝔸` is nontrivial, hence has the strong rank condition, so `dim_𝔸 V_𝔸 = dim_K V`; the instance
  -- `nontrivial_adeleRing` sits in the heavier `Adeles.PontryaginDual`.
  have : Nontrivial 𝔸[K] := inferInstanceAs (Nontrivial (InfiniteAdeleRing K × _))
  have h := tsum_comp_linearEquiv_one_tmul hB hf (LinearEquiv.smulOfUnit a)
  rw [LinearMap.pairingContragredient_smulOfUnit _ (B.bijective_flip_baseChange hB), det_smulOfUnit,
    map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow, ← inv_pow, finrank_baseChange] at h
  simpa only [LinearEquiv.smulOfUnit_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using h

end TauCeti.GlobalNumberFields
