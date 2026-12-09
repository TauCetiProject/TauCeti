/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Place
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Places

/-!
# The Fourier transform of products over the places on `V_𝔸`

Let `K` be a number field and `V_𝔸 = 𝔸_K ⊗[K] V` an adelic vector space with a nondegenerate
bilinear form `B`, a basis `b` of `V` and its `B`-dual basis `c`, indexed by a finite type `ι`. For
a Schwartz function `φ` on `K_∞^ι` and local functions `f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for
all but finitely many finite places `v`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual
measure takes `φ ⊗ ∏ᶠ v, f_v` read in the coordinates of `c` to
`mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v` read in the coordinates of `b`
(`fourierIntegral_baseChange_adelePiTensor_finprod`), where `𝓕_v` is the self-dual transform on
`K_v^ι` (`adicCompletionPiSelfDualFourier`). This combines the statement on `𝔸_K^ι`
(`adelePiFourier_adelePiTensor_finprod`) with the comparison of the two transforms
(`fourierIntegral_baseChange_eq_adelePiFourier`).

The same statement holds with intrinsic local factors. The component `x_v ∈ K_v ⊗[K] V` of
`x ∈ V_𝔸` at a finite place `v` is `adeleTensorProj K V v x`, and its coordinates in `b_v` are the
`v`-components of the coordinates of `x` in `b_𝔸`
(`Module.Basis.repr_baseChange_adeleTensorProj`, in
`TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Place`). For
`f_v : K_v ⊗[K] V → ℂ` equal to the indicator of the `𝒪_v`-span of `c` for all but finitely many
`v`, the transform of `x ↦ φ (c-coordinates of x_∞) · ∏ᶠ v, f_v (x_v)` is
`y ↦ (∏ᶠ v, |det G_b|_v^(1/2)) · mixedPiFourier K ι φ (b-coordinates of y_∞) · ∏ᶠ v, 𝓕_v f_v (y_v)`,
with `G_b` the Gram matrix of `B` in `b` and `𝓕_v` the self-dual transform on `K_v ⊗[K] V` for
`ψ_v (B_v (·, ·))` (`adicCompletionTensorSelfDualFourier`)
(`fourierIntegral_baseChange_finprod_adeleTensorProj`). The local factors are compared with the
coordinate ones by `adicCompletionTensorSelfDualFourier_comp_equivFun_symm`.

## Main results

* `TauCeti.GlobalNumberFields.fourierIntegral_baseChange_adelePiTensor_finprod`: the transform on
  `V_𝔸` of a product over all places, in the coordinates of a basis and its dual basis.
* `TauCeti.GlobalNumberFields.fourierIntegral_baseChange_finprod_adeleTensorProj`: the transform on
  `V_𝔸` of a product over all places with local factors on `K_v ⊗[K] V`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module NumberField
  NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing TensorProduct nonZeroDivisors

namespace Module.Basis

variable {K : Type*} [Field K] [NumberField K]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Local factors at almost all places in coordinates**: if `f_v` is the indicator of the
`𝒪_v`-span of the basis `c_v` of `K_v ⊗[K] V` for all but finitely many `v`, then `f_v` read in the
coordinates of `c_v` is the indicator of `𝒪_v^κ` for all but finitely many `v`. -/
private theorem eventually_comp_equivFun_symm_eq_indicator {κ : Type*} [Finite κ] (c : Basis κ K V)
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = ((c.baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    ∀ᶠ v in cofinite, f v ∘ (c.baseChange (v.adicCompletion K)).equivFun.symm =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
  filter_upwards [hf] with v hv
  funext t
  rw [comp_apply, hv, indicator_image (c.baseChange (v.adicCompletion K)).equivFun.symm.injective,
    Pi.one_comp]

end Module.Basis

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

variable {V : Type*} [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

open scoped Classical in
/-- **The local factor at `y_v` in coordinates**: for a nondegenerate `B`, a basis `b` of `V` and
its `B`-dual basis `c`, the self-dual transform on `K_v^ι` of `f` read in the coordinates of `c`,
at the `v`-components of the `b_𝔸`-coordinates of `y ∈ V_𝔸`, is `|det G_b|_v^(1/2)` times the
self-dual transform of `f` on `K_v ⊗[K] V` at `y_v`. -/
private theorem adicCompletionPiSelfDualFourier_comp_equivFun_symm_adeleTensorProj
    (hB : B.Nondegenerate) (b : Basis ι K V) (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [MeasurableSpace (v.adicCompletion K ⊗[K] V)] [BorelSpace (v.adicCompletion K ⊗[K] V)]
    (f : v.adicCompletion K ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    adicCompletionPiSelfDualFourier K ι v
        (f ∘ ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm)
        (fun i ↦ ((b.baseChange 𝔸[K]).equivFun y i).2 v) =
      (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ) *
        adicCompletionTensorSelfDualFourier K B v f (adeleTensorProj K V v y) := by
  have hr : (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
      (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ) ≠ 0 := by
    have h := (hB.baseChange (v.adicCompletion K)).sqrt_normalizedAbsoluteValue_det_toMatrix_ne_zero
      (b.baseChange (v.adicCompletion K))
    rw [LinearMap.BilinForm.det_toMatrix_baseChange] at h
    exact NNReal.coe_ne_zero.2 h
  have h := congrFun (adicCompletionTensorSelfDualFourier_comp_equivFun_symm hB b v f)
    fun i ↦ ((b.baseChange 𝔸[K]).equivFun y i).2 v
  rw [comp_apply, ← Basis.adeleTensorProj_eq_equivFun_symm, Pi.smul_apply] at h
  rw [← Complex.real_smul]
  exact ((eq_inv_smul_iff₀ hr).mp h).symm

open scoped Classical in
/-- **The intrinsic local transforms at `y_v` are almost all `1`**: for a nondegenerate `B`, a
basis `b` of `V` with `B`-dual basis `c`, `f_v` the indicator of the `𝒪_v`-span of `c` for all but
finitely many `v`, and `y ∈ V_𝔸`, the values `𝓕_v f_v (y_v)` of the self-dual transforms on
`K_v ⊗[K] V` are `1` for all but finitely many `v`. -/
theorem hasFiniteMulSupport_adicCompletionTensorSelfDualFourier_adeleTensorProj
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    {κ : Type*} [Finite κ] (hB : B.Nondegenerate) (b : Basis κ K V)
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v =
      (((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1)
    (y : 𝔸[K] ⊗[K] V) :
    HasFiniteMulSupport fun v ↦
      adicCompletionTensorSelfDualFourier K B v (f v) (adeleTensorProj K V v y) := by
  have := Fintype.ofFinite κ
  refine hasFiniteMulSupport_iff_eventually_eq_one.2 ?_
  filter_upwards [eventually_adicCompletionTensorSelfDualFourier_comp_equivFun_symm hB b,
    eventually_adicCompletionPiSelfDualFourier_eq_indicator
      (Basis.eventually_comp_equivFun_symm_eq_indicator _ hf),
    eventually_all.2 fun i ↦
      ((b.baseChange 𝔸[K]).equivFun y i).2.cofinite_mem_adicCompletionIntegers] with v hv hFv hyv
  have h := congrFun (hv (f v)) fun i ↦ ((b.baseChange 𝔸[K]).equivFun y i).2 v
  rw [comp_apply, ← Basis.adeleTensorProj_eq_equivFun_symm, hFv, indicator_of_mem fun i _ ↦ hyv i,
    Pi.one_apply] at h
  exact h

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

open scoped Classical in
/-- **The transform on `V_𝔸` of a product over all places.** Let `B` be a nondegenerate bilinear
form on `V`, `b` a basis of `V` and `c` its `B`-dual basis. For a Schwartz function `φ` on `K_∞^ι`
and `f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for all but finitely many finite places `v`, the
transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure of `φ ⊗ ∏ᶠ v, f_v` read in the coordinates
of `c` is `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v` read in the coordinates of `b`, where `𝓕_v` is the
self-dual transform on `K_v^ι`. -/
theorem fourierIntegral_baseChange_adelePiTensor_finprod (hB : B.Nondegenerate) (b : Basis ι K V)
    (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        ((adelePiTensor K φ fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) ∘
          ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun) =
      (adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
          ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v) ∘
        (b.baseChange 𝔸[K]).equivFun := by
  funext y
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, comp_apply,
    ← adelePiFourier_adelePiTensor_finprod φ hf]
  refine congrFun (congrArg _ (funext fun x ↦ ?_)) _
  rw [comp_apply, comp_apply, LinearEquiv.apply_symm_apply]

open scoped Classical in
/-- **The transform on `V_𝔸` of a product of local factors on `K_v ⊗[K] V`.** Let `B` be a
nondegenerate bilinear form on `V`, `b` a basis of `V`, `c` its `B`-dual basis and `G_b` the Gram
matrix of `B` in `b`. Let `φ` be a Schwartz function on `K_∞^ι` and `f_v : K_v ⊗[K] V → ℂ` with
`f_v` the indicator of the `𝒪_v`-span of `c` for all but finitely many finite places `v`. Then the
transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure of
`x ↦ φ (c-coordinates of x_∞) · ∏ᶠ v, f_v (x_v)` is
`y ↦ (∏ᶠ v, |det G_b|_v^(1/2)) · mixedPiFourier K ι φ (b-coordinates of y_∞) · ∏ᶠ v, 𝓕_v f_v (y_v)`,
where `𝓕_v` is the self-dual transform on `K_v ⊗[K] V` for `ψ_v (B_v (·, ·))`. -/
theorem fourierIntegral_baseChange_finprod_adeleTensorProj
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    (hB : B.Nondegenerate) (b : Basis ι K V) (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K ⊗[K] V → ℂ}
    (hf : ∀ᶠ v in cofinite, f v =
      (((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm ''
        univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (fun x ↦ φ (fun i ↦ eMixed (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i).1) *
          ∏ᶠ v, f v (adeleTensorProj K V v x)) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ)) •
        fun y ↦ mixedPiFourier K ι φ (fun i ↦ eMixed ((b.baseChange 𝔸[K]).equivFun y i).1) *
          ∏ᶠ v, adicCompletionTensorSelfDualFourier K B v (f v) (adeleTensorProj K V v y) := by
  set r : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ NNReal.sqrt (normalizedAbsoluteValue
    (v.adicCompletion K) (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det))
  have hr : ∀ᶠ v in cofinite, r v = 1 :=
    (eventually_normalizedAbsoluteValue_det_toMatrix_eq_one hB b).mono fun v hv ↦ by
      simp only [r]
      rw [hv]
      simp
  have hrfin' : HasFiniteMulSupport fun v ↦ (r v : ℂ) :=
    hasFiniteMulSupport_iff_eventually_eq_one.2 (hr.mono fun v hv ↦ by rw [hv, Complex.ofReal_one])
  -- read the function in the coordinates of `c` and apply the coordinate statement
  have hfun : (fun x ↦ φ (fun i ↦ eMixed (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i).1) *
        ∏ᶠ v, f v (adeleTensorProj K V v x)) =
      (adelePiTensor K φ fun x ↦ ∏ᶠ v, (f v ∘
        ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm) fun i ↦ x i v) ∘
        ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun := by
    funext x
    simp only [comp_apply, adelePiTensor_apply, ← Basis.adeleTensorProj_eq_equivFun_symm]
  rw [hfun, fourierIntegral_baseChange_adelePiTensor_finprod hB b φ
    (Basis.eventually_comp_equivFun_symm_eq_indicator _ hf)]
  funext y
  simp only [comp_apply, adelePiTensor_apply,
    adicCompletionPiSelfDualFourier_comp_equivFun_symm_adeleTensorProj, Pi.smul_apply,
    Complex.real_smul]
  -- the coercion `ℝ → ℂ` is the ring homomorphism `Complex.ofRealHom`, so it commutes with `∏ᶠ`
  have hcoe : ((∏ᶠ v, r v : ℝ) : ℂ) = ∏ᶠ v, (r v : ℂ) :=
    map_finprod Complex.ofRealHom (hasFiniteMulSupport_iff_eventually_eq_one.2 hr)
  rw [finprod_mul_distrib hrfin'
    (hasFiniteMulSupport_adicCompletionTensorSelfDualFourier_adeleTensorProj hB b hf y), hcoe]
  ring

end TauCeti.GlobalNumberFields
