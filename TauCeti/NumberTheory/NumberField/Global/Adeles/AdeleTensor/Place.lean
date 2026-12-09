/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Place

/-!
# The component of `V_𝔸` at a finite place

Let `K` be a number field with adele ring `𝔸_K` and let `V` be a `K`-vector space. For a finite
place `v` of `K`, the projection `𝔸_K → K_v`, `a ↦ a_v`, is a continuous `K`-algebra homomorphism
(`TauCeti.GlobalNumberFields.adeleRingProj`, in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Place`).
Tensoring it with `V` gives the component map
`V_𝔸 = 𝔸_K ⊗[K] V → K_v ⊗[K] V`, `x ↦ x_v` (`TauCeti.GlobalNumberFields.adeleTensorProj`). It
is compatible with the `𝔸_K`-action, `(a • x)_v = a_v • x_v`, and in the coordinates of a basis `b`
of `V` it takes the coordinates of `x` in `b_𝔸` to their `v`-components.

## Main definitions and results

* `TauCeti.GlobalNumberFields.adeleTensorProj`: the component map `V_𝔸 → K_v ⊗[K] V`.
* `IsDedekindDomain.HeightOneSpectrum.adeleTensorProj_smul`: compatibility with the `𝔸_K`-action.
* `Module.Basis.repr_baseChange_adeleTensorProj`, `Module.Basis.adeleTensorProj_eq_equivFun_symm`:
  the component at `v` in coordinates.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

variable {V : Type*} [AddCommGroup V] [Module K V]

variable (K V) in
/-- **The component at a finite place** of `V_𝔸 = 𝔸_K ⊗[K] V`: the `K`-linear map
`V_𝔸 → K_v ⊗[K] V`, `x ↦ x_v`, obtained by tensoring the projection `𝔸_K → K_v`
(`adeleRingProj`) with `V`. -/
def adeleTensorProj (v : HeightOneSpectrum (𝓞 K)) : 𝔸[K] ⊗[K] V →ₗ[K] v.adicCompletion K ⊗[K] V :=
  (adeleRingProj K v).toAlgHom.toLinearMap.rTensor V

end TauCeti.GlobalNumberFields

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

variable {V : Type*} [AddCommGroup V] [Module K V]

@[simp]
theorem adeleTensorProj_tmul (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) (x : V) :
    adeleTensorProj K V v (a ⊗ₜ x) = a.2 v ⊗ₜ x := by
  simp [adeleTensorProj]

/-- **The component at `v` of an `𝔸_K`-multiple**: `(a • x)_v = a_v • x_v` for `a ∈ 𝔸_K` and
`x ∈ V_𝔸`. -/
@[simp]
theorem adeleTensorProj_smul (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorProj K V v (a • x) = a.2 v • adeleTensorProj K V v x := by
  simp [adeleTensorProj, AlgHom.rTensor_toLinearMap_apply_smul]

end IsDedekindDomain.HeightOneSpectrum

namespace Module.Basis

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **Coordinates of the component at `v`**: for a basis `b` of `V`, the coordinates of `x_v` in
the basis `b_v` of `K_v ⊗[K] V` are the `v`-components of the coordinates of `x` in the basis
`b_𝔸` of `V_𝔸`. -/
@[simp]
theorem repr_baseChange_adeleTensorProj {κ : Type*} (b : Basis κ K V)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝔸[K] ⊗[K] V) (i : κ) :
    (b.baseChange (v.adicCompletion K)).repr (adeleTensorProj K V v x) i =
      ((b.baseChange 𝔸[K]).repr x i).2 v := by
  rw [← adeleRingProj_apply, ← ContinuousAlgHom.coe_coe, ← AlgHom.toLinearMap_apply,
    Basis.map_baseChange_repr, adeleTensorProj, LinearMap.rTensor_def]

/-- **The component at `v` in coordinates**: for a basis `b` of `V`, `x_v` is the point of
`K_v ⊗[K] V` whose `b_v`-coordinates are the `v`-components of the `b_𝔸`-coordinates of `x`. -/
theorem adeleTensorProj_eq_equivFun_symm {κ : Type*} [Finite κ] (b : Basis κ K V)
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝔸[K] ⊗[K] V) :
    adeleTensorProj K V v x =
      (b.baseChange (v.adicCompletion K)).equivFun.symm
        fun i ↦ ((b.baseChange 𝔸[K]).equivFun x i).2 v := by
  rw [LinearEquiv.eq_symm_apply]
  funext i
  rw [Basis.equivFun_apply, Basis.equivFun_apply, repr_baseChange_adeleTensorProj]

end Module.Basis
