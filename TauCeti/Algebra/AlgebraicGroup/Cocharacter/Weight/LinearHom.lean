/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Dual
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct

/-!
# Weights of a cocharacter on linear maps

Let `l` be a cocharacter of an affine group and let `W` and `V` be representations, with `W` finite
and projective over the base. A linear map `W → V` of weight `n` sends a vector of weight `i` to a
vector of weight `i + n`. So if every weight of `W` is at least `c` and every weight of `V` is less
than `c + d`, then every weight of `Hom_R(W, V)` is less than `d`.

## Main results

* `BialgHom.weightFiltration_linearHom_eq_bot`: if `Fᶜ W = W` and `F^(c + d) V = 0`, then
  `Fᵈ Hom_R(W, V) = 0`.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, §4.1.
-/

public section

open TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)
variable (W V : Type*) [AddCommGroup W] [Module R W] [Comodule R H W] [Module.Finite R W]
  [Module.Projective R W] [AddCommGroup V] [Module R V] [Comodule R H V]

attribute [local instance] Comodule.dual Comodule.tensor Comodule.linearHom

/-- If every weight of `W` is at least `c` and every weight of `V` is less than `c + d`, then every
weight of `Hom_R(W, V)` is less than `d`. -/
theorem weightFiltration_linearHom_eq_bot {c d : ℤ} (hW : l.weightFiltration W c = ⊤)
    (hV : l.weightFiltration V (c + d) = ⊥) : l.weightFiltration (W →ₗ[R] V) d = ⊥ := by
  let f : Hom R H (Module.Dual R W ⊗[R] V) (W →ₗ[R] V) :=
    { toLinearMap := dualTensorHom R W V
      map_coact := LinearMap.ext fun x ↦ by
        obtain ⟨g, rfl⟩ := (dualTensorHomEquiv R W V).symm.surjective x
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← toLinearMap_dualTensorHomEquiv,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, linearHom_coact,
          toLinearMap_dualTensorHomEquiv] }
  have hf : Function.Surjective f := fun g ↦
    ⟨(dualTensorHomEquiv R W V).symm g, (LinearMap.congr_fun
      toLinearMap_dualTensorHomEquiv.symm _).trans (LinearEquiv.apply_symm_apply _ g)⟩
  rw [l.weightFiltration_eq_map_of_surjective f hf, weightFiltration_tensor_eq_iSup,
    ← le_bot_iff, ← Submodule.map_bot f.toLinearMap]
  refine Submodule.map_mono (iSup_le fun i ↦ Submodule.map₂_le.mpr fun φ hφ v hv ↦ ?_)
  rcases le_or_gt (1 - i) c with hi | hi
  · have h := l.weightFiltration_antitone W hi
    rw [hW, top_le_iff] at h
    rw [weightFiltration_dual, h, Submodule.dualAnnihilator_top, Submodule.mem_bot] at hφ
    rw [hφ, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · have h := l.weightFiltration_antitone V (show c + d ≤ d - i by omega) hv
    rw [hV, Submodule.mem_bot] at h
    rw [h, map_zero]
    exact Submodule.zero_mem _

end BialgHom
