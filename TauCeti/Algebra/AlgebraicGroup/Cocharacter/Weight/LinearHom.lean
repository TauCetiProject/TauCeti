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

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R)
variable (W V : Type*) [AddCommMonoid W] [Module R W] [Comodule R H W] [Module.Finite R W]
  [Module.Projective R W] [AddCommMonoid V] [Module R V] [Comodule R H V]

attribute [local instance] Comodule.dual Comodule.tensor Comodule.linearHom

/-- If every weight of `W` is at least `c` and every weight of `V` is less than `c + d`, then every
weight of `Hom_R(W, V)` is less than `d`. -/
theorem weightFiltration_linearHom_eq_bot {c d : ℤ} (hW : l.weightFiltration W c = ⊤)
    (hV : l.weightFiltration V (c + d) = ⊥) : l.weightFiltration (W →ₗ[R] V) d = ⊥ := by
  let f := Hom.dualTensorToLinearHom (R := R) (H := H) (M := W) (N := V)
  have hf : Function.Surjective f := Hom.dualTensorToLinearHom_surjective
  have hdual : l.weightFiltration (Module.Dual R W) (-c + 1) = ⊥ := by
    rw [weightFiltration_dual, show 1 - (-c + 1) = c by ring, hW, Submodule.dualAnnihilator_top]
  have h := l.weightFiltration_tensor_eq_bot hdual hV
  rw [neg_add_cancel_left] at h
  rw [l.weightFiltration_eq_map_of_surjective f hf, h, Submodule.map_bot]

end BialgHom
