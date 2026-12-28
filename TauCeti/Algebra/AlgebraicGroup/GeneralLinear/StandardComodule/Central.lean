/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Central homomorphisms from a diagonalizable group to `GL_n`

Let `L` be a field over a field `E`, and let `ν : D(X) → GL_n` be a homomorphism over `L` from the
diagonalizable group of a commutative monoid `X`. This file proves that `ν` is central exactly when
it has only one weight on the standard representation `Eⁿ` of `GL_n` over `E`, after extension of
scalars to `L`.

## Main results

* `BialgHom.isCentralPoint_iff_exists_weightSpace_standardComodule_eq_top`: a homomorphism to `GL_n`
  is central if and only if it has only one weight on the standard representation.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u w

variable {E L : Type u} [Field E] [Field L] [Algebra E L] {X : Type w} [CommMonoid X] {n : ℕ}

attribute [local instance] Comodule.baseChange standardComodule

/-- **Central homomorphisms `D(X) → GL_n`.** A homomorphism `ν : D(X) → GL_n` over `L` is central if
and only if it has only one weight on the standard representation. For `n = 0` every character is
such a weight. -/
theorem _root_.BialgHom.isCentralPoint_iff_exists_weightSpace_standardComodule_eq_top
    (ν : L ⊗[E] coordinateHopfAlgebra E n →ₐc[L] MonoidAlgebra L X) :
    HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) ↔
      ∃ x, DiagonalizableGroup.weightSpace (L ⊗[E] (Fin n → E)) ν.toCoalgHom x = ⊤ := by
  refine ⟨fun hν ↦ ?_, fun ⟨_, hx⟩ ↦
    ν.isCentralPoint_of_weightSpace_eq_top (isFaithful_standardComodule E n) hx⟩
  let e := TensorProduct.piScalarRight E L L (Fin n)
  rcases subsingleton_or_nontrivial (L ⊗[E] (Fin n → E)) with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := DiagonalizableGroup.exists_weightSpace_ne_bot (L ⊗[E] (Fin n → E))
    ν.toCoalgHom
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp hx
  refine ⟨x, eq_top_iff.mpr fun v _ ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_mem _
  -- `GL_n(L)` preserves the weight space, and it is transitive on nonzero vectors.
  obtain ⟨g, hg⟩ := exists_smul_eq_of_ne_zero (e.map_ne_zero_iff.mpr hw₀)
    (e.map_ne_zero_iff.mpr hv)
  let g' := generalLinearToPoint (R := E) n g
  have hgw : Comodule.endOfPoint (Fin n → E) g'.ofConv w = v := by
    refine e.injective ((LinearMap.congr_fun
      (piScalarRight_comp_endOfPoint E n g') w).trans (Eq.trans ?_ hg))
    simp [g', e, Units.smul_def, Matrix.smul_eq_mulVec]
  -- A central homomorphism is normalized by every point, with trivial action on the characters.
  have h := DiagonalizableGroup.basePointsRepresentation_mem_weightSpace ν
    (AlgHom.baseChangePointsMulEquiv (K := L) g') (MulEquiv.refl X)
    (by rw [hν.comp_pointConjugationAlgHom_eq_self]; ext; simp) hw
  rwa [MulEquiv.refl_apply, Comodule.basePointsRepresentation_baseChangePointsMulEquiv, hgw] at h

end TauCeti.GeneralLinear
