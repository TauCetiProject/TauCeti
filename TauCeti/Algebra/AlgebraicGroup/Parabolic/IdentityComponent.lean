/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent

/-!
# The identity component of a parabolic subgroup

The identity component of a parabolic subgroup of an affine group of finite type over a field is
again a parabolic subgroup (`TauCeti.HopfIdeal.IsParabolic.identityComponent`), because Borel
subgroups are connected. The ambient group need not be connected.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}

/-- The identity component of a parabolic subgroup of an affine group of finite type is a parabolic
subgroup. -/
theorem IsParabolic.identityComponent (hI : IsParabolic k H.obj I) :
    IsParabolic k H.obj I.identityComponent := by
  let K := AlgebraicClosure k
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  have : Algebra.Smooth k (CommHopfAlgCat.quotient H.obj I) :=
    (smoothCommHopfAlgProperty_iff _).mp hI.smooth
  refine (isParabolic_iff k _ _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mpr I.smooth_identityComponent, J, hJ, ?_⟩
  -- Let `P` be cut out by `I`. The inclusion `φ` of the Borel subgroup in the geometric fibre of
  -- `P` factors through the identity component, because Borel subgroups are connected.
  have hker : (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).toIdeal ≤
      RingHom.ker (CommHopfAlgCat.mkQuotient _ J).hom.toAlgHom.toRingHom :=
    (toIdeal_le_toIdeal.mpr hIJ).trans_eq (CommHopfAlgCat.mkQuotient_ker _ J).symm
  let φ := CommHopfAlgCat.baseChangeLiftQuotient I (CommHopfAlgCat.mkQuotient _ J) hker
  have hφ (x : H) : φ.hom ((1 : K) ⊗ₜ[k] (CommHopfAlgCat.mkQuotient H.obj I).hom x) =
      (CommHopfAlgCat.mkQuotient _ J).hom ((1 : K) ⊗ₜ[k] x) := by
    rw [← CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient I _ hker,
      CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul]
  rw [← toIdeal_le_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  exact mem_toIdeal.mpr ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ J _).mp ((hφ x).symm.trans
    (CommHopfAlgCat.apply_one_tmul_eq_zero_of_mem_identityComponentHopfIdeal
      ((isBorelOverAlgClosed_iff ..).mp hJ).2.prop.geometricallyConnected φ
      ((mem_identityComponent I x).mp hx))))

end TauCeti.HopfIdeal
