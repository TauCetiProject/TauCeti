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
  have := ((isBorelOverAlgClosed_iff ..).mp hJ).2.prop.geometricallyConnected.connectedSpace
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient _ J)) := this
  -- Let `P` be cut out by `I`. The inclusion `φ` of the Borel subgroup in the geometric fibre
  -- of `P` factors through the identity component, whose formation commutes with base change.
  let φ := (CommHopfAlgCat.quotientBaseChangeIso (K := K) I).inv ≫
    CommHopfAlgCat.quotientMapOfLe _ hIJ
  have hφ : CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient H.obj I) ≫ φ =
      CommHopfAlgCat.mkQuotient _ J := by
    rw [← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
  rw [← toIdeal_le_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  have h1 := CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal (K := K)
    ((mem_identityComponent I x).mp hx)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal] at h1
  have h2 := HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker φ.hom (mem_toIdeal.mpr h1)
  have h3 := congrArg (·.hom ((1 : K) ⊗ₜ[k] x)) hφ
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul] at h3
  exact mem_toIdeal.mpr ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ J _).mp (h3.symm.trans h2))

end TauCeti.HopfIdeal
