/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent

/-!
# The identity component of a parabolic subgroup

The identity component of a parabolic subgroup of an affine group of finite type over a field is
again a parabolic subgroup (`TauCeti.HopfIdeal.IsParabolic.identityComponent`), because Borel
subgroups are connected. The ambient group need not be connected.

It follows that a parabolic subgroup `P(λ)` of a smooth affine group `G`, for a cocharacter `λ` of
the identity component `G°`, gives a parabolic subgroup `P(λ)` of `G°`
(`BialgHom.isParabolic_parabolicDefiningHopfIdeal_of_comp_mkBialgHom`).

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter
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

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Let `λ` be a cocharacter of the identity component `G°` of `G`. If the subgroup `P(λ)` of `G` is
parabolic, then so is the subgroup `P(λ)` of `G°`. -/
theorem isParabolic_parabolicDefiningHopfIdeal_of_comp_mkBialgHom [Algebra.Smooth k H]
    {l : H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal →ₐc[k]
      LaurentPolynomial k}
    (hl : HopfIdeal.IsParabolic k (.of k H)
      (parabolicDefiningHopfIdeal (l.comp (Bialgebra.Quotient.mkBialgHom _)))) :
    HopfIdeal.IsParabolic k (.of k _) (parabolicDefiningHopfIdeal l) := by
  have hsmooth : Algebra.Smooth k
      (H ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).toIdeal) :=
    FiniteTypeCommHopfAlgCat.smooth_identityComponent (.of k H)
  set P := parabolicDefiningHopfIdeal (l.comp (Bialgebra.Quotient.mkBialgHom _))
  have hconn := (HopfIdeal.geometricallyConnected_identityComponent (H := .of k H) P).connectedSpace
  -- `P(λ)°` is a parabolic subgroup of `G` contained in `G°`, and it is contained in `P(λ) ∩ G°`
  have hle : HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) ≤
      HopfIdeal.identityComponent (H := .of k H) P :=
    (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
      (CommHopfAlgCat.mkQuotient (.of k H) _).hom).trans_eq (CommHopfAlgCat.mkQuotient_ker _ _)
  refine ((HopfIdeal.IsParabolic.identityComponent (H := .of k H) hl).map_of_le hle).of_le ?_
    ((smoothCommHopfAlgProperty_iff _).2 (smooth_quotient_parabolicDefiningHopfIdeal _))
  rw [parabolicDefiningHopfIdeal_eq_map_of_surjective _
    (Bialgebra.Quotient.mkBialgHom_surjective _)]
  exact HopfIdeal.map_mono _ (HopfIdeal.le_identityComponent (H := .of k H) _)

end BialgHom
