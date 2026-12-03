/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import Mathlib.RingTheory.TotallySplit
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.RingTheory.Unramified.Field

/-!
# Centers under isogenies with reduced kernel

For an isogeny from a geometrically connected affine group with reduced kernel over a field,
the inverse image of the target center is the source center. After extension to the algebraic
closure, the kernel is finite split. The commutator of a point in the inverse image with the
generic source point takes values in that kernel. Relative constancy along the connected source
makes the commutator equal to its specialization at the identity, where it is trivial.

Consequently, if the kernel is the full source center, the target is centerless.
In characteristic zero the reducedness of the kernel follows from Cartier's theorem.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§12 and 21.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v
variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}

/-- Over an algebraically closed field, the inverse image of the center under a homomorphism
with finite split kernel and connected source is central. -/
theorem isCentral_map_centerDefiningIdeal_of_finiteSplit_kernel [IsAlgClosed k] (f : H ⟶ K)
    [PreconnectedSpace (PrimeSpectrum K)]
    [Algebra.IsFiniteSplit k (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    ((centerDefiningIdeal H).map f.hom).IsCentral := by
  rw [isCentral_iff_forall_isCentralPoint]
  intro A t ht
  have hc : HopfAlgebra.IsCentralPoint (BialgHom.mapDomain f.hom t) :=
    (mem_centerPointsSubgroup_iff H A _).mp
      ((mem_quotientPointsSubgroup_map_iff f _ A t).mp ht)
  let j : A →ₐ[k] A ⊗[k] K := Algebra.TensorProduct.includeLeft
  let u := toConv (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K)
  let x := AlgHom.mapValue j t
  -- This commutator lands in the kernel because the image of the given point is central.
  let p := (x * u) * (u * x)⁻¹
  let V := CommAlgCat.of k (A ⊗[k] K)
  have hcomm : Commute (BialgHom.mapDomain f.hom x) (BialgHom.mapDomain f.hom u) := by
    have he := DFunLike.congr_fun (BialgHom.mapValue_mapDomain f.hom j) t
    simp only [MonoidHom.comp_apply] at he
    rw [show BialgHom.mapDomain f.hom x = AlgHom.mapValue j (BialgHom.mapDomain f.hom t)
      from he]
    exact (HopfAlgebra.isCentralPoint_def _).mp hc j _
  have hp : p ∈ quotientPointsSubgroup K (kernelHopfIdeal f) V := by
    apply (mapPointsFunctor_app_eq_one_iff f V p).mp
    rw [← BialgHom.mapDomain_apply]
    simp only [p, map_mul, map_inv, hcomm.eq, mul_inv_cancel]
  let q := (liftQuotientPoint K (kernelHopfIdeal f) V p
    ((mem_quotientPointsSubgroup_iff _ _ _ _).mp hp)).ofConv
  have hq (z : K) : q (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal z) = p.ofConv z :=
    liftQuotientPoint_mk _ _ V p _ z
  let e := Algebra.TensorProduct.productMap (AlgHom.id k A)
    ((Algebra.ofId k A).comp (Bialgebra.counitAlgHom k K))
  have hej : e.comp j = AlgHom.id k A := by ext a; simp [e, j]
  have heu : AlgHom.mapValue e u = 1 := by
    apply ofConv_injective
    ext z
    simp [e, u, AlgHom.mapValue_apply, AlgHom.convOne_apply]
  have hep : AlgHom.mapValue e p = 1 := by
    simp only [p, map_mul, map_inv, heu, mul_one, one_mul, mul_inv_cancel]
  -- Specialization at the identity agrees with the identity map on the coefficient ring.
  have hrel := q.comp_eq_of_finiteSplit_of_comp_includeLeft_eq
    (AlgHom.id k _) (j.comp e) (by
      change (AlgHom.id k _).comp j = (j.comp e).comp j
      rw [AlgHom.id_comp, AlgHom.comp_assoc, hej, AlgHom.comp_id])
  have hpone : p = 1 := by
    apply ofConv_injective
    ext z
    have hz := AlgHom.congr_fun hrel (Ideal.Quotient.mkₐ k (kernelHopfIdeal f).toIdeal z)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hq] at hz
    have h1 := congrArg (fun a : WithConv (K →ₐ[k] A) ↦ j (a.ofConv z)) hep
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at h1
    simpa [AlgHom.convOne_apply] using hz.trans h1
  exact (HopfAlgebra.isCentralPoint_iff_commute_includeRight t).mpr (mul_inv_eq_one.mp hpone)

/-- An isogeny from a geometrically connected group with reduced kernel pulls the target
center back to the full source center, over any field. -/
theorem IsIsogeny.map_centerDefiningIdeal_eq_of_reduced_kernel {f : H ⟶ K} (hf : IsIsogeny f)
    (hK : geometricallyConnectedCommHopfAlgProperty k K)
    [IsReduced (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    (centerDefiningIdeal H).map f.hom = centerDefiningIdeal K := by
  refine le_antisymm (HopfIdeal.map_le_iff.mpr fun _ hx ↦
    HopfIdeal.mem_comap.mp (centerDefiningIdeal_le_comap f hf.injective hx)) ?_
  apply (centerDefiningIdeal_le_iff K _).mpr
  let S := AlgebraicClosure k
  apply (isCentral_baseChangeHopfIdeal_iff (K := S) _).mp
  rw [baseChangeHopfIdeal_map, baseChangeHopfIdeal_centerDefiningIdeal]
  have := moduleFinite_quotient_kernelHopfIdeal hf.finite
  have := HopfAlgebra.algebraEtale_of_finite_of_isReduced k
    (_root_.CommHopfAlgCat.quotient K (kernelHopfIdeal f))
  let J := baseChangeHopfIdeal (K := S) (kernelHopfIdeal f)
  let Q := _root_.CommHopfAlgCat.quotient (baseChange (K := S) K) J
  let e := quotientBaseChangeIso (K := S) (kernelHopfIdeal f)
  let _ : ConnectedSpace (PrimeSpectrum (baseChange (K := S) K)) :=
    hK.connectedSpace_algebraicClosureBaseChange
  let _ : Module.Finite S Q :=
    Module.Finite.equiv (_root_.CommHopfAlgCat.ofIso e).symm.toLinearEquiv
  let _ : IsReduced Q :=
    isReduced_of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1
  have := HopfAlgebra.algebraEtale_of_finite_of_isReduced S Q
  have : Algebra.IsFiniteSplit S ((baseChange (K := S) K) ⧸
      (kernelHopfIdeal (baseChangeMap (K := S) f)).toIdeal) := by
    rw [← baseChangeHopfIdeal_kernelHopfIdeal]
    exact inferInstanceAs (Algebra.IsFiniteSplit S Q)
  exact isCentral_map_centerDefiningIdeal_of_finiteSplit_kernel _

/-- An isogeny with reduced kernel equal to the center of its geometrically connected
source has centerless target. -/
theorem IsIsogeny.centerDefiningIdeal_eq_augmentation_of_reduced_kernel_eq_center
    {f : H ⟶ K} (hf : IsIsogeny f) (hK : geometricallyConnectedCommHopfAlgProperty k K)
    [IsReduced (K ⧸ (kernelHopfIdeal f).toIdeal)]
    (hker : kernelHopfIdeal f = centerDefiningIdeal K) :
    centerDefiningIdeal H = HopfIdeal.augmentation k H := by
  apply eq_augmentation_of_kernelHopfIdeal_le_map f hf.faithfullyFlat
  rw [hf.map_centerDefiningIdeal_eq_of_reduced_kernel hK, hker]

/-- In characteristic zero an isogeny from a geometrically connected group pulls the
target center back to the full source center. -/
theorem IsIsogeny.map_centerDefiningIdeal_eq [CharZero k] {f : H ⟶ K} (hf : IsIsogeny f)
    (hK : geometricallyConnectedCommHopfAlgProperty k K) :
    (centerDefiningIdeal H).map f.hom = centerDefiningIdeal K := by
  have := hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have := Algebra.FormallyUnramified.isReduced_of_field k (K ⧸ (kernelHopfIdeal f).toIdeal)
  exact hf.map_centerDefiningIdeal_eq_of_reduced_kernel hK

/-- An isogeny in characteristic zero from a geometrically connected group whose kernel
is its full center has centerless target. -/
theorem IsIsogeny.centerDefiningIdeal_eq_augmentation_of_kernel_eq_center [CharZero k]
    {f : H ⟶ K} (hf : IsIsogeny f) (hK : geometricallyConnectedCommHopfAlgProperty k K)
    (hker : kernelHopfIdeal f = centerDefiningIdeal K) :
    centerDefiningIdeal H = HopfIdeal.augmentation k H := by
  apply eq_augmentation_of_kernelHopfIdeal_le_map f hf.faithfullyFlat
  rw [hf.map_centerDefiningIdeal_eq hK, hker]

end TauCeti.CommHopfAlgCat
