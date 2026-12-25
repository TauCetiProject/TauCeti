/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.TensorIdeal
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map

/-!
# Normal Hopf ideals

A Hopf ideal `I` in a commutative Hopf algebra `H` defines a closed subgroup of the affine
group represented by `H`. This file defines normality of that closed subgroup in Hopf-algebra
coordinates: the ideal is stable under the coordinate morphism of conjugation,

`c♯ : H → H ⊗[R] H`,

with the first tensor factor carrying the conjugating variable. Thus `I` is normal when
`c♯(I) ⊆ H ⊗ I`. It also verifies the pointwise meaning of this condition: over every
commutative value algebra, the subgroup cut out by a normal Hopf ideal is a normal subgroup of
the ambient group of points.

Normal Hopf ideals are closed under arbitrary suprema. Every Hopf ideal has a normal core: the
largest normal Hopf ideal below it. This normal-core API is the Hopf-ideal analogue of Mathlib's
`Subgroup.normalCore` at the level of the ideal lattice. Since the ideal-to-subgroup dictionary is
contravariant, `J.normalCore` cuts out the smallest normal closed subgroup containing the subgroup
cut out by `J`, namely its normal closure.

## Main declarations

* `TauCeti.HopfIdeal.IsNormal`: stability under the coordinate conjugation action.
* `TauCeti.HopfIdeal.isNormal_bot`: the zero Hopf ideal is normal.
* `TauCeti.HopfIdeal.IsNormal.sup`: the supremum of two normal Hopf ideals is normal.
* `TauCeti.HopfIdeal.isNormal_iSup`: arbitrary suprema of normal Hopf ideals are normal.
* `TauCeti.HopfIdeal.normalCore`: the largest normal Hopf ideal below a given Hopf ideal.
* `TauCeti.HopfIdeal.IsNormal.map`: normality is preserved by the image of a Hopf ideal.
* `TauCeti.HopfIdeal.IsNormal.map_includeLeft_sup_map_includeRight`: a product of normal closed
  subgroups is normal.
* `TauCeti.HopfIdeal.IsNormal.comapOfSurjective_of_bijective`: normality is preserved by
  pullback along a bijective bialgebra morphism.
* `TauCeti.CommHopfAlgCat.NormalHopfIdeal`: the normal Hopf ideals, ordered by inclusion.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_normal`: a normal Hopf ideal cuts out a normal
  subgroup on points over every commutative value algebra.

## References

The coordinate criterion is the usual adjoint-coaction characterization of a normal closed subgroup;
see J. S. Milne, *Algebraic Groups* (2017), §3.5 and §10.20.
-/

public section

open WithConv

namespace TauCeti

universe u v v' w

namespace HopfIdeal

variable {R : Type u} {H : Type v}
variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

/-- A Hopf ideal is normal when the coordinate morphism of conjugation carries it into
`H ⊗ I`. The first tensor factor of `HopfAlgebra.conjugationAlgHom` is the conjugating
variable, so the right tensor ideal is the ideal of `G × V(I)`. -/
def IsNormal (I : HopfIdeal R H) : Prop :=
  Ideal.map (HopfAlgebra.conjugationAlgHom (R := R) (H := H)).toRingHom I.toIdeal ≤
    Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal

/-- Normality restated as the defining ideal inclusion. -/
theorem isNormal_def (I : HopfIdeal R H) :
    I.IsNormal ↔
      Ideal.map (HopfAlgebra.conjugationAlgHom (R := R) (H := H)).toRingHom I.toIdeal ≤
        Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal :=
  Iff.rfl

/-- A Hopf ideal is normal exactly when the coordinate conjugation of each of its elements
belongs to `H ⊗ I`. -/
theorem isNormal_iff_conjugation_mem (I : HopfIdeal R H) :
    I.IsNormal ↔ ∀ ⦃x : H⦄, x ∈ I →
      HopfAlgebra.conjugationAlgHom (R := R) (H := H) x ∈
        Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal := by
  rw [isNormal_def, Ideal.map_le_iff_le_comap]
  rfl

/-- The coordinate conjugation of an element of a normal Hopf ideal belongs to `H ⊗ I`. -/
theorem IsNormal.conjugation_mem {I : HopfIdeal R H} (hI : I.IsNormal) {x : H} (hx : x ∈ I) :
    HopfAlgebra.conjugationAlgHom (R := R) (H := H) x ∈
      Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal :=
  (isNormal_iff_conjugation_mem I).mp hI hx

/-- The image of a normal Hopf ideal under a morphism of commutative Hopf algebras is normal.

Contravariantly, pulling a normal closed subgroup back along a morphism of affine group schemes
again gives a normal closed subgroup. -/
theorem IsNormal.map {K : Type w} [CommSemiring K] [HopfAlgebra R K]
    {I : HopfIdeal R H} (hI : I.IsNormal) (f : H →ₐc[R] K) :
    (I.map f).IsNormal := by
  rw [isNormal_def, map_toIdeal, Ideal.map_map]
  have hmap : f.toAlgHom.toRingHom = (f : H →+* K) := by
    ext
    rfl
  rw [← hmap, ← AlgHom.map_tensor_rightTensorIdeal f.toAlgHom f.toAlgHom I.toIdeal]
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap]
  have hnatural := AlgHom.congr_fun
    (HopfAlgebra.tensorProduct_map_comp_conjugationAlgHom f) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at hnatural
  have hnatural' :
      (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom).toRingHom
          (HopfAlgebra.conjugationAlgHom (R := R) (H := H) x) =
        HopfAlgebra.conjugationAlgHom (R := R) (H := K) (f x) :=
    hnatural
  have himage := Ideal.mem_map_of_mem
    (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom).toRingHom
    (hI.conjugation_mem (mem_toIdeal.mp hx))
  rw [hnatural'] at himage
  exact himage

/-- The zero Hopf ideal cuts out the whole affine group, hence is normal. -/
@[simp]
theorem isNormal_bot : (⊥ : HopfIdeal R H).IsNormal := by
  rw [isNormal_def, bot_toIdeal, Ideal.map_bot]
  exact bot_le

/-- An arbitrary supremum of normal Hopf ideals is normal. -/
theorem isNormal_iSup {i : Sort*} {I : i → HopfIdeal R H} (hI : ∀ j, (I j).IsNormal) :
    (⨆ j, I j).IsNormal := by
  rw [isNormal_def, iSup_toIdeal, Ideal.map_iSup, Ideal.rightTensorIdeal_iSup]
  exact iSup_le fun j ↦ le_iSup_of_le j (hI j)

/-- The supremum of two normal Hopf ideals is normal: the intersection of two normal closed
subgroups is normal. -/
theorem IsNormal.sup {I J : HopfIdeal R H} (hI : I.IsNormal) (hJ : J.IsNormal) :
    (I ⊔ J).IsNormal := by
  rw [isNormal_def, sup_toIdeal, Ideal.map_sup, Ideal.rightTensorIdeal_sup]
  exact sup_le_sup hI hJ

/-- A product of normal closed subgroups is normal in the product group: if the Hopf ideals `I`
of `H` and `J` of `K` are normal, so is the Hopf ideal `I ⊗ K + H ⊗ J` of `H ⊗[R] K`. -/
theorem IsNormal.map_includeLeft_sup_map_includeRight {K : Type w} [CommSemiring K]
    [HopfAlgebra R K] {I : HopfIdeal R H} {J : HopfIdeal R K} (hI : I.IsNormal)
    (hJ : J.IsNormal) :
    (I.map (Bialgebra.TensorProduct.includeLeft (H₂ := K)) ⊔
      J.map (Bialgebra.TensorProduct.includeRight (H₁ := H))).IsNormal :=
  (hI.map _).sup (hJ.map _)

/-- The supremum of a set of normal Hopf ideals is normal. -/
theorem isNormal_sSup {s : Set (HopfIdeal R H)} (hs : ∀ I ∈ s, I.IsNormal) :
    (sSup s).IsNormal := by
  rw [sSup_eq_iSup']
  exact isNormal_iSup fun I ↦ hs I I.property

/-- The largest normal Hopf ideal contained in `J`.

Contravariantly, it cuts out the smallest normal closed subgroup containing the subgroup cut out
by `J`, namely its normal closure. -/
noncomputable def normalCore (J : HopfIdeal R H) : HopfIdeal R H :=
  sSup {I | I.IsNormal ∧ I ≤ J}

/-- The normal core is normal. -/
@[simp]
theorem isNormal_normalCore (J : HopfIdeal R H) : J.normalCore.IsNormal :=
  isNormal_sSup fun _ hI ↦ hI.1

/-- The normal core of a Hopf ideal is contained in that ideal. -/
theorem normalCore_le (J : HopfIdeal R H) : J.normalCore ≤ J := by
  rw [normalCore]
  exact sSup_le fun I hI ↦ hI.2

/-- A normal Hopf ideal lies below the normal core of `J` exactly when it lies below `J`. -/
theorem le_normalCore_iff_of_isNormal (I J : HopfIdeal R H) (hI : I.IsNormal) :
    I ≤ J.normalCore ↔ I ≤ J := by
  constructor
  · exact fun h ↦ h.trans J.normalCore_le
  · intro h
    rw [normalCore]
    exact le_sSup ⟨hI, h⟩

/-- The normal-core operator is monotone. -/
theorem normalCore_mono {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    I.normalCore ≤ J.normalCore :=
  (le_normalCore_iff_of_isNormal I.normalCore J (isNormal_normalCore I)).mpr
    (I.normalCore_le.trans hIJ)

/-- A Hopf ideal equals its normal core exactly when it is normal. -/
theorem normalCore_eq_self_iff (J : HopfIdeal R H) : J.normalCore = J ↔ J.IsNormal :=
  ⟨fun h ↦ h ▸ isNormal_normalCore J, fun h ↦
    le_antisymm J.normalCore_le ((le_normalCore_iff_of_isNormal J J h).mpr le_rfl)⟩

/-- Taking the normal core twice has the same effect as taking it once. -/
@[simp]
theorem normalCore_idempotent (J : HopfIdeal R H) : J.normalCore.normalCore = J.normalCore :=
  (normalCore_eq_self_iff J.normalCore).mpr (isNormal_normalCore J)

end HopfIdeal

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R]

/-- The normal Hopf ideals of a commutative Hopf algebra, ordered by inclusion. -/
abbrev NormalHopfIdeal (H : _root_.CommHopfAlgCat.{v} R) : Type v :=
  {I : HopfIdeal R H // I.IsNormal}

/-- A normal Hopf ideal cuts out a normal subgroup of points over every commutative
`R`-algebra. -/
theorem quotientPointsSubgroup_normal (H : _root_.CommHopfAlgCat.{v} R)
    (I : HopfIdeal R H) (hI : I.IsNormal) (A : CommAlgCat.{w} R) :
    (quotientPointsSubgroup H I A).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [← HopfAlgebra.productMap_comp_conjugationAlgHom (R := R) (H := H) g n]
  exact productMap_apply_eq_zero_of_mem_rightTensorIdeal H I A g hn (hI.conjugation_mem hx)

/-- A Hopf ideal is normal if and only if it cuts out a normal subgroup over every
commutative value algebra. -/
theorem isNormal_iff_quotientPointsSubgroup_normal
    (H : _root_.CommHopfAlgCat.{v} R) (I : HopfIdeal R H) :
    I.IsNormal ↔ ∀ A : CommAlgCat.{v} R, (quotientPointsSubgroup H I A).Normal := by
  refine ⟨fun hI A => quotientPointsSubgroup_normal H I hI A, fun hnormal => ?_⟩
  rw [HopfIdeal.isNormal_iff_conjugation_mem]
  intro x hx
  rw [mem_rightTensorIdeal_iff_forall_productMap_apply_eq_zero]
  intro A g n hn
  exact (AlgHom.congr_fun (HopfAlgebra.productMap_comp_conjugationAlgHom g n) x).trans
    ((mem_quotientPointsSubgroup_iff H I A _).mp ((hnormal A).conj_mem n hn g) x hx)

end CommHopfAlgCat

namespace HopfIdeal

variable {R : Type u} [CommRing R]
variable {H : Type v} {K : Type v'} [CommRing H] [CommRing K]
variable [HopfAlgebra R H] [HopfAlgebra R K]

/-- Pulling a normal Hopf ideal back along a bijective bialgebra morphism preserves normality. -/
theorem IsNormal.comapOfSurjective_of_bijective {I : HopfIdeal R K} (hI : I.IsNormal)
    (f : H →ₐc[R] K)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    (I.comapOfSurjective f hsurj).IsNormal := by
  apply (CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal
    (_root_.CommHopfAlgCat.of R H) (I.comapOfSurjective f hsurj)).mpr
  intro A
  let e := BialgEquiv.ofBijective f ⟨hinj, hsurj⟩
  let E := BialgEquiv.mapDomainMulEquiv (A := A) e
  have he : e.toBialgHom = f := by
    ext x
    exact congrFun (BialgEquiv.coe_ofBijective f ⟨hinj, hsurj⟩) x
  have hmem (x) : E x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H)
      (I.comapOfSurjective f hsurj) A ↔
      x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R K) I A := by
    rw [BialgEquiv.mapDomainMulEquiv_apply, he]
    exact f.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff hsurj I A x
  constructor
  intro n hn g
  have hn' : E.symm n ∈ CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R K) I A := by
    apply (hmem (E.symm n)).mp
    rw [E.apply_symm_apply]
    exact hn
  have hconj := (CommHopfAlgCat.quotientPointsSubgroup_normal
    (_root_.CommHopfAlgCat.of R K) I hI A).conj_mem (E.symm n) hn' (E.symm g)
  have hconj' := (hmem _).mpr hconj
  simpa only [E, e, map_mul, map_inv, MulEquiv.apply_symm_apply] using hconj'

end HopfIdeal

end TauCeti
