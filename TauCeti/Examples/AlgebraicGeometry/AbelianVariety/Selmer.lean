/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Selmer
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample

/-!
# Examples: Selmer groups of abelian varieties

Small cases of the Kummer map and the Selmer group of a homomorphism of abelian varieties.

* The kernel of `[1]` is zero, and the kernel of `[0]` consists of all points.
* For `φ = 𝟙 A`, the quotient `A(L) / φ(A(L))` and the Selmer group are zero.
* `[0]` on an abelian variety of positive dimension is not an isogeny.
* For `φ = [n]` with `n ≠ 0` over a number field, every class of `Sha(A)[n]` comes from the Selmer
  group; the `n`-torsion of the whole group `H¹(K, A)` does not occur in the descent sequence.
* The classical Tate–Shafarevich group of the trivial abelian variety is zero.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u

namespace TauCeti.Examples.AbelianVarietySelmer

variable {K : Type u} [Field K] (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- `[1]` has zero kernel. -/
example : Subsingleton (KerCoeff L (mulBy A 1)) :=
  ⟨fun P Q ↦ Subtype.ext <| by
    have h (R : KerCoeff L (mulBy A 1)) : (R : A.PointCoeff L) = 0 := by
      have hR : pointCoeffMap L (mulBy A 1) (R : A.PointCoeff L) = 0 := R.property
      rwa [pointCoeffMap_mulBy, one_zsmul] at hR
    rw [h P, h Q]⟩

/-- The kernel of `[0]` consists of all points. -/
example (P : A.PointCoeff L) :
    P ∈ (pointCoeffMap L (mulBy A 0) : A.PointCoeff L →+ A.PointCoeff L).ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, pointCoeffMap_mulBy, zero_zsmul]

/-- `[0]` on an abelian variety of positive dimension is not an isogeny. -/
example (hA : A.dim ≠ 0) : ¬ IsIsogeny (mulBy A 0) :=
  fun h ↦ hA ((isIsogeny_mulBy_zero_iff A).1 h)

/-- For `φ = 𝟙 A` the Kummer quotient is zero. -/
example : Subsingleton (A.Points L ⧸ (Points.mapHom L (𝟙 A)).range) := by
  rw [QuotientAddGroup.subsingleton_iff, Points.mapHom_id]
  exact AddMonoidHom.range_eq_top.2 Function.surjective_id

/-- For `φ = 𝟙 A` the Selmer group is zero. -/
example {I : Type*} {F : I → Type u} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
    [∀ i, Algebra L (F i)] [∀ i, IsScalarTower K L (F i)]
    (τ : ∀ i, SeparableClosure L →ₐ[L] SeparableClosure (F i)) (x : selmerGroup (𝟙 A) τ) :
    x = 0 := by
  have h (P : KerCoeff L (𝟙 A)) : 1 • P = 0 := by
    have hP : pointCoeffMap L (𝟙 A) (P : A.PointCoeff L) = 0 := P.property
    rw [one_smul]
    exact Subtype.ext ((DFunLike.congr_fun pointCoeffMap_id (P : A.PointCoeff L)).symm.trans hP)
  refine Subtype.ext ((one_smul ℕ _).symm.trans (nsmul_H1_eq_zero h x.val))

section NumberField

variable [NumberField K]

/-- The descent sequence of `[n]` ends in the `n`-torsion of the Tate–Shafarevich group. -/
example {n : ℤ} (hn : n ≠ 0)
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : A.shafarevichTateGroup τ} (hx : n • x = 0) :
    ∃ y ∈ selmerGroup (mulBy A n) τ, explicitCoeff1 _ _ (pointCoeffMap K (mulBy A n)).kerSubtype
      continuous_of_discreteTopology y = (x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) := by
  have hφ := isIsogeny_mulBy A hn
  have := hφ.surjective
  have := hφ.etale_of_charZero
  obtain ⟨y, hy⟩ := selmerShaMap_surjective (mulBy A n) τ
    ⟨x, (shafarevichTateGroupMap_mulBy τ n x).trans hx⟩
  have hy' : ((selmerShaMap (mulBy A n) τ y : A.shafarevichTateGroup τ) :
      H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)) = x := by rw [hy]
  exact ⟨y, y.property, (coe_selmerShaMap _ τ y).symm.trans hy'⟩

/-- The trivial abelian variety has no nonzero locally trivial classes. -/
example (x : (trivial K).classicalSha) : x = 0 :=
  Subsingleton.elim _ _

end NumberField

end TauCeti.Examples.AbelianVarietySelmer
