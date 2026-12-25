/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Zero
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Curves.Degree.Power

/-!
# Line bundles on curves of genus zero

On a proper integral curve of genus zero, degree classifies line bundles up to
isomorphism. A degree-zero bundle has a nonzero global section by its Euler characteristic.
Such a section has no zeros. The global functions may form a larger field than the
ground field. A degree-one line bundle identifies the Picard group
with `ℤ`. Without a rational point the image of degree may be a proper subgroup of `ℤ`.

For a map from a genus-zero curve, `pullback_eq_one_iff_of_genus_eq_zero` characterizes
triviality of the pullback of a line bundle by vanishing of its degree on the target
or constancy of the map.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 1 (Riemann–Roch).
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (hdim : ∀ x : X, coheight x ≤ 1)

variable [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  (hg : X.genus k = 0)

include hdim hg in
/-- A degree-zero line bundle on a proper integral curve of genus zero is trivial. -/
theorem eulerDegree_eq_zero_iff_of_genus_eq_zero (a : LineBundleClass X) :
    eulerDegree k a = 0 ↔ a = 1 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ eulerDegree_one k⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk] at ha
  have := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hdim
  obtain ⟨s, hs⟩ := L.exists_ne_zero_of_finrank_le_eulerDegree k (by
    rw [ha, ← Scheme.genus_def, hg]; simp)
  exact (L.eulerDegree_eq_zero_iff_of_ne_zero k s hs).mp ha

include hdim hg in
/-- Degree is injective on line-bundle classes of a proper integral genus-zero curve. -/
theorem eulerDegree_injective_of_genus_eq_zero :
    Function.Injective (eulerDegree k : LineBundleClass X → ℤ) := by
  intro a b hab
  have := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hdim
  apply mul_inv_eq_one.mp
  rw [← eulerDegree_eq_zero_iff_of_genus_eq_zero hdim hg, eulerDegree_mul_of_isIntegral,
    eulerDegree_inv_of_isIntegral, hab, add_neg_cancel]

include hdim hg in
/-- A line bundle pulls back to the trivial bundle on a proper integral genus-zero curve
exactly when its degree is zero or the morphism over `k` is constant. Both schemes are proper
integral curves over the same field, allowing dimension zero and singular targets. -/
theorem pullback_eq_one_iff_of_genus_eq_zero {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))] [RelativeDimensionLE 1 (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (a : LineBundleClass Y) :
    pullback f a = 1 ↔ eulerDegree k a = 0 ∨ (Set.range f).Subsingleton := by
  have := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hdim
  rw [← eulerDegree_eq_zero_iff_of_genus_eq_zero hdim hg, eulerDegree_pullback_eq_zero_iff]

variable [hX : Fact (∀ x : X, coheight x ≤ 1)]

/-- Degree identifies the Picard group of a proper integral genus-zero curve with
`ℤ` if it has a line-bundle class `a` of degree one.
A rational point supplies such a class via its divisor. -/
noncomputable def picardDegreeEquivOfGenusZero
    (a : LineBundleClass X) (ha : eulerDegree k a = 1) :
    Additive (LineBundleClass X) ≃+ ℤ :=
  letI := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hX.out
  let d : Additive (LineBundleClass X) →+ ℤ :=
    AddMonoidHom.mk' (fun b ↦ eulerDegree k b.toMul)
      (fun b c ↦ eulerDegree_mul_of_isIntegral k b.toMul c.toMul)
  AddEquiv.ofBijective d ⟨
    fun _ _ he ↦ Additive.toMul.injective (eulerDegree_injective_of_genus_eq_zero hX.out hg he),
    fun n ↦ ⟨Additive.ofMul (a ^ n), by
      exact (eulerDegree_zpow_of_isIntegral k a n).trans (by rw [ha, mul_one])⟩⟩

/-- The genus-zero Picard-group identification evaluates to Euler-characteristic degree. -/
@[simp]
lemma picardDegreeEquivOfGenusZero_apply (a : LineBundleClass X)
    (ha : eulerDegree k a = 1) (b : Additive (LineBundleClass X)) :
    picardDegreeEquivOfGenusZero hg a ha b = eulerDegree k b.toMul :=
  (rfl)

/-- The inverse genus-zero Picard-group identification sends `n` to the `n`th tensor power
of the chosen degree-one line-bundle class. -/
@[simp]
lemma picardDegreeEquivOfGenusZero_symm_apply (a : LineBundleClass X)
    (ha : eulerDegree k a = 1) (n : ℤ) :
    (picardDegreeEquivOfGenusZero hg a ha).symm n = Additive.ofMul (a ^ n) := by
  apply (picardDegreeEquivOfGenusZero hg a ha).injective
  have := relativeDimensionLE_of_forall_coheight_le_of_field (X ↘ Spec (.of k)) hX.out
  simp [ha]

variable [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

include hg in
/-- The degree homomorphism on the Picard group is injective for a proper regular integral
curve of genus zero. -/
theorem eulerDegreeHom_injective_of_genus_eq_zero :
    Function.Injective (eulerDegreeHom k X) := fun _ _ h ↦
  Additive.toMul.injective (eulerDegree_injective_of_genus_eq_zero hX.out hg
    (by simpa only [eulerDegreeHom_apply] using h))

include hg in
/-- The degree-zero Picard group of a proper regular integral genus-zero curve is trivial. -/
theorem picZero_eq_bot_of_genus_eq_zero : picZero k X = ⊥ :=
  (picZero_eq_ker k X).trans ((AddMonoidHom.ker_eq_bot_iff _).mpr
    (eulerDegreeHom_injective_of_genus_eq_zero hg))

end TauCeti.AlgebraicGeometry.LineBundleClass
