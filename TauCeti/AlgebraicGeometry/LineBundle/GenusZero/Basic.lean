/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Zero
public import TauCeti.AlgebraicGeometry.LineBundle.Effective
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Line bundles on curves of genus zero

On a proper integral curve of genus zero, degree classifies line bundles up to
isomorphism. A degree-zero bundle has a nonzero global section by its Euler characteristic.
Such a section has no zeros. The global functions may form a larger field than the
ground field. On a regular curve a degree-one line bundle identifies the Picard group
with `ℤ`. Without a rational point the image of degree may be a proper subgroup of `ℤ`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 1 (Riemann–Roch).
-/

public section

open CategoryTheory AlgebraicGeometry Order

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
  (hdim : ∀ x : X, coheight x ≤ 1)
  (hg : X.genus k = 0)

include hdim hg in
/-- A degree-zero line bundle on a proper integral curve of genus zero is trivial. -/
theorem eulerDegree_eq_zero_iff_of_genus_eq_zero (a : LineBundleClass X) :
    eulerDegree k a = 0 ↔ a = 1 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ eulerDegree_one k⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [eulerDegree_mk] at ha
  have hd : topologicalKrullDim X ≤ 1 := by
    exact_mod_cast TauCeti.topologicalKrullDim_le_of_forall_coheight_le hdim
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by simpa using hd)
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hd 0
  have hp := Scheme.Modules.finrank_cohomology_zero_trivial_pos (X := X) k
  have he := L.eulerDegree_eq_finrank_sub k
  rw [ha, ← Scheme.genus_def, hg] at he
  have hpos : 0 < Module.finrank k (Scheme.Modules.Cohomology L.obj 0) := by omega
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : Scheme.Modules.Cohomology L.obj 0)
  exact (L.eulerDegree_eq_zero_iff_of_ne_zero k (Scheme.Modules.cohomologyZeroEquiv L.obj v)
    ((AddEquiv.map_ne_zero_iff _).mpr hv)).mp ha

include hdim hg in
/-- Degree is injective on line-bundle classes of a proper integral genus-zero curve. -/
theorem eulerDegree_injective_of_genus_eq_zero :
    Function.Injective (eulerDegree k : LineBundleClass X → ℤ) := by
  intro a b hab
  have hd : topologicalKrullDim X ≤ 1 := by
    exact_mod_cast TauCeti.topologicalKrullDim_le_of_forall_coheight_le hdim
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by simpa using hd)
  have := Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one k hd 0
  apply mul_inv_eq_one.mp
  rw [← eulerDegree_eq_zero_iff_of_genus_eq_zero hdim hg, eulerDegree_mul_of_isIntegral,
    eulerDegree_inv_of_isIntegral, hab, add_neg_cancel]

include hdim hg in
/-- A line bundle pulls back to the trivial bundle on a proper integral genus-zero curve
exactly when its degree is zero or the map is constant. The target may be singular. -/
theorem pullback_eq_one_iff_of_genus_eq_zero {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsIntegral Y] [IsProper (Y ↘ Spec (.of k))] [RelativeDimensionLE 1 (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (a : LineBundleClass Y) :
    pullback f a = 1 ↔ eulerDegree k a = 0 ∨ (Set.range f).Subsingleton := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by
      exact_mod_cast TauCeti.topologicalKrullDim_le_of_forall_coheight_le hdim)
  rw [← eulerDegree_eq_zero_iff_of_genus_eq_zero hdim hg, eulerDegree_pullback_eq_zero_iff]

variable [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
variable [hX : Fact (∀ x : X, coheight x ≤ 1)]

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

/-- Degree identifies the Picard group of a proper regular integral genus-zero curve with
`ℤ` if it has a line-bundle class `a` of degree one.
A rational point supplies such a class via its divisor. -/
noncomputable def picardDegreeEquivOfGenusZero
    (a : LineBundleClass X) (ha : eulerDegree k a = 1) :
    Additive (LineBundleClass X) ≃+ ℤ :=
  AddEquiv.ofBijective (eulerDegreeHom k X) ⟨
    eulerDegreeHom_injective_of_genus_eq_zero hg,
    fun n ↦ ⟨Additive.ofMul (a ^ n), by
      simp only [eulerDegreeHom_apply, toMul_ofMul, eulerDegree_zpow k, ha, mul_one]⟩⟩

/-- The genus-zero Picard-group identification evaluates to Euler-characteristic degree. -/
@[simp]
lemma picardDegreeEquivOfGenusZero_apply (a : LineBundleClass X)
    (ha : eulerDegree k a = 1) (b : Additive (LineBundleClass X)) :
    picardDegreeEquivOfGenusZero hg a ha b = eulerDegree k b.toMul :=
  eulerDegreeHom_apply k b

/-- The inverse genus-zero Picard-group identification sends `n` to the `n`th tensor power
of the chosen degree-one line-bundle class. -/
@[simp]
lemma picardDegreeEquivOfGenusZero_symm_apply (a : LineBundleClass X)
    (ha : eulerDegree k a = 1) (n : ℤ) :
    (picardDegreeEquivOfGenusZero hg a ha).symm n = Additive.ofMul (a ^ n) := by
  apply (picardDegreeEquivOfGenusZero hg a ha).injective
  simp [eulerDegree_zpow k, ha]

end TauCeti.AlgebraicGeometry.LineBundleClass
