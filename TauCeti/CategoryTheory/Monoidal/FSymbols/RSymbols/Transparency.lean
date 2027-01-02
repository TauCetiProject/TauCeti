/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.TransparentCenter
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.DoubleBraiding
import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.Functor.Basic

/-!
# Transparency in R-symbols

Let `S : ι → C` be a split simple family in a braided monoidal `R`-linear category whose tensor
product is `R`-linear in each variable, with a fusion basis `φ` for fusion rules `N`. The double
braiding of `S a` and `S b` is the identity if and only if it fixes the fusion basis `φ^{ab→c}` for
every `c`. In terms of the extracted R-symbols, for finitely many labels, this says that the
matrices `(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹` are identity matrices. If the category is balanced, with the
twist acting on `S a` by the unit `θ_a`, it says that `θ_c = θ_a θ_b` for all `c` with
`N_{ab}^c ≠ 0`. Here the set of labels may be infinite.

The object `S a` is transparent, that is, its double braiding with every object is the identity, if
and only if these conditions hold for all `b`.

## Main results

* `TauCeti.FusionBasis.braidedCentralizer_iff_rSymbols` and
  `TauCeti.FusionBasis.transparentCenter_iff_rSymbols`: the criteria in R-symbols.
* `TauCeti.FusionBasis.braidedCentralizer_iff_twistScalar` and
  `TauCeti.FusionBasis.transparentCenter_iff_twistScalar`: the criteria in twists.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, eq. (216), for the double braiding.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.20, for
  centralizers and transparent objects.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [HasFiniteBiproducts C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι} (φ : FusionBasis R S N)
  (hS : IsSplitSimpleFamily R S)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
include hS in
/-- The double braiding of `S a` and `S b` is the identity if and only if it fixes the fusion
bases. -/
private theorem braidedCentralizer_iff_basis {a b : ι} :
    braidedCentralizer (S b) (S a) ↔ ∀ (c : ι) (i : Fin (N.N a b c)),
      (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom ≫ φ.basis a b c i = φ.basis a b c i := by
  rw [braidedCentralizer_iff]
  refine ⟨fun h c i ↦ by rw [← Category.assoc, h, Category.id_comp], fun h ↦ ?_⟩
  refine φ.hom_ext_of_comp_map_basis hS (𝟭 C) fun c i ↦ ?_
  simpa only [Functor.id_map, Functor.id_obj, Category.assoc, Category.id_comp] using h c i

section RSymbols

variable [Fintype ι] [DecidableEq ι]

/-- **Centralizing in R-symbols.** The double braiding of `S a` and `S b` is the identity if and
only if `(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹ = 1` for all `c`. -/
theorem braidedCentralizer_iff_rSymbols {a b : ι} :
    braidedCentralizer (S b) (S a) ↔
      ∀ c, (φ.rSymbols hS).Rinv b a c * (φ.rSymbols hS).Rinv a b c = 1 := by
  rw [φ.braidedCentralizer_iff_basis hS]
  refine forall_congr' fun c ↦ ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · ext i j
    have h' := congrArg (fun f ↦ (φ.basis a b c).repr f j)
      ((φ.braiding_braiding_comp_basis_eq_rSymbols hS a b c i).symm.trans (h i))
    simpa [Module.Basis.repr_sum_self, Finsupp.single_apply, Matrix.one_apply,
      eq_comm (a := j)] using h'
  · rw [φ.braiding_braiding_comp_basis_eq_rSymbols hS, h]
    simp [Matrix.one_apply]

/-- **Transparency in R-symbols.** The object `S a` is transparent if and only if
`(R^{ba}_c)⁻¹ (R^{ab}_c)⁻¹ = 1` for all `b` and `c`. -/
theorem transparentCenter_iff_rSymbols {a : ι} :
    transparentCenter C (S a) ↔
      ∀ b c, (φ.rSymbols hS).Rinv b a c * (φ.rSymbols hS).Rinv a b c = 1 := by
  rw [hS.transparentCenter_iff]
  exact forall_congr' fun _ ↦
    braidedCentralizer_iff.symm.trans (φ.braidedCentralizer_iff_rSymbols hS)

end RSymbols

section Balanced

variable [BalancedCategory C]

include φ

/-- **Centralizing in twists.** In a balanced category the double braiding of `S a` and `S b` is the
identity if and only if `θ_c = θ_a θ_b` for all `c` with `N_{ab}^c ≠ 0`. -/
theorem braidedCentralizer_iff_twistScalar {a b : ι} :
    braidedCentralizer (S b) (S a) ↔ ∀ c, N.N a b c ≠ 0 →
      BalancedCategory.twistScalar (hS.bijective_algebraMap c) =
        BalancedCategory.twistScalar (hS.bijective_algebraMap a) *
          BalancedCategory.twistScalar (hS.bijective_algebraMap b) := by
  rw [φ.braidedCentralizer_iff_basis hS]
  refine forall_congr' fun c ↦ ?_
  simp only [BalancedCategory.braiding_braiding_comp_eq_smul (hS.bijective_algebraMap a)
    (hS.bijective_algebraMap b) (hS.bijective_algebraMap c)]
  refine ⟨fun h hc ↦ ?_, fun h i ↦ ?_⟩
  · let i : Fin (N.N a b c) := ⟨0, Nat.pos_of_ne_zero hc⟩
    have h' := congrArg (fun f ↦ (φ.basis a b c).repr f i) (h i)
    rw [← mul_inv_eq_one, mul_inv, ← mul_assoc]
    exact Units.ext (by simpa using h')
  · rw [h (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)), mul_right_comm, mul_inv_cancel_right,
      mul_inv_cancel, Units.val_one, one_smul]

/-- **Transparency in twists.** In a balanced category the object `S a` is transparent if and only
if `θ_c = θ_a θ_b` for all `b` and `c` with `N_{ab}^c ≠ 0`. -/
theorem transparentCenter_iff_twistScalar {a : ι} :
    transparentCenter C (S a) ↔ ∀ b c, N.N a b c ≠ 0 →
      BalancedCategory.twistScalar (hS.bijective_algebraMap c) =
        BalancedCategory.twistScalar (hS.bijective_algebraMap a) *
          BalancedCategory.twistScalar (hS.bijective_algebraMap b) := by
  rw [hS.transparentCenter_iff]
  exact forall_congr' fun _ ↦
    braidedCentralizer_iff.symm.trans (φ.braidedCentralizer_iff_twistScalar hS)

end Balanced

end TauCeti.FusionBasis
