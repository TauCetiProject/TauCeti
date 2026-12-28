/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.LinearlyReductive
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# The invariant word algebra up to torsion

Let `G` be an affine group over a commutative ring `k` with coordinate ring `H`, let `Γ` be a
finitely generated group, and let `K` be the localization of `k` at a submonoid `M`. Suppose that
`K ⊗ H` has a left cointegral with value `1` at the unit; if `K` is a field, this is the condition
that the base change of `G` to `K` is linearly reductive. Then the comparison from the invariant
word algebra of `Γ` to the algebra of the invariant functions on the crossed cocycles of `Γ` is an
isomorphism up to `M`-torsion: for each element `z` of the kernel there is an `m ∈ M` with
`m • z = 0`, and for each invariant function `F` there is an `m ∈ M` such that `m • F` is in the
range. The element `m` can depend on `z` and on `F`. The main example is a reductive group over
`ℤ_ℓ`, with `K = ℚ_ℓ`.

If `K` is the total ring of fractions of `k` and the invariant functions are torsion-free, then the
kernel consists of all torsion elements of the invariant word algebra, so the quotient by the
torsion is an algebra of functions on crossed cocycles. The invariant functions are torsion-free if
a torsion-free ring represents the crossed cocycles
(`TauCeti.InvariantWordAlgebra.isTorsionFree_cocycleInvariants`).

For each flat `k`-algebra `K` with such a cointegral, the homomorphisms from the invariant word
algebra to a `K`-algebra are exactly the homomorphisms from the algebra of invariant functions.

## Main results

* `TauCeti.InvariantWordAlgebra.exists_smul_eq_zero_of_cocycleComparison_eq_zero`: the kernel of the
  comparison is `M`-torsion.
* `TauCeti.InvariantWordAlgebra.exists_smul_mem_range_cocycleComparison`: the cokernel of the
  comparison is `M`-torsion.
* `TauCeti.InvariantWordAlgebra.ker_cocycleComparison_eq_torsion`: if `K` is the total ring of
  fractions of `k` and the invariant functions are torsion-free, then the kernel of the comparison
  is the torsion.
* `TauCeti.InvariantWordAlgebra.comp_cocycleComparison_bijective`: the homomorphisms to a
  `K`-algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory TensorProduct
open scoped nonZeroDivisors

universe u v w x y a

namespace TauCeti.InvariantWordAlgebra

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q)
    (g : (HopfAlgebra.pointsFunctor (R := k) (H := H)).obj R),
    (HopfAlgebra.pointsFunctor (R := k) (H := H)).map b (φ R x g) =
      φ T x ((HopfAlgebra.pointsFunctor (R := k) (H := H)).map b g))
  (q : Γ →* Q) [Group.FG Γ] {K : Type x} [CommRing K] [Algebra k K]

/-- **Homomorphisms to algebras over `K`.** Let `K` be a flat `k`-algebra such that `K ⊗ H` has
a left cointegral with value `1` at the unit. Then each homomorphism from the invariant word algebra
to a `K`-algebra `B` extends uniquely along the comparison to a homomorphism from the algebra of the
invariant functions on crossed cocycles. -/
theorem comp_cocycleComparison_bijective [Module.Flat k K] {l : Module.Dual K (K ⊗[k] H)}
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) (B : Type y) [Semiring B] [Algebra k B] [Algebra K B]
    [IsScalarTower k K B] :
    Function.Bijective fun χ : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ
      q →ₐ[k] B ↦ χ.comp (cocycleComparison _ φ hφ q) :=
  AlgHom.comp_right_bijective_of_map_bijective
    (baseChange_cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1)

section Localization

variable (M : Submonoid k) [IsLocalization M K] {l : Module.Dual K (K ⊗[k] H)}
  (hl : IsLeftCointegral l) (hl1 : l 1 = 1)

include hl hl1

/-- The kernel and the cokernel of the comparison are `M`-torsion. -/
private theorem isTorsion'_cocycleComparison :
    Module.IsTorsion' (LinearMap.ker (cocycleComparison
      (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q).toLinearMap) M ∧
    Module.IsTorsion' (_ ⧸ LinearMap.range (cocycleComparison
      (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q).toLinearMap) M := by
  have : Module.Flat k K := IsLocalization.flat K M
  rw [← LinearMap.baseChange_bijective_iff_isTorsion' _ M K,
    ← AlgHom.coe_tensorProduct_map_id (S := K)]
  exact baseChange_cocycleComparison_bijective_of_isLeftCointegral φ hφ q hl hl1

/-- **The kernel of the comparison is torsion.** If the invariant function of an element of the
invariant word algebra is zero, then some element of `M` kills the element. -/
theorem exists_smul_eq_zero_of_cocycleComparison_eq_zero
    {z : InvariantWordAlgebra (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q}
    (hz : cocycleComparison _ φ hφ q z = 0) : ∃ m ∈ M, m • z = 0 := by
  obtain ⟨m, hm, h⟩ := Module.isTorsion'_iff.mp
    (isTorsion'_cocycleComparison φ hφ q M hl hl1).1 ⟨z, hz⟩
  exact ⟨m, hm, congrArg Subtype.val h⟩

/-- **The cokernel of the comparison is torsion.** For each invariant function `F` on the crossed
cocycles, some element `m` of `M` makes `m • F` the function of an element of the invariant word
algebra. -/
theorem exists_smul_mem_range_cocycleComparison
    (F : cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q) :
    ∃ m ∈ M, m • F ∈ (cocycleComparison _ φ hφ q).range :=
  (Submodule.isTorsion'_quotient_iff _ M).mp
    (isTorsion'_cocycleComparison φ hφ q M hl hl1).2 F

end Localization

/-- **The kernel of the comparison is the torsion.** Let `K` be the total ring of fractions of `k`,
such that `K ⊗ H` has a left cointegral with value `1` at the unit. If the invariant functions on
the crossed cocycles are torsion-free, then the kernel of the comparison consists of the torsion
elements of the invariant word algebra. -/
theorem ker_cocycleComparison_eq_torsion [IsFractionRing k K] {l : Module.Dual K (K ⊗[k] H)}
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1)
    [Module.IsTorsionFree k
      (cocycleInvariants (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ q)] :
    LinearMap.ker (cocycleComparison (HopfAlgebra.pointsFunctor (R := k) (H := H)) φ hφ
      q).toLinearMap = Submodule.torsion k _ :=
  le_antisymm (fun _ hz ↦ by
      obtain ⟨m, hm, h⟩ := exists_smul_eq_zero_of_cocycleComparison_eq_zero φ hφ q k⁰ hl hl1 hz
      exact (Submodule.mem_torsion_iff _).mpr ⟨⟨m, hm⟩, h⟩)
    (LinearMap.torsion_le_ker _)

end TauCeti.InvariantWordAlgebra
