/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Localization
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Cointegral
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# The invariant word algebra of the general linear group up to torsion

Let `O` be a commutative ring, let an abstract group `Q` act on `GL_n` over `O`, and let
`q : Γ →* Q` be a homomorphism from a finitely generated group. The comparison goes from the
invariant word algebra of `Γ` to the algebra of the invariant functions on the crossed cocycles of
`Γ` with values in `GL_n`. This file proves that it becomes bijective after extension of scalars to
each commutative `ℚ`-algebra over `O`, and that its kernel and its cokernel are torsion abelian
groups. For `O = ℤ_ℓ` each integer prime to `ℓ` is invertible, so they are `ℓ`-power torsion.

## Main results

* `TauCeti.GeneralLinear.baseChange_cocycleComparison_bijective`: the comparison over a
  `ℚ`-algebra.
* `TauCeti.GeneralLinear.comp_cocycleComparison_bijective`: the invariant word algebra and the
  algebra of invariant functions on crossed cocycles have the same points in a commutative
  `ℚ`-algebra.
* `TauCeti.GeneralLinear.exists_zsmul_eq_zero_of_cocycleComparison_eq_zero` and
  `TauCeti.GeneralLinear.exists_zsmul_mem_range_cocycleComparison`: the kernel and the cokernel of
  the comparison over `O`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory TensorProduct TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra
open scoped nonZeroDivisors

universe u v w x

namespace TauCeti.GeneralLinear

variable {O : Type u} [CommRing O] {n : ℕ} {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
  [Group.FG Γ] (φ : ∀ R, Q →* MulAut ((pointsFunctor (H := coordinateHopfAlgebra O n)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} O⦄ (b : R ⟶ T) (x : Q)
    (g : (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).obj R),
    (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).map b (φ R x g) =
      φ T x ((pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)).map b g))
  (q : Γ →* Q)

/-- The coordinate ring of `GL_n` has a normalized left cointegral over `O ⊗ ℚ`, the localization of
`O` at the nonzero integers. -/
theorem exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat (O : Type u) [CommRing O]
    (n : ℕ) :
    ∃ l : Module.Dual (O ⊗[ℤ] ℚ) ((O ⊗[ℤ] ℚ) ⊗[O] coordinateHopfAlgebra O n),
      IsLeftCointegral l ∧ l 1 = 1 :=
  letI : Algebra ℚ (O ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
  exists_isLeftCointegral_apply_one_eq_one_baseChange_coordinateHopfAlgebra _ n O

/-- For each action of `Q` on `GL_n` over `O` and each finitely generated group `Γ`, the comparison
from the invariant word algebra to the invariant functions on crossed cocycles becomes bijective
after extension of scalars to a commutative `ℚ`-algebra `K` over `O`. -/
theorem baseChange_cocycleComparison_bijective (K : Type x) [CommRing K] [Algebra O K]
    [Algebra ℚ K] :
    Function.Bijective (Algebra.TensorProduct.map (.id K K)
      (cocycleComparison (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)) φ hφ q)) := by
  obtain ⟨l, hl, hl1⟩ :=
    exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat O n
  have : Module.Flat O (O ⊗[ℤ] ℚ) := IsLocalization.flat _ (Algebra.algebraMapSubmonoid O ℤ⁰)
  -- The structure map `O → K` factors through the flat `O`-algebra `O ⊗ ℚ`.
  let f : O ⊗[ℤ] ℚ →ₐ[O] K := Algebra.TensorProduct.lift (Algebra.ofId O K)
    ((Algebra.ofId ℚ K).restrictScalars ℤ) fun _ _ ↦ .all _ _
  let := f.toAlgebra
  have : IsScalarTower O (O ⊗[ℤ] ℚ) K := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  exact baseChange_cocycleComparison_bijective_of_isScalarTower φ hφ q hl hl1 K

/-- Let `Q` act on `GL_n` over `O`, let `Γ` be a finitely generated group, and let `B` be a
commutative `ℚ`-algebra over `O`. Composition with the comparison is a bijection from the `B`-points
of the algebra of invariant functions on crossed cocycles to the `B`-points of the invariant word
algebra. -/
theorem comp_cocycleComparison_bijective (B : Type x) [CommRing B] [Algebra O B] [Algebra ℚ B] :
    Function.Bijective fun χ : cocycleInvariants
        (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)) φ hφ q →ₐ[O] B ↦
      χ.comp (cocycleComparison _ φ hφ q) :=
  AlgHom.comp_right_bijective_of_map_bijective
    (baseChange_cocycleComparison_bijective φ hφ q B)

/-- **The kernel of the comparison for `GL_n` is torsion.** If the invariant function of an element
of the invariant word algebra is zero, then a nonzero integer kills the element. -/
theorem exists_zsmul_eq_zero_of_cocycleComparison_eq_zero
    {z : InvariantWordAlgebra (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)) φ hφ q}
    (hz : cocycleComparison _ φ hφ q z = 0) : ∃ c : ℤ, c ≠ 0 ∧ c • z = 0 := by
  obtain ⟨l, hl, hl1⟩ :=
    exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat O n
  obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := exists_smul_eq_zero_of_cocycleComparison_eq_zero φ hφ q
    (Algebra.algebraMapSubmonoid O ℤ⁰) hl hl1 hz
  exact ⟨c, nonZeroDivisors.ne_zero hc, by rwa [algebraMap_smul] at h⟩

/-- **The cokernel of the comparison for `GL_n` is torsion.** For each invariant function `F` on the
crossed cocycles, there is a nonzero integer `c` such that `c • F` is the function of an element of
the invariant word algebra. -/
theorem exists_zsmul_mem_range_cocycleComparison
    (F : cocycleInvariants (pointsFunctor (R := O) (H := coordinateHopfAlgebra O n)) φ hφ q) :
    ∃ c : ℤ, c ≠ 0 ∧ c • F ∈ (cocycleComparison _ φ hφ q).range := by
  obtain ⟨l, hl, hl1⟩ :=
    exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat O n
  obtain ⟨_, ⟨c, hc, rfl⟩, h⟩ := exists_smul_mem_range_cocycleComparison φ hφ q
    (Algebra.algebraMapSubmonoid O ℤ⁰) hl hl1 F
  exact ⟨c, nonZeroDivisors.ne_zero hc, by rwa [algebraMap_smul] at h⟩

end TauCeti.GeneralLinear
