/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.RootChart.Basic

/-!
# The root-chart coaction over the group algebra of `ℤ/n`, and rational characters

For a commutative ring `A` and `n ≠ 0`, the coordinate ring of `μ_n` appears in two forms: as the
unity-parameter root chart `A[h]/(hⁿ - 1)` (`TauCeti.rootChart A 1 n`), which receives the
root-chart coaction `δ : A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f)`, `t ↦ h ⊗ t`
(`TauCeti.rootChartCoaction`), and as the group algebra `A[ℤ/n]`, which carries Mathlib's Hopf
algebra structure. This file identifies the two (`TauCeti.RootsOfUnityGroup.rootChartEquiv`,
`h ↦ e_[1]`), shows that under this identification the coaction `δ` at `f = 1` becomes the
comultiplication of `A[ℤ/n]`, and deduces the counit and coassociativity laws of `δ` for every
parameter `f`. No hypothesis on `A` is needed: `A` may be the zero ring, nonreduced, or of
characteristic dividing `n`.

It then composes with the group-algebra map `A[ℤ/n] → A[ℚ/ℤ]` induced by the rational character
`ℤ/n → ℚ/ℤ`, `k ↦ k / n` (`ZMod.toRatAddCircle`), giving the injective bialgebra-compatible
character map `F_n : A[h]/(hⁿ - 1) → A[ℚ/ℤ]` with `F_n(h) = e_[1/n]`
(`TauCeti.RootsOfUnityGroup.rootChartRatCharacter`). Here `ℚ/ℤ` is `AddCircle (1 : ℚ)`. The maps
`F_n` are compatible with the divisibility transitions `h ↦ h ^ (N / n)` for `n ∣ N`
(`TauCeti.rootChartTransition`); they are the finite
stages of the identification of the colimit of the charts `A[h]/(h^(i+1)! - 1)` with the group
algebra `A[ℚ/ℤ]`, the coordinate ring of the diagonalizable group `D(ℚ/ℤ) = lim μ_n`.

## Main definitions

* `TauCeti.RootsOfUnityGroup.rootChartEquiv`: the `A`-algebra isomorphism
  `A[h]/(hⁿ - 1) ≃ A[ℤ/n]`, `h ↦ e_[1]`.
* `TauCeti.RootsOfUnityGroup.rootChartRatCharacter`: the character map
  `F_n : A[h]/(hⁿ - 1) → A[ℚ/ℤ]`, `h ↦ e_[1/n]`.

## Main results

* `TauCeti.RootsOfUnityGroup.comulAlgHom_comp_rootChartEquiv`: `Δ ∘ E_n = (E_n ⊗ E_n) ∘ δ`.
* `TauCeti.RootsOfUnityGroup.counitAlgHom_comp_rootChartEquiv`: the counit of `A[ℤ/n]` becomes
  evaluation at `h = 1`.
* `TauCeti.RootsOfUnityGroup.lid_comp_map_counit_comp_rootChartCoaction`: the counit law
  `(ε ⊗ id) ∘ δ = id` of the coaction on `A[t]/(tⁿ - f)`.
* `TauCeti.RootsOfUnityGroup.assoc_comp_map_comul_comp_rootChartCoaction`: the coassociativity
  law `(Δ ⊗ id) ∘ δ = (id ⊗ δ) ∘ δ` of the coaction on `A[t]/(tⁿ - f)`.
* `TauCeti.RootsOfUnityGroup.rootChartRatCharacter_root_pow`: `F_n(hᵏ) = e_[k/n]`.
* `TauCeti.RootsOfUnityGroup.rootChartRatCharacter_injective`: `F_n` is injective.
* `TauCeti.RootsOfUnityGroup.rootChartRatCharacter_comp_rootChartTransition`: for `n ∣ N`,
  `F_N ∘ (transition n → N) = F_n`.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the `μ_n`-action on the
  root chart as a coaction of the group algebra of the character group, and the infinite root
  chart with its `ℚ/ℤ`-grading.
-/

public section

open Polynomial TensorProduct

namespace TauCeti.RootsOfUnityGroup

variable (A : Type*) [CommRing A] (n : ℕ) [NeZero n]

/-- For `n ≠ 0`, the unity-parameter root chart `A[h]/(hⁿ - 1)` is the group algebra
`A[ℤ/n]` of the character group of `μ_n`, the root `h` corresponding to the standard generator
`e_[1]` (`rootChartEquiv_root`). -/
noncomputable def rootChartEquiv :
    rootChart A 1 n ≃ₐ[A] MonoidAlgebra A (Multiplicative (ZMod n)) :=
  (AdjoinRoot.algEquivOfEq A _ _ (by rw [map_one])).trans (adjoinRootEquiv n)

/-- The identification `A[h]/(hⁿ - 1) ≃ A[ℤ/n]` sends the root `h` to the standard generator
`e_[1]`. -/
@[simp]
theorem rootChartEquiv_root :
    rootChartEquiv A n (AdjoinRoot.root _) = MonoidAlgebra.single (generator n) 1 := by
  rw [rootChartEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root, adjoinRootEquiv_root]

/-- The identification `A[h]/(hⁿ - 1) ≃ A[ℤ/n]` sends `hᵏ` to the basis element `e_[k]`, the
exponent read modulo `n`. -/
theorem rootChartEquiv_root_pow (k : ℕ) :
    rootChartEquiv A n (AdjoinRoot.root _ ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) 1 := by
  simp [generator, MonoidAlgebra.single_pow, ← ofAdd_nsmul]

/-- The inverse of `TauCeti.RootsOfUnityGroup.rootChartEquiv` sends `a e_[k]` to `a • hᵛ`, where
`v = k.val` is the representative of `k` in `[0, n)`. -/
@[simp]
theorem rootChartEquiv_symm_single (k : ZMod n) (a : A) :
    (rootChartEquiv A n).symm (MonoidAlgebra.single (Multiplicative.ofAdd k) a) =
      a • AdjoinRoot.root _ ^ k.val := by
  rw [AlgEquiv.symm_apply_eq, map_smul, rootChartEquiv_root_pow, ZMod.natCast_zmod_val,
    MonoidAlgebra.smul_single', mul_one]

/-- The inverse of `TauCeti.RootsOfUnityGroup.rootChartEquiv` sends the standard generator
`e_[1]` to the root `h`. It takes priority over `rootChartEquiv_symm_single`, which would leave
`h ^ (1 : ZMod n).val`. -/
@[simp high]
theorem rootChartEquiv_symm_single_generator :
    (rootChartEquiv A n).symm (MonoidAlgebra.single (generator n) 1) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, rootChartEquiv_root]

/-- Under `E_n = TauCeti.RootsOfUnityGroup.rootChartEquiv`, the root-chart coaction of
`A[h]/(hⁿ - 1)` on itself is the comultiplication of the group algebra `A[ℤ/n]`:
`Δ ∘ E_n = (E_n ⊗ E_n) ∘ δ`. -/
theorem comulAlgHom_comp_rootChartEquiv :
    (Bialgebra.comulAlgHom A _).comp (rootChartEquiv A n).toAlgHom =
      (Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
        (rootChartEquiv A n).toAlgHom).comp (rootChartCoaction A 1 n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- Under `E_n = TauCeti.RootsOfUnityGroup.rootChartEquiv`, the counit of the group algebra
`A[ℤ/n]` is evaluation of `A[h]/(hⁿ - 1)` at `h = 1`. -/
theorem counitAlgHom_comp_rootChartEquiv :
    (Bialgebra.counitAlgHom A _).comp (rootChartEquiv A n).toAlgHom =
      AdjoinRoot.liftAlgHom _ (Algebra.ofId A A) 1 (by simp) :=
  AdjoinRoot.algHom_ext (by simp)

/-- Under `E_n = TauCeti.RootsOfUnityGroup.rootChartEquiv`, the antipode of the group algebra
`A[ℤ/n]` sends the root `h` to `hⁿ⁻¹`, its inverse in `A[h]/(hⁿ - 1)`. -/
theorem antipode_rootChartEquiv_root :
    HopfAlgebra.antipode A (rootChartEquiv A n (AdjoinRoot.root _)) =
      rootChartEquiv A n (AdjoinRoot.root _ ^ (n - 1)) := by
  rw [rootChartEquiv_root, rootChartEquiv_root_pow, MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one]
  simp [generator, Nat.cast_sub NeZero.one_le]

variable (f : A)

/-- The counit law of the root-chart coaction: for every `f`, the composite
`A[t]/(tⁿ - f) → A[h]/(hⁿ - 1) ⊗[A] A[t]/(tⁿ - f) → A ⊗[A] A[t]/(tⁿ - f) ≃ A[t]/(tⁿ - f)` of
the coaction `δ`, the counit `ε ∘ E_n` of the group algebra `A[ℤ/n]` and the left unitor is the
identity. -/
theorem lid_comp_map_counit_comp_rootChartCoaction :
    (Algebra.TensorProduct.lid A (rootChart A f n) : _ →ₐ[A] _).comp
        ((Algebra.TensorProduct.map ((Bialgebra.counitAlgHom A _).comp
          (rootChartEquiv A n).toAlgHom) (AlgHom.id A _)).comp
          (rootChartCoaction A f n)) =
      AlgHom.id A _ :=
  AdjoinRoot.algHom_ext (by simp)

/-- The coassociativity law of the root-chart coaction: for every `f`, transporting the first
factor of the coaction `δ` to the group algebra `A[ℤ/n]` by `E_n`, the two maps
`A[t]/(tⁿ - f) → A[ℤ/n] ⊗[A] (A[ℤ/n] ⊗[A] A[t]/(tⁿ - f))` given by `(Δ ⊗ id) ∘ δ` followed by the
associator, and by `(id ⊗ δ) ∘ δ`, agree. -/
theorem assoc_comp_map_comul_comp_rootChartCoaction :
    (Algebra.TensorProduct.assoc A A A _ _ (rootChart A f n)).toAlgHom.comp
        ((Algebra.TensorProduct.map ((Bialgebra.comulAlgHom A _).comp
          (rootChartEquiv A n).toAlgHom) (AlgHom.id A _)).comp
          (rootChartCoaction A f n)) =
      (Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
        ((Algebra.TensorProduct.map (rootChartEquiv A n).toAlgHom
          (AlgHom.id A _)).comp (rootChartCoaction A f n))).comp (rootChartCoaction A f n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- The character map `F_n : A[h]/(hⁿ - 1) → A[ℚ/ℤ]`, `h ↦ e_[1/n]`: the identification
`TauCeti.RootsOfUnityGroup.rootChartEquiv` with `A[ℤ/n]`, followed by the group-algebra map induced
by the rational character `ℤ/n → ℚ/ℤ`, `k ↦ k / n`. Here `ℚ/ℤ` is `AddCircle (1 : ℚ)`. -/
noncomputable def rootChartRatCharacter :
    rootChart A 1 n →ₐ[A] MonoidAlgebra A (Multiplicative (AddCircle (1 : ℚ))) :=
  (MonoidAlgebra.mapDomainAlgHom A A (ZMod.toRatAddCircle n).toMultiplicative).comp
    (rootChartEquiv A n).toAlgHom

/-- The character map is the group-algebra map induced by `k ↦ k / n` after the identification
`A[h]/(hⁿ - 1) ≃ A[ℤ/n]`. -/
theorem rootChartRatCharacter_apply (x : rootChart A 1 n) :
    rootChartRatCharacter A n x =
      MonoidAlgebra.mapDomainAlgHom A A (ZMod.toRatAddCircle n).toMultiplicative
        (rootChartEquiv A n x) := by
  rw [rootChartRatCharacter, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]

/-- The character map sends `hᵏ` to the basis element `e_[k/n]` of `A[ℚ/ℤ]`. -/
theorem rootChartRatCharacter_root_pow (k : ℕ) :
    rootChartRatCharacter A n (AdjoinRoot.root _ ^ k) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((k / n : ℚ) : AddCircle (1 : ℚ))) 1 := by
  simp [rootChartRatCharacter_apply, rootChartEquiv_root_pow]

/-- The character map sends the root `h` to the basis element `e_[1/n]` of `A[ℚ/ℤ]`. -/
@[simp]
theorem rootChartRatCharacter_root :
    rootChartRatCharacter A n (AdjoinRoot.root _) =
      MonoidAlgebra.single (Multiplicative.ofAdd ((1 / n : ℚ) : AddCircle (1 : ℚ))) 1 := by
  simpa using rootChartRatCharacter_root_pow A n 1

/-- The character map `A[h]/(hⁿ - 1) → A[ℚ/ℤ]` is injective, over every commutative ring. -/
theorem rootChartRatCharacter_injective : Function.Injective (rootChartRatCharacter A n) := by
  intro x y h
  rw [rootChartRatCharacter_apply, rootChartRatCharacter_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply] at h
  exact (rootChartEquiv A n).injective
    (MonoidAlgebra.mapDomain_injective (ZMod.toRatAddCircle_injective n) h)

/-- The character maps are compatible with the divisibility transitions
`TauCeti.rootChartTransition`, `h ↦ h ^ (N / n)` for `n ∣ N`: `F_N ∘ (transition n → N) = F_n`. -/
theorem rootChartRatCharacter_comp_rootChartTransition {N : ℕ} [NeZero N] (hnN : n ∣ N) :
    (rootChartRatCharacter A N).comp (rootChartTransition A 1 hnN) = rootChartRatCharacter A n := by
  refine AdjoinRoot.algHom_ext ?_
  have h := ZMod.toRatAddCircle_natCast_div_mul n hnN 1
  rw [mul_one, Nat.cast_one, ZMod.toRatAddCircle_one] at h
  rw [AlgHom.comp_apply, rootChartTransition_root, rootChartRatCharacter_root_pow,
    rootChartRatCharacter_root, ← ZMod.toRatAddCircle_natCast, h]

/-- The character map intertwines the root-chart coaction of `A[h]/(hⁿ - 1)` on itself with the
comultiplication of `A[ℚ/ℤ]`: `Δ ∘ F_n = (F_n ⊗ F_n) ∘ δ`. -/
theorem comulAlgHom_comp_rootChartRatCharacter :
    (Bialgebra.comulAlgHom A _).comp (rootChartRatCharacter A n) =
      (Algebra.TensorProduct.map (rootChartRatCharacter A n) (rootChartRatCharacter A n)).comp
        (rootChartCoaction A 1 n) :=
  AdjoinRoot.algHom_ext (by simp)

/-- The counit of `A[ℚ/ℤ]` after the character map is evaluation of `A[h]/(hⁿ - 1)` at
`h = 1`. -/
theorem counitAlgHom_comp_rootChartRatCharacter :
    (Bialgebra.counitAlgHom A _).comp (rootChartRatCharacter A n) =
      AdjoinRoot.liftAlgHom _ (Algebra.ofId A A) 1 (by simp) :=
  AdjoinRoot.algHom_ext (by simp)

end TauCeti.RootsOfUnityGroup
