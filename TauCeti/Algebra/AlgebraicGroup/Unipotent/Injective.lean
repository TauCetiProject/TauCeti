/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import Mathlib.Algebra.Group.Ext
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Primitive

/-!
# The first cohomology of a unipotent group detects injective representations

Let `U` be a unipotent affine group over a field `k`, with coordinate ring `H`, and let `V` be a
representation of `U`, of any dimension. This file proves that the following are equivalent: `V` is
injective, `H¹(U, V) = 0`, and `V` is isomorphic to the cofree comodule `Vᵁ ⊗ O(U)`. In particular
`H¹(U, V) = 0` implies `Hⁿ(U, V) = 0` for all `n > 0`.

The proof uses that a nonzero representation of `U` has a nonzero fixed vector. A linear projection
`V → Vᵁ` gives a morphism `V → Vᵁ ⊗ O(U)`. It is injective on the fixed vectors, so it is injective.
Both sides have the same fixed vectors. So if `H¹(U, V) = 0`, then the cokernel has no nonzero fixed
vector, and the cokernel is zero.

The cofree description is special to unipotent groups. For the multiplicative group every
representation is injective, but the trivial one is not of the form `Vᴳ ⊗ O(G)`.

For the trivial representation, vanishing of `H¹(U, k)` forces every function on `U` to be constant.
Since `H¹(U, k)` is the space of homomorphisms `U → 𝔾ₐ`, a nontrivial unipotent group has a nonzero
homomorphism to `𝔾ₐ`.

## Main results

* `algebraMap_bijective_of_isZero_cohomology_one`: if `H¹(U, k) = 0`, the structure map
  `k → O(U)` is bijective.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isPrimitiveElem_ne_zero`: if `O(U) ≠ k`, then `O(U)`
  has a nonzero primitive element.
* `exists_iso_cofree_of_isZero_cohomology_one`: if `H¹(U, V) = 0`, then
  `V ≅ Vᵁ ⊗ O(U)`.
* `TauCeti.unipotentCommHopfAlgProperty.injective_iff_isZero_cohomology_one`: `V` is injective if
  and only if `H¹(U, V) = 0`.
* `isZero_cohomology_succ_of_isZero_cohomology_one`: if `H¹(U, V) = 0`, then
  `Hⁿ(U, V) = 0` for all `n > 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.14, I.3.9 and I.4.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v w

namespace TauCeti.unipotentCommHopfAlgProperty

open Comodule Comodule.Cohomology

attribute [local instance] Comodule.cofree

section General

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- The cofree lift is injective if its defining map has zero kernel on fixed vectors. -/
theorem cofreeLift_injective {M N : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    [AddCommGroup N] [Module k N] (g : M →ₗ[k] N)
    (hg : ∀ m ∈ fixedSubcomodule k H M, g m = 0 → m = 0) :
    Function.Injective (Hom.cofreeLift (C := H) g) := by
  refine hH.injective_of_forall_mem_fixedSubcomodule _ fun m hm h ↦ hg m hm ?_
  apply (LinearEquiv.map_eq_zero_iff (cofreeFixedEquiv k H N)).mp
  apply Subtype.ext
  rw [cofreeFixedEquiv_apply, ← LinearMap.cofreeLift_apply_of_mem_fixedSubcomodule g hm]
  exact h

variable {V : ComoduleCat.{u, v, max v w} k H}

/-- Let `r` be a linear projection of a representation `V` of a unipotent group `U` onto its fixed
vectors. If `H¹(U, V) = 0`, then the morphism `V → Vᵁ ⊗ O(U)` given by `r` is bijective. -/
theorem cofreeLift_bijective_of_isZero_cohomology_one
    (h : IsZero (cohomology.{u, v, max v w} k H V 1))
    (r : V →ₗ[k] fixedSubcomodule k H V) (hr : ∀ m : fixedSubcomodule k H V, r m = m) :
    Function.Bijective (Hom.cofreeLift (C := H) r) := by
  have hi := hH.cofreeLift_injective r fun m hm hz ↦
    congrArg Subtype.val ((hr ⟨m, hm⟩).symm.trans hz)
  refine ⟨hi, ?_⟩
  let φ : V ⟶ ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)) :=
    ComoduleCat.ofHom (R := k) (C := H) (Hom.cofreeLift (C := H) r)
  have : Mono φ := ConcreteCategory.mono_of_injective φ hi
  let S : ShortComplex (ComoduleCat.{u, v, max v w} k H) :=
    ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.ShortExact := cokernelSequence_shortExact φ
  -- A fixed vector of the cokernel lifts to a fixed vector `n ⊗ 1`, which is in the image of `φ`.
  have hfix (z : fixedSubcomodule k H S.X₃) : z = 0 := by
    obtain ⟨y, rfl⟩ :=
      (Cohomology.shortExact_map_fixedFunctor k H S hS h).moduleCat_surjective_g z
    obtain ⟨n, rfl⟩ := (cofreeFixedEquiv k H (fixedSubcomodule k H V)).surjective y
    refine Subtype.ext ((Hom.fixedMap_apply _ _).trans ?_)
    have hn : Hom.cofreeLift (C := H) r n = n ⊗ₜ[k] (1 : H) := by
      rw [LinearMap.cofreeLift_apply_of_mem_fixedSubcomodule r n.property, hr]
    refine (congrArg S.g ((cofreeFixedEquiv_apply n).trans hn.symm)).trans ?_
    exact (S.comoduleCat_exact_iff_function_exact.mp hS.exact).apply_apply_eq_zero n
  have hsub : Subsingleton S.X₃ := by
    by_contra hns
    have := not_subsingleton_iff_nontrivial.mp hns
    obtain ⟨z, hz, hzc⟩ := hasNonzeroFixedVector_iff.mp (hH.hasNonzeroFixedVector (M := S.X₃))
    exact hz (congrArg Subtype.val (hfix ⟨z, mem_fixedSubcomodule.mpr hzc⟩))
  exact fun x ↦ (S.comoduleCat_exact_iff_function_exact.mp hS.exact x).mp (Subsingleton.elim _ _)

/-- A representation `V` of a unipotent group `U` with `H¹(U, V) = 0` is isomorphic to the cofree
comodule `Vᵁ ⊗ O(U)`, by an isomorphism that sends a fixed vector `m` to `m ⊗ 1`. -/
theorem exists_iso_cofree_of_isZero_cohomology_one
    (h : IsZero (cohomology.{u, v, max v w} k H V 1)) :
    ∃ e : V ≅ ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)),
      ∀ m : fixedSubcomodule k H V, e.hom (m : V) = m ⊗ₜ[k] (1 : H) := by
  obtain ⟨r, hr⟩ := (fixedSubcomodule k H V).toSubmodule.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hr' (m : fixedSubcomodule k H V) : r m = m := LinearMap.congr_fun hr m
  let φ := Hom.cofreeLift (C := H) r
  exact ⟨ComoduleCat.isoOfLinearEquiv k H
    (N := ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)))
    (LinearEquiv.ofBijective φ.toLinearMap
      (hH.cofreeLift_bijective_of_isZero_cohomology_one h r hr')) φ.map_coact,
    fun m ↦ by
      -- The codomain of the bundled equivalence is the carrier of a cofree ModuleCat.of,
      -- while φ targets the tensor product itself. erw matches across this wrapper.
      -- After hr', rfl identifies the same fixed vector in these two carriers.
      erw [ComoduleCat.isoOfLinearEquiv_hom_apply, LinearEquiv.ofBijective_apply]
      exact (LinearMap.cofreeLift_apply_of_mem_fixedSubcomodule r m.property).trans
        (by rw [hr']; rfl)⟩

/-- **A representation `V` of a unipotent group `U` is injective if and only if `H¹(U, V) = 0`.** -/
theorem injective_iff_isZero_cohomology_one :
    Injective V ↔ IsZero (cohomology.{u, v, max v w} k H V 1) := by
  refine ⟨fun _ ↦ Cohomology.isZero_cohomology_succ_of_injective k H V 0, fun h ↦ ?_⟩
  obtain ⟨e, -⟩ := hH.exists_iso_cofree_of_isZero_cohomology_one h
  -- Infer injectivity before substituting the fixed submodule to avoid a typeclass timeout.
  exact Injective.of_iso e.symm
    ((fun (N : ModuleCat.{max v w} k) ↦
      (inferInstance : Injective (ComoduleCat.cofree k H N)))
      (ModuleCat.of k (fixedSubcomodule k H V)))

/-- If `H¹(U, V) = 0` for a representation `V` of a unipotent group `U`, then `Hⁿ(U, V) = 0` for all
`n > 0`. -/
theorem isZero_cohomology_succ_of_isZero_cohomology_one
    (h : IsZero (cohomology.{u, v, max v w} k H V 1)) (n : ℕ) :
    IsZero (cohomology.{u, v, max v w} k H V (n + 1)) :=
  have := hH.injective_iff_isZero_cohomology_one.mpr h
  Cohomology.isZero_cohomology_succ_of_injective k H V n

end General

section Trivial

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))

private theorem scalar_eq_of_tmul_one {S : Submodule k k} {n m : S} {z : H}
    (hm : (m : k) = 1) (h : n ⊗ₜ[k] (1 : H) = m ⊗ₜ[k] z) :
    algebraMap k H (n : k) = z := by
  have hz := congrArg (fun t ↦ TensorProduct.lid k H (S.subtype.rTensor H t)) h
  simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul] at hz
  simpa [hm, Algebra.smul_def] using hz

attribute [local instance] Comodule.trivial

include hH in
/-- For a unipotent group, vanishing of the first cohomology of the trivial representation
implies that its coordinate algebra consists of constants. -/
theorem algebraMap_bijective_of_isZero_cohomology_one
    (h : IsZero (cohomology.{u, u, u} k H (ComoduleCat.trivial k H) 1)) :
    Function.Bijective (algebraMap k H) := by
  let V := ComoduleCat.trivial k H
  refine (exists_iso_cofree_of_isZero_cohomology_one.{u, u, u} hH (V := V) ?_).elim ?_
  · -- The hypothesis uses the field's additive group on k. The cofree criterion uses
    -- the group reconstructed from the bundled comodule's module over k. Their additions
    -- agree definitionally, so AddCommGroup.ext identifies the two structures.
    convert h using 3
    exact AddCommGroup.ext rfl
  intro e he
  let m : fixedSubcomodule k H V := ⟨1, mem_fixedSubcomodule.mpr (by simp [V])⟩
  refine ⟨Bialgebra.algebraMap_injective H, fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective (m ⊗ₜ[k] z)
  let n : fixedSubcomodule k H V := ⟨x, mem_fixedSubcomodule.mpr (by simp [V])⟩
  -- The carrier of V is k with the trivial coaction. Thus n and m lie in the same
  -- submodule of k, with m represented by 1. The cofree carrier on ModuleCat.of k S
  -- is S ⊗[k] H by definition, so he and hx give the required tensor equality.
  exact ⟨x, scalar_eq_of_tmul_one (S := (fixedSubcomodule k H k).toSubmodule)
    (n := n) (m := m) rfl ((he n).symm.trans hx)⟩

include hH in
/-- **A nontrivial unipotent group has a nonzero homomorphism to `𝔾ₐ`**: if the coordinate algebra
of a unipotent group is not just the scalars, it has a nonzero primitive element. -/
theorem exists_isPrimitiveElem_ne_zero (h : ¬Function.Surjective (algebraMap k H)) :
    ∃ x : H, Bialgebra.IsPrimitiveElem k x ∧ x ≠ 0 := by
  by_contra! hzero
  have : Subsingleton (Coalgebra.skewPrimitive k (1 : H) 1) :=
    subsingleton_of_forall_eq 0 fun x ↦
      Subtype.ext (hzero x (Coalgebra.mem_skewPrimitive.mp x.property))
  have hcoact (r : k) : coact (R := k) (C := H) r = r ⊗ₜ[k] (1 : H) := by simp
  exact h (hH.algebraMap_bijective_of_isZero_cohomology_one (ModuleCat.isZero_iff_subsingleton.mpr
    (cohomologyOneEquivPrimitiveElements hcoact).injective.subsingleton)).2

end Trivial

end TauCeti.unipotentCommHopfAlgProperty
