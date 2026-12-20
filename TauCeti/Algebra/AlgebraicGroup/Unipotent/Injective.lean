/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Fixed
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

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

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.injective_of_forall_mem_fixedSubcomodule`: a morphism is
  injective if it is injective on the fixed vectors.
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

/-- Let `r` be a linear projection of a representation `M` of a unipotent group `U` onto its fixed
vectors. The morphism `M → Mᵁ ⊗ O(U)` given by `r` is injective. -/
theorem cofreeLift_injective {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    (r : M →ₗ[k] fixedSubcomodule k H M) (hr : ∀ m : fixedSubcomodule k H M, r m = m) :
    Function.Injective (Hom.cofreeLift (C := H) r) := by
  refine hH.injective_of_forall_mem_fixedSubcomodule _ fun m hm h ↦ ?_
  have h' : cofreeFixedEquiv k H (fixedSubcomodule k H M) ⟨m, hm⟩ = 0 := Subtype.ext <|
    (cofreeFixedEquiv_apply _).trans
      (by rw [← hr ⟨m, hm⟩, ← Hom.cofreeLift_apply_of_mem_fixedSubcomodule r hm]; exact h)
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).mp h')

variable {V : ComoduleCat.{u, v, max v w} k H}

/-- Let `r` be a linear projection of a representation `V` of a unipotent group `U` onto its fixed
vectors. If `H¹(U, V) = 0`, then the morphism `V → Vᵁ ⊗ O(U)` given by `r` is bijective. -/
theorem cofreeLift_bijective_of_isZero_cohomology_one
    (h : IsZero (cohomology.{u, v, max v w} k H V 1))
    (r : V →ₗ[k] fixedSubcomodule k H V) (hr : ∀ m : fixedSubcomodule k H V, r m = m) :
    Function.Bijective (Hom.cofreeLift (C := H) r) := by
  have hi := hH.cofreeLift_injective r hr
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
      rw [Hom.cofreeLift_apply_of_mem_fixedSubcomodule r n.property, hr]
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
      exact (Hom.cofreeLift_apply_of_mem_fixedSubcomodule r m.property).trans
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

include hH in
/-- For a unipotent group, vanishing of the first cohomology of the trivial representation
implies that its coordinate algebra consists of constants. -/
theorem algebraMap_bijective_of_isZero_cohomology_one
    (h : letI := Comodule.trivial (R := k) (C := H) (M := k)
      IsZero ((cohomologyFunctor.{u, u, u} k H 1).obj (ComoduleCat.of k H k))) :
    Function.Bijective (algebraMap k H) := by
  let : Comodule k H k := Comodule.trivial
  let V := ComoduleCat.of k H k
  rw [cohomologyFunctor_obj] at h
  obtain ⟨e, he⟩ := exists_iso_cofree_of_isZero_cohomology_one.{u, u, u} hH (V := V) h
  let m : fixedSubcomodule k H V := ⟨1, mem_fixedSubcomodule.mpr (by simp [V])⟩
  refine ⟨Bialgebra.algebraMap_injective H, fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective (m ⊗ₜ[k] z)
  let n : fixedSubcomodule k H V := ⟨x, mem_fixedSubcomodule.mpr (by simp [V])⟩
  exact ⟨x, scalar_eq_of_tmul_one (S := (fixedSubcomodule k H k).toSubmodule)
    (n := n) (m := m) rfl ((he n).symm.trans hx)⟩

end Trivial

end TauCeti.unipotentCommHopfAlgProperty
