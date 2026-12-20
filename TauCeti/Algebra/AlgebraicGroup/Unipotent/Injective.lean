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
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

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

The statement is false for other groups. For example, every representation of the multiplicative
group has `H¹ = 0`, but the trivial representation is not of the form `Vᴳ ⊗ O(G)`.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.injective_of_forall_mem_fixedSubcomodule`: a morphism is
  injective if it is injective on the fixed vectors.
* `TauCeti.unipotentCommHopfAlgProperty.exists_iso_cofree`: if `H¹(U, V) = 0`, then
  `V ≅ Vᵁ ⊗ O(U)`.
* `TauCeti.unipotentCommHopfAlgProperty.injective_iff_isZero_cohomology_one`: `V` is injective if
  and only if `H¹(U, V) = 0`.
* `TauCeti.unipotentCommHopfAlgProperty.isZero_cohomology_succ`: if `H¹(U, V) = 0`, then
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

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- A morphism of representations of a unipotent group is injective if it is injective on the fixed
vectors. -/
theorem injective_of_forall_mem_fixedSubcomodule {M N : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] [AddCommGroup N] [Module k N] [Comodule k H N] (f : Hom k H M N)
    (hf : ∀ m ∈ fixedSubcomodule k H M, f m = 0 → m = 0) : Function.Injective f := by
  by_contra h
  have hker : f.ker ≠ ⊥ := fun hk ↦ h <| (injective_iff_map_eq_zero f).mpr fun m hm ↦ by
    have : m ∈ f.ker := by simpa using hm
    simpa [hk] using this
  obtain ⟨m, hm, hm₀, hfix⟩ := hH.exists_mem_ne_zero_lTensor_coact_eq_tmul_one
    (CoalgHom.id k H) hker
  exact hm₀ (hf m (mem_fixedSubcomodule.mpr (by simpa using hfix)) (by simpa using hm))

omit hH in
/-- The morphism `M → Mᵁ ⊗ O(U)` given by a projection `r` onto the fixed vectors sends a fixed
vector `m` to `m ⊗ 1`. -/
theorem _root_.TauCeti.Comodule.cofreeLift_apply_of_mem_fixedSubcomodule {M : Type*}
    [AddCommGroup M] [Module k M] [Comodule k H M] (r : M →ₗ[k] fixedSubcomodule k H M)
    (hr : ∀ m : fixedSubcomodule k H M, r m = m) (m : fixedSubcomodule k H M) :
    Hom.cofreeLift (C := H) r m = m ⊗ₜ[k] (1 : H) := by
  rw [Hom.cofreeLift_apply, mem_fixedSubcomodule.mp m.property, LinearMap.rTensor_tmul, hr]

/-- Let `r` be a linear projection of a representation `M` of a unipotent group `U` onto its fixed
vectors. The morphism `M → Mᵁ ⊗ O(U)` given by `r` is injective. -/
theorem cofreeLift_injective {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    (r : M →ₗ[k] fixedSubcomodule k H M) (hr : ∀ m : fixedSubcomodule k H M, r m = m) :
    Function.Injective (Hom.cofreeLift (C := H) r) := by
  refine hH.injective_of_forall_mem_fixedSubcomodule _ fun m hm h ↦ ?_
  have h' : cofreeFixedEquiv k H (fixedSubcomodule k H M) ⟨m, hm⟩ = 0 := Subtype.ext <|
    (cofreeFixedEquiv_apply _).trans
      ((cofreeLift_apply_of_mem_fixedSubcomodule r hr ⟨m, hm⟩).symm.trans h)
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).mp h')

variable {V : ComoduleCat.{u, v, max v w} k H}

/-- Let `r` be a linear projection of a representation `V` of a unipotent group `U` onto its fixed
vectors. If `H¹(U, V) = 0`, then the morphism `V → Vᵁ ⊗ O(U)` given by `r` is bijective. -/
theorem cofreeLift_bijective (h : IsZero (cohomology.{u, v, max v w} k H V 1))
    (r : V →ₗ[k] fixedSubcomodule k H V) (hr : ∀ m : fixedSubcomodule k H V, r m = m) :
    Function.Bijective (Hom.cofreeLift (C := H) r) := by
  refine ⟨hH.cofreeLift_injective r hr, ?_⟩
  let φ : V ⟶ ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)) :=
    ComoduleCat.ofHom (R := k) (C := H) (Hom.cofreeLift (C := H) r)
  have : Mono φ := (forget₂ _ (ModuleCat.{max v w} k)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (by exact hH.cofreeLift_injective r hr))
  let S : ShortComplex (ComoduleCat.{u, v, max v w} k H) :=
    ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.ShortExact := cokernelSequence_shortExact φ
  -- A fixed vector of the cokernel lifts to a fixed vector `n ⊗ 1`, which is in the image of `φ`.
  have hfix (z : fixedSubcomodule k H S.X₃) : z = 0 := by
    obtain ⟨y, rfl⟩ := (Cohomology.δ_zero_eq_zero_iff hS z).mp
      ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)
    obtain ⟨n, rfl⟩ := (cofreeFixedEquiv k H (fixedSubcomodule k H V)).surjective y
    refine Subtype.ext ((Hom.fixedMap_apply _ _).trans ?_)
    refine (congrArg S.g ((cofreeFixedEquiv_apply n).trans
      (cofreeLift_apply_of_mem_fixedSubcomodule r hr n).symm)).trans ?_
    exact congrArg (fun g : V ⟶ S.X₃ ↦ g n) S.zero
  have hsub : Subsingleton S.X₃ := by
    by_contra hns
    have := not_subsingleton_iff_nontrivial.mp hns
    obtain ⟨z, hz, hzc⟩ := hasNonzeroFixedVector_iff.mp (hH.hasNonzeroFixedVector (M := S.X₃))
    exact hz (congrArg Subtype.val (hfix ⟨z, mem_fixedSubcomodule.mpr hzc⟩))
  exact fun x ↦ (S.comoduleCat_exact_iff_function_exact.mp hS.exact x).mp (Subsingleton.elim _ _)

/-- A representation `V` of a unipotent group `U` with `H¹(U, V) = 0` is isomorphic to the cofree
comodule `Vᵁ ⊗ O(U)`, by an isomorphism that sends a fixed vector `m` to `m ⊗ 1`. -/
theorem exists_iso_cofree (h : IsZero (cohomology.{u, v, max v w} k H V 1)) :
    ∃ e : V ≅ ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)),
      ∀ m : fixedSubcomodule k H V, e.hom (m : V) = m ⊗ₜ[k] (1 : H) := by
  obtain ⟨r, hr⟩ := (fixedSubcomodule k H V).toSubmodule.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hr' (m : fixedSubcomodule k H V) : r m = m := LinearMap.congr_fun hr m
  let φ := Hom.cofreeLift (C := H) r
  exact ⟨ComoduleCat.isoOfLinearEquiv k H
    (N := ComoduleCat.cofree k H (ModuleCat.of k (fixedSubcomodule k H V)))
    (LinearEquiv.ofBijective φ.toLinearMap (hH.cofreeLift_bijective h r hr')) φ.map_coact,
    cofreeLift_apply_of_mem_fixedSubcomodule r hr'⟩

/-- **A representation `V` of a unipotent group `U` is injective if and only if `H¹(U, V) = 0`.** -/
theorem injective_iff_isZero_cohomology_one :
    Injective V ↔ IsZero (cohomology.{u, v, max v w} k H V 1) := by
  refine ⟨fun _ ↦ Cohomology.isZero_cohomology_succ_of_injective k H V 0, fun h ↦ ?_⟩
  obtain ⟨e, -⟩ := hH.exists_iso_cofree h
  let N := ModuleCat.of k (fixedSubcomodule k H V)
  have : Module.Injective k N := Module.injective_of_isSemisimpleRing k N
  have : Injective N := Module.injective_object_of_injective_module k N
  have : Injective (ComoduleCat.cofree k H N) :=
    Injective.injective_of_adjoint (ComoduleCat.cofreeAdjunction.{u, v, w} k H) N
  exact Injective.of_iso e.symm this

/-- If `H¹(U, V) = 0` for a representation `V` of a unipotent group `U`, then `Hⁿ(U, V) = 0` for all
`n > 0`. -/
theorem isZero_cohomology_succ (h : IsZero (cohomology.{u, v, max v w} k H V 1)) (n : ℕ) :
    IsZero (cohomology.{u, v, max v w} k H V (n + 1)) :=
  have := hH.injective_iff_isZero_cohomology_one.mpr h
  Cohomology.isZero_cohomology_succ_of_injective k H V n

end TauCeti.unipotentCommHopfAlgProperty
