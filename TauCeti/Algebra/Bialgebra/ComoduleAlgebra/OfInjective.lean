/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.OfInjective
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Comodule algebras from injective algebra maps

Let `H` be a flat `R`-bialgebra, let `A` be a right `H`-comodule algebra and let `i : S → A` be an
injective homomorphism of `R`-algebras. If the coaction of `A` sends the image of `S` into the
range of `S ⊗[R] H → A ⊗[R] H`, then `S` is a comodule algebra and `i` is a map of comodules. This
is the comodule-algebra version of `TauCeti.Comodule.ofInjective`.

The condition holds when the image of `S` consists of the common fixed points of a family of
comodule endomorphisms of `A` and `H` is projective over `R`. For a group that acts on `A` by
automorphisms compatible with the coaction, the fixed subalgebra is therefore again a comodule
algebra.

## Main declarations

* `TauCeti.ComoduleAlgebra.coactOfInjective`: the induced coaction, with its characterization
  `TauCeti.ComoduleAlgebra.map_coactOfInjective`.
* `TauCeti.ComoduleAlgebra.ofInjective`: the induced comodule algebra.
* `TauCeti.ComoduleAlgebra.coact_mem_range_map_of_forall_apply_eq`: the condition on the coaction
  holds for the common fixed points of a family of comodule endomorphisms.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §4.1 (comodule algebras).
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

universe u v w x

section OfInjective

variable {R : Type u} {H : Type v} {A : Type w} {S : Type x} [CommSemiring R] [Semiring H]
  [Bialgebra R H] [Module.Flat R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [Semiring S] [Algebra R S]

omit [ComoduleAlgebra R H A] in
/-- For flat `H`, the map `S ⊗[R] H → A ⊗[R] H` of an injective algebra map is injective. -/
private theorem map_id_injective (i : S →ₐ[R] A) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map i (AlgHom.id R H)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toLinearMap hi

/-- The coaction `S → S ⊗[R] H` induced along an injective algebra map `i : S → A` into a comodule
algebra: the factorization of `coact ∘ i` through `i ⊗ id`. -/
noncomputable def coactOfInjective (i : S →ₐ[R] A) (hi : Function.Injective i)
    (h : ∀ s, Comodule.coact (R := R) (C := H) (i s) ∈
      (Algebra.TensorProduct.map i (AlgHom.id R H)).range) : S →ₐ[R] S ⊗[R] H :=
  ((coactAlgHom R H A).comp i).codRestrictOfInjective
    (Algebra.TensorProduct.map i (AlgHom.id R H)) (map_id_injective i hi)
    fun s ↦ by simpa using h s

/-- The induced coaction, mapped back into `A ⊗[R] H`, is the coaction of `A`. -/
@[simp]
theorem map_coactOfInjective (i : S →ₐ[R] A) (hi : Function.Injective i)
    (h : ∀ s, Comodule.coact (R := R) (C := H) (i s) ∈
      (Algebra.TensorProduct.map i (AlgHom.id R H)).range) (s : S) :
    Algebra.TensorProduct.map i (AlgHom.id R H) (coactOfInjective i hi h s) =
      Comodule.coact (R := R) (C := H) (i s) := by
  rw [coactOfInjective, AlgHom.codRestrictOfInjective_comp_apply, AlgHom.comp_apply,
    coactAlgHom_apply]

/-- An algebra `S` with an injective algebra map `i : S → A` into a comodule algebra over a flat
bialgebra `H` is a comodule algebra when the coaction of `A` sends `i s` into the range of
`S ⊗ H → A ⊗ H` for every `s`. The coaction is the only one for which `i` is a map of comodules.
It depends on `i`, so it is not a global instance. -/
@[implicit_reducible]
noncomputable def ofInjective (i : S →ₐ[R] A) (hi : Function.Injective i)
    (h : ∀ s, Comodule.coact (R := R) (C := H) (i s) ∈
      (Algebra.TensorProduct.map i (AlgHom.id R H)).range) : ComoduleAlgebra R H S where
  toComodule := Comodule.ofInjective (coactOfInjective i hi h).toLinearMap i.toLinearMap hi
    (Module.Flat.rTensor_preserves_injective_linearMap _ hi)
    (LinearMap.ext fun s ↦ map_coactOfInjective i hi h s)
  coact_one := (IsRightComoduleAlgebra.of_toLinearMap_eq_coact
    (Comodule.ofInjective_coact ..).symm).coact_one
  coact_mul := (IsRightComoduleAlgebra.of_toLinearMap_eq_coact
    (Comodule.ofInjective_coact ..).symm).coact_mul

/-- The coaction of `ComoduleAlgebra.ofInjective` is `ComoduleAlgebra.coactOfInjective`. -/
@[simp]
theorem coact_ofInjective (i : S →ₐ[R] A) (hi : Function.Injective i)
    (h : ∀ s, Comodule.coact (R := R) (C := H) (i s) ∈
      (Algebra.TensorProduct.map i (AlgHom.id R H)).range) (s : S) :
    letI := ofInjective i hi h
    Comodule.coact (R := R) (C := H) s = coactOfInjective i hi h s :=
  LinearMap.congr_fun (Comodule.ofInjective_coact _ _ _ _ _) s

end OfInjective

/-- Let `T` be a family of comodule endomorphisms of a comodule algebra `A` over a projective
bialgebra `H`, and let `i : S → A` be an algebra map whose range contains every common fixed point
of `T`. The coaction sends each common fixed point of `T` into the range of
`S ⊗[R] H → A ⊗[R] H`. -/
theorem coact_mem_range_map_of_forall_apply_eq {R : Type u} {H : Type v} {A : Type w} {S : Type x}
    [CommRing R] [Ring H] [Bialgebra R H] [Module.Projective R H] [Ring A] [Algebra R A]
    [ComoduleAlgebra R H A] [Semiring S] [Algebra R S] {ι : Type*} (T : ι → Comodule.Hom R H A A)
    (i : S →ₐ[R] A) (hi : ∀ a, (∀ j, T j a = a) → a ∈ i.range) {a : A} (ha : ∀ j, T j a = a) :
    Comodule.coact (R := R) (C := H) a ∈ (Algebra.TensorProduct.map i (AlgHom.id R H)).range := by
  have h := (TensorProduct.forall_lTensor_eq_zero_iff_mem_range (M := H)
    (fun j ↦ (T j).toLinearMap - LinearMap.id)
    (TensorProduct.comm R A H (Comodule.coact (R := R) (C := H) a))).mp fun j ↦ by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, ← LinearMap.comm_comp_rTensor_comp_comm_eq]
      simp [Comodule.Hom.map_coact_apply, LinearMap.rTensor_def, ha]
  obtain ⟨y, hy⟩ := h
  rw [← (TensorProduct.comm R A H).symm_apply_apply (Comodule.coact (R := R) (C := H) a), ← hy]
  clear hy
  induction y with
  | add y z hy hz => simpa only [map_add] using add_mem hy hz
  | tmul c m =>
    obtain ⟨s, hs⟩ := hi m fun j ↦ by
      simpa [sub_eq_zero] using (Submodule.mem_iInf _).mp m.property j
    exact ⟨s ⊗ₜ c, by simpa using congrArg (· ⊗ₜ[R] c) hs⟩

end TauCeti.ComoduleAlgebra
