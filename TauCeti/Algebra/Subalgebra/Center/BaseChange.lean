/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Subalgebra.Center.Basic
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Subalgebra.Center.Generators
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The centre commutes with flat base change

Let `A` be a finitely generated algebra over a commutative ring `R`, not necessarily commutative,
and `B` a flat commutative `R`-algebra. The centre of the `B`-algebra `B ⊗[R] A` is the base change
of the centre of `A`, and `B ⊗[R] Z(A) → B ⊗[R] A` is injective, so `B ⊗[R] Z(A) ≅ Z(B ⊗[R] A)`.

Centrality is detected on algebra generators
(`Subalgebra.mem_center_iff_forall_commute_of_adjoin_eq_top`), and the elements `1 ⊗ c` for `c`
in a set of algebra generators of `A` generate `B ⊗[R] A` as a `B`-algebra. For a finite set `s`
of generators, the centre of `A` is therefore the kernel of the `R`-linear map
`a ↦ (c a - a c)_{c ∈ s}` into `A^s`. Flat base change preserves kernels
(`LinearMap.ker_baseChange`), and the base change of this map is the same map for `B ⊗[R] A` and
the generators `1 ⊗ c`.

`Subalgebra.center_tensorProduct_eq_range_of_free` is the case of a free `B`, with no finiteness
condition on `A`. For a flat `B` the proof uses that `A` is finitely generated: the centre is the
intersection of the kernels of the commutators with all elements of `A`, and flat base change
preserves finite intersections of submodules but not infinite ones.

## Main results

* `Subalgebra.mem_center_tensorProduct_iff_forall_commute`: an element of `B ⊗[R] A` is central
  exactly when it commutes with `1 ⊗ c` for every element `c` of a set of algebra generators of
  `A`. This holds over commutative semirings, with no flatness or finiteness.
* `Subalgebra.baseChange_center`: the centre of `B ⊗[R] A` is the base change of the centre of `A`.
* `Subalgebra.centerBaseChangeEquiv`: the `B`-algebra isomorphism `B ⊗[R] Z(A) ≃ Z(B ⊗[R] A)`,
  which is the map induced by the inclusion of the centre
  (`Subalgebra.coe_centerBaseChangeEquiv_apply`).
* `Subalgebra.comp_centerCongr_symm_of_one_tmul`: if `A → B ⊗[R] A` is injective, an automorphism
  of `A` which extends to a map of `B ⊗[R] A` fixing `1 ⊗ z` for central `z` preserves every algebra
  homomorphism out of the centre of `A`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Proposition C.2.2 (p. 309): the centre of the
  even Clifford algebra `C₀(V, q)` of an even-rank quadratic space is computed after a base change
  that splits `q` (étale-locally, by Lemma C.2.1), which needs the formation of the centre to
  commute with flat base change.
-/

public section

open TensorProduct

section Semiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B]

/-- **Central elements of a base change.** For a set `s` of algebra generators of `A`, an element
of `B ⊗[R] A` is central in the `B`-algebra `B ⊗[R] A` exactly when it commutes with `1 ⊗ c` for
every `c ∈ s`. -/
theorem Subalgebra.mem_center_tensorProduct_iff_forall_commute {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) {x : B ⊗[R] A} :
    x ∈ Subalgebra.center B (B ⊗[R] A) ↔ ∀ c ∈ s, Commute ((1 : B) ⊗ₜ[R] c) x :=
  -- The elements `1 ⊗ c` generate `B ⊗[R] A` as a `B`-algebra.
  (mem_center_iff_forall_commute_of_adjoin_eq_top
    (Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := B) s hs)).trans Set.forall_mem_image

/-- Let `A → B ⊗[R] A` be injective. If an automorphism `f` of `A` extends to a map of `B ⊗[R] A`
which fixes the image of the centre of `A`, then `f` preserves every algebra homomorphism out of the
centre, in particular every central character. -/
theorem Subalgebra.comp_centerCongr_symm_of_one_tmul
    (hB : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] B ⊗[R] A))
    {C : Type*} [Semiring C] [Algebra R C] {e : B ⊗[R] A → B ⊗[R] A} {f : A ≃ₐ[R] A}
    (he : ∀ z : Subalgebra.center R A, e ((1 : B) ⊗ₜ[R] (z : A)) = 1 ⊗ₜ[R] (z : A))
    (hf : ∀ x, e ((1 : B) ⊗ₜ[R] x) = 1 ⊗ₜ[R] f x) (χ : Subalgebra.center R A →ₐ[R] C) :
    χ.comp (Subalgebra.centerCongr f.symm).toAlgHom = χ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq
    (fun z ↦ hB ((hf z).symm.trans (he z))) χ

end Semiring

variable {R A : Type*} (B : Type*) [CommRing R] [Ring A] [Algebra R A] [CommRing B] [Algebra R B]

namespace TauCeti

variable (R A) in
/-- The commutators `a ↦ (c a - a c)_{c ∈ s}` with the elements of a finite set `s`, as an
`R`-linear map `A → A^s`. -/
private noncomputable def commutatorMap (s : Finset A) : A →ₗ[R] (s → A) :=
  LinearMap.pi fun c ↦ LinearMap.mulLeft R (c : A) - LinearMap.mulRight R (c : A)

private theorem commutatorMap_apply (s : Finset A) (a : A) (c : s) :
    commutatorMap R A s a c = c * a - a * c :=
  rfl

/-- The base change of the commutator map with `s` is the commutator map with the elements
`1 ⊗ c`, `c ∈ s`, of `B ⊗[R] A`. -/
private theorem piRight_baseChange_commutatorMap [DecidableEq A] (s : Finset A) (x : B ⊗[R] A)
    (c : s) :
    piRight R B B (fun _ : s ↦ A) ((commutatorMap R A s).baseChange B x) c =
      (1 : B) ⊗ₜ[R] (c : A) * x - x * (1 : B) ⊗ₜ[R] (c : A) := by
  -- Tensoring multiplication by `c` on `A` with `B` is multiplication by `1 ⊗ c`.
  have hl : (LinearMap.mulLeft R (c : A)).lTensor B =
      LinearMap.mulLeft R ((1 : B) ⊗ₜ[R] (c : A)) := by
    rw [LinearMap.mulLeft_tmul, LinearMap.mulLeft_one, LinearMap.lTensor_def]
  have hr : (LinearMap.mulRight R (c : A)).lTensor B =
      LinearMap.mulRight R ((1 : B) ⊗ₜ[R] (c : A)) := by
    rw [LinearMap.mulRight_tmul, LinearMap.mulRight_one, LinearMap.lTensor_def]
  simp only [commutatorMap, LinearMap.baseChange_eq_lTensor, piRight_apply, piRightHom_lTensor_pi,
    LinearMap.lTensor_sub, LinearMap.sub_apply, hl, hr, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]

end TauCeti

open TauCeti

/-- **The centre commutes with flat base change.** For a finitely generated algebra `A` over `R`
and a flat commutative `R`-algebra `B`, the centre of the `B`-algebra `B ⊗[R] A` is the base change
of the centre of `A`. -/
theorem Subalgebra.baseChange_center [Module.Flat R B] [Algebra.FiniteType R A] :
    (Subalgebra.center R A).baseChange B = Subalgebra.center B (B ⊗[R] A) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  -- The centre of `A` is the kernel of the commutator map with the generators `s`.
  have hker : LinearMap.ker (commutatorMap R A s) = Subalgebra.toSubmodule (center R A) := by
    ext a
    rw [LinearMap.mem_ker, Subalgebra.mem_toSubmodule,
      mem_center_iff_forall_commute_of_adjoin_eq_top hs, funext_iff]
    simp only [commutatorMap_apply, Pi.zero_apply, sub_eq_zero, Subtype.forall, Finset.mem_coe,
      commute_iff_eq]
  ext x
  rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange, ← hker,
    ← LinearMap.ker_baseChange, LinearMap.mem_ker,
    ← (piRight R B B (fun _ : s ↦ A)).map_eq_zero_iff, funext_iff,
    mem_center_tensorProduct_iff_forall_commute hs]
  simp only [piRight_baseChange_commutatorMap, Pi.zero_apply, sub_eq_zero, Subtype.forall,
    Finset.mem_coe, commute_iff_eq]

variable (R A) in
/-- **The centre of a flat base change.** For a finitely generated algebra `A` over `R` and a flat
commutative `R`-algebra `B`, the base change `B ⊗[R] Z(A)` of the centre of `A` is the centre of
`B ⊗[R] A`, as `B`-algebras. -/
noncomputable def Subalgebra.centerBaseChangeEquiv [Module.Flat R B] [Algebra.FiniteType R A] :
    B ⊗[R] Subalgebra.center R A ≃ₐ[B] Subalgebra.center B (B ⊗[R] A) :=
  (AlgEquiv.ofInjective (Algebra.TensorProduct.map (AlgHom.id B B) (center R A).val) (by
      -- This is the base change of the injective inclusion `Z(A) ↪ A` along the flat `B`.
      rw [AlgHom.coe_tensorProduct_map_id, LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)).trans
    (Subalgebra.equivOfEq _ _ (baseChange_center B))

/-- The isomorphism `B ⊗[R] Z(A) ≃ Z(B ⊗[R] A)` is the map `B ⊗[R] Z(A) → B ⊗[R] A` induced by the
inclusion of the centre. -/
theorem Subalgebra.coe_centerBaseChangeEquiv_apply [Module.Flat R B] [Algebra.FiniteType R A]
    (x : B ⊗[R] Subalgebra.center R A) :
    (centerBaseChangeEquiv R A B x : B ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id B B) (Subalgebra.center R A).val x := by
  -- `AlgEquiv.ofInjective` and `Subalgebra.equivOfEq` keep the underlying element.
  rw [centerBaseChangeEquiv]
  rfl

/-- The isomorphism `B ⊗[R] Z(A) ≃ Z(B ⊗[R] A)` sends `b ⊗ z` to `b ⊗ z`. -/
@[simp]
theorem Subalgebra.coe_centerBaseChangeEquiv_tmul [Module.Flat R B] [Algebra.FiniteType R A]
    (b : B) (z : Subalgebra.center R A) :
    (centerBaseChangeEquiv R A B (b ⊗ₜ z) : B ⊗[R] A) = b ⊗ₜ (z : A) := by
  rw [coe_centerBaseChangeEquiv_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Subalgebra.coe_val]
