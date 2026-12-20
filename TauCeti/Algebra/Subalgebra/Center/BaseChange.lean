/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The centre commutes with flat base change

Let `A` be a finitely generated algebra over a commutative ring `R`, not necessarily commutative,
and `B` a flat commutative `R`-algebra. The centre of the `B`-algebra `B ⊗[R] A` is the base change
of the centre of `A`, and `B ⊗[R] Z(A) → B ⊗[R] A` is injective, so `B ⊗[R] Z(A) ≅ Z(B ⊗[R] A)`.

An element of `B ⊗[R] A` is central exactly when it commutes with `1 ⊗ c` for the elements `c` of
a set of algebra generators of `A`. For a finite such set `s`, the centre of `A` is therefore the
kernel of the `R`-linear map `a ↦ (a c - c a)_{c ∈ s}` into `A^s`. Flat base change preserves
kernels (`LinearMap.ker_baseChange`), and the base change of this map is the same map for
`B ⊗[R] A` and the generators `1 ⊗ c`.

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
    x ∈ Subalgebra.center B (B ⊗[R] A) ↔ ∀ c ∈ s, Commute x ((1 : B) ⊗ₜ[R] c) := by
  refine ⟨fun hx c _ ↦ ((Subalgebra.mem_center_iff.mp hx) _).symm, fun h ↦ ?_⟩
  refine Subalgebra.mem_center_iff.mpr fun g ↦ ?_
  -- The elements `1 ⊗ c` generate `B ⊗[R] A` as a `B`-algebra, and `x` commutes with each.
  have hg : g ∈ Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' s) := by
    rw [Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := B) s hs]
    exact Algebra.mem_top
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hg ?_).eq.symm
  rintro _ ⟨c, hc, rfl⟩
  exact h c hc

end Semiring

variable {R A : Type*} (B : Type*) [CommRing R] [Ring A] [Algebra R A] [CommRing B] [Algebra R B]

namespace TauCeti

variable (R A) in
/-- The commutators with the elements of a finite set `s`, as an `R`-linear map `A → A^s`. -/
private noncomputable def commutatorMap (s : Finset A) : A →ₗ[R] (s → A) :=
  LinearMap.pi fun c ↦ LinearMap.mulRight R (c : A) - LinearMap.mulLeft R (c : A)

private theorem commutatorMap_apply (s : Finset A) (a : A) (c : s) :
    commutatorMap R A s a c = a * c - c * a :=
  rfl

/-- The base change of the commutator map with `s` is the commutator map with the elements
`1 ⊗ c`, `c ∈ s`, of `B ⊗[R] A`. -/
private theorem piRight_baseChange_commutatorMap [DecidableEq A] (s : Finset A) (x : B ⊗[R] A)
    (c : s) :
    piRight R B B (fun _ : s ↦ A) ((commutatorMap R A s).baseChange B x) c =
      x * (1 : B) ⊗ₜ[R] (c : A) - (1 : B) ⊗ₜ[R] (c : A) * x := by
  induction x using TensorProduct.inductionOn with
  | tmul b a => simp [commutatorMap_apply, tmul_sub]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, add_mul, mul_add]
    abel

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
    simp only [LinearMap.mem_ker, Subalgebra.mem_toSubmodule, funext_iff, commutatorMap_apply,
      Pi.zero_apply, sub_eq_zero]
    refine ⟨fun h ↦ Subalgebra.mem_center_iff.mpr fun g ↦ ?_,
      fun h c ↦ ((Subalgebra.mem_center_iff.mp h) c).symm⟩
    -- An element commuting with the generators commutes with everything.
    have hg : g ∈ Algebra.adjoin R (s : Set A) := by rw [hs]; exact Algebra.mem_top
    exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hg fun c hc ↦ h ⟨c, hc⟩).eq.symm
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
