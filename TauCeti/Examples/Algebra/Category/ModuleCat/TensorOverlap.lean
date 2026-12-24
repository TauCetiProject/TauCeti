/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.TensorOverlap
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Checks for tensor-overlap descent data and their coalgebras

Let `S` be a commutative `R`-algebra and `N` an `S`-module. An overlap isomorphism
`θ : N ⊗_R S ≅ S ⊗_R N` and a coaction `d : N → S ⊗_R N` determine each other: `d n = θ (n ⊗ 1)`,
and `θ` and its inverse are the transition maps `θ_d` and `ψ_d` of `d`. These examples test the two
constructions.

* If `d m = ∑ aᵢ ⊗ nᵢ`, then `θ_d (m ⊗ b) = ∑ aᵢ ⊗ b nᵢ` and `ψ_d (s ⊗ m) = ∑ s nᵢ ⊗ aᵢ`. The
  sums do not depend on the expression of `d m`, and both formulas are balanced and additive in
  each variable.
* On the zero module `θ_d` and `ψ_d` are the unique maps between zero modules, and a coalgebra on
  the zero module gives the zero datum.
* On `S ⊗_R M` the canonical coaction is `s ⊗ m ↦ s ⊗ 1 ⊗ m`. Its transition map sends
  `(s ⊗ m) ⊗ t` to `s ⊗ (t ⊗ m)`, not to `t ⊗ (s ⊗ m)`: the two differ along `ℝ → ℂ`.
* Along the identity `R → R`, overlap data are `R`-modules: every overlap isomorphism is the
  identity of `N` under the unitors, and `d n = 1 ⊗ n`.
* Along `ℤ → ℤ/2ℤ` overlap data are still the same as coalgebras, but the canonical functor from
  `ℤ`-modules is not an equivalence: it identifies multiplication by `2` on `ℤ` with the zero map.
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped ChangeOfRings

universe u

namespace TauCeti.TensorOverlapChecks

/-! ### The transition maps of a coaction -/

section Transition

open TensorOverlap

variable {R S M P : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid P] [Module R P]
  (d : M →ₗ[S] S ⊗[R] M)

/-- The formulas `θ_d (m ⊗ b) = ∑ aᵢ ⊗ b nᵢ` and `ψ_d (s ⊗ m) = ∑ s nᵢ ⊗ aᵢ` give the same value for
any two expressions of `d m` as a sum `∑ aᵢ ⊗ nᵢ`. -/
example {ι κ : Type*} {I : Finset ι} {J : Finset κ} {a : ι → S} {n : ι → M} {a' : κ → S}
    {n' : κ → M} {m : M} (h : d m = ∑ i ∈ I, a i ⊗ₜ n i) (h' : d m = ∑ j ∈ J, a' j ⊗ₜ n' j)
    (b s : S) :
    ∑ i ∈ I, a i ⊗ₜ[R] (b • n i) = ∑ j ∈ J, a' j ⊗ₜ (b • n' j) ∧
      ∑ i ∈ I, (s • n i) ⊗ₜ[R] a i = ∑ j ∈ J, (s • n' j) ⊗ₜ a' j :=
  ⟨(transition_tmul_of_eq_sum d h b).symm.trans (transition_tmul_of_eq_sum d h' b),
    (transitionInv_tmul_of_eq_sum d h s).symm.trans (transitionInv_tmul_of_eq_sum d h' s)⟩

/-- The value of the formula for `θ_d` at `m ⊗ b` respects the relations of `M ⊗_R S`: it is
balanced over `R`, and additive in `m` and in `b`. -/
example (r : R) (m m' : M) (b b' : S) :
    (Algebra.lsmul R R M b).baseChange S (d (r • m)) =
        (Algebra.lsmul R R M (r • b)).baseChange S (d m) ∧
      (Algebra.lsmul R R M b).baseChange S (d (m + m')) =
        (Algebra.lsmul R R M b).baseChange S (d m) +
          (Algebra.lsmul R R M b).baseChange S (d m') ∧
      (Algebra.lsmul R R M (b + b')).baseChange S (d m) =
        (Algebra.lsmul R R M b).baseChange S (d m) +
          (Algebra.lsmul R R M b').baseChange S (d m) := by
  simp only [← transition_tmul]
  simp only [smul_tmul, add_tmul, tmul_add, map_add, and_self]

/-- The value of the formula for `ψ_d` at `s ⊗ m` respects the relations of `S ⊗_R M`: it is
balanced over `R`, and additive in `s` and in `m`. -/
example (r : R) (m m' : M) (s s' : S) :
    (r • s) • TensorProduct.comm R S M (d m) = s • TensorProduct.comm R S M (d (r • m)) ∧
      (s + s') • TensorProduct.comm R S M (d m) =
        s • TensorProduct.comm R S M (d m) + s' • TensorProduct.comm R S M (d m) ∧
      s • TensorProduct.comm R S M (d (m + m')) =
        s • TensorProduct.comm R S M (d m) + s • TensorProduct.comm R S M (d m') := by
  simp only [← transitionInv_tmul]
  simp only [smul_tmul, add_tmul, tmul_add, map_add, and_self]

/-- On the zero module, `θ_d` and `ψ_d` are the unique maps between zero modules. -/
example [Subsingleton M] :
    Subsingleton (M ⊗[R] S) ∧ Subsingleton (S ⊗[R] M) ∧
      (∀ θ : M ⊗[R] S →ₗ[S] S ⊗[R] M, θ = transition d) ∧
        ∀ ψ : S ⊗[R] M →ₗ[S] M ⊗[R] S, ψ = transitionInv d :=
  ⟨inferInstance, inferInstance, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- For the coaction `d (s ⊗ p) = s ⊗ 1 ⊗ p` on `S ⊗_R P`, the transition maps are
`θ_d ((s ⊗ p) ⊗ t) = s ⊗ (t ⊗ p)` and `ψ_d (s ⊗ (t ⊗ p)) = (s ⊗ p) ⊗ t`. -/
example (s t : S) (p : P) :
    transition ((TensorProduct.mk R S P 1).baseChange S) ((s ⊗ₜ p) ⊗ₜ t) = s ⊗ₜ (t ⊗ₜ p) ∧
      transitionInv ((TensorProduct.mk R S P 1).baseChange S) (s ⊗ₜ (t ⊗ₜ p)) =
        (s ⊗ₜ p) ⊗ₜ t := by
  simp [smul_tmul']

/-- The transition map of `d (s ⊗ p) = s ⊗ 1 ⊗ p` does not send `(s ⊗ p) ⊗ t` to `t ⊗ (s ⊗ p)`:
take `s = i`, `p = 1` and `t = 1` along `ℝ → ℂ`. -/
example :
    transition ((TensorProduct.mk ℝ ℂ ℝ 1).baseChange ℂ) ((Complex.I ⊗ₜ 1) ⊗ₜ 1) ≠
      1 ⊗ₜ (Complex.I ⊗ₜ 1) := fun h ↦ by
  -- `z ⊗ (w ⊗ x) ↦ Re z ⊗ x Im w` sends the left side to `0` and the right side to `1 ⊗ 1`.
  simpa using congr(TensorProduct.lid ℝ ℝ (TensorProduct.map Complex.reLm
    (Complex.imLm ∘ₗ (TensorProduct.rid ℝ ℂ).toLinearMap) $h))

end Transition

/-! ### Overlap data and coalgebras -/

section Datum

open ModuleOverlapDatum

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

local notation3 "res" N:max => (ModuleCat.restrictScalars (algebraMap R S)).obj N

/-- The coaction of the canonical datum on `S ⊗_R M` is `s ⊗ m ↦ s ⊗ 1 ⊗ m`. -/
example (M : ModuleCat.{u} R) (s : S) (m : M) :
    TensorOverlap.coaction ((canonical R S).obj M).θ.toLinearMap
        (s ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N) =
      s ⊗ₜ[R] ((1 : S) ⊗ₜ[R, algebraMap R S] m : res ((canonical R S).obj M).N) :=
  (TensorOverlap.coaction_apply _ _).trans (canonical_obj_θ_tmul M s 1 m)

/-- A coalgebra on the zero module gives the zero overlap datum. -/
example (C : (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap R S)).toComonad.Coalgebra)
    (hC : IsZero C.A) : IsZero ((ofCoalgebra R S).obj C) :=
  (forget R S).isZero_of_isZero_obj hC

end Datum

section Identity

open ModuleOverlapDatum

variable {R : Type u} [CommRing R]

local notation3 "res" N:max => (ModuleCat.restrictScalars (algebraMap R R)).obj N

/-- Along the identity `R → R`, overlap data are the same as `R`-modules. The overlap isomorphism of
every datum is the identity of `N` under the unitors `N ⊗_R R ≅ N ≅ R ⊗_R N`, and its coaction is
`n ↦ 1 ⊗ n`. -/
example : (forget R R).IsEquivalence ∧ ∀ D : ModuleOverlapDatum R R,
    (∀ x, TensorProduct.lid R (res D.N) (D.θ x) = TensorProduct.rid R (res D.N) x) ∧
      ∀ n, TensorOverlap.coaction D.θ.toLinearMap n = 1 ⊗ₜ n := by
  have := Algebra.isEpi_of_surjective_algebraMap R R fun r ↦ ⟨r, Algebra.algebraMap_self_apply r⟩
  refine ⟨inferInstance, fun D ↦ ?_⟩
  have h := TensorOverlap.apply_eq_comm_of_isEpi D.cocycle
  exact ⟨fun x ↦ by rw [h, TensorProduct.lid_comm], fun n ↦ by simp [h]⟩

end Identity

/-! ### Reduction modulo `2` -/

section ModTwo

open ModuleOverlapDatum

/-- Along `ℤ → ℤ/2ℤ`, the canonical functor identifies multiplication by `2` on `ℤ` with the zero
map. -/
theorem canonical_int_zmod_two_map_two_smul_id :
    (canonical ℤ (ZMod 2)).map ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) =
      (canonical ℤ (ZMod 2)).map 0 := by
  ext1
  rw [canonical_map_hom, canonical_map_hom, ModuleCat.extendScalars_map_smul, Functor.map_zero,
    show algebraMap ℤ (ZMod 2) 2 = 0 by decide, zero_smul]

/-- Along `ℤ → ℤ/2ℤ`, the canonical functor from `ℤ`-modules to overlap data is not faithful. -/
theorem not_faithful_canonical_int_zmod_two : ¬ (canonical ℤ (ZMod 2)).Faithful := fun _ ↦ by
  simpa using congr(($((canonical ℤ (ZMod 2)).map_injective
    canonical_int_zmod_two_map_two_smul_id)).hom (1 : ℤ))

/-- Along `ℤ → ℤ/2ℤ`, the canonical functor from `ℤ`-modules to overlap data is not an
equivalence. -/
theorem not_isEquivalence_canonical_int_zmod_two : ¬ (canonical ℤ (ZMod 2)).IsEquivalence :=
  fun _ ↦ not_faithful_canonical_int_zmod_two inferInstance

/-- Overlap data along `ℤ → ℤ/2ℤ` are the same as `ℤ/2ℤ`-modules. -/
example : (forget ℤ (ZMod 2)).IsEquivalence :=
  have := Algebra.isEpi_of_surjective_algebraMap ℤ (ZMod 2) (ZMod.ringHom_surjective _)
  inferInstance

/-- Along `ℤ → ℤ/2ℤ`, overlap data are the same as coalgebras, although the comparison functor from
`ℤ`-modules to coalgebras is not an equivalence. -/
example : (toCoalgebra ℤ (ZMod 2)).IsEquivalence ∧
    ¬ (Comonad.comparison
      (ModuleCat.extendRestrictScalarsAdj.{0} (algebraMap ℤ (ZMod 2)))).IsEquivalence :=
  ⟨inferInstance, fun h ↦ not_isEquivalence_canonical_int_zmod_two
    ((isEquivalence_canonical_iff_isEquivalence_comparison ℤ (ZMod 2)).2 h)⟩

end ModTwo

end TauCeti.TensorOverlapChecks
