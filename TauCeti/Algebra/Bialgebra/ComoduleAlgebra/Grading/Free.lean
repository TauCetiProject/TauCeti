/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.WeightSpace

/-!
# Free actions of diagonalizable groups are torsors over their invariants

Let `M` be a group and `A` a commutative comodule algebra over the group algebra `R[M]`, that is,
an `M`-graded algebra with graded pieces the weight submodules `A_m`. For commutative `M` this is
an action of the diagonalizable group `D(M) = Spec R[M]` on `Spec A`. The action is free, in the
sense that the Galois map `A ⊗[R] A → A ⊗[R] R[M]`, `a ⊗ a' ↦ (a ⊗ 1) coact(a')`, is surjective,
if and only if the grading is *strong*: `1 ∈ A_{m⁻¹} A_m` for every `m`
(`TauCeti.ComoduleAlgebra.surjective_galoisMap_iff_forall_one_mem`).

In that case write `1 = ∑ aₖ bₖ` with `aₖ ∈ A_{m⁻¹}` and `bₖ ∈ A_m`. Every `x ∈ A_m` is
`∑ (x aₖ) bₖ` with coefficients `x aₖ` in the algebra `B = A_1` of invariants. So the `bₖ`, for
all `m`, form a dual basis of `A` over `B`, and `A` is a projective `B`-module. Also `B` is a
direct summand of `A`, so `A` is faithfully flat over `B`. Finally
`x ⊗ 1 · ∑ aₖ ⊗ bₖ = 1 ⊗ x` in `A ⊗[B] A`, which gives the inverse
`a ⊗ m ↦ ∑ a aₖ ⊗ bₖ` of the Galois map over `B`.

There is no finiteness hypothesis on `M` or on `A`. For a finite projective Hopf algebra in place
of `R[M]`, the same criterion is `TauCeti.ComoduleAlgebra.surjective_galoisMap_iff`.

## Main results

* `TauCeti.ComoduleAlgebra.surjective_galoisMap_iff_forall_one_mem`: an action of `D(M)` is free if
  and only if the grading is strong.
* `TauCeti.ComoduleAlgebra.projective_coinvariants_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.faithfullyFlat_coinvariants_monoidAlgebra`: for a free action, `A` is a
  projective and faithfully flat module over the invariants.
* `TauCeti.ComoduleAlgebra.bijective_galoisMap_coinvariants_monoidAlgebra`: for a free action, the
  Galois map over the invariants is bijective.
* `TauCeti.ComoduleAlgebra.surjective_galoisMap_monoidAlgebra_iff`: the action is free if and only
  if `Spec A` is a torsor over the spectrum of the invariants.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, Théorème 5.1.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, Theorem 8.1.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule

variable {R M A : Type*} [CommSemiring R] [Group M] [CommSemiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R M) A]

/-- The coefficients of the Galois map of a comodule algebra over `R[M]` are the products with the
weight projections. -/
theorem tensorCoeffEquiv_galoisMap_tmul {B : Type*} [CommSemiring B] [Algebra R B] [Algebra B A]
    [IsScalarTower R B A] (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R (MonoidAlgebra R M) A)
    (a b : A) (m : M) :
    tensorCoeffEquiv R M A (galoisMap B hB (a ⊗ₜ b)) m = a * weightProj R M A m b := by
  have h (z : A ⊗[R] MonoidAlgebra R M) :
      tensorCoeffEquiv R M A ((a ⊗ₜ 1) * z) m = a * tensorCoeffEquiv R M A z m := by
    induction z with
    | add y z hy hz => simp only [mul_add, map_add, add_apply, hy, hz]
    | tmul c x => simp
  rw [galoisMap_tmul, h, coact_eq_symm_weightDecomposition, LinearEquiv.apply_symm_apply,
    weightDecomposition_apply]

/-- **Free actions of diagonalizable groups are strong gradings.** The Galois map
`A ⊗[R] A → A ⊗[R] R[M]` is surjective if and only if `1` is a sum of products of functions of
weight `m⁻¹` and functions of weight `m`, for every `m`. -/
theorem surjective_galoisMap_iff_forall_one_mem :
    Function.Surjective
        (galoisMap R fun r ↦ (coinvariants R (MonoidAlgebra R M) A).algebraMap_mem r) ↔
      ∀ m : M, (1 : A) ∈ weightSpace R M A m⁻¹ * weightSpace R M A m := by
  classical
  set γ := galoisMap R fun r ↦ (coinvariants R (MonoidAlgebra R M) A).algebraMap_mem r
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · -- The weight `1` part of the `m`-th coefficient of the Galois map lies in the product.
    have key (t : A ⊗[R] A) : weightProj R M A 1 (tensorCoeffEquiv R M A (γ t) m) ∈
        weightSpace R M A m⁻¹ * weightSpace R M A m := by
      induction t with
      | add s t hs ht => simpa only [map_add, add_apply] using add_mem hs ht
      | tmul a b =>
        have hb := weightProj_mem_weightSpace (R := R) m b
        rw [tensorCoeffEquiv_galoisMap_tmul, mul_comm a, weightProj_mul_of_mem hb, mul_one,
          mul_comm (weightProj R M A m b)]
        exact Submodule.mul_mem_mul (weightProj_mem_weightSpace _ _) hb
    obtain ⟨t, ht⟩ := h (1 ⊗ₜ MonoidAlgebra.single m 1)
    have hone : (1 : A) ∈ weightSpace R M A 1 :=
      mem_coinvariants_iff_mem_weightSpace_one.mp (one_mem _)
    simpa [ht, weightProj_of_mem hone] using key t
  · -- The functions `x` with `x ⊗ m` in the image contain the product, hence `1`.
    have key (m : M) {x : A} (hx : x ∈ weightSpace R M A m⁻¹ * weightSpace R M A m) :
        x ⊗ₜ MonoidAlgebra.single m 1 ∈ γ.range := by
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a _ b hb => exact ⟨a ⊗ₜ b, by simp [γ, mem_weightSpace.mp hb]⟩
      | add x _ y _ hx hy => simpa only [TensorProduct.add_tmul] using add_mem hx hy
    refine fun z ↦ (AlgHom.mem_range γ).mp ?_
    induction z with
    | add y z hy hz => exact add_mem hy hz
    | tmul a x =>
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simpa only [TensorProduct.tmul_add] using add_mem hx hy
      | single m r =>
        have := γ.range.smul_mem (key m (h m)) (r • a)
        simpa [TensorProduct.smul_tmul', TensorProduct.smul_tmul] using this

/-- The weight decomposition of `A` is linear over the coinvariants. -/
private noncomputable def weightDecompositionOver :
    A →ₗ[coinvariants R (MonoidAlgebra R M) A] (M →₀ A) where
  toFun := weightDecomposition R M A
  map_add' := map_add _
  map_smul' b a := by
    ext m
    simp [Subalgebra.smul_def,
      weightProj_mul_of_mem (mem_coinvariants_iff_mem_weightSpace_one.mp b.property)]

private theorem weightDecompositionOver_apply (a : A) (m : M) :
    weightDecompositionOver (R := R) a m = weightProj R M A m a :=
  weightDecomposition_apply a m

private theorem mul_mem_coinvariants {m : M} {a b : A} (ha : a ∈ weightSpace R M A m)
    (hb : b ∈ weightSpace R M A m⁻¹) : a * b ∈ coinvariants R (MonoidAlgebra R M) A := by
  rw [mem_coinvariants_iff_mem_weightSpace_one, ← mul_inv_cancel m]
  exact mul_mem_weightSpace ha hb

section Strong

variable (hfree : Function.Surjective
  (galoisMap R fun r ↦ (coinvariants R (MonoidAlgebra R M) A).algebraMap_mem r))

include hfree

/-- **A free action of `D(M)` has projective coordinate algebra over the invariants.** Let `A` be a
commutative comodule algebra over `R[M]` such that the Galois map `A ⊗[R] A → A ⊗[R] R[M]` is
surjective. Then `A` is a projective module over its coinvariants. -/
theorem projective_coinvariants_monoidAlgebra :
    Module.Projective (coinvariants R (MonoidAlgebra R M) A) A := by
  classical
  set B := coinvariants R (MonoidAlgebra R M) A
  -- The `m`-th weight projection times `x ∈ A_{m⁻¹} A_m` factors through a free module.
  have key (m : M) {x : A} (hx : x ∈ weightSpace R M A m⁻¹ * weightSpace R M A m) :
      ∃ s : A →ₗ[B] (A →₀ B), ∀ a ∈ weightSpace R M A m,
        Finsupp.linearCombination B id (s a) = a * x := by
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b _ =>
      let f : A →ₗ[B] B :=
        { toFun c := ⟨weightProj R M A m c * a,
            mul_mem_coinvariants (weightProj_mem_weightSpace m c) ha⟩
          map_add' c d := Subtype.ext (by simp [add_mul])
          map_smul' c d := Subtype.ext (by
            simp [Subalgebra.smul_def, mul_assoc,
              weightProj_mul_of_mem (mem_coinvariants_iff_mem_weightSpace_one.mp c.property)]) }
      exact ⟨Finsupp.lsingle b ∘ₗ f, fun c hc ↦ by
        simp [f, Subalgebra.smul_def, weightProj_of_mem hc, mul_assoc]⟩
    | add x _ y _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, fun a ha ↦ by simp [hs a ha, ht a ha, mul_add]⟩
  choose s hs using fun m ↦ key m (surjective_galoisMap_iff_forall_one_mem.mp hfree m)
  refine ⟨Finsupp.lsum B s ∘ₗ weightDecompositionOver, fun a ↦ ?_⟩
  conv_rhs => rw [← weightDecomposition_sum (R := R) (G := M) a]
  simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ (hs m _ ?_).trans (mul_one _)
  rw [weightDecompositionOver_apply]
  exact weightProj_mem_weightSpace m a

/-- **A free action of `D(M)` is a torsor over the invariants: the Galois isomorphism.** Let `A`
be a commutative comodule algebra over `R[M]` such that the Galois map `A ⊗[R] A → A ⊗[R] R[M]` is
surjective. Then the Galois map over the coinvariants is bijective. -/
theorem bijective_galoisMap_coinvariants_monoidAlgebra :
    Function.Bijective (galoisMap (coinvariants R (MonoidAlgebra R M) A)
      algebraMap_coinvariants_mem) := by
  classical
  set B := coinvariants R (MonoidAlgebra R M) A
  have hsurj : Function.Surjective (galoisMap B algebraMap_coinvariants_mem) := by
    refine Function.Surjective.of_comp
      (g := Algebra.TensorProduct.mapOfCompatibleSMul B R A A A) ?_
    rw [← AlgHom.coe_comp]
    convert hfree
    exact Algebra.TensorProduct.ext' fun a a' ↦ by simp
  refine ⟨?_, hsurj⟩
  -- For each `m` there is `t` with `(y ⊗ 1) t = 1 ⊗ y` for all `y` of weight `m`.
  have key (m : M) {x : A} (hx : x ∈ weightSpace R M A m⁻¹ * weightSpace R M A m) :
      ∃ t : A ⊗[B] A, ∀ y ∈ weightSpace R M A m, (y ⊗ₜ 1) * t = 1 ⊗ₜ (y * x) := by
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b _ =>
      refine ⟨a ⊗ₜ b, fun y hy ↦ ?_⟩
      have h := TensorProduct.smul_tmul (R := B) (⟨_, mul_mem_coinvariants hy ha⟩ : B) (1 : A) b
      simpa [Subalgebra.smul_def, mul_assoc] using h
    | add x _ x' _ hx hx' =>
      obtain ⟨t, ht⟩ := hx
      obtain ⟨t', ht'⟩ := hx'
      exact ⟨t + t', fun y hy ↦ by rw [mul_add, ht y hy, ht' y hy, mul_add, TensorProduct.tmul_add]⟩
  choose t ht using fun m ↦ key m (surjective_galoisMap_iff_forall_one_mem.mp hfree m)
  let g : A ⊗[R] MonoidAlgebra R M →ₗ[R] A ⊗[B] A :=
    Finsupp.lsum R (fun m ↦ LinearMap.mulRight R (t m) ∘ₗ
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[B] A).toLinearMap) ∘ₗ
      (tensorCoeffEquiv R M A).toLinearMap
  have hg (z : A ⊗[R] MonoidAlgebra R M) :
      g z = (tensorCoeffEquiv R M A z).sum fun m c ↦ (c ⊗ₜ 1) * t m := rfl
  refine Function.LeftInverse.injective (g := g) fun w ↦ ?_
  induction w with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | tmul a b =>
    rw [← weightDecomposition_sum (R := R) (G := M) b, Finsupp.sum, TensorProduct.tmul_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := weightProj_mem_weightSpace (R := R) m b
    have h := ht m _ hm
    rw [mul_one] at h
    have hγ : tensorCoeffEquiv R M A (galoisMap B algebraMap_coinvariants_mem
        (a ⊗ₜ weightProj R M A m b)) = Finsupp.single m (a * weightProj R M A m b) := by
      simp [mem_weightSpace.mp hm]
    have hab : (a * weightProj R M A m b) ⊗ₜ[B] (1 : A) =
      (a ⊗ₜ 1) * (weightProj R M A m b ⊗ₜ 1) := by simp
    rw [weightDecomposition_apply, hg, hγ, Finsupp.sum_single_index (by simp), hab, mul_assoc, h]
    simp

end Strong

section Ring

variable {R M A : Type*} [CommRing R] [Group M] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R M) A]

/-- **A free action of `D(M)` is a torsor over the invariants: faithful flatness.** Let `A` be a
commutative comodule algebra over `R[M]` such that the Galois map `A ⊗[R] A → A ⊗[R] R[M]` is
surjective. Then `A` is faithfully flat over its coinvariants. -/
theorem faithfullyFlat_coinvariants_monoidAlgebra
    (hfree : Function.Surjective
      (galoisMap R fun r ↦ (coinvariants R (MonoidAlgebra R M) A).algebraMap_mem r)) :
    Module.FaithfullyFlat (coinvariants R (MonoidAlgebra R M) A) A := by
  have := projective_coinvariants_monoidAlgebra hfree
  refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top _ _).mpr
    ⟨inferInstance, fun I hI ↦ (Ideal.eq_top_iff_one I).mpr ?_⟩
  -- The projection to weight `1` is linear over the coinvariants and maps `I A` to `I`.
  have key {a : A} (ha : a ∈ I • (⊤ : Submodule (coinvariants R (MonoidAlgebra R M) A) A)) :
      ∃ b ∈ I, (b : A) = weightProj R M A 1 a := by
    induction ha using Submodule.smul_induction_on' with
    | smul b hb a _ =>
      have ha := mem_coinvariants_iff_mem_weightSpace_one.mpr
        (weightProj_mem_weightSpace (R := R) (1 : M) a)
      exact ⟨b * ⟨_, ha⟩, I.mul_mem_right _ hb, by simp [Subalgebra.smul_def,
        weightProj_mul_of_mem (mem_coinvariants_iff_mem_weightSpace_one.mp b.property)]⟩
    | add a _ a' _ ha ha' =>
      obtain ⟨b, hb, h⟩ := ha
      obtain ⟨b', hb', h'⟩ := ha'
      exact ⟨b + b', add_mem hb hb', by simp [h, h']⟩
  obtain ⟨b, hb, h⟩ := key (a := 1) (by rw [hI]; exact Submodule.mem_top)
  rw [weightProj_of_mem (mem_coinvariants_iff_mem_weightSpace_one.mp (one_mem _))] at h
  rwa [show b = 1 from Subtype.ext h] at hb

/-- **The Hopf–Galois criterion for diagonalizable groups.** Let `A` be a commutative comodule
algebra over `R[M]`. The Galois map `A ⊗[R] A → A ⊗[R] R[M]` is surjective if and only if `A` is
faithfully flat over its coinvariants `B` and the Galois map `A ⊗[B] A → A ⊗[R] R[M]` is bijective.
For commutative `M` this says that the action of `D(M)` on `Spec A` is free if and only if
`Spec A ⟶ Spec B` is a `D(M)`-torsor. -/
theorem surjective_galoisMap_monoidAlgebra_iff :
    Function.Surjective
        (galoisMap R fun r ↦ (coinvariants R (MonoidAlgebra R M) A).algebraMap_mem r) ↔
      Module.FaithfullyFlat (coinvariants R (MonoidAlgebra R M) A) A ∧
        Function.Bijective (galoisMap (coinvariants R (MonoidAlgebra R M) A)
          algebraMap_coinvariants_mem) :=
  ⟨fun h ↦ ⟨faithfullyFlat_coinvariants_monoidAlgebra h,
    bijective_galoisMap_coinvariants_monoidAlgebra h⟩,
    fun h ↦ surjective_galoisMap_of_surjective_galoisMap _ h.2.2⟩

end Ring

end TauCeti.ComoduleAlgebra
