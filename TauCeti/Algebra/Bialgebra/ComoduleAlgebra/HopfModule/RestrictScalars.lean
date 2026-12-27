/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Free.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Integral
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars

/-!
# Comodules over a scalar extension as relative Hopf modules

Let `H` be a bialgebra over `R` and let `A` be a commutative `R`-algebra. A comodule `M` over
`A ⊗[R] H` is a comodule over `H` by restriction of scalars
(`TauCeti.Comodule.restrictScalars`), and its coaction is `A`-linear. So `M` is a relative Hopf
module for the trivial coaction on `A`. Geometrically, a representation over `A` of the group
`G = Spec H` is a `G`-equivariant module on `Spec A`, on which `G` acts trivially.

The results on relative Hopf modules then apply to representations over `A`. If `H` is projective
over `R` and `M` is finitely generated over `A`, then `M` is a quotient of the scalar extension of a
representation over `R` that is finitely generated. For this it is enough that `H` is flat over `R`
and that each element of `M` lies in a subcomodule that is finitely generated over `R`.

If `H` is a Hopf algebra with a normalized left invariant integral, every morphism of
`A ⊗[R] H`-comodules with an `A`-linear right inverse splits. In particular, every surjection onto a
comodule that is projective over `A` splits. The integral is one over `R`, and no condition on `A`
is needed. The right inverse is averaged over `H`. The average is `A`-linear because `A` acts by
endomorphisms of the restricted comodule. So `H` need not be commutative, in contrast to
`TauCeti.IsRelativeHopfModule.exists_equivariant_rightInverse`, where the coaction on `A` can be
nontrivial.

## Main results

* `TauCeti.Comodule.isRelativeHopfModule_restrictScalars_of_coact_eq`: a comodule over `A ⊗[R] H`
  is a relative Hopf module over `A` with the trivial coaction.
* `TauCeti.Comodule.exists_finite_subcomodule_surjective_baseChange`: a finite comodule over
  `A ⊗[R] H` is a quotient of the scalar extension of a finite comodule over `H`, for `H` projective
  over `R`. The version with the suffix `_of_exists_mem` is for a flat `H` and a comodule in which
  each element lies in a subcomodule that is finitely generated over `R`.
* `TauCeti.Comodule.Hom.exists_rightInverse`: **Maschke's theorem** over `A ⊗[R] H`, for an integral
  on `H`; a morphism of comodules with an `A`-linear right inverse has a right inverse which is a
  morphism of comodules.
* `TauCeti.Comodule.Hom.exists_rightInverse_of_surjective`: the case of a surjection onto a comodule
  that is projective over `A`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for the change of base ring and the
  local finiteness of representations.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section Bialgebra

variable {R A H M V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M] [Comodule A (A ⊗[R] H) M]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **Comodules over a scalar extension are relative Hopf modules.** If the coaction of `H` on `A`
is trivial, a comodule over `A ⊗[R] H` is a relative Hopf module over `A` for the coaction of `H`
which is obtained by restriction of scalars. -/
theorem isRelativeHopfModule_restrictScalars_of_coact_eq [ComoduleAlgebra R H A]
    (hA : ∀ a : A, coact (R := R) (C := H) a = a ⊗ₜ 1) :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    IsRelativeHopfModule R H A M := by
  let := restrictScalars (R := R) (A := A) (C := H) (M := M)
  refine ⟨fun a m ↦ ?_⟩
  rw [restrictScalars_coact, restrictScalarsCoact_smul,
    tensorCoact_tmul_of_coact_eq_tmul_one (hA a), restrictScalars_coact]
  induction restrictScalarsCoact (R := R) (A := A) (C := H) m with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul v c => simp [TensorProduct.smul_tmul']

/-- If the coaction of `H` on `A` is trivial, the diagonal coaction on `A ⊗[R] V` is the restriction
of the coaction of the scalar extension. -/
theorem tensorCoact_eq_restrictScalarsCoact_baseChange [Comodule R H A]
    (hA : ∀ a : A, coact (R := R) (C := H) a = a ⊗ₜ 1) (x : A ⊗[R] V) :
    letI := baseChange (R := R) (H := H) (M := V) A
    tensorCoact (R := R) (C := H) x = restrictScalarsCoact (R := R) (A := A) (C := H) x := by
  let := baseChange (R := R) (H := H) (M := V) A
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a v =>
    rw [restrictScalarsCoact_baseChange_tmul, tensorCoact_tmul_of_coact_eq_tmul_one (hA a)]

/-- **Finite comodules are quotients of scalar extensions.** Let `H` be flat over `R`. Let `M` be a
comodule over `A ⊗[R] H` that is finitely generated over `A`, such that every element of `M` lies in
a subcomodule of the restriction of `M` to `R` that is finitely generated over `R`. Then this
restriction has a subcomodule `V`, finitely generated over `R`, for which `a ⊗ v ↦ a • v` is a
surjection of `A ⊗[R] H`-comodules from the scalar extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange_of_exists_mem [Module.Flat R H]
    [Module.Finite A M]
    (hM : letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
      ∀ m : M, ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧ m ∈ V) :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := H) (M := V) A
      ∃ p : Hom A (A ⊗[R] H) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) := by
  let := restrictScalars (R := R) (A := A) (C := H) (M := M)
  let := ComoduleAlgebra.trivial (R := R) (H := H) (A := A)
  have hA := ComoduleAlgebra.trivial_coact_apply (R := R) (H := H) (A := A)
  have := isRelativeHopfModule_restrictScalars_of_coact_eq (M := M) hA
  obtain ⟨V, hV, hsurj⟩ :=
    IsRelativeHopfModule.exists_finite_subcomodule_surjective_freeHomEquiv_of_exists_mem
      (A := A) hM
  let := baseChange (R := R) (H := H) (M := V) A
  let f := IsRelativeHopfModule.freeHomEquiv A (Subcomodule.subtype V)
  refine ⟨V, hV, .ofRestrictScalars f.val fun x ↦ ?_, fun m ↦ ?_, fun a v ↦ ?_⟩
  · rw [← tensorCoact_eq_restrictScalarsCoact_baseChange hA, ← restrictScalars_coact]
    exact IsRelativeHopfModule.isHopfModuleHom_iff.mp f.property x
  · simpa only [Hom.ofRestrictScalars_apply] using hsurj m
  · simp [f]

variable (R M) in
/-- Let `H` be projective over `R`, and let `M` be a comodule over `A ⊗[R] H` that is finitely
generated over `A`. Then the restriction of `M` to `R` has a subcomodule `V`, finitely generated
over `R`, for which `a ⊗ v ↦ a • v` is a surjection of `A ⊗[R] H`-comodules from the scalar
extension of `V` onto `M`. -/
theorem exists_finite_subcomodule_surjective_baseChange [Module.Projective R H]
    [Module.Finite A M] :
    letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
    ∃ V : Subcomodule R H M, Module.Finite R V.toSubmodule ∧
      letI := baseChange (R := R) (H := H) (M := V) A
      ∃ p : Hom A (A ⊗[R] H) (A ⊗[R] V) M, Function.Surjective p ∧
        ∀ (a : A) (v : V), p (a ⊗ₜ v) = a • (v : M) :=
  letI := restrictScalars (R := R) (A := A) (C := H) (M := M)
  exists_finite_subcomodule_surjective_baseChange_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem

end Bialgebra

section Maschke

variable {R A H M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring H]
  [HopfAlgebra R H] [AddCommMonoid M] [Module A M] [Comodule A (A ⊗[R] H) M]
  [AddCommMonoid N] [Module A N] [Comodule A (A ⊗[R] H) N] {φ : H →ₗ[R] R}

/-- **Maschke's theorem over a scalar extension.** Let `H` be a Hopf algebra over `R` with a left
invariant integral `φ` such that `φ 1 = 1`, and let `A` be a commutative `R`-algebra. A morphism of
`A ⊗[R] H`-comodules which has an `A`-linear right inverse has a right inverse which is a morphism
of comodules. -/
theorem Hom.exists_rightInverse (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    (g : Hom A (A ⊗[R] H) M N) {s : N →ₗ[A] M} (hs : g.toLinearMap ∘ₗ s = .id) :
    ∃ t : Hom A (A ⊗[R] H) N M, g.comp t = Hom.id A (A ⊗[R] H) N := by
  let : Module R M := Module.compHom M (algebraMap R A)
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  have : IsScalarTower R A N := .of_compHom R A N
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := M)
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := N)
  have hg (m : M) : coact (R := R) (C := H) (g.toLinearMap m) =
      (g.toLinearMap.restrictScalars R).rTensor H (coact m) := by
    simpa only [Hom.restrictScalars_toLinearMap, Hom.restrictScalars_apply, LinearMap.rTensor_def,
      Hom.coe_toLinearMap] using ((g.restrictScalars (R := R)).map_coact_apply m).symm
  -- The average of `s` is linear over `A`, because `a • ·` respects the coaction of `M`.
  let t : N →ₗ[A] M :=
    { toFun n := integralRetraction M φ ((s.restrictScalars R).rTensor H (coact n))
      map_add' x y := by simp only [map_add]
      map_smul' a n := by
        have h := integralRetraction_rTensor (φ := φ) (g := Algebra.lsmul R R M a)
          (fun m ↦ by
            rw [Algebra.lsmul_apply, Comodule.restrictScalars_coact, restrictScalarsCoact_smul,
              TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor])
          ((s.restrictScalars R).rTensor H (coact n))
        rw [Algebra.lsmul_apply, ← TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor] at h
        rw [RingHom.id_apply, ← h, Comodule.restrictScalars_coact, restrictScalarsCoact_smul,
          ← TensorProduct.AlgebraTensorModule.coe_rTensor, map_smul] }
  -- This unfolds the definition of `t`.
  have ht : t.restrictScalars R = integralRetraction M φ ∘ₗ (s.restrictScalars R).rTensor H ∘ₗ
      coact (R := R) (C := H) (M := N) := rfl
  refine ⟨.ofRestrictScalars t fun n ↦ ?_, Hom.ext fun n ↦ ?_⟩
  · rw [ht, ← Comodule.restrictScalars_coact, ← Comodule.restrictScalars_coact,
      ← coact_integralRetraction_rTensor_coact hφ]
    exact congrArg (coact (R := R) (C := H)) (LinearMap.congr_fun ht n)
  · have hgs : g.toLinearMap.restrictScalars R ∘ₗ s.restrictScalars R = .id := by
      rw [← LinearMap.restrictScalars_comp, hs, LinearMap.restrictScalars_id]
    have h := integralRetraction_rTensor (φ := φ) (g := g.toLinearMap.restrictScalars R) hg
      ((s.restrictScalars R).rTensor H (coact n))
    rw [← LinearMap.rTensor_comp_apply, hgs, LinearMap.rTensor_id_apply,
      integralRetraction_coact, h1, one_smul] at h
    rw [Hom.comp_apply, Hom.ofRestrictScalars_apply, Hom.id_apply]
    exact (congrArg g (LinearMap.congr_fun ht n)).trans h.symm

/-- Let `H` be a Hopf algebra over `R` with a left invariant integral `φ` such that `φ 1 = 1`, and
let `A` be a commutative `R`-algebra. A surjection of `A ⊗[R] H`-comodules onto a comodule that is
projective over `A` has a right inverse which is a morphism of comodules. -/
theorem Hom.exists_rightInverse_of_surjective [Module.Projective A N]
    (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1) (g : Hom A (A ⊗[R] H) M N)
    (hg : Function.Surjective g) :
    ∃ t : Hom A (A ⊗[R] H) N M, g.comp t = Hom.id A (A ⊗[R] H) N := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.toLinearMap .id hg
  exact g.exists_rightInverse hφ h1 hs

end Maschke

end TauCeti.Comodule
