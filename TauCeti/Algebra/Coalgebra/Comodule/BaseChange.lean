/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Bialgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# Base change of comodules and their coefficient coalgebras

Let `H` be a coalgebra over a commutative semiring `R`, let `A` be a commutative
`R`-algebra, and let `M` be a right `H`-comodule. Extending scalars in both the coefficient
coalgebra and the underlying module gives a right comodule

```text
A ⊗[R] M  over  A ⊗[R] H.
```

The coaction is scalar extension of the original coaction followed by the canonical
distributivity equivalence

```text
A ⊗[R] (M ⊗[R] H) ≃ (A ⊗[R] M) ⊗[A] (A ⊗[R] H).
```

This is coefficient-ring base change, rather than the scalar-extension functor that only
changes the module on which an `H`-valued point acts. It is the representation transport
needed to compare geometric unipotence before and after a field extension.

## Main declarations

* `TauCeti.Comodule.baseChangeCoact`: the base-changed coaction.
* `TauCeti.Comodule.baseChange`: the induced comodule structure over the base-changed
  coefficient coalgebra, selected explicitly as a local instance.
* `TauCeti.Comodule.baseChangeCoact_tmul`: the coaction formula on pure tensors.
* `TauCeti.Comodule.baseChangeCoact_rTensor`: naturality of the base-changed coaction in the
  algebra of scalars.
* `TauCeti.Comodule.baseChange_self`: base change of the regular comodule agrees with the
  regular comodule of the base-changed coalgebra.
* `TauCeti.Comodule.baseChange_corestrict`: base change commutes with corestriction along a
  coalgebra morphism.
* `TauCeti.Comodule.coact_cancelBaseChange`: for a tower `R → S → T`, the identification of
  `T ⊗[S] (S ⊗[R] M)` with `T ⊗[R] M` is compatible with the coactions.
* `TauCeti.Comodule.Hom.baseChange`: base change of a comodule morphism.
* `TauCeti.Comodule.ofBaseChange`: a linear map `M → M ⊗ H` is a coaction if its scalar extension
  along a faithfully flat algebra is a coaction.
* `TauCeti.Comodule.baseChange_ofBaseChange`: extending the scalars of that comodule gives back
  the comodule it was made from.
* `TauCeti.Comodule.baseChange_injective` and `TauCeti.Comodule.Hom.baseChange_injective`: along a
  faithfully flat algebra, comodule structures on a fixed module and morphisms between fixed
  comodules are determined by their scalar extensions.
* `LinearMap.map_coact_of_baseChange`: a linear map between comodules is colinear if its
  scalar extension along a faithfully flat algebra is colinear.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.

This supplies a prerequisite for base-change invariance of geometric unipotence and hence for
comparison of unipotent radicals.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x y z

variable {R : Type u} {H : Type v} {M : Type w} (A : Type x)
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid H] [Module R H] [Coalgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- The scalar extension of a coaction, with the scalar extension distributed across its two
tensor factors. -/
noncomputable def baseChangeCoact :
    A ⊗[R] M →ₗ[A] (A ⊗[R] M) ⊗[A] (A ⊗[R] H) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange R A M H).toLinearMap ∘ₗ
    (coact (R := R) (C := H) (M := M)).baseChange A

/-- On a pure tensor, the base-changed coaction applies the old coaction and distributes the
new scalar across the two extended tensor factors. -/
@[simp]
theorem baseChangeCoact_tmul (a : A) (m : M) :
    baseChangeCoact (R := R) (H := H) A (a ⊗ₜ[R] m) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M H)
        (a ⊗ₜ[R] coact (R := R) (C := H) (M := M) m) := by
  rw [baseChangeCoact, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap]

/-- The base-changed coaction is the composite of scalar extension of the original coaction
with the distributivity equivalence. -/
theorem baseChangeCoact_def :
    baseChangeCoact (R := R) (H := H) (M := M) A =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M H).toLinearMap ∘ₗ
        (coact (R := R) (C := H) (M := M)).baseChange A := (rfl)

/-- The base-changed coaction is the scalar extension of the original coaction followed by the
distributivity equivalence. -/
theorem baseChangeCoact_apply (x : A ⊗[R] M) :
    baseChangeCoact (R := R) (H := H) A x =
      TensorProduct.AlgebraTensorModule.distribBaseChange R A M H
        ((coact (R := R) (C := H) (M := M)).baseChange A x) := (rfl)

variable {A} in
/-- The base-changed coaction is natural in the algebra of scalars: it commutes with the maps
induced by a homomorphism `f : A → B` of `R`-algebras. -/
theorem baseChangeCoact_rTensor {B : Type*} [CommSemiring B] [Algebra R B] (f : A →ₐ[R] B)
    (x : A ⊗[R] M) :
    baseChangeCoact (R := R) (H := H) B (f.toLinearMap.rTensor M x) =
      TensorProduct.map ((LinearMap.id : M →ₗ[R] M).baseChangeₛₗ (τ := f.toRingHom) f.commutes)
        ((LinearMap.id : H →ₗ[R] H).baseChangeₛₗ (τ := f.toRingHom) f.commutes)
        (baseChangeCoact (R := R) (H := H) A x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [LinearMap.rTensor_tmul, baseChangeCoact_tmul, baseChangeCoact_tmul]
    induction coact (R := R) (C := H) m with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m h =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
        LinearMap.coe_baseChangeₛₗ_id, LinearMap.coe_baseChangeₛₗ_id, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one]

/-- Collapse a threefold tensor product of scalar extensions to the scalar extension of the
original threefold tensor product. -/
private noncomputable def collapseTriple :
    (A ⊗[R] M) ⊗[A] ((A ⊗[R] H) ⊗[A] (A ⊗[R] H)) ≃ₗ[A]
      A ⊗[R] (M ⊗[R] (H ⊗[R] H)) :=
  (TensorProduct.congr (LinearEquiv.refl A (A ⊗[R] M))
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A H H).symm).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A M (H ⊗[R] H)).symm

omit [Coalgebra R H] [Comodule R H M] in
private theorem collapseTriple_tmul (a : A) (z : M ⊗[R] H) (h : H) :
    collapseTriple (R := R) (H := H) (M := M) A
        (TensorProduct.assoc A (A ⊗[R] M) (A ⊗[R] H) (A ⊗[R] H)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M H
            (a ⊗ₜ[R] z)) ⊗ₜ[A] (1 ⊗ₜ[R] h))) =
      a ⊗ₜ[R] TensorProduct.assoc R M H H (z ⊗ₜ[R] h) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
  | tmul m g => simp [collapseTriple]

omit [Coalgebra R H] [Comodule R H M] in
/-- After applying the extended map on the first factor, reassociation and collapse recover
`a ⊗ (ρ ⊗ id) z` with the original factors reassociated. -/
private theorem collapseTriple_rTensor (ρ : M →ₗ[R] M ⊗[R] H) (a : A) (z : M ⊗[R] H) :
    collapseTriple (R := R) (H := H) (M := M) A
        (TensorProduct.assoc A (A ⊗[R] M) (A ⊗[R] H) (A ⊗[R] H)
          (((TensorProduct.AlgebraTensorModule.distribBaseChange R A M H).toLinearMap ∘ₗ
              ρ.baseChange A).rTensor (A ⊗[R] H)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M H)
              (a ⊗ₜ[R] z)))) =
      a ⊗ₜ[R] TensorProduct.assoc R M H H (ρ.rTensor H z) := by
  rw [LinearMap.rTensor_distribBaseChange, LinearMap.baseChange_tmul]
  induction ρ.rTensor H z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul w h =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChangeTriple_apply,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, LinearMap.rTensor_tmul]
      exact collapseTriple_tmul (R := R) (H := H) (M := M) A a w h

omit [Coalgebra R H] [Comodule R H M] in
private theorem collapseTriple_comulTensor (a : A) (m : M) (z : H ⊗[R] H) :
    collapseTriple (R := R) (H := H) (M := M) A
        ((a ⊗ₜ[R] m) ⊗ₜ[A]
          (TensorProduct.AlgebraTensorModule.distribBaseChange R A H H (1 ⊗ₜ[R] z))) =
      a ⊗ₜ[R] (m ⊗ₜ[R] z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul g h => simp [collapseTriple]

omit [Comodule R H M] in
private theorem collapseTriple_comul (a : A) (z : M ⊗[R] H) :
    collapseTriple (R := R) (H := H) (M := M) A
        (Coalgebra.comul.lTensor (A ⊗[R] M)
          ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M H)
            (a ⊗ₜ[R] z))) =
      a ⊗ₜ[R] Coalgebra.comul.lTensor M z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul m h =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        LinearMap.lTensor_tmul, TauCeti.Coalgebra.baseChange_comul_tmul,
        collapseTriple_comulTensor, LinearMap.lTensor_tmul]

/-- Extending the coefficient coalgebra and the underlying module of a comodule along the
same scalar morphism gives a comodule over the base-changed coalgebra.

This is deliberately not a global instance because a module can carry multiple coactions.
Downstream code should select it explicitly, typically as a local instance. -/
@[instance_reducible]
noncomputable def baseChange : Comodule A (A ⊗[R] H) (A ⊗[R] M) where
  coact := baseChangeCoact (R := R) (H := H) A
  coassoc := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    apply (collapseTriple (R := R) (H := H) (M := M) A).injective
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [baseChangeCoact_tmul]
    rw [baseChangeCoact_def, collapseTriple_rTensor, collapseTriple_comul, coassoc_apply]
  lTensor_counit_comp_coact := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    apply (TensorProduct.AlgebraTensorModule.rid A A (A ⊗[R] M)).injective
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [baseChangeCoact_tmul]
    rw [TauCeti.Coalgebra.rid_counit_distrib, Comodule.lTensor_counit_coact]
    simp

/-- The coaction of the base-changed comodule is scalar extension of the original coaction,
followed by distribution across the two tensor factors. -/
@[simp]
theorem baseChange_coact :
    letI := baseChange (R := R) (H := H) (M := M) A
    coact (R := A) (C := A ⊗[R] H) (M := A ⊗[R] M) =
      baseChangeCoact (R := R) (H := H) A := (rfl)

/-- Base change of the regular comodule is the regular comodule of the base-changed
coalgebra. -/
theorem baseChange_self :
    baseChange (R := R) (H := H) (M := H) A = Comodule.instSelf A (A ⊗[R] H) := by
  apply Comodule.ext
  rw [baseChange_coact, instSelf_coact]
  apply TensorProduct.AlgebraTensorModule.ext
  intro a h
  rw [baseChangeCoact_tmul, instSelf_coact,
    TauCeti.Coalgebra.baseChange_comul_tmul]

/-- **Base change commutes with corestriction.** For a coalgebra morphism `f : H → K`, extending
scalars in the `K`-comodule obtained from `M` by corestriction along `f` gives the corestriction of
the base-changed `H`-comodule along the base change `A ⊗ f` of `f`. -/
theorem baseChange_corestrict {K : Type*} [AddCommMonoid K] [Module R K] [Coalgebra R K]
    (f : H →ₗc[R] K) :
    letI : Comodule R K M := Corestrict f
    baseChange (R := R) (H := K) (M := M) A =
      letI := baseChange (R := R) (H := H) (M := M) A
      Corestrict (M := A ⊗[R] M) (Coalgebra.TensorProduct.map (CoalgHom.id A A) f) := by
  let _ : Comodule R K M := Corestrict f
  apply Comodule.ext
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  rw [baseChange_coact, baseChangeCoact_tmul]
  rw [corestrict_coact_apply (M := M)]
  let _ := baseChange (R := R) (H := H) (M := M) A
  rw [corestrict_coact_apply (M := A ⊗[R] M)]
  rw [baseChange_coact, baseChangeCoact_tmul]
  induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul n h => simp

/-- **Base change in a tower.** For a tower `R → S → T` and a comodule `M` over a bialgebra `H`, the
isomorphism of `T ⊗[S] (S ⊗[R] M)` with `T ⊗[R] M` is compatible with the coactions, where the
coefficients are compared by the isomorphism of `T ⊗[S] (S ⊗[R] H)` with `T ⊗[R] H`. -/
theorem coact_cancelBaseChange {R : Type*} (S T : Type*) {H M : Type*} [CommSemiring R]
    [CommSemiring S] [CommSemiring T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Semiring H] [Bialgebra R H] [AddCommMonoid M] [Module R M]
    [Comodule R H M] (x : T ⊗[S] (S ⊗[R] M)) :
    letI := baseChange (R := R) (H := H) (M := M) S
    letI := baseChange (R := S) (H := S ⊗[R] H) (M := S ⊗[R] M) T
    letI := baseChange (R := R) (H := H) (M := M) T
    coact (R := T) (C := T ⊗[R] H)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M x) =
      TensorProduct.map (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R S H T).toBialgHom.toLinearMap
        (coact (R := T) (C := T ⊗[S] (S ⊗[R] H)) x) := by
  let _ := baseChange (R := R) (H := H) (M := M) S
  let _ := baseChange (R := S) (H := S ⊗[R] H) (M := S ⊗[R] M) T
  let _ := baseChange (R := R) (H := H) (M := M) T
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t y =>
    induction y with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s m =>
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, baseChange_coact,
        baseChangeCoact_tmul]
      induction coact (R := R) (C := H) m with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul n h => simp

namespace Hom

variable {N : Type y} [AddCommMonoid N] [Module R N] [Comodule R H N]
variable {P : Type z} [AddCommMonoid P] [Module R P] [Comodule R H P]

/-- Base change of a comodule morphism, extending its source and target modules together with its
coefficient coalgebra along the same scalar morphism. -/
noncomputable def baseChange (f : Hom R H M N) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    letI := Comodule.baseChange (R := R) (H := H) (M := N) A
    Hom A (A ⊗[R] H) (A ⊗[R] M) (A ⊗[R] N) := by
  letI := Comodule.baseChange (R := R) (H := H) (M := M) A
  letI := Comodule.baseChange (R := R) (H := H) (M := N) A
  refine
    { toLinearMap := f.toLinearMap.baseChange A
      map_coact := ?_ }
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp only [LinearMap.coe_comp, Function.comp_apply, baseChange_coact,
    baseChangeCoact_tmul, LinearMap.baseChange_tmul]
  rw [coe_toLinearMap, ← f.map_coact_apply m]
  induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul n h => simp

/-- The underlying linear map of a base-changed comodule morphism is the base change of its
underlying linear map. -/
@[simp]
theorem baseChange_toLinearMap (f : Hom R H M N) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    letI := Comodule.baseChange (R := R) (H := H) (M := N) A
    (baseChange A f).toLinearMap = f.toLinearMap.baseChange A := (rfl)

/-- Base change preserves the identity comodule morphism. -/
-- This is not a `simp` lemma: after importing `ComoduleCat`, its `ofHom_id` simp lemma rewrites
-- the reducibly wrapped `Comodule.Hom.id`, so this theorem would fail the `simpNF` linter.
theorem baseChange_id :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    baseChange A (id R H M) = id A (A ⊗[R] H) (A ⊗[R] M) := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
  apply toLinearMap_injective
  rw [baseChange_toLinearMap, id_toLinearMap, LinearMap.baseChange_id, id_toLinearMap]

/-- Base change preserves composition of comodule morphisms. -/
@[simp]
theorem baseChange_comp (g : Hom R H N P) (f : Hom R H M N) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    letI := Comodule.baseChange (R := R) (H := H) (M := N) A
    letI := Comodule.baseChange (R := R) (H := H) (M := P) A
    baseChange A (g.comp f) = (baseChange A g).comp (baseChange A f) := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
  let _ := Comodule.baseChange (R := R) (H := H) (M := N) A
  let _ := Comodule.baseChange (R := R) (H := H) (M := P) A
  apply toLinearMap_injective
  rw [baseChange_toLinearMap, comp_toLinearMap, LinearMap.baseChange_comp,
    comp_toLinearMap, baseChange_toLinearMap, baseChange_toLinearMap]

/-- A base-changed comodule morphism acts on a pure tensor by applying the original morphism
to the module factor. -/
@[simp]
theorem baseChange_tmul (f : Hom R H M N) (a : A) (m : M) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) A
    letI := Comodule.baseChange (R := R) (H := H) (M := N) A
    baseChange A f (a ⊗ₜ[R] m) = a ⊗ₜ[R] f m := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := M) A
  let _ := Comodule.baseChange (R := R) (H := H) (M := N) A
  rw [← coe_toLinearMap (baseChange A f), ← coe_toLinearMap f,
    baseChange_toLinearMap, LinearMap.baseChange_tmul]

/-- Along a faithfully flat algebra, a morphism between fixed comodules is determined by
its scalar extension. -/
theorem baseChange_injective {R : Type*} (S : Type*) {H M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid M] [Module R M] [Comodule R H M] [AddCommMonoid N] [Module R N]
    [Comodule R H N] :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    letI := Comodule.baseChange (R := R) (H := H) (M := N) S
    Function.Injective (baseChange (R := R) (H := H) (M := M) (N := N) S) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  let := Comodule.baseChange (R := R) (H := H) (M := N) S
  intro f g h
  refine toLinearMap_injective (LinearMap.baseChange_injective (A := S) ?_)
  rw [← baseChange_toLinearMap, ← baseChange_toLinearMap, h]

end Hom

/-- **Reflection of coactions under faithfully flat base change.** Let `S` be a faithfully flat
commutative `R`-algebra. An `R`-linear map `ρ : M → M ⊗ H` is a coaction if its scalar extension
`S ⊗ M → S ⊗ (M ⊗ H) ≃ (S ⊗ M) ⊗ (S ⊗ H)` is the coaction of a comodule `c` over `S ⊗[R] H`. -/
@[instance_reducible]
def ofBaseChange {R S H M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H] [Coalgebra R H] [AddCommMonoid M]
    [Module R M] (c : Comodule S (S ⊗[R] H) (S ⊗[R] M)) (ρ : M →ₗ[R] M ⊗[R] H)
    (hρ : (TensorProduct.AlgebraTensorModule.distribBaseChange R S M H).toLinearMap ∘ₗ
      ρ.baseChange S = c.coact) : Comodule R H M where
  coact := ρ
  coassoc := by
    -- Over a ring these modules are additive groups, as the injectivity of `1 ⊗ -` needs.
    let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    ext m
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    have h := congrArg (collapseTriple (R := R) (H := H) (M := M) S)
      (LinearMap.congr_fun c.coassoc (1 ⊗ₜ[R] m))
    simp only [← hρ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_tmul, collapseTriple_comul] at h
    exact (collapseTriple_rTensor S ρ 1 (ρ m)).symm.trans h
  lTensor_counit_comp_coact := by
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
    ext m
    apply (TensorProduct.rid R M).injective
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    have h := congrArg (TensorProduct.AlgebraTensorModule.rid S S (S ⊗[R] M))
      (LinearMap.congr_fun c.lTensor_counit_comp_coact (1 ⊗ₜ[R] m))
    simp only [← hρ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_tmul, TauCeti.Coalgebra.rid_counit_distrib] at h
    simpa using h

/-- Under the hypotheses of `ofBaseChange`, the descended coaction is the given map `ρ`. -/
@[simp]
theorem ofBaseChange_coact {R S H M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H] [Coalgebra R H] [AddCommMonoid M]
    [Module R M] (c : Comodule S (S ⊗[R] H) (S ⊗[R] M)) (ρ : M →ₗ[R] M ⊗[R] H)
    (hρ : (TensorProduct.AlgebraTensorModule.distribBaseChange R S M H).toLinearMap ∘ₗ
      ρ.baseChange S = c.coact) : (ofBaseChange c ρ hρ).coact = ρ := (rfl)

/-- Extending the scalars of the comodule `ofBaseChange c ρ hρ` gives back `c`. -/
@[simp]
theorem baseChange_ofBaseChange {R S H M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H] [Coalgebra R H] [AddCommMonoid M]
    [Module R M] (c : Comodule S (S ⊗[R] H) (S ⊗[R] M)) (ρ : M →ₗ[R] M ⊗[R] H)
    (hρ : (TensorProduct.AlgebraTensorModule.distribBaseChange R S M H).toLinearMap ∘ₗ
      ρ.baseChange S = c.coact) :
    (letI := ofBaseChange c ρ hρ; baseChange (R := R) (H := H) (M := M) S) = c := by
  refine Comodule.ext ?_
  rw [baseChange_coact, baseChangeCoact_def, ofBaseChange_coact, hρ]

/-- Along a faithfully flat `R`-algebra `S`, an `H`-comodule structure on a fixed `R`-module `M`
is determined by its scalar extension to `S ⊗[R] M`. -/
theorem baseChange_injective {R : Type*} (S : Type*) {H M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H] [Coalgebra R H]
    [AddCommMonoid M] [Module R M] :
    Function.Injective fun c : Comodule R H M ↦
      letI := c; baseChange (R := R) (H := H) (M := M) S := by
  intro c c' h
  have hc := congrArg (fun d : Comodule S (S ⊗[R] H) (S ⊗[R] M) ↦ d.coact) h
  simp only [baseChange_coact, baseChangeCoact_def] at hc
  exact Comodule.ext (LinearMap.baseChange_injective (A := S)
    ((LinearEquiv.comp_toLinearMap_eq_iff _ _).1 hc))

/-- **Reflection of colinearity under faithfully flat base change.** Let `S` be a faithfully flat
commutative `R`-algebra. An `R`-linear map `f : M → N` between right `H`-comodules is colinear
if its scalar extension `f.baseChange S` is colinear for the base-changed coactions over
`S ⊗[R] H`. -/
theorem _root_.LinearMap.map_coact_of_baseChange {R S H M N : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [AddCommMonoid H] [Module R H]
    [Coalgebra R H] [AddCommMonoid M] [Module R M] [Comodule R H M] [AddCommMonoid N] [Module R N]
    [Comodule R H N] (f : M →ₗ[R] N)
    (hS : TensorProduct.map (f.baseChange S) LinearMap.id ∘ₗ
        baseChangeCoact (R := R) (H := H) (M := M) S =
      baseChangeCoact (R := R) (H := H) (M := N) S ∘ₗ f.baseChange S) :
    TensorProduct.map f LinearMap.id ∘ₗ coact (R := R) (C := H) (M := M) =
      coact (R := R) (C := H) (M := N) ∘ₗ f := by
  refine LinearMap.baseChange_injective (A := S) (LinearMap.ext fun x ↦
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S N H).injective ?_)
  have hnat := LinearMap.congr_fun
    (f.distribBaseChange_comp_baseChange_map (A := S) (LinearMap.id : H →ₗ[R] H))
    ((coact (R := R) (C := H) (M := M)).baseChange S x)
  have hx := LinearMap.congr_fun hS x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, baseChangeCoact_apply,
    LinearMap.baseChange_id] at hnat hx
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  exact hnat.trans hx

end TauCeti.Comodule
