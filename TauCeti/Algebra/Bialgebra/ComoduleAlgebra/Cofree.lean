/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction

/-!
# The cofree comodule algebra

Let `H` be a bialgebra over `R`, and let `B` be an `R`-algebra. The cofree comodule `B ⊗[R] H`, with
the coaction `b ⊗ h ↦ ∑ (b ⊗ h₁) ⊗ h₂`, is a comodule algebra. For commutative `B` and `H` it is the
trivial family `Spec B × G` over `Spec B`, on which `G = Spec H` acts by right translation on the
second factor.

It is cofree: for a comodule algebra `A`, the equivariant algebra maps `A → B ⊗[R] H` are the
algebra maps `A → B`. The map that belongs to `x : A → B` is `a ↦ ∑ x a₀ ⊗ a₁`, the family of orbit
maps `g ↦ x · g`. For `A = B' ⊗[R] H`, an algebra map `θ : B' → B` and a point `g` of `Spec H` with
values in `B` give the translation `b ⊗ h ↦ ∑ θ b * g h₁ ⊗ h₂`, and a composite of translations is
the translation by a product of points. If `H` is a flat commutative Hopf algebra, then `B ⊗[R] H`
is a torsor over `B`, the trivial one.

## Main definitions

* `TauCeti.ComoduleAlgebra.cofree`: the comodule algebra `B ⊗[R] H`.
* `TauCeti.ComoduleAlgebra.cofreeCounit`: the projection `B ⊗[R] H → B`, `b ⊗ h ↦ ε h • b`.
* `AlgHom.cofreeLift`: the equivariant map `A → B ⊗[R] H` of an algebra map `A → B`.

## Main results

* `AlgHom.coact_cofreeLift`, `AlgHom.cofreeCounit_comp_cofreeLift` and
  `AlgHom.cofreeLift_cofreeCounit_comp`: the universal property.
* `AlgHom.pointAct_productMap`: the action of the points of `Spec H` on those of
  `Spec B × Spec H` is the multiplication on the second factor.
* `AlgHom.cofreeLift_productMap_comp`: the composite of two translations.
* `TauCeti.ComoduleAlgebra.isTorsor_cofree`: the trivial torsor over `B`.
-/

public section

open WithConv
open Algebra.TensorProduct (productMap)
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Cofree

variable (R H B : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring B] [Algebra R B]

/-- The coaction of the cofree comodule as a composite of algebra maps. -/
theorem cofreeCoact_apply (x : B ⊗[R] H) :
    Comodule.cofreeCoact R H B x = (Algebra.TensorProduct.assoc R R R B H H).symm
      (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.comulAlgHom R H) x) := by
  rw [Comodule.cofreeCoact_def, LinearMap.comp_apply, ← Bialgebra.toLinearMap_comulAlgHom,
    AlgHom.lTensor_toLinearMap_apply]
  -- The associativity of algebras is that of modules, by definition.
  rfl

/-- The **cofree comodule algebra** `B ⊗[R] H`, with the coaction `b ⊗ h ↦ ∑ (b ⊗ h₁) ⊗ h₂`. Its
comodule is `TauCeti.Comodule.cofree`. It is not a global instance, since a tensor product can carry
several coactions. -/
@[expose, instance_reducible]
noncomputable def cofree : ComoduleAlgebra R H (B ⊗[R] H) where
  toComodule := Comodule.cofree R H B
  coact_one := (cofreeCoact_apply R H B 1).trans (by simp)
  coact_mul x y := (cofreeCoact_apply R H B (x * y)).trans (by
    rw [map_mul, map_mul, ← cofreeCoact_apply, ← cofreeCoact_apply]
    rfl)

/-- The projection `B ⊗[R] H → B` of the cofree comodule algebra, `b ⊗ h ↦ ε h • b`. -/
noncomputable def cofreeCounit : B ⊗[R] H →ₐ[R] B :=
  (Algebra.TensorProduct.rid R R B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R B) (Bialgebra.counitAlgHom R H))

variable {R H B}

@[simp]
theorem cofreeCounit_tmul (b : B) (h : H) :
    cofreeCounit R H B (b ⊗ₜ h) = Coalgebra.counit (R := R) h • b := by
  simp [cofreeCounit]

/-- The linear map of the projection is `TauCeti.Comodule.cofreeCounit`. -/
theorem toLinearMap_cofreeCounit :
    (cofreeCounit R H B).toLinearMap = Comodule.cofreeCounit R H B :=
  TensorProduct.ext' fun b h ↦ by simp

variable {A : Type*} [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

variable (H) in
/-- The equivariant algebra map `A → B ⊗[R] H`, `a ↦ ∑ x a₀ ⊗ a₁`, of an algebra map `x : A → B`.
-/
noncomputable def _root_.AlgHom.cofreeLift (x : A →ₐ[R] B) : A →ₐ[R] B ⊗[R] H :=
  (Algebra.TensorProduct.map x (AlgHom.id R H)).comp (coactAlgHom R H A)

theorem _root_.AlgHom.cofreeLift_apply (x : A →ₐ[R] B) (a : A) :
    x.cofreeLift H a =
      Algebra.TensorProduct.map x (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a) := by
  simp [AlgHom.cofreeLift]

/-- The linear map of `x.cofreeLift H` is that of `TauCeti.Comodule.Hom.cofreeLift`. -/
theorem _root_.AlgHom.toLinearMap_cofreeLift (x : A →ₐ[R] B) :
    letI := cofree R H B
    (Comodule.Hom.cofreeLift (C := H) x.toLinearMap).toLinearMap =
      (x.cofreeLift H).toLinearMap := by
  refine LinearMap.ext fun a ↦ ?_
  rw [Comodule.Hom.cofreeLift_toLinearMap, AlgHom.toLinearMap_apply, AlgHom.cofreeLift_apply,
    LinearMap.comp_apply, AlgHom.rTensor_toLinearMap_apply]

/-- The map `x.cofreeLift H` is equivariant. -/
theorem _root_.AlgHom.coact_cofreeLift (x : A →ₐ[R] B) (a : A) :
    letI := cofree R H B
    Comodule.coact (R := R) (C := H) (x.cofreeLift H a) =
      Algebra.TensorProduct.map (x.cofreeLift H) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) :=
  letI := cofree R H B
  coact_apply_of_toLinearMap_eq (AlgHom.toLinearMap_cofreeLift x) a

/-- The value of `x.cofreeLift H` at the unit section is `x`. -/
@[simp]
theorem _root_.AlgHom.cofreeCounit_comp_cofreeLift (x : A →ₐ[R] B) :
    (cofreeCounit R H B).comp (x.cofreeLift H) = x := by
  refine AlgHom.toLinearMap_injective ?_
  rw [AlgHom.comp_toLinearMap, toLinearMap_cofreeCounit, ← AlgHom.toLinearMap_cofreeLift]
  exact Comodule.Hom.cofreeCounit_comp_cofreeLift (C := H) x.toLinearMap

/-- An equivariant map to the cofree comodule algebra is determined by its composite with the
projection. -/
theorem _root_.AlgHom.cofreeLift_cofreeCounit_comp (φ : A →ₐ[R] B ⊗[R] H)
    (hφ : letI := cofree R H B
      ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
        Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a)) :
    ((cofreeCounit R H B).comp φ).cofreeLift H = φ := by
  let := cofree R H B
  refine AlgHom.toLinearMap_injective ?_
  rw [← AlgHom.toLinearMap_cofreeLift, AlgHom.comp_toLinearMap, toLinearMap_cofreeCounit]
  have h : (toComoduleHom φ hφ).toLinearMap = φ.toLinearMap :=
    LinearMap.ext (toComoduleHom_apply φ hφ)
  rw [← h, Comodule.Hom.cofreeLift_cofreeCounit_comp]

/-- The composite of `x.cofreeLift H` with an equivariant map is the map of the composite. -/
theorem _root_.AlgHom.cofreeLift_comp {A' : Type*} [Semiring A'] [Algebra R A']
    [ComoduleAlgebra R H A'] (x : A →ₐ[R] B) (φ : A' →ₐ[R] A)
    (hφ : ∀ a, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a)) :
    (x.cofreeLift H).comp φ = (x.comp φ).cofreeLift H := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.cofreeLift_apply, hφ, AlgHom.cofreeLift_apply,
    ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

variable (R H B) in
/-- The equivariant map that belongs to the projection is the identity. -/
@[simp]
theorem _root_.AlgHom.cofreeLift_cofreeCounit :
    letI := cofree R H B
    (cofreeCounit R H B).cofreeLift H = AlgHom.id R (B ⊗[R] H) := by
  let := cofree R H B
  simpa using AlgHom.cofreeLift_cofreeCounit_comp (AlgHom.id R (B ⊗[R] H)) fun a ↦ by simp

/-- An algebra map `A → B` is determined by its equivariant map `A → B ⊗[R] H`. -/
theorem _root_.AlgHom.cofreeLift_injective :
    Function.Injective (AlgHom.cofreeLift H : (A →ₐ[R] B) → (A →ₐ[R] B ⊗[R] H)) :=
  Function.LeftInverse.injective (g := (cofreeCounit R H B).comp)
    AlgHom.cofreeCounit_comp_cofreeLift

end Cofree

/-! ### Translations -/

section Translation

variable {R H B S T : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]

attribute [local instance] cofree

section Semiring

variable [Semiring B] [Algebra R B]

/-- The value of `x.cofreeLift H` at the point `(y, g)` of `Spec B × Spec H` is the translate by `g`
of the point `y.comp x`. -/
theorem _root_.AlgHom.productMap_comp_cofreeLift {A : Type*} [Semiring A] [Algebra R A]
    [ComoduleAlgebra R H A] (x : A →ₐ[R] B) (y : B →ₐ[R] S) (g : WithConv (H →ₐ[R] S)) :
    (productMap y g.ofConv).comp (x.cofreeLift H) = (y.comp x).pointAct g := by
  have h : (productMap y g.ofConv).comp (Algebra.TensorProduct.map x (AlgHom.id R H)) =
      Algebra.TensorProduct.lift (y.comp x) g.ofConv fun _ _ ↦ .all _ _ :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp
  rw [AlgHom.pointAct_def, ← h, AlgHom.cofreeLift, AlgHom.comp_assoc]

/-- The composite of the projection `B ⊗[R] H → B` with `x` is the point of `Spec B × Spec H` given
by `x` and the unit point of `Spec H`. -/
theorem _root_.AlgHom.comp_cofreeCounit (x : B →ₐ[R] S) :
    x.comp (cofreeCounit R H B) = productMap x (1 : WithConv (H →ₐ[R] S)).ofConv :=
  Algebra.TensorProduct.ext' fun b h ↦ by
    simp [AlgHom.convOne_def, Algebra.ofId_apply, Algebra.smul_def, mul_comm]

/-- A point `g'` of `Spec H` sends the point `(x, g)` of `Spec B × Spec H` to `(x, g * g')`. -/
@[simp]
theorem _root_.AlgHom.pointAct_productMap (x : B →ₐ[R] S) (g g' : WithConv (H →ₐ[R] S)) :
    (productMap x g.ofConv).pointAct g' = productMap x (g * g').ofConv := by
  have h (g : WithConv (H →ₐ[R] S)) :
      productMap x g.ofConv = (x.comp (cofreeCounit R H B)).pointAct g := by
    rw [← AlgHom.productMap_comp_cofreeLift, AlgHom.cofreeLift_cofreeCounit, AlgHom.comp_id]
  rw [h, h, AlgHom.pointAct_mul]

/-- The composite of the translations by `g` over `θ` and by `g'` over `θ'` is the translation by
the product of `θ' ∘ g` and `g'` over `θ' ∘ θ`. -/
theorem _root_.AlgHom.cofreeLift_productMap_comp (θ : B →ₐ[R] S) (θ' : S →ₐ[R] T)
    (g : WithConv (H →ₐ[R] S)) (g' : WithConv (H →ₐ[R] T)) :
    ((productMap θ' g'.ofConv).cofreeLift H).comp ((productMap θ g.ofConv).cofreeLift H) =
      (productMap (θ'.comp θ) (AlgHom.mapValue θ' g * g').ofConv).cofreeLift H := by
  rw [AlgHom.cofreeLift_comp _ _ (AlgHom.coact_cofreeLift _), AlgHom.productMap_comp_cofreeLift,
    Algebra.TensorProduct.comp_productMap, ← AlgHom.pointAct_productMap, AlgHom.mapValue_apply,
    ofConv_toConv]

/-- A point of `Spec H` is determined by its translation over a fixed map `θ`. -/
theorem _root_.AlgHom.cofreeLift_productMap_injective (θ : B →ₐ[R] S) :
    Function.Injective fun g : WithConv (H →ₐ[R] S) ↦ (productMap θ g.ofConv).cofreeLift H := by
  intro g g' h
  have h' := congrArg (·.comp Algebra.TensorProduct.includeRight) (AlgHom.cofreeLift_injective h)
  simp only [Algebra.TensorProduct.productMap_right] at h'
  exact ofConv_injective h'

end Semiring

variable (R H S) in
/-- The translation by the unit point is the identity. -/
@[simp]
theorem _root_.AlgHom.cofreeLift_productMap_one :
    (productMap (AlgHom.id R S) (1 : WithConv (H →ₐ[R] S)).ofConv).cofreeLift H =
      AlgHom.id R (S ⊗[R] H) := by
  rw [← AlgHom.comp_cofreeCounit, AlgHom.id_comp, AlgHom.cofreeLift_cofreeCounit]

-- The next two lemmas are not `@[simp]`, since `simp` rewrites `algebraMap S (S ⊗[R] H) s` to
-- `s ⊗ₜ 1` first.
/-- The projection `S ⊗[R] H → S` is the identity on the scalars from `S`. -/
theorem cofreeCounit_algebraMap (s : S) :
    cofreeCounit R H S (algebraMap S (S ⊗[R] H) s) = s := by
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- A translation over `θ` is `θ` on the scalars. -/
theorem _root_.AlgHom.cofreeLift_productMap_algebraMap (θ : S →ₐ[R] T) (g : H →ₐ[R] T) (s : S) :
    (productMap θ g).cofreeLift H (algebraMap S (S ⊗[R] H) s) = algebraMap T (T ⊗[R] H) (θ s) := by
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    AlgHom.cofreeLift_apply, Comodule.cofree_coact_tmul, Bialgebra.comul_one]
  simp [Algebra.TensorProduct.one_def]

end Translation

/-- **The trivial torsor.** Over an algebra `B`, the cofree comodule algebra of a flat commutative
Hopf algebra is a torsor. -/
theorem isTorsor_cofree (R H B : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Flat R H] [CommRing B] [Algebra R B] :
    letI := cofree R H B
    IsTorsor R H B (B ⊗[R] H) := by
  have h := (isTorsor_self R H).baseChange B
  have e : baseChange B (isTorsor_self R H).algebraMap_mem = cofree R H B :=
    ComoduleAlgebra.ext <| Comodule.ext <| TensorProduct.ext' fun b h ↦ by
      let := baseChange B (isTorsor_self R H).algebraMap_mem
      exact (coact_baseChange (isTorsor_self R H).algebraMap_mem (b ⊗ₜ h)).trans
        ((baseChangeCoact_tmul _ b h).trans (Comodule.cofreeCoact_tmul b h).symm)
  rwa [e] at h

end TauCeti.ComoduleAlgebra
