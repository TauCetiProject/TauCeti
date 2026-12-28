/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit

import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Cofree comodule algebras and translations of the trivial torsor

Let `H` be a bialgebra over `R`, for instance the coordinate ring of an affine group `G`, and let
`S` be an `R`-algebra. The cofree comodule `S ⊗[R] H` is a comodule algebra. For commutative `S` and
`H` it is the coordinate ring of `Spec S × G`, on which `G` acts by right translation of the second
factor. For a flat group `G` this is the trivial `G`-torsor over `Spec S`.

The equivariant algebra maps `A → S ⊗[R] H` out of a comodule algebra `A` are the algebra maps
`A → S`: a point `q` of `X = Spec A` with values in `S` corresponds to its orbit map
`Spec S × G → X`, `(s, g) ↦ q(s) · g`. For `A = S ⊗[R] H` and `q` over a map `θ : S → T` of base
rings, `q` is the pair of `θ` and of a point `g` of `G` with values in `T`, and the orbit map is the
**translation** `(t, x) ↦ (θ(t), g(t) * x)`. So the maps between trivial torsors that cover
`θ` are the translations by the points of `G`.

## Main definitions

* `TauCeti.ComoduleAlgebra.cofree R H S`: the comodule algebra `S ⊗[R] H`.
* `TauCeti.ComoduleAlgebra.cofreeLift q`: the equivariant map `A → S ⊗[R] H` of a point `q : A → S`.
* `TauCeti.ComoduleAlgebra.cofreeLiftEquiv`: the universal property of the cofree comodule algebra.
* `TauCeti.ComoduleAlgebra.equivCofree`: the isomorphism of a torsor that has a section with the
  trivial torsor.
* `TauCeti.ComoduleAlgebra.translate θ g`: the translation by `g` over `θ`.

## Main results

* `TauCeti.ComoduleAlgebra.galoisMap_cofree_bijective`: for a commutative Hopf algebra `H` and any
  `S`, the Galois map of `S ⊗[R] H` over `S` is bijective.
* `TauCeti.ComoduleAlgebra.isTorsor_cofree`: the trivial torsor of a flat affine group.
* `TauCeti.ComoduleAlgebra.translate_comp_translate`: the composite of two translations.
* `TauCeti.ComoduleAlgebra.IsTorsor.nonempty_algHom_of_coact_eq`: a torsor with an equivariant map
  to the group has a section.
* `TauCeti.ComoduleAlgebra.existsUnique_eq_translate`: every equivariant map between trivial torsors
  is the translation by a unique point.
* `AlgHom.pointAct_lift`: the action of the points of `Spec H` on those of `Spec S × Spec H` is the
  multiplication on the second factor.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques* I, North-Holland, 1970, Chapitre III, §4.
-/

public section

open Algebra.TensorProduct (includeLeft includeRight)
open WithConv
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

section Cofree

variable (R H S : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring S] [Algebra R S]

/-- The cofree coaction on `S ⊗[R] H`, as a homomorphism of algebras. -/
private noncomputable def cofreeCoactAlgHom : S ⊗[R] H →ₐ[R] (S ⊗[R] H) ⊗[R] H :=
  (Algebra.TensorProduct.assoc R R R S H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R S) (Bialgebra.comulAlgHom R H))

private theorem toLinearMap_cofreeCoactAlgHom :
    (cofreeCoactAlgHom R H S).toLinearMap = Comodule.cofreeCoact R H S := by
  ext
  simp [cofreeCoactAlgHom, TensorProduct.AlgebraTensorModule.assoc_eq]

/-- The coaction of the cofree comodule as a composite of algebra maps. -/
theorem cofreeCoact_apply (x : S ⊗[R] H) :
    Comodule.cofreeCoact R H S x = (Algebra.TensorProduct.assoc R R R S H H).symm
      (Algebra.TensorProduct.map (AlgHom.id R S) (Bialgebra.comulAlgHom R H) x) :=
  (LinearMap.congr_fun (toLinearMap_cofreeCoactAlgHom R H S) x).symm

/-- The comodule algebra `S ⊗[R] H`, on the cofree comodule. For commutative `S` and `H` it is the
action of `Spec H` on `Spec S × Spec H` by right translation of the second factor. It is not a
global instance, since a tensor product can carry other coactions. -/
noncomputable abbrev cofree : ComoduleAlgebra R H (S ⊗[R] H) where
  toComodule := Comodule.cofree R H S
  coact_one := by simp [Algebra.TensorProduct.one_def]
  coact_mul := by
    rw [Comodule.cofree_coact, ← Comodule.cofreeCoact_def, ← toLinearMap_cofreeCoactAlgHom]
    exact map_mul (cofreeCoactAlgHom R H S)

variable {R H S}
variable {A A' T : Type*} [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [Semiring A'] [Algebra R A'] [ComoduleAlgebra R H A'] [Semiring T] [Algebra R T]

/-- The algebra map `a ↦ ∑ q a₀ ⊗ a₁` from a comodule algebra `A` to `S ⊗[R] H` that is given by an
algebra map `q : A → S`. For commutative algebras it is the orbit map `(s, g) ↦ q(s) · g` of the
point `q` of `Spec A` with values in `S`. -/
noncomputable def cofreeLift (q : A →ₐ[R] S) : A →ₐ[R] S ⊗[R] H :=
  (Algebra.TensorProduct.map q (AlgHom.id R H)).comp (coactAlgHom R H A)

theorem cofreeLift_apply (q : A →ₐ[R] S) (a : A) :
    cofreeLift (H := H) q a =
      Algebra.TensorProduct.map q (AlgHom.id R H) (coact (R := R) (C := H) a) := by
  simp [cofreeLift]

/-- The linear map of `cofreeLift q` is that of the lift to the cofree comodule. -/
theorem toLinearMap_cofreeLift (q : A →ₐ[R] S) :
    (cofreeLift (H := H) q).toLinearMap =
      letI := Comodule.cofree R H S
      (Comodule.Hom.cofreeLift (C := H) q.toLinearMap).toLinearMap := by
  ext a
  simp [cofreeLift_apply, Algebra.TensorProduct.map_apply_eq_map, LinearMap.rTensor_def]

/-- The map `cofreeLift q` respects the coactions. -/
theorem coact_cofreeLift (q : A →ₐ[R] S) (a : A) :
    letI := cofree R H S
    coact (R := R) (C := H) (cofreeLift (H := H) q a) =
      Algebra.TensorProduct.map (cofreeLift q) (AlgHom.id R H) (coact (R := R) (C := H) a) :=
  letI := cofree R H S
  coact_apply_of_toLinearMap_eq (toLinearMap_cofreeLift q).symm a

variable (R H S) in
/-- The counit projection `s ⊗ h ↦ ε(h) s`, as an algebra map: the restriction of functions on
`Spec S × Spec H` to the unit section. -/
noncomputable def cofreeCounitAlgHom : S ⊗[R] H →ₐ[R] S :=
  (Algebra.TensorProduct.rid R R S).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R S) (Bialgebra.counitAlgHom R H))

@[simp]
theorem cofreeCounitAlgHom_tmul (s : S) (h : H) :
    cofreeCounitAlgHom R H S (s ⊗ₜ h) = Coalgebra.counit (R := R) h • s := by
  simp [cofreeCounitAlgHom]

@[simp]
theorem toLinearMap_cofreeCounitAlgHom :
    (cofreeCounitAlgHom R H S).toLinearMap = Comodule.cofreeCounit R H S := by
  ext
  simp

/-- The map `q` is the restriction of its lift to the unit section. -/
@[simp]
theorem cofreeCounitAlgHom_comp_cofreeLift (q : A →ₐ[R] S) :
    (cofreeCounitAlgHom R H S).comp (cofreeLift q) = q :=
  AlgHom.toLinearMap_injective <| by
    rw [AlgHom.comp_toLinearMap, toLinearMap_cofreeCounitAlgHom, toLinearMap_cofreeLift,
      Comodule.Hom.cofreeCounit_comp_cofreeLift]

/-- An algebra map `A → S` is determined by its lift `A → S ⊗[R] H`. -/
theorem cofreeLift_injective :
    Function.Injective (cofreeLift : (A →ₐ[R] S) → (A →ₐ[R] S ⊗[R] H)) :=
  Function.LeftInverse.injective (g := (cofreeCounitAlgHom R H S).comp)
    cofreeCounitAlgHom_comp_cofreeLift

/-- An algebra map to `S ⊗[R] H` that respects the coactions is the lift of its restriction to the
unit section. -/
theorem cofreeLift_cofreeCounitAlgHom_comp (φ : A →ₐ[R] S ⊗[R] H)
    (hφ : letI := cofree R H S
      ∀ a, coact (R := R) (C := H) (φ a) =
        Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) a)) :
    cofreeLift ((cofreeCounitAlgHom R H S).comp φ) = φ := by
  let := cofree R H S
  refine AlgHom.toLinearMap_injective ?_
  rw [toLinearMap_cofreeLift, AlgHom.comp_toLinearMap, toLinearMap_cofreeCounitAlgHom]
  have h : (toComoduleHom φ hφ).toLinearMap = φ.toLinearMap :=
    LinearMap.ext (toComoduleHom_apply φ hφ)
  rw [← h, Comodule.Hom.cofreeLift_cofreeCounit_comp]

variable (R H A S) in
/-- **The universal property of the cofree comodule algebra**: the algebra maps `A → S ⊗[R] H` that
respect the coactions are the algebra maps `A → S`. -/
noncomputable def cofreeLiftEquiv :
    letI := cofree R H S
    (A →ₐ[R] S) ≃ {φ : A →ₐ[R] S ⊗[R] H // ∀ a, coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) a)} :=
  letI := cofree R H S
  { toFun q := ⟨cofreeLift q, coact_cofreeLift q⟩
    invFun φ := (cofreeCounitAlgHom R H S).comp φ
    left_inv := cofreeCounitAlgHom_comp_cofreeLift
    right_inv φ := Subtype.ext (cofreeLift_cofreeCounitAlgHom_comp φ.val φ.property) }

-- This lemma and `cofreeLiftEquiv_symm_apply` are not `@[simp]`: on their left-hand sides `simp`
-- rewrites the coaction of the cofree comodule in the subtype by `Comodule.cofree_coact`.
/-- The equivariant map that corresponds to `q` is `cofreeLift q`. -/
theorem coe_cofreeLiftEquiv_apply (q : A →ₐ[R] S) :
    (cofreeLiftEquiv R H S A q : A →ₐ[R] S ⊗[R] H) = cofreeLift q :=
  (rfl)

/-- The point that corresponds to an equivariant map is its restriction to the unit section. -/
theorem cofreeLiftEquiv_symm_apply (φ) :
    (cofreeLiftEquiv R H S A).symm φ = (cofreeCounitAlgHom R H S).comp φ :=
  (rfl)

/-- The lift of `q`, after an algebra map that respects the coactions. -/
theorem cofreeLift_comp (q : A' →ₐ[R] S) (φ : A →ₐ[R] A')
    (hφ : ∀ a, coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) a)) :
    (cofreeLift q).comp φ = cofreeLift (H := H) (q.comp φ) := by
  ext a
  rw [AlgHom.comp_apply, cofreeLift_apply, hφ, ← AlgHom.comp_apply,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, cofreeLift_apply]

/-- The lift of `q`, followed by the base change of an algebra map `θ` of the coefficients. -/
theorem map_comp_cofreeLift (θ : S →ₐ[R] T) (q : A →ₐ[R] S) :
    (Algebra.TensorProduct.map θ (AlgHom.id R H)).comp (cofreeLift q) =
      cofreeLift (H := H) (θ.comp q) := by
  rw [cofreeLift, cofreeLift, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    AlgHom.id_comp]

variable (R H S) in
/-- The lift of the counit projection of `S ⊗[R] H` is the identity. -/
@[simp]
theorem cofreeLift_cofreeCounitAlgHom :
    letI := cofree R H S
    cofreeLift (cofreeCounitAlgHom R H S) = AlgHom.id R (S ⊗[R] H) :=
  letI := cofree R H S
  cofreeLift_cofreeCounitAlgHom_comp (.id R _) (by simp)

/-- On `H` itself, the lift of a point `f` is the map `h ↦ ∑ f(h₁) ⊗ h₂` of the translated point. -/
@[simp]
theorem cofreeLift_self (f : H →ₐ[R] S) : cofreeLift f = f.translatedAlgHom := by
  ext h
  rw [cofreeLift_apply, Comodule.instSelf_coact, AlgHom.translatedAlgHom_apply]

/-- A coinvariant `a` is sent to `q a ⊗ 1`. -/
theorem cofreeLift_apply_of_mem_coinvariants (q : A →ₐ[R] S) {a : A}
    (ha : a ∈ coinvariants R H A) : cofreeLift q a = q a ⊗ₜ (1 : H) := by
  rw [cofreeLift_apply, mem_coinvariants.1 ha, Algebra.TensorProduct.map_tmul, map_one]

end Cofree

/-- The orbit map of a point with values in the base ring is its lift to `R ⊗[R] H`. -/
theorem lid_comp_cofreeLift {R H A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] (q : A →ₐ[R] R) :
    (Algebra.TensorProduct.lid R H).toAlgHom.comp (cofreeLift q) = orbitAlgHom H q := by
  ext a
  rw [orbitAlgHom_apply, Comodule.matrixCoefficient_def, AlgHom.comp_apply, cofreeLift_apply]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h => simp

/-! ### The action of points on the cofree comodule algebra -/

section PointAct

variable {R H S T : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring S] [Algebra R S] [CommSemiring T] [Algebra R T]

/-- The value of `cofreeLift q` at the point `(p, g)` of `Spec S × Spec H` is the translate by `g`
of the point `p.comp q`. -/
theorem lift_comp_cofreeLift {A : Type*} [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
    (q : A →ₐ[R] S) (p : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) :
    (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp (cofreeLift q) =
      (p.comp q).pointAct g := by
  have h : (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).comp
      (Algebra.TensorProduct.map q (AlgHom.id R H)) =
      Algebra.TensorProduct.lift (p.comp q) g.ofConv fun _ _ ↦ .all _ _ :=
    Algebra.TensorProduct.ext' fun _ _ ↦ by simp
  rw [AlgHom.pointAct_def, ← h, cofreeLift, AlgHom.comp_assoc]

/-- The composite of the counit projection `S ⊗[R] H → S` with `p` is the point of
`Spec S × Spec H` given by `p` and the unit point of `Spec H`. -/
theorem comp_cofreeCounitAlgHom (p : S →ₐ[R] T) :
    p.comp (cofreeCounitAlgHom R H S) =
      Algebra.TensorProduct.lift p (1 : WithConv (H →ₐ[R] T)).ofConv fun _ _ ↦ .all _ _ :=
  Algebra.TensorProduct.ext' fun s h ↦ by
    simp [AlgHom.convOne_apply, Algebra.smul_def, mul_comm]

attribute [local instance] cofree in
/-- A point `g'` of `Spec H` sends the point `(p, g)` of `Spec S × Spec H` to `(p, g * g')`. -/
@[simp]
theorem _root_.AlgHom.pointAct_lift (p : S →ₐ[R] T) (g g' : WithConv (H →ₐ[R] T)) :
    (Algebra.TensorProduct.lift p g.ofConv fun _ _ ↦ .all _ _).pointAct g' =
      Algebra.TensorProduct.lift p (g * g').ofConv fun _ _ ↦ .all _ _ := by
  have h (g : WithConv (H →ₐ[R] T)) :
      Algebra.TensorProduct.lift p g.ofConv (fun _ _ ↦ .all _ _) =
        (p.comp (cofreeCounitAlgHom R H S)).pointAct g := by
    rw [← lift_comp_cofreeLift, cofreeLift_cofreeCounitAlgHom, AlgHom.comp_id]
  rw [h, h, AlgHom.pointAct_mul]

end PointAct

/-! ### The trivial torsor -/

section Torsor

/-- The base change of the regular comodule algebra `H` along `R → S` is the cofree comodule
algebra. -/
theorem baseChange_self_eq_cofree (R H S : Type*) [CommSemiring R] [CommSemiring H]
    [Bialgebra R H] [CommSemiring S] [Algebra R S] :
    baseChange S (fun r ↦ (coinvariants R H H).algebraMap_mem r) = cofree R H S := by
  refine ComoduleAlgebra.ext (Comodule.ext (TensorProduct.ext' fun s h ↦ ?_))
  refine (baseChangeCoact_tmul _ s h).trans ((Comodule.cofree_coact_tmul s h).trans ?_).symm
  rw [Comodule.instSelf_coact]
  induction Coalgebra.comul (R := R) h with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y => simp

/-- The algebra `S` acts on the cofree comodule algebra `S ⊗[R] H` by coinvariants. -/
theorem algebraMap_mem_coinvariants_cofree (R H S : Type*) [CommSemiring R] [Semiring H]
    [Bialgebra R H] [CommSemiring S] [Algebra R S] (s : S) :
    letI := cofree R H S
    algebraMap S (S ⊗[R] H) s ∈ coinvariants R H (S ⊗[R] H) := by
  let := cofree R H S
  rw [mem_coinvariants, Algebra.TensorProduct.algebraMap_apply, Comodule.cofree_coact_tmul]
  simp [Algebra.TensorProduct.one_def]

/-- **The trivial torsor over any base.** For a commutative Hopf algebra `H` over `R` and an
`R`-algebra `S`, the comodule algebra `S ⊗[R] H` has bijective Galois map over `S`: the action of
`Spec H` on `Spec S × Spec H` by right translation on the second factor makes it a torsor over
`Spec S` as soon as it is faithfully flat. -/
theorem galoisMap_cofree_bijective (R H S : Type*) [CommSemiring R] [CommSemiring H]
    [HopfAlgebra R H] [CommSemiring S] [Algebra R S] :
    letI := cofree R H S
    Function.Bijective (galoisMap S (algebraMap_mem_coinvariants_cofree R H S)) := by
  have h (i : ComoduleAlgebra R H (S ⊗[R] H))
      (hi : baseChange S (fun r ↦ (coinvariants R H H).algebraMap_mem r) = i)
      (hS : ∀ s, algebraMap S (S ⊗[R] H) s ∈ coinvariants R H (S ⊗[R] H)) :
      Function.Bijective (galoisMap S hS) := by
    subst hi
    exact galoisMap_baseChange_bijective S _ galoisMap_self_bijective
  exact h _ (baseChange_self_eq_cofree R H S) _

/-- **The trivial torsor.** For a flat affine group `G = Spec H`, the comodule algebra `S ⊗[R] H` is
a `G`-torsor over `S`. -/
theorem isTorsor_cofree (R H S : Type*) [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
    [Module.Flat R H] [CommRing S] [Algebra R S] :
    letI := cofree R H S
    IsTorsor R H S (S ⊗[R] H) :=
  letI := cofree R H S
  { algebraMap_mem := algebraMap_mem_coinvariants_cofree R H S
    faithfullyFlat := Bialgebra.faithfullyFlat_of_flat
    bijective_galoisMap := galoisMap_cofree_bijective R H S }

end Torsor

/-! ### Torsors with a section -/

section Section

variable {R H B A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] [ComoduleAlgebra R H A] [CommSemiring B] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A] {hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A}

/-- **A torsor with a section is trivial.** Let `B` act by coinvariants on the comodule algebra `A`,
and let the Galois map of `A` be bijective, as for a torsor. Then a section `s : A → B` of
`X = Spec A` over `Y = Spec B` gives the isomorphism `Y × G ≅ X`, `(y, g) ↦ s(y) · g`. On coordinate
rings it is the map `cofreeLift s`. -/
noncomputable def equivCofree (hβ : Function.Bijective (galoisMap B hB)) (s : A →ₐ[B] B) :
    A ≃ₐ[B] B ⊗[R] H :=
  (Algebra.TensorProduct.lid B A).symm.trans (isBaseChange_map_comp_coactAlgHomOver hβ s).algEquiv

@[simp]
theorem equivCofree_apply (hβ : Function.Bijective (galoisMap B hB)) (s : A →ₐ[B] B) (a : A) :
    equivCofree hβ s a = cofreeLift (s.restrictScalars R) a := by
  simp [equivCofree, cofreeLift_apply]

/-- As a map of algebras over `R`, the isomorphism given by a section `s` is `cofreeLift s`. -/
theorem restrictScalars_equivCofree (hβ : Function.Bijective (galoisMap B hB)) (s : A →ₐ[B] B) :
    (equivCofree hβ s : A →ₐ[B] B ⊗[R] H).restrictScalars R = cofreeLift (s.restrictScalars R) :=
  AlgHom.ext fun a ↦ by simp

/-- The isomorphism given by a section respects the coactions. -/
theorem coact_equivCofree (hβ : Function.Bijective (galoisMap B hB)) (s : A →ₐ[B] B) (a : A) :
    letI := cofree R H B
    coact (R := R) (C := H) (equivCofree hβ s a) =
      Algebra.TensorProduct.map ((equivCofree hβ s : A →ₐ[B] B ⊗[R] H).restrictScalars R)
        (AlgHom.id R H) (coact (R := R) (C := H) a) := by
  rw [equivCofree_apply, restrictScalars_equivCofree, coact_cofreeLift]

end Section

section EquivariantMap

variable {R H B A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] [CommRing A]
  [Algebra R A] [ComoduleAlgebra R H A] [CommRing B] [Algebra R B] [Algebra B A]
  [IsScalarTower R B A]

/-- **A torsor with an equivariant map to the group has a section.** Let `A` be a torsor over `B`
under `G = Spec H`, and let `φ : H → A` respect the coactions, where `H` coacts on itself by its
comultiplication: `Spec A → G` is equivariant for the action of `G` by right translation. Then
`Spec A → Spec B` has a section: the torsor is trivial. -/
theorem IsTorsor.nonempty_algHom_of_coact_eq (hA : IsTorsor R H B A) (φ : H →ₐ[R] A)
    (hφ : ∀ h, coact (R := R) (C := H) (φ h) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Coalgebra.comul (R := R) h)) :
    Nonempty (A →ₐ[B] B) := by
  let := cofree R H B
  let ψ : B ⊗[R] H →ₐ[B] A :=
    Algebra.TensorProduct.lift (Algebra.ofId B A) φ fun _ _ ↦ .all _ _
  have hψ : Function.Bijective ψ := by
    refine hA.bijective_of_coact_eq (galoisMap_cofree_bijective R H B) ψ fun x ↦ ?_
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b h =>
      rw [Comodule.cofree_coact_tmul]
      simp only [ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, coact_mul,
        hA.coact_algebraMap, hφ]
      induction Coalgebra.comul (R := R) h with
      | add x y hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy]
      | tmul h₁ h₂ => simp
  exact ⟨((Algebra.TensorProduct.rid R B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) (Bialgebra.counitAlgHom R H))).comp
      (AlgEquiv.ofBijective ψ hψ).symm.toAlgHom⟩

end EquivariantMap

/-! ### Translations -/

section Translate

variable {R H S T U : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring T] [Algebra R T] [CommSemiring U] [Algebra R U]

section Semiring

variable [Semiring S] [Algebra R S]

attribute [local instance] cofree

/-- **The translation by a point** `g` of `G = Spec H` with values in `T`, over a map `θ : S → T`:
the map `S ⊗[R] H → T ⊗[R] H` of coordinate rings of `Spec T × G → Spec S × G`,
`(t, x) ↦ (θ(t), g(t) * x)`. On elements it is `s ⊗ h ↦ ∑ θ(s) g(h₁) ⊗ h₂`. -/
noncomputable def translate (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) :
    S ⊗[R] H →ₐ[R] T ⊗[R] H :=
  cofreeLift (Algebra.TensorProduct.lift θ g.ofConv fun _ _ ↦ .all _ _)

theorem translate_def (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) :
    translate θ g = cofreeLift (Algebra.TensorProduct.lift θ g.ofConv fun _ _ ↦ .all _ _) :=
  (rfl)

@[simp]
theorem translate_tmul (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (s : S) (h : H) :
    translate θ g (s ⊗ₜ h) = θ s ⊗ₜ 1 * g.ofConv.translatedAlgHom h := by
  rw [translate_def, cofreeLift_apply, Comodule.cofree_coact_tmul, AlgHom.translatedAlgHom_apply]
  induction Coalgebra.comul (R := R) h with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
  | tmul x y => simp

/-- The translation by the unit point is the base change of `H` along `θ`. -/
@[simp]
theorem translate_one (θ : S →ₐ[R] T) :
    translate θ (1 : WithConv (H →ₐ[R] T)) = Algebra.TensorProduct.map θ (AlgHom.id R H) := by
  rw [translate_def, ← comp_cofreeCounitAlgHom, ← map_comp_cofreeLift,
    cofreeLift_cofreeCounitAlgHom, AlgHom.comp_id]

/-- A translation respects the coactions. -/
theorem coact_translate (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (x : S ⊗[R] H) :
    coact (R := R) (C := H) (translate θ g x) =
      Algebra.TensorProduct.map (translate θ g) (AlgHom.id R H) (coact (R := R) (C := H) x) :=
  coact_cofreeLift _ x

/-- The point of `Spec S × G` given by `θ'` and `g'`, translated by `g`. -/
private theorem lift_comp_translate (θ' : T →ₐ[R] U) (g' : WithConv (H →ₐ[R] U))
    (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) :
    (Algebra.TensorProduct.lift θ' g'.ofConv fun _ _ ↦ .all _ _).comp (translate θ g) =
      Algebra.TensorProduct.lift (θ'.comp θ) (AlgHom.mapValue θ' g * g').ofConv
        fun _ _ ↦ .all _ _ := by
  rw [translate_def, lift_comp_cofreeLift, ← AlgHom.pointAct_lift]
  congr 1
  exact Algebra.TensorProduct.ext' fun s h ↦ by simp

/-- **The composite of two translations** is the translation by the product. -/
@[simp]
theorem translate_comp_translate (θ' : T →ₐ[R] U) (g' : WithConv (H →ₐ[R] U))
    (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) :
    (translate θ' g').comp (translate θ g) =
      translate (θ'.comp θ) (AlgHom.mapValue θ' g * g') := by
  rw [translate_def θ' g', cofreeLift_comp _ _ (coact_translate θ g), lift_comp_translate,
    translate_def]

/-- The composite of two translations, applied to an element. -/
@[simp]
theorem translate_translate (θ' : T →ₐ[R] U) (g' : WithConv (H →ₐ[R] U))
    (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (x : S ⊗[R] H) :
    translate θ' g' (translate θ g x) =
      translate (θ'.comp θ) (AlgHom.mapValue θ' g * g') x :=
  DFunLike.congr_fun (translate_comp_translate θ' g' θ g) x

/-- A translation determines its point. -/
theorem translate_injective (θ : S →ₐ[R] T) : Function.Injective (translate (H := H) θ) :=
  fun g g' h ↦ ofConv_injective <| by
    rw [translate_def, translate_def] at h
    simpa only [← AlgHom.comp_assoc, cofreeCounitAlgHom_comp_cofreeLift,
      Algebra.TensorProduct.lift_comp_includeRight'] using
      congrArg (fun φ ↦ (cofreeCounitAlgHom R H T).comp (φ.comp includeRight)) h

@[simp]
theorem translate_inj {θ : S →ₐ[R] T} {g g' : WithConv (H →ₐ[R] T)} :
    translate θ g = translate θ g' ↔ g = g' :=
  (translate_injective θ).eq_iff

end Semiring

variable [CommSemiring S] [Algebra R S]

attribute [local instance] cofree

-- This lemma is not `@[simp]`, since `simp` rewrites `algebraMap S (S ⊗[R] H) s` to `s ⊗ₜ 1` first.
/-- The counit projection `S ⊗[R] H → S` is the identity on the scalars from `S`. -/
theorem cofreeCounitAlgHom_algebraMap (s : S) :
    cofreeCounitAlgHom R H S (algebraMap S (S ⊗[R] H) s) = s := by
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- A translation covers the map `θ` of base rings. -/
theorem translate_algebraMap (θ : S →ₐ[R] T) (g : WithConv (H →ₐ[R] T)) (s : S) :
    translate θ g (algebraMap S _ s) = algebraMap T _ (θ s) := by
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- The translation by `g` over `θ` intertwines the translation by `b⁻¹` over `σ` with the
translation by `c⁻¹` over `σ'` if and only if `g * c * (σ' g)⁻¹` is the image `θ(b)` of `b`. -/
theorem translate_comp_translate_inv_eq_iff {R H S T : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] [CommSemiring S] [Algebra R S] [CommSemiring T] [Algebra R T]
    {θ : S →ₐ[R] T} {σ : S →ₐ[R] S} {σ' : T →ₐ[R] T} (hθ : σ'.comp θ = θ.comp σ)
    {b : WithConv (H →ₐ[R] S)} {c g : WithConv (H →ₐ[R] T)} :
    (translate θ g).comp (translate σ b⁻¹) = (translate σ' c⁻¹).comp (translate θ g) ↔
      g * c * (AlgHom.mapValue σ' g)⁻¹ = AlgHom.mapValue θ b := by
  rw [translate_comp_translate, translate_comp_translate, hθ, translate_inj, map_inv,
    inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

/-- **Every equivariant map between trivial torsors is a translation**, by a unique point. -/
theorem existsUnique_eq_translate {θ : S →ₐ[R] T} {φ : S ⊗[R] H →ₐ[R] T ⊗[R] H}
    (hθ : ∀ s, φ (algebraMap S _ s) = algebraMap T _ (θ s))
    (hφ : ∀ x, coact (R := R) (C := H) (φ x) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (coact (R := R) (C := H) x)) :
    ∃! g, φ = translate θ g := by
  refine existsUnique_of_exists_of_unique
    ⟨toConv (((cofreeCounitAlgHom R H T).comp φ).comp includeRight), ?_⟩
    fun g g' h h' ↦ translate_injective θ (h.symm.trans h')
  rw [translate_def, ← cofreeLift_cofreeCounitAlgHom_comp φ hφ]
  congr 1
  refine Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ ?_) (by simp [AlgHom.restrictScalars_self])
  simpa [Algebra.TensorProduct.algebraMap_apply] using congrArg (cofreeCounitAlgHom R H T) (hθ s)

end Translate

end TauCeti.ComoduleAlgebra
