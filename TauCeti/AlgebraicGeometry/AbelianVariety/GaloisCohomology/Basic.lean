/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Galois
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# The Galois module of geometric points of an abelian variety

For an abelian variety `A` over a field `K`, the points `A(Kᵃˡᵍ)` with values in the algebraic
closure `Kᵃˡᵍ = AlgebraicClosure K` form a commutative group, on which the absolute Galois group
`G_K = Field.absoluteGaloisGroup K` acts by `σ • P = P ∘ Spec σ`, that is, on the coordinates of a
point. Every point is defined over a finite extension of `K`, so the action is continuous for the
Krull topology and the discrete topology on the points: `A(Kᵃˡᵍ)` is a discrete `G_K`-module. This
file packages it as an object `AbelianVariety.galoisModule A` of `TopRep ℤ G_K`, the coefficients of
the Galois cohomology `H¹(K, A)` in which the Tate–Shafarevich group of `A` lives.

A homomorphism `f : A ⟶ B` of abelian varieties acts on points by composition, compatibly with the
Galois action, and so induces a morphism `galoisModuleMap f` of Galois modules. This is functorial,
sends the pointwise product of homomorphisms to the sum of morphisms, and sends multiplication by
`n` on `A` to multiplication by `n`.

The algebraic closure, rather than the separable closure used for `AbelianVariety.geometricPoints`
and the Tate module, is used because Mathlib's absolute Galois group `Field.absoluteGaloisGroup K`,
and with it `ContinuousCohomology.tateShafarevich`, is the automorphism group of
`AlgebraicClosure K`. Over a perfect field, such as a number field, the two closures agree.

## Main definitions

* `AbelianVariety.algClosurePoints A`: the additive group `A(Kᵃˡᵍ)`, with its discrete topology and
  its continuous `G_K`-action.
* `AbelianVariety.algClosurePoints.map f`: the additive map `A(Kᵃˡᵍ) → B(Kᵃˡᵍ)` induced by a
  homomorphism.
* `AbelianVariety.galoisModule A`: `A(Kᵃˡᵍ)` as an object of `TopRep ℤ G_K`.
* `AbelianVariety.galoisModuleMap f`: the morphism of Galois modules induced by a homomorphism.

## Main results

* `AbelianVariety.isSmoothDiscrete_galoisModule`: `A(Kᵃˡᵍ)` is a smooth discrete `G_K`-module.
* `AbelianVariety.galoisModuleMap_id`, `AbelianVariety.galoisModuleMap_comp`,
  `AbelianVariety.galoisModuleMap_mul`, `AbelianVariety.galoisModuleMap_one` and
  `AbelianVariety.galoisModuleMap_mulBy`: functoriality and additivity.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, second edition (2006), Chapter I, §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Over

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The points `A(Kᵃˡᵍ)` of an abelian variety `A` over `K` with values in the algebraic closure
`Kᵃˡᵍ = AlgebraicClosure K`: the morphisms `Spec Kᵃˡᵍ → A` over `Spec K`, written additively. -/
noncomputable abbrev algClosurePoints (A : AbelianVariety K) : Type u :=
  Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ A.toOver)

namespace algClosurePoints

variable {A B C : AbelianVariety K}

-- The fields are checked on `Additive.toMul`, through which the action under construction is
-- the action of `Field.absoluteGaloisGroup.toAlgEquiv σ` on morphisms by definition.
/-- The absolute Galois group acts on `A(Kᵃˡᵍ)` by `σ • P = P ∘ Spec σ`, by group automorphisms. -/
noncomputable instance : DistribMulAction (Field.absoluteGaloisGroup K) A.algClosurePoints where
  smul σ P := Additive.ofMul (Field.absoluteGaloisGroup.toAlgEquiv σ • P.toMul)
  one_smul P := by
    apply Additive.toMul.injective
    exact (congrArg (fun τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦ τ • P.toMul)
      (_root_.map_one Field.absoluteGaloisGroup.toAlgEquiv)).trans (one_smul _ P.toMul)
  mul_smul σ τ P := by
    apply Additive.toMul.injective
    exact (congrArg (fun τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦ τ • P.toMul)
      (_root_.map_mul Field.absoluteGaloisGroup.toAlgEquiv σ τ)).trans (mul_smul _ _ P.toMul)
  smul_zero σ := by
    apply Additive.toMul.injective
    exact smul_one
      (N := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ A.toOver)
      (Field.absoluteGaloisGroup.toAlgEquiv σ)
  smul_add σ P Q := by
    apply Additive.toMul.injective
    exact smul_mul' (Field.absoluteGaloisGroup.toAlgEquiv σ) P.toMul Q.toMul

/-- The Galois action on `A(Kᵃˡᵍ)` is precomposition with the spectrum of the automorphism. -/
@[simp]
theorem toMul_smul (σ : Field.absoluteGaloisGroup K) (P : A.algClosurePoints) :
    Additive.toMul (σ • P) = Field.absoluteGaloisGroup.toAlgEquiv σ • Additive.toMul P :=
  (rfl)

/-- The points `A(Kᵃˡᵍ)` carry the discrete topology. -/
instance : TopologicalSpace A.algClosurePoints := ⊥

instance : DiscreteTopology A.algClosurePoints := ⟨rfl⟩

/-- The Galois action on `A(Kᵃˡᵍ)` is continuous: every point is defined over a finite extension
of `K`, so its stabilizer is open in the Krull topology. -/
instance : ContinuousSMul (Field.absoluteGaloisGroup K) A.algClosurePoints := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun P ↦ ?_
  -- The stabilizer of `P` is the fiber over `P` of its orbit map, which is locally constant.
  have hs : ((MulAction.stabilizer (Field.absoluteGaloisGroup K) P : Subgroup _) :
      Set (Field.absoluteGaloisGroup K)) =
      Field.absoluteGaloisGroup.toAlgEquiv ⁻¹'
        {τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K | τ • P.toMul = P.toMul} := by
    ext σ
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← Additive.toMul.injective.eq_iff,
      toMul_smul, Set.mem_preimage]
    rfl
  rw [hs]
  exact (Over.isLocallyConstant_pointGaloisAction A.toOver (L := AlgebraicClosure K)
    P.toMul).isOpen_fiber P.toMul

/-- The additive map `A(Kᵃˡᵍ) → B(Kᵃˡᵍ)` induced by a homomorphism `f : A ⟶ B`, `P ↦ f ∘ P`. -/
noncomputable def map (f : A ⟶ B) : algClosurePoints A →+ algClosurePoints B :=
  (IsMonHom.monoidHom (Hom.toOverHom f) _).toAdditive

/-- A homomorphism acts on points by composition. -/
@[simp]
theorem toMul_map (f : A ⟶ B) (P : A.algClosurePoints) :
    (map f P).toMul = P.toMul ≫ Hom.toOverHom f :=
  (rfl)

/-- The map on points induced by a homomorphism commutes with the Galois action. -/
theorem map_smul (f : A ⟶ B) (σ : Field.absoluteGaloisGroup K) (P : A.algClosurePoints) :
    map f (σ • P) = σ • map f P :=
  congrArg Additive.ofMul
    (Over.pointGaloisAction_smul_comp A.toOver (Field.absoluteGaloisGroup.toAlgEquiv σ) P.toMul
      (Hom.toOverHom f))

/-- The identity homomorphism induces the identity on points. -/
@[simp]
theorem map_id : map (𝟙 A) = AddMonoidHom.id A.algClosurePoints := by
  refine AddMonoidHom.ext fun P ↦ ?_
  apply Additive.toMul.injective
  simp only [toMul_map, Hom.toOverHom_id, Category.comp_id, AddMonoidHom.id_apply]

/-- The map on points is functorial. -/
theorem map_comp (f : A ⟶ B) (g : B ⟶ C) : map (f ≫ g) = (map g).comp (map f) := by
  refine AddMonoidHom.ext fun P ↦ ?_
  apply Additive.toMul.injective
  simp only [toMul_map, Hom.toOverHom_comp, Category.assoc, AddMonoidHom.coe_comp,
    Function.comp_apply]

open scoped Hom in
/-- The pointwise product of homomorphisms induces the sum of the maps on points. -/
@[simp]
theorem map_mul (f g : A ⟶ B) : map (f * g) = map f + map g := by
  refine AddMonoidHom.ext fun P ↦ ?_
  apply Additive.toMul.injective
  rw [add_apply, toMul_add, toMul_map, toMul_map, toMul_map, Hom.toOverHom_mul,
    MonObj.comp_mul]

open scoped Hom in
/-- The identity element of the group of homomorphisms induces the zero map on points. -/
@[simp]
theorem map_one : map (1 : A ⟶ B) = 0 := by
  refine AddMonoidHom.ext fun P ↦ ?_
  apply Additive.toMul.injective
  rw [zero_apply, toMul_zero, toMul_map, Hom.toOverHom_one, MonObj.comp_one]

/-- Multiplication by `n` on `A` acts on points as multiplication by `n`. -/
@[simp]
theorem map_mulBy (n : ℤ) : map (mulBy A n) = n • AddMonoidHom.id A.algClosurePoints := by
  refine AddMonoidHom.ext fun P ↦ ?_
  apply Additive.toMul.injective
  rw [toMul_map, comp_toOverHom_mulBy, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
    toMul_zsmul]

end algClosurePoints

/-- The discrete Galois module `A(Kᵃˡᵍ)` of an abelian variety `A` over `K`, as a topological
representation of the absolute Galois group `G_K` over `ℤ`. The body is exposed, as is that of
`TauCeti.ofDiscreteModule`, so that consumers see that its underlying module is `A(Kᵃˡᵍ)` and can
evaluate morphisms out of it at points. -/
@[expose] noncomputable def galoisModule (A : AbelianVariety K) :
    TopRep.{u} ℤ (Field.absoluteGaloisGroup K) :=
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) A.algClosurePoints

/-- The underlying module of `galoisModule A` is `A(Kᵃˡᵍ)`. -/
@[simp]
theorem galoisModule_V (A : AbelianVariety K) : (galoisModule A).V = algClosurePoints A :=
  (rfl)

/-- `A(Kᵃˡᵍ)` is a smooth discrete `G_K`-module: the stabilizer of every point is open. -/
theorem isSmoothDiscrete_galoisModule (A : AbelianVariety K) :
    IsSmoothDiscrete ℤ (galoisModule A) :=
  ofDiscreteModule_isSmoothDiscrete ℤ (Field.absoluteGaloisGroup K) A.algClosurePoints

variable {A B C : AbelianVariety K}

/-- The morphism of Galois modules `A(Kᵃˡᵍ) ⟶ B(Kᵃˡᵍ)` induced by a homomorphism `f : A ⟶ B`. -/
noncomputable def galoisModuleMap (f : A ⟶ B) : galoisModule A ⟶ galoisModule B :=
  ofDiscreteModuleMap (algClosurePoints.map f).toIntLinearMap (algClosurePoints.map_smul f)

/-- The morphism of Galois modules induced by a homomorphism acts as the map on points. -/
@[simp]
theorem galoisModuleMap_hom_apply (f : A ⟶ B) (P : A.algClosurePoints) :
    (galoisModuleMap f).hom P = algClosurePoints.map f P :=
  (rfl)

-- In the lemmas below, after rewriting the left-hand side to the map on points, the remaining
-- evaluation of an identity, composite, sum or integer multiple of morphisms of `TopRep` at a
-- point holds by definition (Mathlib's `TopRep.hom_id`, `TopRep.hom_comp`, `TopRep.hom_add` and
-- `TopRep.hom_smul` are all `rfl`), and is closed by `rfl`.
/-- Two morphisms out of `galoisModule A` agree when they agree on points. -/
private theorem galoisModuleMap_ext {X : TopRep.{u} ℤ (Field.absoluteGaloisGroup K)}
    {φ ψ : galoisModule A ⟶ X} (h : ∀ P : algClosurePoints A, φ.hom P = ψ.hom P) : φ = ψ :=
  TopRep.hom_ext (DFunLike.ext _ _ h)

/-- The identity homomorphism induces the identity of Galois modules. -/
@[simp]
theorem galoisModuleMap_id : galoisModuleMap (𝟙 A) = 𝟙 (galoisModule A) :=
  galoisModuleMap_ext fun P ↦ by
    rw [galoisModuleMap_hom_apply, algClosurePoints.map_id]
    rfl

/-- The morphism of Galois modules is functorial. -/
@[simp]
theorem galoisModuleMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    galoisModuleMap (f ≫ g) = galoisModuleMap f ≫ galoisModuleMap g :=
  galoisModuleMap_ext fun P ↦ by
    rw [galoisModuleMap_hom_apply, algClosurePoints.map_comp]
    rfl

open scoped Hom in
/-- The pointwise product of homomorphisms induces the sum of morphisms of Galois modules. -/
@[simp]
theorem galoisModuleMap_mul (f g : A ⟶ B) :
    galoisModuleMap (f * g) = galoisModuleMap f + galoisModuleMap g :=
  galoisModuleMap_ext fun P ↦ by
    rw [galoisModuleMap_hom_apply, algClosurePoints.map_mul]
    rfl

open scoped Hom in
/-- The identity element of the group of homomorphisms induces the zero morphism. -/
@[simp]
theorem galoisModuleMap_one : galoisModuleMap (1 : A ⟶ B) = 0 :=
  galoisModuleMap_ext fun P ↦ by
    rw [galoisModuleMap_hom_apply, algClosurePoints.map_one]
    rfl

/-- Multiplication by `n` on `A` induces multiplication by `n` on its Galois module. -/
@[simp]
theorem galoisModuleMap_mulBy (n : ℤ) :
    galoisModuleMap (mulBy A n) = n • 𝟙 (galoisModule A) :=
  galoisModuleMap_ext fun P ↦ by
    rw [galoisModuleMap_hom_apply, algClosurePoints.map_mulBy]
    rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
