/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.OverBase
public import TauCeti.AlgebraicGeometry.Sites.Etale.Galois.Cohomology
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.PurelyInseparable

/-!
# Étale cohomology over the separable and over the algebraic closure

Let `X` be a scheme over a field `k`, with separable closure `k^sep` and algebraic closure `k^alg`,
and let `F` be an abelian sheaf on the small étale site of `X`. The projection
`X_{k^alg} ⟶ X_{k^sep}` induces an isomorphism

`Hⁿ(X_{k^sep}, pr⁻¹ F) ≃ Hⁿ(X_{k^alg}, pr⁻¹ F)`

(`TauCeti.smallEtaleAlgebraicClosureEquiv`), because it is the base change of a purely inseparable
field extension and so does not change the small étale site. No torsion hypothesis on `F` is needed.
The isomorphism has the following properties.

* It is equivariant for the absolute Galois group `G_k`, which acts on the left side through its
  restriction to `k^sep` (`TauCeti.smallEtaleAlgebraicClosureEquiv_smallEtaleAbsoluteGaloisAction`).
  This is `TauCeti.smallEtaleGaloisAction_smallEtaleCoverMap_separableClosure_val` with
  coefficients `F` in place of `(𝟙 X)⁻¹ F` in the target.
* It is natural in `F` and commutes with connecting homomorphisms. For the abelian sheaf underlying
  an étale sheaf of `Λ`-modules, naturality for the multiplications by elements of `Λ` says that it
  is `Λ`-linear.
* It commutes with the pullbacks along a morphism `f : X' ⟶ X` over `k`
  (`TauCeti.smallEtaleAlgebraicClosureEquiv_smallEtaleCoverMap_genericFiberMapOfHom`).
* It commutes with a change of the base field `k ⊆ k'`, for an embedding `ψ : k^alg → k'^alg` over
  `k` and the embedding `k^sep → k'^sep` that it induces
  (`TauCeti.smallEtaleAlgebraicClosureEquiv_smallEtaleCoverMap_genericFiberTowerIso`).

The first three hold for the pullback along `X_{Ω'} ⟶ X_Ω` for every map `Ω → Ω'` of algebras over
a commutative ring `R`, and it is an isomorphism if `Ω → Ω'` is a purely inseparable extension of
fields (`TauCeti.smallEtaleCoverMapOver_genericFiberMap_bijective`).

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe w u

open CategoryTheory AlgebraicGeometry

namespace TauCeti

noncomputable section

section ChangeOfAlgebra

variable (R : Type u) {Ω Ω' : Type u} [CommRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

section Action

variable [CommRing Ω] [CommRing Ω'] [Algebra R Ω] [Algebra R Ω'] (φ : Ω →ₐ[R] Ω')
  [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω' toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **Change of the algebra intertwines compatible automorphisms.** For an `R`-algebra map
`φ : Ω → Ω'` and `R`-algebra automorphisms `σ` of `Ω` and `σ'` of `Ω'` with `σ' ∘ φ = φ ∘ σ`, the
pullback `Hⁿ(X_Ω, pr⁻¹ F) →+ Hⁿ(X_{Ω'}, pr⁻¹ F)` along the comparison map `X_{Ω'} ⟶ X_Ω` of `φ`
intertwines `ρ(σ)` with `ρ(σ')`. -/
theorem smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap (σ : Ω ≃ₐ[R] Ω)
    (σ' : Ω' ≃ₐ[R] Ω') (hσ : (σ' : Ω' →ₐ[R] Ω').comp φ = φ.comp σ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι R Ω toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleGaloisAction R Ω' toBase F n σ'
        ((genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n x) =
      (genericFiberι R Ω toBase).smallEtaleCoverMapOver (genericFiberι R Ω' toBase)
          (genericFiberMap R φ toBase) (genericFiberMap_genericFiberι R φ toBase) F n
        (smallEtaleGaloisAction R Ω toBase F n σ x) := by
  simp only [smallEtaleGaloisAction_apply]
  refine Scheme.Hom.smallEtaleCoverAction_smallEtaleCoverMapOver _ _ _ _ _ _ _ _ ?_ F x
  rw [← genericFiberMap_comp, ← genericFiberMap_comp, hσ]

end Action

section PurelyInseparable

variable [Field Ω] [Field Ω'] [Algebra R Ω] [Algebra R Ω'] {φ : Ω →ₐ[R] Ω'}

/-- For a homomorphism `φ : Ω → Ω'` of fields over `R`, the comparison map `X_{Ω'} ⟶ X_Ω` is
surjective. -/
instance surjective_genericFiberMap : Surjective (genericFiberMap R φ toBase) :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_genericFiberMap R φ toBase).flip
    inferInstance

/-- For a purely inseparable extension `φ : Ω → Ω'` of fields over `R`, base change along the
comparison map `X_{Ω'} ⟶ X_Ω` is an equivalence from étale `X_Ω`-schemes to étale
`X_{Ω'}`-schemes. -/
theorem isEquivalence_smallEtaleBaseChange_genericFiberMap
    (hφ : φ.toRingHom.IsPurelyInseparable) :
    (genericFiberMap R φ toBase).smallEtaleBaseChange.IsEquivalence := by
  algebraize [φ.toRingHom]
  exact Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isPurelyInseparable _ Ω Ω'
    (isPullback_genericFiberMap R φ toBase)

variable [HasExt.{w} (Sheaf ((genericFiber R Ω toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber R Ω' toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **Purely inseparable field extensions do not change étale cohomology.** For a purely inseparable
extension `φ : Ω → Ω'` of fields over `R`, the pullback `Hⁿ(X_Ω, pr⁻¹ F) → Hⁿ(X_{Ω'}, pr⁻¹ F)`
along the comparison map `X_{Ω'} ⟶ X_Ω` is bijective. -/
theorem smallEtaleCoverMapOver_genericFiberMap_bijective (hφ : φ.toRingHom.IsPurelyInseparable)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective ((genericFiberι R Ω toBase).smallEtaleCoverMapOver
      (genericFiberι R Ω' toBase) (genericFiberMap R φ toBase)
      (genericFiberMap_genericFiberι R φ toBase) F n) :=
  have := isEquivalence_smallEtaleBaseChange_genericFiberMap R toBase hφ
  Scheme.Hom.smallEtaleCoverMapOver_bijective ..

end PurelyInseparable

end ChangeOfAlgebra

section AlgebraicClosure

variable (k : Type u) [Field k] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of k))
variable [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w}
  (Sheaf ((genericFiber k (AlgebraicClosure k) toBase).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- For a scheme `X` over a field `k`, the pullback `Hⁿ(X_{k^sep}, pr⁻¹ F) → Hⁿ(X_{k^alg}, pr⁻¹ F)`
along the projection `X_{k^alg} ⟶ X_{k^sep}` is bijective. -/
theorem smallEtaleCoverMapOver_separableClosure_val_bijective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective ((genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMapOver
      (genericFiberι k (AlgebraicClosure k) toBase)
      (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase)
      (genericFiberMap_genericFiberι k _ toBase) F n) :=
  smallEtaleCoverMapOver_genericFiberMap_bijective k toBase
    (RingHom.isPurelyInseparable_algebraMap_iff.2
      (separableClosure.isPurelyInseparable k (AlgebraicClosure k))) F n

/-- **Étale cohomology over the separable and over the algebraic closure agree.** For a scheme `X`
over a field `k` and an abelian sheaf `F` on its small étale site, the isomorphism
`Hⁿ(X_{k^sep}, pr⁻¹ F) ≃+ Hⁿ(X_{k^alg}, pr⁻¹ F)` given by pullback along the projection
`X_{k^alg} ⟶ X_{k^sep}`. -/
def smallEtaleAlgebraicClosureEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
        AddCommGrpCat.{u}).obj F) n ≃+
      Sheaf.H (((genericFiberι k (AlgebraicClosure k) toBase).smallEtalePullback
        AddCommGrpCat.{u}).obj F) n :=
  AddEquiv.ofBijective _ (smallEtaleCoverMapOver_separableClosure_val_bijective k toBase F n)

/-- `smallEtaleAlgebraicClosureEquiv` is the pullback along `X_{k^alg} ⟶ X_{k^sep}` over `X`. -/
lemma smallEtaleAlgebraicClosureEquiv_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {n : ℕ} (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAlgebraicClosureEquiv k toBase F n x =
      (genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMapOver
        (genericFiberι k (AlgebraicClosure k) toBase)
        (genericFiberMap k (separableClosure k (AlgebraicClosure k)).val toBase)
        (genericFiberMap_genericFiberι k _ toBase) F n x :=
  (rfl)

/-- **The comparison of étale cohomology over `k^sep` and over `k^alg` is Galois-equivariant**:
it intertwines the action of `σ ∈ G_k` on `Hⁿ(X_{k^sep}, pr⁻¹ F)`, through its restriction to
`k^sep`, with its action on `Hⁿ(X_{k^alg}, pr⁻¹ F)`. -/
theorem smallEtaleAlgebraicClosureEquiv_smallEtaleAbsoluteGaloisAction
    (σ : Field.absoluteGaloisGroup k) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAlgebraicClosureEquiv k toBase F n (smallEtaleAbsoluteGaloisAction k toBase F n σ x) =
      smallEtaleGaloisAction k (AlgebraicClosure k) toBase F n σ
        (smallEtaleAlgebraicClosureEquiv k toBase F n x) := by
  rw [smallEtaleAbsoluteGaloisAction_apply, smallEtaleAlgebraicClosureEquiv_apply,
    smallEtaleAlgebraicClosureEquiv_apply]
  have hσ : (AlgEquiv.toAlgHom (A₁ := AlgebraicClosure k) σ).comp
        (separableClosure k (AlgebraicClosure k)).val =
      (separableClosure k (AlgebraicClosure k)).val.comp
        (AlgEquiv.toAlgHom (A₁ := SeparableClosure k) (absoluteGaloisGroupRestrictEquiv k σ)) :=
    AlgHom.ext fun y ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply k σ y).symm
  exact (smallEtaleGaloisAction_smallEtaleCoverMapOver_genericFiberMap k toBase _ _ _ hσ F x).symm

/-- The comparison of étale cohomology over `k^sep` and over `k^alg` is natural in the coefficient
sheaf on `X`. -/
theorem smallEtaleAlgebraicClosureEquiv_naturality
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleAlgebraicClosureEquiv k toBase F₂ n
        (Sheaf.H.map (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
          AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map (((genericFiberι k (AlgebraicClosure k) toBase).smallEtalePullback
          AddCommGrpCat.{u}).map f) n
        (smallEtaleAlgebraicClosureEquiv k toBase F₁ n x) := by
  simp only [smallEtaleAlgebraicClosureEquiv_apply]
  exact Scheme.Hom.smallEtaleCoverMapOver_naturality _ _ _ _ f x

/-- The comparison of étale cohomology over `k^sep` and over `k^alg` commutes with the connecting
homomorphisms of a short exact sequence of abelian sheaves on `X`. -/
theorem smallEtaleAlgebraicClosureEquiv_δ
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj S.X₃) n₀) :
    smallEtaleAlgebraicClosureEquiv k toBase S.X₁ n₁
        (Sheaf.H.δ (hS.map_of_exact ((genericFiberι k
          (SeparableClosure k) toBase).smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ h x) =
      Sheaf.H.δ (hS.map_of_exact ((genericFiberι k (AlgebraicClosure k) toBase).smallEtalePullback
          AddCommGrpCat.{u})) n₀ n₁ h
        (smallEtaleAlgebraicClosureEquiv k toBase S.X₃ n₀ x) := by
  simp only [smallEtaleAlgebraicClosureEquiv_apply]
  exact Scheme.Hom.smallEtaleCoverMapOver_δ _ _ _ _ hS n₀ n₁ h x

section OfHom

variable {X' : Scheme.{u}} {toBase} {toBase' : X' ⟶ Spec (.of k)} (f : X' ⟶ X)
  (hf : f ≫ toBase = toBase')
  [HasExt.{w}
  (Sheaf ((genericFiber k (SeparableClosure k) toBase').left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w}
  (Sheaf ((genericFiber k (AlgebraicClosure k) toBase').left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- The comparison of étale cohomology over `k^sep` and over `k^alg` commutes with the pullbacks
along the scalar extensions of a morphism `f : X' ⟶ X` over `k`. -/
theorem smallEtaleAlgebraicClosureEquiv_smallEtaleCoverMap_genericFiberMapOfHom
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAlgebraicClosureEquiv k toBase' ((f.smallEtalePullback AddCommGrpCat.{u}).obj F) n
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (SeparableClosure k) toBase') f
          (genericFiberMapOfHom k (SeparableClosure k) f hf)
          (genericFiberMapOfHom_genericFiberι k _ f hf) F n x) =
      (genericFiberι k (AlgebraicClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k (AlgebraicClosure k) toBase') f
          (genericFiberMapOfHom k (AlgebraicClosure k) f hf)
          (genericFiberMapOfHom_genericFiberι k _ f hf) F n
        (smallEtaleAlgebraicClosureEquiv k toBase F n x) := by
  rw [smallEtaleAlgebraicClosureEquiv_apply, smallEtaleAlgebraicClosureEquiv_apply,
    Scheme.Hom.smallEtaleCoverMapOver_smallEtaleCoverMap,
    Scheme.Hom.smallEtaleCoverMap_smallEtaleCoverMapOver]
  exact DFunLike.congr_fun (Scheme.Hom.smallEtaleCoverMap_congr _ _
    (genericFiberMap_genericFiberMapOfHom k _ f hf _) _ _ F n) x

end OfHom

section ChangeOfField

variable {k} {k' : Type u} [Field k'] [Algebra k k']

variable
  [HasExt.{w} (Sheaf ((genericFiber k' (SeparableClosure k')
    (genericFiber k k' toBase).hom).left.smallEtaleTopology) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf ((genericFiber k' (AlgebraicClosure k')
    (genericFiber k k' toBase).hom).left.smallEtaleTopology) AddCommGrpCat.{u})]

/-- **The comparison of étale cohomology over `k^sep` and over `k^alg` commutes with a change of the
base field.** Let `k ⊆ k'` be a field extension, `ψ : k^alg → k'^alg` an embedding over `k` and
`φ : k^sep → k'^sep` its restriction, which is `ψ.restrictSeparableClosure`. The
comparison isomorphisms of `X` over `k` and of `X_{k'}` over `k'` commute with the pullbacks along
`(X_{k'})_{k'^sep} ≅ X_{k'^sep} ⟶ X_{k^sep}` and `(X_{k'})_{k'^alg} ≅ X_{k'^alg} ⟶ X_{k^alg}`. -/
theorem smallEtaleAlgebraicClosureEquiv_smallEtaleCoverMap_genericFiberTowerIso
    (φ : SeparableClosure k →ₐ[k] SeparableClosure k')
    (ψ : AlgebraicClosure k →ₐ[k] AlgebraicClosure k')
    (h : ∀ x : SeparableClosure k, (φ x : AlgebraicClosure k') = ψ x)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H (((genericFiberι k (SeparableClosure k) toBase).smallEtalePullback
      AddCommGrpCat.{u}).obj F) n) :
    smallEtaleAlgebraicClosureEquiv k' (genericFiber k k' toBase).hom
        (((genericFiberι k k' toBase).smallEtalePullback AddCommGrpCat.{u}).obj F) n
        ((genericFiberι k (SeparableClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k' (SeparableClosure k') (genericFiber k k' toBase).hom)
          (genericFiberι k k' toBase)
          ((genericFiberTowerIso k k' (SeparableClosure k') toBase).hom ≫
            genericFiberMap k φ toBase) (by simp) F n x) =
      (genericFiberι k (AlgebraicClosure k) toBase).smallEtaleCoverMap
          (genericFiberι k' (AlgebraicClosure k') (genericFiber k k' toBase).hom)
          (genericFiberι k k' toBase)
          ((genericFiberTowerIso k k' (AlgebraicClosure k') toBase).hom ≫
            genericFiberMap k ψ toBase) (by simp) F n
        (smallEtaleAlgebraicClosureEquiv k toBase F n x) := by
  have hφ : ((separableClosure k' (AlgebraicClosure k')).val.restrictScalars k).comp φ =
      ψ.comp (separableClosure k (AlgebraicClosure k)).val :=
    AlgHom.ext h
  rw [smallEtaleAlgebraicClosureEquiv_apply, smallEtaleAlgebraicClosureEquiv_apply,
    Scheme.Hom.smallEtaleCoverMapOver_smallEtaleCoverMap,
    Scheme.Hom.smallEtaleCoverMap_smallEtaleCoverMapOver]
  -- Both sides are the map of covers along the same morphism `(X_{k'})_{k'^alg} ⟶ X_{k^sep}`.
  refine DFunLike.congr_fun (Scheme.Hom.smallEtaleCoverMap_congr _ _ ?_ _ _ F n) x
  rw [Category.assoc, ← genericFiberMap_comp, ← hφ, genericFiberMap_comp]
  exact genericFiberMap_genericFiberTowerIso_hom_assoc k k' toBase _ _

end ChangeOfField

end AlgebraicClosure

end

end TauCeti
