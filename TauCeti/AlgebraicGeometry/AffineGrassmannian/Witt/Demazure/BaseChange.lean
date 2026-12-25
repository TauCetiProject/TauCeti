/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure.Basic

/-!
# Base change of the Demazure functor of a Witt vector module

Let `Q` be a `W(R)`-module and `S` a perfect `R`-algebra of characteristic `p`. The restriction of
the Demazure functor `Dem_μ(Q)` to perfect `S`-algebras is the Demazure functor of the
`W(S)`-module `W(S) ⊗ Q` (`TauCeti.AffineGrassmannian.wittDemazureBaseChangeIso`), through the
isomorphisms `W(T) ⊗[W(S)] (W(S) ⊗[W(R)] Q) ≃ W(T) ⊗[W(R)] Q`. For `R = k` a field and `S` an
extension field `L`, this is the base change of `Dem_μ(Q)` to `L`.

## Main definitions

* `TauCeti.AffineGrassmannian.wittDemazureBaseChangeIso`: the isomorphism between `Dem_μ(W(S) ⊗ Q)`
  and the restriction of `Dem_μ(Q)` to perfect `S`-algebras.

## Main results

* `TauCeti.AffineGrassmannian.exists_wittDemazureBaseChangeIso_hom_app_N`: the steps of the
  filtrations which this isomorphism identifies.
* `TauCeti.AffineGrassmannian.restrictScalars_wittVector_map`,
  `TauCeti.AffineGrassmannian.cancelBaseChange_wittVector_tmul`: for perfect `S`-algebras `T`, the
  maps `W(T) → W(T')` over `W(S)` and over `W(R)` agree, and the isomorphism
  `W(T) ⊗ (W(S) ⊗ Q) ≃ W(T) ⊗ Q` is given by the structure map of `T`.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7, especially 7.10–7.13.
-/

public section

open CategoryTheory TensorProduct CommAlgCat TauCeti.CommAlgCat

universe u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

local notation "𝕎" => WittVector p

namespace TauCeti.AffineGrassmannian

attribute [local instance] WittVector.mapAlgebra

/-- For a perfect `S`-algebra `T`, the action of `W(R)` on `W(T)` through `R → T` is the one through
`W(S)`. -/
theorem isScalarTower_wittVector {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) :=
  -- `R` acts on the restriction of `T` through `R → S`.
  letI : Algebra R T.obj := Algebra.compHom T.obj (algebraMap R S.obj)
  haveI : IsScalarTower R S.obj T.obj :=
    .of_algebraMap_eq (algebraMap_restrictScalarsObj (algebraMap R S.obj) T.obj)
  WittVector.isScalarTower_mapAlgebra

/-- For the action of `W(S)` on `W(T)` through `S → T`, the structure map `W(S) → W(T)` is `W`
applied to the structure map of `T`. -/
theorem toAlgHom_wittVector_eq {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    haveI := isScalarTower_wittVector T
    IsScalarTower.toAlgHom (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) =
      ((wittVector p R).map (perfectStructureMap T).hom).hom := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  have hST : algebraMap S.obj T.obj = (perfectStructureMap T).hom.hom.toRingHom :=
    RingHom.ext fun s ↦ (perfectStructureMap_hom_hom_apply T s).symm
  exact DFunLike.ext _ _ fun w ↦ (RingHom.congr_fun WittVector.algebraMap_mapAlgebra w).trans <|
    (congrArg (fun f ↦ WittVector.map f w) hST).trans
      (wittVector_map_hom_apply p (perfectStructureMap T).hom w).symm

/-- For a map `χ : T ⟶ T'` of perfect `S`-algebras, the map `W(T) → W(T')` of `W(S)`-algebras,
regarded as a map of `W(R)`-algebras, is `W` applied to the restriction of `χ` to `R`. -/
theorem restrictScalars_wittVector_map {S : PerfectFpAlgCat.{u} p R}
    {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T') :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    letI : Algebra (𝕎 R) (𝕎 T'.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T'.obj) := isScalarTower_wittVector T'
    letI φ : 𝕎 T.obj →ₐ[𝕎 S.obj] 𝕎 T'.obj := ((wittVector p S.obj).map χ.hom).hom
    φ.restrictScalars (𝕎 R) =
      ((wittVector p R).map ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom).hom := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  let : Algebra (𝕎 R) (𝕎 T'.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
  -- Restriction of scalars does not change the map of rings underlying `χ`.
  exact DFunLike.ext _ _ fun w ↦ (wittVector_map_hom_apply p χ.hom w).trans
    (wittVector_map_hom_apply p ((perfectRestrictScalars (algebraMap R S.obj)).map χ).hom w).symm

/-- `W(S) ⊗ (p) → W(S) ⊗ W(R)` is injective for a perfect `R`-algebra `S`. -/
theorem lTensor_span_natCast_subtype_injective (S : PerfectFpAlgCat.{u} p R) :
    Function.Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 S.obj)) :=
  Ideal.injectiveLTensorSubtype_iff.1 ((perfectWittVector p R).obj S).property

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p R) Q]

/-- The isomorphism `W(T) ⊗ (W(S) ⊗ Q) ≃ W(T) ⊗ Q` sends `b ⊗ z` to `b` times the image of `z` under
the map `W(S) ⊗ Q → W(T) ⊗ Q` induced by the structure map of `T`. -/
theorem cancelBaseChange_wittVector_tmul {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj)
    (b : (wittVector p R).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj)
    (z : 𝕎 S.obj ⊗[𝕎 R] Q) :
    letI : Algebra (𝕎 R) (𝕎 T.obj) :=
      WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
    haveI : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
    AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) (𝕎 T.obj) Q (b ⊗ₜ z) =
      b • ((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q z := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  exact (AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor (B := 𝕎 T.obj) b z).trans
    (congrArg (fun φ : 𝕎 S.obj →ₐ[𝕎 R] 𝕎 T.obj ↦
      HSMul.hSMul (α := 𝕎 T.obj) b (φ.toLinearMap.rTensor Q z)) (toAlgHom_wittVector_eq T))

/-- The isomorphism `wittDemazureBaseChangeIso` on points over a perfect `S`-algebra `T`. -/
private noncomputable def baseChangeEquiv {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    (wittDemazureFunctor p μ (𝕎 S.obj ⊗[𝕎 R] Q)).obj T ≃
      (wittDemazureFunctor p μ Q).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T) :=
  letI : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  haveI := isScalarTower_wittVector T
  Ideal.DemazureFiltration.congr (A := 𝕎 T.obj) (M := 𝕎 T.obj ⊗[𝕎 S.obj] (𝕎 S.obj ⊗[𝕎 R] Q))
    (M' := 𝕎 T.obj ⊗[𝕎 R] Q) (I := (Ideal.span {(p : 𝕎 S.obj)}).map (algebraMap _ (𝕎 T.obj)))
    (J := (Ideal.span {(p : 𝕎 R)}).map (algebraMap _ (𝕎 T.obj)))
    (by simp only [Ideal.map_span, Set.image_singleton, map_natCast])
    (AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) (𝕎 T.obj) Q)

/-- `baseChangeEquiv` is natural. -/
private theorem baseChangeEquiv_map {S : PerfectFpAlgCat.{u} p R}
    {T T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T')
    (G : (wittDemazureFunctor p μ (𝕎 S.obj ⊗[𝕎 R] Q)).obj T) :
    baseChangeEquiv T' ((wittDemazureFunctor p μ (𝕎 S.obj ⊗[𝕎 R] Q)).map χ G) =
      (wittDemazureFunctor p μ Q).map ((perfectRestrictScalars (algebraMap R S.obj)).map χ)
        (baseChangeEquiv T G) := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  let : Algebra (𝕎 R) (𝕎 T'.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T').obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  have h' : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T'.obj) := isScalarTower_wittVector T'
  have hinj : Function.Injective ((Ideal.span {(p : 𝕎 R)}).subtype.lTensor (𝕎 T'.obj)) :=
    lTensor_span_natCast_subtype_injective
      ((perfectRestrictScalars (algebraMap R S.obj)).obj T')
  let φ : 𝕎 T.obj →ₐ[𝕎 S.obj] 𝕎 T'.obj := ((wittVector p S.obj).map χ.hom).hom
  -- By definition both functors map a filtration by `Ideal.DemazureFiltration.map`. The types of
  -- `G` and of the filtrations in `congr_cancelBaseChange_map` agree by definition, but `rw` does
  -- not see this.
  exact (Ideal.DemazureFiltration.congr_cancelBaseChange_map (B := 𝕎 T.obj) (C := 𝕎 T'.obj)
    (I := Ideal.span {(p : 𝕎 R)}) (I' := Ideal.span {(p : 𝕎 S.obj)}) _ _
    (lTensor_span_natCast_subtype_injective T') hinj φ G).trans
      (congrArg (fun φ ↦ Ideal.DemazureFiltration.map φ hinj (baseChangeEquiv T G))
        (restrictScalars_wittVector_map χ))

variable (p μ Q) in
/-- **Base change of the Demazure functor.** For a perfect `R`-algebra `S` of characteristic `p`,
the Demazure functor of `W(S) ⊗ Q` is the restriction to perfect `S`-algebras of the Demazure
functor of `Q`. -/
noncomputable def wittDemazureBaseChangeIso (S : PerfectFpAlgCat.{u} p R) :
    wittDemazureFunctor.{u} p μ (𝕎 S.obj ⊗[𝕎 R] Q) ≅
      perfectRestrictScalars (algebraMap R S.obj) ⋙ wittDemazureFunctor p μ Q :=
  NatIso.ofComponents (fun T ↦ (baseChangeEquiv T).toIso)
    fun χ ↦ by ext G; exact baseChangeEquiv_map χ G

/-- The steps over `T` of the filtration of `W(T) ⊗ Q` attached to a filtration `G` of
`W(T) ⊗ (W(S) ⊗ Q)` are the images of the steps of `G` under an isomorphism `u`, which sends
`b ⊗ z` to `b` times the image of `z ∈ W(S) ⊗ Q`. -/
theorem exists_wittDemazureBaseChangeIso_hom_app_N {S : PerfectFpAlgCat.{u} p R}
    (T : PerfectFpAlgCat.{u} p S.obj) :
    ∃ u : (wittVector p S.obj).obj T.obj ⊗[𝕎 S.obj] (𝕎 S.obj ⊗[𝕎 R] Q) ≃+
        (wittVector p R).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj ⊗[𝕎 R] Q,
      (∀ (b : (wittVector p R).obj ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj) z,
        u (b ⊗ₜ z) =
          b • ((wittVector p R).map (perfectStructureMap T).hom).hom.toLinearMap.rTensor Q z) ∧
      ∀ (G : (wittDemazureFunctor p μ (𝕎 S.obj ⊗[𝕎 R] Q)).obj T) (i : ℕ) {z},
        z ∈ ((wittDemazureBaseChangeIso p μ Q S).hom.app T G).N i ↔ ∃ y ∈ G.N i, u y = z := by
  let : Algebra (𝕎 R) (𝕎 T.obj) :=
    WittVector.mapAlgebra p R ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj
  have h : IsScalarTower (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) := isScalarTower_wittVector T
  let u := AlgebraTensorModule.cancelBaseChange (𝕎 R) (𝕎 S.obj) (𝕎 T.obj) (𝕎 T.obj) Q
  refine ⟨u.toAddEquiv, cancelBaseChange_wittVector_tmul T, fun G i {z : 𝕎 T.obj ⊗[𝕎 R] Q} ↦ ?_⟩
  -- By definition the isomorphism is transport of filtrations along `u`.
  have hN : Ideal.Filtration.N (Ideal.DemazureFiltration.toFiltration
      ((wittDemazureBaseChangeIso p μ Q S).hom.app T G)) i =
        (Ideal.Filtration.N (Ideal.DemazureFiltration.toFiltration G) i).map u.toLinearMap :=
    Ideal.DemazureFiltration.congr_N _ u G i
  exact (iff_of_eq (congrArg (z ∈ ·) hN)).trans Submodule.mem_map

end TauCeti.AffineGrassmannian
