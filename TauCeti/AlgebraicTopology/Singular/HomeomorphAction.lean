/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.Algebra.ConstMulAction.HomeomorphHom
public import TauCeti.AlgebraicTopology.Singular.Coefficients.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The action of homeomorphisms on singular homology

A homeomorphism `φ` of a topological space `X` induces an automorphism `φ_*` of each singular
homology group `Hₘ(X; R)`, by functoriality of singular homology. Since `(φ ∘ ψ)_* = φ_* ∘ ψ_*`,
this is a group homomorphism from the homeomorphism group to the group of `k`-linear automorphisms
of `Hₘ(X; R)` (`Homeomorph.singularHomologyAction`), for coefficients `R` in a module category over
a ring `k`; with `R = ℤ` it is the action of `X ≃ₜ X` on integral homology.

Homotopic maps induce the same map on singular homology, so homotopic homeomorphisms act in the
same way (`Homeomorph.singularHomologyAction_eq_of_homotopic`): the action of `φ` depends only on
the homotopy class of `φ`. In particular a homeomorphism homotopic to the identity acts trivially
(`Homeomorph.singularHomologyAction_eq_one_of_homotopic`).

The factor swap `(x, y) ↦ (y, x)` of `X × X` (`Homeomorph.prodComm`) does not act trivially on
`Hₘ(X × X; R)` in a positive degree `m` in which `Hₘ(X; R)` is nontrivial
(`Homeomorph.singularHomologyAction_prodComm_ne_one`). For a base point `x₀`, the swap exchanges the
images `A = i₁_* a` and `B = i₂_* a` of a nonzero class `a` under the inclusions
`i₁ = (·, x₀)` and `i₂ = (x₀, ·)` of the two factors, and these images differ: the first projection
sends `A` to `a`, while it sends `B` to zero, since `pr₁ ∘ i₂` is constant and factors through a
point, whose homology vanishes in positive degrees. For `X = S²` and `m = 2`, `A` and `B` are the
classes of the two rulings of `S² × S²`, which the swap exchanges.

Whether two homeomorphisms act in the same way depends on the coefficients only up to
isomorphism (`Homeomorph.singularHomologyAction_eq_iff_of_iso`). Across a change of rings it is
also invariant when nothing is lost: for a flat `R`-algebra `S` with `R → S` injective, two
homeomorphisms act in the same way on `Hₘ(X; S)` exactly when they do on `Hₘ(X; R)`, provided
`Hₘ(X; R)` is flat (`Homeomorph.singularHomologyAction_eq_iff_of_flat`). So a homeomorphism acts
trivially on integral homology without torsion exactly when it acts trivially on real homology.

## Main definitions

* `Homeomorph.singularHomologyAction R m`: the action `φ ↦ φ_*` of `X ≃ₜ X` on `Hₘ(X; R)`.

## Main results

* `Homeomorph.singularHomologyAction_apply`: the action of `φ` is the map induced by `φ`.
* `Homeomorph.singularHomologyAction_smul_map`: a group element acts on the image of a class under
  `f` by the image under `g • f`.
* `Homeomorph.singularHomologyAction_eq_of_homotopic`: homotopic homeomorphisms act in the same
  way.
* `Homeomorph.singularHomologyAction_eq_one_of_homotopic`: homeomorphisms homotopic to the identity
  act trivially.
* `Homeomorph.singularHomologyAction_prodComm_ne_one`: the factor swap of `X × X` acts nontrivially
  in every positive degree in which `X` has nontrivial homology.
* `Homeomorph.singularHomologyAction_eq_iff_of_iso`: the comparison of two actions is invariant
  under an isomorphism of coefficients.
* `Homeomorph.singularHomologyAction_eq_iff_of_flat`: it is invariant under a flat change of rings
  with `R → S` injective when the homology is flat.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.1 (functoriality
  and homotopy invariance of singular homology).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u

namespace Homeomorph

variable {X : Type u} [TopologicalSpace X] {k : Type u} [Ring k] (R : ModuleCat.{u} k) (m : ℕ)

/-- **The action of homeomorphisms on singular homology.** A homeomorphism `φ` of `X` acts on
`Hₘ(X; R)` by the induced map `φ_*`; this is a group homomorphism from `X ≃ₜ X` to the
`k`-linear automorphisms of `Hₘ(X; R)`. -/
def singularHomologyAction :
    (X ≃ₜ X) →* (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj (TopCat.of X) ≃ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj (TopCat.of X)) where
  toFun φ := (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) φ)).toLinearEquiv
  map_one' := by
    ext x
    -- The identity homeomorphism is the identity morphism of `TopCat.of X`.
    have h : TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) 1 =
        Iso.refl (TopCat.of X) := by ext; rfl
    simp [h]
  map_mul' φ ψ := by
    ext x
    -- `φ * ψ` is `ψ` followed by `φ`, the composite `ψ ≫ φ` in `TopCat`.
    have h : TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) (φ * ψ) =
        TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) ψ ≪≫
          TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of X) φ := by
      ext; rfl
    simp [h]

/-- The action of `φ` on `Hₘ(X; R)` is the map induced by `φ` as a morphism of `TopCat`. -/
@[simp]
theorem singularHomologyAction_apply (φ : X ≃ₜ X)
    (x : ((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj (TopCat.of X)) :
    singularHomologyAction R m φ x =
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map
        (TopCat.ofHom φ.toContinuousMap)).hom x :=
  (rfl)

/-- The action of the homeomorphism `MulAction.toHomeomorphHom G X g` on the image of a class
under `f : A → X` is the image of the class under `g • f`. -/
theorem singularHomologyAction_smul_map {G : Type*} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {A : Type u} [TopologicalSpace A] (g : G) (f : C(A, X))
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj (TopCat.of A)) :
    singularHomologyAction R m (MulAction.toHomeomorphHom G X g)
        ((((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map (TopCat.ofHom f)).hom a) =
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map
        (TopCat.ofHom (g • f : C(A, X)))).hom a := by
  have h : (MulAction.toHomeomorphHom G X g).toContinuousMap.comp f = g • f :=
    ContinuousMap.ext fun x ↦ MulAction.toHomeomorphHom_apply g (f x)
  rw [singularHomologyAction_apply, ← h, TopCat.ofHom_comp, Functor.map_comp,
    ModuleCat.comp_apply]

variable {R m} in
/-- **Homotopic homeomorphisms act in the same way on singular homology.** -/
theorem singularHomologyAction_eq_of_homotopic {φ ψ : X ≃ₜ X}
    (h : φ.toContinuousMap.Homotopic ψ.toContinuousMap) :
    singularHomologyAction R m φ = singularHomologyAction R m ψ := by
  ext x
  have hmap := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom φ.toContinuousMap) (g := TopCat.ofHom ψ.toContinuousMap) h.some R m
  rw [singularHomologyAction_apply, singularHomologyAction_apply]
  -- The map induced on singular homology is the homology map of the induced chain map.
  change (HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (TopCat.ofHom φ.toContinuousMap))
      m).hom x = (HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (TopCat.ofHom ψ.toContinuousMap))
      m).hom x
  rw [hmap]

variable {R m} in
/-- **Homeomorphisms homotopic to the identity act trivially on singular homology.** -/
theorem singularHomologyAction_eq_one_of_homotopic {φ : X ≃ₜ X}
    (h : (ContinuousMap.id X).Homotopic φ.toContinuousMap) : singularHomologyAction R m φ = 1 :=
  -- The identity homeomorphism has the identity of `X` as its underlying continuous map.
  ((singularHomologyAction_eq_of_homotopic (φ := 1) h).symm.trans (map_one _))

/-- **The factor swap acts nontrivially on homology.** If `Hₘ(X; R)` is nontrivial in a positive
degree `m`, the swap `(x, y) ↦ (y, x)` of `X × X` does not act trivially on `Hₘ(X × X; R)`: it
exchanges the images of a nonzero class under the inclusions of the two factors through a base
point, which the first projection separates. -/
theorem singularHomologyAction_prodComm_ne_one [Nonempty X] (hm : m ≠ 0)
    [Nontrivial (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj (TopCat.of X))] :
    singularHomologyAction R m (Homeomorph.prodComm X X) ≠ 1 := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let F := (singularHomologyFunctor (ModuleCat.{u} k) m).obj R
  obtain ⟨a, ha⟩ := exists_ne (0 : F.obj (TopCat.of X))
  -- The inclusions of the two factors through `x₀` and the first projection.
  let i₁ : C(X, X × X) := ⟨fun x ↦ (x, x₀), by fun_prop⟩
  let i₂ : C(X, X × X) := ⟨fun x ↦ (x₀, x), by fun_prop⟩
  let p₁ : C(X × X, X) := ContinuousMap.fst
  have hswap : TopCat.ofHom i₁ ≫ TopCat.ofHom (Homeomorph.prodComm X X).toContinuousMap =
      TopCat.ofHom i₂ := rfl
  have hp₁ : TopCat.ofHom i₁ ≫ TopCat.ofHom p₁ = 𝟙 (TopCat.of X) := rfl
  have hp₂ : TopCat.ofHom i₂ ≫ TopCat.ofHom p₁ = TopCat.ofHom (ContinuousMap.const X x₀) := rfl
  -- The swap fixes `A = i₁_* a`, so `i₁_* a = i₂_* a`.
  have hAB : (F.map (TopCat.ofHom i₁)).hom a = (F.map (TopCat.ofHom i₂)).hom a := by
    have := congrArg (fun e ↦ e ((F.map (TopCat.ofHom i₁)).hom a)) h
    simp only [singularHomologyAction_apply, FunLike.coe_one_eq_id, id_eq] at this
    rw [← this, ← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, hswap]
  -- Applying the first projection gives `a = 0`.
  apply ha
  have := congrArg (F.map (TopCat.ofHom p₁)).hom hAB
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, hp₁, hp₂, CategoryTheory.Functor.map_id,
    TauCeti.singularHomologyFunctor_map_const_eq_zero R x₀ hm] at this
  simpa using this

variable {R m} in
/-- Two homeomorphisms act in the same way on `Hₘ(X; R)` exactly when they induce the same map on
`Hₘ(X; R)`. -/
theorem singularHomologyAction_eq_singularHomologyAction_iff (φ ψ : X ≃ₜ X) :
    singularHomologyAction R m φ = singularHomologyAction R m ψ ↔
      ((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map (TopCat.ofHom φ.toContinuousMap) =
        ((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map
          (TopCat.ofHom ψ.toContinuousMap) :=
  ⟨fun h ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by simpa using congr($h x)),
    fun h ↦ LinearEquiv.ext fun x ↦ by simp [h]⟩

variable {R m} in
/-- **The action depends on the coefficients only up to isomorphism.** For isomorphic coefficient
modules `R ≅ R'`, two homeomorphisms act in the same way on `Hₘ(X; R)` exactly when they act in the
same way on `Hₘ(X; R')`. -/
theorem singularHomologyAction_eq_iff_of_iso {R' : ModuleCat.{u} k} (e : R ≅ R') (φ ψ : X ≃ₜ X) :
    singularHomologyAction R m φ = singularHomologyAction R m ψ ↔
      singularHomologyAction R' m φ = singularHomologyAction R' m ψ := by
  -- The maps induced on `Hₘ(-; R')` are those on `Hₘ(-; R)` conjugated by the isomorphism
  -- `Hₘ(-; R) ≅ Hₘ(-; R')` induced by `e`.
  rw [singularHomologyAction_eq_singularHomologyAction_iff,
    singularHomologyAction_eq_singularHomologyAction_iff,
    ← NatIso.naturality_1 ((singularHomologyFunctor (ModuleCat.{u} k) m).mapIso e),
    ← NatIso.naturality_1 ((singularHomologyFunctor (ModuleCat.{u} k) m).mapIso e), cancel_epi,
    cancel_mono]

end Homeomorph

namespace Homeomorph

variable {X : Type u} [TopologicalSpace X] {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Flat R S] [FaithfulSMul R S] (m : ℕ)

/-- **Flat homology sees the action after a flat change of rings with `R → S` injective.** Let `S`
be a flat `R`-algebra with `R → S` injective, such as `ℝ` over `ℤ`, and suppose `Hₘ(X; R)` is a
flat `R`-module, for instance a free one. Then two homeomorphisms act in the same way on `Hₘ(X; S)`
exactly when they act in the same way on `Hₘ(X; R)`. -/
theorem singularHomologyAction_eq_iff_of_flat
    [Module.Flat R
      (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (TopCat.of X))]
    (φ ψ : X ≃ₜ X) :
    singularHomologyAction (ModuleCat.of S S) m φ = singularHomologyAction (ModuleCat.of S S) m ψ ↔
      singularHomologyAction (ModuleCat.of R R) m φ =
        singularHomologyAction (ModuleCat.of R R) m ψ := by
  rw [singularHomologyAction_eq_singularHomologyAction_iff,
    singularHomologyAction_eq_singularHomologyAction_iff]
  exact TopCat.singularHomologyMap_eq_iff_of_flat _ _ m

end Homeomorph
