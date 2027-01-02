/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Mumford
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective

/-!
# Surjectivity of the Mumford map on geometric points of `Pic⁰`

Let `G` be a group scheme over `S` and `L` a line bundle on `G`. By Mumford's theorem, on a proper
geometrically integral group scheme over an algebraically closed field `Ω` every line bundle
invariant under translation is of the form `t_a^* c ⊗ c⁻¹` for a given ample `c` and some rational
point `a` (`TauCeti.GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass`). Here this is read on
the functor `Pic⁰`: the points of `Pic⁰` over `x : Spec Ω ⟶ S` are the rigidified line bundles with
trivial Mumford class on the fibre of `G` over `x`, and the rational points of the fibre are the
points of `G` over `x`. So every point of `Pic⁰` over `x` is a value of the Mumford family of `L` as
soon as `L` is ample on that fibre. When `L` has trivial cube class, the Mumford family is a
homomorphism `φ_L : G ⟶ Pic⁰`, which is therefore surjective on points over `x`. The base `S` is
arbitrary.

## Main results

* `TauCeti.GroupScheme.exists_mumfordPicardMap_app_eq_of_isAmple`: the points of `Pic⁰` over a
  geometric point are values of the Mumford family of an ample `L`.
* `TauCeti.GroupScheme.mumfordPicardZeroHom_surjective_of_isAmple`: `φ_L` is surjective on
  geometric points for ample `L` with trivial cube class.

## References

* D. Mumford, *Abelian Varieties*, §8, Theorem 1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}

open scoped CategoryTheory.Obj in
/-- **Sections of `Pic⁰` at geometric points are classes `t_a^* L ⊗ L⁻¹`** (Mumford, §8, Theorem 1).
Let `L` be a line bundle on `G`, and `x : Spec Ω ⟶ S` a point with values in an algebraically closed
field such that the fibre of `G` over `x` is proper and geometrically integral and `L` is ample on
it. Then every section of `Pic⁰` over `x` is the value of the Mumford family of `L` at a point of
`G` over `x`. -/
theorem exists_mumfordPicardMap_app_eq_of_isAmple {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ S) [IsProper (pullback.fst x G.hom)]
    [GeometricallyIntegral (pullback.fst x G.hom)]
    (hL : (LineBundleClass.pullback (pullback.snd x G.hom) (LineBundleClass.mk L)).IsAmple)
    (ξ : (rigidifiedPicardZeroFunctor G).obj (op (Over.mk x))) :
    ∃ a : Over.mk x ⟶ G, (mumfordPicardMap L).app (op (Over.mk x)) ⟨a⟩ =
      (rigidifiedPicardZeroFunctorι G).app (op (Over.mk x)) ξ := by
  let c := LineBundleClass.mk L
  let G' := (Over.pullback x).obj G
  let σ := pullbackSymmetry x G.hom
  have hσ : σ.inv ≫ pullback.fst x G.hom = G'.hom := pullbackSymmetry_inv_comp_fst _ _
  have : IsProper G'.hom := hσ ▸ inferInstance
  have : GeometricallyIntegral G'.hom :=
    hσ ▸ (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral σ.inv _).mpr ‹_›
  have hL' : (LineBundleClass.pullback (pullback.fst G.hom x) c).IsAmple := by
    rw [← pullbackSymmetry_inv_comp_snd, ← LineBundleClass.pullback_comp]
    exact (LineBundleClass.isAmple_pullback_iff_of_isIso σ.inv _).mpr hL
  -- the class of `ξ` on the fibre `G'` has trivial Mumford class
  let d := RigidifiedLineBundleClass.toLineBundleClass
    ((rigidifiedPicardZeroFunctorι G).app (op (Over.mk x)) ξ)
  have hd : LineBundleClass.pullback σ.hom (LineBundleClass.pullback σ.inv d) = d := by
    rw [LineBundleClass.pullback_comp, Iso.hom_inv_id, LineBundleClass.pullback_id]
  have hd' : LineBundleClass.pullback σ.inv d ∈ (mumfordClass G').ker := by
    rw [MonoidHom.mem_ker, ← mumfordClass_pullback_pullbackSymmetry_hom_eq_one_iff, hd]
    exact (mem_rigidifiedPicardZeroSubgroup_mk_iff G x _).mp
      (rigidifiedPicardZeroFunctorι_app_mem G ξ)
  let c' : LineBundleClass G'.left := LineBundleClass.pullback (pullback.fst G.hom x) c
  have : Finite (LineBundleClass.pairingKernel c' (𝟙_ (Over (Spec (.of Ω))))) :=
    finite_pairingKernel_of_isRelativelyAmple G' (hL'.isRelativelyAmple G'.hom) (𝟙 _)
  obtain ⟨b, hb⟩ := exists_pairing_eq_of_mem_ker_mumfordClass c' hd'
  -- the rational point `b` of `G'` is a point `a` of `G` over `x`
  let E (X : Over (Spec (.of Ω))) := (Over.mapPullbackAdj x).homEquiv X G
  let e : Over.mk x ⟶ (Over.map x).obj (𝟙_ (Over (Spec (.of Ω)))) := Over.homMk (𝟙 _)
  refine ⟨e ≫ (E _).symm b, ?_⟩
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk x))
  rw [toLineBundleClass_mumfordPicardMap_app_eq_pairing]
  let j : Over.mk x ⊗ G ⟶ (Over.map x).obj G' := Over.homMk σ.hom
  have hfst : j ≫ (E _).symm (toUnit G' ≫ b) = fst (Over.mk x) G ≫ e ≫ (E _).symm b := by
    rw [Adjunction.homEquiv_naturality_left_symm, ← Category.assoc, ← Category.assoc]
    congr 1
    ext
    simp [j, e, σ, G']
  have hsnd : j ≫ (E _).symm (𝟙 G') = snd (Over.mk x) G := by
    ext
    simp [j, E, σ, G']
  rw [← hfst, ← hsnd, ← LineBundleClass.pullback_pairing, ← LineBundleClass.pairing_pullback_fst,
    hb]
  -- the underlying morphism of `j` is `σ.hom`
  exact hd

/-- **`φ_L` is surjective on geometric points for ample `L`.** Let `x : Spec Ω ⟶ S` be a point with
values in an algebraically closed field such that the fibre of `G` over `x` is proper and
geometrically integral and `L` is ample on it. Then every section of `Pic⁰` over `x` is `φ_L(a)` for
a point `a` of `G` over `x`. -/
theorem mumfordPicardZeroHom_surjective_of_isAmple
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) [IsProper (pullback.fst x G.hom)]
    [GeometricallyIntegral (pullback.fst x G.hom)]
    (hL : (LineBundleClass.pullback (pullback.snd x G.hom) (LineBundleClass.mk L)).IsAmple) :
    Function.Surjective (mumfordPicardZeroHom hc (Over.mk x)) := fun ξ ↦ by
  obtain ⟨a, ha⟩ := exists_mumfordPicardMap_app_eq_of_isAmple x hL ξ
  refine ⟨a, rigidifiedPicardZeroFunctorι_app_injective G _ ?_⟩
  rw [mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, ha]

end TauCeti.GroupScheme
