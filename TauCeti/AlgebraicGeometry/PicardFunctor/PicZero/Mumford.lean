/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme

/-!
# The Mumford map into `Pic⁰`

Let `G` be a monoid scheme over `S` and `L` a line bundle on `G`. The Mumford family
`TauCeti.GroupScheme.mumfordPicardMap L` sends a point `a : T ⟶ G` to the rigidified class
`φ_L(a)` of `t_a^*L_T ⊗ L_T⁻¹`, corrected by classes from `T`, on `G_T = T ×_S G`. This file shows
that when the cube class of `L` is trivial, every `φ_L(a)` lies in the translation-invariant
subfunctor `Pic⁰` of the rigidified Picard functor
(`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`). So `φ_L` is a homomorphism from the points
of `G` to `Pic⁰`, natural in the test scheme; on a group scheme its kernel is `K(L)`. For an
abelian scheme `A`, the dual abelian scheme `A^∨` (not constructed here) represents `Pic⁰`, and
through it this is the Mumford homomorphism `φ_L : A ⟶ A^∨` on points.

Membership in `Pic⁰` only asks for conditions on the geometric fibres of `T`. The class `φ_L(a)`
satisfies the stronger condition over the whole of `T`: its Mumford class on `G_T ×_T G_T` is
trivial
(`TauCeti.GroupScheme.mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one`).
Restricted to a point `x` of `G_T`, `φ_L(a)` is the pairing `⟨a, x⟩` of `L`, so its Mumford class
at two points `x`, `y` is `⟨a, x y⟩ ⟨a, x⟩⁻¹ ⟨a, y⟩⁻¹`. A trivial cube class makes the pairing
multiplicative in its second argument (`LineBundleClass.pairing_mul_right_of_cubeClass_eq_one`).

On an abelian scheme the cube class of every line bundle is trivial by the theorem of the cube
(`LineBundleClass.cubeClass_eq_one` over a locally Noetherian base); the results below are stated
for an arbitrary monoid scheme under this hypothesis, as for
`TauCeti.GroupScheme.mumfordPicardHom`.

## Main results

* `TauCeti.GroupScheme.mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup`: `φ_L(a)` lies in
  `Pic⁰(T)`.
* `TauCeti.GroupScheme.mumfordPicardZeroMap`: the Mumford family as a natural transformation from
  the points of `G` to `Pic⁰`, lifting `mumfordPicardMap L` through the inclusion of `Pic⁰`.
* `TauCeti.GroupScheme.mumfordPicardZeroHom`: on `T`-points, the homomorphism `φ_L` to `Pic⁰(T)`,
  natural in `T` (`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom`).
* `TauCeti.GroupScheme.ker_mumfordPicardZeroHom`: on a group scheme its kernel is the kernel
  `K(L)` of the pairing of `L`; pointwise this is
  `TauCeti.GroupScheme.mumfordPicardZeroHom_eq_one_iff`.
* `TauCeti.GroupScheme.isLocallySurjective_mumfordPicardZeroMap_iff`: local surjectivity of `φ_L`
  in terms of the homomorphisms on `T`-points.

## References

* D. Mumford, *Abelian Varieties*, §8: by the theorem of the square, `t_x^*L ⊗ L⁻¹` lies in
  `Pic⁰`, so `φ_L` maps `A` to `A^∨`.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* B. Conrad, *Polarizations*, Example 2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- **The Mumford family lands in `Pic⁰`.** If the cube class of `L` is trivial, then `φ_L(a)` is
a section of `Pic⁰` for every point `a : T ⟶ G`. -/
theorem mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) ∈
      rigidifiedPicardZeroSubgroup G T :=
  mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G
    (mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc a)

/-- **The Mumford map to `Pic⁰`.** For a line bundle `L` with trivial cube class, the Mumford
family as a natural transformation from the points of `G` to the translation-invariant rigidified
Picard functor. For an abelian scheme this is `φ_L : A ⟶ A^∨` on points. -/
def mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat :=
  uliftYonedaEquiv.symm <| rigidifiedPicardZeroFunctor.mk G
    (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L)) <|
      mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G <| by
        have h := mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc (𝟙 G)
        rwa [← uliftYonedaEquiv_apply, uliftYonedaEquiv_mumfordPicardMap] at h

/-- The Mumford map to `Pic⁰` followed by the inclusion of `Pic⁰` is the Mumford family. -/
@[reassoc (attr := simp)]
theorem mumfordPicardZeroMap_comp_ι {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    mumfordPicardZeroMap hc ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G)
      (forget CommGrpCat) = mumfordPicardMap L := by
  apply uliftYonedaEquiv.injective
  rw [uliftYonedaEquiv_comp, mumfordPicardZeroMap, Equiv.apply_symm_apply,
    uliftYonedaEquiv_mumfordPicardMap]
  exact rigidifiedPicardZeroFunctorι_app_mk G _ _

/-- The Mumford map to `Pic⁰` at a point `a`, included into the rigidified Picard functor, is
`φ_L(a)`. -/
theorem rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctorι G).app (op T) ((mumfordPicardZeroMap hc).app (op T) ⟨a⟩) =
      (mumfordPicardMap L).app (op T) ⟨a⟩ :=
  types_congr_hom (NatTrans.congr_app (mumfordPicardZeroMap_comp_ι hc) (op T)) ⟨a⟩

/-- The Mumford map to `Pic⁰` sends the unit point to the trivial class. -/
-- Rewrite before simp unfolds the values of the functors in the type of the evaluation.
@[simp↓]
theorem mumfordPicardZeroMap_app_one {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} :
    (mumfordPicardZeroMap hc).app (op T) ⟨(1 : T ⟶ G)⟩ =
      (1 : (rigidifiedPicardZeroFunctor G).obj (op T)) :=
  rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_one]
    -- The value of the rigidified Picard functor unfolds to the group of rigidified classes, whose
    -- unit is the one of the lemma.
    exact mumfordPicardMap_app_one L T

/-- The Mumford map to `Pic⁰` is multiplicative on points. -/
-- Rewrite before simp unfolds the values of the functors in the type of the evaluation.
@[simp↓]
theorem mumfordPicardZeroMap_app_mul {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a b : T ⟶ G) :
    (mumfordPicardZeroMap hc).app (op T) ⟨a * b⟩ =
      ((mumfordPicardZeroMap hc).app (op T) ⟨a⟩ : (rigidifiedPicardZeroFunctor G).obj (op T)) *
        (mumfordPicardZeroMap hc).app (op T) ⟨b⟩ :=
  rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_mul,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
    exact mumfordPicardMap_app_mul_of_cubeClass_eq_one hc a b

/-- **The Mumford homomorphism to `Pic⁰`.** For a line bundle `L` with trivial cube class, the
Mumford map to `Pic⁰` on `T`-points as a monoid homomorphism. -/
def mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (T ⟶ G) →* (rigidifiedPicardZeroFunctor G).obj (op T) where
  toFun a := (mumfordPicardZeroMap hc).app (op T) ⟨a⟩
  map_one' := mumfordPicardZeroMap_app_one hc
  map_mul' := mumfordPicardZeroMap_app_mul hc

/-- The Mumford homomorphism to `Pic⁰` evaluates the Mumford map to `Pic⁰`. -/
@[simp]
theorem mumfordPicardZeroHom_apply {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroHom hc T a = (mumfordPicardZeroMap hc).app (op T) ⟨a⟩ :=
  (rfl)

/-- The Mumford homomorphism to `Pic⁰` is natural in the test scheme: pulling `φ_L(a)` back
along `g : T' ⟶ T` gives `φ_L(g ≫ a)`. -/
theorem rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T T' : Over S} (g : T' ⟶ T)
    (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctor G).map g.op (mumfordPicardZeroHom hc T a) =
      mumfordPicardZeroHom hc T' (g ≫ a) := by
  simp only [mumfordPicardZeroHom_apply]
  simpa using (NatTrans.naturality_apply (mumfordPicardZeroMap hc) g.op ⟨a⟩).symm

/-- **The kernel of `φ_L : G ⟶ Pic⁰` is `K(L)`.** On a group scheme, for a line bundle `L` with
trivial cube class, the kernel of the Mumford homomorphism to `Pic⁰(T)` is the kernel of the
pairing of `L` on `T`-points. -/
theorem ker_mumfordPicardZeroHom {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (mumfordPicardZeroHom hc T).ker = LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  ext a
  rw [MonoidHom.mem_ker, ← mumfordPicardMap_app_eq_one_iff L a,
    ← (rigidifiedPicardZeroFunctorι_app_injective G (op T)).eq_iff, map_one,
    mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]

/-- On a group scheme, `φ_L(a)` is trivial in `Pic⁰(T)` exactly when the point `a` lies in the
kernel `K(L)` of the pairing of `L`. -/
theorem mumfordPicardZeroHom_eq_one_iff {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroHom hc T a = 1 ↔
      a ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  rw [← ker_mumfordPicardZeroHom hc, MonoidHom.mem_ker]

/-- **Local surjectivity of `φ_L` on points.** For a Grothendieck topology on the schemes over `S`,
the Mumford map to `Pic⁰` is locally surjective exactly when every section of `Pic⁰` over a test
scheme `T` becomes, on the members of a covering sieve of `T`, a value of the Mumford
homomorphism. -/
theorem isLocallySurjective_mumfordPicardZeroMap_iff (J : GrothendieckTopology (Over S))
    {L : InvertibleSheaf G.left} (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    Presheaf.IsLocallySurjective J (mumfordPicardZeroMap hc) ↔
      ∀ ⦃T : Over S⦄ (s : (rigidifiedPicardZeroFunctor G).obj (op T)),
        ∃ R ∈ J T, ∀ ⦃U : Over S⦄ (g : U ⟶ T), R g →
          ∃ a : U ⟶ G, mumfordPicardZeroHom hc U a =
            (rigidifiedPicardZeroFunctor G).map g.op s := by
  -- the image sieve of `s` consists of the `g` along which `s` becomes a value of the Mumford
  -- homomorphism
  have hs {T U : Over S} (s : (rigidifiedPicardZeroFunctor G).obj (op T)) (g : U ⟶ T) :
      Presheaf.imageSieve (mumfordPicardZeroMap hc) s g ↔
        ∃ a : U ⟶ G, mumfordPicardZeroHom hc U a = (rigidifiedPicardZeroFunctor G).map g.op s := by
    simp only [Presheaf.imageSieve_apply, mumfordPicardZeroHom_apply, Functor.comp_map,
      ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    -- the points of `uliftYoneda.obj G` are by definition the lifts `⟨a⟩` of points `a` of `G`
    exact ULift.exists
  refine ⟨fun h T s ↦ ⟨_, h.imageSieve_mem s, fun U g ↦ (hs s g).mp⟩, fun h ↦ ⟨fun {T} s ↦ ?_⟩⟩
  obtain ⟨R, hR, hRs⟩ := h s
  exact J.superset_covering (fun U g hg ↦ (hs s g).mpr (hRs g hg)) hR

end

end TauCeti.GroupScheme
