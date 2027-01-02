/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WeakEquivalence

/-!
# Homotopy groups as pointed homotopy classes of maps from spheres

For `n ≥ 1` the homotopy group `πₙ(X, x)` of a based space, defined by generalized loops
`(Iⁿ, ∂Iⁿ) → (X, x)`, is in natural bijection with the set `[Sⁿ, X]_*` of morphisms from the pointed
sphere to `X` in the pointed homotopy category
(`TauCeti.PointedHomotopyCat.homotopyGroupEquiv`). So a morphism between path-connected based spaces
is a weak homotopy equivalence exactly when composition with it is a bijection
`[Sⁿ⁺¹, X]_* → [Sⁿ⁺¹, Y]_*` for every `n`
(`TauCeti.PointedHomotopyCat.weakEquivalences_iff_forall_bijective_sphere`).

For the unit sphere, and with the set of pointed homotopy classes written as a quotient of a set of
maps, these bijections are `GenLoop.sphereEquiv` and `HomotopyGroup.sphereEquiv`. Here they are
stated for the pointed sphere `TauCeti.BasedTopologicalSpace.sphere n` in an arbitrary universe and
for morphisms of the pointed homotopy category.

## Main declarations

* `TauCeti.BasedTopologicalSpace.genLoopSphereEquiv`: generalized loops in `X` are the morphisms
  `Sⁿ ⟶ X` of based spaces.
* `TauCeti.PointedHomotopyCat.homotopyGroupEquiv`: the bijection `πₙ(X, x) ≃ [Sⁿ, X]_*`.
* `TauCeti.PointedHomotopyCat.homotopyGroupEquiv_map`: it is natural in `X`.
* `TauCeti.PointedHomotopyCat.weakEquivalences_iff_forall_bijective_sphere`: spheres of positive
  dimension detect weak homotopy equivalences of path-connected based spaces.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Topology.Homotopy

namespace TauCeti

namespace BasedTopologicalSpace

variable {n : ℕ} [NeZero n] {X Y : BasedTopologicalSpace.{u}}

variable (n X) in
/-- For `n ≥ 1`, generalized loops `(Iⁿ, ∂Iⁿ) → (X, x)` are the morphisms `Sⁿ ⟶ X` of based spaces:
a loop `p` corresponds to `GenLoop.toSphere p`. -/
def genLoopSphereEquiv : Ω^ (Fin n) X.carrier X.basepoint ≃ (sphere n ⟶ X) where
  toFun p := ⟨(GenLoop.toSphere p).comp (sphereHomeomorph n).toContinuousMap,
    (congrArg (GenLoop.toSphere p) (sphereHomeomorph_basepoint n)).trans
      (GenLoop.toSphere_sphereNorthPole p)⟩
  invFun f := (GenLoop.sphereEquiv n X.carrier X.basepoint).symm
    ⟨f.toContinuousMap.comp (sphereHomeomorph n).symm.toContinuousMap,
      (congrArg f.toContinuousMap ((sphereHomeomorph n).symm_apply_eq.2
        (sphereHomeomorph_basepoint n).symm)).trans f.map_basepoint⟩
  left_inv p := (Equiv.symm_apply_eq _).2 (Subtype.ext (ContinuousMap.ext fun s ↦ by simp))
  right_inv f := by
    refine Hom.ext (ContinuousMap.ext fun s ↦ ?_)
    simp [← GenLoop.coe_sphereEquiv_apply]

/-- The underlying map of the morphism `Sⁿ ⟶ X` of a generalized loop. -/
@[simp]
theorem genLoopSphereEquiv_toContinuousMap (p : Ω^ (Fin n) X.carrier X.basepoint) :
    (genLoopSphereEquiv n X p).toContinuousMap =
      (GenLoop.toSphere p).comp (sphereHomeomorph n).toContinuousMap :=
  (rfl)

/-- The generalized loop of a based map `f` out of the sphere is `f` after the collapse
`TauCeti.cubeToSphere` of the boundary of the cube. -/
@[simp]
theorem genLoopSphereEquiv_symm_apply (f : sphere n ⟶ X) (z : Fin n → unitInterval) :
    (genLoopSphereEquiv n X).symm f z =
      f.toContinuousMap ((sphereHomeomorph n).symm (cubeToSphere n z)) :=
  GenLoop.sphereEquiv_symm_apply_apply _ z

/-- The constant loop corresponds to the constant based map. -/
@[simp]
theorem genLoopSphereEquiv_const :
    genLoopSphereEquiv n X GenLoop.const = ⟨ContinuousMap.const _ X.basepoint, rfl⟩ :=
  (genLoopSphereEquiv n X).symm.injective <| GenLoop.ext _ _ fun z ↦ by simp

/-- The bijection between generalized loops and based maps out of the sphere is natural. -/
theorem genLoopSphereEquiv_map (f : X ⟶ Y) (p : Ω^ (Fin n) X.carrier X.basepoint) :
    genLoopSphereEquiv n Y (GenLoop.map f.toContinuousMap f.map_basepoint p) =
      genLoopSphereEquiv n X p ≫ f := by
  refine Hom.ext ?_
  rw [genLoopSphereEquiv_toContinuousMap, GenLoop.toSphere_map, comp_eq_hom_comp,
    Hom.toContinuousMap_comp, genLoopSphereEquiv_toContinuousMap, ContinuousMap.comp_assoc]

end BasedTopologicalSpace

namespace PointedHomotopyCat

open BasedTopologicalSpace

variable {n : ℕ} [NeZero n] {X Y : BasedTopologicalSpace.{u}}

/-- The based maps out of the sphere of two generalized loops have the same pointed homotopy class
exactly when the loops are homotopic. -/
theorem quotient_map_genLoopSphereEquiv_eq_iff {p q : Ω^ (Fin n) X.carrier X.basepoint} :
    quotient.map (genLoopSphereEquiv n X p) = quotient.map (genLoopSphereEquiv n X q) ↔
      GenLoop.Homotopic p q := by
  have h : sphereHomeomorph.{u} n ⁻¹' {sphereNorthPole n} = {(sphere n).basepoint} := by
    ext s
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
      ← sphereHomeomorph_basepoint n, (sphereHomeomorph n).injective.eq_iff]
  rw [quotient_map_eq_iff, GenLoop.homotopic_iff_toSphere, genLoopSphereEquiv_toContinuousMap,
    genLoopSphereEquiv_toContinuousMap, ← h, ContinuousMap.homotopicRel_comp_homeomorph_iff]

variable (n X) in
/-- **Homotopy groups are pointed homotopy classes of maps from spheres**: for `n ≥ 1`, the
bijection `πₙ(X, x) ≃ [Sⁿ, X]_*` sending the class of a generalized loop to the class of the
corresponding based map `Sⁿ ⟶ X`. -/
def homotopyGroupEquiv :
    HomotopyGroup (Fin n) X.carrier X.basepoint ≃ (quotient.obj (sphere n) ⟶ quotient.obj X) :=
  Quot.congr (genLoopSphereEquiv n X) fun _ _ ↦
    quotient_map_genLoopSphereEquiv_eq_iff.symm.trans <|
      (quotient_map_eq_iff _ _).trans <|
        homotopicRel_iff.symm.trans (HomRel.compClosure_iff_self homotopicRel _ _).symm

/-- The class of a generalized loop goes to the class of its based map out of the sphere. -/
@[simp]
theorem homotopyGroupEquiv_mk (p : Ω^ (Fin n) X.carrier X.basepoint) :
    homotopyGroupEquiv n X ⟦p⟧ = quotient.map (genLoopSphereEquiv n X p) :=
  (rfl)

/-- The neutral element of `πₙ(X, x)` goes to the class of the constant based map. -/
@[simp]
theorem homotopyGroupEquiv_one :
    homotopyGroupEquiv n X 1 = quotient.map ⟨ContinuousMap.const _ X.basepoint, rfl⟩ := by
  rw [_root_.HomotopyGroup.one_def, homotopyGroupEquiv_mk, genLoopSphereEquiv_const]

/-- The class of a based map out of the sphere comes from the class of its generalized loop. -/
@[simp]
theorem homotopyGroupEquiv_symm_quotient_map (f : sphere n ⟶ X) :
    (homotopyGroupEquiv n X).symm (quotient.map f) = ⟦(genLoopSphereEquiv n X).symm f⟧ :=
  (Equiv.symm_apply_eq _).2 <| by rw [homotopyGroupEquiv_mk, Equiv.apply_symm_apply]

/-- The bijection `πₙ(X, x) ≃ [Sⁿ, X]_*` is natural: the map induced by `f : X ⟶ Y` on homotopy
groups corresponds to composition with the class of `f`. -/
theorem homotopyGroupEquiv_map (f : X ⟶ Y) (a : HomotopyGroup (Fin n) X.carrier X.basepoint) :
    homotopyGroupEquiv n Y (HomotopyGroup.map f.toContinuousMap f.map_basepoint a) =
      homotopyGroupEquiv n X a ≫ quotient.map f := by
  induction a using Quotient.inductionOn with | h p =>
  rw [HomotopyGroup.map_mk, homotopyGroupEquiv_mk, homotopyGroupEquiv_mk, genLoopSphereEquiv_map,
    Functor.map_comp]

/-- A based map induces a bijection `πₙ(X, x) → πₙ(Y, y)`, for `n ≥ 1`, exactly when composition
with its class is a bijection `[Sⁿ, X]_* → [Sⁿ, Y]_*`. -/
theorem bijective_homotopyGroup_map_iff (f : X ⟶ Y) :
    Function.Bijective
        (HomotopyGroup.map (N := Fin n) f.toContinuousMap f.map_basepoint) ↔
      Function.Bijective fun g : quotient.obj (sphere n) ⟶ quotient.obj X ↦ g ≫ quotient.map f := by
  rw [← (homotopyGroupEquiv n Y).bijective.of_comp_iff',
    ← Function.Bijective.of_comp_iff _ (homotopyGroupEquiv n X).bijective]
  exact iff_of_eq (congrArg _ (funext (homotopyGroupEquiv_map f)))

/-- **Spheres detect weak homotopy equivalences.** A morphism of the pointed homotopy category
between path-connected based spaces is a weak homotopy equivalence exactly when composition with it
is a bijection on the pointed homotopy classes of maps from every sphere of positive dimension. -/
theorem weakEquivalences_iff_forall_bijective_sphere {X Y : PointedHomotopyCat.{u}}
    [PathConnectedSpace X.as.carrier] [PathConnectedSpace Y.as.carrier] (φ : X ⟶ Y) :
    weakEquivalences φ ↔
      ∀ n, Function.Bijective fun g : quotient.obj (sphere (n + 1)) ⟶ X ↦ g ≫ φ := by
  refine ⟨fun h n ↦ bijective_comp_of_weakEquivalences (isPointedCW_sphere (n + 1)) h,
    fun h ↦ ?_⟩
  -- `X` is `quotient.obj X.as` by definition, and likewise for `Y`.
  obtain ⟨f, rfl⟩ := quotient.map_surjective (X := X.as) (Y := Y.as) φ
  exact weakEquivalences_quotient_map_iff.2 <|
    f.toContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ f.map_basepoint fun n ↦
      (bijective_homotopyGroup_map_iff f).2 (h n)

end PointedHomotopyCat

end TauCeti
