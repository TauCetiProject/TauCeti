/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cup.ConstantMap
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated

/-!
# From equivariant to ordinary cohomology

Let a topological group `G` act continuously on a space `X`. The Borel construction `EG ×_G X` is a
bundle over `BG` with fibre `X`, and restriction to a fibre is a homomorphism of `k`-algebras

`H_G^*(X; k) → H^*(X; k)`

from equivariant to ordinary cohomology, which forgets the action of `G`. Since `EG` is path
connected, the inclusions `v ↦ [p, v]` of the fibres at the points `p` of `EG` are all homotopic, so
the homomorphism does not depend on a choice of base point.

The homomorphism is natural for equivariant maps, and it sends the classes of `BG` to constants.
Its surjectivity, which says that every class of `X` is the restriction of a class of `EG ×_G X`, is
the condition of **equivariant formality**. It does not always hold: when the circle acts on itself
by translations, the equivariant cohomology is that of a point, and the class of degree one of the
circle is not in the image.

## Main definitions

* `TauCeti.EquivariantCohomology.forget`: the homomorphism `H_G^*(X; k) → H^*(X; k)`.

## Main results

All are in the namespace `TauCeti.EquivariantCohomology`.

* `forget_apply`, `forget_eq`: the homomorphism is the pullback along every fibre inclusion.
* `forget_map`: naturality for equivariant maps.
* `forget_algebraMap`: the image of a class of `BG` is the value of its component of degree zero.
* `surjective_forget_iff`: surjectivity can be tested one degree at a time, on any fibre.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle CategoryTheory DirectSum MonoidalCategory TauCeti.AssociatedBundle

universe u

namespace TauCeti.EquivariantCohomology

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (k : Type u) [CommRing k]

/-- **The forgetful homomorphism** `H_G^*(X; k) → H^*(X; k)` from equivariant to ordinary
cohomology: the pullback along the inclusion `v ↦ [p, v]` of a fibre of `EG ×_G X → BG`. It does not
depend on the point `p` of `EG` (`TauCeti.EquivariantCohomology.forget_eq`). -/
def forget : EquivariantCohomology G X k →ₐ[k]
    ⨁ n, ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n :
      Type u) :=
  (TopCat.singularCohomologyAlgHom (TopCat.ofHom (fiberInclusion G X
    (Classical.arbitrary (TotalSpace G (MilnorBundleFiber G)))))).comp (equivBorel G X k).toAlgHom

variable {G X k}

/-- The component of degree `n` of the ordinary cohomology class of `y` is the restriction of the
component of degree `n` of `y` to the fibre `v ↦ [p, v]` of `EG ×_G X → BG`, for every point `p` of
`EG`. -/
theorem forget_apply (p : TotalSpace G (MilnorBundleFiber G)) (y : EquivariantCohomology G X k)
    (n : ℕ) :
    forget G X k y n =
      TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G X p)) n
        (equivBorel G X k y n) := by
  rw [← singularCohomologyMap_fiberInclusion_eq_of_joined (PathConnectedSpace.joined
    (Classical.arbitrary (TotalSpace G (MilnorBundleFiber G))) p)]
  exact TopCat.singularCohomologyAlgHom_apply _ _ _

/-- The forgetful homomorphism is the pullback along every fibre inclusion `v ↦ [p, v]`. -/
theorem forget_eq (p : TotalSpace G (MilnorBundleFiber G)) (y : EquivariantCohomology G X k) :
    forget G X k y =
      TopCat.singularCohomologyAlgHom (TopCat.ofHom (fiberInclusion G X p))
        (equivBorel G X k y) :=
  DirectSum.ext fun n ↦ by rw [forget_apply p, TopCat.singularCohomologyAlgHom_apply]

/-- On a homogeneous class of the Borel construction, the forgetful homomorphism is restriction to
the fibre `v ↦ [p, v]`. -/
theorem forget_equivBorel_symm_of (p : TotalSpace G (MilnorBundleFiber G)) {n : ℕ}
    (y : (TopCat.of (BorelConstruction G X)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n) :
    forget G X k ((equivBorel G X k).symm (DirectSum.of _ n y)) =
      DirectSum.of _ n
        (TopCat.singularCohomologyMap (TopCat.ofHom (fiberInclusion G X p)) n y) := by
  rw [forget_eq p, AlgEquiv.apply_symm_apply, TopCat.singularCohomologyAlgHom_of]

/-- **Naturality of the forgetful homomorphism**: it commutes with the pullbacks along a continuous
equivariant map. -/
theorem forget_map {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f : X →[G] Y) (hf : Continuous f) (y : EquivariantCohomology G Y k) :
    forget G X k (map k f hf y) =
      TopCat.singularCohomologyAlgHom (TopCat.ofHom ⟨f, hf⟩) (forget G Y k y) := by
  let p := Classical.arbitrary (TotalSpace G (MilnorBundleFiber G))
  have h : TopCat.ofHom (fiberInclusion G X p) ≫ TopCat.ofHom
      ⟨totalSpaceMap (P := MilnorBundleFiber G) f, continuous_totalSpaceMap f hf⟩ =
      TopCat.ofHom ⟨f, hf⟩ ≫ TopCat.ofHom (fiberInclusion G Y p) :=
    TopCat.ext fun v ↦ by simp
  rw [forget_eq p, forget_eq p, equivBorel_map, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← TopCat.singularCohomologyAlgHom_comp, ← TopCat.singularCohomologyAlgHom_comp, h]

/-- **The classes of `BG` become constants in ordinary cohomology**: the image in `H^*(X; k)` of a
class `c` pulled back from `BG` is the value of its component of degree zero. In particular classes
of positive degree become zero. -/
theorem forget_algebraMap (b : MilnorClassifyingSpace G) (c : EvenClassifyingCohomology G k) :
    forget G X k (algebraMap _ _ c) = algebraMap k _ (singularCohomologyZeroEval
      (X := TopCat.of (MilnorClassifyingSpace G)) b (c 0)) := by
  obtain ⟨q⟩ := MilnorBundleFiber.instNonempty b
  have h : TopCat.ofHom (fiberInclusion G X ⟨b, q⟩) ≫ projHom G (MilnorBundleFiber G) X =
      TopCat.const (X := TopCat.of X) (Y := TopCat.of (MilnorClassifyingSpace G)) b :=
    TopCat.ext fun v ↦ by rw [TopCat.const_apply]; simp
  rw [forget_eq ⟨b, q⟩, equivBorel_algebraMap, ← AlgHom.comp_apply,
    ← TopCat.singularCohomologyAlgHom_comp, h, TopCat.singularCohomologyAlgHom_const]
  -- The degree `2 * 0` of the component of index `0` reduces to `0`.
  refine congrArg _ (congrArg _ ?_)
  exact TopCat.evenSingularCohomologyInclusion_apply_two_mul _ c 0

/-- The forgetful homomorphism is surjective exactly when every class of `X` is the restriction of a
class of `EG ×_G X` to the fibre `v ↦ [p, v]`. -/
theorem surjective_forget_iff (p : TotalSpace G (MilnorBundleFiber G)) :
    Function.Surjective (forget G X k) ↔
      ∀ n, Function.Surjective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{u} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{u} k)) (TopCat.ofHom (fiberInclusion G X p)) n) := by
  refine ⟨fun h n x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (DirectSum.of _ n x)
    exact ⟨equivBorel G X k y n, by rw [← forget_apply p, hy, DirectSum.of_eq_same]⟩
  · induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x x' hx hx' =>
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hx'
      exact ⟨y + y', map_add _ _ _⟩
    | of n x =>
      obtain ⟨y, rfl⟩ := h n x
      exact ⟨_, forget_equivBorel_symm_of p y⟩

end TauCeti.EquivariantCohomology
