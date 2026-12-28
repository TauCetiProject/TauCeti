/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Leray
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.ClosedImmersion
import TauCeti.Algebra.Exact.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.Topology.Sheaves.ClosedEmbedding

/-!
# The kernel of restriction to a closed subscheme

For a closed immersion `i : D ⟶ X` with ideal `I`, the classes in `Hⁿ(X, E)` which
restrict to zero on `D` are precisely the images of classes in `Hⁿ(X, E ⊗ I)`,
provided multiplication `E ⊗ I ⟶ E` is monic. This holds in particular for vector
bundles. Lifts are unique in degree zero, and in degree `n + 1` precisely when
restriction to `D` in degree `n` is surjective.

The point of the Leray comparison here is to identify the map induced by the
adjunction unit in the long exact sequence with the geometric pullback.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {D X : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i] (E : X.Modules)

/-- For a closed immersion the cohomology comparison for direct image can be chosen
to carry the map of the adjunction unit to pullback. -/
theorem exists_cohomologyPushforwardEquiv_comp_unit (n : ℕ) :
    ∃ e : Cohomology ((pushforward i).obj ((Modules.pullback i).obj E)) n ≃+
        Cohomology ((Modules.pullback i).obj E) n,
      ⇑(i.cohomologyPullback E n) =
        e ∘ cohomologyMap ((pullbackPushforwardAdjunction i).unit.app E) n := by
  let adj := (Opens.map i.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology D)
  let c := ((Opens.map i.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology D)
    (AddCommGrpCat.of (ULift ℤ))).inv
  have := TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding
    i.base i.isClosedEmbedding
  have : ((Opens.map i.base).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology D)).PreservesEpimorphisms :=
    inferInstanceAs (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).PreservesEpimorphisms
  refine ⟨AddEquiv.ofBijective _ (CategoryTheory.Sheaf.H.lerayEdge_bijective adj c
    ((toSheaf D).obj ((Modules.pullback i).obj E)) n), ?_⟩
  funext x
  have h := i.cohomologyMap_homEquiv_symm_cohomologyPullback
    (M := E) (N := (Modules.pullback i).obj E)
    ((pullbackPushforwardAdjunction i).unit.app E) n x
  rw [(pullbackPushforwardAdjunction i).homEquiv_symm_unit E, cohomologyMap_id,
    AddMonoidHom.id_apply] at h
  exact h

variable [Mono (i.ker.tensorSheafι E)]

/-- The boundary ideal sequence with the pullback unit as its quotient arrow. -/
theorem shortExact_tensorSheafι_unit_app :
    (ShortComplex.mk _ _ (i.tensorSheafι_comp_unit_app_eq_zero E)).ShortExact :=
  ShortComplex.ShortExact.mk' (i.exact_tensorSheafι_unit_app E) inferInstance inferInstance

/-- A class restricts to zero on a closed subscheme exactly when it lifts to cohomology
with coefficients twisted by the defining ideal. -/
theorem exact_cohomologyMap_tensorSheafι_cohomologyPullback (n : ℕ) :
    Function.Exact (cohomologyMap (i.ker.tensorSheafι E) n) (i.cohomologyPullback E n) := by
  obtain ⟨e, he⟩ := i.exists_cohomologyPushforwardEquiv_comp_unit E n
  rw [he]
  exact (exact_cohomologyMap_cohomologyMap (i.shortExact_tensorSheafι_unit_app E) n).comp_injective
    e e.injective (map_zero e)

/-- Uniqueness of lifts through the ideal twist in degree `n + 1` is equivalent to
surjectivity of restriction in degree `n`. -/
theorem injective_cohomologyMap_tensorSheafι_succ_iff (n : ℕ) :
    Function.Injective (cohomologyMap (i.ker.tensorSheafι E) (n + 1)) ↔
      Function.Surjective (i.cohomologyPullback E n) := by
  obtain ⟨e, he⟩ := i.exists_cohomologyPushforwardEquiv_comp_unit E n
  have h := i.shortExact_tensorSheafι_unit_app E
  rw [he, EquivLike.comp_surjective]
  exact ((exact_cohomologyMap_cohomologyδ h n _ rfl).surjective_iff_injective
    (exact_cohomologyδ_cohomologyMap h n _ rfl)).symm

end AlgebraicGeometry.Scheme.Hom
