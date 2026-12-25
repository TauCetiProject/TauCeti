/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.FixedPoint
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Reduced
public import TauCeti.CategoryTheory.Monoidal.Cartesian.ComapRegular
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit

/-!
# Orbits of the infinitesimal group `αₚ`

Let `k` be a field of characteristic `p > 0`. The Frobenius kernel `αₚ` of the additive group is a
finite group scheme over `k` with a single point. It is not reduced, so it is not smooth. The orbit
of a rational point under any action of `αₚ` is that point; an example is the trivial action on
`Spec k`.

The orbit scheme can be larger than the point. When `αₚ` acts on the additive group by translation,
the orbit scheme of `0` is a copy of `αₚ`, which is not reduced, and the action does not restrict to
the reduced subscheme on the orbit, the rational point `0`. So for nonreduced groups the orbit
scheme cannot in general be replaced by the reduced subscheme on the orbit.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Opposite TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.Examples.FrobeniusKernelOrbit

noncomputable section

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The coordinate Hopf algebra `k[t]` of the additive group. -/
local notation "𝒪[𝔾ₐ]" => CommHopfAlgCat.of k (SymmetricAlgebra k k)

/-- The additive group over `k`. Its group law is written multiplicatively, so its point `0` is the
unit `1`. -/
local notation "𝔾ₐ" => Grp.X (Functor.obj (hopfSpec (CommRingCat.of k)) (op 𝒪[𝔾ₐ]))

/-- The group scheme `αₚ` over `k`, a closed subgroup of the additive group. -/
local notation "αₚ" => Grp.X (quotientSpec 𝒪[𝔾ₐ] (AlphaP.hopfIdeal (R := k) p))

attribute [local instance] ModObj.trivialAction in
/-- **The trivial action of `αₚ` on `Spec k` has the one-point orbit.** -/
theorem orbit_trivialAction :
    SchemeAction.orbit αₚ (𝟙 (𝟙_ (Over (Spec (.of k))))) = {IsLocalRing.closedPoint k} :=
  SchemeAction.orbit_trivialAction_eq_singleton αₚ _ _

/-- The action of `αₚ` on the additive group by translation. -/
@[instance_reducible]
def translationAction : ModObj αₚ 𝔾ₐ :=
  (Mod.comapRegular (quotientSpecι 𝒪[𝔾ₐ] (AlphaP.hopfIdeal (R := k) p)).hom.hom).mod

attribute [local instance] translationAction

/-- A point `g` of `αₚ` acts on the points of the additive group as translation by the image of `g`
in the additive group. The group law is written multiplicatively. -/
theorem translationAction_smul {T : Over (Spec (.of k))} (g : T ⟶ αₚ) (x : T ⟶ 𝔾ₐ) :
    g • x = (g ≫ (quotientSpecι 𝒪[𝔾ₐ] (AlphaP.hopfIdeal (R := k) p)).hom.hom) * x :=
  smul_comapRegular _ g x

/-- The orbit of `0` under translation by `αₚ` is the rational point `0`. -/
theorem orbit_one : SchemeAction.orbit αₚ (1 : 𝟙_ _ ⟶ 𝔾ₐ) =
    Set.range (1 : 𝟙_ (Over (Spec (.of k))) ⟶ 𝔾ₐ).left :=
  SchemeAction.orbit_eq_range_of_subsingleton αₚ _

/-- The orbit scheme of `0` under translation by `αₚ` is a copy of `αₚ`. -/
theorem isIso_toOrbit_one : IsIso (SchemeAction.toOrbit αₚ (1 : 𝟙_ _ ⟶ 𝔾ₐ)) :=
  (SchemeAction.isIso_toOrbit_iff αₚ _).mpr (by rw [orbitMap_one_comapRegular]; infer_instance)

/-- **The orbit scheme of `0` under translation by `αₚ` is not reduced.** -/
theorem not_isReduced_orbitScheme_one :
    ¬ IsReduced (SchemeAction.orbitScheme αₚ (1 : 𝟙_ _ ⟶ 𝔾ₐ)) := fun _ ↦
  have := isIso_toOrbit_one k p
  AlphaP.not_isReduced_quotientSpec k p
    (isReduced_of_isOpenImmersion (SchemeAction.toOrbit αₚ (1 : 𝟙_ _ ⟶ 𝔾ₐ)))

/-- **The translation action of `αₚ` does not restrict to the reduced subscheme on the orbit of
`0`.** This subscheme is the rational point `0`, and the action morphism `αₚ × {0} ⟶ 𝔾ₐ` does not
factor through it. -/
theorem not_exists_restriction_to_one :
    ¬ ∃ a : αₚ ⊗ 𝟙_ _ ⟶ 𝟙_ (Over (Spec (.of k))),
      a ≫ (1 : 𝟙_ _ ⟶ 𝔾ₐ) = αₚ ◁ (1 : 𝟙_ _ ⟶ 𝔾ₐ) ≫ γ[αₚ,𝔾ₐ] := fun h ↦
  have : IsClosedImmersion (1 : 𝟙_ (Over (Spec (.of k))) ⟶ 𝔾ₐ).left := isClosedImmersion_section _
  not_isReduced_orbitScheme_one k p
    ((SchemeAction.isReduced_orbitScheme_iff αₚ _ _ (orbit_one k p).symm).mpr h)

end

end TauCeti.Examples.FrobeniusKernelOrbit
