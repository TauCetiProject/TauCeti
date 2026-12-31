/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber

/-!
# Field-valued points of the kernel of a homomorphism of group schemes

Let `f : G ⟶ H` be a homomorphism of group schemes over `S`, `Ω` a field and `t : Spec Ω ⟶ S`. The
points of `G` above `t` which `f` maps to the unit are the points above `t` of the kernel of `f`. So
there are finitely many of them if the kernel is quasi-compact and locally quasi-finite over `S`,
and at most as many as the degree of `f` at the image of `t` if the kernel is finite and flat over
`S`. Both apply to every isogeny.

## Main results

* `TauCeti.GroupScheme.finite_ker_monoidHom`: the finiteness.
* `TauCeti.GroupScheme.natCard_ker_monoidHom_le_degree`: the bound by the degree.

For an étale isogeny of abelian varieties and `Ω` separably closed the bound is an equality, see
`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.natCard_ker_eq_deg`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H) {Ω : Type u} [Field Ω]
  (t : Spec (.of Ω) ⟶ S)

/-- **A homomorphism of group schemes with quasi-compact, locally quasi-finite kernel has finite
kernel on points** above `t : Spec Ω ⟶ S`, for every field `Ω`. This applies to every isogeny. -/
theorem finite_ker_monoidHom [LocallyQuasiFinite (kernel f).X.hom]
    [QuasiCompact (kernel f).X.hom] : Finite (IsMonHom.monoidHom f.hom.hom (Over.mk t)).ker :=
  have := (kernel f).X.hom.finite_comp_eq t
  -- a point of the kernel is determined by its underlying morphism of schemes
  have : Finite (Over.mk t ⟶ (kernel f).X) :=
    .of_injective (fun y ↦ (⟨y.left, Over.w y⟩ : {z // z ≫ (kernel f).X.hom = t}))
      fun _ _ h ↦ Over.OverMorphism.ext (congrArg Subtype.val h)
  .of_equiv _ (kernelPointsMulEquiv f (Over.mk t)).toEquiv

/-- **The kernel of a homomorphism of group schemes has at most as many points as its degree.** Let
`f : G ⟶ H` be a homomorphism over `S` whose kernel is finite and flat, for instance an isogeny. For
a field `Ω` and `t : Spec Ω ⟶ S`, at most as many points of `G` above `t` are mapped to the unit by
`f` as the degree of `f` at the image of `t`. These points form a finite group by
`finite_ker_monoidHom`. -/
theorem natCard_ker_monoidHom_le_degree [IsFinite (kernel f).X.hom] [Flat (kernel f).X.hom] :
    Nat.card (IsMonHom.monoidHom f.hom.hom (Over.mk t)).ker ≤ degree f (t default) := by
  have := (kernel f).X.hom.finite_comp_eq t
  rw [← Nat.card_congr (kernelPointsMulEquiv f (Over.mk t)).toEquiv, degree_apply]
  -- a point of the kernel is determined by its underlying morphism of schemes
  exact (Nat.card_le_card_of_injective
    (fun y ↦ (⟨y.left, Over.w y⟩ : {z // z ≫ (kernel f).X.hom = t}))
      fun _ _ h ↦ Over.OverMorphism.ext (congrArg Subtype.val h)).trans
    ((kernel f).X.hom.natCard_comp_eq_le_finrank t)

end TauCeti.GroupScheme
