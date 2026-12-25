/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Translation-invariant classes and `Pic⁰` by points

Over an arbitrary field `K`, let `G` be a proper geometrically integral monoid scheme. By the
seesaw principle, the normalized Mumford class of a line-bundle class `c` on `G` is trivial once it
is trivial on every fibre of the first projection `G ×_K G ⟶ G`
(`TauCeti.GroupScheme.mumfordClass_eq_one_of_forall_pullback_fiberι_eq_one`). If `G` is a group
scheme and `f : H ⟶ G` is surjective, the Mumford class of `c` is trivial exactly when the
`H`-point `f` lies in the kernel `K(c)(H)` of the pairing of `c`
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_mem_pairingKernel_of_surjective`): the restriction of
the Mumford class to the fibre over `f(h)` becomes trivial after the field extension
`κ(f(h)) → κ(h)`, so it is trivial. Applied to multiplication by a nonzero integer on an abelian
variety, this shows that the Néron–Severi group is torsion-free.

Now let `K` be algebraically closed. This file proves that a line-bundle class `c` on `G` has
trivial normalized Mumford class `m^*c · p₁^*c⁻¹ · p₂^*c⁻¹ · π^*e^*c` on `G ×_K G` exactly when
it is invariant under translation by every `K`-point of `G`:
`t_x^*c = c` for all `x ∈ G(K)`
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`). This is
Mumford's definition of `Pic⁰`, so on an abelian variety the two descriptions of `Pic⁰` agree.

One direction holds over any base: a class with trivial Mumford class pairs trivially with every
point. For the converse, write `M` for the Mumford class of `c`. Its restriction to the fibre
`{x} × G` of the first projection `G ×_K G ⟶ G` over a `K`-point `x` is `t_x^*c · c⁻¹`, which is
trivial by hypothesis. Over an algebraically closed field the `K`-points are the closed points of
`G`; the set of points over whose fibre `M` is trivial is closed, and it contains the closed
points, which are dense since `G` is of finite type over `K`. So `M` is trivial on every fibre,
and by the seesaw principle it is the pullback of its restriction to `G × {e}`, which is trivial.

Over a field that is not algebraically closed, invariance under the `K`-points alone does not
suffice: on an elliptic curve `E` over `K` whose only `K`-point is its origin `0`, the class of
`𝒪([0])` is invariant under every `K`-point, but it has degree one and so does not lie in `Pic⁰`.

## Main results

* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_mem_pairingKernel_of_surjective`: over any field,
  the Mumford class of `c` is trivial exactly when a given surjective point lies in `K(c)`.
* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_mem_pairingKernel`: the Mumford class of
  `c` is trivial exactly when every `K`-point lies in the kernel `K(c)(K)` of the pairing.
* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`: the Mumford
  class of `c` is trivial exactly when `t_x^*c = c` for every `K`-point `x`.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` and its characterization by
  `m^*L ≅ p₁^*L ⊗ p₂^*L`; §5, Corollary 6 (the seesaw theorem).
* J. S. Milne, *Abelian Varieties* (2008), I, §8, the definition of `Pic⁰`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.GroupScheme

section Field

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [IsProper G.hom]
  [GeometricallyIntegral G.hom]

/-- **The seesaw principle for the Mumford class.** On a proper geometrically integral monoid
scheme `G` over a field `K`, the Mumford class of `c` is trivial once it is trivial on the fibre of
the first projection `G ×_K G ⟶ G` over every point of `G`. -/
theorem mumfordClass_eq_one_of_forall_pullback_fiberι_eq_one [MonObj G]
    {c : LineBundleClass G.left}
    (h : ∀ s, pullback ((pullback.fst G.hom G.hom).fiberι s) (mumfordClass G c) = 1) :
    mumfordClass G c = 1 := by
  set M := mumfordClass G c
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have hgeom := (M.fiberwise_trivial_iff_geometrically_fiberwise_trivial _).mp h
  -- By the seesaw principle, `M` is pulled back from its restriction to `G × {e}`, which is
  -- trivial.
  let : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
  have : IsProper (G.left ↘ Spec (.of K)) := inferInstanceAs (IsProper G.hom)
  have : GeometricallyIntegral (G.left ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral G.hom)
  rw [LineBundleClass.eq_pullback_fst_of_geometrically_fiberwise_trivial (x₀ := η[G].left)
    (Over.w η[G]) M hgeom]
  refine (congrArg _ ?_).trans (pullback_one _)
  -- The section `s ↦ (s, e)` is the underlying morphism of `lift (𝟙 G) (toUnit G ≫ η[G])`.
  exact pullback_lift_id_unit_mumfordClass G c

/-- **`Pic⁰` by one surjective point.** Let `G` be a proper geometrically integral group scheme
over a field `K` and `f : H ⟶ G` a morphism of `K`-schemes that is surjective on underlying
spaces. A class `c` on `G` has trivial Mumford class exactly when the `H`-point `f` lies in the
kernel `K(c)(H)` of the pairing of `c`. For instance, multiplication by a nonzero integer on an
abelian variety is such a point. -/
theorem mumfordClass_eq_one_iff_mem_pairingKernel_of_surjective [GrpObj G]
    {c : LineBundleClass G.left} {H : Over (Spec (.of K))} (f : H ⟶ G) [Surjective f.left] :
    mumfordClass G c = 1 ↔ f ∈ pairingKernel c H := by
  refine ⟨fun h ↦ (forall_pairingKernel_eq_top_iff.mpr h H).ge (Subgroup.mem_top f), fun h ↦ ?_⟩
  refine mumfordClass_eq_one_of_forall_pullback_fiberι_eq_one fun s ↦ ?_
  obtain ⟨t, rfl⟩ := f.left.surjective s
  -- The Mumford class pulls back along `f × id` to the trivial class, so its restriction to the
  -- fibre over `f(t)` becomes trivial after the field extension `κ(f(t)) → κ(t)`.
  rw [← (mumfordClass G c).pullback_fiberι_pullback_eq_one_iff _
      (Over.isPullback_whiskerRight f G).flip t,
    mem_pairingKernel_iff_pullback_mumfordClass.mp h, pullback_one]

end Field

section IsAlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Over (Spec (.of K))} [GrpObj G]
  [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- **`Pic⁰` by rational points.** On a proper geometrically integral group scheme `G` over an
algebraically closed field `K`, a class `c` has trivial Mumford class exactly when every `K`-point
of `G` lies in the kernel `K(c)` of the pairing of `c`. -/
theorem mumfordClass_eq_one_iff_forall_mem_pairingKernel {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔ ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G, z ∈ pairingKernel c (𝟙_ _) := by
  refine ⟨fun h z ↦ (forall_pairingKernel_eq_top_iff.mpr h _).ge (Subgroup.mem_top z), fun h ↦ ?_⟩
  set M := mumfordClass G c
  let π := pullback.fst G.hom G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  -- `M` is trivial on the fibre of `π` over every closed point, which is a `K`-point.
  have hclosed : closedPoints G.left ⊆ {s | pullback (π.fiberι s) M = 1} := by
    intro s hs
    let z := RationalPoint.pointOfClosedPoint s hs
    have key := (M.pullback_eq_one_iff_pullback_fiberι_eq_one π
      (Over.isPullback_whiskerRight z G).flip).mp
      (mem_pairingKernel_iff_pullback_mumfordClass.mp (h z))
    have hp := RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)
    rw [Set.mem_ofPred_eq, ← hp]
    exact key
  -- Hence on every fibre, as the trivial locus is closed and the closed points are dense, and
  -- the seesaw principle concludes.
  refine mumfordClass_eq_one_of_forall_pullback_fiberι_eq_one fun s ↦ ?_
  have hcl := closure_minimal hclosed (isClosed_setOf_pullback_fiberι_eq_one M π)
  rw [closure_closedPoints] at hcl
  exact hcl (Set.mem_univ s)

/-- **Mumford's `Pic⁰`.** On a proper geometrically integral group scheme over an algebraically
closed field `K`, for instance an abelian variety, a class `c` has trivial Mumford class exactly
when it is invariant under left translation by every `K`-point: `t_x^*c = c` for all `x ∈ G(K)`,
where `t_x = TauCeti.MonObj.mulLeft x`. -/
theorem mumfordClass_eq_one_iff_forall_pullback_mulLeft {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔
      ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G, pullback (MonObj.mulLeft z).left c = c := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  rw [mumfordClass_eq_one_iff_forall_mem_pairingKernel]
  refine forall_congr' fun z ↦ ?_
  rw [mem_pairingKernel_iff_pullback_leftTranslation (Subsingleton.elim _ _), leftTranslation_hom]

end IsAlgClosed

end TauCeti.GroupScheme
