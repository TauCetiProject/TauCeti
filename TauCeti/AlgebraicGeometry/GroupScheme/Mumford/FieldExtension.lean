/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Mumford correspondence under extension of the base field

Let `G` be a proper geometrically integral monoid scheme over a field `K`, for instance an abelian
variety, and `s : S' ⟶ Spec K` a morphism from a nonempty scheme, for instance `Spec L ⟶ Spec K`
for a field extension `L / K`. A line-bundle class `c` on `G` has trivial normalized Mumford class
exactly when its pullback to the base change `G_{S'}` does
(`TauCeti.GroupScheme.mumfordClass_pullback_fst_eq_one_iff`). So the kernel `Pic⁰` of the Mumford
correspondence descends: `c ∈ Pic⁰(G)` if and only if `c_{S'} ∈ Pic⁰(G_{S'})`.

The proof is short given two inputs. The Mumford class of the pullback of `c` is the pullback of
the Mumford class of `c` along `G_{S'} ×_{S'} G_{S'} ≅ (G ×_K G)_{S'} ⟶ G ×_K G`
(`TauCeti.GroupScheme.mumfordClass_pullback_fst`). The scheme `G ×_K G` is integral and proper
over `K`, and on such a scheme a line bundle that becomes trivial after a nonempty base change is
already trivial (`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_injective`).

Consequences:

* the base-change map of the quotient `MumfordQuotient G = Pic(G) / Pic⁰(G)` is injective
  (`TauCeti.GroupScheme.MumfordQuotient.baseChange_injective`); for an abelian variety this is
  the injectivity of `NS(A) → NS(A_L)`;
* over any field-valued point `g : Spec L ⟶ S`, not only an algebraically closed one, a
  rigidified class on the fibre lies in the translation-invariant rigidified Picard group
  `Pic⁰(Spec L)` exactly when its Mumford class is trivial, provided the fibre is proper and
  geometrically integral over `L`
  (`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_mk_iff_of_isProper`). Thus the
  geometric-fibre definition of `Pic⁰` agrees with the Mumford kernel over every field.

Properness and geometric integrality of `G` are used only to make `G ×_K G` integral and
universally closed over `K`. Without universal closedness the descent of line bundles fails: the
affine real conic `x² + y² = 1` has a nontrivial line bundle that becomes trivial over `ℂ`.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰`, and §13 (`Pic⁰` commutes with
  extension of the base field).
* J. S. Milne, *Abelian Varieties* (2008), I, §8 and Remark 8.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

attribute [local instance] baseChangeMonObj

section Field

open scoped CategoryTheory.Obj

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [MonObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

/-- **`Pic⁰` descends along base change over a field.** For a proper geometrically integral monoid
scheme `G` over a field `K` and a morphism `s : S' ⟶ Spec K` from a nonempty scheme, a line-bundle
class on `G` has trivial Mumford class exactly when its pullback to the base change
`G_{S'} = (Over.pullback s).obj G` does. -/
theorem mumfordClass_pullback_fst_eq_one_iff {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] {c : LineBundleClass G.left} :
    mumfordClass ((Over.pullback s).obj G) (LineBundleClass.pullback (pullback.fst G.hom s) c) =
      1 ↔ mumfordClass G c = 1 := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : IsIntegral (G ⊗ G).left := inferInstanceAs (IsIntegral (pullback G.hom G.hom))
  have : IsProper (G ⊗ G).hom := inferInstanceAs (IsProper (pullback.fst G.hom G.hom ≫ G.hom))
  have hinj := LineBundleClass.pullback_injective (k := K)
    (IsPullback.of_hasPullback (G ⊗ G).hom s)
  have hiso : Function.Injective
      (LineBundleClass.pullback (Functor.LaxMonoidal.μ (Over.pullback s) G G).left) := by
    intro a b h
    apply (LineBundleClass.pullbackEquiv
      (asIso (Functor.LaxMonoidal.μ (Over.pullback s) G G).left)).injective
    simpa only [LineBundleClass.pullbackEquiv_apply, asIso_hom] using h
  rw [mumfordClass_pullback_fst, ← LineBundleClass.pullback_comp]
  exact (hiso.eq_iff' (LineBundleClass.pullback_one _)).trans
    (hinj.eq_iff' (LineBundleClass.pullback_one _))

/-- **`Pic⁰` descends along base change over a field**, for the base change
`Over.mk (pullback.fst s G.hom)` with the monoid structure `baseChangeMonObj`. -/
theorem mumfordClass_mk_pullback_snd_eq_one_iff {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] {c : LineBundleClass G.left} :
    mumfordClass (Over.mk (pullback.fst s G.hom))
        (LineBundleClass.pullback (pullback.snd s G.hom) c) = 1 ↔ mumfordClass G c = 1 :=
  (mumfordClass_mk_pullback_snd_eq_one_iff_mumfordClass_pullback_fst_eq_one s c).trans
    (mumfordClass_pullback_fst_eq_one_iff s)

/-- **The quotient of the Picard group by `Pic⁰` injects under base change over a field.** For a
proper geometrically integral monoid scheme `G` over `K` and a nonempty `K`-scheme `S'`, the
base-change map `Pic(G) / Pic⁰(G) → Pic(G_{S'}) / Pic⁰(G_{S'})` is injective. For an abelian
variety and a field extension this is the injectivity of `NS(A) → NS(A_L)`. -/
theorem MumfordQuotient.baseChange_injective {S' : Scheme.{u}} (s : S' ⟶ Spec (.of K))
    [Nonempty S'] : Function.Injective (MumfordQuotient.baseChange (G := G) s) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨c, rfl⟩ := MumfordQuotient.mk_surjective x
  rw [MumfordQuotient.baseChange_mk, MumfordQuotient.mk_eq_one_iff, MonoidHom.mem_ker,
    mumfordClass_mk_pullback_snd_eq_one_iff] at hx
  rwa [MumfordQuotient.mk_eq_one_iff, MonoidHom.mem_ker]

end Field

section FieldPoint

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- **`Pic⁰` at a field-valued point.** Let `G` be a monoid scheme over `S` and `g : Spec L ⟶ S` a
point with values in any field `L` whose fibre `Spec L ×_S G` is proper and geometrically integral
over `L`, as for every point of an abelian scheme. A rigidified class on that fibre lies in `Pic⁰`
exactly when its Mumford class is trivial. Membership in `Pic⁰` is a condition on the geometric
fibres; the Mumford class of the fibre over `L` is trivial as soon as it is over an algebraic
closure. -/
theorem mem_rigidifiedPicardZeroSubgroup_mk_iff_of_isProper {L : Type u} [Field L]
    (g : Spec (.of L) ⟶ S) [IsProper (pullback.fst g G.hom)]
    [GeometricallyIntegral (pullback.fst g G.hom)]
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))) :
    a ∈ rigidifiedPicardZeroSubgroup G (Over.mk g) ↔
      mumfordClass (Over.mk (pullback.fst g G.hom))
        (RigidifiedLineBundleClass.toLineBundleClass a) = 1 := by
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  refine ⟨fun ha ↦ ?_, fun ha Ω _ _ t ↦ ?_⟩
  · -- Restrict to the geometric fibre over an algebraic closure of `L`, then descend.
    let t : Spec (.of (AlgebraicClosure L)) ⟶ Spec (.of L) :=
      Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L)))
    have h := ha (AlgebraicClosure L) t
    have hf : fiberToBaseChange G.hom (T := Over.mk g) t =
        (pullbackRightPullbackFstIso g G.hom t).inv ≫ pullback.snd t (pullback.fst g G.hom) := by
      apply pullback.hom_ext <;> simp [fiberToBaseChange]
    rw [hf, ← LineBundleClass.pullback_comp] at h
    have : IsProper (Over.mk (pullback.fst g G.hom)).hom :=
      inferInstanceAs (IsProper (pullback.fst g G.hom))
    have : GeometricallyIntegral (Over.mk (pullback.fst g G.hom)).hom :=
      inferInstanceAs (GeometricallyIntegral (pullback.fst g G.hom))
    exact (mumfordClass_mk_pullback_snd_eq_one_iff
      (G := Over.mk (pullback.fst g G.hom)) t).mp
      ((mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff g t _).mp h)
  · exact (pullback_map_mumfordClass_baseChange g t _).symm.trans
      (by rw [ha, LineBundleClass.pullback_one])

end FieldPoint

end TauCeti.GroupScheme
