/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.ResidueFiber
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Translation-invariant line bundles on proper group schemes

Let `G` be a proper geometrically integral monoid scheme over a field `K`, for instance an abelian
variety, and `c` a line-bundle class on `G`. Mumford defines `Pic⁰` as the group of classes
invariant under translation, `t_x^*c = c`, while Tau Ceti's `Pic⁰` is the kernel of the normalized
Mumford correspondence `mumfordClass G`, the classes with `m^*c = p₁^*c · p₂^*c` on `G ×_K G`. This
file proves that the two agree once translations by all geometric points are allowed: the Mumford
class of `c` is trivial exactly when, for every algebraically closed field `Ω` and every `Ω`-point
`a` of `G`, the translation `(ω, x) ↦ (ω, a(ω) x)` of `Spec Ω ×_K G` fixes the pullback of `c`
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq`). On a
group scheme this says that the kernel `K(c)` of the Mumford map contains every geometric point
exactly when it contains every point over every test scheme
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel`). Over an
algebraically closed field `K`, the `K`-points alone suffice
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`).

Applied to the geometric fibres of a proper monoid scheme over an arbitrary base, this describes
the translation-invariant rigidified Picard functor `Pic⁰` by translation invariance on geometric
fibres; see `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Translation`.

One direction restricts the Mumford class to the slices `{a} × G`. For the other, the Mumford
class restricted to the fibre of the first projection `G ×_K G ⟶ G` over a geometric point `a` is
`t_a^*c · c⁻¹`, up to classes from `Spec Ω`, which are trivial. So the hypothesis makes the
Mumford class trivial on every geometric fibre of the first projection. The base `G` is reduced
and locally Noetherian, so by the seesaw principle the Mumford class is pulled back from its
restriction along `x ↦ (x, 1)`, which is trivial.

## Main results

* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq`: the
  Mumford class of `c` is trivial exactly when `c` is invariant under translation by every
  geometric point.
* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel`: on a
  group scheme, the Mumford class of `c` is trivial exactly when every geometric point lies in
  `K(c)`.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` by translation invariance, and
  (iv) there, the characterization by the Mumford bundle `m^*L ⊗ p₁^*L⁻¹ ⊗ p₂^*L⁻¹`, proved with
  the seesaw theorem of §5, Corollary 6.
* J. S. Milne, *Abelian Varieties* (2008), I, §8, the definition of `Pic⁰` and Remark 8.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [MonObj G]

/-- The pullback of the Mumford class of `c` to the fibre of the first projection `G ×_K G ⟶ G`
over a point `s : T ⟶ G` factors through `T ×_K G`, on which it is the pairing of `s` with the
second projection. -/
private lemma pullback_fst_mumfordClass_eq_one {T : Scheme.{u}} (s : T ⟶ G.left)
    {c : LineBundleClass G.left}
    (hs : LineBundleClass.pairing c
      (fst (Over.mk (s ≫ G.hom)) G ≫ (Over.homMk s rfl : Over.mk (s ≫ G.hom) ⟶ G))
      (snd (Over.mk (s ≫ G.hom)) G) = 1) :
    LineBundleClass.pullback (pullback.fst (pullback.fst G.hom G.hom) s) (mumfordClass G c) =
      1 := by
  set a : Over.mk (s ≫ G.hom) ⟶ G := Over.homMk s rfl
  -- `T ×_K G` is also a pullback of the first projection along `s`, so the fibre maps to it.
  have H := (Over.isPullback_whiskerRight a G).flip
  have hφ := H.lift_fst (pullback.fst (pullback.fst G.hom G.hom) s) (pullback.snd _ _)
    pullback.condition
  rw [← hφ, ← LineBundleClass.pullback_comp, pullback_whiskerRight_mumfordClass, hs,
    LineBundleClass.pullback_one]

/-- **Translation-invariant classes have trivial Mumford class.** Let `G` be a proper
geometrically integral monoid scheme over a field `K`, for instance an abelian variety. The Mumford
class `m^*c · π^*e^*c · (p₁^*c · p₂^*c)⁻¹` of a line-bundle class `c` on `G` is trivial exactly
when `c` is invariant under translation by every geometric point: for every algebraically closed
field `Ω` over `K` and every `Ω`-point `a` of `G`, the translation `(ω, x) ↦ (ω, a(ω) x)` of
`Spec Ω ×_K G` pulls the pullback of `c` back to itself. -/
theorem mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq [IsProper G.hom]
    [GeometricallyIntegral G.hom] {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (.of Ω) ⟶ Spec (.of K)) (a : Over.mk t ⟶ G),
      LineBundleClass.pullback ((fst (Over.mk t) G ≫ a) * snd (Over.mk t) G).left c =
        LineBundleClass.pullback (snd (Over.mk t) G).left c := by
  refine ⟨fun h Ω _ _ t a ↦ ?_, fun h ↦ ?_⟩
  · -- The pairing vanishes on all pairs of points.
    have : Subsingleton (LineBundleClass (Over.mk t).left) :=
      inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of Ω))))
    exact LineBundleClass.pairing_fst_comp_snd_eq_one_iff.mp
      (mem_ker_mumfordClass_iff_forall_pairing_eq_one.mp (MonoidHom.mem_ker.mpr h) _ _ _)
  · -- By the seesaw principle, it suffices that the Mumford class is trivial on the fibre of the
    -- first projection over every point, equivalently over every geometric point.
    have hfib : ∀ s, LineBundleClass.pullback ((pullback.fst G.hom G.hom).fiberι s)
        (mumfordClass G c) = 1 :=
      (LineBundleClass.fiberwise_trivial_iff_geometrically_fiberwise_trivial _ _).mpr
        fun Ω _ _ s ↦ by
          have : Subsingleton (LineBundleClass (Over.mk (s ≫ G.hom)).left) :=
            inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of Ω))))
          exact pullback_fst_mumfordClass_eq_one s
            (LineBundleClass.pairing_fst_comp_snd_eq_one_iff.mpr (h Ω _ _))
    exact mumfordClass_eq_one_of_dense_setOf_pullback_fiberι_eq_one
      (dense_univ.mono fun s _ ↦ hfib s)

/-- **`K(c)` and geometric points.** Let `G` be a proper geometrically integral group scheme over a
field `K`, for instance an abelian variety. The Mumford class of a line-bundle class `c` on `G` is
trivial, equivalently every point of `G` over every test scheme lies in the kernel `K(c)` of the
Mumford map, exactly when every geometric point of `G` lies in `K(c)`. -/
theorem mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel {G : Over (Spec (.of K))}
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (.of Ω) ⟶ Spec (.of K)) (a : Over.mk t ⟶ G),
      a ∈ LineBundleClass.pairingKernel c (Over.mk t) := by
  refine mumfordClass_eq_one_iff_forall_geometricPoint_pullback_mul_eq.trans
    (forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun a ↦ ?_)
  have : Subsingleton (LineBundleClass (Over.mk t).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of Ω))))
  exact LineBundleClass.mem_pairingKernel_iff_of_subsingleton.symm

end TauCeti.GroupScheme
