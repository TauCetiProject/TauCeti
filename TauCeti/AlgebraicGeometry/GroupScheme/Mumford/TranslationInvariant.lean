/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw

/-!
# Translation-invariant line bundles on proper group schemes

Let `G` be a proper geometrically integral monoid scheme over a field `K`, for instance an abelian
variety, and `c` a line-bundle class on `G`. Mumford defines `Pic⁰` as the group of classes
invariant under translation, `t_x^*c = c`, while Tau Ceti's `Pic⁰` is the kernel of the normalized
Mumford correspondence `mumfordClass G`, the classes with `m^*c = p₁^*c · p₂^*c` on `G ×_K G`. This
file proves that the two agree once translations by all geometric points are allowed: the Mumford
class of `c` is trivial exactly when, for every algebraically closed field `Ω` and every `Ω`-point
`a` of `G`, the translation `(ω, x) ↦ (ω, a(ω) x)` of `Spec Ω ×_K G` fixes the pullback of `c`
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mul_eq`). On a group scheme this says
that the kernel `K(c)` of the Mumford map contains every geometric point exactly when it contains
every point over every test scheme
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel`). Over an
algebraically closed field `K`, the `K`-points alone suffice
(`TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft`).

Over an arbitrary base `S`, the translation-invariant rigidified Picard functor `Pic⁰` of a proper
monoid scheme `G` with geometrically integral fibres is defined by triviality of the Mumford class
on the geometric fibres. Applied to these fibres, the theorem says that a rigidified class lies in
`Pic⁰(T)` exactly when its restriction to every geometric fibre is invariant under translation by
all geometric points of that fibre
(`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mul_eq`). For an abelian
scheme this is the description of `Pic⁰` by translation invariance on geometric fibres.

One direction restricts the Mumford class to the slices `{a} × G`. For the other, the Mumford
class restricted to the fibre of the first projection `G ×_K G ⟶ G` over a geometric point `a` is
`t_a^*c · c⁻¹`, up to classes from `Spec Ω`, which are trivial. So the hypothesis makes the
Mumford class trivial on every geometric fibre of the first projection. The base `G` is reduced
and locally Noetherian, so by the seesaw principle the Mumford class is pulled back from its
restriction along `x ↦ (x, 1)`, which is trivial.

## Main results

* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mul_eq`: the Mumford class of `c`
  is trivial exactly when `c` is invariant under translation by every geometric point.
* `TauCeti.GroupScheme.mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel`: on a
  group scheme, the Mumford class of `c` is trivial exactly when every geometric point lies in
  `K(c)`.
* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mul_eq`: over any base,
  `Pic⁰` consists of the rigidified classes invariant under geometric translations on every
  geometric fibre.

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
over a point `s : Spec Ω ⟶ G` factors through `Spec Ω ×_K G`, on which it is the pairing of `s`
with the second projection. -/
private lemma pullback_fst_mumfordClass_eq_one {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ G.left)
    {c : LineBundleClass G.left}
    (hs : LineBundleClass.pairing c
      (fst (Over.mk (s ≫ G.hom)) G ≫ (Over.homMk s rfl : Over.mk (s ≫ G.hom) ⟶ G))
      (snd (Over.mk (s ≫ G.hom)) G) = 1) :
    LineBundleClass.pullback (pullback.fst (pullback.fst G.hom G.hom) s) (mumfordClass G c) =
      1 := by
  set a : Over.mk (s ≫ G.hom) ⟶ G := Over.homMk s rfl
  -- The fibre maps to `Spec Ω ×_K G` by its two projections.
  let φ : pullback (pullback.fst G.hom G.hom) s ⟶ pullback (s ≫ G.hom) G.hom :=
    pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd _ _) (by
      rw [← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc,
        pullback.condition])
  have hφ : φ ≫ (a ▷ G).left = pullback.fst (pullback.fst G.hom G.hom) s := by
    refine pullback.hom_ext ?_ ?_
    · simp [φ, a, pullback.condition]
    · simp [φ]
  have h : LineBundleClass.pullback (a ▷ G).left (mumfordClass G c) = 1 := by
    rw [mumfordClass_eq_pairing, LineBundleClass.pullback_pairing, whiskerRight_fst,
      whiskerRight_snd]
    exact hs
  rw [← hφ, ← LineBundleClass.pullback_comp, h, LineBundleClass.pullback_one]

/-- **Translation-invariant classes have trivial Mumford class.** Let `G` be a proper
geometrically integral monoid scheme over a field `K`, for instance an abelian variety. The Mumford
class `m^*c · π^*e^*c · (p₁^*c · p₂^*c)⁻¹` of a line-bundle class `c` on `G` is trivial exactly
when `c` is invariant under translation by every geometric point: for every algebraically closed
field `Ω` over `K` and every `Ω`-point `a` of `G`, the translation `(ω, x) ↦ (ω, a(ω) x)` of
`Spec Ω ×_K G` pulls the pullback of `c` back to itself. -/
theorem mumfordClass_eq_one_iff_forall_pullback_mul_eq [IsProper G.hom]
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
  · -- The seesaw principle is stated for schemes over `Spec K`; give `G.left` the structure
    -- morphism of `G` and transport the hypotheses on `G.hom` to it.
    let : G.left.Over (Spec (.of K)) := ⟨G.hom⟩
    have hG : (G.left ↘ Spec (.of K)) = G.hom := rfl
    have : IsProper (G.left ↘ Spec (.of K)) := hG ▸ ‹IsProper G.hom›
    have : GeometricallyIntegral (G.left ↘ Spec (.of K)) := hG ▸ ‹GeometricallyIntegral G.hom›
    have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
    have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
    have he : η[G].left ≫ (G.left ↘ Spec (.of K)) = 𝟙 _ := by
      rw [hG]
      exact η[G].w.trans Over.tensorUnit_hom
    -- The seesaw principle for the first projection, with the unit as base point of the fibres.
    have key := LineBundleClass.eq_pullback_fst_of_geometrically_fiberwise_trivial
      (S := G.left) (X := G.left) he (mumfordClass G c) (fun Ω _ _ s ↦ by
        have : Subsingleton (LineBundleClass (Over.mk (s ≫ G.hom)).left) :=
          inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of Ω))))
        exact pullback_fst_mumfordClass_eq_one s
          (LineBundleClass.pairing_fst_comp_snd_eq_one_iff.mpr (h Ω _ _)))
    -- The restriction along `x ↦ (x, 1)` is trivial.
    rw [key]
    exact (congrArg _ (pullback_lift_id_unit_mumfordClass G c)).trans
      (LineBundleClass.pullback_one _)

/-- **`K(c)` and geometric points.** Let `G` be a proper geometrically integral group scheme over a
field `K`, for instance an abelian variety. The Mumford class of a line-bundle class `c` on `G` is
trivial, equivalently every point of `G` over every test scheme lies in the kernel `K(c)` of the
Mumford map, exactly when every geometric point of `G` lies in `K(c)`. -/
theorem mumfordClass_eq_one_iff_forall_geometricPoint_mem_pairingKernel {G : Over (Spec (.of K))}
    [GrpObj G] [IsProper G.hom] [GeometricallyIntegral G.hom] {c : LineBundleClass G.left} :
    mumfordClass G c = 1 ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (.of Ω) ⟶ Spec (.of K)) (a : Over.mk t ⟶ G),
      a ∈ LineBundleClass.pairingKernel c (Over.mk t) := by
  refine mumfordClass_eq_one_iff_forall_pullback_mul_eq.trans
    (forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun a ↦ ?_)
  have : Subsingleton (LineBundleClass (Over.mk t).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of Ω))))
  exact LineBundleClass.mem_pairingKernel_iff_of_subsingleton.symm

/-! ### The translation-invariant rigidified Picard functor -/

section PicZero

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G] [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- **`Pic⁰` is invariance under geometric translations.** Let `G` be a proper monoid scheme over
`S` with geometrically integral fibres, for instance an abelian scheme. A rigidified class `ξ` on
`G_T` lies in `Pic⁰(T)` exactly when, for every geometric point `t : Spec Ω ⟶ T`, the restriction
`ξ_t` of `ξ` to the geometric fibre `G_t = Spec Ω ×_S G` is invariant under translation by every
geometric point of `G_t`: for every algebraically closed field `Ω'` over `Ω` and every `Ω'`-point
`b` of `G_t`, the translation `(ω, x) ↦ (ω, b(ω) x)` of `Spec Ω' ×_Ω G_t` fixes the pullback of
`ξ_t`. -/
theorem mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mul_eq {T : Over S}
    {ξ : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    ξ ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left)
        (Ω' : Type u) [Field Ω'] [IsAlgClosed Ω'] (t' : Spec (.of Ω') ⟶ Spec (.of Ω))
        (b : Over.mk t' ⟶ Over.mk (pullback.fst (t ≫ T.hom) G.hom)),
        LineBundleClass.pullback ((fst (Over.mk t') _ ≫ b) * snd (Over.mk t') _).left
            (LineBundleClass.pullback (fiberToBaseChange G.hom t)
              (RigidifiedLineBundleClass.toLineBundleClass ξ)) =
          LineBundleClass.pullback (snd (Over.mk t') _).left
            (LineBundleClass.pullback (fiberToBaseChange G.hom t)
              (RigidifiedLineBundleClass.toLineBundleClass ξ)) := by
  rw [mem_rigidifiedPicardZeroSubgroup_iff]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  -- The geometric fibre is proper and geometrically integral over `Spec Ω`.
  have : IsProper (Over.mk (pullback.fst (t ≫ T.hom) G.hom)).hom :=
    inferInstanceAs (IsProper (pullback.fst (t ≫ T.hom) G.hom))
  have : GeometricallyIntegral (Over.mk (pullback.fst (t ≫ T.hom) G.hom)).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst (t ≫ T.hom) G.hom))
  exact mumfordClass_eq_one_iff_forall_pullback_mul_eq

end PicZero

end TauCeti.GroupScheme
