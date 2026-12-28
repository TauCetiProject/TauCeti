/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Group.Abelian
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Acyclic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Vanishing
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# An ample class generates the translation-invariant classes

Let `G` be a proper geometrically integral group scheme over an algebraically closed field `K`,
that is, an abelian variety, and let `c` be the class of an ample line bundle on `G`. This file
proves that every translation-invariant line-bundle class `d` on `G` has the form `t_a^* c · c⁻¹`
for a `K`-point `a` of `G`
(`TauCeti.GroupScheme.exists_pullback_mulLeft_mul_inv_eq_of_isAmple`). Here `d` is
translation-invariant if it is fixed by all the translations by `K`-points, equivalently if it lies
in the kernel of the Mumford correspondence `mumfordClass G`; the statement for that kernel is
`TauCeti.GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass`. In other words, the Mumford map
`a ↦ t_a^* c · c⁻¹` of an ample class is surjective from `G(K)` onto `Pic⁰(G)`.

## The proof

This is Mumford's proof, with the Leray spectral sequences replaced by an argument with the
Mayer-Vietoris sequence. Suppose that `d` is not of the form `t_a^* c · c⁻¹`, and consider the class
`N = m^* c · p₁^* c⁻¹ · p₂^* (c⁻¹ · d⁻¹)` on `G × G`, up to a normalization. Its restriction to
`{a} × G` is `t_a^* c · c⁻¹ · d⁻¹`, a nontrivial translation-invariant class, all of whose
cohomology vanishes (`TauCeti.GroupScheme.subsingleton_cohomology_of_mem_ker_mumfordClass`). Hence
`H^*(G × G, N) = 0`. Its restriction to `G × {b}` is `t_b^* c · c⁻¹`, which is again acyclic unless
`b` lies in the finite group `K(c)(K)`. A family with vanishing cohomology cannot fail to be
acyclic on finitely many closed fibres only
(`AlgebraicGeometry.Scheme.Hom.subsingleton_cohomology_fiber_of_finite`), so `N` is acyclic on
`G × {1}` as well. But there it is trivial, and `H⁰(G, 𝒪_G) ≠ 0`.

## References

* D. Mumford, *Abelian Varieties*, §8, Theorem 1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.GroupScheme

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G] [IsProper G.hom]
  [GeometricallyIntegral G.hom]

/-- The class `t_a^* c · c⁻¹`, normalized along the unit, lies in the kernel of the Mumford
correspondence. -/
theorem pairing_toUnit_comp_id_mem_ker_mumfordClass (c : LineBundleClass G.left)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    pairing c (toUnit G ≫ a) (𝟙 G) ∈ (mumfordClass G).ker := by
  have h (e : LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :
      mumfordClass G (LineBundleClass.pullback (toUnit G).left e) = 1 := by
    rw [Over.toUnit_left]
    exact mumfordClass_pullback_hom G e
  rw [pairing_toUnit_comp_id, MonoidHom.mem_ker, map_mul, map_mul, map_inv, h, _root_.mul_one,
    leftTranslation_hom, mumfordClass_pullback_mulLeft_of_cubeClass_eq_one G (cubeClass_eq_one c),
    mul_inv_cancel]

/-- The classes `t_a^* c · c⁻¹` pulled back to the slices of a product: if the restriction of the
line bundle `L` to a slice is nontrivial and lies in the kernel of the Mumford correspondence, then
`L` is acyclic on the corresponding fibre. -/
private lemma subsingleton_cohomology_fiber_of_isPullback {X S : Scheme.{u}} {f : X ⟶ S}
    [IsProper f] {j : G.left ⟶ X} {b : Spec (.of K) ⟶ S} (H : IsPullback j G.hom f b)
    (L : InvertibleSheaf X)
    (hL : LineBundleClass.pullback j (LineBundleClass.mk L) ∈ (mumfordClass G).ker)
    (hne : LineBundleClass.pullback j (LineBundleClass.mk L) ≠ 1) (x : Spec (.of K)) (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (b x))).obj L.obj) n) := by
  rw [H.subsingleton_cohomology_fiber_iff_of_field L.obj n x]
  rw [LineBundleClass.pullback_mk] at hL hne
  have := subsingleton_cohomology_of_mem_ker_mumfordClass hL hne n
  rwa [InvertibleSheaf.pullback_obj_obj] at this

section Slices

omit [IsProper G.hom] [GeometricallyIntegral G.hom]

/-- The restriction of the class `⟨p₁, p₂⟩_c · p₂^* e` on `G × G` to the slice `{a} × G`. -/
private lemma pullback_lift_toUnit_comp_id (c e : LineBundleClass G.left)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    LineBundleClass.pullback (lift (toUnit G ≫ a) (𝟙 G)).left
      (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e) =
        pairing c (toUnit G ≫ a) (𝟙 G) * e := by
  rw [LineBundleClass.pullback_mul, pullback_pairing, LineBundleClass.pullback_comp,
    ← Over.comp_left, lift_fst, lift_snd, Over.id_left, LineBundleClass.pullback_id]

/-- The restriction of the class `⟨p₁, p₂⟩_c · p₂^* e` on `G × G` to the slice `G × {b}`. -/
private lemma pullback_lift_id_toUnit_comp [IsCommMonObj G] (c e : LineBundleClass G.left)
    (b : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    LineBundleClass.pullback (lift (𝟙 G) (toUnit G ≫ b)).left
      (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left e) =
        pairing c (toUnit G ≫ b) (𝟙 G) := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  rw [LineBundleClass.pullback_mul, pullback_pairing, LineBundleClass.pullback_comp,
    ← Over.comp_left, lift_fst, lift_snd, Over.comp_left, ← LineBundleClass.pullback_comp,
    Subsingleton.elim (LineBundleClass.pullback b.left e) 1, LineBundleClass.pullback_one,
    _root_.mul_one, pairing_comm]

end Slices

variable [IsAlgClosed K]

/-- If `d` lies in the kernel of the Mumford correspondence but is not of the form
`t_a^* c · c⁻¹`, normalized along the unit, then the line bundle on `G × G` of class
`⟨p₁, p₂⟩_c · p₂^* d⁻¹` is acyclic on all the fibres of the first projection, so it has no
cohomology. -/
private lemma subsingleton_cohomology_of_forall_pairing_ne {c d : LineBundleClass G.left}
    (hd : d ∈ (mumfordClass G).ker)
    (hne : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ G, pairing c (toUnit G ≫ a) (𝟙 G) ≠ d)
    {L : InvertibleSheaf (G ⊗ G).left} (hL : LineBundleClass.mk L =
      pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left d⁻¹) (n : ℕ) :
    Subsingleton (Cohomology L.obj n) := by
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have H : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  have : IsProper (fst G G).left := MorphismProperty.of_isPullback H.flip ‹_›
  have : Flat (fst G G).left := MorphismProperty.of_isPullback H.flip inferInstance
  have hflat := fun x ↦ L.obj.flat_stalk_over_target (fst G G).left x
  have hfib (s : G.left) (n : ℕ) : Subsingleton (Cohomology
      ((Scheme.Modules.pullback ((fst G G).left.fiberι s)).obj L.obj) n) := by
    refine (fst G G).left.subsingleton_cohomology_fiber_of_notMem L.obj hflat
      Set.finite_empty (fun s hs _ ↦ ?_) (Set.notMem_empty s)
    rw [← RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)]
    refine subsingleton_cohomology_fiber_of_isPullback
      (Over.isPullback_lift_toUnit_comp_id (RationalPoint.pointOfClosedPoint s hs)) L ?_ ?_ _ n
    · rw [hL, pullback_lift_toUnit_comp_id]
      exact mul_mem (pairing_toUnit_comp_id_mem_ker_mumfordClass c _) (inv_mem hd)
    · rw [hL, pullback_lift_toUnit_comp_id, Ne, mul_inv_eq_one]
      exact hne _
  have h : Subsingleton (cohomologyOn L.obj n ⊤) :=
    (fst G G).left.subsingleton_cohomologyOn_preimage L.obj
      (W := ⊤) isCompact_univ (fun x _ ↦ hflat x) (fun s _ ↦ hfib s) n
  exact (cohomologyOnTopIso L.obj n).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

/-- **An ample class generates the kernel of the Mumford correspondence** (Mumford, §8, Theorem 1).
Let `c` be an ample class on a proper geometrically integral group scheme `G` over an algebraically
closed field `K`. Every class `d` in the kernel of the Mumford correspondence is the normalized
class `t_a^* c · c⁻¹` of a `K`-point `a` of `G`. -/
theorem exists_pairing_eq_of_mem_ker_mumfordClass {c d : LineBundleClass G.left} (hc : c.IsAmple)
    (hd : d ∈ (mumfordClass G).ker) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ G, pairing c (toUnit G ≫ a) (𝟙 G) = d := by
  by_contra! hne
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have H : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  have : IsProper (snd G G).left := MorphismProperty.of_isPullback H ‹_›
  have : Flat (snd G G).left := MorphismProperty.of_isPullback H inferInstance
  have : IsCommMonObj G := isCommMonObj_of_isProper_of_geometricallyIntegral G
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective
    (pairing c (fst G G) (snd G G) * LineBundleClass.pullback (snd G G).left d⁻¹)
  -- `L` is acyclic on the slices `G × {b}` for `b` outside the finite group `K(c)(K)`.
  have : Finite (pairingKernel c (𝟙_ (Over (Spec (.of K))))) := finite_pairingKernel_of_isAmple G hc
  let F : Set G.left := Set.range fun b : pairingKernel c (𝟙_ (Over (Spec (.of K)))) ↦
    b.val.left (IsLocalRing.closedPoint K)
  have hfib := (snd G G).left.subsingleton_cohomology_fiber_of_finite L.obj
    (fun x ↦ L.obj.flat_stalk_over_target _ x)
    (subsingleton_cohomology_of_forall_pairing_ne hd hne hL)
    (Set.finite_range _ : F.Finite) (fun s hs hsF n ↦ by
      have hp := RationalPoint.pointOfClosedPoint_apply s hs (IsLocalRing.closedPoint K)
      rw [← hp]
      refine subsingleton_cohomology_fiber_of_isPullback
        (Over.isPullback_lift_id_toUnit_comp (RationalPoint.pointOfClosedPoint s hs)) L ?_ ?_ _ n
      · rw [hL, pullback_lift_id_toUnit_comp]
        exact pairing_toUnit_comp_id_mem_ker_mumfordClass c _
      · rw [hL, pullback_lift_id_toUnit_comp]
        exact fun h ↦ hsF ⟨⟨_, mem_pairingKernel_tensorUnit_iff.mpr h⟩, hp⟩)
  -- So `L` is acyclic on `G × {1}`, where it is trivial: a contradiction.
  have h₀ := ((Over.isPullback_lift_id_toUnit_comp
    (1 : 𝟙_ (Over (Spec (.of K))) ⟶ G)).subsingleton_cohomology_fiber_iff_of_field L.obj 0
      (IsLocalRing.closedPoint K)).mp (hfib _ 0)
  have h₁ := pullback_lift_id_toUnit_comp c d⁻¹ 1
  rw [← hL, MonObj.comp_one, pairing_one_left, LineBundleClass.pullback_mk, mk_eq_one_iff,
    InvertibleSheaf.pullback_obj_obj] at h₁
  obtain ⟨e⟩ := h₁
  have : Nontrivial (Cohomology (InvertibleSheaf.trivial G.left).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(G.left, ⊤)) (by simp)
  exact not_subsingleton _ ((subsingleton_cohomology_congr
    (e ≪≫ (InvertibleSheaf.trivialObjIsoUnit G.left).symm) 0).mp h₀)

/-- **An ample class generates the translation-invariant classes** (Mumford, §8, Theorem 1). Let `c`
be an ample class on a proper geometrically integral group scheme `G` over an algebraically closed
field `K`, for instance on an abelian variety. If the class `d` is invariant under translation by
every `K`-point of `G`, then `d = t_a^* c · c⁻¹` for some `K`-point `a`. -/
theorem exists_pullback_mulLeft_mul_inv_eq_of_isAmple {c d : LineBundleClass G.left}
    (hc : c.IsAmple) (hd : ∀ z : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      LineBundleClass.pullback (TauCeti.MonObj.mulLeft z).left d = d) :
    ∃ a : 𝟙_ (Over (Spec (.of K))) ⟶ G,
      LineBundleClass.pullback (TauCeti.MonObj.mulLeft a).left c * c⁻¹ = d := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  obtain ⟨a, ha⟩ := exists_pairing_eq_of_mem_ker_mumfordClass hc
    (MonoidHom.mem_ker.mpr (mumfordClass_eq_one_iff_forall_pullback_mulLeft.mpr hd))
  refine ⟨a, ?_⟩
  rwa [pairing_toUnit_comp_id, Subsingleton.elim ((LineBundleClass.pullback a.left c)⁻¹ * _) 1,
    LineBundleClass.pullback_one, _root_.mul_one, leftTranslation_hom] at ha

end TauCeti.GroupScheme
