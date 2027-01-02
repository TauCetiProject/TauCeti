/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Factor
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.AbelianVariety.PointSubgroupClosure
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Kernel
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.KernelPoints
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Complement
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Divisibility
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# Poincaré reducibility

Let `A` be an abelian variety over a field `K` and `i : B ⟶ A` an abelian subvariety, or more
generally a finite homomorphism of abelian varieties. This file constructs an abelian subvariety
`j : C ⟶ A` such that the addition map `B × C ⟶ A` is an isogeny
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod`). In particular
`B` is an isogeny factor of `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenyFactor_of_isFinite`).

Dually, a surjective homomorphism `f : A ⟶ B` has a section up to isogeny, a homomorphism
`s : B ⟶ A` with `f ∘ s = [n]` for some `n ≠ 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_eq_mulBy_of_surjective`), so that `B` is
again an isogeny factor of `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenyFactor_of_surjective`).

It follows that `Hom(A, B) = 0` exactly when `Hom(B, A) = 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.forall_eq_one_comm`), and that in this case a
homomorphism to `A × B` that is surjective onto both factors is surjective
(`TauCeti.AlgebraicGeometry.AbelianVariety.surjective_toSchemeHom_of_forall_eq_one`).

If a homomorphism `f : A ⟶ B` is not finite, then `f ∘ e = f` for an isogeny `e` of `A` of degree
different from one
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isIsogeny_deg_ne_one_comp_eq_self`).

## The proof

Suppose first that `K` is algebraically closed. Let `c` be an ample class on `A`, and let `Z ⊆ A(K)`
be the group of points `a` such that `i^* (t_a^* c · c⁻¹)` is trivial. For every point `a` of `A`
the class `i^* (t_a^* c · c⁻¹)` on `B` is translation-invariant, and hence of the form
`t_b^* (i^* c) · (i^* c)⁻¹` for a point `b` of `B`, as `i^* c` is ample
(`TauCeti.GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass`). So `A(K) = i(B(K)) + Z`. On the
other hand, the inverse image `i⁻¹(Z) ⊆ B(K)` is the group `K(i^* c)(K)`, which is finite. The
complement `C` is the identity component of `Z`, a closed subgroup of `A`: since `C(K)` has finite
index in `Z` and `A(K)` is divisible, `A(K) = i(B(K)) + C(K)`.

Over a general field, the existence of `C` is equivalent to that of a homomorphism `r : A ⟶ B` with
`r ∘ i = [n]` for some `n ≠ 0`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod_iff`). Over an
algebraic closure `L` of `K` there is such a homomorphism `r : A_L ⟶ B_L`. It has finitely many
conjugates under the automorphisms of `L / K`, say `m`, and each of them satisfies the same equation
`r ∘ i = [n]`, because `i` and `[n]` are defined over `K`. Their sum `s` satisfies `s ∘ i = [n m]`
and is fixed by the automorphisms, so it is defined over `K`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_eq_pow_of_baseChange_comp_eq`). The field
`K` need not be perfect.

For a surjective homomorphism `f : A ⟶ B` over an algebraically closed field, a complement of an
abelian subvariety on which `f` vanishes still maps onto `B`. By induction on the dimension there is
an abelian subvariety of `A` which `f` maps to `B` by an isogeny, and a quasi-inverse of that
isogeny is the section. The case of a general field follows by the same sum of conjugates.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1.
* J. S. Milne, *Abelian Varieties* (2022), Proposition 12.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

section Orthogonal

variable {A B : AbelianVariety K} (i : B ⟶ A) (c : LineBundleClass A.toScheme)

/-- The points `a` of `A` such that `t_a^* c · c⁻¹` is trivial on `B`, for a homomorphism
`i : B ⟶ A` and a line-bundle class `c` on `A`. -/
noncomputable def orthogonalPoints : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :=
  (MonoidHom.mk' (fun a ↦ pairing c (toUnit B.toOver ≫ a) (Hom.toOverHom i)) fun a b ↦ by
    rw [MonObj.comp_mul, pairing_mul_left_of_cubeClass_eq_one (cubeClass_eq_one c)]).ker

variable {i c} in
/-- A point `a` lies in `orthogonalPoints i c` exactly when the pairing of `a` with `i` for `c` is
trivial. -/
@[simp]
theorem mem_orthogonalPoints_iff {a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} :
    a ∈ orthogonalPoints i c ↔ pairing c (toUnit B.toOver ≫ a) (Hom.toOverHom i) = 1 :=
  Iff.rfl

variable {i c} in
/-- The quotient of two points lies in `orthogonalPoints i c` exactly when they have the same
pairing with `i` for `c`. -/
theorem div_mem_orthogonalPoints_iff {a a' : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} :
    a / a' ∈ orthogonalPoints i c ↔
      pairing c (toUnit B.toOver ≫ a) (Hom.toOverHom i) =
        pairing c (toUnit B.toOver ≫ a') (Hom.toOverHom i) := by
  rw [orthogonalPoints, MonoidHom.mem_ker, map_div, div_eq_one]
  rfl

variable {i c} in
/-- A point `b` of `B` is orthogonal to `B` in `A` for `c` exactly when it lies in the kernel
`K(i^* c)` of the pairing of the restriction of `c` to `B`. -/
theorem comp_toOverHom_mem_orthogonalPoints_iff {b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver} :
    b ≫ Hom.toOverHom i ∈ orthogonalPoints i c ↔
      b ∈ pairingKernel (LineBundleClass.pullback (Hom.toOverHom i).left c) (𝟙_ _) := by
  rw [mem_orthogonalPoints_iff, mem_pairingKernel_tensorUnit_iff, pairing_pullback,
    Category.assoc, Category.id_comp]

variable {i c} in
/-- The group `orthogonalPoints i c` contains every rational point of its Zariski closure. -/
theorem mem_orthogonalPoints_of_pointValue_mem_closure
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver}
    (hx : Over.pointValue x ∈ closure (Over.pointValue ''
      (orthogonalPoints i c : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)))) :
    x ∈ orthogonalPoints i c := by
  -- The points `a` are those over which the class `⟨pr₁, i ∘ pr₂⟩_c` on `A × B` is trivial.
  let N := pairing c (fst A.toOver B.toOver) (snd A.toOver B.toOver ≫ Hom.toOverHom i)
  have H : IsPullback (fst A.toOver B.toOver).left (snd A.toOver B.toOver).left A.toOver.hom
    B.toOver.hom := IsPullback.of_hasPullback _ _
  have : IsProper (fst A.toOver B.toOver).left := MorphismProperty.of_isPullback H.flip B.isProper
  have : Flat (fst A.toOver B.toOver).left := MorphismProperty.of_isPullback H.flip inferInstance
  have : GeometricallyIntegral (fst A.toOver B.toOver).left :=
    MorphismProperty.of_isPullback H.flip B.geometricallyIntegral
  have key (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : a ∈ orthogonalPoints i c ↔
      Over.pointValue a ∈ {s | LineBundleClass.pullback
        ((fst A.toOver B.toOver).left.fiberι s) N = 1} := by
    refine Iff.trans ?_ (N.pullback_eq_one_iff_pullback_fiberι_eq_one _
      (Over.isPullback_lift_toUnit_comp_id a))
    rw [mem_orthogonalPoints_iff, pullback_pairing, lift_fst, lift_snd_assoc, Category.id_comp]
  refine (key x).mpr (closure_minimal ?_ (isClosed_setOf_pullback_fiberι_eq_one N _) hx)
  rintro _ ⟨a, ha, rfl⟩
  exact (key a).mp ha

variable [IsAlgClosed K]

/-- If the restriction of `c` to `B` is invariant under only finitely many translations by rational
points of `B`, for instance if it is ample, then every rational point of `A` is the sum of a point
of `B` and a point orthogonal to `B`. -/
theorem exists_mul_inv_mem_orthogonalPoints
    [Finite (pairingKernel (LineBundleClass.pullback (Hom.toOverHom i).left c)
      (𝟙_ (Over (Spec (.of K)))))] (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver,
      a * (b ≫ Hom.toOverHom i)⁻¹ ∈ orthogonalPoints i c := by
  obtain ⟨b, hb⟩ := GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass
    (LineBundleClass.pullback (Hom.toOverHom i).left c)
    (GroupScheme.pullback_mem_ker_mumfordClass (Hom.toOverHom i)
      (GroupScheme.pairing_toUnit_comp_id_mem_ker_mumfordClass c a))
  refine ⟨b, ?_⟩
  rw [pairing_pullback, pullback_pairing, Category.id_comp, Category.comp_id, Category.assoc,
    comp_toUnit_assoc] at hb
  rw [← div_eq_mul_inv, div_mem_orthogonalPoints_iff]
  exact hb.symm

end Orthogonal

section Sum

variable {A B C : AbelianVariety K} (i : B ⟶ A) (j : C ⟶ A) [IsAlgClosed K]

/-- Over an algebraically closed field, the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is
finite if `j` is a monomorphism and only finitely many rational points `b` of `B` satisfy
`i b ∈ j (C(K))`. -/
theorem isFinite_toSchemeHom_fst_comp_mul_snd_comp [Mono (Hom.toOverHom j)]
    (h : {b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver |
      ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver,
        c ≫ Hom.toOverHom j = b ≫ Hom.toOverHom i}.Finite) :
    IsFinite (Hom.toSchemeHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j))) := by
  -- A point `x = (b, c)` with `i b + j c = 0` is determined by `b`, as `j` is a monomorphism.
  refine isFinite_toSchemeHom_of_finite_setOf_comp_eq_one _ (Set.Finite.of_injOn
    (f := fun x ↦ x ≫ Hom.toOverHom (prod.fst B C)) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) h)
  · rw [Set.mem_ofPred_eq, comp_toOverHom_fst_comp_mul_snd_comp] at hx
    exact ⟨(x ≫ Hom.toOverHom (prod.snd B C))⁻¹, by
      rw [GrpObj.inv_comp, ← eq_inv_of_mul_eq_one_left hx]⟩
  · rw [Set.mem_ofPred_eq, comp_toOverHom_fst_comp_mul_snd_comp] at hx hy
    have h₁ : x ≫ Hom.toOverHom (prod.fst B C) = y ≫ Hom.toOverHom (prod.fst B C) := hxy
    refine prod.toOver_hom_ext h₁ ?_
    rw [← cancel_mono (Hom.toOverHom j)]
    exact mul_left_cancel ((h₁ ▸ hx).trans hy.symm)

/-- Over an algebraically closed field, the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is
surjective if for some `n ≠ 0` it takes the value `n a` for every rational point `a` of `A`: the
group `A(K)` is divisible. -/
theorem surjective_toSchemeHom_fst_comp_mul_snd_comp {n : ℕ} (hn : n ≠ 0)
    (h : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      ∃ (b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver) (c : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver),
        (b ≫ Hom.toOverHom i) * (c ≫ Hom.toOverHom j) = a ^ n) :
    Surjective (Hom.toSchemeHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j))) := by
  let φ : prod B C ⟶ A := (prod.fst B C ≫ i) * (prod.snd B C ≫ j)
  have := isProper_toSchemeHom φ
  have : LocallyOfFiniteType (Hom.toSchemeHom φ ≫ A.toOver.hom) := inferInstance
  refine ⟨((Hom.toSchemeHom φ).surjective_iff_forall_rationalPoint A.toOver.hom).mpr
    fun p hp ↦ ?_⟩
  obtain ⟨a, ha⟩ := A.exists_pow_eq_of_ne_zero hn (Over.homMk p hp)
  obtain ⟨b, c, hbc⟩ := h a
  let x := CartesianMonoidalCategory.lift b c ≫ eqToHom (prod_toOver B C).symm
  refine ⟨x.left, ?_⟩
  have hx : x ≫ Hom.toOverHom φ = Over.homMk p hp := by
    rw [comp_toOverHom_fst_comp_mul_snd_comp, ← ha, ← hbc]
    simp [x]
  exact congrArg Over.Hom.left hx

end Sum

variable {A B : AbelianVariety K}

/-- Poincaré reducibility over an algebraically closed field. The general case is
`exists_isClosedImmersion_isIsogeny_prod`. -/
private theorem exists_isClosedImmersion_isIsogeny_prod_of_isAlgClosed [IsAlgClosed K] (i : B ⟶ A)
    (hi : IsFinite (Hom.toSchemeHom i)) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A), IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) := by
  obtain ⟨c, hc⟩ := A.exists_isAmple
  let Z := orthogonalPoints i c
  let j := A.pointSubgroupClosureIdentityComponentι Z
  have hj : IsClosedImmersion (Hom.toSchemeHom j) := inferInstance
  have : Mono (Hom.toOverHom j) :=
    Over.mono_of_mono_left (hk := inferInstanceAs (Mono (Hom.toSchemeHom j))) _
  -- The group `K(i^* c)` is finite, as `i^* c` is ample.
  have : IsFinite (Hom.toOverHom i).left := hi
  have : Finite (pairingKernel (LineBundleClass.pullback (Hom.toOverHom i).left c) (𝟙_ _)) :=
    GroupScheme.finite_pairingKernel_of_isRelativelyAmple B.toOver
      ((hc.pullback (Hom.toOverHom i).left).isRelativelyAmple _) (𝟙 _)
  refine ⟨_, j, hj, (isIsogeny_iff _).mpr ⟨?_, ?_⟩⟩
  · -- The points of `B` which `i` maps to `C(K) ⊆ Z` lie in the finite group `K(i^* c)`.
    refine isFinite_toSchemeHom_fst_comp_mul_snd_comp i j ((Set.toFinite (pairingKernel
      (LineBundleClass.pullback (Hom.toOverHom i).left c) (𝟙_ _) : Set _)).subset ?_)
    rintro b ⟨q, hq⟩
    refine comp_toOverHom_mem_orthogonalPoints_iff.mp (hq ▸ ?_)
    exact comp_toOverHom_pointSubgroupClosureIdentityComponentι_mem
      (fun _ ↦ mem_orthogonalPoints_of_pointValue_mem_closure) q
  · -- Every point is in `i(B(K)) + Z`, and a multiple of it is in `i(B(K)) + C(K)`.
    obtain ⟨n, hn, hpow⟩ :=
      A.exists_pos_forall_exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι_eq_pow Z
    refine surjective_toSchemeHom_fst_comp_mul_snd_comp i j hn.ne' fun a ↦ ?_
    obtain ⟨b, hb⟩ := exists_mul_inv_mem_orthogonalPoints i c a
    obtain ⟨r, hr⟩ := hpow _ hb
    exact ⟨b ^ n, r, by rw [hr, MonObj.pow_comp, ← mul_pow, mul_comm a, mul_inv_cancel_left]⟩

/-- A finite homomorphism `i : B ⟶ A` of abelian varieties over a field, for instance the inclusion
of an abelian subvariety, has a retraction up to isogeny: a homomorphism `r : A ⟶ B` with `r ∘ i`
multiplication by an integer `n ≠ 0`. -/
theorem exists_comp_eq_mulBy_of_isFinite (i : B ⟶ A)
    (hi : IsFinite (Hom.toSchemeHom i)) :
    ∃ (r : A ⟶ B) (n : ℤ), n ≠ 0 ∧ i ≫ r = mulBy B n := by
  let L := AlgebraicClosure K
  have hiL : IsFinite (Hom.toSchemeHom (Hom.baseChange i L)) :=
    (baseChange_property_iff i L @IsFinite).mpr
      (MorphismProperty.overPullbackMap _ (Hom.toOverHom i) hi)
  obtain ⟨r, n, hn, hr⟩ := (exists_isClosedImmersion_isIsogeny_prod_iff _).mp
    (exists_isClosedImmersion_isIsogeny_prod_of_isAlgClosed _ hiL)
  obtain ⟨r₀, m, hm, h⟩ := exists_comp_eq_pow_of_baseChange_comp_eq
    (hr.trans (baseChange_mulBy B L n).symm)
  refine ⟨r₀, n * m, mul_ne_zero hn (Nat.cast_ne_zero.mpr hm), ?_⟩
  rw [h, mulBy_eq_zpow, mulBy_eq_zpow, zpow_mul, zpow_natCast]

/-- **Poincaré reducibility.** Let `i : B ⟶ A` be a homomorphism of abelian varieties over a field
whose underlying morphism is finite, for instance the inclusion of an abelian subvariety. There is
an abelian subvariety `j : C ⟶ A` such that the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is
an isogeny. -/
theorem exists_isClosedImmersion_isIsogeny_prod (i : B ⟶ A)
    (hi : IsFinite (Hom.toSchemeHom i)) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A), IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) :=
  (exists_isClosedImmersion_isIsogeny_prod_iff i).mpr (exists_comp_eq_mulBy_of_isFinite i hi)

/-- The case of an algebraically closed field of `exists_comp_eq_mulBy_of_surjective`. -/
private theorem exists_comp_eq_mulBy_of_surjective_of_isAlgClosed [IsAlgClosed K] (f : A ⟶ B)
    [Surjective (Hom.toSchemeHom f)] : ∃ (s : B ⟶ A) (n : ℤ), n ≠ 0 ∧ s ≫ f = mulBy B n := by
  induction hd : A.dim using WellFoundedLT.induction generalizing A with
  | _ d ih =>
  by_cases hfin : IsFinite (Hom.toSchemeHom f)
  · -- A finite `f` is an isogeny.
    have hf : IsIsogeny f := (isIsogeny_iff f).mpr ⟨hfin, inferInstance⟩
    obtain ⟨s, -, hs⟩ := hf.exists_comp_eq_mulBy_deg
    exact ⟨s, _, Int.natCast_ne_zero.mpr (deg_pos hf).ne', hs⟩
  · -- Otherwise `f` vanishes on some `C ≠ 0`, and is still surjective on a complement `D` of `C`.
    obtain ⟨C, j, hj, hC, hjf⟩ := exists_isClosedImmersion_comp_eq_one_of_not_isFinite f hfin
    obtain ⟨D, k, -, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod j inferInstance
    have h : ((prod.fst C D ≫ j) * (prod.snd C D ≫ k)) ≫ f = prod.snd C D ≫ k ≫ f := by
      rw [Hom.mul_comp, Category.assoc, Category.assoc, hjf, Hom.comp_one, _root_.one_mul]
    have : Surjective (Hom.toSchemeHom (k ≫ f)) := by
      have := hφ.surjective
      have hs : Surjective (Hom.toSchemeHom (((prod.fst C D ≫ j) * (prod.snd C D ≫ k)) ≫ f)) := by
        rw [Hom.toSchemeHom_comp]
        infer_instance
      rw [h, Hom.toSchemeHom_comp] at hs
      exact .of_comp (Hom.toSchemeHom (prod.snd C D)) _
    obtain ⟨s, n, hn, hs⟩ := ih _ ((dim_lt_dim_prod_right hC D).trans_eq (hφ.dim_eq.trans hd))
      (k ≫ f) rfl
    exact ⟨s ≫ k, n, hn, by rw [Category.assoc, hs]⟩

/-- A surjective homomorphism `f : A ⟶ B` of abelian varieties over a field has a section up to
isogeny: a homomorphism `s : B ⟶ A` with `f ∘ s` multiplication by an integer `n ≠ 0`. -/
theorem exists_comp_eq_mulBy_of_surjective (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] :
    ∃ (s : B ⟶ A) (n : ℤ), n ≠ 0 ∧ s ≫ f = mulBy B n := by
  let L := AlgebraicClosure K
  have : Surjective (Hom.toSchemeHom (Hom.baseChange f L)) :=
    (baseChange_property_iff f L @Surjective).mpr
      (MorphismProperty.overPullbackMap _ (Hom.toOverHom f) ‹_›)
  obtain ⟨s, n, hn, hs⟩ := exists_comp_eq_mulBy_of_surjective_of_isAlgClosed (Hom.baseChange f L)
  obtain ⟨s₀, m, hm, h⟩ := exists_comp_eq_pow_of_comp_baseChange_eq
    (hs.trans (baseChange_mulBy B L n).symm)
  refine ⟨s₀, n * m, mul_ne_zero hn (Nat.cast_ne_zero.mpr hm), ?_⟩
  rw [h, mulBy_eq_zpow, mulBy_eq_zpow, zpow_mul, zpow_natCast]

/-- An abelian variety `B` with a finite homomorphism to an abelian variety `A` over a field, for
instance an abelian subvariety of `A`, is an isogeny factor of `A`. -/
theorem isIsogenyFactor_of_isFinite (i : B ⟶ A)
    (hi : IsFinite (Hom.toSchemeHom i)) : IsIsogenyFactor B A := by
  obtain ⟨C, j, -, h⟩ := exists_isClosedImmersion_isIsogeny_prod i hi
  exact h.isIsogenyFactor_of_prod

/-- The target `B` of a surjective homomorphism `A ⟶ B` of abelian varieties over a field is an
isogeny factor of `A`. -/
theorem isIsogenyFactor_of_surjective (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] :
    IsIsogenyFactor B A := by
  obtain ⟨s, n, hn, h⟩ := exists_comp_eq_mulBy_of_surjective f
  obtain ⟨C, j, -, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod_of_comp_eq_mulBy hn h
  exact hφ.isIsogenyFactor_of_prod

/-! ### Pairs of abelian varieties without nonzero homomorphisms -/

/-- If every homomorphism `A ⟶ B` is zero, then so is every homomorphism `B ⟶ A`. -/
private theorem eq_one_of_forall_eq_one (h : ∀ f : A ⟶ B, f = 1) (g : B ⟶ A) : g = 1 := by
  -- The image `I` of `g` has a retraction `r : A ⟶ I` and a section `s : I ⟶ B` up to isogeny.
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite (imageι g) inferInstance
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (toImage g)
  have hI : (image g).dim = 0 := by
    by_contra hI
    refine mulBy_ne_one hI (mul_ne_zero hm hn) ?_
    rw [mulBy_mul, ← hr, ← hs, Category.assoc, ← Category.assoc r, h (r ≫ s), Hom.one_comp,
      Hom.comp_one]
  have hι : imageι g = 1 := ((isZero_iff_dim_eq_zero _).mpr hI).eq_of_src _ _
  exact (toImage_imageι g).symm.trans (by rw [hι, Hom.comp_one])

/-- There is no nonzero homomorphism `A ⟶ B` exactly when there is none `B ⟶ A`. -/
theorem forall_eq_one_comm : (∀ f : A ⟶ B, f = 1) ↔ ∀ g : B ⟶ A, g = 1 :=
  ⟨eq_one_of_forall_eq_one, eq_one_of_forall_eq_one⟩

/-- If every homomorphism `S ⟶ T` is zero, then a homomorphism to `S × T` that is surjective onto
both factors is surjective. -/
theorem surjective_toSchemeHom_of_forall_eq_one {S T : AbelianVariety K} (hST : ∀ f : S ⟶ T, f = 1)
    (i : B ⟶ S.prod T) [Surjective (Hom.toSchemeHom (i ≫ prod.fst S T))]
    [Surjective (Hom.toSchemeHom (i ≫ prod.snd S T))] : Surjective (Hom.toSchemeHom i) := by
  have hTS : ∀ f : T ⟶ S, f = 1 := forall_eq_one_comm.mp hST
  -- Sections `s` and `t` up to isogeny of the two components give a homomorphism `S × T ⟶ B`
  -- whose composition with `i` is `[m] × [n]`.
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (i ≫ prod.fst S T)
  obtain ⟨t, n, hn, ht⟩ := exists_comp_eq_mulBy_of_surjective (i ≫ prod.snd S T)
  have hcomp : ((prod.fst S T ≫ s) * (prod.snd S T ≫ t)) ≫ i =
      prod.lift (prod.fst S T ≫ mulBy S m) (prod.snd S T ≫ mulBy T n) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, Hom.mul_comp, Category.assoc, Category.assoc, hs,
        hTS (t ≫ _), Hom.comp_one, _root_.mul_one]
    · rw [prod.lift_snd, Category.assoc, Hom.mul_comp, Category.assoc, Category.assoc, ht,
        hST (s ≫ _), Hom.comp_one, _root_.one_mul]
  have hiso : IsIsogeny (((prod.fst S T ≫ s) * (prod.snd S T ≫ t)) ≫ i) := by
    rw [hcomp, ← cartesianMonoidalCategory_tensorHom]
    exact (isIsogeny_mulBy S hm).tensorHom (isIsogeny_mulBy T hn)
  have := hiso.surjective
  rw [Hom.toSchemeHom_comp] at this
  exact Surjective.of_comp (Hom.toSchemeHom ((prod.fst S T ≫ s) * (prod.snd S T ≫ t))) _

/-! ### Isogenies fixing a homomorphism -/

/-- If `f : A ⟶ B` is not finite, there is an endomorphism `v ≠ 0` of `A` with `f ∘ v = 0` and
`v² = n v`, where `n` can be taken with `|1 + n| ≥ 2`. -/
private theorem exists_comp_eq_one_and_comp_self_eq (f : A ⟶ B)
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) :
    ∃ (v : A ⟶ A) (n : ℤ), 2 ≤ (1 + n).natAbs ∧ v ≠ 1 ∧ v ≫ f = 1 ∧ v ≫ v = v ≫ mulBy A n := by
  let p := toImage f
  have hp : p ≫ imageι f = f := toImage_imageι f
  -- `s` is a section of `p : A ⟶ f(A)` up to multiplication by `n`, and `v = 3 n - 3 s ∘ p`.
  obtain ⟨s, n, hn, hs⟩ := exists_comp_eq_mulBy_of_surjective p
  have hs' : (mulBy _ 3 ≫ s) ≫ p = mulBy _ (3 * n) := by
    rw [Category.assoc, hs, mulBy_mul, mulBy_comp]
  have hv : (mulBy A (3 * n) / (p ≫ mulBy _ 3 ≫ s)) ≫ p = 1 := by
    rw [Hom.div_comp, Category.assoc, hs', mulBy_comp, div_self']
  refine ⟨mulBy A (3 * n) / (p ≫ mulBy _ 3 ≫ s), 3 * n, by lia, fun h ↦ hf ?_, ?_, ?_⟩
  · -- If `v = 0`, then `p` is an isogeny, so `f`, its composite with a closed immersion, is finite.
    have h₁ : IsIsogeny (p ≫ mulBy _ 3 ≫ s) :=
      div_eq_one.mp h ▸ isIsogeny_mulBy A (mul_ne_zero three_ne_zero hn)
    have h₂ : IsIsogeny p := ((isIsogeny_comp_iff _ _ (dim_le_of_surjective p)).mp h₁).1
    have := h₂.isFinite
    rw [← hp, Hom.toSchemeHom_comp]
    infer_instance
  · simpa only [Category.assoc, hp, Hom.one_comp] using congrArg (· ≫ imageι f) hv
  · rw [Hom.comp_div, reassoc_of% hv, Hom.one_comp, div_one]

/-- If `v ≠ 0` is an endomorphism of an abelian variety with `v² = n v` and `|1 + n| ≥ 2`, then
`1 + v` is an isogeny of degree different from one. -/
private theorem isIsogeny_id_mul_and_deg_ne_one {v : A ⟶ A} {n : ℤ} (hn : 2 ≤ (1 + n).natAbs)
    (hv₁ : v ≠ 1) (hv : v ≫ v = v ≫ mulBy A n) :
    IsIsogeny (𝟙 A * v) ∧ deg (𝟙 A * v) ≠ 1 := by
  have hadd {X : AbelianVariety K} (u : A ⟶ X) : u ≫ mulBy X (1 + n) = u * u ≫ mulBy X n := by
    rw [mulBy_add, mulBy_one, Hom.comp_mul, Category.comp_id]
  refine ⟨?_, fun h ↦ hv₁ ?_⟩
  · -- `(1 + v) (1 + n - v) = 1 + n`.
    have h : (𝟙 A * v) ≫ (mulBy A (1 + n) / v) = mulBy A (1 + n) := by
      simp only [Hom.mul_comp, Category.id_comp, Hom.comp_div, hv, hadd v, mul_div_cancel_right]
    exact ((isIsogeny_comp_iff _ _ le_rfl).mp (h ▸ isIsogeny_mulBy A (by lia))).1
  -- On the image `C` of `v` the endomorphism `1 + v` is multiplication by `1 + n`.
  let j := imageι v
  have hj : j ≫ (𝟙 A * v) = mulBy (image v) (1 + n) ≫ j := by
    have : Epi (Hom.toSchemeHom (toImage v)) := Flat.epi_of_flat_of_surjective _
    have hcomp : toImage v ≫ j ≫ (𝟙 A * v) = toImage v ≫ mulBy (image v) (1 + n) ≫ j := by
      simp only [j, mulBy_comp, reassoc_of% toImage_imageι v, toImage_imageι, Hom.comp_mul,
        Category.comp_id, hv, hadd]
    refine Hom.ext ((cancel_epi (Hom.toSchemeHom (toImage v))).mp ?_)
    simpa only [Hom.toSchemeHom_comp] using congrArg Hom.toSchemeHom hcomp
  -- If `1 + v` is an isomorphism, so is this multiplication, and then `C = 0`.
  have : IsIso (𝟙 A * v) := (deg_eq_one_iff _).mp h
  have hj' : IsClosedImmersion
      (Hom.toSchemeHom (mulBy (image v) (1 + n)) ≫ Hom.toSchemeHom j) := by
    rw [← Hom.toSchemeHom_comp, ← hj, Hom.toSchemeHom_comp]
    infer_instance
  have : IsClosedImmersion (Hom.toSchemeHom (mulBy (image v) (1 + n))) :=
    .of_comp _ (Hom.toSchemeHom j)
  have : IsIso (mulBy (image v) (1 + n)) := by
    by_contra hne
    exact (dim_lt_of_isClosedImmersion_of_not_isIso _ hne).false
  have hdeg := (deg_eq_one_iff _).mpr this
  obtain ⟨d, hd⟩ := (image v).toOver.hom.exists_topologicalKrullDim_eq_natCast
  rw [deg_mulBy_of_dim_eq _ hd, Nat.pow_eq_one] at hdeg
  have hd₀ : (image v).dim = 0 := by
    obtain rfl : d = 0 := by lia
    exact_mod_cast hd
  rw [← toImage_imageι v, ((isZero_iff_dim_eq_zero _).mpr hd₀).eq_of_src (imageι v) 1, Hom.comp_one]

/-- If a homomorphism `f : A ⟶ B` of abelian varieties is not finite, then `f ∘ e = f` for an
isogeny `e` of `A` whose degree is not one. -/
theorem exists_isIsogeny_deg_ne_one_comp_eq_self (f : A ⟶ B)
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) : ∃ e : A ⟶ A, IsIsogeny e ∧ deg e ≠ 1 ∧ e ≫ f = f := by
  obtain ⟨v, n, hn, hv₁, hvf, hv⟩ := exists_comp_eq_one_and_comp_self_eq f hf
  obtain ⟨he, hdeg⟩ := isIsogeny_id_mul_and_deg_ne_one hn hv₁ hv
  exact ⟨_, he, hdeg, by rw [Hom.mul_comp, hvf, Category.id_comp, _root_.mul_one]⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
