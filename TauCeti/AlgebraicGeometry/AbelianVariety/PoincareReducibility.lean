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
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Complement
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.PairingKernel
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Surjective
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# Poincaré reducibility

Let `A` be an abelian variety over a field `K` and `i : B ⟶ A` an abelian subvariety, or more
generally a finite homomorphism of abelian varieties. This file constructs an abelian subvariety
`j : C ⟶ A` such that the addition map `B × C ⟶ A` is an isogeny
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isClosedImmersion_isIsogeny_prod`). In particular
`B` is an isogeny factor of `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogenyFactor_of_isFinite`).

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

variable {c} in
/-- For an ample class `c`, every rational point of `A` is the sum of a point of `B` and a point
orthogonal to `B`. -/
theorem exists_mul_inv_mem_orthogonalPoints [IsAffineHom (Hom.toSchemeHom i)]
    (hc : c.IsAmple) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    ∃ b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver,
      a * (b ≫ Hom.toOverHom i)⁻¹ ∈ orthogonalPoints i c := by
  have : IsAffineHom (Hom.toOverHom i).left := ‹_›
  obtain ⟨b, hb⟩ := GroupScheme.exists_pairing_eq_of_mem_ker_mumfordClass
    (hc.pullback (Hom.toOverHom i).left)
    (GroupScheme.pullback_mem_ker_mumfordClass (Hom.toOverHom i)
      (GroupScheme.pairing_toUnit_comp_id_mem_ker_mumfordClass c a))
  refine ⟨b, ?_⟩
  rw [pairing_pullback, pullback_pairing, Category.id_comp, Category.comp_id, Category.assoc,
    comp_toUnit_assoc] at hb
  rw [← div_eq_mul_inv, div_mem_orthogonalPoints_iff]
  exact hb.symm

end Orthogonal

section Sum

variable {A B C : AbelianVariety K} (i : B ⟶ A) (j : C ⟶ A)

/-- The addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, on points. -/
private lemma comp_toOverHom_fst_comp_mul_snd_comp {T : Over (Spec (.of K))}
    (x : T ⟶ (prod B C).toOver) :
    x ≫ Hom.toOverHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)) =
      ((x ≫ Hom.toOverHom (prod.fst B C)) ≫ Hom.toOverHom i) *
        ((x ≫ Hom.toOverHom (prod.snd B C)) ≫ Hom.toOverHom j) := by
  simp only [Hom.toOverHom_mul, Hom.toOverHom_comp, MonObj.comp_mul, Category.assoc]

/-- Over a separably closed field, the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is
finite if `j` is finite, for instance a closed immersion, and only finitely many rational points `b`
of `B` satisfy `i b ∈ j (C(K))`. -/
theorem isFinite_toSchemeHom_fst_comp_mul_snd_comp [IsSepClosed K] [IsFinite (Hom.toSchemeHom j)]
    (h : {b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver |
      ∃ c : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver,
        c ≫ Hom.toOverHom j = b ≫ Hom.toOverHom i}.Finite) :
    IsFinite (Hom.toSchemeHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j))) := by
  let T := 𝟙_ (Over (Spec (.of K)))
  -- It suffices that the kernel has finitely many points.
  refine isFinite_toSchemeHom_of_finite_ker _ ?_
  have hbc (y : (IsMonHom.monoidHom (Hom.toOverHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j)))
      T).ker) : (y.val ≫ Hom.toOverHom (prod.snd B C)) ≫ Hom.toOverHom j =
        ((y.val ≫ Hom.toOverHom (prod.fst B C)) ≫ Hom.toOverHom i)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← comp_toOverHom_fst_comp_mul_snd_comp]
    simpa using MonoidHom.mem_ker.mp y.property
  have := h.to_subtype
  have : IsFinite (Hom.toOverHom j).left := ‹IsFinite (Hom.toSchemeHom j)›
  -- The first component of a point of the kernel is one of finitely many points `b`, and the second
  -- one lies in the fibre of `j` over `(i b)⁻¹`, which is finite.
  refine Finite.of_injective (β := Σ b : {b : T ⟶ B.toOver |
      ∃ c : T ⟶ C.toOver, c ≫ Hom.toOverHom j = b ≫ Hom.toOverHom i},
      {c : T ⟶ C.toOver // c ≫ Hom.toOverHom j = (b.val ≫ Hom.toOverHom i)⁻¹})
    (fun y ↦ ⟨⟨y.val ≫ Hom.toOverHom (prod.fst B C), (y.val ≫ Hom.toOverHom (prod.snd B C))⁻¹, ?_⟩,
      y.val ≫ Hom.toOverHom (prod.snd B C), hbc y⟩) fun y y' hy ↦ Subtype.ext ?_
  · rw [GrpObj.inv_comp, hbc y, inv_inv]
  · rw [← cancel_mono (eqToHom (prod_toOver B C))]
    ext1
    · simpa using congr(($hy).1.val)
    · simpa using congr(($hy).2.val)

/-- Over a separably closed field, the addition map `B × C ⟶ A`, `(b, c) ↦ i b + j c`, is surjective
if for some `n ≠ 0` it takes the value `n a` for every rational point `a` of `A`: the points `n a`
are dense in `A`, as `[n]` is surjective and the rational points are dense. -/
theorem surjective_toSchemeHom_fst_comp_mul_snd_comp [IsSepClosed K] {n : ℕ} (hn : n ≠ 0)
    (h : ∀ a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      ∃ (b : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver) (c : 𝟙_ (Over (Spec (.of K))) ⟶ C.toOver),
        (b ≫ Hom.toOverHom i) * (c ≫ Hom.toOverHom j) = a ^ n) :
    Surjective (Hom.toSchemeHom ((prod.fst B C ≫ i) * (prod.snd B C ≫ j))) := by
  let φ : prod B C ⟶ A := (prod.fst B C ≫ i) * (prod.snd B C ≫ j)
  have := isProper_toSchemeHom φ
  have hs : Surjective (Hom.toSchemeHom (mulBy A n)) :=
    (isIsogeny_mulBy A (Int.natCast_ne_zero.mpr hn)).surjective
  have hd := (Hom.toSchemeHom (mulBy A n)).surjective.denseRange.comp
    (Scheme.Hom.denseRange_rationalSections A.toOver.hom) (Hom.toSchemeHom (mulBy A n)).continuous
  -- The image is closed, so it suffices that it contains the dense set of the points `n a`.
  refine ⟨Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← hd.closure_range]
  refine closure_minimal ?_ (Hom.toSchemeHom φ).isClosedMap.isClosed_range
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨b, c, hbc⟩ := h (Over.homMk p hp)
  let x := CartesianMonoidalCategory.lift b c ≫ eqToHom (prod_toOver B C).symm
  have hx : x ≫ Hom.toOverHom φ = Over.homMk p hp ≫ Hom.toOverHom (mulBy A n) := by
    rw [comp_toOverHom_fst_comp_mul_snd_comp, comp_toOverHom_mulBy, zpow_natCast, ← hbc]
    simp [x]
  exact ⟨x.left (default : Spec (.of K)), congrArg (fun q ↦ q.left (default : Spec (.of K))) hx⟩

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
  refine ⟨_, j, hj, (isIsogeny_iff _).mpr ⟨?_, ?_⟩⟩
  · -- The points of `B` which `i` maps to `C(K) ⊆ Z` lie in the finite group `K(i^* c)`.
    have : IsFinite (Hom.toOverHom i).left := hi
    have := GroupScheme.finite_pairingKernel_of_isAmple B.toOver
      (hc.pullback (Hom.toOverHom i).left)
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
    obtain ⟨b, hb⟩ := exists_mul_inv_mem_orthogonalPoints i hc a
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
    (isFinite_toSchemeHom_baseChange_iff i L).mpr hi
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

/-- An abelian variety `B` with a finite homomorphism to an abelian variety `A` over a field, for
instance an abelian subvariety of `A`, is an isogeny factor of `A`. -/
theorem isIsogenyFactor_of_isFinite (i : B ⟶ A)
    (hi : IsFinite (Hom.toSchemeHom i)) : IsIsogenyFactor B A := by
  obtain ⟨C, j, -, h⟩ := exists_isClosedImmersion_isIsogeny_prod i hi
  exact h.isIsogenyFactor_of_prod

end TauCeti.AlgebraicGeometry.AbelianVariety
