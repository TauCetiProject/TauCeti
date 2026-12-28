/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Kernel
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Subgroup
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Isogenies with cyclic kernel over an algebraically closed field

Let `E` be an elliptic curve over an algebraically closed field `K`, and `C` a finite subgroup
scheme of `E` of rank `N`. Since `C` is stable under translation by its rational points, they all
have the same multiplicity in the divisor `C`
(`EllipticCurveGeom.exists_forall_stalkIdeal_eq_stalkIdeal_ker_pow`). If they are the multiples of
one point `P`, then it follows that `C` is the divisor `[P] + [2P] + ⋯ + [NP]`
(`EllipticCurveGeom.eq_multiplesDivisor_of_forall_mem_zpowers`).

Hence the kernel of an isogeny `f : E ⟶ E'` over `K` is a cyclic subgroup of order `N`, in the sense
of `EllipticCurveGeom.IsCyclicSubgroup`, if and only if `f` has degree `N` and the group of rational
points of its kernel is cyclic
(`EllipticCurveGeom.isCyclicSubgroup_kernelIdeal_iff_of_isAlgClosed`). The characteristic of `K` may
divide `N`: for instance, the kernel of an iterated Frobenius is the zero section with multiplicity,
a cyclic subgroup with trivial group of rational points.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.4 and §3.4.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, III.4.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {K : Type u} [Field K] {E E' : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- The multiples of a point `P` of a subgroup scheme of `E` are points of the subgroup scheme. -/
private theorem le_ker_pow_succ
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} (hP : I ≤ P.left.ker) (a : ℕ) :
    I ≤ (P ^ (a + 1)).left.ker := by
  obtain ⟨_, _⟩ := hI
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hi : i.left.ker = I := Scheme.IdealSheafData.ker_subschemeι _
  induction a with
  | zero => simpa using hP
  | succ a ih =>
    rw [pow_succ, ← hi]
    exact Over.Hom.le_ker_mul i _ _ (hi.trans_le ih) (hi.trans_le hP)

/-- Among the first `n` multiples of a point `P` of order `n`, only `(a + 1) P` contributes to the
divisor `[P] + ⋯ + [nP]` near `(a + 1) P`. -/
private theorem stalkIdeal_multiplesDivisor_of_lt_orderOf
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} {a : ℕ} (ha : a < orderOf P)
    {z : Spec (.of K)} :
    (E.multiplesDivisor P (orderOf P)).stalkIdeal ((P ^ (a + 1)).left z) =
      (Scheme.Hom.ker (Y := E.carrier) (P ^ (a + 1)).left).stalkIdeal ((P ^ (a + 1)).left z) := by
  rw [multiplesDivisor_eq_pointsDivisor, pointsDivisor_def, Scheme.IdealSheafData.stalkIdeal_prod,
    Finset.prod_eq_single ⟨a, ha⟩ (fun b _ hba ↦ ?_) (by simp)]
  have := (P ^ (b.val + 1)).left.isClosedImmersion_of_comp_eq_id (f := E.structureMap) (Over.w _)
  refine ((P ^ (b.val + 1)).left.stalkIdeal_ker_eq_top_of_notMem_range ?_).trans
    Ideal.one_eq_top.symm
  rintro ⟨w, hw⟩
  rw [Subsingleton.elim (α := Spec (.of K)) w z, left_apply_eq_iff_eq, pow_succ, pow_succ,
    mul_left_inj] at hw
  exact hba (Fin.ext (pow_injOn_Iio_orderOf b.isLt ha hw))

/-- A finite closed subscheme over an algebraically closed field has a rational point at each of its
points. -/
private theorem exists_le_ker_and_apply_eq [IsAlgClosed K]
    [IsFinite (I.subschemeι ≫ E.structureMap)] {y : E.carrier} (hy : y ∈ I.support) :
    ∃ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      I ≤ x.left.ker ∧ ∃ z, x.left z = y := by
  obtain ⟨z, rfl⟩ : y ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  have : DiscreteTopology I.subscheme := isDiscrete_univ_iff.mp
    ((I.subschemeι ≫ E.structureMap).isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance))
  obtain ⟨x, hx, hxz⟩ := (isClosed_discrete {z}).isLocallyClosed.exists_rationalPoint_mem
    (I.subschemeι ≫ E.structureMap) ⟨z, rfl⟩
  refine ⟨Over.homMk (x ≫ I.subschemeι) (by simpa using hx), by
    simpa using x.le_ker_comp I.subschemeι, IsLocalRing.closedPoint K, ?_⟩
  rw [← hxz]
  exact Scheme.Hom.comp_apply _ _ _

/-- **The rational points of a finite subgroup scheme all have the same multiplicity**: near each of
its rational points `Q`, the subgroup scheme `V(I)` is the divisor `k [Q]`, with `k` independent of
`Q`. -/
theorem exists_forall_stalkIdeal_eq_stalkIdeal_ker_pow
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    [IsFinite (I.subschemeι ≫ E.structureMap)] :
    ∃ k : ℕ, ∀ Q : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap, I ≤ Q.left.ker → ∀ y,
      I.stalkIdeal (Q.left y) =
        (Scheme.Hom.ker (Y := E.carrier) Q.left ^ k).stalkIdeal (Q.left y) := by
  obtain ⟨k, h0⟩ : ∃ k : ℕ, I.stalkIdeal (E.zero (IsLocalRing.closedPoint K)) =
      (E.zero.ker ^ k).stalkIdeal (E.zero (IsLocalRing.closedPoint K)) :=
    ⟨_, (Scheme.IdealSheafData.stalkIdeal_section_eq_stalkIdeal_ker_pow E.zero_comp _).trans
      (Scheme.IdealSheafData.stalkIdeal_pow _ _ _).symm⟩
  refine ⟨k, fun Q hQ y ↦ ?_⟩
  -- the translation `t : z ↦ z - Q` preserves `V(I)` and carries `Q` to `0`
  let t := (leftTranslation Q).inv.left
  have hzt : E.zero.ker.comap t = Q.left.ker := by
    simpa [t, leftTranslation_inv, hom_one_left] using
      ker_comap_leftTranslation_hom Q⁻¹ (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)
  have hy : t (Q.left y) = E.zero (IsLocalRing.closedPoint K) := by
    have h : Q.left ≫ t = E.zero := by
      rw [← Over.comp_left, leftTranslation_inv, comp_leftTranslation_hom]
      simp [hom_one_left]
    rw [← Scheme.Hom.comp_apply, h]
    exact congrArg E.zero (Subsingleton.elim (α := Spec (.of K)) _ _)
  rw [← hy] at h0
  conv_lhs => rw [← comap_leftTranslation_inv_of_le_ker hI hQ,
    Scheme.IdealSheafData.stalkIdeal_comap, h0]
  rw [← hzt, ← Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.stalkIdeal_comap]

/-- A subgroup scheme of rank `N` containing a rational point `P` has rank `N > 0` and `N P = 0`. -/
private theorem pos_and_pow_eq_one_of_le_ker
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    [IsFinite (I.subschemeι ≫ E.structureMap)]
    (hrank : ∀ s, (I.subschemeι ≫ E.structureMap).finrank s = N)
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} (hP : I ≤ P.left.ker) :
    0 < N ∧ P ^ N = 1 := by
  have hl := IsClosedImmersion.lift_fac I.subschemeι P.left (by simpa using hP)
  refine ⟨(Scheme.Hom.one_le_finrank_map (I.subschemeι ≫ E.structureMap)
    (IsClosedImmersion.lift I.subschemeι P.left (by simpa using hP)
      (IsLocalRing.closedPoint K))).trans_eq (hrank _), ?_⟩
  rw [← zpow_natCast, zpow_eq_one_iff_left_comp_mulBy_left, ← hl, Category.assoc,
    subschemeι_comp_mulBy_of_finrank hI inferInstance inferInstance hrank, reassoc_of% hl,
    left_comp_structureMap_assoc]
  exact Category.id_comp _

/-- **Finite subgroups with cyclic group of points, over an algebraically closed field.** Let `V(I)`
be a finite subgroup scheme of `E` of rank `N`, and `P` a rational point of `V(I)`. If every
rational point of `V(I)` is a multiple of `P`, then `V(I)` is the divisor `[P] + ⋯ + [NP]`. The
characteristic may divide `N`; then `V(I)` need not be reduced, and `P` may have order less
than `N`. -/
theorem eq_multiplesDivisor_of_forall_mem_zpowers [IsAlgClosed K]
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))
    [IsFinite (I.subschemeι ≫ E.structureMap)]
    (hrank : ∀ s, (I.subschemeι ≫ E.structureMap).finrank s = N)
    {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap} (hP : I ≤ P.left.ker)
    (h : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      I ≤ x.left.ker → x ∈ Subgroup.zpowers P) :
    I = E.multiplesDivisor P N := by
  obtain ⟨hN, hPN⟩ := pos_and_pow_eq_one_of_le_ker hI hrank hP
  obtain ⟨k, hk⟩ := exists_forall_stalkIdeal_eq_stalkIdeal_ker_pow hI
  have hfin : IsOfFinOrder P := isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hPN⟩
  -- it suffices that `V(I)` is `[P] + ⋯ + [nP]` counted `k` times, for `n` the order of `P`
  suffices hIk : I = E.multiplesDivisor P (orderOf P * k) by
    obtain ⟨s⟩ : Nonempty (Spec (.of K)) := inferInstance
    have hs := congrFun (finrank_multiplesDivisor P (orderOf P * k)) s
    rw [← hIk, hrank] at hs
    rwa [hs]
  rw [multiplesDivisor_mul_of_pow_eq_one (pow_orderOf_eq_one P)]
  have hstalk (y : E.carrier) :
      I.stalkIdeal y = (E.multiplesDivisor P (orderOf P) ^ k).stalkIdeal y := by
    by_cases hy : y ∈ I.support
    · obtain ⟨x, hx, z, rfl⟩ := exists_le_ker_and_apply_eq hy
      obtain ⟨a, ha, rfl⟩ : ∃ a < orderOf P, x = P ^ (a + 1) := by
        classical
        obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (hfin.mem_zpowers_iff_mem_range_orderOf.mp
          (mul_mem (h x hx) (inv_mem (Subgroup.mem_zpowers P))))
        exact ⟨a, Finset.mem_range.mp ha, by rw [pow_succ, hax, inv_mul_cancel_right]⟩
      rw [hk _ hx z, Scheme.IdealSheafData.stalkIdeal_pow, Scheme.IdealSheafData.stalkIdeal_pow,
        stalkIdeal_multiplesDivisor_of_lt_orderOf ha]
    · have hy' : y ∉ (E.multiplesDivisor P (orderOf P)).support := by
        rw [← SetLike.mem_coe, coe_support_multiplesDivisor, Set.mem_iUnion₂]
        rintro ⟨a, -, z, rfl⟩
        exact hy (Scheme.IdealSheafData.support_antitone (le_ker_pow_succ hI hP a)
          ((P ^ (a + 1)).left.range_subset_ker_support ⟨z, rfl⟩))
      rw [I.stalkIdeal_eq_top_of_notMem_support hy, Scheme.IdealSheafData.stalkIdeal_pow,
        Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support _ hy', Ideal.top_pow]
  exact le_antisymm (Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le.mpr fun y ↦ (hstalk y).le)
    (Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le.mpr fun y ↦ (hstalk y).ge)

/-- **Isogenies with cyclic kernel over an algebraically closed field.** The kernel of an
isogeny `f` is a cyclic subgroup of order `N` if and only if `f` has degree `N` and the rational
points of its kernel form a cyclic group. The characteristic of `K` may divide `N`. -/
theorem isCyclicSubgroup_kernelIdeal_iff_of_isAlgClosed [IsAlgClosed K]
    (f : E.toCommGrp ⟶ E'.toCommGrp) [IsIsogeny f] :
    E.IsCyclicSubgroup (kernelIdeal f) N ↔ (∀ s, GroupScheme.degree f.hom s = N) ∧
      IsCyclic (IsMonHom.monoidHom f.hom.hom.hom (𝟙_ (Over (Spec (.of K))))).ker := by
  have hker (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) :
      kernelIdeal f ≤ x.left.ker ↔
        x ∈ (IsMonHom.monoidHom f.hom.hom.hom (𝟙_ (Over (Spec (.of K))))).ker := by
    rw [kernelIdeal_le_ker_left_iff, MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
  constructor
  · intro h
    refine ⟨fun s ↦ by rw [← finrank_subschemeι_kernelIdeal, h.finrank_eq], ?_⟩
    obtain ⟨P, -, hI⟩ := h.exists_generator_of_isAlgClosed
    refine ⟨⟨P, (hker P).mp ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · rw [hI]
      simpa using multiplesDivisor_le_ker (P := P) h.pos
    · obtain ⟨a, -, rfl⟩ := exists_eq_pow_of_mem_support_multiplesDivisor x
        (IsLocalRing.closedPoint K) (hI ▸ Scheme.IdealSheafData.support_antitone ((hker x).mpr hx)
          (x.left.range_subset_ker_support ⟨_, rfl⟩))
      exact ⟨(a + 1 : ℕ), Subtype.ext (zpow_natCast P (a + 1))⟩
  · rintro ⟨hdeg, hcyc⟩
    obtain ⟨⟨P, hP⟩, hgen⟩ := hcyc.exists_generator
    have hI := eq_multiplesDivisor_of_forall_mem_zpowers (exists_grpObj_isMonHom_kernelIdeal f)
      (fun s ↦ (finrank_subschemeι_kernelIdeal f s).trans (hdeg s)) ((hker P).mpr hP)
      fun x hx ↦ by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨x, (hker x).mp hx⟩)
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    have hPN : E.IsOfExactOrder P N :=
      (isOfExactOrder_iff_of_multiplesDivisor_eq hI.symm).mpr (exists_grpObj_isMonHom_kernelIdeal f)
    rw [hI]
    exact hPN.isCyclicSubgroup_multiplesDivisor

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
