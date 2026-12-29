/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.DedekindPsi
import Mathlib.Data.ZMod.Units
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveLevel
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering

/-!
# Generators and number of cyclic subgroups over fields

Over an algebraically closed field the fppf-local generator of a cyclic subgroup can be chosen
globally: there is a rational point `P` of exact order `N` in the divisor sense
(`EllipticCurveGeom.IsOfExactOrder`) whose divisor of multiples is the subgroup. No hypothesis on
the characteristic is needed. The order of `P` in the group of rational points is `N` when `N` is
invertible in the field (`EllipticCurveGeom.IsOfExactOrder.orderOf_eq`).

For invertible N, separable closedness suffices for a global generator
(`IsCyclicSubgroup.exists_generator_of_isSepClosed`).

If `N` is invertible in the algebraically closed field, there are
`ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` cyclic subgroups of
order `N` (`EllipticCurveGeom.natCard_isCyclicSubgroup_of_isAlgClosed`). The generators of a cyclic
subgroup are the unit multiples of one of them, so this follows from the number of points of exact
order `N` (`EllipticCurveGeom.natCard_isOfExactOrder`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section

variable {K : Type u} [Field K] [IsAlgClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over an algebraically closed field a cyclic subgroup has a global generator: a rational point
of exact order `N` in the divisor sense whose divisor of multiples is the subgroup. -/
theorem IsCyclicSubgroup.exists_generator_of_isAlgClosed (h : E.IsCyclicSubgroup I N) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfExactOrder P N ∧ I = E.multiplesDivisor P N := by
  obtain ⟨𝒰, h𝒰⟩ := h.exists_cover
  let i := 𝒰.idx default
  obtain ⟨y, _⟩ := 𝒰.covers default
  obtain ⟨_, hl⟩ : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰.map_prop i
  -- the member of the cover over the closed point has a section
  obtain ⟨t, ht, -⟩ :=
    isClosed_univ.isLocallyClosed.exists_rationalPoint_mem (𝒰.f i) ⟨y, Set.mem_univ y⟩
  obtain ⟨E', g, hg, h₀, P, hP, hI⟩ := h𝒰 i
  have hid : IsPullback (𝟙 E.carrier) E.structureMap E.structureMap (𝟙 _) := .of_id_fst
  have hk := isPullback_baseChangeLift hg hid ht
  have h0k := zero_baseChangeLift hg hid.toCommSq ht h₀ (by simp)
  refine ⟨pointsPullback hk h0k P, hP.pointsPullback hk h0k, ?_⟩
  rw [multiplesDivisor_pointsPullback hk h0k, ← hI, ← Scheme.IdealSheafData.comap_comp,
    baseChangeLift_fst, Scheme.IdealSheafData.comap_id]

/-- **The number of cyclic subgroups of order `N` over an algebraically closed field.** An elliptic
curve over an algebraically closed field `K` in which `N` is invertible has
`ψ(N) = N ∏_{p ∣ N} (1 + p⁻¹)` cyclic subgroups of order `N`. See
`EllipticCurveGeom.natCard_isCyclicSubgroup` for separably closed fields. -/
theorem natCard_isCyclicSubgroup_of_isAlgClosed (E : EllipticCurveGeom (Spec (.of K)))
    (hN : (N : K) ≠ 0) :
    (Nat.card {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} : ℤ) =
      ArithmeticFunction.dedekindPsi N := by
  have : NeZero N := ⟨fun h ↦ hN (by simp [h])⟩
  choose gen hgen hdiv using fun I : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} ↦
    I.property.exists_generator_of_isAlgClosed
  -- a point of exact order `N` is a unit multiple of the chosen generator of its subgroup
  let f : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} × (ZMod N)ˣ →
      {P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap // E.IsOfExactOrder P N} :=
    fun x ↦ ⟨gen x.1 ^ (x.2.val.cast : ℤ), (hgen x.1).zpow (by simp)⟩
  have hf (x) : E.multiplesDivisor (f x).val N = x.1.val :=
    (multiplesDivisor_zpow (hgen x.1).pow_eq_one (by simp)).trans (hdiv x.1).symm
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun P ↦ ?_⟩
    · obtain ⟨I, a⟩ := x
      obtain ⟨J, b⟩ := y
      obtain rfl : I = J := Subtype.ext ((hf _).symm.trans ((congrArg (fun P ↦
        E.multiplesDivisor P.val N) h).trans (hf _)))
      have h' : gen I ^ (a.val.cast : ℤ) = gen I ^ (b.val.cast : ℤ) := congrArg Subtype.val h
      rw [zpow_eq_zpow_iff_modEq, (hgen I).orderOf_eq hN, ← ZMod.intCast_eq_intCast_iff] at h'
      simpa [Units.ext_iff] using h'
    · let I : {I : E.carrier.IdealSheafData // E.IsCyclicSubgroup I N} :=
        ⟨_, P.property.isCyclicSubgroup_multiplesDivisor⟩
      obtain ⟨a, ha⟩ := (multiplesDivisor_eq_iff (hgen I).pow_eq_one).1 (hdiv I)
      exact ⟨(I, a), Subtype.ext ha.symm⟩
  have h := E.natCard_isOfExactOrder hN
  rw [← Nat.card_congr (.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := (ZMod N)ˣ), ZMod.card_units_eq_totient,
    ← ArithmeticFunction.dedekindPsi_mul_totient, Nat.cast_mul] at h
  exact mul_right_cancel₀ (by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos N)).ne') h

end

variable {K : Type u} [Field K] [IsSepClosed K] {E : EllipticCurveGeom (Spec (.of K))}
  {I : E.carrier.IdealSheafData} {N : ℕ}

/-- Over a separably closed field a cyclic subgroup of invertible order has a generator
defined over the field. -/
theorem IsCyclicSubgroup.exists_generator_of_isSepClosed
    (h : E.IsCyclicSubgroup I N) (hN : (N : K) ≠ 0) :
    ∃ P : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap,
      E.IsOfExactOrder P N ∧ I = E.multiplesDivisor P N := by
  let L := AlgebraicClosure K
  let f : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let g := (E.baseChangeIso f).hom ≫ pullback.fst E.structureMap f
  have hg : IsPullback g (E.baseChange f).structureMap E.structureMap f :=
    E.isPullback_baseChange f
  have h0 : (E.baseChange f).zero ≫ g = f ≫ E.zero := by simp [g]
  obtain ⟨Q, hQ, hI⟩ := (h.comap hg h0).exists_generator_of_isAlgClosed
  -- A full basis over K still spans all N-torsion over the algebraic closure.
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective hN
  have hn : (N : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).mpr hN
  have hmem : Q ∈ ((pointsPullback hg h0).comp φ).range := by
    rw [((E.baseChange f).isFiberwiseInjective_iff_range_eq_ker hn _).mp
      (hφ.pointsPullback hg h0), MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
    exact hQ.comp_mulBy_eq_one
  obtain ⟨x, hx⟩ := hmem
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hg.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hg.flip inferInstance
  have he : I = E.multiplesDivisor (φ x) N := by
    apply (Scheme.IdealSheafData.comap_inj_of_flat_of_surjective g).mp
    rw [hI, ← multiplesDivisor_pointsPullback hg h0, ← MonoidHom.comp_apply, hx]
  refine ⟨φ x, isOfExactOrder_def.mpr ?_, he⟩
  subst I
  exact h.exists_grpObj_isMonHom

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
