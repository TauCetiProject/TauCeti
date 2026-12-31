/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.GaloisAction
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Surjections of abelian varieties split up to isogeny

Let `f : A ⟶ B` be a surjective homomorphism of abelian varieties over a field. This file constructs
a homomorphism `s : B ⟶ A` such that `f ∘ s` is multiplication by a nonzero integer. Together with
the retractions up to isogeny of abelian subvarieties, which exist by Poincaré reducibility, this
shows that every homomorphism `f : A ⟶ B` has an inner inverse up to isogeny: there are
`g : B ⟶ A` and `n ≠ 0` with `f ∘ g ∘ f = n f`. This is what makes the endomorphism algebra of an
abelian variety semisimple.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_eq_mulBy_of_surjective`: a surjective
  homomorphism has a section up to isogeny.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_zpow`: every homomorphism has an
  inner inverse up to isogeny.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_comp_comp_eq_pow_of_baseChange_comp_comp_eq`:
  if a homomorphism over `K` factors as `i ≫ r ≫ p` over an extension field, with `i` and `p`
  defined over `K`, then so does a positive multiple of it over `K`.

## The proof

Suppose first that the field is algebraically closed, and argue by induction on `dim A`. Let `C` be
the identity component of the closure of the rational points of the kernel of `f`, an abelian
subvariety of `A` on which `f` is zero. If `dim C = 0`, then `f` has finitely many rational points
in its kernel, so it is an isogeny and has a quasi-inverse. Otherwise Poincaré reducibility gives an
abelian subvariety `D` of `A` such that `C × D ⟶ A` is an isogeny. Then `dim D < dim A` and the
restriction of `f` to `D` is still surjective, so it has a section up to isogeny by induction.

Over a general field `K`, the section over the algebraic closure of `K` has finitely many
conjugates, and their sum is defined over `K`.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 1 and its corollaries.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §10, Proposition 10.1.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- Over an algebraically closed field, a homomorphism `f : A ⟶ B` is zero on the identity component
of the closure of the group of rational points killed by `f`. -/
private theorem pointSubgroupClosureIdentityComponentι_ker_comp_eq_one [IsAlgClosed K] (f : A ⟶ B) :
    A.pointSubgroupClosureIdentityComponentι
      (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker ≫ f = 1 := by
  let Z := (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker
  -- `Z` contains the rational points of its closure, as the unit point of `B` is closed.
  have hZ (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)
      (hx : Over.pointValue x ∈ closure (Over.pointValue '' (Z : Set (_ ⟶ _)))) : x ∈ Z := by
    have hcl := (isClosed_singleton_of_section
      (Over.w (1 : 𝟙_ (Over (Spec (.of K))) ⟶ B.toOver))).preimage (Hom.toSchemeHom f).continuous
    refine (left_apply_eq_iff_eq _ _ (IsLocalRing.closedPoint K)).mp (closure_minimal ?_ hcl hx)
    rintro _ ⟨a, ha, rfl⟩
    -- Membership in the preimage says that `f` maps the point `a` to the unit point of `B`.
    exact congr(Over.pointValue $(MonoidHom.mem_ker.mp ha))
  -- So `f` kills the rational points of the identity component, and hence the identity component.
  refine Hom.toOverHom_injective <| Over.OverMorphism.ext <|
    Scheme.Hom.ext_of_rationalPoints (A.pointSubgroupClosureIdentityComponent Z).toOver.hom
      fun p hp ↦ ?_
  let q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent Z).toOver :=
    Over.homMk p hp
  have hq : q ≫ Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι Z ≫ f) =
      q ≫ Hom.toOverHom 1 := by
    rw [Hom.toOverHom_comp, ← Category.assoc, Hom.toOverHom_one, MonObj.comp_one]
    exact MonoidHom.mem_ker.mp
      (comp_toOverHom_pointSubgroupClosureIdentityComponentι_mem hZ q)
  exact congrArg Over.Hom.left hq

/-- Over an algebraically closed field, a surjective homomorphism `f : A ⟶ B` which is not an
isogeny remains surjective on an abelian variety `D ⟶ A` of smaller dimension: a complement of the
identity component `C` of the closure of the group of rational points killed by `f`. -/
private theorem exists_dim_lt_surjective_comp [IsAlgClosed K] (f : A ⟶ B)
    [Surjective (Hom.toSchemeHom f)] (hf : ¬ IsIsogeny f) :
    ∃ (D : AbelianVariety K) (d : D ⟶ A), D.dim < A.dim ∧
      Surjective (Hom.toSchemeHom (d ≫ f)) := by
  let Z := (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of K))))).ker
  let C := A.pointSubgroupClosureIdentityComponent Z
  let j : C ⟶ A := A.pointSubgroupClosureIdentityComponentι Z
  have hC : C.dim ≠ 0 := fun h ↦ hf <| (isIsogeny_iff f).mpr
    ⟨isFinite_toSchemeHom_of_finite_ker f
      (A.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero Z h), ‹_›⟩
  have hjf : j ≫ f = 1 := pointSubgroupClosureIdentityComponentι_ker_comp_eq_one f
  obtain ⟨D, d, -, hφ⟩ := exists_isClosedImmersion_isIsogeny_prod j
    (inferInstanceAs (IsFinite (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι _))))
  refine ⟨D, d, ?_, ?_⟩
  · rw [← finrank_tangentSpace_eq_dim] at hC
    rw [← hφ.dim_eq, dim_prod, ← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim]
    norm_cast at hC ⊢
    omega
  · have := hφ.surjective
    have h : ((prod.fst C D ≫ j) * (prod.snd C D ≫ d)) ≫ f = prod.snd C D ≫ d ≫ f := by
      simp [hjf]
    have : Surjective (Hom.toSchemeHom (prod.snd C D) ≫ Hom.toSchemeHom (d ≫ f)) := by
      rw [← Hom.toSchemeHom_comp, ← h, Hom.toSchemeHom_comp]
      infer_instance
    exact .of_comp (Hom.toSchemeHom (prod.snd C D)) _

/-- The case of an algebraically closed field of `exists_comp_eq_mulBy_of_surjective`. -/
private theorem exists_comp_eq_mulBy_of_surjective_of_isAlgClosed [IsAlgClosed K] (f : A ⟶ B)
    [Surjective (Hom.toSchemeHom f)] :
    ∃ (s : B ⟶ A) (n : ℤ), n ≠ 0 ∧ s ≫ f = mulBy B n := by
  induction hd : A.dim using WellFoundedLT.induction generalizing A with
  | ind g ih =>
  by_cases hf : IsIsogeny f
  · obtain ⟨s, -, hs⟩ := hf.exists_comp_eq_mulBy_deg
    exact ⟨s, _, Int.natCast_ne_zero.mpr (deg_pos hf).ne', hs⟩
  obtain ⟨D, d, hD, hdf⟩ := exists_dim_lt_surjective_comp f hf
  obtain ⟨s, n, hn, hs⟩ := ih _ (hd ▸ hD) (d ≫ f) rfl
  exact ⟨s ≫ d, n, hn, by rw [Category.assoc, hs]⟩

/-- **Surjections split up to isogeny.** A surjective homomorphism `f : A ⟶ B` of abelian varieties
over a field has a section up to isogeny: a homomorphism `s : B ⟶ A` with `f ∘ s` multiplication by
an integer `n ≠ 0`. -/
theorem exists_comp_eq_mulBy_of_surjective (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] :
    ∃ (s : B ⟶ A) (n : ℤ), n ≠ 0 ∧ s ≫ f = mulBy B n := by
  let L := AlgebraicClosure K
  have : Surjective (Hom.toSchemeHom (Hom.baseChange f L)) :=
    (baseChange_property_iff f L @Surjective).mpr
      (MorphismProperty.overPullbackMap _ (Hom.toOverHom f) ‹_›)
  obtain ⟨s, n, hn, hs⟩ := exists_comp_eq_mulBy_of_surjective_of_isAlgClosed (Hom.baseChange f L)
  obtain ⟨s₀, m, hm, h⟩ := exists_comp_comp_eq_pow_of_baseChange_comp_comp_eq_of_normal
    (i := 𝟙 B) (p := f) (g := mulBy B n) (r := s) (by simpa using hs)
  exact ⟨s₀, n * m, mul_ne_zero hn (Nat.cast_ne_zero.mpr hm),
    by simpa [mulBy_eq_zpow, zpow_mul] using h⟩

/-- **Homomorphisms of abelian varieties are von Neumann regular up to isogeny.** For every
homomorphism `f : A ⟶ B` of abelian varieties over a field there is a homomorphism `g : B ⟶ A` such
that `f ∘ g ∘ f = n f` for an integer `n ≠ 0`. In this multiplicative notation `n f` is `f ^ n`. -/
theorem exists_comp_comp_eq_zpow (f : A ⟶ B) :
    ∃ (g : B ⟶ A) (n : ℤ), n ≠ 0 ∧ f ≫ g ≫ f = f ^ n := by
  -- Combine a section of `A ⟶ image f` with a retraction of `image f ⟶ B`.
  obtain ⟨s, m, hm, hs⟩ := exists_comp_eq_mulBy_of_surjective (toImage f)
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite (imageι f) inferInstance
  refine ⟨r ≫ s, n * m, mul_ne_zero hn hm, ?_⟩
  calc f ≫ (r ≫ s) ≫ f = toImage f ≫ (imageι f ≫ r) ≫ (s ≫ toImage f) ≫ imageι f := by simp
    _ = f ^ (n * m) := by simp [hr, hs, mulBy_eq_zpow, zpow_mul]

/-- Let `L / K` be any field extension, and let `i : C ⟶ A`, `p : B ⟶ D` and `g : C ⟶ D` be
homomorphisms of abelian varieties over `K`. If `g` is of the form `i ≫ r ≫ p` for a homomorphism
`r : A_L ⟶ B_L` over `L`, then a positive multiple of `g`, in this multiplicative notation a power
`g ^ n` with `n ≠ 0`, is of the form `i ≫ r₀ ≫ p` for a homomorphism `r₀ : A ⟶ B` over `K`. -/
theorem exists_comp_comp_eq_pow_of_baseChange_comp_comp_eq {C D : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {i : C ⟶ A} {p : B ⟶ D} {g : C ⟶ D}
    {r : A.baseChange L ⟶ B.baseChange L}
    (hr : Hom.baseChange i L ≫ r ≫ Hom.baseChange p L = Hom.baseChange g L) :
    ∃ (r₀ : A ⟶ B) (n : ℕ), n ≠ 0 ∧ i ≫ r₀ ≫ p = g ^ n := by
  -- Sandwich `g` between inner inverses up to isogeny of `i` and `p`, which are defined over `K`.
  obtain ⟨i', m, hm, hi⟩ := exists_comp_comp_eq_zpow i
  obtain ⟨p', n, hn, hp⟩ := exists_comp_comp_eq_zpow p
  have h : i ≫ (i' ≫ g ≫ p') ≫ p = g ^ (m * n) := by
    refine Hom.baseChange_injective _ _ L ?_
    have hi := congrArg (Hom.baseChange · L) hi
    have hp := congrArg (Hom.baseChange · L) hp
    simp only [Hom.baseChange_comp, Hom.baseChange_zpow] at hi hp ⊢
    rw [← hr]
    calc _ = (Hom.baseChange i L ≫ Hom.baseChange i' L ≫ Hom.baseChange i L) ≫ r ≫
          (Hom.baseChange p L ≫ Hom.baseChange p' L ≫ Hom.baseChange p L) := by
          simp only [Category.assoc]
      _ = _ := by simp [hi, hp, Hom.comp_zpow, Hom.zpow_comp, zpow_mul]
  -- Change the sign of `i' ≫ g ≫ p'` if `m * n` is negative.
  refine ⟨(i' ≫ g ≫ p') ^ (m * n).sign, (m * n).natAbs, by simp [hm, hn], ?_⟩
  rw [Hom.zpow_comp, Hom.comp_zpow, h, ← zpow_mul, Int.mul_sign_self, zpow_natCast]

end TauCeti.AlgebraicGeometry.AbelianVariety
