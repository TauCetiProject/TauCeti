/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Degrees of homomorphisms of abelian varieties

The degree of an isogeny is its rank at the identity of the target. This rank is constant and
equals both the rank of the scheme-theoretic kernel and the degree of the induced extension of
function fields, including its inseparable part. The comparisons use
`TauCeti.GroupScheme.degree` (via `TauCeti.GroupScheme.finrank_kernel_hom`) and
`Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`.
We extend the degree to all homomorphisms by assigning degree zero to non-isogenies.

The resulting degree is multiplicative on isogenies, and more generally on composites
`A ⟶ B ⟶ C` with `dim B ≤ dim A` (`TauCeti.AlgebraicGeometry.AbelianVariety.deg_comp`), since such
a composite is an isogeny exactly when both factors are. The degree of a product `f × g` of
homomorphisms is the product of the degrees
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_tensorHom`). The degree is invariant under field
extension.
Isomorphisms are exactly the homomorphisms of degree one. Pointwise inversion preserves degree,
and the degree of multiplication by `n` is multiplicative in `n`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_mul`); it is the same on isogenous abelian
varieties (`TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny.deg_mulBy_eq`).
Every endomorphism in dimension zero has degree one, and the zero endomorphism in positive
dimension has degree zero.

## References

* J. S. Milne, [*Abelian Varieties*, §8](https://www.jmilne.org/math/xnotes/AVs.pdf#page=12).
* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- The degree of a homomorphism of abelian varieties. For an isogeny this is the rank
of its underlying finite flat morphism at the identity of the target. For every other
homomorphism the degree is zero. -/
noncomputable def deg (f : A ⟶ B) : ℕ := by
  classical
  exact if IsIsogeny f then GroupScheme.degree ((CommGrp.forget₂Grp _).map f.hom)
    (IsLocalRing.closedPoint K) else 0

/-- The degree of an isogeny is the group-scheme degree of its underlying morphism of
group schemes, at every point of the base. -/
theorem IsIsogeny.deg_eq_groupScheme_degree {f : A ⟶ B} (hf : IsIsogeny f) (s : Spec (.of K)) :
    deg f = GroupScheme.degree ((CommGrp.forget₂Grp _).map f.hom) s := by
  rw [Subsingleton.elim s (IsLocalRing.closedPoint K), deg, ite_eq_left hf]

/-- An isogeny of abelian varieties is a group-scheme isogeny of degree `deg f`. -/
theorem IsIsogeny.isogenyOfDegree_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    GroupScheme.IsogenyOfDegree ((CommGrp.forget₂Grp _).map f.hom) (deg f) :=
  ⟨(isIsogeny_iff_groupScheme_isIsogeny f).mp hf, fun s ↦ (hf.deg_eq_groupScheme_degree s).symm⟩

/-- The degree of an isogeny equals its rank at every point of the target. -/
theorem deg_eq_finrank {f : A ⟶ B} (hf : IsIsogeny f) (b : B.toScheme) :
    deg f = (Hom.toSchemeHom f).finrank b := by
  have hgrp := hf.isogenyOfDegree_deg.isIsogeny
  have := hgrp.isFinite
  have := hgrp.flat
  have := hgrp.surjective
  exact (hf.deg_eq_groupScheme_degree (B.toOver.hom b)).trans
    (GroupScheme.finrank_hom_hom_left ((CommGrp.forget₂Grp _).map f.hom) b).symm

/-- The degree of an isogeny is the degree of the function field of the source over the
image of the pullback of rational functions from the target. -/
theorem deg_eq_finrank_fieldRange_functionFieldMap
    {f : A ⟶ B} (hf : IsIsogeny f) :
    letI := hf.surjective
    deg f = Module.finrank (Hom.toSchemeHom f).functionFieldMap.hom.fieldRange
      A.toScheme.functionField := by
  have := hf.surjective
  have := hf.isFinite
  have := hf.flat
  rw [deg_eq_finrank hf B.zeroPoint]
  exact (Hom.toSchemeHom f).finrank_eq_finrank_fieldRange_functionFieldMap B.zeroPoint

/-- The degree of an isogeny is the rank of its scheme-theoretic kernel over the base field. -/
theorem deg_eq_finrank_kernel {f : A ⟶ B} (hf : IsIsogeny f) :
    deg f = (kernel ((CommGrp.forget₂Grp _).map f.hom)).X.hom.finrank
      (IsLocalRing.closedPoint K) :=
  (hf.deg_eq_groupScheme_degree _).trans (GroupScheme.degree_apply _ _)

/-- The degree of an isogeny is positive. -/
theorem deg_pos {f : A ⟶ B} (hf : IsIsogeny f) : 0 < deg f := by
  have hgrp := hf.isogenyOfDegree_deg.isIsogeny
  have := hgrp.isFinite
  have := hgrp.flat
  rw [hf.deg_eq_groupScheme_degree (IsLocalRing.closedPoint K)]
  exact GroupScheme.degree_pos ((CommGrp.forget₂Grp _).map f.hom) _

/-- A homomorphism has degree zero exactly when it is not an isogeny. -/
@[simp]
theorem deg_eq_zero_iff (f : A ⟶ B) : deg f = 0 ↔ ¬ IsIsogeny f :=
  ⟨fun h hf ↦ (deg_pos hf).ne' h, fun hf ↦ by rw [deg, ite_eq_right hf]⟩

/-- The degree of a composite of isogenies is the product of their degrees. -/
theorem deg_comp_of_isIsogeny {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    deg (f ≫ g) = deg f * deg g := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  rw [(hf.comp hg).deg_eq_groupScheme_degree s, InducedCategory.comp_hom, Functor.map_comp]
  exact (hf.isogenyOfDegree_deg.comp hg.isogenyOfDegree_deg).degree_eq s

/-- The degree is multiplicative on a composite `A ⟶ B ⟶ C` whose middle variety `B` has
dimension at most that of the source `A`, in particular on composites of homomorphisms between
abelian varieties of equal dimension. Without the dimension hypothesis this fails: for the trivial
abelian variety `0` and a positive-dimensional `B`, the composite `0 ⟶ B ⟶ 0` is the identity, of
degree one, while `0 ⟶ B` is not an isogeny and has degree zero. -/
theorem deg_comp (f : A ⟶ B) (g : B ⟶ C) (hdim : B.dim ≤ A.dim) :
    deg (f ≫ g) = deg f * deg g := by
  by_cases h : IsIsogeny f ∧ IsIsogeny g
  · exact deg_comp_of_isIsogeny h.1 h.2
  · rw [(deg_eq_zero_iff _).mpr (h ∘ (isIsogeny_comp_iff f g hdim).mp)]
    rcases not_and_or.mp h with hf | hg
    · rw [(deg_eq_zero_iff f).mpr hf, zero_mul]
    · rw [(deg_eq_zero_iff g).mpr hg, mul_zero]

/-- An isomorphism of abelian varieties has degree one. -/
@[simp]
theorem deg_eq_one_of_isIso (f : A ⟶ B) [IsIso f] : deg f = 1 := by
  have : IsIso f.hom := by
    simpa only [inducedFunctor_map] using
      Functor.map_isIso (inducedFunctor (fun A : AbelianVariety K ↦ CommGrp.mk A.toOver)) f
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  have h := GroupScheme.isogenyOfDegree_one_of_isIso (f := (CommGrp.forget₂Grp _).map f.hom)
  exact ((isIsogeny_of_isIso f).deg_eq_groupScheme_degree s).trans (h.degree_eq s)

/-- A homomorphism of abelian varieties has degree one exactly when it is an isomorphism. -/
theorem deg_eq_one_iff (f : A ⟶ B) : deg f = 1 ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ deg_eq_one_of_isIso f⟩
  have hf : IsIsogeny f := by
    by_contra hn
    simp only [(deg_eq_zero_iff f).mpr hn, Nat.zero_ne_one] at h
  let F := inducedFunctor (fun A : AbelianVariety K ↦ CommGrp.mk A.toOver)
  have : F.ReflectsIsomorphisms := (fullyFaithfulInducedFunctor _).reflectsIsomorphisms
  apply (isIso_iff_of_reflects_iso f F).mp
  apply (isIso_iff_of_reflects_iso f.hom (CommGrp.forget₂Grp _)).mp
  apply GroupScheme.isogenyOfDegree_one_iff.mp
  exact h ▸ hf.isogenyOfDegree_deg

/-! ### Products -/

open MonoidalCategory

/-- The product `f × B` of a homomorphism `f : A ⟶ A'` with an abelian variety `B` is the base
change of `f` along the projection `A' × B ⟶ A'`. -/
private theorem isPullback_toOverHom_lift_fst_comp_snd {A A' : AbelianVariety K} (f : A ⟶ A')
    (B : AbelianVariety K) :
    IsPullback (Hom.toOverHom (prod.fst A B)) (Hom.toOverHom (prod.lift (prod.fst A B ≫ f)
      (prod.snd A B))) (Hom.toOverHom f) (Hom.toOverHom (prod.fst A' B)) :=
  (TauCeti.isPullback_fst_whiskerRight (Hom.toOverHom f) B.toOver).of_iso
    (eqToIso (prod_toOver A B).symm) (.refl _) (eqToIso (prod_toOver A' B).symm) (.refl _)
    (by simp) (by
      have h : Hom.toOverHom f ▷ B.toOver = CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst _ _ ≫ Hom.toOverHom f)
          (CartesianMonoidalCategory.snd _ _) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      simp only [h, eqToIso.hom, prod.toOverHom_lift, Hom.toOverHom_comp, prod.toOverHom_fst,
        prod.toOverHom_snd, Category.assoc, ← CartesianMonoidalCategory.comp_lift,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) (by simp) (by simp)

/-- The product of an isogeny `f` with an abelian variety has the degree of `f`. -/
private theorem deg_lift_fst_comp_snd {A A' : AbelianVariety K} {f : A ⟶ A'} (hf : IsIsogeny f)
    (B : AbelianVariety K) : deg (prod.lift (prod.fst A B ≫ f) (prod.snd A B)) = deg f := by
  have hf' : IsIsogeny (prod.lift (prod.fst A B ≫ f) (prod.snd A B)) := by
    have h := hf.tensorHom (isIsogeny_id B)
    rw [cartesianMonoidalCategory_tensorHom, Category.comp_id] at h
    exact h
  have := hf.isFinite
  have := hf.flat
  have h : IsPullback (Hom.toSchemeHom (prod.fst A B)) (Hom.toSchemeHom (prod.lift
      (prod.fst A B ≫ f) (prod.snd A B))) (Hom.toSchemeHom f) (Hom.toSchemeHom (prod.fst A' B)) :=
    (isPullback_toOverHom_lift_fst_comp_snd f B).map (Over.forget _)
  rw [deg_eq_finrank hf' (zeroPoint _), deg_eq_finrank hf]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ h _

/-- **The degree of a product of homomorphisms is the product of the degrees.** Without a
hypothesis on `f` and `g`, both sides are zero unless both are isogenies. -/
@[simp]
theorem deg_tensorHom {A B A' B' : AbelianVariety K} (f : A ⟶ A') (g : B ⟶ B') :
    deg (f ⊗ₘ g) = deg f * deg g := by
  by_cases h : IsIsogeny f ∧ IsIsogeny g
  · let σ (X Y : AbelianVariety K) : prod X Y ⟶ prod Y X := prod.lift (prod.snd X Y) (prod.fst X Y)
    have hσ (X Y : AbelianVariety K) : σ X Y ≫ σ Y X = 𝟙 _ := by
      apply prod.hom_ext <;> simp [σ]
    have (X Y : AbelianVariety K) : IsIso (σ X Y) := ⟨σ Y X, hσ X Y, hσ Y X⟩
    have hfac : prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g) =
        prod.lift (prod.fst A B ≫ f) (prod.snd A B) ≫ σ A' B ≫
          prod.lift (prod.fst B A' ≫ g) (prod.snd B A') ≫ σ B' A' := by
      apply prod.hom_ext <;> simp [σ]
    have hdim : B.dim = B'.dim := h.2.dim_eq
    have hdim' : A.dim = A'.dim := h.1.dim_eq
    have hdeg : deg (prod.lift (prod.fst A B ≫ f) (prod.snd A B ≫ g)) = deg f * deg g := by
      rw [hfac, deg_comp _ _ (by simp [hdim']), deg_comp _ _ (by simp [add_comm]),
        deg_comp _ _ (by simp [hdim]), deg_lift_fst_comp_snd h.1, deg_lift_fst_comp_snd h.2,
        deg_eq_one_of_isIso (σ A' B), deg_eq_one_of_isIso (σ B' A'), one_mul, mul_one]
    rw [cartesianMonoidalCategory_tensorHom]
    exact hdeg
  · rw [(deg_eq_zero_iff (f ⊗ₘ g)).mpr fun h' ↦ h (isIsogeny_tensorHom_iff.mp h')]
    rcases not_and_or.mp h with hf | hg
    · rw [(deg_eq_zero_iff f).mpr hf, zero_mul]
    · rw [(deg_eq_zero_iff g).mpr hg, mul_zero]

/-! ### Endomorphisms and multiplication by integers -/

/-- Every endomorphism of a zero-dimensional abelian variety has degree one. -/
theorem deg_eq_one_of_dim_eq_zero (f : A ⟶ A) (h : A.dim = 0) : deg f = 1 := by
  rw [((isZero_iff_dim_eq_zero A).mpr h).eq_of_src f (𝟙 A), deg_eq_one_of_isIso]

open scoped Hom in
/-- The zero endomorphism, written as the unit of the pointwise group law, has degree one in
dimension zero and degree zero otherwise. -/
@[simp]
theorem deg_one (A : AbelianVariety K) :
    deg (1 : A ⟶ A) = if A.dim = 0 then 1 else 0 := by
  split_ifs with h
  · exact deg_eq_one_of_dim_eq_zero _ h
  · rw [← mulBy_zero, deg_eq_zero_iff, isIsogeny_mulBy_zero_iff]
    exact h

open scoped Hom in
/-- Pointwise inversion of a homomorphism preserves its degree. -/
@[simp]
theorem deg_inv (f : A ⟶ B) : deg f⁻¹ = deg f := by
  have : IsIso (mulBy A (-1)) := isIso_mulBy_neg_one A
  have hinv : mulBy A (-1) ≫ f = f⁻¹ := by
    rw [mulBy_neg, mulBy_one, Hom.inv_comp, Category.id_comp]
  rw [← hinv, deg_comp _ _ le_rfl, deg_eq_one_of_isIso, one_mul]

/-- The degree of multiplication is multiplicative: `deg [m n] = deg [m] · deg [n]`. It is a
pre-simp lemma so that it applies before `mulBy_mul` splits `[m n]` into a composite. -/
@[simp↓]
theorem deg_mulBy_mul (A : AbelianVariety K) (m n : ℤ) :
    deg (mulBy A (m * n)) = deg (mulBy A m) * deg (mulBy A n) := by
  rw [mulBy_mul, deg_comp _ _ le_rfl, mul_comm]

/-- The degree of multiplication by a power is the power of the degree. -/
@[simp]
theorem deg_mulBy_pow (A : AbelianVariety K) (n : ℤ) (k : ℕ) :
    deg (mulBy A (n ^ k)) = deg (mulBy A n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, deg_mulBy_mul, ih, pow_succ]

open scoped Hom in
/-- The degree of the pointwise `n`-th power of a homomorphism `g : A ⟶ B` is the degree of `g`
times the degree of multiplication by `n` on `A`, since `g ^ n = [n] ≫ g`. -/
@[simp]
theorem deg_zpow (g : A ⟶ B) (n : ℤ) : deg (g ^ n) = deg (mulBy A n) * deg g := by
  rw [show g ^ n = mulBy A n ≫ g by rw [mulBy_eq_zpow, Hom.zpow_comp, Category.id_comp],
    deg_comp _ _ le_rfl]

/-- Isogenous abelian varieties have the same degree of multiplication by every integer: an
isogeny `f` commutes with multiplication by `n` and has nonzero degree. -/
theorem IsIsogeny.deg_mulBy_eq {f : A ⟶ B} (hf : IsIsogeny f) (n : ℤ) :
    deg (mulBy A n) = deg (mulBy B n) := by
  have h := congrArg deg (mulBy_comp n f)
  rw [deg_comp _ _ le_rfl, deg_comp _ _ hf.dim_eq.ge] at h
  exact Nat.eq_of_mul_eq_mul_right (deg_pos hf) (h.trans (mul_comm _ _))

/-- The degree of a homomorphism of abelian varieties is unchanged by any extension of the
ground field. -/
@[simp]
theorem deg_baseChange (f : A ⟶ B) (L : Type u) [Field L] [Algebra K L] :
    deg (Hom.baseChange f L) = deg f := by
  by_cases hf : IsIsogeny f
  · let s : Spec (.of L) := IsLocalRing.closedPoint L
    rw [(hf.baseChange L).deg_eq_groupScheme_degree s, forget₂Grp_map_baseChange]
    let h := hf.isogenyOfDegree_deg.baseChange (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    let eA := eqToIso (congrArg (CommGrp.forget₂Grp _).obj (commGrpMk_baseChange_toOver A L))
    let eB := eqToIso (congrArg (CommGrp.forget₂Grp _).obj (commGrpMk_baseChange_toOver B L))
    have hA := GroupScheme.isogenyOfDegree_one_of_isIso (f := eA.hom)
    have hB := GroupScheme.isogenyOfDegree_one_of_isIso (f := eB.inv)
    calc
      GroupScheme.degree _ s = 1 * (deg f * 1) := (hA.comp (h.comp hB)).degree_eq s
      _ = deg f := by rw [one_mul, mul_one]
  · rw [(deg_eq_zero_iff _).mpr (hf ∘ (isIsogeny_baseChange_iff f L).mp),
      (deg_eq_zero_iff _).mpr hf]

end TauCeti.AlgebraicGeometry.AbelianVariety
