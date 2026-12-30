/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Basic
public import TauCeti.GroupTheory.FixedSubgroup.Coset
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.LocalRing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Descent
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Galois-fixed points of Schubert cells

Let `L` be a field, `A` a discrete valuation ring that is an `L`-algebra, and `B` its fraction
field. Let `μ` be a cocharacter of an affine group `G` over `L`. The *Schubert cell* of `μ` is the
set `G(A) μ(ϖ) G(A) / G(A)` of cosets in `G(B) / G(A)`, where `ϖ` is a uniformizer of `A`
(`TauCeti.Cocharacter.schubertCell`). Let a group `Γ` act compatibly on `A` and `B`, and trivially
on `L`. The main example is `A = B_dR⁺`, with a Galois group acting on it.

A rational point `g ∈ G(L)` defines the coset `g μ(ϖ) G(A)`, which lies in the Schubert cell and is
fixed by `Γ`. This coset depends only on the class of `g` modulo the subgroup `P_G(-μ)(L)` of those
`p` for which `lim_{t → 0} μ(t)⁻¹ p μ(t)` exists. We prove that, conversely, every fixed point of
the Schubert cell comes from a unique class: there is a bijection

`G(L) / P_G(-μ)(L) ≃ (G(A) μ(ϖ) G(A) / G(A))^Γ`

(`TauCeti.Cocharacter.fixedSchubertCellEquiv`) under two hypotheses. The group `G` is smooth, with
`G(L)` Zariski dense in it; and `Γ`-invariant classes of `A` modulo ideals are represented by
elements of `L`. For `B_dR⁺` the second hypothesis is a consequence of the theorems of Tate and Sen.
The bijection does not depend on `ϖ`
(`TauCeti.Cocharacter.coe_fixedSchubertCellEquiv_apply_mk`).

For `G` reductive, `P_G(-μ)` is the parabolic subgroup that stabilizes the filtration defined by the
cocharacter `μ⁻¹`, so the left-hand side parametrizes the `G(L)`-conjugates of this filtration. The
inverse of the bijection is the Białynicki-Birula map on fixed points. For `G = GLₙ` this is the
principle that `Γ`-stable lattices correspond to filtrations, see
`TauCeti.stableLatticeOfTypeEquiv`.

## The proof

As `G(L)` is dense, every point of `G(A)` is a product `g u q` with `g ∈ G(L)`, `u ∈ U_G(μ)(A)` and
`q ∈ P_G(-μ)(A)`. The factor `q` does not change the coset of `μ(ϖ)`, so every point of the cell has
the form `g u μ(ϖ) G(A)`. Conjugation by `μ` grades the functions on `U_G(μ)` by the natural
numbers. The coset of `u μ(ϖ)` is that of `μ(ϖ)` exactly when `u` takes values in `ϖⁿ A` on the
functions of degree `n`. If the coset is fixed by `Γ`, then the reduction of `u` modulo `ϖ` is
fixed by `Γ`, hence rational, and we may assume that it is trivial. An induction on `n` then shows
that `u` takes values in `ϖⁿ A` in degree `n`: modulo `ϖⁿ` these values are invariant, so they come
from `L`, and they are divisible by `ϖ`, so they vanish
(`TauCeti.Cocharacter.exists_mem_unipotent_forall_inv_mul_coeff_mem_span_pow`).

## Main definitions

* `TauCeti.Cocharacter.fixedSchubertCell`: the points of the Schubert cell that are fixed by a group
  acting on the coefficients.
* `TauCeti.Cocharacter.fixedSchubertCellEquiv`: the bijection with `G(L) / P_G(-μ)(L)`.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VI.2.
-/

public section

open WithConv BialgHom

universe u

namespace TauCeti.Cocharacter

/-! ### Fixed points of Schubert cells -/

section SchubertCell

variable {R H K Γ : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K] [Algebra R K]
  [Monoid Γ] {O : Type*} [CommRing O] [Algebra R O] [Algebra O K] [IsScalarTower R O K]
  [MulSemiringAction Γ O] [MulSemiringAction Γ K] [SMulDistribClass Γ O K]
  [SMulCommClass Γ R O] [SMulCommClass Γ R K]
  {l : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] K)}

variable (Γ O) in
/-- The points of the Schubert cell of `l` that are fixed by the action of `Γ` on `G(K) / G(O)`. The
group `Γ` acts compatibly on `O` and `K`, and it acts on points through their values. -/
def fixedSchubertCell (l : H →ₐc[R] LaurentPolynomial R) :
    Set (WithConv (H →ₐ[R] K) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range) :=
  {x ∈ schubertCell O l | ∀ σ : Γ, (AlgHom.mapValue (MulSemiringAction.toAlgHom R K σ)).cosetMap
    (AlgHom.range_mapValue_le_comap_mapValue_toAlgHom σ) x = x}

/-- The defining condition of `fixedSchubertCell`: `x` lies in the Schubert cell of `l` and is fixed
by `Γ`. -/
theorem mem_fixedSchubertCell_iff
    {x : WithConv (H →ₐ[R] K) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range} :
    x ∈ fixedSchubertCell Γ O l ↔ x ∈ schubertCell O l ∧
      ∀ σ : Γ, (AlgHom.mapValue (MulSemiringAction.toAlgHom R K σ)).cosetMap
        (AlgHom.range_mapValue_le_comap_mapValue_toAlgHom σ) x = x :=
  Iff.rfl

/-- The coset of `g` is a fixed point of the Schubert cell of `l` exactly when `g` has relative
position `l` and `g⁻¹ σ(g)` lies in `G(O)` for all `σ`. -/
@[simp]
theorem mk_mem_fixedSchubertCell_iff :
    (g : WithConv (H →ₐ[R] K) ⧸
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range) ∈ fixedSchubertCell Γ O l ↔
        HasRelativePosition O l g ∧
          ∀ σ : Γ, g⁻¹ * AlgHom.mapValue (MulSemiringAction.toAlgHom R K σ) g ∈
            (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R O K)).range :=
  and_congr mk_mem_schubertCell_iff
    (forall_congr' fun _ ↦ MonoidHom.mk_mem_fixedPoints_cosetMap_iff _ _)

end SchubertCell

/-! ### The bijection -/

section Uniformizer

variable {R H A B Γ : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra R A]
  [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
  [SMulCommClass Γ R A] [SMulCommClass Γ R B]
  {l : H →ₐc[R] LaurentPolynomial R} {ϖ : A} {t : Bˣ}

omit [SMulCommClass Γ R A] in
/-- The group `Γ` changes `l(ϖ)` by a factor in `G(A)`, since it sends the uniformizer `ϖ` to a
uniformizer. -/
theorem exists_mapValue_toAlgHom_pointsHom_eq_mul (hϖ : Irreducible ϖ)
    (ht : algebraMap A B ϖ = t) (σ : Γ) :
    ∃ b : WithConv (H →ₐ[R] A),
      AlgHom.mapValue (MulSemiringAction.toAlgHom R B σ) (pointsHom B l t) =
        pointsHom B l t * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) b := by
  rw [mapValue_pointsHom]
  refine exists_pointsHom_eq_mul_mapValue hϖ ht
    (hϖ.map (MulSemiringAction.toRingEquiv Γ A σ)) ?_
  simp [← ht, algebraMap.smul']

/-- For `a ∈ G(A)`, the coset of `a l(ϖ)` is a fixed point of the Schubert cell of `l` exactly when
the points `l(ϖ)⁻¹ a⁻¹ σ(a) l(ϖ)` come from `G(A)`. -/
theorem mk_mapValue_mul_pointsHom_mem_fixedSchubertCell_iff (hϖ : Irreducible ϖ)
    (ht : algebraMap A B ϖ = t) (a : WithConv (H →ₐ[R] A)) :
    ((AlgHom.mapValue (IsScalarTower.toAlgHom R A B) a * pointsHom B l t : WithConv (H →ₐ[R] B)) :
      WithConv (H →ₐ[R] B) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range) ∈
        fixedSchubertCell Γ A l ↔
      ∀ σ : Γ, (pointsHom B l t)⁻¹ * AlgHom.mapValue (IsScalarTower.toAlgHom R A B)
        (a⁻¹ * AlgHom.mapValue (MulSemiringAction.toAlgHom R A σ) a) * pointsHom B l t ∈
          (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range := by
  rw [mk_mem_fixedSchubertCell_iff, hasRelativePosition_mapValue_mul_iff,
    and_iff_right (hasRelativePosition_pointsHom l hϖ ht)]
  refine forall_congr' fun σ ↦ ?_
  obtain ⟨b, hb⟩ := exists_mapValue_toAlgHom_pointsHom_eq_mul (l := l) hϖ ht σ
  rw [map_mul (AlgHom.mapValue (MulSemiringAction.toAlgHom R B σ)), hb,
    AlgHom.mapValue_toAlgHom_mapValue_eq, ← mul_assoc,
    ← mul_assoc, Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.mpr ⟨b, rfl⟩), map_mul,
    map_inv, mul_inv_rev]
  simp only [mul_assoc]

/-- For a point `g ∈ G(R)`, the coset of `g l(ϖ)` is a fixed point of the Schubert cell. -/
theorem mk_mapValue_ofId_mul_pointsHom_mem_fixedSchubertCell (hϖ : Irreducible ϖ)
    (ht : algebraMap A B ϖ = t) (g : WithConv (H →ₐ[R] R)) :
    ((AlgHom.mapValue (Algebra.ofId R B) g * pointsHom B l t : WithConv (H →ₐ[R] B)) :
      WithConv (H →ₐ[R] B) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range) ∈
        fixedSchubertCell Γ A l := by
  rw [← AlgHom.mapValue_mapValue_ofId (IsScalarTower.toAlgHom R A B),
    mk_mapValue_mul_pointsHom_mem_fixedSchubertCell_iff hϖ ht]
  intro σ
  rw [AlgHom.mapValue_mapValue_ofId, inv_mul_cancel, map_one, mul_one, inv_mul_cancel]
  exact one_mem _

end Uniformizer

section RationalCoset

variable {L H A B : Type*} [Field L] [CommRing H] [HopfAlgebra L H] [CommRing A] [Algebra L A]
  [CommRing B] [Algebra L B] [Algebra A B] [IsScalarTower L A B]
  {l : H →ₐc[L] LaurentPolynomial L} {ϖ : A} {t : Bˣ}

/-- Let `A → B` be injective and send the nonunit `ϖ` to the unit `t`. Two rational points `g` and
`g'` define the same coset `g l(ϖ) G(A) = g' l(ϖ) G(A)` exactly when they are congruent modulo the
dynamic parabolic `P(-l)`. -/
theorem mk_mapValue_ofId_mul_pointsHom_eq_iff (hAB : Function.Injective (algebraMap A B))
    (hϖ : ¬IsUnit ϖ) (ht : algebraMap A B ϖ = t) {g g' : WithConv (H →ₐ[L] L)} :
    ((AlgHom.mapValue (Algebra.ofId L B) g * pointsHom B l t : WithConv (H →ₐ[L] B)) :
      WithConv (H →ₐ[L] B) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range) =
        (AlgHom.mapValue (Algebra.ofId L B) g' * pointsHom B l t : WithConv (H →ₐ[L] B)) ↔
      (g : WithConv (H →ₐ[L] L) ⧸ parabolic L l.oppositeCocharacter) = g' := by
  rw [QuotientGroup.eq, QuotientGroup.eq,
    ← pointsHom_mul_mapValue_ofId_mul_inv_mem_range_iff hAB hϖ ht,
    pointsHom_oppositeCocharacter, map_inv, inv_inv, map_mul, map_inv]
  simp only [mul_inv_rev, mul_assoc]

end RationalCoset

section Bijection

variable {L H : Type u} {A B Γ : Type*} [Field L] [CommRing H] [HopfAlgebra L H]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra L A]
  [CommRing B] [Algebra L B] [Algebra A B] [IsScalarTower L A B]
  [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
  [SMulCommClass Γ L A] [SMulCommClass Γ L B]
  {l : H →ₐc[L] LaurentPolynomial L} {ϖ : A} {t : Bˣ}

variable [Algebra.Smooth L H] [IsFractionRing A B]
  (hG : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[L] L))) = ⊥)
  (hinv : ∀ (I : Ideal A) (a : A), (∀ σ : Γ, σ • a - a ∈ I) → ∃ c : L, a - algebraMap L A c ∈ I)

-- The inclusion of `A` in `B`, which induces `G(A) → G(B)`.
local notation "φ" => IsScalarTower.toAlgHom L A B

include hG hinv in
/-- **Fixed points of the Schubert cell are rational.** Let `G` be a smooth affine group over a
field `L` with Zariski dense rational points, and suppose that `Γ`-invariant classes of `A` modulo
ideals come from `L`. Then every fixed point of the Schubert cell of `l` is the coset of `g l(ϖ)`
for a rational point `g ∈ G(L)`. -/
theorem exists_mk_mapValue_ofId_mul_pointsHom_eq (hϖ : Irreducible ϖ) (ht : algebraMap A B ϖ = t)
    {x : WithConv (H →ₐ[L] B) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range}
    (hx : x ∈ fixedSchubertCell Γ A l) :
    ∃ g : WithConv (H →ₐ[L] L),
      ((AlgHom.mapValue (Algebra.ofId L B) g * pointsHom B l t : WithConv (H →ₐ[L] B)) :
        WithConv (H →ₐ[L] B) ⧸ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range) =
          x := by
  have hAB : Function.Injective (algebraMap A B) := IsFractionRing.injective A B
  have hφ (g : WithConv (H →ₐ[L] L)) : AlgHom.mapValue φ (AlgHom.mapValue (Algebra.ofId L A) g) =
    AlgHom.mapValue (Algebra.ofId L B) g := AlgHom.mapValue_mapValue_ofId _ _
  -- Write `x` as the coset of `g u l(ϖ)`, with `g` rational and `u ∈ U(l)(A)`.
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨hy, -⟩ := mk_mem_fixedSchubertCell_iff.mp hx
  rw [hasRelativePosition_iff_mem_doubleCoset hϖ ht, DoubleCoset.mem_doubleCoset] at hy
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hy
  obtain ⟨g, -, u, hu, q, hq, rfl⟩ := l.exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot hG a
  have hxu : ((AlgHom.mapValue φ (AlgHom.mapValue (Algebra.ofId L A) g * u * q) * pointsHom B l t *
      AlgHom.mapValue φ b : WithConv (H →ₐ[L] B)) :
        WithConv (H →ₐ[L] B) ⧸ (AlgHom.mapValue (H := H) φ).range) =
      (AlgHom.mapValue φ (AlgHom.mapValue (Algebra.ofId L A) g * u) * pointsHom B l t :
        WithConv (H →ₐ[L] B)) := by
    obtain ⟨c, hc⟩ := pointsHom_mul_mul_inv_mem_range_of_mem_parabolic (B := B) ht hq
    rw [pointsHom_oppositeCocharacter, map_inv, inv_inv] at hc
    refine (QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨c * b, ?_⟩)).symm
    rw [map_mul, hc, map_mul _ _ q]
    group
  rw [hxu] at hx ⊢
  -- As the coset is fixed, `u⁻¹ σ(u)` is integral after conjugation by `l(ϖ)`.
  have hσ (σ : Γ) : (pointsHom B l t)⁻¹ * AlgHom.mapValue φ
      (u⁻¹ * AlgHom.mapValue (MulSemiringAction.toAlgHom L A σ) u) * pointsHom B l t ∈
        (AlgHom.mapValue (H := H) φ).range := by
    have h := (mk_mapValue_mul_pointsHom_mem_fixedSchubertCell_iff hϖ ht _).mp hx σ
    rwa [map_mul (AlgHom.mapValue (MulSemiringAction.toAlgHom L A σ)),
      AlgHom.mapValue_mapValue_ofId, mul_inv_rev, mul_assoc u⁻¹, inv_mul_cancel_left] at h
  -- Descend `u` to a rational point `c` of `U(l)`, up to a factor that does not change the coset.
  obtain ⟨c, hc, hcu⟩ := exists_mem_unipotent_forall_inv_mul_coeff_mem_span_pow (Γ := Γ)
    (fun _ ↦ hinv _) hu fun σ ↦ (inv_pointsHom_mul_mul_mem_range_iff hAB ht
      (unipotent_le_parabolic (mul_mem (inv_mem hu) (unipotent_le_comap _ hu)))).mp (hσ σ)
  obtain ⟨d, hd⟩ := (inv_pointsHom_mul_mul_mem_range_iff hAB ht (unipotent_le_parabolic
    (mul_mem (inv_mem (unipotent_le_comap _ hc)) hu))).mpr hcu
  refine ⟨g * c, QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨d, ?_⟩)⟩
  rw [hd, map_mul, map_mul, map_mul, map_inv, hφ, hφ]
  group

/-- **Fixed points of Schubert cells and filtrations.** Let `G` be a smooth affine group over a
field `L` with Zariski dense rational points, `A` a discrete valuation ring over `L` with fraction
field `B`, and `Γ` a group acting on them such that `Γ`-invariant classes of `A` modulo ideals come
from `L`. For every cocharacter `l` of `G`, sending `g` to the coset of `g l(ϖ)` is a bijection
`G(L) / P_G(-l)(L) ≃ (G(A) l(ϖ) G(A) / G(A))^Γ`. It is the same for all uniformizers `ϖ`, see
`coe_fixedSchubertCellEquiv_apply_mk`. -/
noncomputable def fixedSchubertCellEquiv (l : H →ₐc[L] LaurentPolynomial L) :
    WithConv (H →ₐ[L] L) ⧸ parabolic L l.oppositeCocharacter ≃
      (fixedSchubertCell Γ A l : Set (WithConv (H →ₐ[L] B) ⧸
        (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range)) :=
  have h := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit A B
  have hϖ := h.choose_spec.choose_spec.1
  have ht := h.choose_spec.choose_spec.2
  have hAB := IsFractionRing.injective A B
  Equiv.ofBijective
    (Quotient.lift
      (fun g ↦ ⟨_, mk_mapValue_ofId_mul_pointsHom_mem_fixedSchubertCell hϖ ht g⟩) fun _ _ hg ↦
        Subtype.ext ((mk_mapValue_ofId_mul_pointsHom_eq_iff hAB hϖ.not_isUnit ht).mpr
          (Quotient.sound hg)))
    ⟨fun x y hxy ↦ by
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      exact (mk_mapValue_ofId_mul_pointsHom_eq_iff hAB hϖ.not_isUnit ht).mp
        (congrArg Subtype.val hxy),
    fun x ↦ by
      obtain ⟨g, hg⟩ := exists_mk_mapValue_ofId_mul_pointsHom_eq hG hinv hϖ ht x.property
      exact ⟨g, Subtype.ext hg⟩⟩

/-- The bijection `fixedSchubertCellEquiv` sends the class of `g ∈ G(L)` to the coset of `g l(ϖ)`,
for every uniformizer `ϖ` of `A`. -/
theorem coe_fixedSchubertCellEquiv_apply_mk (hϖ : Irreducible ϖ) (ht : algebraMap A B ϖ = t)
    (g : WithConv (H →ₐ[L] L)) :
    (fixedSchubertCellEquiv (B := B) hG hinv l
      (g : WithConv (H →ₐ[L] L) ⧸ parabolic L l.oppositeCocharacter)).val =
        ((AlgHom.mapValue (Algebra.ofId L B) g * pointsHom B l t : WithConv (H →ₐ[L] B)) :
          WithConv (H →ₐ[L] B) ⧸
            (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range) := by
  have h := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit A B
  obtain ⟨b, hb⟩ := exists_pointsHom_eq_mul_mapValue (l := l) h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2 hϖ ht
  refine QuotientGroup.eq.mpr ⟨b, ?_⟩
  rw [hb]
  group

/-- The inverse of `fixedSchubertCellEquiv` sends the coset of `g l(ϖ)`, for `g ∈ G(L)` and any
uniformizer `ϖ` of `A`, to the class of `g`. -/
theorem fixedSchubertCellEquiv_symm_apply_mk (hϖ : Irreducible ϖ) (ht : algebraMap A B ϖ = t)
    (g : WithConv (H →ₐ[L] L)) :
    (fixedSchubertCellEquiv (B := B) hG hinv l).symm
      ⟨_, mk_mapValue_ofId_mul_pointsHom_mem_fixedSchubertCell hϖ ht g⟩ = g :=
  (Equiv.symm_apply_eq _).mpr
    (Subtype.ext (coe_fixedSchubertCellEquiv_apply_mk hG hinv hϖ ht g).symm)

end Bijection

end TauCeti.Cocharacter
