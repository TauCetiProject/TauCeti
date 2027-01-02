/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Diagonalizable
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Restriction of twisted class functions to a diagonalizable subgroup

Let `G = Spec H` be an affine group over a commutative semiring `R`, let `σ` be an endomorphism of
`G`, and let `D(X) → G` be a homomorphism from a diagonalizable group, given by
`π : H →ₐc[R] R[X]`. Suppose that `σ` acts on `D(X)` through an endomorphism `f` of the character
group `X`. A twisted class function of `G` for `σ` restricts to a twisted class function of `D(X)`
for `f`, that is to an element of the group algebra `R[X ^ f]` of the characters fixed by `f`.

The restriction has a further symmetry. Suppose that a point `n` of `G` with values in an algebra
`B` acts on `D(X)` through `w : X → X` and that `n σ(n)⁻¹` is the point of `D(X)` with character
`c`. Then the restriction `q` satisfies `q(w(t) c) = q(t)` over `B`. If `w` is injective, then its
coefficients satisfy `q_{w x} = c(x) q_x` in `B`. If `σ(n) = n`, then one can take `c = 1`. The
automorphisms `w` that come from rational points `n` with `σ(n) = n` form the group
`weylGroupOfFixedPoints σ π`, and restriction is an algebra map from the twisted class functions to
its invariants in `R[X ^ f]`.

Let `G` be a connected reductive group over an algebraically closed field with a pinning, and let
`σ` be an automorphism of `G` that preserves this pinning. For the maximal torus of the pinning this
map is an isomorphism. That theorem is not proved here. The file contains two criteria. For
injectivity it is enough that the coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`,
is injective. For surjectivity it is enough that there are a set `Δ` of characters, for instance the
dominant ones, that meets the orbit of every character fixed by `f` under
`weylGroupOfFixedPoints σ π`, and an integral height, nonnegative on the fixed characters in `Δ`,
for which each of these is the leading character of a twisted class function. In characteristic
zero, injectivity for reductive groups is proved in
`TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Reductive`. Surjectivity for the torus of
a based root datum is proved, under explicit hypotheses, in
`TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.HighestWeight`.

## Main definitions

* `BialgHom.twistedClassFunctionsRestrictFixed`: restriction as a map to `R[X ^ f]`.
* `BialgHom.twistedClassFunctionsRestrict`: restriction as a map to the invariants.

## Main results

* `BialgHom.ConjugatesBy.algebraMap_coeff_apply_of_mem_twistedClassFunctions`: the relation between
  the coefficients at `x` and `w x`.
* `BialgHom.twistedClassFunctionsRestrict_injective`: the criterion for injectivity.
* `BialgHom.twistedClassFunctionsRestrict_surjective`: the criterion for surjectivity.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.3.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965), §6,
  for the case `σ = 1`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv
open scoped TensorProduct

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X] {f : X →* X}
variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H] {σ : H →ₐc[R] H}
variable (π : H →ₐc[R] MonoidAlgebra R X)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **Restriction of twisted class functions to a diagonalizable group.** If `σ` acts on `D(X)`
through `f`, then the restriction of a twisted class function to `D(X)` is a combination of the
characters fixed by `f`. This is the resulting algebra map to `R[X ^ f]`. -/
def twistedClassFunctionsRestrictFixed :
    twistedClassFunctions σ →ₐ[R] MonoidAlgebra R (fixedSubgroup f) :=
  (fixedCharactersEquiv R f).symm.toAlgHom.comp (twistedClassFunctionsMap π hσ)

/-- The restriction to `D(X)` has the same coefficients as `π p`. -/
@[simp]
theorem coeff_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ)
    (x : fixedSubgroup f) :
    (twistedClassFunctionsRestrictFixed π hσ p).coeff x = (π p).coeff x := by
  simp [twistedClassFunctionsRestrictFixed]

/-- The restriction to `D(X)`, as a function on `D(X)`, is `π p`. -/
@[simp]
theorem mapDomain_twistedClassFunctionsRestrictFixed (p : twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain Subtype.val (twistedClassFunctionsRestrictFixed π hσ p) =
      π p := by
  rw [← MonoidAlgebra.coe_fixedCharactersEquiv, twistedClassFunctionsRestrictFixed,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    coe_twistedClassFunctionsMap]

/-- The value of the restriction at the restriction to `X ^ f` of a character `χ` is the value of
the twisted class function at the point of `D(X)` with character `χ`. -/
theorem point_twistedClassFunctionsRestrictFixed {A : Type*} [CommSemiring A] [Algebra R A]
    (χ : X →* Aˣ) (p : twistedClassFunctions σ) :
    point (χ.comp (fixedSubgroup f).subtype) (twistedClassFunctionsRestrictFixed π hσ p) =
      (π.mapDomain (toConv (point χ))).ofConv p := by
  have h : point (R := R) (χ.comp (fixedSubgroup f).subtype) =
      (point χ).comp (MonoidAlgebra.mapDomainBialgHom R (fixedSubgroup f).subtype) := by
    simpa [pointsMap_apply, pointsMulEquiv_symm_apply] using
      congrArg ofConv (pointsMap_pointsMulEquiv_symm_apply (fixedSubgroup f).subtype χ).symm
  rw [mapDomain_apply_apply, ← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, h,
    AlgHom.comp_apply, coe_toAlgHom, TauCeti.MonoidAlgebra.coe_mapDomainBialgHom,
    Subgroup.coe_subtype, ofConv_toConv]

/-- **A criterion for injectivity.** A twisted class function is determined by its restriction to
`D(X)` if the coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrictFixed_injective
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrictFixed π hσ) := by
  intro p q hpq
  have hπ : π p = π q := by
    rw [← mapDomain_twistedClassFunctionsRestrictFixed π hσ p, hpq,
      mapDomain_twistedClassFunctionsRestrictFixed]
  refine Subtype.ext (h ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mem_twistedClassFunctions_iff.mp p.property,
    mem_twistedClassFunctions_iff.mp q.property]
  simp [hπ]

variable {π}

/-- Suppose that a point `n` with values in `B` acts on `D(X)` through `w`, and that `n σ(n)⁻¹` is
the point of `D(X)` with character `c`. Then the restriction `q` of a twisted class function
satisfies `q(w(t) c) = q(t)`, as a function over `B`. -/
theorem ConjugatesBy.mapDomain_charTwist_of_mem_twistedClassFunctions {B : Type*} [CommSemiring B]
    [Algebra R B] {n : WithConv (H →ₐ[R] B)} {w : X →* X} (h : π.ConjugatesBy n w) {c : X →* Bˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) :
    MonoidAlgebra.mapDomain w
        (MonoidAlgebra.charTwist c (MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) (π p))) =
      MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) (π p) := by
  let ι := IsScalarTower.toAlgHom R B (MonoidAlgebra B X)
  let t := groupLikePoint R B (.id X)
  have ht : t.ofConv = MonoidAlgebra.mapAlgHom X (Algebra.ofId R B) := by
    ext x
    simp [t]
  -- The function `q(w(t) c)` for the universal point `t`.
  have hw : (pointsMap w t * AlgHom.mapValue ι (toConv (point c))).ofConv =
      (((MonoidAlgebra.mapDomainAlgHom B B w).comp
        (MonoidAlgebra.charTwist c).toAlgHom).restrictScalars R).comp
          (MonoidAlgebra.mapAlgHom X (Algebra.ofId R B)) := by
    refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext)
    rw [MonoidAlgebra.convMul_algHom_single_one, pointsMap_groupLikePoint]
    simp [ι, MonoidAlgebra.single_mul_single]
  -- The twisted conjugate of `t` by `n` is `w(t) c`.
  have hpt : AlgHom.mapValue ι n * π.mapDomain t * (σ.mapDomain (AlgHom.mapValue ι n))⁻¹ =
      π.mapDomain (pointsMap w t * AlgHom.mapValue ι (toConv (point c))) :=
    calc
      _ = π.mapDomain (pointsMap w t) * AlgHom.mapValue ι (n * (σ.mapDomain n)⁻¹) := by
        rw [h.mapValue_mul_mapDomain, mapDomain_mapValue_apply, map_mul, map_inv, mul_assoc]
      _ = _ := by rw [hn, map_mul, mapDomain_mapValue_apply]
  have hq := apply_mul_mul_inv_of_mem_twistedClassFunctions hp (AlgHom.mapValue ι n)
    (π.mapDomain t)
  rw [hpt, mapDomain_apply_apply, mapDomain_apply_apply, hw, ht] at hq
  simpa using hq

/-- **The symmetry of the restriction of a twisted class function.** Suppose that a point `n` with
values in `B` acts on `D(X)` through an injective `w`, and that `n σ(n)⁻¹` is the point of `D(X)`
with character `c`. Then, in `B`, the coefficient at `w x` is `c x` times the coefficient at `x`. -/
theorem ConjugatesBy.algebraMap_coeff_apply_of_mem_twistedClassFunctions {B : Type*}
    [CommSemiring B] [Algebra R B] {n : WithConv (H →ₐ[R] B)} {w : X →* X}
    (h : π.ConjugatesBy n w) (hw : Function.Injective w) {c : X →* Bˣ}
    (hn : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point c))) {p : H}
    (hp : p ∈ twistedClassFunctions σ) (x : X) :
    algebraMap R B ((π p).coeff (w x)) = c x * algebraMap R B ((π p).coeff x) := by
  have hq := congrArg (·.coeff (w x)) (h.mapDomain_charTwist_of_mem_twistedClassFunctions hn hp)
  simpa [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective hw,
    Algebra.ofId_apply] using hq.symm

variable (π)

/-- **Twisted class functions restrict to invariants** of the Weyl group of the fixed points of
`σ`. -/
theorem twistedClassFunctionsRestrictFixed_mem_weylInvariantsOfFixedPoints
    (p : twistedClassFunctions σ) :
    twistedClassFunctionsRestrictFixed π hσ p ∈ weylInvariantsOfFixedPoints σ π f := by
  refine mem_weylInvariantsOfFixedPoints_iff.mpr fun w hw ↦ ?_
  obtain ⟨n, hn, h⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp hw
  have hc : n * (σ.mapDomain n)⁻¹ = π.mapDomain (toConv (point (1 : X →* Rˣ))) := by
    rw [hn, mul_inv_cancel, ← pointsMulEquiv_symm_apply, map_one, map_one]
  rw [mapDomain_twistedClassFunctionsRestrictFixed, MonoidAlgebra.domCongr_eq_mapDomainRingHom,
    MonoidAlgebra.mapDomainRingHom_apply]
  simpa using h.mapDomain_charTwist_of_mem_twistedClassFunctions hc p.property

/-- **The twisted Chevalley restriction map**: restriction of twisted class functions to a
diagonalizable group `D(X) → G`, as an algebra map to the invariants in `R[X ^ f]` of the Weyl
group of the fixed points of `σ`. -/
def twistedClassFunctionsRestrict :
    twistedClassFunctions σ →ₐ[R] weylInvariantsOfFixedPoints σ π f :=
  (twistedClassFunctionsRestrictFixed π hσ).codRestrict _
    (twistedClassFunctionsRestrictFixed_mem_weylInvariantsOfFixedPoints π hσ)

@[simp]
theorem coe_twistedClassFunctionsRestrict (p : twistedClassFunctions σ) :
    (twistedClassFunctionsRestrict π hσ p : MonoidAlgebra R (fixedSubgroup f)) =
      twistedClassFunctionsRestrictFixed π hσ p :=
  (rfl)

/-- **A criterion for injectivity.** The twisted Chevalley restriction map is injective if the
coordinate map of `(t, g) ↦ g⁻¹ t σ(g)`, from `D(X) × G` to `G`, is injective. -/
theorem twistedClassFunctionsRestrict_injective
    (h : Function.Injective ((Algebra.TensorProduct.map (π : H →ₐ[R] MonoidAlgebra R X)
      (AlgHom.id R H)).comp (twoSidedTranslationCoactAlgHom (.id R H) σ))) :
    Function.Injective (twistedClassFunctionsRestrict π hσ) := fun _ _ hpq ↦
  twistedClassFunctionsRestrictFixed_injective π hσ h (congrArg Subtype.val hpq)

end

/-! ### Surjectivity -/

section Surjective

variable {R H X : Type*} [CommGroup X] {f : X →* X}
variable [CommRing R] [CommSemiring H] [HopfAlgebra R H] {σ : H →ₐc[R] H}

/-- Correct the coefficients of largest height: suppose that `q` has no coefficient in `Δ` of height
greater than `n`. Then some twisted class function restricts to a function with the same
coefficients as `q` at the characters in `Δ` of height at least `n`. -/
private theorem exists_mem_twistedClassFunctions_coeff_eq {π : H →ₐc[R] MonoidAlgebra R X}
    {ht : X → ℤ} {Δ : Set X}
    (hex : ∀ x ∈ Δ, f x = x → ∃ p ∈ twistedClassFunctions σ, (π p).coeff x = 1 ∧
      ∀ y ∈ Δ, f y = y → y ≠ x → (π p).coeff y ≠ 0 → ht y < ht x) {n : ℤ}
    {q : MonoidAlgebra R (fixedSubgroup f)}
    (hq : ∀ y : fixedSubgroup f, (y : X) ∈ Δ → n < ht y → q.coeff y = 0) :
    ∃ r ∈ twistedClassFunctions σ, ∀ y : fixedSubgroup f, (y : X) ∈ Δ → n ≤ ht y →
      (π r).coeff y = q.coeff y := by
  classical
  choose! p hpσ hpx hpy using hex
  let S : Finset (fixedSubgroup f) := {y ∈ q.coeff.support | (y : X) ∈ Δ ∧ ht y = n}
  refine ⟨∑ y ∈ S, q.coeff y • p y, sum_mem fun y hy ↦ Subalgebra.smul_mem _
    (hpσ y (Finset.mem_filter.mp hy).2.1 y.property) _, fun y hy hny ↦ ?_⟩
  -- At characters of height at least `n`, only the function attached to `y` contributes at `y`.
  have hp : ∀ z ∈ S, q.coeff z * (π (p z)).coeff y = if y = z then q.coeff z else 0 := by
    intro z hz
    obtain ⟨-, hzΔ, hzn⟩ := Finset.mem_filter.mp hz
    split_ifs with hyz
    · rw [hyz, hpx z hzΔ z.property, mul_one]
    · rw [by_contra fun h0 ↦ (hpy z hzΔ z.property y hy y.property
        (fun h ↦ hyz (Subtype.ext h)) h0).not_ge (hzn.trans_le hny), mul_zero]
  simp only [map_sum, map_smul, MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_smul,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl hp, Finset.sum_ite_eq]
  split_ifs with hyS
  · rfl
  · by_contra h0
    have hy0 := Ne.symm h0
    exact hyS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hy0, hy,
      le_antisymm (not_lt.mp fun h ↦ hy0 (hq y hy h)) hny⟩)

variable (π : H →ₐc[R] MonoidAlgebra R X)
  (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

/-- **A criterion for surjectivity.** Let `Δ` be a set of characters, for instance the dominant
ones, that meets the orbit of every character fixed by `f` under the Weyl group of the fixed points
of `σ`. Let `ht` be an integral height that is nonnegative on the fixed characters in `Δ`. Suppose
that every fixed `x` in `Δ` is the leading character of a twisted class function: its restriction
has coefficient `1` at `x`, and its other fixed characters in `Δ` have smaller height. Then the
twisted Chevalley restriction map is surjective. -/
theorem twistedClassFunctionsRestrict_surjective {ht : X → ℤ} {Δ : Set X}
    (hΔ : ∀ x, f x = x → ∃ w ∈ weylGroupOfFixedPoints σ π, w x ∈ Δ)
    (hpos : ∀ x ∈ Δ, f x = x → 0 ≤ ht x)
    (hex : ∀ x ∈ Δ, f x = x → ∃ p ∈ twistedClassFunctions σ, (π p).coeff x = 1 ∧
      ∀ y ∈ Δ, f y = y → y ≠ x → (π p).coeff y ≠ 0 → ht y < ht x) :
    Function.Surjective (twistedClassFunctionsRestrict π hσ) := by
  -- Induct on a strict upper bound for the heights of the characters of the invariant in `Δ`.
  suffices h : ∀ (n : ℕ) (q : weylInvariantsOfFixedPoints σ π f),
      (∀ y : fixedSubgroup f, (y : X) ∈ Δ → n ≤ ht y → q.val.coeff y = 0) →
        q ∈ (twistedClassFunctionsRestrict π hσ).range by
    intro q
    obtain ⟨n, hn⟩ := (q.val.coeff.support.image fun y : fixedSubgroup f ↦ ht y).bddAbove
    refine h (n + 1).toNat q fun y _ hy ↦ by_contra fun h0 ↦ ?_
    have := hn (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h0))
    omega
  intro n
  induction n with
  | zero =>
    intro q hq
    suffices h0 : q = 0 from h0 ▸ zero_mem _
    refine Subtype.ext (MonoidAlgebra.ext <| Finsupp.ext fun x ↦ by_contra fun hx ↦ ?_)
    obtain ⟨w, hw, hwx⟩ := hΔ x x.property
    obtain ⟨y, hy, hyx⟩ :=
      exists_coe_eq_apply_and_coeff_eq_of_mem_weylInvariantsOfFixedPoints q.property hw hx
    rw [← hy] at hwx
    exact hx (hyx.symm.trans (hq y hwx (hpos y hwx y.property)))
  | succ n ih =>
    intro q hq
    obtain ⟨r, hr, hrq⟩ := exists_mem_twistedClassFunctions_coeff_eq hex (n := n) (q := q)
      fun y hy h ↦ hq y hy (by push_cast; omega)
    rw [← sub_add_cancel q (twistedClassFunctionsRestrict π hσ ⟨r, hr⟩)]
    refine add_mem (ih _ fun y hy hny ↦ ?_) ⟨_, rfl⟩
    rw [AddSubgroupClass.coe_sub, MonoidAlgebra.coeff_sub, sub_apply,
      coe_twistedClassFunctionsRestrict, coeff_twistedClassFunctionsRestrictFixed, hrq y hy hny,
      sub_self]

end Surjective

end BialgHom
