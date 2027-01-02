/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OneParameter
public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Isogeny
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.Basic
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.LinearAlgebra.Dual.FiniteIndex
import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.RingTheory.Algebraic.Basic

/-!
# The isogeny of root data induced by an isogeny of split groups

Let `k` be a field of exponential characteristic `p`. Let `G` and `G'` be affine groups of finite
type over `k` with split maximal tori `T` and `T'` and with root groups for reduced root data `P`
and `P'` (`TauCeti.SplitMaximalTorus.RootGroups`). Let `G' → G` be a homomorphism that maps `T'` to
`T`, and let `u : X(T) → X(T')` be the induced map of characters. This file proves that, if `G'` is
smooth, an isogeny `G' → G` with `u` injective induces an isogeny of root data: there are a
bijection `i ↦ f(i)` from the roots of `G` to those of `G'` and numbers `n_i` such that

* `u(α_i) = p ^ n_i α_{f(i)}`, and the transpose of `u` maps `α_{f(i)}^∨` to `p ^ n_i α_i^∨`;
* the isogeny maps the point `x_{f(i)}(a)` of the root group to `x_i(c_i a ^ p ^ n_i)`, with
  `c_i ≠ 0`.

If the isogeny is moreover central, then all exponents `p ^ n_i` are `1`, so that `u` belongs to a
morphism of root data. The group `G'` is smooth if it is connected
(`TauCeti.SplitMaximalTorus.RootGroups.algebraSmooth`). The results on a single root hold over a
domain if the cotangent space of `G` at the identity is projective, apart from the one on central
kernels, which is stated over a field.

This direction of the isogeny theorem holds in every characteristic. The other
direction, which constructs the isogeny from the morphism of root data, is
`TauCeti.SplitMaximalTorus.RootModel.exists_isCentralIsogeny_of_rootPairingHom` in characteristic
zero.

Groups are written as coordinate Hopf algebras, so the homomorphism `G' → G` is a morphism
`φ : H ⟶ H'` from the coordinate ring of `G` to that of `G'`. The hypothesis that `u` is injective
says that `T' → T` is surjective. An isogeny maps maximal tori onto maximal tori, so the hypothesis
should be automatic for isogenies, but this is not proved here.

## Outline of the proof

Since `T'` acts on the composite `𝔾ₐ → G' → G` of `x_j` through the character `α_j`, the
classification of such homomorphisms
(`TauCeti.SplitMaximalTorus.RootGroups.exists_eq_iterateFrobeniusBialgHom_comp`) gives the root `i`
of `G`, the exponent and the constant. For the coroots, apply the homomorphism to the relation

`x_j(t - 1) x_{-j}(1) = x_{-j}(t⁻¹) α_j^∨(t) x_j(1 - t⁻¹)`

over the field of rational functions in `t`, and compare it with the relation between `x_i` and
`x_{-i}` in `G`. The factors of a product in `U₋ᵢ T Uᵢ` are unique, which gives the image of
`α_j^∨(t)`. Different roots `j` give different roots `i`, as `P'` is reduced. For an isogeny all
roots `i` occur, because `Lie G` and `Lie G'` have the same dimension.

If the kernel is central, then the differential of `G' → G` is injective on the root spaces. For
`p ^ n ≠ 1` the differential of `a ↦ x_i(c a ^ p ^ n)` is zero, so all exponents are `1`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.exists_rootHom_comp_eq`: the image of a root group of `G'`.
* `TauCeti.SplitMaximalTorus.RootGroups.coroot'_map_eq_of_rootHom_comp_eq`: the image of a coroot of
  `G'`.
* `TauCeti.SplitMaximalTorus.RootGroups.pow_eq_one_of_isCentral`: if the kernel is central, then the
  exponents are `1`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_rootPairingIsogeny`: **an isogeny of split groups
  induces an isogeny of root data**.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_rootPairingHom`: **a central isogeny of split groups
  induces a morphism of root data**.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 23 (isogenies of root data and the isogeny
  theorem).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, 6.8, and Exposé XXII,
  Section 4.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

section Ring

variable {R : Type u} [CommRing R] {H H' : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.FiniteType R H'] {r r' : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'}
  {Y' : Type w'} [AddCommGroup Y'] {T : SplitMaximalTorus R H r} {T' : SplitMaximalTorus R H' r'}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {P' : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'}
  {φ : H ⟶ H'}

/-- If the homomorphism `G' → G` maps the root group of `j` to that of `i` as in
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootHom_comp_eq`, then it maps the point `x_j(a)` to
`x_i(c a ^ p ^ n)`, for `a` in any `R`-algebra. -/
theorem mapDomain_rootPoints_eq (D : T.RootGroups P) (D' : T'.RootGroups P') {p : ℕ}
    [ExpChar R p] {i : ι} {j : ι'} {n : ℕ} {c : R}
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom R p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom))
    {A : Type*} [CommRing A] [Algebra R A] (a : A) :
    φ.hom.mapDomain (D'.rootPoints j (.ofAdd a)) =
      D.rootPoints i (.ofAdd (algebraMap R A c * a ^ p ^ n)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h,
    mapDomain_iterateFrobeniusBialgHom_comp, mapDomain_scaleBialgHom_comp]

/-- If a homomorphism `G' → G` is nontrivial on the coroot `α_j^∨`, that is, `α_j^∨` does not vanish
on the image of the map `u` of characters, then it is nontrivial on the root group of `j`. -/
theorem rootHom_comp_ne_unitBialgHom_comp_counitBialgHom [Nontrivial R] (D' : T'.RootGroups P')
    {u : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') →₀ ℤ)}
    (hφ : T'.coordinateMap.hom.comp φ.hom =
      (MonoidAlgebra.mapDomainBialgHom R u.toAddMonoidHom.toMultiplicative).comp
        T.coordinateMap.hom) {j : ι'} (hj : ∃ x, P'.coroot' j (u x) ≠ 0) :
    (D'.rootHom j).hom.comp φ.hom ≠
      (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H) := by
  intro h
  have hx : (φ.hom.mapDomain (A := LaurentPolynomial R)).comp (D'.rootPoints j) = 1 := by
    refine MonoidHom.ext fun a ↦ ?_
    rw [← ofAdd_toAdd a, MonoidHom.comp_apply, rootPoints_ofAdd, one_apply]
    refine BialgHom.mapDomain_mapDomain_eq_one (fun y ↦ ?_) _
    rw [← BialgHom.comp_apply, h, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply,
      Bialgebra.unitBialgHom_apply]
  -- So `α_j^∨` vanishes on the image of `u`.
  obtain ⟨x, hx0⟩ := hj
  refine hx0 ?_
  simpa using coroot'_map_eq_of_mapDomain_corootPoints_eq hφ
    LaurentPolynomial.not_isOfFinOrder_genericUnit
    ((D'.map_corootPoints_eq_one hx _).trans (BialgHom.pointsHom_cocharacter_one _ _).symm) x

end Ring

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] {H H' : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.FiniteType R H'] {r r' : ℕ} {ι : Type v} {Y : Type w}
  [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y'] {T : SplitMaximalTorus R H r}
  {T' : SplitMaximalTorus R H' r'} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {P' : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'} {φ : H ⟶ H'}
  {u : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') →₀ ℤ)}
  (hφ : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom R u.toAddMonoidHom.toMultiplicative).comp T.coordinateMap.hom)
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P) (D' : T'.RootGroups P')

include hφ in
/-- **The image of a root group under a homomorphism which maps `T'` onto `T`.** Let `R` be a
domain of exponential characteristic `p`, let the cotangent space of `G` at the identity be
projective, and let `j` be a root of `G'` such that the homomorphism `G' → G` is nontrivial on the
coroot `α_j^∨`. Then there are a root `i` of `G`, a number `n` and a constant `c ≠ 0` such that
`u(i) = p ^ n j` and `G' → G` maps `x_j(a)` to `x_i(c a ^ p ^ n)`. The kernel may have positive
dimension, as for the quotient `GLₙ → PGLₙ`. -/
theorem exists_rootHom_comp_eq [P.IsReduced] (p : ℕ) [ExpChar R p] (hu : Function.Injective u)
    {j : ι'} (hj : ∃ x, P'.coroot' j (u x) ≠ 0) :
    ∃ (i : ι) (n : ℕ) (c : R), c ≠ 0 ∧ u (P.root i) = (p : ℤ) ^ n • P'.root j ∧
      (D'.rootHom j).hom.comp φ.hom =
        (iterateFrobeniusBialgHom R p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom) := by
  have hy := (D'.hasConjugationWeight j).comp φ.hom
  rw [hφ] at hy
  have hχ : ¬IsOfFinOrder (Multiplicative.ofAdd (P'.root j)) :=
    isOfFinOrder_ofAdd_iff.not.mpr (P'.not_isOfFinAddOrder_root j)
  obtain ⟨i, n, c, hc, hi, h⟩ := D.exists_eq_iterateFrobeniusBialgHom_comp p
    ((AddMonoidHom.toMultiplicative_injective_iff _).mpr hu) hχ hy
    (D'.rootHom_comp_ne_unitBialgHom_comp_counitBialgHom hφ hj)
  rw [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, LinearMap.toAddMonoidHom_coe,
    ← ofAdd_nsmul, Multiplicative.ofAdd.apply_eq_iff_eq] at hi
  exact ⟨i, n, c, hc, by rw [← Nat.cast_pow, natCast_zsmul, hi], h⟩

include hφ in
/-- If the root `i` of `G` corresponds to the root `j` of `G'`, then `-i` corresponds to `-j`,
with the same exponent. -/
private theorem exists_rootHom_reflectionPerm_comp_eq [P.IsReduced] {p : ℕ} [ExpChar R p]
    (hu : Function.Injective u) {i : ι} {j : ι'} {n : ℕ}
    (hi : u (P.root i) = (p : ℤ) ^ n • P'.root j) :
    ∃ (n' : ℕ) (c' : R), c' ≠ 0 ∧ p ^ n' = p ^ n ∧
      (D'.rootHom (P'.reflectionPerm j j)).hom.comp φ.hom = (iterateFrobeniusBialgHom R p n').comp
        ((scaleBialgHom c').comp (D.rootHom (P.reflectionPerm i i)).hom) := by
  have hp (n : ℕ) : 0 < (p : ℤ) ^ n := pow_pos (by exact_mod_cast expChar_pos R p) n
  -- By `hi`, the coroot of `-j` does not vanish on the image of the root `i`.
  obtain ⟨i', n', c', hc', hi', h'⟩ :=
    D.exists_rootHom_comp_eq hφ D' p hu (j := P'.reflectionPerm j j) ⟨P.root i, by
      simp [hi, (expChar_pos R p).ne']⟩
  obtain ⟨rfl, hn⟩ : P.reflectionPerm i i = i' ∧ 2 * (p : ℤ) ^ n' = 2 * (p : ℤ) ^ n :=
    P.eq_and_two_mul_eq_of_smul_root_eq_smul_root
      (mul_pos two_pos (add_pos (hp n') (hp n))).ne' <| hu <| by
        simp only [map_zsmul, map_neg, hi, hi', RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self, smul_neg, smul_smul, mul_comm]
  exact ⟨n', c', hc', by exact_mod_cast mul_left_cancel₀ two_ne_zero hn, h'⟩

include hφ in
/-- **The coroots under a homomorphism which maps `T'` onto `T`.** In the setting of
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootHom_comp_eq`, if the homomorphism `G' → G` maps
`x_j(a)` to `x_i(c a ^ p ^ n)` and `u(i) = p ^ n j`, then it maps the coroot `α_j^∨` to
`p ^ n α_i^∨`. In terms of characters, `⟨u(x), α_j^∨⟩ = p ^ n ⟨x, α_i^∨⟩`. -/
theorem coroot'_map_eq_of_rootHom_comp_eq [P.IsReduced] {p : ℕ} [ExpChar R p]
    (hu : Function.Injective u) {i : ι} {j : ι'} {n : ℕ} {c : R}
    (hi : u (P.root i) = (p : ℤ) ^ n • P'.root j)
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom R p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom))
    (x : ULift.{u} (Fin r) →₀ ℤ) : P'.coroot' j (u x) = (p : ℤ) ^ n * P.coroot' i x := by
  obtain ⟨n', c', hc', hn', h'⟩ := D.exists_rootHom_reflectionPerm_comp_eq hφ D' hu hi
  -- Compare the two relations between opposite root groups at the generic point `t`.
  let t := Units.mk0 (RatFunc.X : RatFunc R) RatFunc.transcendental_X.ne_zero
  have ht : ¬IsOfFinOrder t := Units.isOfFinOrder_val.not.mp <|
    isOfFinOrder_iff_pow_eq_one.not.mpr fun ⟨_, hm, h1⟩ ↦ RatFunc.transcendental_X.pow_ne_one hm h1
  let b := algebraMap R (RatFunc R) c * (t - 1 : RatFunc R) ^ p ^ n
  have hs : 1 + b * algebraMap R (RatFunc R) c' ≠ 0 := by
    have h1 : b * algebraMap R (RatFunc R) c' = algebraMap (Polynomial R) (RatFunc R)
        (.C c * (Polynomial.X - 1) ^ p ^ n * .C c') := by
      simp [b, t, RatFunc.algebraMap_eq_C]
    rw [h1, ← map_one (algebraMap (Polynomial R) (RatFunc R)), ← map_add,
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective R))]
    intro h0
    -- Evaluate at `X = 1`.
    have := congrArg (Polynomial.eval 1) h0
    simp [(expChar_pos R p).ne'] at this
  obtain ⟨τ, hτ⟩ : ∃ τ, φ.hom.mapDomain (T'.corootPoints P' j t) =
      T.coordinateMap.hom.mapDomain τ :=
    ⟨_, by rw [mapDomain_corootPoints hφ, BialgHom.pointsHom_cocharacter]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, T.corootPoints P i (Units.mk0 _ hs) = T.coordinateMap.hom.mapDomain σ :=
    ⟨_, by rw [T.corootPoints_def, T.cocharacter_def, BialgHom.pointsHom_cocharacter]⟩
  have h1 := congrArg φ.hom.mapDomain
    (D'.rootPoints_mul_opposite j (t - 1 : RatFunc R) 1 t (by ring))
  have h2 := D.rootPoints_mul_opposite i b (algebraMap R (RatFunc R) c') (Units.mk0 _ hs) rfl
  simp only [map_mul, mapDomain_rootPoints_eq D D' h, mapDomain_rootPoints_eq D D' h', mul_one,
    one_pow, hn', hτ] at h1
  rw [hσ] at h2
  obtain ⟨h3, h4, -⟩ := (D.rootPoints_mul_mapDomain_mul_rootPoints_inj i).mp (h1.symm.trans h2)
  have h5 : Units.mk0 _ hs = t ^ (p : ℤ) ^ n := by
    have hc0 : algebraMap R (RatFunc R) c' ≠ 0 := by
      rw [RatFunc.algebraMap_eq_C]
      exact (map_ne_zero_iff _ RatFunc.C_injective).mpr hc'
    rw [mul_comm, mul_left_inj' hc0, ← Units.val_pow_eq_pow_val, Units.val_inj, inv_pow,
      inv_inj] at h3
    rw [← h3, ← Nat.cast_pow, zpow_natCast]
  rw [h4, ← hσ, h5, corootPoints_def T, ← BialgHom.pointsHom_powCocharacter,
    ← cocharacter_zsmul, cocharacter_def] at hτ
  rw [coroot'_map_eq_of_mapDomain_corootPoints_eq hφ ht hτ x,
    LinearMap.coweightCocharacter_apply]
  simp

end Domain

section Field

variable {k : Type u} [Field k] {H H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.FiniteType k H'] {r r' : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'}
  {Y' : Type w'} [AddCommGroup Y'] {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r'}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {P' : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'}
  {φ : H ⟶ H'}

/-- **Homomorphisms with central kernel have exponent `1` on the root groups.** If the kernel of
`G' → G` is central and a root group of `G'` maps to one of `G` by `x_j(a) ↦ x_i(c a ^ p ^ n)`, then
`p ^ n = 1`, so the map is `x_j(a) ↦ x_i(c a)`. -/
theorem pow_eq_one_of_isCentral (D : T.RootGroups P) (D' : T'.RootGroups P') {p : ℕ} [ExpChar k p]
    (hcent : (CommHopfAlgCat.kernelHopfIdeal φ).IsCentral) {i : ι} {j : ι'} {n : ℕ} {c : k}
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom)) :
    p ^ n = 1 := by
  by_contra hne
  -- The differential of `G' → G` vanishes on the root space of `j`, but it is injective on the
  -- weight spaces for the nontrivial weights.
  have hj : Multiplicative.ofAdd (P'.root j) ≠ 1 := ofAdd_eq_one.not.mpr (P'.ne_zero j)
  have h0 : Derivation.dualCotangentMap φ.hom (D'.rootSpaceEquiv j 1) =
      Derivation.dualCotangentMap φ.hom 0 := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨a, rfl⟩ := Bialgebra.cotangentMap_surjective k H y
    rw [Derivation.dualCotangentMap_apply_cotangentMap, rootSpaceEquiv_apply_cotangentMap,
      ← BialgHom.comp_apply, h, BialgHom.comp_apply, coeff_iterateFrobeniusBialgHom,
      ite_eq_right (Nat.dvd_one.not.mpr hne), zero_smul, map_zero, LinearMap.zero_apply]
  have h1 := CommHopfAlgCat.injOn_dualCotangentMap_adjointWeightSpace_of_isCentral_kernel φ hcent
    T'.coordinateMap.hom hj (D'.rootSpaceEquiv j 1).property (Submodule.zero_mem _) h0
  rw [ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h1
  exact one_ne_zero h1

variable {u : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') →₀ ℤ)}
  (hφ : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k u.toAddMonoidHom.toMultiplicative).comp T.coordinateMap.hom)
  (D : T.RootGroups P) (D' : T'.RootGroups P')

include hφ in
/-- **An isogeny of split groups induces an isogeny of root data.** Let `k` be a field of
exponential characteristic `p`, and let `G'` and `G` be affine groups of finite type with split
maximal tori and root groups for reduced root data `P'` and `P`, with `G'` smooth. Let `G' → G`
be an isogeny that maps `T'` onto `T`, with the injective map `u` of characters. Then `u` is the map
of weight lattices of an isogeny `f` from `P` to `P'` whose exponents are powers of `p`, and the
root groups of corresponding roots are related by `x_{f(i)}(a) ↦ x_i(c_i a ^ p ^ n_i)`. The isogeny
`f` is unique by `TauCeti.RootPairingIsogeny.ext_weightMap`. In characteristic zero `p = 1`, and all
exponents are `1`. -/
theorem exists_rootPairingIsogeny [P.IsReduced] [P'.IsReduced] [Algebra.Smooth k H']
    (p : ℕ) [ExpChar k p] (hiso : CommHopfAlgCat.IsIsogeny φ) (hu : Function.Injective u) :
    ∃ f : RootPairingIsogeny P P', f.weightMap = u ∧ ∃ (n : ι → ℕ) (c : ι → k), ∀ i,
      f.exponent i = (p : ℤ) ^ n i ∧ c i ≠ 0 ∧
        (D'.rootHom (f.indexEquiv i)).hom.comp φ.hom = (iterateFrobeniusBialgHom k p (n i)).comp
          ((scaleBialgHom (c i)).comp (D.rootHom i).hom) := by
  have hfin : u.range.toAddSubgroup.FiniteIndex := by
    have h1 := DiagonalizableGroup.finiteIndex_range_of_finite T'.surjective hφ hiso.finite
    rwa [MonoidHom.coe_toMultiplicative_range, AddSubgroup.finiteIndex_toSubgroup_iff,
      ← LinearMap.range_toAddSubgroup] at h1
  have hp (n : ℕ) : 0 < (p : ℤ) ^ n := pow_pos (by exact_mod_cast expChar_pos k p) n
  have := D.hasRootDatum.finite_index
  have := D'.hasRootDatum.finite_index
  -- As the image of `u` has finite index, no coroot vanishes on it.
  have hj (j : ι') : ∃ x, P'.coroot' j (u x) ≠ 0 := by
    by_contra! h0
    have h1 : P'.coroot' j = 0 := u.dualMap_injective_of_finiteIndex (LinearMap.ext fun x ↦ h0 x)
    have h2 := P'.root_coroot'_eq_pairing j j
    rw [h1, P'.pairing_same, LinearMap.zero_apply] at h2
    exact two_ne_zero h2.symm
  choose σ n c hc hσ h using fun j ↦ D.exists_rootHom_comp_eq hφ D' p hu (hj j)
  have hinj : Function.Injective σ := fun j j' hj ↦
    (P'.eq_and_two_mul_eq_of_smul_root_eq_smul_root
      (mul_pos two_pos (add_pos (hp (n j)) (hp (n j')))).ne' (by rw [← hσ, ← hσ, hj])).1
  have hr : r = r' := by
    have h1 := AddSubgroup.finrank_eq_of_finiteIndex u.range.toAddSubgroup
    have h2 := LinearMap.finrank_range_of_inj hu
    have h3 := h2.symm.trans h1
    simpa using h3
  have hcard : Nat.card ι' = Nat.card ι := by
    have h1 := hiso.finrank_lie_eq
    rw [← (Derivation.cotangentLinearEquiv (R := k) (B := k)).finrank_eq,
      ← (Derivation.cotangentLinearEquiv (R := k) (B := k)).finrank_eq,
      D.hasRootDatum.finrank_dual_cotangentSpace, D'.hasRootDatum.finrank_dual_cotangentSpace,
      hr] at h1
    lia
  have hbij : Function.Bijective σ := (Nat.bijective_iff_injective_and_card σ).mpr ⟨hinj, hcard⟩
  let e : ι ≃ ι' := (Equiv.ofBijective σ hbij).symm
  have he (i : ι) : σ (e i) = i := (Equiv.ofBijective σ hbij).apply_symm_apply i
  refine ⟨.ofWeightMap u hu hfin e (fun i ↦ (p : ℤ) ^ n (e i)) (fun i ↦ hp _) (fun i ↦ ?_)
    fun i x ↦ ?_, RootPairingIsogeny.ofWeightMap_weightMap, fun i ↦ n (e i), fun i ↦ c (e i),
    fun i ↦ ⟨by rw [RootPairingIsogeny.ofWeightMap_exponent], hc _, ?_⟩⟩
  · rw [← hσ, he]
  · rw [D.coroot'_map_eq_of_rootHom_comp_eq hφ D' hu (hσ _) (h _), he]
  · have h1 := h (e i)
    rw [he] at h1
    rwa [RootPairingIsogeny.ofWeightMap_indexEquiv]

include hφ in
/-- **A central isogeny of split groups induces a morphism of root data.** In the situation of
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootPairingIsogeny` let the isogeny `G' → G` be
central. Then `u` maps roots to roots and is the map of weight lattices of a morphism of root data,
which is injective on coweights too. The root groups of corresponding roots are related by
`x_{f(i)}(a) ↦ x_i(c_i a)`, so they are isomorphic. -/
theorem exists_rootPairingHom [P.IsReduced] [P'.IsReduced] [Algebra.Smooth k H']
    (hiso : CommHopfAlgCat.IsCentralIsogeny φ) (hu : Function.Injective u) :
    ∃ f : P.Hom P', f.weightMap = u ∧ Function.Injective f.coweightMap ∧ ∃ c : ι → k, ∀ i,
      c i ≠ 0 ∧ (D'.rootHom (f.indexEquiv i)).hom.comp φ.hom =
        (scaleBialgHom (c i)).comp (D.rootHom i).hom := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  obtain ⟨f, hf, n, c, h⟩ := D.exists_rootPairingIsogeny hφ D' p hiso.isIsogeny hu
  have hn (i : ι) : p ^ n i = 1 :=
    D.pow_eq_one_of_isCentral D' hiso.isCentral_kernelHopfIdeal (h i).2.2
  have h1 (i : ι) : f.exponent i = 1 := by rw [(h i).1]; exact_mod_cast hn i
  refine ⟨f.toHom h1, by simpa using hf, by simpa using f.coweightMap_injective, c, fun i ↦
    ⟨(h i).2.1, ?_⟩⟩
  rw [RootPairingIsogeny.toHom_indexEquiv, (h i).2.2, iterateFrobeniusBialgHom_eq_id k p (hn i),
    BialgHom.id_comp]

end Field

end TauCeti.SplitMaximalTorus.RootGroups
