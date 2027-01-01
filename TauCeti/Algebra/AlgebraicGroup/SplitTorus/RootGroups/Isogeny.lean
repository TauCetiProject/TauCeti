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
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Dimension
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.Group.OneParameterGauss
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The isogeny of root data induced by an isogeny of split groups

Let `k` be a field of exponential characteristic `p`. Let `G` and `G'` be affine groups of finite
type over `k` with split maximal tori `T` and `T'` and with root groups for reduced root data `P`
and `P'` (`TauCeti.SplitMaximalTorus.RootGroups`). Let `G' → G` be a homomorphism that maps `T'` to
`T`, and let `u : X(T) → X(T')` be the induced map of characters. This file proves that an isogeny
`G' → G` with `u` injective induces an isogeny of root data: there are a bijection `i ↦ f(i)` from
the roots of `G` to those of `G'` and numbers `n_i` such that

* `u(α_i) = p ^ n_i α_{f(i)}`, and the transpose of `u` maps `α_{f(i)}^∨` to `p ^ n_i α_i^∨`;
* the isogeny maps the point `x_{f(i)}(a)` of the root group to `x_i(c_i a ^ p ^ n_i)`, with
  `c_i ≠ 0`.

If the isogeny is central, then all exponents `p ^ n_i` are `1`, so that `u` belongs to a morphism
of root data. This direction of the isogeny theorem holds in every characteristic. The other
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

over the field `k(t)`, and compare it with the relation between `x_i` and `x_{-i}` in `G`. The
factors of a product in `U₋ᵢ T Uᵢ` are unique, which gives the image of `α_j^∨(t)`. Different roots
`j` give different roots `i`, as `P'` is reduced. For an isogeny all roots `i` occur, because `Lie
G` and `Lie G'` have the same dimension.

## Main results

* `TauCeti.SplitMaximalTorus.finiteIndex_range_of_finite`: if `G' → G` is finite, then the image of
  `u` has finite index.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_rootHom_comp_eq`: the image of a root group of `G'`.
* `TauCeti.SplitMaximalTorus.RootGroups.coroot'_map_eq_of_rootHom_comp_eq`: the image of a coroot of
  `G'`.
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

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] {H H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.FiniteType k H'] {r r' : ℕ} {T : SplitMaximalTorus k H r}
  {T' : SplitMaximalTorus k H' r'} {φ : H ⟶ H'}
  {u : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') →₀ ℤ)}
  (hφ : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k u.toAddMonoidHom.toMultiplicative).comp T.coordinateMap.hom)

include hφ

/-- Let a finite homomorphism `G' → G` restrict to a homomorphism `T' → T` of split maximal tori
with character map `u`. Then the image of `u` has finite index: `T' → T` is finite too, so its
kernel, the diagonalizable group with characters `X' / u(X)`, is finite. -/
theorem finiteIndex_range_of_finite (hfin : φ.hom.toAlgHom.Finite) :
    u.range.toAddSubgroup.FiniteIndex := by
  let π : Multiplicative (ULift.{u} (Fin r') →₀ ℤ) →*
      Multiplicative ((ULift.{u} (Fin r') →₀ ℤ) ⧸ u.range) :=
    u.range.mkQ.toAddMonoidHom.toMultiplicative
  have hπ : Function.Surjective π := u.range.mkQ_surjective
  let q := MonoidAlgebra.mapDomainBialgHom k π
  have hq : Function.Surjective q := MonoidAlgebra.mapDomain_surjective hπ
  -- The composite `H → k[X' / u(X)]` is finite and factors through `k`.
  have hf : ((q.comp T'.coordinateMap.hom).toAlgHom.comp φ.hom.toAlgHom).Finite :=
    .comp (.of_surjective _ (hq.comp T'.surjective)) hfin
  have hc : (q.comp T'.coordinateMap.hom).toAlgHom.comp φ.hom.toAlgHom =
      (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H) := by
    have h1 : π.comp u.toAddMonoidHom.toMultiplicative = 1 := by
      refine MonoidHom.ext fun x ↦ ?_
      -- Additively, this says that the class of `u x` in `X' / u(X)` is zero.
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.toAdd, rfl⟩
    have h2 : (q.comp T'.coordinateMap.hom).comp φ.hom =
        (MonoidAlgebra.mapDomainBialgHom k 1).comp T.coordinateMap.hom := by
      rw [BialgHom.comp_assoc, hφ, ← BialgHom.comp_assoc, ← MonoidAlgebra.mapDomainBialgHom_comp,
        h1]
    have h3 : MonoidAlgebra.mapDomainBialgHom k
        (1 : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (_ ⧸ u.range)) =
        (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k _) :=
      WithConv.toConv_injective (MonoidAlgebra.toConv_mapDomainBialgHom_one k)
    rw [h3] at h2
    refine AlgHom.ext fun x ↦ (DFunLike.congr_fun h2 x).trans ?_
    simp [Algebra.ofId_apply]
  rw [hc] at hf
  have hfin' : Module.Finite k
      (MonoidAlgebra k (Multiplicative ((ULift.{u} (Fin r') →₀ ℤ) ⧸ u.range))) :=
    RingHom.finite_algebraMap.mp <|
      RingHom.Finite.of_comp_finite (f := (Bialgebra.counitAlgHom k H).toRingHom) hf
  have : Finite (Multiplicative ((ULift.{u} (Fin r') →₀ ℤ) ⧸ u.range)) :=
    Module.Finite.finite_basis (MonoidAlgebra.basis _ k)
  have : Finite ((ULift.{u} (Fin r') →₀ ℤ) ⧸ u.range.toAddSubgroup) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

omit hφ

namespace RootGroups

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {P' : RootDatum ι' (ULift.{u} (Fin r') →₀ ℤ) Y'}

/-- The element `X` of the field of rational functions, as a unit. -/
private noncomputable def genericUnit (k : Type*) [Field k] : (RatFunc k)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

private theorem not_isOfFinOrder_genericUnit : ¬IsOfFinOrder (genericUnit k) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h' : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ n) =
      algebraMap (Polynomial k) (RatFunc k) 1 := by
    simpa [genericUnit, Units.ext_iff] using h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective k h')
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this
  exact hn.ne' this

include hφ in
/-- The homomorphism `G' → G` carries the coroot `α_j^∨` of `G'` to the cocharacter of `T` given by
`α_j^∨ ∘ u`. -/
private theorem mapDomain_corootPoints {A : Type*} [CommRing A] [Algebra k A] (j : ι') (c : Aˣ) :
    φ.hom.mapDomain (T'.corootPoints P' j c) = Cocharacter.pointsHom A
      (T.coordinateMap.hom.cocharacter ((P'.toLinearMap.coweightCocharacter (P'.coroot j)).comp
        u.toAddMonoidHom.toMultiplicative)) c := by
  rw [← T'.coordinateMap.hom.cocharacter_comp_of_comp_eq hφ, corootPoints_def, cocharacter_def,
    Cocharacter.pointsHom_apply, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]

include hφ in
/-- If the image of the coroot `α_j^∨` of `G'` in `T` has the same value at the generic point as the
cocharacter `ψ`, then `α_j^∨ ∘ u = ψ`. -/
private theorem coroot_map_eq {j : ι'}
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (h : φ.hom.mapDomain (T'.corootPoints P' j (genericUnit k)) =
      Cocharacter.pointsHom _ (T.coordinateMap.hom.cocharacter ψ) (genericUnit k))
    (x : ULift.{u} (Fin r) →₀ ℤ) : P'.coroot' j (u x) = (ψ (.ofAdd x)).toAdd := by
  rw [mapDomain_corootPoints hφ] at h
  rw [← BialgHom.cocharacter_injective T.surjective <| BialgHom.eq_of_pointsHom_eq
    (algebraMap k (RatFunc k)).injective not_isOfFinOrder_genericUnit h, MonoidHom.comp_apply,
    LinearMap.coweightCocharacter_apply]
  -- Both sides are `⟨u x, α_j^∨⟩`, up to the identification of `ℤ` with `Multiplicative ℤ`.
  rfl

include hφ in
/-- If the restriction `T' → T` of a homomorphism `G' → G` has a finite kernel, then `G' → G` is
nontrivial on every root group of `G'`. Otherwise it would be trivial on a coroot `α_j^∨`, so
`α_j^∨` would vanish on the image of `u`, which contains a multiple of `α_j`. -/
theorem rootHom_comp_ne (D' : T'.RootGroups P') (hfin : u.range.toAddSubgroup.FiniteIndex)
    (j : ι') :
    (D'.rootHom j).hom.comp φ.hom ≠
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H) := by
  intro h
  have hx : (φ.hom.mapDomain (A := RatFunc k)).comp (D'.rootPoints j) = 1 := by
    refine MonoidHom.ext fun a ↦ ?_
    rw [← ofAdd_toAdd a, MonoidHom.comp_apply, rootPoints_ofAdd, one_apply]
    refine BialgHom.mapDomain_mapDomain_eq_one (fun y ↦ ?_) _
    rw [← BialgHom.comp_apply, h, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply,
      Bialgebra.unitBialgHom_apply]
  have h1 : φ.hom.mapDomain (T'.corootPoints P' j (genericUnit k)) = 1 :=
    apply_eq_one_of_map_ofAdd_mul_map_ofAdd_eq
      (y := φ.hom.mapDomain.comp (D'.rootPoints (P'.reflectionPerm j j)))
      (t := fun c ↦ φ.hom.mapDomain (T'.corootPoints P' j c)) (fun a b c hc ↦ by
        simpa only [map_mul, MonoidHom.comp_apply] using
          congrArg φ.hom.mapDomain (D'.rootPoints_mul_opposite j a b c hc)) hx _
  -- So `α_j^∨` vanishes on the image of `u`, which contains a multiple of `α_j`.
  obtain ⟨x, hx⟩ := u.range.toAddSubgroup.nsmul_index_mem (P'.root j)
  have h2 := coroot_map_eq hφ (h1.trans (BialgHom.pointsHom_cocharacter_one _ _).symm) x
  have h3 : u x = u.range.toAddSubgroup.index • P'.root j := hx
  rw [h3, map_nsmul, P'.root_coroot'_eq_pairing, P'.pairing_same, one_apply, toAdd_one,
    smul_eq_zero_iff_right hfin.index_ne_zero] at h2
  exact two_ne_zero h2

variable (D : T.RootGroups P) (D' : T'.RootGroups P')

include hφ in
/-- **The image of a root group under a homomorphism which restricts to an isogeny of the tori.**
Let `k` have exponential characteristic `p`. For every root `j` of `G'` there are a root `i` of `G`,
a number `n` and a constant `c ≠ 0` such that `u(i) = p ^ n j` and the homomorphism `G' → G` maps
`x_j(a)` to `x_i(c a ^ p ^ n)`. The homomorphism itself need not be an isogeny: for the inclusion
`T → G` of the torus there are no roots `j`. -/
theorem exists_rootHom_comp_eq [P.IsReduced] (p : ℕ) [ExpChar k p] (hu : Function.Injective u)
    (hfin : u.range.toAddSubgroup.FiniteIndex) (j : ι') :
    ∃ (i : ι) (n : ℕ) (c : k), c ≠ 0 ∧ u (P.root i) = (p : ℤ) ^ n • P'.root j ∧
      (D'.rootHom j).hom.comp φ.hom =
        (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom) := by
  have hy := (D'.hasConjugationWeight j).comp φ.hom
  rw [hφ] at hy
  have hχ : ¬IsOfFinOrder (Multiplicative.ofAdd (P'.root j)) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    exact P'.ne_zero j ((smul_eq_zero_iff_right hn.ne').mp h)
  obtain ⟨i, n, c, hc, hi, h⟩ := D.exists_eq_iterateFrobeniusBialgHom_comp p
    (u := u.toAddMonoidHom.toMultiplicative) hu hχ hy (D'.rootHom_comp_ne hφ hfin j)
  refine ⟨i, n, c, hc, ?_, h⟩
  rw [← Nat.cast_pow, natCast_zsmul]
  exact hi

/-- If the homomorphism `G' → G` maps the root group of `j` to that of `i` as in
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootHom_comp_eq`, then it maps the point `x_j(a)` to
`x_i(c a ^ p ^ n)`, for `a` in any `k`-algebra. -/
theorem mapDomain_rootPoints_eq {p : ℕ} [ExpChar k p] {i : ι} {j : ι'} {n : ℕ} {c : k}
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom))
    {A : Type*} [CommRing A] [Algebra k A] (a : A) :
    φ.hom.mapDomain (D'.rootPoints j (.ofAdd a)) =
      D.rootPoints i (.ofAdd (algebraMap k A c * a ^ p ^ n)) := by
  rw [rootPoints_ofAdd, rootPoints_ofAdd, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h,
    mapDomain_iterateFrobeniusBialgHom_comp, mapDomain_scaleBialgHom_comp]

include hφ in
/-- **The coroots under a homomorphism which restricts to an isogeny of the tori.** If the
homomorphism `G' → G` maps `x_j(a)` to `x_i(c a ^ p ^ n)` and `u(i) = p ^ n j`, then it maps the
coroot `α_j^∨` to `p ^ n α_i^∨`. In terms of characters, `⟨u(x), α_j^∨⟩ = p ^ n ⟨x, α_i^∨⟩`. -/
theorem coroot'_map_eq_of_rootHom_comp_eq [P.IsReduced] {p : ℕ} [ExpChar k p]
    (hu : Function.Injective u) (hfin : u.range.toAddSubgroup.FiniteIndex) {i : ι} {j : ι'} {n : ℕ}
    {c : k} (hi : u (P.root i) = (p : ℤ) ^ n • P'.root j)
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom))
    (x : ULift.{u} (Fin r) →₀ ℤ) : P'.coroot' j (u x) = (p : ℤ) ^ n * P.coroot' i x := by
  have hp (n : ℕ) : 0 < (p : ℤ) ^ n := pow_pos (by exact_mod_cast expChar_pos k p) n
  obtain ⟨i', n', c', hc', hi', h'⟩ :=
    D.exists_rootHom_comp_eq hφ D' p hu hfin (P'.reflectionPerm j j)
  -- The root group of `-j` corresponds to that of `-i`, with the same exponent.
  obtain ⟨rfl, hn⟩ : P.reflectionPerm i i = i' ∧ (p : ℤ) ^ n = (p : ℤ) ^ n' := by
    refine (RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root (P := P)
      (add_pos (hp n') (hp n)).ne' (hu ?_)).imp_right Eq.symm
    rw [map_zsmul, map_zsmul, hi', P.root_reflectionPerm, P.reflection_apply_self, map_neg, hi,
      P'.root_reflectionPerm, P'.reflection_apply_self]
    simp only [smul_neg, smul_comm ((p : ℤ) ^ n') ((p : ℤ) ^ n)]
  have hn' : p ^ n' = p ^ n := by exact_mod_cast hn.symm
  -- Compare the two relations between opposite root groups at the generic point `t`.
  let t := genericUnit k
  let b := algebraMap k (RatFunc k) c * (t - 1 : RatFunc k) ^ p ^ n
  have hs : 1 + b * algebraMap k (RatFunc k) c' ≠ 0 := by
    have h1 : b * algebraMap k (RatFunc k) c' = algebraMap (Polynomial k) (RatFunc k)
        (.C c * (Polynomial.X - 1) ^ p ^ n * .C c') := by
      simp [b, t, genericUnit, RatFunc.algebraMap_eq_C]
    rw [h1, ← map_one (algebraMap (Polynomial k) (RatFunc k)), ← map_add,
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k))]
    intro h0
    -- Evaluate at `X = 1`.
    have := congrArg (Polynomial.eval 1) h0
    simp [(expChar_pos k p).ne'] at this
  obtain ⟨τ, hτ⟩ : ∃ τ, φ.hom.mapDomain (T'.corootPoints P' j t) =
      T.coordinateMap.hom.mapDomain τ :=
    ⟨_, by rw [mapDomain_corootPoints hφ, BialgHom.pointsHom_cocharacter]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, T.corootPoints P i (Units.mk0 _ hs) = T.coordinateMap.hom.mapDomain σ :=
    ⟨_, by rw [T.corootPoints_def, T.cocharacter_def, BialgHom.pointsHom_cocharacter]⟩
  have h1 := congrArg φ.hom.mapDomain
    (D'.rootPoints_mul_opposite j (t - 1 : RatFunc k) 1 t (by ring))
  have h2 := D.rootPoints_mul_opposite i b (algebraMap k (RatFunc k) c') (Units.mk0 _ hs) rfl
  simp only [map_mul, mapDomain_rootPoints_eq D D' h, mapDomain_rootPoints_eq D D' h', mul_one,
    one_pow, hn', hτ] at h1
  rw [hσ] at h2
  obtain ⟨h3, h4, -⟩ := (D.rootPoints_mul_mapDomain_mul_rootPoints_inj i).mp (h1.symm.trans h2)
  have h5 : Units.mk0 _ hs = t ^ (p : ℤ) ^ n := by
    have hc0 : algebraMap k (RatFunc k) c' ≠ 0 := by simpa using hc'
    rw [mul_comm, mul_left_inj' hc0, ← Units.val_pow_eq_pow_val, Units.val_inj, inv_pow,
      inv_inj] at h3
    rw [← h3, ← Nat.cast_pow, zpow_natCast]
  rw [h4, ← hσ, h5, corootPoints_def T, ← BialgHom.pointsHom_powCocharacter,
    ← cocharacter_zsmul, cocharacter_def] at hτ
  rw [coroot_map_eq hφ hτ x, LinearMap.coweightCocharacter_apply]
  simp

/-- If the kernel of `G' → G` is central, then the map of root groups `x_j(a) ↦ x_i(c a ^ p ^ n)`
has the exponent `p ^ n = 1`. Otherwise the point `x_j(ε)` with `ε ^ 2 = 0` would lie in the kernel,
hence in the torus `T'`. -/
private theorem pow_eq_one_of_isCentral [ConnectedSpace (PrimeSpectrum H')] {p : ℕ} [ExpChar k p]
    (hcent : (CommHopfAlgCat.kernelHopfIdeal φ).IsCentral) {i : ι} {j : ι'} {n : ℕ} {c : k}
    (h : (D'.rootHom j).hom.comp φ.hom =
      (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom)) :
    p ^ n = 1 := by
  have := D'.algebraSmooth
  by_contra hne
  have hp : 2 ≤ p ^ n := by
    have := pow_pos (expChar_pos k p) n
    lia
  let ε : DualNumber k := DualNumber.eps
  have hε : ε ^ p ^ n = 0 := pow_eq_zero_of_le hp (by rw [pow_two, DualNumber.eps_mul_eps])
  -- The point `x_j(ε)` lies in the kernel, hence in `T'`.
  have h1 : φ.hom.mapDomain (D'.rootPoints j (.ofAdd ε)) = 1 := by
    rw [mapDomain_rootPoints_eq D D' h, hε, mul_zero, ofAdd_zero, map_one]
  have h2 := CommHopfAlgCat.quotientPointsSubgroup_antitone H' (.of k (DualNumber k))
    (D'.definingIdeal_le_of_isCentral hcent)
    ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff φ (.of k (DualNumber k)) _).mp
      (by rwa [BialgHom.mapDomain_apply] at h1))
  rw [T'.definingIdeal_eq_kerOfSurjective] at h2
  obtain ⟨τ, hτ⟩ := (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range
    T'.coordinateMap.hom T'.surjective (.of k (DualNumber k))).le h2
  have h3 := ((D'.rootPoints_mul_mapDomain_mul_rootPoints_inj j (a := 0) (a' := ε) (b := 0)
    (b' := 0) (t := τ) (t' := 1)).mp (by
      simp only [ofAdd_zero, map_one, one_mul, mul_one, hτ])).2.2
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h3).symm

include hφ in
/-- **An isogeny of split groups induces an isogeny of root data.** Let `k` be a field of
exponential characteristic `p`, and let `G'` and `G` be affine groups of finite type with split
maximal tori and root groups for reduced root data `P'` and `P`, with `G'` connected. Let `G' → G`
be an isogeny that maps `T'` onto `T`, with the injective map `u` of characters. Then `u` is the map
of weight lattices of an isogeny `f` from `P` to `P'` whose exponents are powers of `p`, and the
root groups of corresponding roots are related by `x_{f(i)}(a) ↦ x_i(c_i a ^ p ^ n_i)`. The isogeny
`f` is unique by `TauCeti.RootPairingIsogeny.ext_weightMap`. In characteristic zero `p = 1`, and all
exponents are `1`. -/
theorem exists_rootPairingIsogeny [P.IsReduced] [P'.IsReduced] [ConnectedSpace (PrimeSpectrum H')]
    (p : ℕ) [ExpChar k p] (hiso : CommHopfAlgCat.IsIsogeny φ) (hu : Function.Injective u) :
    ∃ f : RootPairingIsogeny P P', f.weightMap = u ∧ ∃ (n : ι → ℕ) (c : ι → k), ∀ i,
      f.exponent i = (p : ℤ) ^ n i ∧ c i ≠ 0 ∧
        (D'.rootHom (f.indexEquiv i)).hom.comp φ.hom = (iterateFrobeniusBialgHom k p (n i)).comp
          ((scaleBialgHom (c i)).comp (D.rootHom i).hom) := by
  have hfin := finiteIndex_range_of_finite hφ hiso.finite
  have hp (n : ℕ) : 0 < (p : ℤ) ^ n := pow_pos (by exact_mod_cast expChar_pos k p) n
  have := D'.algebraSmooth
  have := D.finite_index
  have := D'.finite_index
  choose σ n c hc hσ h using D.exists_rootHom_comp_eq hφ D' p hu hfin
  have hinj : Function.Injective σ := fun j j' hj ↦
    (RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root (P := P')
      (add_pos (hp (n j)) (hp (n j'))).ne' (by rw [← hσ, ← hσ, hj])).1
  have hr : r = r' := by
    have h1 := AddSubgroup.finrank_eq_of_finiteIndex u.range.toAddSubgroup
    have h2 := LinearMap.finrank_range_of_inj hu
    have h3 := h2.symm.trans h1
    simpa using h3
  have hcard : Nat.card ι' = Nat.card ι := by
    have h1 := hiso.finrank_lie_eq
    rw [← (Derivation.cotangentLinearEquiv (R := k) (B := k)).finrank_eq,
      ← (Derivation.cotangentLinearEquiv (R := k) (B := k)).finrank_eq,
      D.finrank_dual_cotangentSpace, D'.finrank_dual_cotangentSpace, hr] at h1
    lia
  have hbij : Function.Bijective σ := (Nat.bijective_iff_injective_and_card σ).mpr ⟨hinj, hcard⟩
  let e : ι ≃ ι' := (Equiv.ofBijective σ hbij).symm
  have he (i : ι) : σ (e i) = i := (Equiv.ofBijective σ hbij).apply_symm_apply i
  refine ⟨.ofWeightMap u hu hfin e (fun i ↦ (p : ℤ) ^ n (e i)) (fun i ↦ hp _) (fun i ↦ ?_)
    fun i x ↦ ?_, RootPairingIsogeny.ofWeightMap_weightMap, fun i ↦ n (e i), fun i ↦ c (e i),
    fun i ↦ ⟨by rw [RootPairingIsogeny.ofWeightMap_exponent], hc _, ?_⟩⟩
  · rw [← hσ, he]
  · rw [D.coroot'_map_eq_of_rootHom_comp_eq hφ D' hu hfin (hσ _) (h _), he]
  · have h1 := h (e i)
    rw [he] at h1
    rwa [RootPairingIsogeny.ofWeightMap_indexEquiv]

include hφ in
/-- **A central isogeny of split groups induces a morphism of root data.** In the situation of
`TauCeti.SplitMaximalTorus.RootGroups.exists_rootPairingIsogeny` let the isogeny `G' → G` be
central. Then `u` maps roots to roots and is the map of weight lattices of a morphism of root data,
which is injective on coweights too. The root groups of corresponding roots are related by
`x_{f(i)}(a) ↦ x_i(c_i a)`, so they are isomorphic. -/
theorem exists_rootPairingHom [P.IsReduced] [P'.IsReduced] [ConnectedSpace (PrimeSpectrum H')]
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

end RootGroups

end TauCeti.SplitMaximalTorus
