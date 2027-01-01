/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.IteratedFrobenius
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic

/-!
# Homomorphisms from the additive group to a group with root groups

Let `G` be an affine group of finite type over a field `k` of exponential characteristic `p`, with a
split maximal torus `T` and root groups `x_i : 𝔾ₐ → G` for a reduced root datum
(`TauCeti.SplitMaximalTorus.RootGroups`). Let a diagonalizable group `D(X')` act on `G` through a
homomorphism `D(X') → T` which is surjective, that is, injective on characters. Then every
nontrivial homomorphism `y : 𝔾ₐ → G` which `D(X')` normalizes through a character `χ` of infinite
order has the form `y(a) = x_i(c a ^ p ^ n)` for a root `i`, a constant `c ≠ 0` and some `n`, and
the pullback of the root `i` to `D(X')` is `χ ^ p ^ n`.

For the proof let `p ^ n` be the lowest positive degree of `y`
(`BialgHom.exists_coeff_pow_expChar_ne_zero`). The coefficient of `y` in this degree is a tangent
vector of weight `χ ^ p ^ n`, so it is a multiple of a root vector, and this gives `i` and `c`. Both
sides of the equation have the weight `χ` and the same coefficients up to degree `p ^ n`. They are
equal because no higher power of `χ` is a weight of `Lie G`, as the root datum is reduced.

The file also proves that the three factors of a product `x_{-i}(b) t x_i(a)` with `t` in `T` are
unique.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_unipotent`: the coroot `α_i^∨` contracts the
  root group of `α_i`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mul_mapDomain_mul_rootPoints_inj`: **uniqueness
  of the factors in `U₋ᵢ T Uᵢ`**.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_eq_iterateFrobeniusBialgHom_comp`: **a homomorphism
  `𝔾ₐ → G` normalized by the torus is a root group composed with a scaling and a power of the
  Frobenius endomorphism**.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 21 (root groups) and 23 (isogenies of
  root data).
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §9.6.
-/

public section

open TauCeti.AdditiveGroup WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

section Ring

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus R H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {A : Type*} [CommRing A] [Algebra R A]

variable (A) in
/-- The coroot `α_i^∨` contracts the root group of `α_i`. -/
theorem rootPoints_mem_unipotent (i : ι) (a : A) :
    D.rootPoints i (.ofAdd a) ∈ Cocharacter.unipotent A (T.cocharacter P (P.coroot i)) := by
  rw [rootPoints_ofAdd, cocharacter_def]
  refine (D.hasConjugationWeight i).mapDomain_mem_unipotent_cocharacter ?_ a
  have h := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i)) (P.coroot i)
  rw [toAdd_ofAdd, P.root_coroot_eq_pairing, P.pairing_same] at h
  exact two_pos.trans_eq h.symm

/-- **The factors of a product in `U₋ᵢ T Uᵢ` are unique**: the point `x_{-i}(b) t x_i(a)` determines
`a`, `b` and the point `t` of the torus. -/
theorem rootPoints_mul_mapDomain_mul_rootPoints_inj (i : ι) {a a' b b' : A}
    {t t' : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)} :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd b) * T.coordinateMap.hom.mapDomain t *
        D.rootPoints i (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd b') * T.coordinateMap.hom.mapDomain t' *
        D.rootPoints i (.ofAdd a') ↔ b = b' ∧ t = t' ∧ a = a' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hneg (b : A) : D.rootPoints (P.reflectionPerm i i) (.ofAdd b) ∈
      Cocharacter.unipotent A (T.cocharacter P (P.coroot i)).oppositeCocharacter := by
    rw [← cocharacter_neg, ← P.coreflection_apply_self, ← P.coroot_reflectionPerm]
    exact D.rootPoints_mem_unipotent A _ b
  have hlevi (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
      T.coordinateMap.hom.mapDomain t ∈ Cocharacter.levi A (T.cocharacter P (P.coroot i)) := by
    rw [cocharacter_def]
    exact T.coordinateMap.hom.mapDomain_mem_levi_cocharacter _ t
  obtain ⟨hb, ht, ha⟩ := Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq (hneg b) (hneg b')
    (hlevi t) (hlevi t') (D.rootPoints_mem_unipotent A i a) (D.rootPoints_mem_unipotent A i a') h
  exact ⟨Multiplicative.ofAdd.injective (D.rootPoints_injective _ hb),
    BialgHom.mapDomain_injective_of_surjective _ T.surjective ht,
    Multiplicative.ofAdd.injective (D.rootPoints_injective _ ha)⟩

end Ring

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {X' : Type*} [CommGroup X'] {u : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* X'}

include D in
/-- The weights on `Lie G` of a torus which maps to `T` by an isogeny are the images of the weights
of `T`. So a weight which is not trivial is the image of a root. -/
theorem exists_map_root_eq_of_adjointWeightSpace_ne_bot {χ : X'} (hχ : χ ≠ 1)
    (h : Derivation.adjointWeightSpace
      ((MonoidAlgebra.mapDomainBialgHom k u).comp T.coordinateMap.hom) χ ≠ ⊥) :
    ∃ i, u (.ofAdd (P.root i)) = χ := by
  rw [Derivation.adjointWeightSpace_mapDomainBialgHom_comp, ne_eq, iSup₂_eq_bot] at h
  push Not at h
  obtain ⟨m, hm, hne⟩ := h
  obtain rfl : u m = χ := hm
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root
    (Derivation.mem_nontrivialAdjointWeights.mpr ⟨fun h1 ↦ hχ (by rw [h1, map_one]), hne⟩)
  exact ⟨i, rfl⟩

/-- **Homomorphisms `𝔾ₐ → G` normalized by the torus.** Let `k` have exponential characteristic `p`,
and let `D(X') → T` be given by an injective map `u` of characters. A nontrivial homomorphism
`y : 𝔾ₐ → G` on which `D(X')` acts through a character `χ` of infinite order is
`a ↦ x_i(c a ^ p ^ n)` for a root `i` with `u(i) = χ ^ p ^ n` and a constant `c ≠ 0`. -/
theorem exists_eq_iterateFrobeniusBialgHom_comp [P.IsReduced] (p : ℕ) [ExpChar k p]
    (hu : Function.Injective u) {χ : X'} (hχ : ¬IsOfFinOrder χ) {y : H →ₐc[k] SymmetricAlgebra k k}
    (hy : y.HasConjugationWeight ((MonoidAlgebra.mapDomainBialgHom k u).comp T.coordinateMap.hom) χ)
    (hne : y ≠ (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)) :
    ∃ (i : ι) (n : ℕ) (c : k), c ≠ 0 ∧ u (.ofAdd (P.root i)) = χ ^ p ^ n ∧
      y = (iterateFrobeniusBialgHom k p n).comp ((scaleBialgHom c).comp (D.rootHom i).hom) := by
  obtain ⟨n, ⟨a, ha⟩, hlt⟩ := BialgHom.exists_coeff_pow_expChar_ne_zero p hne
  have hp : 0 < p ^ n := pow_pos (expChar_pos k p) n
  have hχ' {m : ℕ} (hm : 0 < m) : χ ^ m ≠ 1 := fun h ↦
    hχ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩)
  -- The lowest coefficient is a tangent vector of weight `χ ^ p ^ n`.
  obtain ⟨v, hv⟩ := y.exists_dual_cotangentSpace_eq_coeff hp.ne' hlt
  have hvmem := hy.mem_adjointWeightSpace_pow hv
  have hv0 : v ≠ 0 := by rintro rfl; exact ha (by rw [← hv, LinearMap.zero_apply])
  obtain ⟨i, hi⟩ := D.exists_map_root_eq_of_adjointWeightSpace_ne_bot (hχ' hp)
    (Submodule.ne_bot_iff _ |>.mpr ⟨v, hvmem, hv0⟩)
  have hw : Derivation.adjointWeightSpace
      ((MonoidAlgebra.mapDomainBialgHom k u).comp T.coordinateMap.hom) (χ ^ p ^ n) =
        Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)) := by
    have hpre : u ⁻¹' {u (.ofAdd (P.root i))} = {.ofAdd (P.root i)} :=
      Set.ext fun m ↦ by simp [hu.eq_iff]
    rw [Derivation.adjointWeightSpace_mapDomainBialgHom_comp, ← hi, hpre]
    exact iSup_singleton
  rw [hw] at hvmem
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨v, hvmem⟩
  have hc' (b : H) : coeff k (p ^ n) (y b) = c * coeff k 1 ((D.rootHom i).hom b) := by
    rw [← hv, ← show (D.rootSpaceEquiv i c : Module.Dual k _) = v from congrArg Subtype.val hc,
      rootSpaceEquiv_apply_cotangentMap, smul_eq_mul, mul_comm]
  refine ⟨i, n, c, ?_, hi, hy.eq_of_forall_coeff_le (N := p ^ n) ?_ (fun m hm ↦ ?_) fun m hm b ↦ ?_⟩
  · rintro rfl
    exact ha (by rw [hc', zero_mul])
  · refine .iterateFrobeniusBialgHom_comp p (.scale ?_ c)
    rw [← hi]
    exact (D.hasConjugationWeight i).mapDomainBialgHom_comp u
  · -- A root `j` with `u(j) = m χ` would be proportional to `i` with the factor `m / p ^ n > 1`.
    by_contra h
    obtain ⟨j, hj⟩ := D.exists_map_root_eq_of_adjointWeightSpace_ne_bot (hχ' (hp.trans hm)) h
    have hij : m • P.root i = p ^ n • P.root j := Multiplicative.ofAdd.injective <| hu <| by
      rw [ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, hi, hj, ← pow_mul, ← pow_mul, mul_comm]
    have := (RootPairing.IsReduced.eq_and_eq_of_smul_root_eq_smul_root (P := P) (a := (m : ℤ))
      (b := ((p ^ n : ℕ) : ℤ)) (by lia) (by simpa only [natCast_zsmul] using hij)).2
    lia
  · rw [BialgHom.comp_apply, BialgHom.comp_apply, coeff_iterateFrobeniusBialgHom,
      coeff_scaleBialgHom]
    obtain rfl | hm0 := eq_or_ne m 0
    · simp [coeff_zero_eq_counit]
    · obtain rfl | hlt' := hm.eq_or_lt
      · rw [hc', ite_eq_left dvd_rfl, Nat.div_self hp, pow_one]
      · rw [hlt m hm0 hlt', ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) hlt')]

end Field

end TauCeti.SplitMaximalTorus.RootGroups
