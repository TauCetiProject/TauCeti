/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.RingTheory.Flat.BaseChangeSubmodule

/-!
# Positive elements of a torus that splits over an extension

Let `G = Spec H` be an affine group over an integral domain `R` with fraction field `K`. Let `Z` be
a subgroup of `G(K)` which becomes diagonalizable over a discrete valuation ring `S`, faithfully
flat over `R`, with fraction field `L`: there is a homomorphism `π : D(X) → G_S`, for a commutative
group `X`, such that `Z` is contained in the image of `D(X)(L)`. The example to have in mind is the
group of `K`-points of a torus in `G`, for `K` a nonarchimedean local field with valuation ring `R`,
if the torus has good reduction. It need not be split over `K`.

Let `N` and `N'` be subgroups of `G(K)`. This file studies the monoid `Z⁺` of positive elements of
`Z` for the group `G(R)` and for `N` and `N'` (`Subgroup.positiveSubmonoid`): the elements `z` with
`z (G(R) ∩ N) z⁻¹ ⊆ G(R) ∩ N` and `z⁻¹ (G(R) ∩ N') z ⊆ G(R) ∩ N'`.

* Positive elements for `G(R)` are positive for every congruence subgroup of `G(R)`
  (`BialgHom.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup`).
* If `G` is of finite type and `Z` normalizes `N` and `N'`, then `Z⁺ = T · (Z ∩ G(R))` for a
  finitely generated submonoid `T` of `Z⁺` (`BialgHom.exists_fg_le_positiveSubmonoid_range`).

For the proof, choose generators `f` of the `S`-algebra `S ⊗ H` such that `D(X)` acts on `f` by a
character `x`, for the conjugation action (`BialgHom.exists_adjoin_eq_top_forall_conj_apply`). If
`z` is positive and `f(u) ≠ 0` for some `u` in `G(R) ∩ N`, then `x(z) ^ n * f(u) = f(z ^ n u z⁻ⁿ)`
is in `S` for all `n ≥ 0`, so `x(z)` is in `S`. Thus `Z⁺` is described by the conditions
`0 ≤ val (x(z))`, for the characters `x` that belong to certain generators `f`. This gives the first
statement. If `G` is of finite type, finitely many generators suffice. An element `z` of `Z` is in
`G(R)` if `0 ≤ val (x(z))` for the finitely many characters `x` that occur in the functions `π f` on
`D(X)`. So the second statement follows from Gordan's lemma.

## Main results

* `BialgHom.conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range`: let `z ∈ G(K)` be in the
  image of `D(X)(L)`, and let `u` be in a congruence subgroup of `G(R)`. If `z ^ n u z⁻ⁿ ∈ G(R)` for
  all `n ≥ 0`, then `z u z⁻¹` is in the same congruence subgroup.
* `BialgHom.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup`
* `BialgHom.exists_fg_le_positiveSubmonoid_range`

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §2.1.
-/

public section

open TensorProduct WithConv TauCeti TauCeti.HopfAlgebra
open scoped nonZeroDivisors

namespace BialgHom

variable {R K S L H X : Type*} [CommRing R] [Field K] [Algebra R K] [CommRing S] [Algebra R S]
  [Field L] [Algebra S L] [Algebra R L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
  [CommRing H] [HopfAlgebra R H] [CommGroup X] {π : S ⊗[R] H →ₐc[S] MonoidAlgebra S X}

/-- The map `G(R) → G(K)`. -/
local notation "ι" =>
  (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* WithConv (H →ₐ[R] K))

variable (R K S L H) in
/-- The map `G(K) → G(L) = G_S(L)`. -/
private noncomputable def extendPoints :
    WithConv (H →ₐ[R] K) →* WithConv (S ⊗[R] H →ₐ[S] L) :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (R := L)).toMonoidHom.comp
    (AlgHom.mapValue (IsScalarTower.toAlgHom R K L))

private theorem extendPoints_one_tmul (g : WithConv (H →ₐ[R] K)) (h : H) :
    (extendPoints R K S L H g).ofConv (1 ⊗ₜ h) = algebraMap K L (g.ofConv h) := by
  simp [extendPoints]

section

variable [IsFractionRing R K] [Module.FaithfullyFlat R S] [FaithfulSMul S L]

/-- A point of `G(K)` is in the congruence subgroup of level `J` of `G(R)` if and only if its image
in `G(L)` is in the congruence subgroup of level `J S` of `G(S)`, tested on generators. -/
private theorem mem_map_congruenceSubgroup_iff_extendPoints {s : Set (S ⊗[R] H)}
    (hs : Algebra.adjoin S s = ⊤) {J : Ideal R} {g : WithConv (H →ₐ[R] K)} :
    g ∈ (congruenceSubgroup R H J).map ι ↔
      ∀ f ∈ s, ∃ a ∈ J.map (algebraMap R S), algebraMap S L a =
        (extendPoints R K S L H g).ofConv f - algebraMap S L (Coalgebra.counit f) := by
  have hL := FaithfulSMul.algebraMap_injective S L
  have h₁ := mem_map_mapValue_congruenceSubgroup_iff_of_adjoin_eq_top (φ := Algebra.ofId R K)
    (IsFractionRing.injective R K) (Algebra.adjoin_univ R H) (I := J) (g := g)
  have hs' : Algebra.adjoin S ((fun h : H ↦ (1 : S) ⊗ₜ[R] h) '' Set.univ) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ R H)
  have h₂ := mem_map_mapValue_congruenceSubgroup_iff_of_adjoin_eq_top (φ := Algebra.ofId S L) hL
    hs' (I := J.map (algebraMap R S)) (g := extendPoints R K S L H g)
  have h₃ := mem_map_mapValue_congruenceSubgroup_iff_of_adjoin_eq_top (φ := Algebra.ofId S L) hL
    hs (I := J.map (algebraMap R S)) (g := extendPoints R K S L H g)
  -- Membership in the group of level `J S` is tested on the generators `1 ⊗ h` instead of `s`.
  refine h₁.trans (Iff.trans ?_ (h₂.symm.trans h₃))
  simp only [Set.forall_mem_image, Set.mem_univ, true_implies, Algebra.ofId_apply]
  refine forall_congr' fun h ↦ ?_
  have hc : (extendPoints R K S L H g).ofConv (1 ⊗ₜ h) -
      algebraMap S L (Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] h)) =
        algebraMap K L (g.ofConv h - algebraMap R K (Coalgebra.counit h)) := by
    rw [extendPoints_one_tmul, map_sub, ← IsScalarTower.algebraMap_apply,
      TensorProduct.counit_tmul, CommSemiring.counit_apply, IsScalarTower.algebraMap_apply R S L,
      Algebra.algebraMap_eq_smul_one (A := S)]
  rw [hc]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨_, Ideal.mem_map_of_mem _ ha, ?_⟩
    rw [← h, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rintro ⟨a, ha, h⟩
    obtain ⟨r, hr⟩ := (Module.FaithfullyFlat.algebraMap_mem_range_algebraMap_iff R⁰
      (S := S) (L := L)).1 ⟨a, h⟩
    refine ⟨r, ?_, hr⟩
    have hra : algebraMap R S r = a := FaithfulSMul.algebraMap_injective S L <| by
      rw [h, ← hr, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rwa [← J.comap_map_eq_self_of_faithfullyFlat (B := S), Ideal.mem_comap, hra]

end

section Valued

variable [IsFractionRing R K] [Module.FaithfullyFlat R S] [IsFractionRing S L]
  [IsNoetherianRing S] [IsIntegrallyClosed S]

/-- An element of `L` whose powers have a common denominator is integral. -/
private theorem mem_range_of_forall_pow_mul_mem {x y : L} (hy : y ≠ 0)
    (h : ∀ n : ℕ, x ^ n * y ∈ (algebraMap S L).range) : x ∈ (algebraMap S L).range := by
  have : IsDomain S := (IsFractionRing.injective S L).isDomain (algebraMap S L)
  obtain ⟨d, rfl⟩ : y ∈ (algebraMap S L).range := by simpa using h 0
  have hx : IsAlmostIntegral S x := ⟨d, mem_nonZeroDivisors_of_ne_zero fun hd ↦ hy (by simp [hd]),
    fun n ↦ by simpa only [Algebra.smul_def, mul_comm] using h n⟩
  exact IsIntegrallyClosed.isIntegral_iff.1 hx.isIntegral

omit [IsFractionRing R K] [Module.FaithfullyFlat R S] [IsFractionRing S L] [IsNoetherianRing S]
  [IsIntegrallyClosed S] in
variable (K L) in
/-- There are generators `f` of `S ⊗ H` such that `f(z g z⁻¹) = x(z) f(g)` for `g` in `G(K)` and
`z ∈ D(X)(L) ∩ G(K)`, where `x = w f` is a character of `D(X)`. Finitely many of them suffice if `G`
is of finite type. -/
private theorem exists_generators_apply_conj (π : S ⊗[R] H →ₐc[S] MonoidAlgebra S X) :
    ∃ s : Set (S ⊗[R] H), (Algebra.FiniteType R H → s.Finite) ∧ Algebra.adjoin S s = ⊤ ∧
      ∃ w : S ⊗[R] H → X,
      ∀ f ∈ s, ∀ (z : WithConv (H →ₐ[R] K)) (t : WithConv (MonoidAlgebra S X →ₐ[S] L)),
        mapDomain π t = extendPoints R K S L H z → ∀ g,
          (extendPoints R K S L H (z * g * z⁻¹)).ofConv f =
            DiagonalizableGroup.pointsMulEquiv t (w f) * (extendPoints R K S L H g).ofConv f := by
  obtain ⟨s, hs, hs', h⟩ : ∃ s : Set (S ⊗[R] H), (Algebra.FiniteType R H → s.Finite) ∧
      Algebra.adjoin S s = ⊤ ∧ ∀ f ∈ s, ∃ x : X,
      ∀ (t : WithConv (MonoidAlgebra S X →ₐ[S] L)) (g : WithConv (S ⊗[R] H →ₐ[S] L)),
        (mapDomain π t * g * (mapDomain π t)⁻¹).ofConv f =
          t.ofConv (MonoidAlgebra.single x 1) * g.ofConv f := by
    by_cases hH : Algebra.FiniteType R H
    · obtain ⟨s, hs, h⟩ := exists_finite_adjoin_eq_top_forall_conj_apply π L
      exact ⟨s, fun _ ↦ hs, h⟩
    · obtain ⟨s, h⟩ := exists_adjoin_eq_top_forall_conj_apply π L
      exact ⟨s, fun h ↦ (hH h).elim, h⟩
  choose! w hw using h
  refine ⟨s, hs, hs', w, fun f hf z t ht g ↦ ?_⟩
  rw [map_mul, map_mul, map_inv, ← ht, hw f hf]
  rfl

omit [IsNoetherianRing S] [IsIntegrallyClosed S] in
/-- A point of `G(K)` is in `G(R)` if and only if generators of `S ⊗ H` have values in `S`. -/
private theorem mem_range_iff_extendPoints {s : Set (S ⊗[R] H)}
    (hs : Algebra.adjoin S s = ⊤) {g : WithConv (H →ₐ[R] K)} :
    g ∈ (ι).range ↔
      ∀ f ∈ s, (extendPoints R K S L H g).ofConv f ∈ (algebraMap S L).range := by
  rw [MonoidHom.range_eq_map, ← congruenceSubgroup_top,
    mem_map_congruenceSubgroup_iff_extendPoints (S := S) (L := L) hs, Ideal.map_top]
  refine forall₂_congr fun f _ ↦ ⟨fun ⟨b, _, hb⟩ ↦ ⟨b + Coalgebra.counit f, by simp [hb]⟩,
    fun ⟨b, hb⟩ ↦ ⟨b - Coalgebra.counit f, trivial, by simp [hb]⟩⟩

/-- If `f(z g z⁻¹) = c f(g)` for all `g`, and `z ^ n u z⁻ⁿ ∈ G(R)` for some `u` with `f(u) ≠ 0` and
all `n ≥ 0`, then `c ∈ S`. -/
private theorem character_mem_range {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z u : WithConv (H →ₐ[R] K)} {f : S ⊗[R] H} (hf : f ∈ s) {c : Lˣ}
    (hc : ∀ g, (extendPoints R K S L H (z * g * z⁻¹)).ofConv f =
      c * (extendPoints R K S L H g).ofConv f)
    (hu : (extendPoints R K S L H u).ofConv f ≠ 0)
    (h : ∀ n : ℕ, z ^ n * u * (z ^ n)⁻¹ ∈ (ι).range) : (c : L) ∈ (algebraMap S L).range := by
  refine mem_range_of_forall_pow_mul_mem hu fun n ↦ ?_
  have hn := (mem_range_iff_extendPoints (S := S) (L := L) hs).1 (h n) f hf
  convert hn using 1
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, ← hc]
    congr 2
    group

/-- **Bounded orbits in congruence subgroups.** Let `z ∈ G(K)` be in the image of `D(X)(L)` in
`G(L)`, and let `u` be in the congruence subgroup of level `J` of `G(R)`. If
`z ^ n u z⁻ⁿ` is in `G(R)` for all `n ≥ 0`, then `z u z⁻¹` is in the congruence subgroup of level
`J`. -/
theorem conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range
    {z : WithConv (H →ₐ[R] K)}
    (hz : AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) z) ∈ (mapDomain π).range)
    {J : Ideal R} {u : WithConv (H →ₐ[R] K)} (hu : u ∈ (congruenceSubgroup R H J).map ι)
    (h : ∀ n : ℕ, z ^ n * u * (z ^ n)⁻¹ ∈ (ι).range) :
    z * u * z⁻¹ ∈ (congruenceSubgroup R H J).map ι := by
  obtain ⟨s, -, hs, w, hw⟩ := exists_generators_apply_conj K L π
  obtain ⟨t, ht⟩ : extendPoints R K S L H z ∈ (mapDomain π).range := hz
  rw [mem_map_congruenceSubgroup_iff_extendPoints (S := S) (L := L) hs] at hu ⊢
  intro f hf
  have hc := hw f hf z t ht
  have h1 := hc 1
  rw [mul_one, mul_inv_cancel, map_one, AlgHom.convOne_apply] at h1
  obtain ⟨a, ha, hau⟩ := hu f hf
  rw [hc]
  by_cases h0 : (extendPoints R K S L H u).ofConv f = 0
  · exact ⟨a, ha, by rw [hau, h0, mul_zero]⟩
  obtain ⟨c, hc'⟩ := character_mem_range hs hf hc h0 h
  exact ⟨c * a, Ideal.mul_mem_left _ _ ha, by rw [map_mul, hc', hau, mul_sub, ← h1]⟩

variable {Z : Subgroup (WithConv (H →ₐ[R] K))}
  (hZ : ∀ z ∈ Z, AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) z) ∈ (mapDomain π).range)
  {N N' : Subgroup (WithConv (H →ₐ[R] K))}

omit [IsNoetherianRing S] [IsIntegrallyClosed S] in
/-- A point of `D(X)(L) ∩ G(K)` is in `G(R)` if the characters in the support of `π f`, for `f` in a
set of generators, have values in `S`. -/
private theorem mem_range_of_forall_support {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z : WithConv (H →ₐ[R] K)} {t : WithConv (MonoidAlgebra S X →ₐ[S] L)}
    (ht : mapDomain π t = extendPoints R K S L H z)
    (h : ∀ f ∈ s, ∀ x ∈ (π f).coeff.support,
      (DiagonalizableGroup.pointsMulEquiv t x : L) ∈ (algebraMap S L).range) :
    z ∈ (ι).range := by
  refine (mem_range_iff_extendPoints (S := S) (L := L) hs).2 fun f hf ↦ ?_
  rw [← ht, mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
  change t.ofConv (π f) ∈ _
  rw [← MonoidAlgebra.sum_coeff_single (π f), Finsupp.sum, map_sum]
  refine sum_mem fun x hx ↦ ?_
  rw [← mul_one ((π f).coeff x), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
    Algebra.smul_def]
  exact mul_mem ⟨_, rfl⟩ (h f hf x hx)

/-- Conjugation by `z` maps `G(R) ∩ M` into itself if and only if `c f ∈ S` for the generators `f`
that do not vanish on `G(R) ∩ M`, where `c f` is the eigenvalue of the conjugation on `f`. -/
private theorem forall_conj_mem_range_inf_iff {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z : WithConv (H →ₐ[R] K)} {c : S ⊗[R] H → Lˣ}
    (hc : ∀ f ∈ s, ∀ g, (extendPoints R K S L H (z * g * z⁻¹)).ofConv f =
      c f * (extendPoints R K S L H g).ofConv f)
    {M : Subgroup (WithConv (H →ₐ[R] K))} (hM : ∀ u ∈ M, z * u * z⁻¹ ∈ M) :
    (∀ u ∈ (ι).range ⊓ M, z * u * z⁻¹ ∈ (ι).range ⊓ M) ↔
      ∀ f ∈ s, (∃ u ∈ (ι).range ⊓ M, (extendPoints R K S L H u).ofConv f ≠ 0) →
        (c f : L) ∈ (algebraMap S L).range := by
  constructor
  · rintro h f hf ⟨u, hu, hu0⟩
    refine character_mem_range hs hf (hc f hf) hu0 fun n ↦ ?_
    have hn : z ^ n * u * (z ^ n)⁻¹ ∈ (ι).range ⊓ M := by
      induction n with
      | zero => simpa using hu
      | succ n ih => simpa [pow_succ', mul_assoc] using h _ ih
    exact hn.1
  · refine fun h u hu ↦ ⟨(mem_range_iff_extendPoints (S := S) (L := L) hs).2 fun f hf ↦ ?_,
      hM u hu.2⟩
    rw [hc f hf]
    by_cases h0 : (extendPoints R K S L H u).ofConv f = 0
    · simp [h0]
    · exact mul_mem (h f hf ⟨u, hu, h0⟩) ((mem_range_iff_extendPoints hs).1 hu.1 f hf)

include hZ

/-- **Positive elements for `G(R)` are positive for its congruence subgroups.** Here `Z` is a
subgroup of `G(K)` contained in the image of `D(X)(L)` in `G(L)`. -/
theorem positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup
    (J : Ideal R) :
    (ι).range.positiveSubmonoid N N' Z.subtype ≤
      ((congruenceSubgroup R H J).map ι).positiveSubmonoid N N' Z.subtype := by
  intro a ha
  have hp (n : ℕ) := Subgroup.mem_positiveSubmonoid_iff.1 (pow_mem ha n)
  have hle := Subgroup.map_le_range ι (congruenceSubgroup R H J)
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ⟨?_, ?_⟩, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range (hZ a a.property) hu.1
      fun n ↦ by simpa using ((hp n).1 u ⟨hle hu.1, hu.2⟩).1
  · simpa using ((hp 1).1 u ⟨hle hu.1, hu.2⟩).2
  · simpa using conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range
      (hZ _ (inv_mem a.property)) hu.1 fun n ↦ by simpa using ((hp n).2 u ⟨hle hu.1, hu.2⟩).1
  · simpa using ((hp 1).2 u ⟨hle hu.1, hu.2⟩).2

omit hZ in
/-- Positivity for `G(R)` is the integrality of the values of finitely many characters of `D(X)`,
for a group `W` of pairs of an element of `Z` and a point of `D(X)(L)` above it. -/
private theorem exists_finite_forall_mem_positiveSubmonoid_iff [Algebra.FiniteType R H]
    {W : Type*} [Group W] {p : W →* Z} {τ : W →* WithConv (MonoidAlgebra S X →ₐ[S] L)}
    (hτ : ∀ z, mapDomain π (τ z) = extendPoints R K S L H (p z))
    (hN : Z ≤ Subgroup.normalizer N) (hN' : Z ≤ Subgroup.normalizer N') :
    ∃ P : Set X, P.Finite ∧ ∀ z : W, p z ∈ (ι).range.positiveSubmonoid N N' Z.subtype ↔
      ∀ x ∈ P, (DiagonalizableGroup.pointsMulEquiv (τ z) x : L) ∈ (algebraMap S L).range := by
  obtain ⟨s, hsf, hs, w, hw⟩ := exists_generators_apply_conj K L π
  -- The functions in `s` that do not vanish on the integral points of `M`.
  let E (M : Subgroup (WithConv (H →ₐ[R] K))) : Set (S ⊗[R] H) :=
    {f ∈ s | ∃ u ∈ (ι).range ⊓ M, (extendPoints R K S L H u).ofConv f ≠ 0}
  have hE (M) : (w '' E M).Finite := ((hsf ‹_›).subset (Set.sep_subset _ _)).image w
  refine ⟨w '' E N ∪ (·⁻¹) '' (w '' E N'), (hE N).union ((hE N').image _), fun z ↦ ?_⟩
  have h₁ := forall_conj_mem_range_inf_iff (S := S) (L := L) hs
    (fun f hf ↦ hw f hf (p z) (τ z) (hτ z))
    (Subgroup.le_normalizer_iff.1 hN _ (p z).property)
  have h₂ := forall_conj_mem_range_inf_iff (S := S) (L := L) hs
    (fun f hf ↦ hw f hf (p z⁻¹) (τ z⁻¹) (hτ z⁻¹))
    (Subgroup.le_normalizer_iff.1 hN' _ (p z⁻¹).property)
  have hχ (x : X) : DiagonalizableGroup.pointsMulEquiv (τ z⁻¹) x =
      DiagonalizableGroup.pointsMulEquiv (τ z) x⁻¹ := by
    rw [map_inv, map_inv, map_inv, inv_apply]
  simp only [map_inv p, Subgroup.coe_inv, inv_inv, hχ] at h₂
  refine Subgroup.mem_positiveSubmonoid_iff.trans ((and_congr h₁ h₂).trans ?_)
  simp only [Set.forall_mem_union, Set.forall_mem_image, E, Set.mem_ofPred_eq, and_imp]

end Valued

section DVR

variable [IsFractionRing R K] [Module.FaithfullyFlat R S] [IsFractionRing S L]
  [Algebra.FiniteType R H] [IsDomain S] [IsDiscreteValuationRing S]

variable (S L) in
/-- The valuation of `L`, written additively. -/
private theorem exists_valuation : ∃ v : Lˣ →* Multiplicative ℤ, ∀ c : Lˣ,
    0 ≤ (v c).toAdd ↔ (c : L) ∈ (algebraMap S L).range := by
  let v := IsDiscreteValuationRing.maximalIdeal S
  refine ⟨(v.valuationOfNeZero (K := L))⁻¹, fun c ↦ ?_⟩
  have h : 0 ≤ ((v.valuationOfNeZero (K := L))⁻¹ c).toAdd ↔ v.valuation L c ≤ 1 := by
    rw [← v.valuationOfNeZero_eq, ← WithZero.coe_one, WithZero.coe_le_coe, inv_apply,
      toAdd_inv, neg_nonneg]
    rfl
  rw [h]
  exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨a, ha⟩ ↦ ha ▸ v.valuation_le_one a⟩

/-- Gordan's lemma for the integrality of the values of the characters in a finite set `P`. The
elements with this property form a finitely generated monoid, modulo the elements on which the
characters in a finite set `B` are integral. -/
private theorem exists_fg_forall_character_mem_range {Z : Type*} [Group Z] (χ : Z →* X →* Lˣ)
    {P B : Set X} (hP : P.Finite) (hB : B.Finite) :
    ∃ T : Submonoid Z, T.FG ∧
      (∀ t ∈ T, ∀ x ∈ P, (χ t x : L) ∈ (algebraMap S L).range) ∧
      ∀ z, (∀ x ∈ P, (χ z x : L) ∈ (algebraMap S L).range) →
        ∃ t ∈ T, ∀ x ∈ B, (χ (t⁻¹ * z) x : L) ∈ (algebraMap S L).range := by
  obtain ⟨v, hv⟩ := exists_valuation S L
  have := hP.to_subtype
  have := hB.to_subtype
  let V : Z →* Multiplicative (P ⊕ B → ℤ) := (MulEquiv.piMultiplicative _).symm.toMonoidHom.comp
    (MonoidHom.pi fun x ↦ v.comp ((MonoidHom.eval (Sum.elim (↑) (↑) x)).comp χ))
  obtain ⟨T, hT, hTP, hPT⟩ := Submonoid.exists_fg_forall_nonneg V
    fun x : P ↦ Pi.evalAddMonoidHom (fun _ ↦ ℤ) (Sum.inl x)
  refine ⟨T, hT, fun t ht x hx ↦ (hv _).1 (hTP t ht ⟨x, hx⟩), fun z hz ↦ ?_⟩
  obtain ⟨t, ht, htz⟩ := hPT z fun x ↦ (hv _).2 (hz x x.property)
  refine ⟨t, ht, fun x hx ↦ (hv _).1 ?_⟩
  have h : V (t⁻¹ * z) = 1 := by rw [map_mul, map_inv, htz, inv_mul_cancel]
  exact (congrFun (congrArg Multiplicative.toAdd h) (.inr ⟨x, hx⟩)).ge

/-- **The monoid of positive elements is finitely generated modulo `Z ∩ G(R)`.** Let `G` be of
finite type, and let the subgroup `Z` of `G(K)` be contained in the image of `D(X)(L)` in `G(L)` and
normalize `N` and `N'`. There is a finitely generated monoid `T` of positive elements of `Z` for
`G(R)`, `N` and `N'`, such that every positive element is a product of an element of `T` and an
element of `Z ∩ G(R)`. -/
theorem exists_fg_le_positiveSubmonoid_range {Z : Subgroup (WithConv (H →ₐ[R] K))}
    (hZ : ∀ z ∈ Z, AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) z) ∈ (mapDomain π).range)
    {N N' : Subgroup (WithConv (H →ₐ[R] K))} (hN : Z ≤ Subgroup.normalizer N)
    (hN' : Z ≤ Subgroup.normalizer N') :
    ∃ T : Submonoid Z, T.FG ∧ T ≤ (ι).range.positiveSubmonoid N N' Z.subtype ∧
      ∀ z ∈ (ι).range.positiveSubmonoid N N' Z.subtype, ∃ t ∈ T,
        t⁻¹ * z ∈ (ι).range.comap Z.subtype := by
  -- The group `W` of the pairs of an element `z` of `Z` and a point of `D(X)(L)` with image `z`.
  let W := MonoidHom.eqLocus ((mapDomain π).comp (.snd Z (WithConv (MonoidAlgebra S X →ₐ[S] L))))
    ((extendPoints R K S L H).comp (Z.subtype.comp (.fst _ _)))
  let p : W →* Z := (MonoidHom.fst _ _).comp W.subtype
  let τ : W →* WithConv (MonoidAlgebra S X →ₐ[S] L) := (MonoidHom.snd _ _).comp W.subtype
  have hτ (z : W) : mapDomain π (τ z) = extendPoints R K S L H (p z) := z.property
  have hp (z : Z) : ∃ y, p y = z := by
    obtain ⟨t, ht⟩ := hZ z z.property
    exact ⟨⟨(z, t), ht⟩, rfl⟩
  obtain ⟨s, hsf, hs, -⟩ := exists_generators_apply_conj K L π
  have hB : (⋃ f ∈ s, ((π f).coeff.support : Set X)).Finite :=
    (hsf ‹_›).biUnion fun f _ ↦ (π f).coeff.support.finite_toSet
  obtain ⟨P, hP, key⟩ := exists_finite_forall_mem_positiveSubmonoid_iff hτ hN hN'
  obtain ⟨χ, hχ⟩ : ∃ χ : W →* X →* Lˣ, ∀ z, χ z = DiagonalizableGroup.pointsMulEquiv (τ z) :=
    ⟨DiagonalizableGroup.pointsMulEquiv.toMonoidHom.comp τ, fun _ ↦ rfl⟩
  simp only [← hχ] at key
  obtain ⟨T, hT, hTP, hPT⟩ := exists_fg_forall_character_mem_range (S := S) χ hP hB
  refine ⟨T.map p, hT.map p, ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (key t).2 (hTP t ht)
  obtain ⟨y, rfl⟩ := hp z
  obtain ⟨t, ht, hty⟩ := hPT y ((key y).1 hz)
  simp only [hχ] at hty
  have h := mem_range_of_forall_support (S := S) (π := π) hs (hτ (t⁻¹ * y))
    fun f hf x hx ↦ hty x (Set.mem_biUnion hf hx)
  exact ⟨p t, ⟨t, ht, rfl⟩, by rw [← map_inv, ← map_mul]; exact h⟩

end DVR

end BialgHom
