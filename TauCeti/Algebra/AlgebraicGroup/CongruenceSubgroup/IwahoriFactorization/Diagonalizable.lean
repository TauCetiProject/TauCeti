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
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Conjugation
import TauCeti.Algebra.Group.Semiconj
import TauCeti.RingTheory.DiscreteValuationRing.Gordan
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Positive elements of a torus that splits over an extension

Let `G = Spec H` be an affine group over a commutative ring `R`, and let `K` be a localization of
`R`. Let `S` be a faithfully flat `R`-algebra, and let `L` be a common extension of `K` and `S`. Let
`Z` be a subgroup of `G(K)` which becomes diagonalizable over `S`: there is a homomorphism
`π : D(X) → G_S`, for a commutative group `X`, such that `Z` is contained in the image of `D(X)(L)`.
The example to have in mind is the group `T(K)` for a torus `T` over `R` that is a closed subgroup
of `G`, where `R` is the valuation ring of a nonarchimedean local field `K`. The torus need not be
split over `K`. Then `S` is the valuation ring of an extension `L` of `K` that splits the torus.

Let `N` and `N'` be subgroups of `G(K)`. This file studies the monoid `Z⁺` of positive elements of
`Z` for the group `G(R)` and for `N` and `N'` (`Subgroup.positiveSubmonoid`): the elements `z` with
`z (G(R) ∩ N) z⁻¹ ⊆ G(R) ∩ N` and `z⁻¹ (G(R) ∩ N') z ⊆ G(R) ∩ N'`.

* Let `S` be noetherian and integrally closed in the domain `L`, of any dimension. Then positive
  elements for `G(R)` are positive for every congruence subgroup of `G(R)`
  (`BialgHom.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup`).
* Let `S` be a discrete valuation ring with fraction field `L`. If `G` is of finite type and `Z`
  normalizes `N` and `N'`, then there is a finitely generated submonoid `T` of `Z⁺` such that every
  element of `Z⁺` is a product of an element of `T` and an element of `Z ∩ G(R)`
  (`BialgHom.exists_fg_le_positiveSubmonoid_range`).

For the proof, choose generators `f` of the `S`-algebra `S ⊗ H` such that `D(X)` acts on `f` by a
character `x`, for the conjugation action (`BialgHom.exists_adjoin_eq_top_forall_conj_apply`). Let
`z ∈ Z` be the image under `π` of a point `t` of `D(X)(L)`. If `z` is positive and `f(u) ≠ 0` for
some `u` in `G(R) ∩ N`, then `x(t) ^ n * f(u) = f(z ^ n u z⁻ⁿ)` is in `S` for all `n ≥ 0`, so `x(t)`
is in `S`. Likewise `x(t)⁻¹` is in `S` if `f(u) ≠ 0` for some `u` in `G(R) ∩ N'`. So if `z` is
positive, then `x(t) ∈ S` for the characters `x` that belong to certain generators `f`, and for the
inverses of certain others. This gives the first statement.

If `Z` normalizes `N` and `N'`, then these conditions are also sufficient for `z` to be positive. If
`G` is of finite type, finitely many generators suffice. Moreover `z` is in `G(R)` if `x(t) ∈ S` for
the finitely many characters `x` that occur in the functions `π f` on `D(X)`. If `S` is a discrete
valuation ring, these are linear inequalities `0 ≤ val (x(t))`, and the second statement follows
from Gordan's lemma.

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

namespace BialgHom

variable {R K S L H X : Type*} [CommRing R] [CommRing K] [Algebra R K] [CommRing S] [Algebra R S]
  [CommRing L] [Algebra S L] [Algebra R L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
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

private theorem extendPoints_apply (g : WithConv (H →ₐ[R] K)) :
    extendPoints R K S L H g =
      AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) g) :=
  rfl

section Valued

variable (K L) in
/-- There are generators `f` of `S ⊗ H` such that `f(z g z⁻¹) = x(t) f(g)` for `g` in `G(K)`, if `z`
in `G(K)` is the image of `t` in `D(X)(L)`, where `x = w f` is a character of `D(X)`. Finitely many
of them suffice if `G` is of finite type. -/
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
    · obtain ⟨s, hs, hs', h⟩ := exists_finite_adjoin_eq_top_forall_conj_apply π
      exact ⟨s, fun _ ↦ hs, hs', fun f hf ↦ (h f hf).imp fun _ hx ↦ hx L⟩
    · obtain ⟨s, hs', h⟩ := exists_adjoin_eq_top_forall_conj_apply π
      exact ⟨s, fun h ↦ (hH h).elim, hs', fun f hf ↦ (h f hf).imp fun _ hx ↦ hx L⟩
  choose! w hw using h
  refine ⟨s, hs, hs', w, fun f hf z t ht g ↦ ?_⟩
  rw [map_mul, map_mul, map_inv, ← ht, hw f hf, DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.charOfPoint_apply_coe]

variable (M : Submonoid R) [IsLocalization M K] [Module.FaithfullyFlat R S]
  [IsIntegrallyClosedIn S L]

include M

/-- A point of `G(K)` is in `G(R)` if and only if generators of `S ⊗ H` have values in `S`. -/
private theorem mem_range_iff_extendPoints {s : Set (S ⊗[R] H)}
    (hs : Algebra.adjoin S s = ⊤) {g : WithConv (H →ₐ[R] K)} :
    g ∈ (ι).range ↔
      ∀ f ∈ s, (extendPoints R K S L H g).ofConv f ∈ (algebraMap S L).range :=
  have : FaithfulSMul S L := IsIntegralClosure.faithfulSMul S S L
  mem_range_mapValue_iff_baseChangePointsMulEquiv M hs

variable [IsDomain L] [IsNoetherianRing S]

/-- If `f(z g z⁻¹) = c f(g)` for all `g`, and `z ^ n u z⁻ⁿ ∈ G(R)` for some `u` with `f(u) ≠ 0` and
all `n ≥ 0`, then `c ∈ S`. -/
private theorem character_mem_range {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z u : WithConv (H →ₐ[R] K)} {f : S ⊗[R] H} (hf : f ∈ s) {c : Lˣ}
    (hc : ∀ g, (extendPoints R K S L H (z * g * z⁻¹)).ofConv f =
      c * (extendPoints R K S L H g).ofConv f)
    (hu : (extendPoints R K S L H u).ofConv f ≠ 0)
    (h : ∀ n : ℕ, z ^ n * u * (z ^ n)⁻¹ ∈ (ι).range) : (c : L) ∈ (algebraMap S L).range := by
  refine IsIntegrallyClosedIn.mem_range_of_forall_pow_mul_mem
    (mem_nonZeroDivisors_of_ne_zero hu) fun n ↦ ?_
  have hn := (mem_range_iff_extendPoints (S := S) (L := L) M hs).1 (h n) f hf
  convert hn using 1
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, ← hc]
    congr 2
    group

variable (π) in
/-- **Bounded orbits in congruence subgroups.** Let `K` be a localization of `R`, and
`S` a noetherian and faithfully flat `R`-algebra that is integrally closed in a domain `L`, which is
also a `K`-algebra. Let `π : D(X) → G_S` be a homomorphism. Let `z ∈ G(K)` be in the image of
`D(X)(L)` in `G(L)`, and let `u` be in the congruence subgroup of level `J` of `G(R)`. If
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
  rw [← extendPoints_apply] at hz
  obtain ⟨t, ht⟩ := hz
  have : FaithfulSMul S L := IsIntegralClosure.faithfulSMul S S L
  simp only [mem_map_mapValue_congruenceSubgroup_iff_baseChangePointsMulEquiv (S := S) (L := L) M
    hs, ← extendPoints_apply] at hu ⊢
  intro f hf
  have hc := hw f hf z t ht
  have h1 := hc 1
  rw [mul_one, mul_inv_cancel, map_one, AlgHom.convOne_apply] at h1
  obtain ⟨a, ha, hau⟩ := hu f hf
  rw [hc]
  by_cases h0 : (extendPoints R K S L H u).ofConv f = 0
  · exact ⟨a, ha, by rw [hau, h0, mul_zero]⟩
  obtain ⟨c, hc'⟩ := character_mem_range M hs hf hc h0 h
  exact ⟨c * a, Ideal.mul_mem_left _ _ ha, by rw [map_mul, hc', hau, mul_sub, ← h1]⟩

variable {Z : Subgroup (WithConv (H →ₐ[R] K))}
  (hZ : ∀ z ∈ Z, AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) z) ∈ (mapDomain π).range)
  {N N' : Subgroup (WithConv (H →ₐ[R] K))}

omit [IsDomain L] [IsNoetherianRing S] in
/-- A point of `G(K)` that is the image of a point `t` of `D(X)(L)` is in `G(R)` if `x(t) ∈ S` for
the characters `x` in the support of `π f`, for `f` in a set of generators. -/
private theorem mem_range_of_forall_support {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z : WithConv (H →ₐ[R] K)} {t : WithConv (MonoidAlgebra S X →ₐ[S] L)}
    (ht : mapDomain π t = extendPoints R K S L H z)
    (h : ∀ f ∈ s, ∀ x ∈ (π f).coeff.support,
      (DiagonalizableGroup.pointsMulEquiv t x : L) ∈ (algebraMap S L).range) :
    z ∈ (ι).range := by
  refine (mem_range_iff_extendPoints (S := S) (L := L) M hs).2 fun f hf ↦ ?_
  rw [← ht, mapDomain_apply_apply, ← DiagonalizableGroup.point_charOfPoint t.ofConv,
    DiagonalizableGroup.point_apply, Finsupp.sum]
  exact sum_mem fun x hx ↦ mul_mem ⟨_, rfl⟩ (h f hf x hx)

/-- Let conjugation by `z` map `P` into itself. Then it maps `G(R) ∩ P` into itself if and only if
`c f ∈ S` for the generators `f` that do not vanish on `G(R) ∩ P`, where `c f` is the eigenvalue of
the conjugation on `f`. -/
private theorem forall_conj_mem_range_inf_iff {s : Set (S ⊗[R] H)} (hs : Algebra.adjoin S s = ⊤)
    {z : WithConv (H →ₐ[R] K)} {c : S ⊗[R] H → Lˣ}
    (hc : ∀ f ∈ s, ∀ g, (extendPoints R K S L H (z * g * z⁻¹)).ofConv f =
      c f * (extendPoints R K S L H g).ofConv f)
    {P : Subgroup (WithConv (H →ₐ[R] K))} (hP : ∀ u ∈ P, z * u * z⁻¹ ∈ P) :
    (∀ u ∈ (ι).range ⊓ P, z * u * z⁻¹ ∈ (ι).range ⊓ P) ↔
      ∀ f ∈ s, (∃ u ∈ (ι).range ⊓ P, (extendPoints R K S L H u).ofConv f ≠ 0) →
        (c f : L) ∈ (algebraMap S L).range := by
  constructor
  · rintro h f hf ⟨u, hu, hu0⟩
    exact character_mem_range M hs hf (hc f hf) hu0 fun n ↦
      (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_forall h n u hu)).1
  · refine fun h u hu ↦ ⟨(mem_range_iff_extendPoints (S := S) (L := L) M hs).2 fun f hf ↦ ?_,
      hP u hu.2⟩
    rw [hc f hf]
    by_cases h0 : (extendPoints R K S L H u).ofConv f = 0
    · simp [h0]
    · exact mul_mem (h f hf ⟨u, hu, h0⟩) ((mem_range_iff_extendPoints M hs).1 hu.1 f hf)

include hZ

variable (π) in
/-- **Positive elements for `G(R)` are positive for its congruence subgroups.** Let `K` be a
localization of `R`, and `S` a noetherian and faithfully flat `R`-algebra that is integrally
closed in a domain `L`, which is also a `K`-algebra. Let `π : D(X) → G_S` be a homomorphism, and
let `Z` be a subgroup of `G(K)` contained in the image of `D(X)(L)` in `G(L)`. Then the elements of
`Z` that are positive for `G(R)`, `N` and `N'` are positive for every congruence subgroup of `G(R)`,
`N` and `N'`. -/
theorem positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup
    (J : Ideal R) :
    (ι).range.positiveSubmonoid N N' Z.subtype ≤
      ((congruenceSubgroup R H J).map ι).positiveSubmonoid N N' Z.subtype := by
  intro a ha
  have hp (n : ℕ) := Subgroup.mem_positiveSubmonoid_iff.1 (pow_mem ha n)
  have hle := Subgroup.map_le_range ι (congruenceSubgroup R H J)
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ⟨?_, ?_⟩, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact π.conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range M (hZ a a.property) hu.1
      fun n ↦ by simpa using ((hp n).1 u ⟨hle hu.1, hu.2⟩).1
  · simpa using ((hp 1).1 u ⟨hle hu.1, hu.2⟩).2
  · simpa using π.conj_mem_map_congruenceSubgroup_of_forall_pow_conj_mem_range
      M (hZ _ (inv_mem a.property)) hu.1 fun n ↦ by simpa using ((hp n).2 u ⟨hle hu.1, hu.2⟩).1
  · simpa using ((hp 1).2 u ⟨hle hu.1, hu.2⟩).2

omit hZ in
/-- Let `Z` normalize `N` and `N'`. Positivity for `G(R)` is the integrality of the values of
finitely many characters of `D(X)`, for a group `W` of pairs of an element of `Z` and a point of
`D(X)(L)` above it. -/
private theorem exists_finite_forall_mem_positiveSubmonoid_iff [Algebra.FiniteType R H]
    {W : Type*} [Group W] {p : W →* Z} {τ : W →* WithConv (MonoidAlgebra S X →ₐ[S] L)}
    (hτ : ∀ z, mapDomain π (τ z) = extendPoints R K S L H (p z))
    (hN : Z ≤ Subgroup.normalizer N) (hN' : Z ≤ Subgroup.normalizer N') :
    ∃ P : Set X, P.Finite ∧ ∀ z : W, p z ∈ (ι).range.positiveSubmonoid N N' Z.subtype ↔
      ∀ x ∈ P, (DiagonalizableGroup.pointsMulEquiv (τ z) x : L) ∈ (algebraMap S L).range := by
  obtain ⟨s, hsf, hs, w, hw⟩ := exists_generators_apply_conj K L π
  -- The functions in `s` that do not vanish on the integral points of `U`.
  let E (U : Subgroup (WithConv (H →ₐ[R] K))) : Set (S ⊗[R] H) :=
    {f ∈ s | ∃ u ∈ (ι).range ⊓ U, (extendPoints R K S L H u).ofConv f ≠ 0}
  have hE (U) : (w '' E U).Finite := ((hsf ‹_›).subset (Set.sep_subset _ _)).image w
  refine ⟨w '' E N ∪ (·⁻¹) '' (w '' E N'), (hE N).union ((hE N').image _), fun z ↦ ?_⟩
  have h₁ := forall_conj_mem_range_inf_iff (S := S) (L := L) M hs
    (fun f hf ↦ hw f hf (p z) (τ z) (hτ z))
    (Subgroup.le_normalizer_iff.1 hN _ (p z).property)
  have h₂ := forall_conj_mem_range_inf_iff (S := S) (L := L) M hs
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

variable (M : Submonoid R) [IsLocalization M K] [Module.FaithfullyFlat R S] [IsFractionRing S L]
  [Algebra.FiniteType R H] [IsDomain S] [IsDiscreteValuationRing S]

include M

variable (π) in
/-- **The monoid of positive elements is finitely generated modulo `Z ∩ G(R)`.** Let `K` be a
localization of `R`, let `S` be a discrete valuation ring that is faithfully flat over
`R`, and let its fraction field `L` be a `K`-algebra. Let `G` be of finite type, and let
`π : D(X) → G_S` be a homomorphism. Let the subgroup `Z` of `G(K)` be contained in the image of
`D(X)(L)` in `G(L)` and normalize `N` and `N'`. There is a finitely generated monoid `T` of positive
elements of `Z` for `G(R)`, `N` and `N'`, such that every positive element is a product of an
element of `T` and an element of `Z ∩ G(R)`. -/
theorem exists_fg_le_positiveSubmonoid_range {Z : Subgroup (WithConv (H →ₐ[R] K))}
    (hZ : ∀ z ∈ Z, AlgHom.baseChangePointsMulEquiv (K := S)
      (AlgHom.mapValue (IsScalarTower.toAlgHom R K L) z) ∈ (mapDomain π).range)
    {N N' : Subgroup (WithConv (H →ₐ[R] K))} (hN : Z ≤ Subgroup.normalizer N)
    (hN' : Z ≤ Subgroup.normalizer N') :
    ∃ T : Submonoid Z, T.FG ∧ T ≤ (ι).range.positiveSubmonoid N N' Z.subtype ∧
      ∀ z ∈ (ι).range.positiveSubmonoid N N' Z.subtype, ∃ t ∈ T,
        t⁻¹ * z ∈ (ι).range.comap Z.subtype := by
  let := IsFractionRing.toField S (K := L)
  have : IsIntegrallyClosedIn S L := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).1 inferInstance
  -- The group `W` of the pairs of an element `z` of `Z` and a point of `D(X)(L)` with image `z`.
  let W := MonoidHom.eqLocus ((mapDomain π).comp (.snd Z (WithConv (MonoidAlgebra S X →ₐ[S] L))))
    ((extendPoints R K S L H).comp (Z.subtype.comp (.fst _ _)))
  let p : W →* Z := (MonoidHom.fst _ _).comp W.subtype
  let τ : W →* WithConv (MonoidAlgebra S X →ₐ[S] L) := (MonoidHom.snd _ _).comp W.subtype
  -- This is the definition of `W`.
  have hτ (y : W) : mapDomain π (τ y) = extendPoints R K S L H (p y) := y.property
  have hp (z : Z) : ∃ y, p y = z := by
    obtain ⟨t, ht⟩ := hZ z z.property
    exact ⟨⟨(z, t), ht⟩, rfl⟩
  let χ (x : X) : W →* Lˣ :=
    (MonoidHom.eval x).comp (DiagonalizableGroup.pointsMulEquiv.toMonoidHom.comp τ)
  have hχ (x y) : DiagonalizableGroup.pointsMulEquiv (τ y) x = χ x y := rfl
  obtain ⟨s, hsf, hs, -⟩ := exists_generators_apply_conj K L π
  -- The characters `P` describe positivity, and the characters `B` describe integral points.
  let B : Set X := ⋃ f ∈ s, (π f).coeff.support
  have : Finite B := ((hsf ‹_›).biUnion fun f _ ↦ (π f).coeff.support.finite_toSet).to_subtype
  obtain ⟨P, hP, key⟩ := exists_finite_forall_mem_positiveSubmonoid_iff M hτ hN hN'
  have := hP.to_subtype
  simp only [hχ] at key
  obtain ⟨T, hT, hTP, hPT⟩ := TauCeti.IsDiscreteValuationRing.exists_fg_forall_mem_range_algebraMap
    (R := S) (fun x : P ↦ χ x) fun x : B ↦ χ x
  refine ⟨T.map p, hT.map p, ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (key y).2 fun x hx ↦ hTP y hy ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := hp z
  obtain ⟨t, ht, hty⟩ := hPT y fun x ↦ (key y).1 hz x x.property
  refine ⟨p t, ⟨t, ht, rfl⟩, ?_⟩
  rw [← map_inv, ← map_mul, Subgroup.mem_comap]
  refine mem_range_of_forall_support (S := S) (π := π) M hs (hτ (t⁻¹ * y)) fun f hf x hx ↦ ?_
  obtain ⟨r, hr⟩ := hty ⟨x, Set.mem_biUnion hf hx⟩
  rw [hχ, ← hr]
  exact ⟨r, rfl⟩

end DVR

end BialgHom
