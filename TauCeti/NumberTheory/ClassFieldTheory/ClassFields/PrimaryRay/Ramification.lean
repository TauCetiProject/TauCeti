/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimaryRay.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois

/-!
# Ramification in primary ray class fields

Let `K` be a number field, `p` a prime, `K(𝔪)` the primary ray class field of a modulus `𝔪`
(`primaryRayClassField 𝔪 p`) and `K(1)` the primary Hilbert class field. For a prime `q` of `K`
these are Rubin's fields `K(q)` and `K(1)`, and `Γ_q = Gal(K(q)/K(1))`. This file proves that
`K(q)/K(1)` is unramified outside `q` and totally ramified at every prime above `q`, with `Γ_q`
the inertia group; the Kolyvagin derivative attached to `q` is built from a generator of this
inertia group.

Since `K(1)/K` is unramified everywhere, every inertia group of `K(𝔪)/K` fixes `K(1)`, and
`K(𝔪)/K(1)` is unramified at every prime of `K(𝔪)` not above the support of `𝔪`. When `𝔪` has no
infinite part and its support is contained in a single prime `v` of `K`, the converse holds at the
primes above `v`: their inertia group in `Gal(K(𝔪)/K)` is all of `Γ_𝔪 = Gal(K(𝔪)/K(1))`. Indeed,
the fixed field `F` of such an inertia group is unramified above `v`, because `K(𝔪)/K` is abelian
so that all primes above `v` share this inertia group, and it is unramified at the other places
because `𝔪` is admissible for it. So `F` lies in the Hilbert class field and, having `p`-power
degree, in `K(1)`.

The `K(1)`-algebra structure on `K(𝔪)` is any one compatible with `K`, as in
`TauCeti.ClassFieldTheory.kerRayClassToClassGroupPrimaryArtinEquiv`.

## Main results

* `TauCeti.ClassFieldTheory.inertia_primaryRayClassField_le_range_restrictScalarsHom`: every
  inertia group of `K(𝔪)/K` lies in `Γ_𝔪`.
* `TauCeti.ClassFieldTheory.isUnramifiedAt_primaryRayClassField_of_notMem_support`: `K(𝔪)/K(1)`
  is unramified away from the support of `𝔪`.
* `TauCeti.ClassFieldTheory.inertia_primaryRayClassField_eq_range_restrictScalarsHom`: if `𝔪`
  has no infinite part and support inside `{v}`, the inertia group of a prime above `v` is `Γ_𝔪`.
* `TauCeti.ClassFieldTheory.ramificationIdx_primaryRayClassField_eq_finrank`,
  `TauCeti.ClassFieldTheory.ramificationIdx_primaryRayClassField_one_eq_finrank`: such a prime has
  ramification index `[K(𝔪) : K(1)]` over `K` and over `K(1)`, so `K(𝔪)/K(1)` is totally ramified
  there.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter IV, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6.
-/

public section

open NumberField IntermediateField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped Nat

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) (p : ℕ)

/-- The primary Hilbert class field `K(1)` is unramified over `K` at every prime. -/
theorem isUnramifiedAt_primaryRayClassField_one
    (u : HeightOneSpectrum (𝓞 (primaryRayClassField (Modulus.one K) p))) :
    Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_primaryRayClassField _ p)).1 u

variable {𝔪 p} in
/-- Let the support of `𝔪` be contained in `{v}`, and let `w` be a prime of `K(𝔪)` above `v`. The
fixed field of the inertia group of `w` in `Gal(K(𝔪)/K)` is unramified over `K` at every prime:
above `v` because all primes of `K(𝔪)` above `v` share the inertia group of `w`, the Galois group
being commutative, and elsewhere because `𝔪` is admissible for it. -/
private theorem isUnramifiedAt_fixedField_inertia {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ u ∈ 𝔪.support, u = v) (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime]
    [w.LiesOver v.asIdeal]
    (u : HeightOneSpectrum (𝓞 (fixedField (w.inertia Gal(primaryRayClassField 𝔪 p/K))))) :
    Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal := by
  let G := Gal(primaryRayClassField 𝔪 p/K)
  let F := fixedField (w.inertia G)
  have : NumberField F := NumberField.of_module_finite K F
  by_cases hu : u.under (𝓞 K) ∈ 𝔪.support
  · obtain ⟨Q, hQ, hQu⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 (primaryRayClassField 𝔪 p)) u.asIdeal
    have hQv : Q.LiesOver v.asIdeal := by
      have : Q.LiesOver (u.under (𝓞 K)).asIdeal := Ideal.LiesOver.trans Q u.asIdeal _
      rwa [hv _ hu] at this
    have hker : (AlgEquiv.restrictNormalHom F : G →* Gal(F/K)).ker = w.inertia G := by
      rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, Ideal.over_def Q u.asIdeal,
      ← Ideal.map_inertia_restrictNormalHom, Subgroup.map_eq_bot_iff, hker,
      Ideal.inertia_eq_of_liesOver v.asIdeal w Q G]
  · exact (isAdmissibleModulus_primaryRayClassField 𝔪 p).tower_bot.isUnramifiedAt_of_notMem_support
      hu u

variable [Algebra (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)]
  [IsScalarTower K (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)]

/-- **Inertia groups of `K(𝔪)/K` fix `K(1)`.** Every inertia group of the primary ray class field
`K(𝔪)` over `K` lies in `Gal(K(𝔪)/K(1))`, because the primary Hilbert class field `K(1)` is
unramified over `K`. -/
theorem inertia_primaryRayClassField_le_range_restrictScalarsHom
    (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime] :
    w.inertia Gal(primaryRayClassField 𝔪 p/K) ≤
      (AlgEquiv.restrictScalarsHom (S := primaryRayClassField (Modulus.one K) p) K).range := by
  rcases eq_or_ne w ⊥ with rfl | hw
  · have : FaithfulSMul Gal(primaryRayClassField 𝔪 p/K) (𝓞 (primaryRayClassField 𝔪 p)) :=
      IsGaloisGroup.faithful (𝓞 K)
    rw [Ideal.inertia_bot]
    exact bot_le
  intro σ hσ
  rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom, MonoidHom.mem_ker]
  have hmem : AlgEquiv.restrictNormalHom (primaryRayClassField (Modulus.one K) p) σ ∈
      (w.under (𝓞 (primaryRayClassField (Modulus.one K) p))).inertia
        Gal(primaryRayClassField (Modulus.one K) p/K) := by
    rw [← Ideal.map_inertia_restrictNormalHom w]
    exact Subgroup.mem_map_of_mem _ hσ
  have hu : w.under (𝓞 (primaryRayClassField (Modulus.one K) p)) ≠ ⊥ :=
    fun h ↦ hw (Ideal.eq_bot_of_under_eq_bot h)
  have := isUnramifiedAt_primaryRayClassField_one p ⟨_, inferInstance, hu⟩
  rwa [(Ideal.isUnramifiedAt_iff_inertia_eq_bot _).1 this, Subgroup.mem_bot] at hmem

variable {𝔪 p} in
/-- Let `𝔪` have no infinite part and support inside `{v}`, and let `w` be a prime of `K(𝔪)`
above `v`. Every element of the fixed field of the inertia group of `w` in `Gal(K(𝔪)/K)` comes
from the primary Hilbert class field `K(1)`. -/
private theorem exists_algebraMap_eq_of_mem_fixedField_inertia (hinf : 𝔪.infinitePart = ∅)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ∀ u ∈ 𝔪.support, u = v)
    (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime] [w.LiesOver v.asIdeal]
    {x : primaryRayClassField 𝔪 p}
    (hx : x ∈ fixedField (w.inertia Gal(primaryRayClassField 𝔪 p/K))) :
    ∃ y : primaryRayClassField (Modulus.one K) p,
      algebraMap (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p) y = x := by
  by_cases hp : p.Prime
  swap
  · -- For `p` not prime, `K(𝔪) = K`.
    obtain ⟨c, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (by
      rw [finrank_primaryRayClassField, Nat.factorization_eq_zero_of_not_prime _ hp,
        pow_zero])).2 x
    exact ⟨algebraMap K _ c, (IsScalarTower.algebraMap_apply K _ _ c).symm⟩
  let F := fixedField (w.inertia Gal(primaryRayClassField 𝔪 p/K))
  have : NumberField F := NumberField.of_module_finite K F
  have hadm : IsAdmissibleModulus K F 𝔪 :=
    (isAdmissibleModulus_primaryRayClassField 𝔪 p).tower_bot
  have : IsUnramifiedAtInfinitePlaces K F :=
    ⟨fun u ↦ hadm.isUnramified_of_forall_ne (v := u.comap (algebraMap K F)) (by simp [hinf]) u⟩
  -- `F` is unramified at every place, so it embeds in the Hilbert class field, and in fact in
  -- `K(1)` since `[F : K]` is a power of `p`.
  let ι : F →ₐ[K] SeparableClosure K :=
    (primaryRayClassField 𝔪 p).val.comp (IsScalarTower.toAlgHom K F _)
  have hH : ι.fieldRange ≤ hilbertClassField K :=
    (isAdmissibleModulus_iff_le_rayClassField (Modulus.one K) ι).1
      (isAdmissibleModulus_one_iff.2 ⟨isUnramifiedAt_fixedField_inertia hv w, inferInstance⟩)
  have hdvd : Module.finrank K ι.fieldRange ∣ ordProj[p] (Nat.card (RayClassGroup 𝔪)) := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, ← finrank_primaryRayClassField]
    exact Dvd.intro _ (Module.finrank_mul_finrank K F (primaryRayClassField 𝔪 p))
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hle : ι.fieldRange ≤ primaryRayClassField (Modulus.one K) p :=
    (le_primaryRayClassField_iff hp).2 ⟨hH, n, hn⟩
  -- `K(1)` is normal over `K`, so it is the image of its embedding through `K(𝔪)`.
  let j : primaryRayClassField (Modulus.one K) p →ₐ[K] SeparableClosure K :=
    (primaryRayClassField 𝔪 p).val.comp (IsScalarTower.toAlgHom K _ _)
  obtain ⟨y, hy⟩ := (j.fieldRange_of_normal).symm ▸ hle ⟨⟨x, hx⟩, rfl⟩
  exact ⟨y, Subtype.val_injective hy⟩

variable {𝔪 p} in
/-- **`Γ_𝔪` is an inertia group.** Let `𝔪` be a modulus of `K` without infinite part whose
support is contained in `{v}`, for instance a prime `q` of `K`. Then the inertia group in
`Gal(K(𝔪)/K)` of every prime `w` of the primary ray class field `K(𝔪)` above `v` is
`Γ_𝔪 = Gal(K(𝔪)/K(1))`. -/
theorem inertia_primaryRayClassField_eq_range_restrictScalarsHom (hinf : 𝔪.infinitePart = ∅)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ∀ u ∈ 𝔪.support, u = v)
    (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.inertia Gal(primaryRayClassField 𝔪 p/K) =
      (AlgEquiv.restrictScalarsHom (S := primaryRayClassField (Modulus.one K) p) K).range := by
  refine le_antisymm (inertia_primaryRayClassField_le_range_restrictScalarsHom 𝔪 p w) ?_
  rintro _ ⟨τ, rfl⟩
  rw [← IntermediateField.fixingSubgroup_fixedField (w.inertia Gal(primaryRayClassField 𝔪 p/K)),
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := exists_algebraMap_eq_of_mem_fixedField_inertia hinf hv w hx
  simp

variable {𝔪 p} in
/-- Let `𝔪` be a modulus of `K` without infinite part whose support is contained in `{v}`. The
ramification index over `K` of a prime `w` of the primary ray class field `K(𝔪)` above `v` is the
degree `[K(𝔪) : K(1)]`, the order of `Γ_𝔪`. -/
theorem ramificationIdx_primaryRayClassField_eq_finrank
    (hinf : 𝔪.infinitePart = ∅) {v : HeightOneSpectrum (𝓞 K)} (hv : ∀ u ∈ 𝔪.support, u = v)
    (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.ramificationIdx (𝓞 K) =
      Module.finrank (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p) := by
  have := IsGalois.tower_top_of_isGalois K (primaryRayClassField (Modulus.one K) p)
    (primaryRayClassField 𝔪 p)
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(primaryRayClassField 𝔪 p/K) w,
    inertia_primaryRayClassField_eq_range_restrictScalarsHom hinf hv w,
    ← Nat.card_congr (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)).toEquiv,
    IsGalois.card_aut_eq_finrank]

variable {𝔪 p} in
/-- **`K(𝔪)/K(1)` is totally ramified above `v`.** Let `𝔪` be a modulus of `K` without infinite
part whose support is contained in `{v}`, for instance a prime `q` of `K`. Every prime `w` of the
primary ray class field `K(𝔪)` above `v` has ramification index `[K(𝔪) : K(1)]` over the primary
Hilbert class field `K(1)`. -/
theorem ramificationIdx_primaryRayClassField_one_eq_finrank
    (hinf : 𝔪.infinitePart = ∅) {v : HeightOneSpectrum (𝓞 K)} (hv : ∀ u ∈ 𝔪.support, u = v)
    (w : Ideal (𝓞 (primaryRayClassField 𝔪 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.ramificationIdx (𝓞 (primaryRayClassField (Modulus.one K) p)) =
      Module.finrank (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p) := by
  have hu : w.under (𝓞 (primaryRayClassField (Modulus.one K) p)) ≠ ⊥ :=
    fun h ↦ Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w (Ideal.eq_bot_of_under_eq_bot h)
  have := isUnramifiedAt_primaryRayClassField_one p ⟨_, inferInstance, hu⟩
  rw [← ramificationIdx_primaryRayClassField_eq_finrank hinf hv w,
    Ideal.ramificationIdx_tower (R := 𝓞 K)
      (w.under (𝓞 (primaryRayClassField (Modulus.one K) p))) w,
    Ideal.ramificationIdx_eq_one_iff.2 this, one_mul]

/-- **`K(𝔪)/K(1)` is unramified outside the support of `𝔪`.** A prime of the primary ray class
field `K(𝔪)` that does not lie above a prime of the support of `𝔪` is unramified over the
primary Hilbert class field `K(1)`. -/
theorem isUnramifiedAt_primaryRayClassField_of_notMem_support
    (w : HeightOneSpectrum (𝓞 (primaryRayClassField 𝔪 p))) (hw : w.under (𝓞 K) ∉ 𝔪.support) :
    Algebra.IsUnramifiedAt (𝓞 (primaryRayClassField (Modulus.one K) p)) w.asIdeal :=
  have := (isAdmissibleModulus_primaryRayClassField 𝔪 p).isUnramifiedAt_of_notMem_support hw w
  Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) w.asIdeal

end TauCeti.ClassFieldTheory
