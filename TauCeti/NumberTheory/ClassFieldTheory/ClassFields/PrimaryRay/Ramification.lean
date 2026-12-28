/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimaryRay.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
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

More generally, let `K(𝔪) ⊆ K(𝔫)`. Since `K(𝔪)/K` is unramified outside the support of `𝔪`,
every inertia group of `K(𝔫)/K` at a prime not above that support fixes `K(𝔪)`, and `K(𝔫)/K(𝔪)`
is unramified at every prime of `K(𝔫)` not above the support of `𝔫`. Let `v` be a prime of `K`
outside the support of `𝔪`, and let `𝔫` divide `v ^ n * 𝔪`, with no real place outside those of
`𝔪`. Then the converse holds at the primes above `v`: their inertia group in `Gal(K(𝔫)/K)` is
all of `Gal(K(𝔫)/K(𝔪))`. Indeed, the fixed field `F` of such an inertia group is unramified above
`v`, because `K(𝔫)/K` is abelian so that all primes above `v` share this inertia group. So the
conductor of `F`, which divides `𝔫`, is prime to `v` and divides `𝔪`, and `F`, having `p`-power
degree, lies in `K(𝔪)`. Rubin's case is `𝔪 = 1` and `𝔫 = q`.

The `K(𝔪)`-algebra structure on `K(𝔫)` is any one compatible with `K`, as in
`TauCeti.ClassFieldTheory.kerRayClassToClassGroupPrimaryArtinEquiv`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `isUnramifiedAt_primaryRayClassField_one`: `K(1)/K` is unramified.
* `isUnramifiedAt_primaryRayClassField_tower_top_of_notMem_support`: `K(𝔫)` is unramified over
  every intermediate field, such as `K(𝔪)`, away from the support of `𝔫`.
* `inertia_primaryRayClassField_le_range_restrictScalarsHom`: the inertia groups of `K(𝔫)/K` at
  primes not above the support of `𝔪` lie in `Gal(K(𝔫)/K(𝔪))`.
* `inertia_primaryRayClassField_eq_range_restrictScalarsHom`: if `𝔫 ∣ v ^ n * 𝔪` with `v` outside
  the support of `𝔪`, the inertia group of a prime above `v` is `Gal(K(𝔫)/K(𝔪))`.
* `ramificationIdx_primaryRayClassField_eq_finrank`,
  `ramificationIdx_primaryRayClassField_primaryRayClassField_eq_finrank`: such a prime has
  ramification index `[K(𝔫) : K(𝔪)]` over `K` and over `K(𝔪)`, so `K(𝔫)/K(𝔪)` is totally
  ramified there.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter IV, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6.
-/

public section

open NumberField IntermediateField IsDedekindDomain TauCeti.GlobalNumberFields
open scoped Nat

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (𝔪 𝔫 : Modulus K) (p : ℕ)

/-- The primary Hilbert class field `K(1)` is unramified over `K` at every prime. -/
theorem isUnramifiedAt_primaryRayClassField_one
    (u : HeightOneSpectrum (𝓞 (primaryRayClassField (Modulus.one K) p))) :
    Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_primaryRayClassField _ p)).1 u

variable {𝔫 p} in
/-- Let `w` be a prime of `K(𝔫)` above a prime `v` of `K`. The fixed field of the inertia group
of `w` in `Gal(K(𝔫)/K)` is unramified over `K` at every prime above `v`, because all primes of
`K(𝔫)` above `v` share the inertia group of `w`, the Galois group being commutative. -/
private theorem isUnramifiedIn_fixedField_inertia {v : HeightOneSpectrum (𝓞 K)}
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedIn (𝓞 (fixedField (w.inertia Gal(primaryRayClassField 𝔫 p/K))))
      v.asIdeal := by
  intro P _ _
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P v.asIdeal
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (primaryRayClassField 𝔫 p)) P
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P v.asIdeal
  rw [← Ideal.ramificationIdx_eq_one_iff, Ideal.over_def Q P,
    Ideal.ramificationIdx_under_fixedField_eq_one_iff,
    Ideal.inertia_eq_of_liesOver v.asIdeal w Q Gal(primaryRayClassField 𝔫 p/K)]

/-- **`K(𝔫)/M` is unramified outside the support of `𝔫`.** Let `M` be a field between `K` and the
primary ray class field `K(𝔫)`, for instance `K(𝔪)`. A prime of `K(𝔫)` that does not lie above a
prime of the support of `𝔫` is unramified over `M`. -/
theorem isUnramifiedAt_primaryRayClassField_tower_top_of_notMem_support {M : Type*} [Field M]
    [Algebra K M] [Algebra M (primaryRayClassField 𝔫 p)]
    [IsScalarTower K M (primaryRayClassField 𝔫 p)]
    (w : HeightOneSpectrum (𝓞 (primaryRayClassField 𝔫 p))) (hw : w.under (𝓞 K) ∉ 𝔫.support) :
    Algebra.IsUnramifiedAt (𝓞 M) w.asIdeal :=
  have := (isAdmissibleModulus_primaryRayClassField 𝔫 p).isUnramifiedAt_of_notMem_support hw w
  Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) w.asIdeal

variable [Algebra (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)]
  [IsScalarTower K (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)]

/-- **Inertia groups of `K(𝔫)/K` fix `K(𝔪)` away from `𝔪`.** The inertia group in
`Gal(K(𝔫)/K)` of a prime `w` of `K(𝔫)` lying over no prime of the support of `𝔪` is contained in
`Gal(K(𝔫)/K(𝔪))`, because `K(𝔪)` is unramified over `K` outside the support of `𝔪`. For `𝔪 = 1`
this holds for every prime `w`. -/
theorem inertia_primaryRayClassField_le_range_restrictScalarsHom
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime]
    (hw : ∀ u ∈ 𝔪.support, ¬ w.LiesOver u.asIdeal) :
    w.inertia Gal(primaryRayClassField 𝔫 p/K) ≤
      (AlgEquiv.restrictScalarsHom (S := primaryRayClassField 𝔪 p) K).range := by
  rcases eq_or_ne w ⊥ with rfl | hw0
  · have : FaithfulSMul Gal(primaryRayClassField 𝔫 p/K) (𝓞 (primaryRayClassField 𝔫 p)) :=
      IsGaloisGroup.faithful (𝓞 K)
    rw [Ideal.inertia_bot]
    exact bot_le
  intro σ hσ
  rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom, MonoidHom.mem_ker]
  have hmem : AlgEquiv.restrictNormalHom (primaryRayClassField 𝔪 p) σ ∈
      (w.under (𝓞 (primaryRayClassField 𝔪 p))).inertia Gal(primaryRayClassField 𝔪 p/K) := by
    rw [← Ideal.map_inertia_restrictNormalHom w]
    exact Subgroup.mem_map_of_mem _ hσ
  let u : HeightOneSpectrum (𝓞 K) :=
    ⟨w.under (𝓞 K), inferInstance, fun h ↦ hw0 (Ideal.eq_bot_of_under_eq_bot h)⟩
  have : w.LiesOver u.asIdeal := ⟨rfl⟩
  have := (isAdmissibleModulus_primaryRayClassField 𝔪 p).isUnramifiedAway u
    (fun hu ↦ hw u hu this) (w.under (𝓞 (primaryRayClassField 𝔪 p)))
  rwa [(Ideal.isUnramifiedAt_iff_inertia_eq_bot _).1 this, Subgroup.mem_bot] at hmem

variable {𝔪 𝔫 p} in
/-- Let `𝔫` divide `v ^ n * 𝔪` for a prime `v` of `K`, and let `w` be a prime of `K(𝔫)` above
`v`. Every element of the fixed field of the inertia group of `w` in `Gal(K(𝔫)/K)` comes from
`K(𝔪)`. -/
private theorem exists_algebraMap_eq_of_mem_fixedField_inertia {v : HeightOneSpectrum (𝓞 K)}
    {n : ℕ} (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart ∣ v.asIdeal ^ n * 𝔪.finitePart)
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime] [w.LiesOver v.asIdeal]
    {x : primaryRayClassField 𝔫 p}
    (hx : x ∈ fixedField (w.inertia Gal(primaryRayClassField 𝔫 p/K))) :
    ∃ y : primaryRayClassField 𝔪 p,
      algebraMap (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p) y = x := by
  by_cases hp : p.Prime
  swap
  · -- For `p` not prime, `K(𝔫) = K`.
    obtain ⟨c, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (by
      rw [finrank_primaryRayClassField, Nat.factorization_eq_zero_of_not_prime _ hp,
        pow_zero])).2 x
    exact ⟨algebraMap K _ c, (IsScalarTower.algebraMap_apply K _ _ c).symm⟩
  let F := fixedField (w.inertia Gal(primaryRayClassField 𝔫 p/K))
  have : NumberField F := NumberField.of_module_finite K F
  -- The conductor of `F` divides `𝔫` and is prime to `v`, as `F` is unramified above `v`, so it
  -- divides `𝔪`.
  have hc : abelianConductor K F ∣ 𝔪 := by
    obtain ⟨hcf, hci⟩ := Modulus.dvd_iff.1 ((isAdmissibleModulus_iff_abelianConductor_dvd (L := F)
      𝔫).1 (isAdmissibleModulus_primaryRayClassField 𝔫 p).tower_bot)
    have hv := notMem_support_abelianConductor_iff.2 (isUnramifiedIn_fixedField_inertia (v := v) w)
    rw [Modulus.mem_support_iff] at hv
    have hcop : IsCoprime (abelianConductor K F).finitePart (v.asIdeal ^ n) := by
      refine (Ideal.isCoprime_iff_sup_eq.2 (by_contra fun h ↦ hv ?_)).pow_right
      exact Ideal.dvd_iff_le.2 (le_sup_left.trans (v.isMaximal.eq_of_le h le_sup_right).ge)
    exact Modulus.dvd_iff.2 ⟨hcop.dvd_of_dvd_mul_left (hcf.trans hfin), hci.trans hinf⟩
  let ι : F →ₐ[K] SeparableClosure K :=
    (primaryRayClassField 𝔫 p).val.comp (IsScalarTower.toAlgHom K F _)
  have hR : ι.fieldRange ≤ rayClassField 𝔪 := (isAdmissibleModulus_iff_le_rayClassField 𝔪 ι).1
    ((isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).2 hc)
  have hdvd : Module.finrank K ι.fieldRange ∣ ordProj[p] (Nat.card (RayClassGroup 𝔫)) := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, ← finrank_primaryRayClassField]
    exact Dvd.intro _ (Module.finrank_mul_finrank K F (primaryRayClassField 𝔫 p))
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hle : ι.fieldRange ≤ primaryRayClassField 𝔪 p :=
    (le_primaryRayClassField_iff hp).2 ⟨hR, m, hm⟩
  -- `K(𝔪)` is normal over `K`, so it is the image of its embedding through `K(𝔫)`.
  let j : primaryRayClassField 𝔪 p →ₐ[K] SeparableClosure K :=
    (primaryRayClassField 𝔫 p).val.comp (IsScalarTower.toAlgHom K _ _)
  have hxj : ι ⟨x, hx⟩ ∈ j.fieldRange := by
    rw [AlgHom.fieldRange_of_normal]
    exact hle ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := hxj
  exact ⟨y, Subtype.ext (by simpa [j, ι] using hy)⟩

variable {𝔪 𝔫 p} in
/-- **`Gal(K(𝔫)/K(𝔪))` is an inertia group.** Let `v` be a prime of `K` outside the support of
`𝔪`, and let `𝔫` divide `v ^ n * 𝔪`, with no real place outside those of `𝔪`. Then the inertia
group in `Gal(K(𝔫)/K)` of every prime `w` of the primary ray class field `K(𝔫)` above `v` is
`Gal(K(𝔫)/K(𝔪))`. For `𝔪 = 1` and `𝔫` a prime `q` of `K` this is Rubin's
`Γ_q = Gal(K(q)/K(1))`. -/
theorem inertia_primaryRayClassField_eq_range_restrictScalarsHom {v : HeightOneSpectrum (𝓞 K)}
    {n : ℕ} (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart ∣ v.asIdeal ^ n * 𝔪.finitePart) (hv : v ∉ 𝔪.support)
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.inertia Gal(primaryRayClassField 𝔫 p/K) =
      (AlgEquiv.restrictScalarsHom (S := primaryRayClassField 𝔪 p) K).range := by
  refine le_antisymm (inertia_primaryRayClassField_le_range_restrictScalarsHom 𝔪 𝔫 p w
    fun u hu _ ↦ hv ?_) ?_
  · rwa [← HeightOneSpectrum.ext ((w.over_def u.asIdeal).trans (w.over_def v.asIdeal).symm)]
  rintro _ ⟨τ, rfl⟩
  rw [← IntermediateField.fixingSubgroup_fixedField (w.inertia Gal(primaryRayClassField 𝔫 p/K)),
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := exists_algebraMap_eq_of_mem_fixedField_inertia hinf hfin w hx
  simp

variable {𝔪 𝔫 p} in
/-- Let `v` be a prime of `K` outside the support of `𝔪`, and let `𝔫` divide `v ^ n * 𝔪`, with
no real place outside those of `𝔪`. The ramification index over `K` of a prime `w` of the
primary ray class field `K(𝔫)` above `v` is the degree `[K(𝔫) : K(𝔪)]`. -/
theorem ramificationIdx_primaryRayClassField_eq_finrank {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
    (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart ∣ v.asIdeal ^ n * 𝔪.finitePart) (hv : v ∉ 𝔪.support)
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.ramificationIdx (𝓞 K) =
      Module.finrank (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p) := by
  have := IsGalois.tower_top_of_isGalois K (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) Gal(primaryRayClassField 𝔫 p/K) w,
    inertia_primaryRayClassField_eq_range_restrictScalarsHom hinf hfin hv w,
    TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.natCard_embeddingSubgroup]

variable {𝔪 𝔫 p} in
/-- **`K(𝔫)/K(𝔪)` is totally ramified above `v`.** Let `v` be a prime of `K` outside the support
of `𝔪`, and let `𝔫` divide `v ^ n * 𝔪`, with no real place outside those of `𝔪`; for instance
`𝔪 = 1` and `𝔫` a prime `q` of `K`. Every prime `w` of the primary ray class field `K(𝔫)` above
`v` has ramification index `[K(𝔫) : K(𝔪)]` over `K(𝔪)`. -/
theorem ramificationIdx_primaryRayClassField_primaryRayClassField_eq_finrank
    {v : HeightOneSpectrum (𝓞 K)} {n : ℕ} (hinf : 𝔫.infinitePart ⊆ 𝔪.infinitePart)
    (hfin : 𝔫.finitePart ∣ v.asIdeal ^ n * 𝔪.finitePart) (hv : v ∉ 𝔪.support)
    (w : Ideal (𝓞 (primaryRayClassField 𝔫 p))) [w.IsPrime] [w.LiesOver v.asIdeal] :
    w.ramificationIdx (𝓞 (primaryRayClassField 𝔪 p)) =
      Module.finrank (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p) := by
  have := (isAdmissibleModulus_primaryRayClassField 𝔪 p).isUnramifiedAway v hv
    (w.under (𝓞 (primaryRayClassField 𝔪 p)))
  rw [← ramificationIdx_primaryRayClassField_eq_finrank hinf hfin hv w,
    Ideal.ramificationIdx_tower (R := 𝓞 K) (w.under (𝓞 (primaryRayClassField 𝔪 p))) w,
    Ideal.ramificationIdx_eq_one_iff.2 this, one_mul]

end TauCeti.ClassFieldTheory
