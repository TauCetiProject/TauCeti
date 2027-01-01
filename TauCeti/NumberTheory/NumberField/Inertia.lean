/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
public import TauCeti.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.GroupTheory.Transfer
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The inertia subgroups generate the Galois group of a number field

Let `K` be a number field that is Galois over `ℚ`, with Galois group `G` acting on the ring of
integers `𝓞 K`. Each maximal ideal `P` of `𝓞 K` carries an inertia subgroup `P.inertia G`, the
elements of `G` acting trivially on `𝓞 K ⧸ P`, and its cardinality is the ramification index of
`P` over `ℤ` (`Ideal.card_inertia_eq_ramificationIdx`, in
`TauCeti/NumberTheory/RamificationInertia/Galois.lean`). This file proves that these subgroups
generate all of `G`:

`⨆ P : MaximalSpectrum (𝓞 K), P.asIdeal.inertia G = ⊤`.

The engine is a dictionary between ramification in an intermediate field and containment of
inertia subgroups. For a subgroup `H` with fixed field `F` and a prime `P` of `𝓞 K`, the prime of
`𝓞 F` below `P` is unramified over `ℤ` exactly when `P.inertia G ≤ H`: multiplicativity of
ramification in the tower `ℤ ⊆ 𝓞 F ⊆ 𝓞 K` writes `e(P / ℤ)` as `e(𝔮 / ℤ) * e(P / 𝓞 F)`, and the
two absolute indices are the cardinalities of `P.inertia G` and of `P.inertia H`, which is
`P.inertia G ⊓ H`. Quantifying over the primes above a rational prime `p` turns this into a test
for ramification of `p` in `F`, and when the Galois group is commutative all those primes share an
inertia subgroup, so a single prime upstairs suffices.

Generation is then Minkowski's theorem. If `H` contains every inertia subgroup, the dictionary
makes its fixed field `F` unramified over `ℚ` at every finite prime, and Minkowski's bound on the
discriminant (`NumberField.exists_not_isUnramifiedIn`) leaves `F = ℚ`, that is `H = ⊤`.

This is the missing input flagged as a TODO of `Mathlib/RingTheory/Polynomial/Morse.lean`, whose
`Polynomial.Splits.surjective_toPermHom_of_iSup_inertia_eq_top` takes generation by inertia
subgroups as a hypothesis.

The second half of the file draws a consequence for central elements. Let `H` be a commutative
subgroup of `G` such that `K` is unramified at all finite places over the fixed field `F` of `H`.
Then every inertia subgroup meets `H` trivially, so the transfer `G →* H` is trivial on the inertia
subgroups, and hence on all of `G`. On a central element the transfer is the power by `H.index`, so
central elements are killed by `H.index = [F : ℚ]`. If `G` is abelian, this says that the exponent
of `G` divides `[F : ℚ]`, which is what genus theory needs. Taking `F` quadratic is the classical
first step towards the genus field being multiquadratic; the passage from exponent `2` to a
compositum of quadratic fields is Kummer theory over `ℚ` and is not formalised here.

## Main results

* `NumberField.ramificationIdx_under_eq_one_iff_inertia_le`: unramifiedness of the intermediate
  prime below `P` is containment of the inertia subgroup of `P`.
* `NumberField.notMem_ramifiedPrimes_iff_forall_inertia_le`: the same dictionary for a rational
  prime, quantified over the primes of `𝓞 K` above it.
* `NumberField.notMem_ramifiedPrimes_iff_inertia_le`: for a commutative Galois group, one prime
  upstairs suffices.
* `NumberField.eq_top_of_forall_inertia_le`: a subgroup of `G` containing every inertia subgroup
  is `⊤`.
* `NumberField.iSup_inertia_eq_top`: the packaged generation statement.
* `NumberField.disjoint_inertia_of_ramificationIdx_eq_one`: if `P` is unramified over the fixed
  field of `H`, then the inertia subgroup at `P` meets `H` trivially.
* `NumberField.pow_index_eq_one_of_mem_center`: if `H` is commutative and `K` is unramified over
  the fixed field of `H`, then central elements of `G` are killed by `H.index`.
* `NumberField.pow_index_eq_one_of_isUnramifiedIn`: if `G` is abelian and `K` is unramified over
  the fixed field `F` of `H` at every prime of `𝓞 F`, then the exponent of `G` divides `H.index`,
  which is `Module.finrank ℚ F` by `IsGaloisGroup.index_eq_finrank` (in
  `TauCeti/FieldTheory/Galois/IsGaloisGroup.lean`).
* `NumberField.aut_exponent_dvd_finrank_of_isUnramifiedIn`: the resulting degree bound for the
  automorphism group of an abelian number-field extension and an arbitrary intermediate field.
* `NumberField.ramifiedPrimes_iSup`: a compositum of intermediate fields of a number field
  ramifies exactly at the primes ramifying in one of them.
* `TauCeti.NumberField.exists_mem_inertia_apply_eq_neg`: if a prime `p` ramifies in the quadratic
  field generated by a square root `x` of a rational number, then every prime above `p` has an
  inertia element negating `x`.
* `TauCeti.NumberField.apply_eq_self_of_mem_inertia_of_isIntegral`: an inertia element above `2`
  that fixes `x²` fixes `x`, if `(1 - x²) / 4` is integral.

## References

Generation of a Galois group by inertia subgroups is Section 4.4 of [J. P. Serre, *Topics in
Galois Theory*][serre-galois]; the genus-theoretic consequence is the standard proof that the
genus field is multiquadratic, as in D. A. Cox, *Primes of the Form x² + ny²*, §6.A, and
F. Lemmermeyer, *Reciprocity Laws: from Euler to Eisenstein*, §2.2.
-/

public section

open scoped NumberField

namespace NumberField

/-- **A number field unramified at every finite prime is `ℚ`.** If every nonzero prime of `𝓞 F`
is unramified over `ℤ`, then `Module.finrank ℚ F = 1`. This is Minkowski's bound on the
discriminant, in the form `NumberField.exists_not_isUnramifiedIn`. -/
theorem finrank_eq_one_of_forall_ramificationIdx_eq_one {F : Type*} [Field F] [NumberField F]
    (h : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1) :
    Module.finrank ℚ F = 1 := by
  by_contra hne
  obtain ⟨p, hp, hnu⟩ := NumberField.exists_not_isUnramifiedIn (K := F) (𝒪 := 𝓞 F) hne
  refine hnu (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr fun q _ hqp => ?_)
  have : q.LiesOver (Ideal.span {(p : ℤ)}) := hqp
  refine h q inferInstance (Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) ?_ q)
  simpa using hp.ne_zero

section Intermediate

variable {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]
  {F : Type*} [Field F] [NumberField F] [Algebra F K]

omit [NumberField F] in
/-- **Unramifiedness in an intermediate field is containment of inertia.** Let `H` be a subgroup
of `G` with fixed field `F`, and let `P` be a prime of `𝓞 K`. The prime of `𝓞 F` below `P` is
unramified over `ℤ` exactly when the inertia subgroup of `P` is contained in `H`.

Both directions come from one computation: multiplicativity of ramification in the tower
`ℤ ⊆ 𝓞 F ⊆ 𝓞 K` writes `e(P / ℤ)` as `e(𝔮 / ℤ) * e(P / 𝓞 F)`, while
`Ideal.card_inertia_eq_ramificationIdx` reads the two absolute indices as the cardinalities of
`P.inertia G` and of `P.inertia H = P.inertia G ⊓ H`. So `e(𝔮 / ℤ) = 1` says exactly that the
intersection is everything.

`NumberField.disjoint_inertia_of_ramificationIdx_eq_one` is the complementary statement, about
`P` being unramified over `𝓞 F` rather than `𝔮` over `ℤ`. -/
theorem ramificationIdx_under_eq_one_iff_inertia_le (H : Subgroup G) [IsGaloisGroup H F K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) :
    (P.under (𝓞 F)).ramificationIdx ℤ = 1 ↔ P.inertia G ≤ H := by
  have : Finite G := IsGaloisGroup.finite G ℚ K
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have : P.IsPrime := hP
  have : IsGaloisGroup H (𝓞 F) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 K) F K
  have htower : P.ramificationIdx ℤ
      = (P.under (𝓞 F)).ramificationIdx ℤ * P.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 F)) P
  have hinf : Nat.card ((P.inertia G ⊓ H : Subgroup G)) = P.ramificationIdx (𝓞 F) := by
    rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 F) H P,
      ← AddSubgroup.inertia_map_subtype (I := P.toAddSubgroup) H]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv).symm
  rw [← Ideal.card_inertia_eq_ramificationIdx ℤ G P] at htower
  constructor
  · intro hq
    rw [hq, one_mul, ← hinf] at htower
    have hle : (P.inertia G ⊓ H : Subgroup G) ≤ P.inertia G := inf_le_left
    have htop : (P.inertia G ⊓ H).subgroupOf (P.inertia G) = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]; exact htower.symm)
    exact le_trans (Subgroup.subgroupOf_eq_top.mp htop) inf_le_right
  · intro hle
    rw [inf_of_le_left hle] at hinf
    rw [← hinf] at htower
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.inertia G))
      (by rw [one_mul]; exact htower.symm)

/-- **Ramification of a rational prime in an intermediate field, read off the inertia subgroups.**
Let `H` be a subgroup of `G` with fixed field `F`. A rational prime `p` is unramified in `F`
exactly when the inertia subgroup of every prime of `𝓞 K` above `p` is contained in `H`.

Every prime of `𝓞 F` above `p` is the prime below some prime of `𝓞 K` above `p`, so this is
`NumberField.ramificationIdx_under_eq_one_iff_inertia_le` quantified over the primes upstairs. -/
theorem notMem_ramifiedPrimes_iff_forall_inertia_le (H : Subgroup G) [IsGaloisGroup H F K]
    {p : ℕ} (hp : p.Prime) :
    p ∉ ramifiedPrimes F ↔ ∀ P : Ideal (𝓞 K), P.IsPrime →
      P.LiesOver (Ideal.span {(p : ℤ)}) → P.inertia G ≤ H := by
  have hmem : p ∉ ramifiedPrimes F ↔ Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    simp only [mem_ramifiedPrimes_iff, not_and, not_not]
    exact ⟨fun h => h hp, fun h _ => h⟩
  rw [hmem, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h P hP hPp
    have : P.IsPrime := hP
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
    rw [← ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P hP]
    exact h (P.under (𝓞 F)) inferInstance
  · intro hle r hr hrp
    have : r.IsPrime := hr
    have : r.LiesOver (Ideal.span {(p : ℤ)}) := hrp
    obtain ⟨P', hP'p, hP'r⟩ := (inferInstance : Nonempty (Ideal.primesOver r (𝓞 K))).some
    have : P'.IsPrime := hP'p
    have : P'.LiesOver r := hP'r
    have hP'p2 : P'.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans P' r _
    have := (ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P' hP'p).mpr
      (hle P' hP'p hP'p2)
    rwa [← Ideal.over_def (A := 𝓞 F) P' r] at this

/-- **Ramification of a rational prime in an intermediate field, tested at one prime upstairs.**
Let `H` be a subgroup of the abelian Galois group `G` with fixed field `F`, and let `P` be a prime
of `𝓞 K` above the rational prime `p`. Then `p` is unramified in `F` exactly when the inertia
subgroup of `P` is contained in `H`.

Only one prime `P` above `p` has to be inspected: a commutative Galois group acts transitively on
the primes above `p` and translation conjugates inertia subgroups, so they all share one inertia
subgroup (`Ideal.inertia_eq_of_liesOver`). -/
theorem notMem_ramifiedPrimes_iff_inertia_le [IsMulCommutative G] (H : Subgroup G)
    [IsGaloisGroup H F K] {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hPp : P.LiesOver (Ideal.span {(p : ℤ)})) :
    p ∉ ramifiedPrimes F ↔ P.inertia G ≤ H := by
  have : Finite G := IsGaloisGroup.finite G ℚ K
  have : P.IsPrime := hP
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  rw [notMem_ramifiedPrimes_iff_forall_inertia_le (K := K) (F := F) H hp]
  refine ⟨fun h => h P hP hPp, fun h P' hP' hP'p => ?_⟩
  have : P'.IsPrime := hP'
  have : P'.LiesOver (Ideal.span {(p : ℤ)}) := hP'p
  exact (Ideal.inertia_eq_of_liesOver (Ideal.span {(p : ℤ)}) P' P G).trans_le h

end Intermediate

section Generation

variable {K : Type*} [Field K] [NumberField K] (G : Type*) [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]

variable {G} in
/-- **A subgroup containing every inertia subgroup is everything.** Let `K` be a number field
Galois over `ℚ` with Galois group `G`. If a subgroup `H` of `G` contains the inertia subgroup of
every maximal ideal of `𝓞 K`, then `H = ⊤`.

The fixed field `F` of `H` inherits no ramification: for a prime `P` of `𝓞 K` the inertia
subgroups of `P` in `H` and in `G` coincide, so the ramification indices `e(P / ℤ)` and
`e(P / 𝓞 F)` agree and the intermediate index `e(𝔮 / ℤ)` is `1`. By Minkowski's theorem a number
field unramified over `ℚ` is `ℚ`, so `F = ℚ`. -/
theorem eq_top_of_forall_inertia_le {H : Subgroup G}
    (h : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.inertia G ≤ H) : H = ⊤ := by
  classical
  have : Finite G := IsGaloisGroup.finite G ℚ K
  set F : IntermediateField ℚ K := FixedPoints.intermediateField H
  let _ : NumberField F := NumberField.of_intermediateField F
  -- Every nonzero prime of `𝓞 F` is unramified over `ℤ`.
  have hq : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → q.ramificationIdx ℤ = 1 := by
    intro q hqp hq0
    have : q.IsPrime := hqp
    obtain ⟨P, hPp, hPq⟩ := (inferInstance : Nonempty (Ideal.primesOver q (𝓞 K))).some
    have : P.IsPrime := hPp
    have : P.LiesOver q := hPq
    have hPmax : P.IsMaximal := hPp.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hq0 P)
    have hunr := (ramificationIdx_under_eq_one_iff_inertia_le (F := F) H P hPp).mpr (h P hPmax)
    rwa [← Ideal.over_def (A := 𝓞 F) P q] at hunr
  -- Hence `F` is unramified over `ℚ`, so `F = ℚ` by Minkowski's theorem, and `H` has index `1`.
  exact Subgroup.index_eq_one.mp ((IsGaloisGroup.index_eq_finrank H ℚ F K).trans
    (finrank_eq_one_of_forall_ramificationIdx_eq_one hq))

/-- **The inertia subgroups generate the Galois group.** For a number field `K` Galois over `ℚ`
with Galois group `G`, the supremum of the inertia subgroups of the maximal ideals of `𝓞 K`
is `⊤`. -/
@[simp] theorem iSup_inertia_eq_top : ⨆ P : MaximalSpectrum (𝓞 K), P.asIdeal.inertia G = ⊤ :=
  eq_top_of_forall_inertia_le fun P hP =>
    le_iSup (fun Q : MaximalSpectrum (𝓞 K) => Q.asIdeal.inertia G) ⟨P, hP⟩

end Generation

section Unramified

variable {K : Type*} [Field K] [NumberField K] {G : Type*} [Group G]
  [MulSemiringAction G K] [IsGaloisGroup G ℚ K]
  {F : Type*} [Field F] [Algebra F K]

omit [IsGaloisGroup G ℚ K] in
/-- **The inertia subgroup at an unramified prime meets `H` trivially.** Let `H` be a subgroup of
`G` whose fixed field is `F`. If `P` is unramified over `𝓞 F`, then the inertia subgroup of `P`
is disjoint from `H`, since its intersection with `H` is the inertia subgroup of `P` over `𝓞 F`,
of order `e(P / 𝓞 F) = 1`. -/
theorem disjoint_inertia_of_ramificationIdx_eq_one (H : Subgroup G) [IsGaloisGroup H F K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hunr : P.ramificationIdx (𝓞 F) = 1) :
    Disjoint (P.inertia G) H := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have : P.IsPrime := hP
  have : IsGaloisGroup H (𝓞 F) (𝓞 K) := IsGaloisGroup.of_isFractionRing H (𝓞 F) (𝓞 K) F K
  rw [← Subgroup.subgroupOf_eq_bot]
  refine Subgroup.eq_bot_of_card_eq _ ?_
  rw [AddSubgroup.subgroupOf_inertia, Ideal.card_inertia_eq_ramificationIdx (𝓞 F) H P]
  exact hunr

omit [IsGaloisGroup G ℚ K] in
/-- **The index of `H` kills inertia at a prime unramified over the fixed field.** If `H` is a
normal subgroup of `G` with fixed field `F` and `P` is unramified over `𝓞 F`, then every element
of the inertia subgroup at `P` is killed by `H.index`: its `H.index`-th power lies in `H`, and it
lies in the inertia subgroup, which meets `H` trivially. If the index is infinite,
`H.index = 0` and the equality is immediate; no finiteness assumption on `G` is needed. -/
theorem pow_index_eq_one_of_ramificationIdx_eq_one {H : Subgroup G} [H.Normal]
    [IsGaloisGroup H F K] {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hunr : P.ramificationIdx (𝓞 F) = 1) {g : G} (hg : g ∈ P.inertia G) : g ^ H.index = 1 := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  by_cases hi : H.index = 0
  · simp [hi]
  have : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have : Finite H := IsGaloisGroup.finite H F K
  have : H.FiniteIndex := ⟨hi⟩
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex H).2
    ⟨inferInstance, inferInstance⟩
  exact Subgroup.disjoint_def.mp (disjoint_inertia_of_ramificationIdx_eq_one H P hP hunr)
    (pow_mem hg _) (H.pow_index_mem g)

open scoped IsMulCommutative Pointwise in
/-- **Central elements are killed by the degree over `ℚ` of the fixed field of a commutative
subgroup, if `K` is unramified over that field.** Let `K` be a number field, Galois over `ℚ` with
Galois group `G`, and let `H` be a commutative subgroup whose fixed field `F` has every prime
unramified in `𝓞 K`. Then `g ^ H.index = 1` for every element `g` of the center of `G`, and
`H.index` is `Module.finrank ℚ F` by `IsGaloisGroup.index_eq_finrank`.

The proof is by the transfer `G →* H`. The inertia subgroups meet `H` trivially
(`NumberField.disjoint_inertia_of_ramificationIdx_eq_one`), so the transfer is trivial on each of
them, and they generate `G` (`NumberField.eq_top_of_forall_inertia_le`). At a central element the
transfer is the power by `H.index`. -/
theorem pow_index_eq_one_of_mem_center (H : Subgroup G) [IsMulCommutative H]
    [IsGaloisGroup H F K]
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → Algebra.IsUnramifiedIn (𝓞 K) q) {g : G}
    (hg : g ∈ Subgroup.center G) : g ^ H.index = 1 := by
  have : CharZero F := RingHom.charZero (algebraMap F K)
  have : NumberField F := NumberField.of_tower ℚ K F
  have : Finite G := IsGaloisGroup.finite G ℚ K
  have hinf (P : Ideal (𝓞 K)) (hP : P.IsPrime) : Disjoint (P.inertia G) H :=
    disjoint_inertia_of_ramificationIdx_eq_one (F := F) H P hP
      ((hunr (P.under (𝓞 F)) inferInstance).ramificationIdx_eq_one inferInstance)
  have h : (MonoidHom.transfer (MonoidHom.id H)).ker = ⊤ :=
    eq_top_of_forall_inertia_le fun P hP x hx ↦ by
      have key (k : ℕ) (g₀ : G) (hk : g₀⁻¹ * x ^ k * g₀ ∈ H) : g₀⁻¹ * x ^ k * g₀ = x ^ k := by
        have h1 : g₀⁻¹ * x ^ k * g₀ = 1 :=
          Subgroup.disjoint_def.mp (hinf (g₀⁻¹ • P) (Ideal.IsPrime.smul (H := hP.isPrime) g₀⁻¹))
            (Ideal.mem_inertia_pointwise_smul_iff.mpr
              (by simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
                using pow_mem hx k)) hk
        rw [h1]
        exact (conj_eq_one_iff (a := g₀⁻¹)).mp (by rwa [inv_inv]) |>.symm
      rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ x key]
      exact Subtype.ext (Subgroup.disjoint_def.mp (hinf P hP.isPrime) (pow_mem hx _)
        (MonoidHom.transfer_eq_pow_aux x key))
  have hg' := h ▸ Subgroup.mem_top g
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ g fun k g₀ _ ↦ by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp (pow_mem hg k) g₀, inv_mul_cancel_left]] at hg'
  exact congrArg Subtype.val hg'

/-- **An abelian extension of `ℚ` unramified over a subfield has exponent dividing its degree.**
Let `K` be a number field, Galois over `ℚ` with abelian Galois group `G`, and let `H` be a
subgroup whose fixed field `F` has every prime unramified in `𝓞 K`. Then `g ^ H.index = 1` for
every `g : G`, and `H.index` is `Module.finrank ℚ F` by `IsGaloisGroup.index_eq_finrank`.

For `F` quadratic this says that an abelian extension of `ℚ` unramified over a quadratic subfield
has exponent dividing `2`; by Kummer theory over `ℚ` — not formalised here — such an extension is
a compositum of quadratic fields. -/
theorem pow_index_eq_one_of_isUnramifiedIn [IsMulCommutative G] (H : Subgroup G)
    [IsGaloisGroup H F K]
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → Algebra.IsUnramifiedIn (𝓞 K) q) (g : G) :
    g ^ H.index = 1 :=
  pow_index_eq_one_of_mem_center H hunr (Subgroup.mem_center_iff.mpr fun h ↦ mul_comm' h g)

end Unramified

end NumberField

namespace NumberField

open scoped IsMulCommutative NumberField

variable {M : Type*} [Field M] [NumberField M] [IsAbelianGalois ℚ M]

/-- **An abelian extension unramified over a subfield has exponent dividing its degree.**
Let `M / ℚ` be an abelian number-field extension and let `F ⊆ M`. If every finite prime of `F`
is unramified in `M`, then `Monoid.exponent Gal(M/ℚ) ∣ [F : ℚ]`. -/
theorem aut_exponent_dvd_finrank_of_isUnramifiedIn (F : IntermediateField ℚ M)
    (hunr : ∀ q : Ideal (𝓞 F), q.IsPrime → q ≠ ⊥ → Algebra.IsUnramifiedIn (𝓞 M) q) :
    Monoid.exponent (M ≃ₐ[ℚ] M) ∣ Module.finrank ℚ F := by
  let _ : NumberField F := NumberField.of_intermediateField F
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro σ
  let H : Subgroup (M ≃ₐ[ℚ] M) := fixingSubgroup (M ≃ₐ[ℚ] M) (F : Set M)
  have hpow := NumberField.pow_index_eq_one_of_isUnramifiedIn H (fun q hq => by
    by_cases hq0 : q = ⊥
    · subst q
      exact Algebra.isUnramifiedIn_bot (R := 𝓞 F) (S := 𝓞 M)
    · exact hunr q hq hq0) σ
  rw [IsGaloisGroup.index_eq_finrank H ℚ F M] at hpow
  exact hpow

end NumberField

namespace NumberField

private theorem ramifiedPrimes_iSup_of_isGalois
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Sort*} (E : ι → IntermediateField ℚ K) :
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) = ⋃ i, ramifiedPrimes (E i) := by
  ext p
  rw [Set.mem_iUnion, ← not_iff_not, not_exists]
  by_cases hp : p.Prime
  · have key (F : IntermediateField ℚ K) : p ∉ ramifiedPrimes F ↔
        ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
          F ≤ IntermediateField.fixedField (P.inertia Gal(K/ℚ)) := by
      rw [notMem_ramifiedPrimes_iff_forall_inertia_le (K := K) (F := F)
        (fixingSubgroup Gal(K/ℚ) (F : Set K)) hp]
      exact forall₃_congr fun P _ _ ↦
        (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).symm
    simp only [key, iSup_le_iff]
    exact ⟨fun h i P hP hPp => h P hP hPp i, fun h P hP hPp i => h i P hP hPp⟩
  · simp [mem_ramifiedPrimes_iff, hp]

/-- **The ramified primes of a compositum.** Let `K` be a number field and let `E i` be
intermediate fields of `K`. A rational prime ramifies in the compositum `⨆ i, E i` exactly when
it ramifies in one of the `E i`. -/
@[simp] theorem ramifiedPrimes_iSup {K : Type*} [Field K] [NumberField K]
    {ι : Sort*} (E : ι → IntermediateField ℚ K) :
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) = ⋃ i, ramifiedPrimes (E i) := by
  classical
  let A := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] A := IsAlgClosed.lift
  let N : IntermediateField ℚ A := IntermediateField.normalClosure ℚ K A
  let _ : NumberField N := NumberField.of_module_finite ℚ N
  let g : K →ₐ[ℚ] N := f.codRestrict N.toSubalgebra fun x =>
    f.fieldRange_le_normalClosure ⟨x, rfl⟩
  have hmap : (⨆ i, E i).map g = (⨆ i, (E i).map g : IntermediateField ℚ N) :=
    IntermediateField.map_iSup g E
  calc
    ramifiedPrimes (⨆ i, E i : IntermediateField ℚ K) =
        ramifiedPrimes ((⨆ i, E i).map g) :=
      ((⨆ i, E i).equivMap g).ramifiedPrimes_eq
    _ = ramifiedPrimes (⨆ i, (E i).map g : IntermediateField ℚ N) :=
      congrArg (fun F : IntermediateField ℚ N => ramifiedPrimes F) hmap
    _ = ⋃ i, ramifiedPrimes ((E i).map g) := ramifiedPrimes_iSup_of_isGalois _
    _ = ⋃ i, ramifiedPrimes (E i) := by
      congr 1
      funext i
      exact ((E i).equivMap g).ramifiedPrimes_eq.symm

end NumberField

namespace TauCeti.NumberField

open _root_.NumberField

/-- **Inertia negates a square root generating a ramified quadratic field.** Let `K / ℚ` be
Galois, let `x ∈ K` square to a rational number, and let `p` be a prime ramifying in `ℚ(x)`. Then
the inertia group of every prime `Q` of `𝓞 K` above `p` contains an automorphism `τ` with
`τ x = -x`. -/
theorem exists_mem_inertia_apply_eq_neg {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {x : K} {c : ℚ} (hx : x ^ 2 = algebraMap ℚ K c) {p : ℕ}
    (hp : p ∈ ramifiedPrimes (IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K))
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ τ ∈ Q.inertia (K ≃ₐ[ℚ] K), τ x = -x := by
  -- Some prime `P` above `p` has an inertia element `σ` moving `x`. The prime `Q` is a Galois
  -- translate `g • P`, its inertia group contains `g σ g⁻¹`, and conjugation preserves the sign by
  -- which an automorphism acts on `x`, since every automorphism sends `x` to `± x`.
  have hpp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp
  let _ : NumberField (IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K) :=
    NumberField.of_intermediateField _
  obtain ⟨P, hP, hPp, hPx⟩ : ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ¬ P.inertia (K ≃ₐ[ℚ] K) ≤ fixingSubgroup (K ≃ₐ[ℚ] K)
        ((IntermediateField.adjoin ℚ {x} : IntermediateField ℚ K) : Set K) := by
    by_contra hcon
    push Not at hcon
    exact (NumberField.notMem_ramifiedPrimes_iff_forall_inertia_le (K := K)
      (F := IntermediateField.adjoin ℚ {x}) _ hpp).mpr hcon hp
  obtain ⟨σ, hσI, hσx⟩ := not_le_iff_exists_mem_notMem.mp hPx
  rw [TauCeti.IntermediateField.fixingSubgroup_coe_adjoin_simple, MulAction.mem_stabilizer_iff,
    AlgEquiv.smul_def] at hσx
  have hσneg : σ x = -x :=
    (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq σ hx).resolve_left hσx
  have : P.IsPrime := hP
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPp
  obtain ⟨g, rfl⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P Q (K ≃ₐ[ℚ] K)
  refine ⟨g * σ * g⁻¹, ?_, ?_⟩
  · rw [Ideal.mem_inertia_pointwise_smul_iff]
    simpa [mul_assoc] using hσI
  · have hy : σ (g⁻¹ x) = -g⁻¹ x := by
      rcases AlgEquiv.apply_eq_or_eq_neg_of_sq_eq g⁻¹ hx with h | h <;>
        rw [h] <;> simp [hσneg]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hy, map_neg, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]

/-- **An inertia element above `2` that fixes `x²` fixes `x` when `x² ≡ 1` modulo `4`.** Let `Q` be
a prime of `𝓞 K` above `2`, and let `x ∈ K` be such that `(1 - x²) / 4` is an algebraic integer.
Then every element of the inertia group of `Q` in `Gal(K/ℚ)` that fixes `x²` fixes `x`. -/
theorem apply_eq_self_of_mem_inertia_of_isIntegral {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ ((1 - x ^ 2) / 4)) (Q : Ideal (𝓞 K)) [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {τ : K ≃ₐ[ℚ] K} (hτ : τ ∈ Q.inertia (K ≃ₐ[ℚ] K)) (hτx : τ (x ^ 2) = x ^ 2) : τ x = x := by
  -- `τ x = ± x`; we rule out `τ x = -x`.
  rw [map_pow] at hτx
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hτx).resolve_right fun hneg ↦ ?_
  let c : 𝓞 K := ⟨(1 - x ^ 2) / 4, hx⟩
  have hc : algebraMap (𝓞 K) K c = (1 - x ^ 2) / 4 := RingOfIntegers.map_mk _ _
  -- The half-generator `w = (1 + x) / 2` is a root of `X² - X + c`, and `τ • w - w = -x`.
  have hint : IsIntegral ℤ ((1 + x) / 2) := by
    have : IsIntegral (𝓞 K) ((1 + x) / 2) := by
      refine ⟨.X ^ 2 - .X + .C c, by monicity!, ?_⟩
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, hc]
      ring
    exact isIntegral_trans _ this
  let w : 𝓞 K := ⟨(1 + x) / 2, hint⟩
  have hw : algebraMap (𝓞 K) K w = (1 + x) / 2 := RingOfIntegers.map_mk _ _
  have hwsq : (τ • w - w) ^ 2 = 1 - 2 * (2 * c) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    simp only [map_pow, map_sub, map_mul, map_one, map_ofNat, algebraMap_smul_eq_apply, hw, hc,
      map_div₀, map_add, hneg]
    ring
  -- `τ` acts trivially modulo `Q`, so `1 - 4c = (τ • w - w) ^ 2` lies in `Q`, and so does `1`.
  have h2 : (2 : 𝓞 K) ∈ Q := by
    simpa using (Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (2 : ℤ)) Q 2).mpr dvd_rfl
  have hmem := Q.pow_mem_of_mem (Ideal.mem_inertia.mp hτ w) 2 two_pos
  rw [hwsq, Q.sub_mem_iff_left (Q.mul_mem_right _ h2)] at hmem
  have h1 := (Ideal.algebraMap_mem_iff_dvd_of_liesOver (a := (2 : ℤ)) Q 1).mp (by simpa using hmem)
  omega

end TauCeti.NumberField
