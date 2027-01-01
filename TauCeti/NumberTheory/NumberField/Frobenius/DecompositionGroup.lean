/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.RingTheory.Ideal.RamificationGroup
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# The Frobenius, the inertia subgroup, and the decomposition group

Let `L / K` be a finite Galois extension of number fields with Galois group `G = Gal(L/K)`, and
let `Q` be a nonzero prime of `𝓞 L` lying over `𝔭 = Q ∩ 𝓞 K`. Mathlib's `IsArithFrobAt`
expresses that an element `σ ∈ G` satisfies `σ x ≡ x ^ #(𝓞 K ⧸ 𝔭) (mod Q)`. Tau Ceti's
`NumberField.exists_isArithFrobAt` supplies such an element, and
`NumberField.isArithFrobAt_eq_of_isUnramifiedAt` proves it unique when `L / K` is unramified at
`Q`. This file identifies what that element is. In general, a Frobenius at `Q` together with the
inertia subgroup of `Q` generates the decomposition group of `Q`; at an unramified prime the
inertia subgroup is trivial, and the Frobenius alone generates the decomposition group, mapping
to the Frobenius automorphism of the residue extension.

The link is Mathlib's `Ideal.Quotient.stabilizerHom`, the action of the decomposition group
`MulAction.stabilizer G Q` on the residue extension `(𝓞 L ⧸ Q) / (𝓞 K ⧸ 𝔭)`. Its kernel is the
inertia subgroup, which is trivial exactly when `Q` is unramified, because the cardinality of the
inertia subgroup is the ramification index (`Ideal.card_inertia_eq_ramificationIdx`). So at an
unramified prime the decomposition group embeds in the residue Galois group, and a Frobenius
element is precisely a preimage of the residue Frobenius `x ↦ x ^ #(𝓞 K ⧸ 𝔭)`. Counting through
that embedding turns the classical facts about finite fields into facts about `G`:

* the order of a Frobenius element is the inertia degree `f(Q/𝔭)`;
* the decomposition group has cardinality `f(Q/𝔭)` as well, so the embedding is an isomorphism;
* consequently the decomposition group is `⟨σ⟩`, and it is cyclic.

The last section transports these statements along the action of `G` on the primes above `𝔭`.
Unramifiedness is invariant under that action, and the Frobenius at `τ • Q` is the conjugate
`τ σ τ⁻¹`: Mathlib's `IsArithFrobAt.conj` gives one inclusion and uniqueness at the unramified
prime `τ • Q` gives the other.

## Main results

* `Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt`: the order of arithmetic Frobenius
  in the quotient by normal inertia is the residue degree.

* `Ideal.isUnramifiedAt_iff_inertia_eq_bot`: unramifiedness at `Q` is triviality of the
  inertia subgroup of `Q` in `Gal(L/K)`.
* `Ideal.inertia_eq_bot_of_forall_isUnramifiedAt`: inertia is trivial at a prime of an algebraic
  extension, not necessarily Galois, whose contractions to the finite subextensions are unramified.
* `Ideal.inertia_eq_bot_of_isUnramifiedAt`: the inertia subgroup at an unramified prime is trivial,
  also when `L/K` is not Galois.
* `Ideal.inertia_eq_top_iff_ramificationIdx_eq_finrank`: full inertia is equivalent to the
  ramification index equalling the extension degree.
* `Ideal.inertia_eq_bot_of_isUnramifiedIn`: the same triviality at every prime above an ideal of
  a smaller base ring, such as a rational prime, that is unramified in `𝓞 L`.
* `Ideal.ramificationGroup_zero_eq_bot_iff_isUnramifiedAt` and
  `Ideal.ramificationGroup_eq_bot_of_isUnramifiedAt`: equivalently, the ramification group `G_0`
  of `Q` is trivial, and then so is every `G_i`.
* `Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic`: a Frobenius element at `Q` acts on
  the residue field `𝓞 L ⧸ Q` as the residue Frobenius.
* `Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt`: a Frobenius element at an unramified `Q`
  has order the inertia degree of `Q` over `𝓞 K`.
* `Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`: a Frobenius element at an unramified `Q`
  generates the decomposition group of `Q`.
* `Ideal.card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt`: the decomposition group of an
  unramified `Q` has order the inertia degree of `Q` over `𝓞 K`.
* `Ideal.stabilizerEquivResidueAut`: the decomposition group of an unramified prime is
  isomorphic to the automorphism group of the residue extension.
* `Ideal.isCyclic_stabilizer_of_isUnramifiedAt`: the decomposition group of an unramified
  prime is cyclic.
* `Ideal.zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt`: at any nonzero prime `Q`, a
  Frobenius element together with the inertia subgroup generates the decomposition group.
* `Ideal.zpowers_mk_eq_top_of_isArithFrobAt`: the coset of a Frobenius element modulo inertia
  generates `D(Q) / I(Q)`.
* `Ideal.stabilizer_le_of_forall_isArithFrobAt_mem`: a subgroup containing every Frobenius
  element at a nonzero prime `Q` contains the decomposition group of `Q`.
* `Ideal.inertiaDeg_dvd_orderOf_of_isArithFrobAt` and
  `Ideal.inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt`: at any prime `Q`, the inertia
  degree divides the order of a Frobenius element, and it is `1` exactly when that element lies in
  the inertia subgroup.
* `Ideal.orbit_stabilizer_eq_orbit_zpowers_of_isArithFrobAt`: on a set where the inertia
  subgroup acts trivially, the orbits of the decomposition group are those of any Frobenius.
* `Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj`: the Frobenius elements at `τ • Q` are
  exactly the conjugates `τ σ τ⁻¹` of the Frobenius elements `σ` at an unramified `Q`.

## Implementation notes

`FiniteField.frobeniusAlgEquivOfAlgebraic` is stated for a `Fintype` base field, so the residue
identification supplies that instance internally through `Fintype.ofFinite`. Residue rings are
made into fields by the local instance `Ideal.Quotient.field`, following Mathlib's own
ramification files.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9.
-/

public section

open Ideal Module

open scoped NumberField Pointwise

namespace Ideal

attribute [local instance] Ideal.Quotient.field

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-! ### Unramifiedness and the inertia subgroup -/

/-- **Unramified means trivial inertia.** For a finite Galois extension `L / K` of number fields,
`L / K` is unramified at a prime `Q` of `𝓞 L` exactly when the inertia subgroup of `Q` in
`Gal(L/K)` is trivial.

This is the group-theoretic reading of `Ideal.card_inertia_eq_ramificationIdx`: the inertia
subgroup has as many elements as the ramification index of `Q` over `𝓞 K`. -/
theorem isUnramifiedAt_iff_inertia_eq_bot (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 K) Q ↔ Q.inertia (L ≃ₐ[K] L) = ⊥ := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := { to_finiteDimensional := Module.Finite.left ℚ K L }
  rw [← Ideal.ramificationIdx_eq_one_iff (R := 𝓞 K) (q := Q),
    ← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) (L ≃ₐ[K] L) Q]
  exact ⟨Subgroup.eq_bot_of_card_eq _, fun h ↦ by rw [h]; simp⟩

omit [NumberField L] [IsGalois K L] in
/-- **Trivial inertia from the finite subextensions.** Let `L/K` be an algebraic extension of a
number field, possibly of infinite degree and not necessarily Galois. If the contractions of a prime
`Q` of `L` to all finite subextensions are unramified over `K`, then the inertia group of `Q` in
`Gal(L/K)` is trivial. -/
theorem inertia_eq_bot_of_forall_isUnramifiedAt [NumberField K] [Algebra.IsAlgebraic K L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (h : ∀ (E : IntermediateField K L) [FiniteDimensional K E],
      Algebra.IsUnramifiedAt (𝓞 K) (Q.under (𝓞 E))) :
    Q.inertia (L ≃ₐ[K] L) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ ↦ AlgEquiv.ext fun x ↦ ?_
  let E := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := .of_module_finite K E
  have : Module.Finite (𝓞 K) (𝓞 E) := .of_restrictScalars_finite ℤ (𝓞 K) (𝓞 E)
  have := h E
  -- On the integers of `E`, the inertial `σ` agrees with the inclusion modulo `Q`, hence
  -- everywhere, by rigidity.
  let f := IsScalarTower.toAlgHom (𝓞 K) (𝓞 E) (𝓞 L)
  have hf : f = (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ).comp f :=
    TauCeti.Algebra.FormallyUnramified.ext_of_isUnramifiedAt_of_forall_sub_mem (Q.under (𝓞 E)) Q
      le_rfl fun y ↦ by simpa using Q.neg_mem (hσ (f y))
  have hfix (y : 𝓞 E) : (σ : L →+* L).comp (algebraMap E L) (algebraMap (𝓞 E) E y) =
      algebraMap E L (algebraMap (𝓞 E) E y) := by
    have h := congrArg (algebraMap (𝓞 L) L) (DFunLike.congr_fun hf y)
    rw [AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
      NumberField.algebraMap_smul_eq_apply, IsScalarTower.coe_toAlgHom',
      ← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 E) E L] at h
    exact h.symm
  exact RingHom.congr_fun (IsFractionRing.ringHom_ext hfix)
    ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩

omit [IsGalois K L] in
/-- **The inertia group at an unramified prime is trivial**, also when the extension `L/K` of number
fields is not Galois. -/
@[simp]
theorem inertia_eq_bot_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] : Q.inertia (L ≃ₐ[K] L) = ⊥ := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  refine Q.inertia_eq_bot_of_forall_isUnramifiedAt fun E _ ↦ ?_
  have : NumberField E := .of_module_finite K E
  exact .of_liesOver (𝓞 K) (Q.under (𝓞 E)) Q

/-- At a prime of a finite Galois extension of number fields, the full Galois group is inertia
exactly when the ramification index equals the extension degree. -/
theorem inertia_eq_top_iff_ramificationIdx_eq_finrank
    (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.inertia (L ≃ₐ[K] L) = ⊤ ↔ Q.ramificationIdx (𝓞 K) = Module.finrank K L := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  rw [Q.inertia_eq_top_iff_ramificationIdx_eq_card (𝓞 K) (L ≃ₐ[K] L),
    IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L]

omit [IsGalois K L] in
/-- **Primes unramified over a smaller base have trivial inertia.** Let `R` be a ring below `𝓞 K`
and `𝔭` an ideal of `R` unramified in `𝓞 L`; for instance `R = ℤ` and `𝔭 = (p)` for a rational
prime `p` unramified in `L`. Then every prime of `𝓞 L` above `𝔭` has trivial inertia subgroup in
`Gal(L/K)`. The extension `L/K` need not be Galois. -/
theorem inertia_eq_bot_of_isUnramifiedIn {R : Type*} [CommRing R] [Algebra R (𝓞 K)]
    [Algebra R (𝓞 L)] [IsScalarTower R (𝓞 K) (𝓞 L)] {𝔭 : Ideal R}
    (h : Algebra.IsUnramifiedIn (𝓞 L) 𝔭) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    Q.inertia (L ≃ₐ[K] L) = ⊥ :=
  have : Algebra.IsUnramifiedAt R Q := h Q ‹_› ‹_›
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := .of_restrictScalars R Q
  inertia_eq_bot_of_isUnramifiedAt Q

/-- **Unramified means trivial `G_0`.** For a finite Galois extension `L / K` of number fields,
the ramification group `G_0` of a prime `Q` of `𝓞 L` is trivial exactly when `L / K` is unramified
at `Q`. -/
theorem ramificationGroup_zero_eq_bot_iff_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.ramificationGroup (L ≃ₐ[K] L) 0 = ⊥ ↔ Algebra.IsUnramifiedAt (𝓞 K) Q := by
  rw [ramificationGroup_zero, isUnramifiedAt_iff_inertia_eq_bot]

omit [IsGalois K L] in
/-- **The ramification filtration of an unramified prime is trivial.** For an extension `L / K` of
number fields, not necessarily Galois, unramified at a prime `Q` of `𝓞 L`, every ramification group
`G_i` of `Q` is trivial. -/
@[simp]
theorem ramificationGroup_eq_bot_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (i : ℕ) : Q.ramificationGroup (L ≃ₐ[K] L) i = ⊥ :=
  eq_bot_mono (ramificationGroup_le_inertia Q i) (inertia_eq_bot_of_isUnramifiedAt Q)

/-! ### The decomposition group at an unramified prime -/

/-- **The decomposition group of an unramified prime embeds in the residue Galois group.**
Mathlib's `Ideal.Quotient.stabilizerHom` has the inertia subgroup as its kernel, and that
subgroup is trivial at an unramified prime. -/
theorem stabilizerHom_injective_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    Function.Injective (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom, eq_bot_iff]
  intro σ hσ
  have hσ' : (σ : L ≃ₐ[K] L) ∈ Q.inertia (L ≃ₐ[K] L) := Ideal.coe_mem_inertia.mpr hσ
  rw [(isUnramifiedAt_iff_inertia_eq_bot Q).mp ‹_›, Subgroup.mem_bot] at hσ'
  exact Subgroup.mem_bot.mpr (Subtype.ext hσ')

end

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section

variable [IsGalois K L]

/-- **The decomposition group of an unramified prime is the residue Galois group.** Mathlib's
`Ideal.Quotient.stabilizerHom` is always surjective for an invariant extension, and at an
unramified prime it is also injective, so it is an isomorphism from the decomposition group of
`Q` onto the automorphism group of the residue extension `(𝓞 L ⧸ Q) / (𝓞 K ⧸ 𝔭)`.

This is the unramified case of Mathlib's `Ideal.Quotient.stabilizerQuotientInertiaEquiv`, where
the inertia subgroup one quotients by is trivial; the point of stating it separately is that the
source is the decomposition group itself, so an element of `Gal(L/K)` can be compared with a
residue automorphism without passing through a quotient. Under it, an arithmetic Frobenius at `Q`
corresponds to the residue Frobenius, by
`Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic`. -/
noncomputable def stabilizerEquivResidueAut (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    MulAction.stabilizer (L ≃ₐ[K] L) Q ≃*
      ((𝓞 L ⧸ Q) ≃ₐ[𝓞 K ⧸ Q.under (𝓞 K)] (𝓞 L ⧸ Q)) :=
  MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L))
    ⟨stabilizerHom_injective_of_isUnramifiedAt Q,
      Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[K] L) (Q.under (𝓞 K)) Q⟩

@[simp]
theorem stabilizerEquivResidueAut_apply (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (σ : MulAction.stabilizer (L ≃ₐ[K] L) Q) :
    stabilizerEquivResidueAut Q σ =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) σ := by
  unfold stabilizerEquivResidueAut
  exact MulEquiv.ofBijective_apply _ _ _

/-- Applying the residue action to the inverse image of a residue automorphism recovers that
automorphism. -/
@[simp]
theorem stabilizerHom_stabilizerEquivResidueAut_symm_apply (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (φ : (𝓞 L ⧸ Q) ≃ₐ[𝓞 K ⧸ Q.under (𝓞 K)] (𝓞 L ⧸ Q)) :
    Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
        ((stabilizerEquivResidueAut Q).symm φ) = φ := by
  rw [← stabilizerEquivResidueAut_apply]
  exact (stabilizerEquivResidueAut Q).apply_symm_apply φ

end

/-- **A Frobenius element induces the residue Frobenius.** The action of an arithmetic Frobenius
`σ` at `Q` on the residue field `𝓞 L ⧸ Q` is the `#(𝓞 K ⧸ 𝔭)`-power map, that is
`FiniteField.frobeniusAlgEquivOfAlgebraic` of the residue extension.

This is the defining congruence `σ x ≡ x ^ #(𝓞 K ⧸ 𝔭) (mod Q)` read as an equality of
automorphisms of `𝓞 L ⧸ Q`; no unramifiedness is needed. -/
theorem stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
    letI := Fintype.ofFinite (𝓞 K ⧸ Q.under (𝓞 K))
    Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  simpa [MulAction.subgroup_smul_def, MulSemiringAction.toAlgHom_apply] using hσ.mk_apply x

/-- **The residue degree is the order of the residue Frobenius.** For an arithmetic Frobenius `σ`
at a prime `Q`, possibly ramified, the automorphism of the residue field `𝓞 L ⧸ Q` induced by `σ`
has order the inertia degree `f(Q / 𝔭)`: it is the residue Frobenius, whose order is the degree
of the residue extension. -/
theorem orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
    orderOf (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      ⟨σ, hσ.mem_stabilizer⟩) = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  have : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  rw [stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q hσ,
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]

/-- If inertia is normal in the ambient Galois group, the image of an arithmetic Frobenius in
that group's quotient by inertia has order the residue degree.

Adapted from the order formula in Axiom Math's `frobeniusQuotientOrder` in
*DedekindZetaZeroFree*. -/
theorem orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [(Q.inertia (L ≃ₐ[K] L)).Normal] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf (QuotientGroup.mk' (Q.inertia (L ≃ₐ[K] L)) σ) = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  let d : MulAction.stabilizer (L ≃ₐ[K] L) Q := ⟨σ, hσ.mem_stabilizer⟩
  let f := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
  calc
    _ = orderOf (f d) := by
      apply orderOf_eq_orderOf_iff.mpr
      intro n
      rw [← map_pow, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        ← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom]
      simpa only [SubgroupClass.coe_pow] using (Ideal.coe_mem_inertia (σ := d ^ n))
    _ = _ := orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ

section

variable [IsGalois K L]

/-- **The order of a Frobenius element is the inertia degree.** For `Q` unramified over `𝓞 K`, an
arithmetic Frobenius `σ` at `Q` has `orderOf σ = f(Q / 𝔭)`.

The decomposition group injects into the residue Galois group, where the image of `σ` is the
residue Frobenius; that automorphism has order the degree of the residue extension, which is the
inertia degree. -/
theorem orderOf_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  have : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have key : orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) =
      Q.inertiaDeg (𝓞 K) := by
    rw [← orderOf_injective _ (stabilizerHom_injective_of_isUnramifiedAt Q),
      orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ]
  exact (Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ :
    MulAction.stabilizer (L ≃ₐ[K] L) Q)).trans key

/-- **The decomposition group of an unramified prime has order the inertia degree.** -/
theorem card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) Q) = Q.inertiaDeg (𝓞 K) := by
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (Q.under (𝓞 K)) Q,
    (isUnramifiedAt_iff_inertia_eq_bot Q).mp ‹_›]
  simp

/-- **A Frobenius element generates the decomposition group.** At an unramified prime `Q` the
cyclic subgroup generated by an arithmetic Frobenius at `Q` is the whole decomposition group,
both having `f(Q / 𝔭)` elements. -/
theorem zpowers_eq_stabilizer_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers σ = MulAction.stabilizer (L ≃ₐ[K] L) Q := by
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) Q :=
    Subgroup.zpowers_le.mpr hσ.mem_stabilizer
  refine le_antisymm hle ?_
  rw [← Subgroup.subgroupOf_eq_top]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers,
    orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ,
    card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q]

/-- **The decomposition group of an unramified prime is cyclic.** A Frobenius element exists at
every nonzero prime of `𝓞 L`, and at an unramified prime it generates the decomposition group. -/
theorem isCyclic_stabilizer_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    [Algebra.IsUnramifiedAt (𝓞 K) Q] : IsCyclic (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  exact (Subgroup.isCyclic_iff_exists_zpowers_eq _).mpr
    ⟨σ, zpowers_eq_stabilizer_of_isArithFrobAt Q hσ⟩

end

/-! ### The decomposition group at a possibly ramified prime -/

/-- **A Frobenius and the inertia subgroup generate the decomposition group.** Inside the
decomposition group of a prime `Q`, the subgroup generated by an arithmetic Frobenius `σ` at `Q`
together with the inertia subgroup is everything. No unramifiedness is needed; at an unramified
prime this recovers `Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`. -/
-- The residue automorphism of any element of `D(Q)` is a power of the residue Frobenius, so the
-- element differs from the corresponding power of `σ` by an element of the kernel of the residue
-- action, which is the inertia subgroup.
theorem zpowers_sup_inertia_eq_top_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) ⊔
      Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) = ⊤ := by
  have hQ : Q ≠ ⊥ := hσ.ne_bot
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQ
  let _ : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  rw [eq_top_iff]
  intro τ _
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q)).2
    (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) τ)
  have hσn : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      (⟨σ, hσ.mem_stabilizer⟩ ^ (n : ℕ)) =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) τ := by
    rw [map_pow, stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q hσ]
    exact hn
  have hker : (⟨σ, hσ.mem_stabilizer⟩ ^ (n : ℕ))⁻¹ * τ ∈
      Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
    rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L),
      MonoidHom.mem_ker, map_mul, map_inv, hσn, inv_mul_cancel]
  have hmem := Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers
    (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) (n : ℕ)) hker
  convert hmem using 1
  group

/-- **The decomposition group is generated by a Frobenius and the inertia subgroup.** For a
prime `Q` and an arithmetic Frobenius `σ` at `Q`, the decomposition group of `Q` in
`Gal(L/K)` is `⟨σ⟩ ⊔ I(Q)`. At an unramified prime the inertia subgroup is trivial and this is
`Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`. -/
theorem zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers σ ⊔ Q.inertia (L ≃ₐ[K] L) = MulAction.stabilizer (L ≃ₐ[K] L) Q := by
  have h := congrArg (Subgroup.map (MulAction.stabilizer (L ≃ₐ[K] L) Q).subtype)
    (zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ)
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← Ideal.Quotient.ker_stabilizerHom (P := Q)
    (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L), Ideal.Quotient.map_ker_stabilizer_subtype,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

/-- **Frobenius modulo inertia generates `D / I`.** At any prime `Q`, the coset of an arithmetic
Frobenius `σ` at `Q` generates the quotient `D(Q) / I(Q)` of the decomposition group by the
inertia subgroup. -/
theorem zpowers_mk_eq_top_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers (QuotientGroup.mk
      (s := Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)) ⟨σ, hσ.mem_stabilizer⟩) = ⊤ := by
  have h := congrArg
    (Subgroup.map (QuotientGroup.mk' (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q))))
    (zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ)
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, QuotientGroup.mk'_apply,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
    QuotientGroup.map_mk'_self, sup_bot_eq] at h
  exact h

/-- **The orbit of a point fixed by inertia under the decomposition group is its orbit under a
Frobenius.** Let `Gal(L/K)` act on a set, and let `x` be a point fixed by the inertia subgroup of
a prime `Q`. Then the orbit of `x` under the decomposition group of `Q` is its orbit under the
cyclic group generated by any arithmetic Frobenius at `Q`. This is how a Frobenius at a possibly
ramified prime of a Galois closure still determines the splitting in an unramified subfield. -/
theorem orbit_stabilizer_eq_orbit_zpowers_of_isArithFrobAt {X : Type*} [MulAction (L ≃ₐ[K] L) X]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) (x : X)
    (hI : ∀ τ ∈ Q.inertia (L ≃ₐ[K] L), τ • x = x) :
    MulAction.orbit (MulAction.stabilizer (L ≃ₐ[K] L) Q) x =
      MulAction.orbit (Subgroup.zpowers σ) x := by
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    have hd : d ∈ (Subgroup.zpowers (⟨σ, hσ.mem_stabilizer⟩ :
        MulAction.stabilizer (L ≃ₐ[K] L) Q) : Set (MulAction.stabilizer (L ≃ₐ[K] L) Q)) *
        (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) :
          Set (MulAction.stabilizer (L ≃ₐ[K] L) Q)) := by
      rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L),
        ← Subgroup.mul_normal, Ideal.Quotient.ker_stabilizerHom,
        zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ]
      exact Subgroup.mem_top d
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hd
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨⟨σ ^ n, Subgroup.zpow_mem_zpowers σ n⟩, ?_⟩
    -- Both subgroups act through `Gal(L/K)`, and the inertia factor `z` fixes `x`.
    simp only [MulAction.subgroup_smul_def, Subgroup.coe_zpow, mul_smul,
      hI _ (Ideal.coe_mem_inertia.mpr hz)]
  · rintro _ ⟨g, rfl⟩
    exact ⟨⟨g, Subgroup.zpowers_le.mpr hσ.mem_stabilizer g.property⟩, rfl⟩

/-- **The residue degree divides the order of a Frobenius.** At any prime `Q`, ramified or not,
the inertia degree `f(Q / 𝔭)` divides the order of an arithmetic Frobenius `σ` at `Q`. At an
unramified prime the two are equal (`Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt`); at a
ramified prime `σ` is only determined up to the inertia subgroup, and its order can be larger. -/
theorem inertiaDeg_dvd_orderOf_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) ∣ orderOf σ := by
  rw [← orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ,
    ← Subgroup.orderOf_mk σ hσ.mem_stabilizer]
  exact orderOf_map_dvd _ _

/-- **Residue degree one means a Frobenius lies in the inertia subgroup.** At any prime `Q`,
ramified or not, the inertia degree `f(Q / 𝔭)` is `1` exactly when an arithmetic Frobenius at `Q`
belongs to the inertia subgroup of `Q`, that is, acts trivially on the residue field. -/
theorem inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) = 1 ↔ σ ∈ Q.inertia (L ≃ₐ[K] L) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  rw [← orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ, orderOf_eq_one_iff,
    ← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom]
  exact Ideal.coe_mem_inertia.symm

section

variable [IsGalois K L]

/-- **A subgroup containing every Frobenius at `Q` contains the decomposition group of `Q`.** For a
nonzero prime `Q` of `𝓞 L`, if a subgroup `H` of `Gal(L/K)` contains every arithmetic Frobenius
element at `Q`, then it contains the decomposition group of `Q`. At an unramified prime the
Frobenius element is unique, so the hypothesis asks only that it lie in `H`. -/
theorem stabilizer_le_of_forall_isArithFrobAt_mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    {H : Subgroup (L ≃ₐ[K] L)} (hH : ∀ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q → σ ∈ H) :
    MulAction.stabilizer (L ≃ₐ[K] L) Q ≤ H := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [← zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hσ]
  refine sup_le (Subgroup.zpowers_le.mpr (hH σ hσ)) fun τ hτ ↦ ?_
  -- `τ = σ⁻¹ (σ τ)` with both `σ` and the Frobenius `σ τ` in `H`
  simpa using H.mul_mem (H.inv_mem (hH σ hσ)) (hH _ (hσ.mul_of_mem_inertia hτ))

end

end

/-! ### Conjugation along the fibre -/

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- **Frobenius elements are conjugated by the automorphism action on primes.** At an unramified
prime `Q` with arithmetic Frobenius `σ`, an element of `Gal(L/K)` is an arithmetic Frobenius at the
translated prime `τ • Q` exactly when it is the conjugate `τ σ τ⁻¹`.
The extension need not be normal. -/
theorem isArithFrobAt_pointwise_smul_iff_eq_conj (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (τ ρ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) ρ (τ • Q) ↔ ρ = τ * σ * τ⁻¹ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) (τ • Q) :=
    (Q.isUnramifiedAt_pointwise_smul_iff τ).mpr ‹_›
  exact ⟨fun hρ ↦ NumberField.isArithFrobAt_eq_of_isUnramifiedAt hρ (hσ.conj τ),
    fun h ↦ h ▸ hσ.conj τ⟩

end

end Ideal
