/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# The unramified primes carrying a prescribed Artin class

Let `L / K` be a finite Galois extension of number fields and let `C` be a conjugacy class in
`Gal(L/K)`. This file defines the set

`frobeniusPrimeSet K L C : Set (HeightOneSpectrum (𝓞 K))`

of height-one primes `𝔭` of `𝓞 K` that are unramified in `L` and whose Artin class is `C`. It is
the set whose density the Chebotarev density theorem computes.

## The dependent membership condition

`artinSymbol` is a *partial* construction: it takes an unramifiedness proof as an argument and has
no value at a ramified prime. So membership cannot be an equation between two total functions;
it is stated as

`∃ hur : (𝔭 is unramified in L), artinSymbol 𝔭.asIdeal hur = C`,

an existential over a proof. Membership is nonetheless unambiguous: it does not depend on which
unramifiedness proof witnesses it, and `mem_frobeniusPrimeSet_iff_artinSymbol_eq` turns the
existential into the plain equation `artinSymbol 𝔭.asIdeal hur = C` for whichever unramifiedness
proof `hur` the caller has in hand.

The alternative — a total `Gal(L/K)`-valued or `ConjClasses`-valued function taking a junk value
at the ramified primes — is worse for this set: the junk value carries no arithmetic content, yet
the ramified primes would sit inside the fibre of whichever class it names, so the fibres would
neither cover the unramified primes exactly nor be pinned down by a Frobenius element there. The
existential is what keeps the fibres free of them.

## Main definitions

* `NumberField.Chebotarev.frobeniusPrimeSet`: the primes of `𝓞 K` unramified in `L` whose Artin
  class is `C`.

## Main results

* `NumberField.Chebotarev.mem_frobeniusPrimeSet_iff_artinSymbol_eq`: proof-independence — with
  any unramifiedness proof in hand, membership is the equation `artinSymbol 𝔭.asIdeal hur = C`.
* `NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_exists_isArithFrobAt`: for an unramified
  `𝔭` and an element `σ`, membership in the fibre of `[σ]` says exactly that `σ` is an arithmetic
  Frobenius at *some* prime of `𝓞 L` above `𝔭`; by
  `NumberField.Chebotarev.exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk`, a conjugate of
  `σ` is one at *every* prime above `𝔭`.
* `NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_iff_eq_of_isArithFrobAt`: in an abelian
  extension, for an unramified `𝔭` with Frobenius `τ` at a prime above it, `𝔭` lies in the fibre
  of `[σ]` exactly when `τ = σ`.
* `NumberField.Chebotarev.frobeniusPrimeSet_map_autCongr`: equivariance — an isomorphism
  `e : L ≃ₐ[K] L'` of extensions of `K` matches the fibre of `C` in `L` with the fibre in `L'` of
  the image of `C` under the induced isomorphism `AlgEquiv.autCongr e` of Galois groups.
* `NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom`: a fibre over `L` lies
  in the fibre over a Galois subextension `M` of the restricted class.
* `NumberField.Chebotarev.map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`: restriction along
  a change of base field carries the Frobenius class of a prime `𝔓` to the power `f` of the
  Frobenius class of the prime below, where `f` is the residue degree of `𝔓` over the smaller base.
* `NumberField.Chebotarev.disjoint_frobeniusPrimeSet`: distinct classes have disjoint fibres.
* `NumberField.Chebotarev.iUnion_frobeniusPrimeSet`: the fibres cover exactly the complement of
  `ramifiedPrimes K L`, so `existsUnique_mem_frobeniusPrimeSet` partitions the unramified primes
  and `finite_compl_iUnion_frobeniusPrimeSet` records that the discarded remainder is finite.

The last two are what let the density arguments discard a finite exceptional set and then work
one class at a time: a lower density bound for each class can be squeezed against a partition of
a cofinite set, which is how the crossing argument produces exact densities.
-/

public section

open Ideal
open scoped NumberField

open IsDedekindDomain (HeightOneSpectrum)

namespace NumberField.Chebotarev

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

variable (K L) in
/-- **The primes of `K` with Artin class `C` in `L`.** A height-one prime `𝔭` of `𝓞 K` belongs to
`frobeniusPrimeSet K L C` when `𝔭` is unramified in `L` — so that `artinSymbol` is applicable —
and its Artin class is `C`.

The unramifiedness proof is packaged existentially rather than assumed, because `artinSymbol`
takes it as an argument and no value is assigned at a ramified prime. See
`mem_frobeniusPrimeSet_iff_artinSymbol_eq` for the form used once such a proof is available. -/
def frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 K) Q, artinSymbol 𝔭.asIdeal hur = C}

/-- Membership in `frobeniusPrimeSet`, unfolded. Downstream files should open the definition
through this lemma rather than through defeq. -/
@[simp]
theorem mem_frobeniusPrimeSet_iff {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} :
    𝔭 ∈ frobeniusPrimeSet K L C ↔
      ∃ hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q, artinSymbol 𝔭.asIdeal hur = C :=
  Iff.rfl

/-- Every prime lies in the unique Frobenius fibre of the trivial extension. -/
theorem mem_frobeniusPrimeSet_self (𝔭 : HeightOneSpectrum (𝓞 K))
    (C : ConjClasses (K ≃ₐ[K] K)) : 𝔭 ∈ frobeniusPrimeSet K K C := by
  rw [mem_frobeniusPrimeSet_iff]
  have : Subsingleton (ConjClasses (K ≃ₐ[K] K)) := Quot.Subsingleton
  refine ⟨?_, Subsingleton.elim _ _⟩
  intro Q _ _
  -- Specify the localization algebra to avoid the ring-of-integers self-algebra diamond.
  exact inferInstanceAs (Algebra.FormallyUnramified (𝓞 K) (Localization Q.primeCompl))

/-- The unique Frobenius fibre of the trivial extension is the whole spectrum:
`frobeniusPrimeSet K K C = Set.univ`. -/
@[simp] theorem _root_.TauCeti.NumberField.Chebotarev.frobeniusPrimeSet_self
    (C : ConjClasses (K ≃ₐ[K] K)) : frobeniusPrimeSet K K C = Set.univ :=
  Set.eq_univ_of_forall fun 𝔭 ↦ mem_frobeniusPrimeSet_self 𝔭 C

/-- **Proof-independence.** Once an unramifiedness proof `hur` is available, membership in
`frobeniusPrimeSet K L C` is the plain equation `artinSymbol 𝔭.asIdeal hur = C`: the existential
in the definition may be instantiated at `hur`, whatever proof it was introduced with.

Membership in `frobeniusPrimeSet K L C` is therefore independent of the unramifiedness proof used
to test it. -/
theorem mem_frobeniusPrimeSet_iff_artinSymbol_eq {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (C : ConjClasses (L ≃ₐ[K] L)) :
    𝔭 ∈ frobeniusPrimeSet K L C ↔ artinSymbol 𝔭.asIdeal hur = C :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hur, h⟩⟩

/-- An unramified prime lies in the fibre of its own Artin class. -/
theorem mem_frobeniusPrimeSet_artinSymbol {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    𝔭 ∈ frobeniusPrimeSet K L (artinSymbol 𝔭.asIdeal hur) :=
  ⟨hur, rfl⟩

/-- A member of `frobeniusPrimeSet K L C` is unramified in `L`. -/
theorem isUnramifiedAt_of_mem_frobeniusPrimeSet {𝔭 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses (L ≃ₐ[K] L)} (h : 𝔭 ∈ frobeniusPrimeSet K L C)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  (mem_frobeniusPrimeSet_iff.mp h).elim fun hur _ ↦ hur Q

/-- No ramified prime carries an Artin class: the fibres avoid `ramifiedPrimes K L`. -/
theorem frobeniusPrimeSet_subset_compl_ramifiedPrimes (C : ConjClasses (L ≃ₐ[K] L)) :
    frobeniusPrimeSet K L C ⊆ (↑(ramifiedPrimes K L))ᶜ := fun 𝔭 h hmem ↦
  (mem_ramifiedPrimes_iff 𝔭).mp (Finset.mem_coe.mp hmem) fun Q _ _ ↦
    isUnramifiedAt_of_mem_frobeniusPrimeSet h Q

/-- **A Frobenius witnesses membership.** If `σ` is an arithmetic Frobenius at a prime `Q` of
`𝓞 L` above an unramified `𝔭`, then `𝔭` lies in the fibre of the class of `σ`. -/
theorem mem_frobeniusPrimeSet_mk_of_isArithFrobAt {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭.asIdeal] {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) :=
  ⟨hur, artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q σ hσ⟩

/-- **Every representative is realized.** If `𝔭` lies in the fibre of the class of `σ`, then `σ`
itself — not merely some conjugate of it — is an arithmetic Frobenius at some prime of `𝓞 L`
above `𝔭`. -/
theorem exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk {𝔭 : HeightOneSpectrum (𝓞 K)}
    {σ : L ≃ₐ[K] L} (h : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.val := by
  obtain ⟨hur, hC⟩ := mem_frobeniusPrimeSet_iff.mp h
  exact exists_isArithFrobAt_of_artinSymbol_eq_mk 𝔭.asIdeal hur hC

/-- **Every prime above is reached by a conjugate.** If `𝔭` lies in the fibre of the class of `σ`,
then at every prime `Q` of `𝓞 L` above `𝔭` some conjugate of `σ` is an arithmetic Frobenius. -/
theorem exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk {𝔭 : HeightOneSpectrum (𝓞 K)}
    {σ : L ≃ₐ[K] L} (h : 𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    ∃ γ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) (γ * σ * γ⁻¹) Q := by
  obtain ⟨⟨Q₁, hQ₁⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h
  have := hQ₁.1
  have := hQ₁.2
  obtain ⟨γ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q₁ Q
    (by rw [← Q₁.over_def 𝔭.asIdeal, ← Q.over_def 𝔭.asIdeal])
  exact ⟨γ, hσ.conj γ⟩

/-- **The fibre of a class, read off from any one representative.** For `𝔭` unramified in `L`,
membership in the fibre of `[σ]` says exactly that `σ` is an arithmetic Frobenius at some prime
of `𝓞 L` above `𝔭`. -/
theorem mem_frobeniusPrimeSet_mk_iff_exists_isArithFrobAt {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (σ : L ≃ₐ[K] L) :
    𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) ↔
      ∃ Q : 𝔭.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.val :=
  ⟨exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk, fun ⟨Q, hσ⟩ ↦
    mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q.val hσ⟩

/-- **Membership in an abelian extension.** If `Gal(L/K)` is commutative and `τ` is an arithmetic
Frobenius at a prime of `𝓞 L` above an unramified `𝔭`, then `𝔭` lies in the fibre of the class of
`σ` exactly when `τ = σ`. -/
theorem mem_frobeniusPrimeSet_mk_iff_eq_of_isArithFrobAt [IsMulCommutative (L ≃ₐ[K] L)]
    {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭.asIdeal] {σ τ : L ≃ₐ[K] L}
    (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    𝔭 ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) ↔ τ = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q hτ⟩
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    ((artinSymbol_eq_mk_of_isArithFrobAt 𝔭.asIdeal hur Q τ hτ).symm.trans h.2))
  rwa [mul_comm' c τ, mul_inv_cancel_right] at hc

section IsoOfExtensions

variable {L' : Type*} [Field L'] [NumberField L'] [Algebra K L'] [IsGalois K L']

/-- **Equivariance under an isomorphism of extensions.** An isomorphism `e : L ≃ₐ[K] L'` carries
the fibre of `C` over `L` onto the fibre over `L'` of the image of `C` under the induced
isomorphism `AlgEquiv.autCongr e` of Galois groups.

So the fibres depend only on the extension `L / K` up to isomorphism, not on the model of `L`
chosen to compute the Artin symbol. -/
theorem frobeniusPrimeSet_map_autCongr (C : ConjClasses (L ≃ₐ[K] L)) (e : L ≃ₐ[K] L') :
    frobeniusPrimeSet K L' (ConjClasses.map (AlgEquiv.autCongr e).toMonoidHom C) =
      frobeniusPrimeSet K L C := by
  -- The two induced maps on conjugacy classes are inverse to one another.
  have hcomp : ∀ D : ConjClasses (L ≃ₐ[K] L),
      ConjClasses.map (AlgEquiv.autCongr e.symm).toMonoidHom
        (ConjClasses.map (AlgEquiv.autCongr e).toMonoidHom D) = D := by
    intro D
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective D
    refine congrArg ConjClasses.mk ?_
    rw [← AlgEquiv.autCongr_symm]
    exact (AlgEquiv.autCongr e).symm_apply_apply σ
  ext 𝔭
  simp only [mem_frobeniusPrimeSet_iff]
  constructor
  · rintro ⟨hur', hC⟩
    have hur := ((NumberField.RingOfIntegers.mapAlgEquiv e).isUnramifiedIn_iff 𝔭.asIdeal).mpr hur'
    exact ⟨hur, by rw [artinSymbol_eq_map_autCongr 𝔭.asIdeal e.symm hur' hur, hC, hcomp]⟩
  · rintro ⟨hur, hC⟩
    have hur' := ((NumberField.RingOfIntegers.mapAlgEquiv e).isUnramifiedIn_iff 𝔭.asIdeal).mp hur
    exact ⟨hur', by rw [artinSymbol_eq_map_autCongr 𝔭.asIdeal e hur hur', hC]⟩

end IsoOfExtensions

section RestrictNormal

variable {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  [IsGalois K M]

/-- **Fibres shrink along restriction to a normal subextension.** For a tower `L / M / K` with
`M / K` Galois, a prime in the fibre of `C` over `L` lies in the fibre over `M` of the restriction
of `C`. Unramifiedness in `M` is part of the conclusion, not a hypothesis.

This is `artinSymbol_map_restrictNormalHom` read on fibres: restriction takes no power. -/
theorem frobeniusPrimeSet_subset_map_restrictNormalHom (C : ConjClasses (L ≃ₐ[K] L)) :
    frobeniusPrimeSet K L C ⊆
      frobeniusPrimeSet K M (ConjClasses.map (AlgEquiv.restrictNormalHom M) C) := by
  rintro 𝔭 ⟨hur, rfl⟩
  exact ⟨_, (artinSymbol_map_restrictNormalHom 𝔭.asIdeal hur).symm⟩

end RestrictNormal

section ChangeOfBase

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [IsGalois F H]

/-- **Frobenius classes along a change of base field.** Let `H / F` and `L / K` be Galois extensions
of number fields with `H ⊆ L` over `F ⊆ K`, and let `𝔓` be a prime of `K` that is unramified in `L`
and lies above a prime of `F` that is unramified in `H`. Restriction `Gal(L/K) → Gal(H/F)` carries
the Frobenius class of `𝔓` to the `f`-th power of the Frobenius class of the prime below, where `f`
is the residue degree of `𝔓` over `F`. -/
theorem map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg {𝔓 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses Gal(L/K)} {D : ConjClasses Gal(H/F)}
    (h𝔓 : 𝔓 ∈ frobeniusPrimeSet K L C) (h𝔭 : 𝔓.under (𝓞 F) ∈ frobeniusPrimeSet F H D) :
    C.map (IntermediateField.restrictRestrictAlgEquivMapHom F H K L) =
      D ^ 𝔓.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective D
  obtain ⟨⟨Q, hQ, hQ𝔓⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔓
  have hQK : Q.under (𝓞 K) = 𝔓.asIdeal := hQ𝔓.over.symm
  have hQF : (Q.under (𝓞 H)).LiesOver (𝔓.under (𝓞 F)).asIdeal := ⟨by
    rw [Ideal.under_under, HeightOneSpectrum.under_asIdeal, ← hQK, Ideal.under_under]⟩
  obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk h𝔭 (Q.under (𝓞 H))
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 (Q.under (𝓞 H))
  have h := restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg (F := F) (H := H) hσ hγ
  rw [hQK] at h
  rw [ConjClasses.map_mk, h, ← ConjClasses.mk_pow]
  exact congrArg (· ^ _) (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨γ, rfl⟩).symm)

end ChangeOfBase

/-- **Distinct classes have disjoint fibres.** A prime unramified in `L` has one Artin class. -/
theorem disjoint_frobeniusPrimeSet {C D : ConjClasses (L ≃ₐ[K] L)} (h : C ≠ D) :
    Disjoint (frobeniusPrimeSet K L C) (frobeniusPrimeSet K L D) := by
  rw [Set.disjoint_left]
  intro 𝔭 h𝔭C h𝔭D
  obtain ⟨hur, hC⟩ := mem_frobeniusPrimeSet_iff.mp h𝔭C
  exact h (hC.symm.trans ((mem_frobeniusPrimeSet_iff_artinSymbol_eq hur D).mp h𝔭D))

variable (K L) in
/-- The fibres of the Artin class are pairwise disjoint. -/
theorem pairwise_disjoint_frobeniusPrimeSet :
    Pairwise (Function.onFun Disjoint (frobeniusPrimeSet K L)) :=
  fun _ _ h ↦ disjoint_frobeniusPrimeSet h

open scoped Classical in
/-- For a conjugacy-closed set, the union of Frobenius fibres over its elements is the
union over the conjugacy classes contained in it. -/
theorem biUnion_frobeniusPrimeSet_mk_eq {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) :
    (⋃ σ ∈ X, frobeniusPrimeSet K L (ConjClasses.mk σ)) =
      ⋃ C ∈ Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) ↦ C.carrier ⊆ X),
        frobeniusPrimeSet K L C := by
  -- The classes meeting `X` are those contained in it.
  ext 𝔭
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  refine ⟨fun ⟨σ, hσ, h𝔭⟩ ↦ ⟨_, fun τ hτ ↦ hX σ hσ τ ?_, h𝔭⟩, fun ⟨C, hC, h𝔭⟩ ↦ ?_⟩
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτ)).symm
  · obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ, hC ConjClasses.mem_carrier_mk, h𝔭⟩

variable (K L) in
/-- **The fibres cover the unramified primes.** The union of the Artin fibres over all conjugacy
classes of `Gal(L/K)` is exactly the complement of the finite set `ramifiedPrimes K L`.

Together with `disjoint_frobeniusPrimeSet` this is the partition that the density arguments run
on: everything outside a finite exceptional set is accounted for exactly once. -/
@[simp]
theorem iUnion_frobeniusPrimeSet :
    ⋃ C : ConjClasses (L ≃ₐ[K] L), frobeniusPrimeSet K L C = (↑(ramifiedPrimes K L))ᶜ := by
  refine Set.Subset.antisymm (Set.iUnion_subset frobeniusPrimeSet_subset_compl_ramifiedPrimes)
    fun 𝔭 h𝔭 ↦ ?_
  rw [Set.mem_compl_iff, Finset.mem_coe, mem_ramifiedPrimes_iff, not_not] at h𝔭
  exact Set.mem_iUnion.mpr ⟨_, mem_frobeniusPrimeSet_artinSymbol h𝔭⟩

/-- **The Artin class partitions the unramified primes.** A prime of `𝓞 K` outside
`ramifiedPrimes K L` lies in the fibre of exactly one conjugacy class of `Gal(L/K)`. -/
theorem existsUnique_mem_frobeniusPrimeSet {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : 𝔭 ∉ ramifiedPrimes K L) :
    ∃! C : ConjClasses (L ≃ₐ[K] L), 𝔭 ∈ frobeniusPrimeSet K L C := by
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp
    ((iUnion_frobeniusPrimeSet K L).symm.subset (by simpa using h𝔭))
  exact ⟨C, hC, fun D hD ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_frobeniusPrimeSet hne) hD hC⟩

variable (K L) in
/-- **The uncovered set is finite.** Only finitely many primes of `𝓞 K` fail to lie in some Artin
fibre, so a density statement may discard them. -/
theorem finite_compl_iUnion_frobeniusPrimeSet :
    (⋃ C : ConjClasses (L ≃ₐ[K] L), frobeniusPrimeSet K L C)ᶜ.Finite := by
  rw [iUnion_frobeniusPrimeSet, compl_compl]
  exact (ramifiedPrimes K L).finite_toSet

end NumberField.Chebotarev
