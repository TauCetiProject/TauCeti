/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.LocallyStandard
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Module.ProjectiveLattice.Descent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.PanelLine
import TauCeti.Data.Fin.Basic
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.LengthAdditive
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover
import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient.Basic
import TauCeti.Topology.Spectral.ProConstructible

/-!
# Closedness of Bruhat-lower unions of Schubert strata

Let `S` be a perfect ring of characteristic `p`, and let `Λ` and `Λ'` be tuples of `W(S)`-lattices
in `W(S)[1/p]ⁿ`. For a set `A` of elements of the Iwahori–Weyl group of `GL_n`, this file studies
the set of primes of `S` at which `Λ` and `Λ'` become flags whose relative position lies in `A`. If
`Λ` is a point of the affine flag variety and `A` contains every element below one of its members in
the Bruhat order, then this set is closed.

If `Λ` is the standard chain and `Λ'` the universal flag, this says that a union of Schubert strata
in the Witt vector affine flag variety is closed if the set of its labels is a lower set for the
Bruhat order. In particular this holds for the strata whose label lies below a given element,
and for the strata labelled by the `μ`-admissible set of Kottwitz and Rapoport.

## The proof

The flag `Λ` is locally a translate `g L` of the standard chain. Over a given ring `S` only finitely
many relative positions occur, because lattices are bounded. So `A` may be replaced by a finite
union of sets `{y | y ≤ w}`, and it suffices to show that the condition `position (g L, Λ') ≤ w` is
closed. The proof is by induction on the length of `w`. If the length is zero, then the condition is
an equality of lattices. Otherwise `w = τ s x` with `τ` of length zero, `s` an adjacent
transposition, and `x` shorter than `w`. By the combinatorics of galleries, `position (g L, Λ') ≤ w`
holds if and only if `position (Φ, Λ') ≤ x` for some member `Φ` of the panel of type `s` through
`g m_τ L`. This panel is a projective line: its members are `g m_τ L` and the flags
`g m_τ (1 + [c] E_ab) s L`.

* The set of the primes where the condition holds is pro-constructible. Indeed, it is the union of
  such a set for `x` and of the image of such a set for `x` over the perfect affine line over `S`.
* It is stable under specialization. This can be checked over perfect valuation rings `V`. The
  coordinate `c` of a member of the panel over the fraction field of `V` lies in `V`, or its inverse
  lies in the maximal ideal of `V`. In both cases the member extends to `V`, and induction applies.

A pro-constructible set which is stable under specialization is closed.

## Main definitions

* `TauCeti.AffineGrassmannian.HasWittChainPositionIn`: two tuples of lattices over `S` are flags
  with relative position in `A` at a field point of `S`.
* `TauCeti.AffineGrassmannian.wittChainPositionSet`: the set of the primes of `S` where this holds.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittChainPositionSet_iff`: membership in this set can be tested at
  any perfect field point with the given kernel.
* `TauCeti.AffineGrassmannian.preimage_wittChainPositionSet`: compatibility with base change.
* `TauCeti.AffineGrassmannian.finite_setOf_nonempty_wittChainPositionSet_singleton`: only finitely
  many relative positions occur over a given ring.
* `TauCeti.AffineGrassmannian.isClosed_wittChainPositionSet`: for a flag `Λ` and a lower set `A`, it
  is closed.
* `TauCeti.AffineGrassmannian.exists_ideal_hasWittChainPositionIn_iff`: the same statement in terms
  of an ideal of `S`, for the base changes to reduced rings.

## References

* J. Anschütz, I. Gleason, J. Lourenço and T. Richarz, *On the p-adic theory of local models*, §3.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
-/

public section

open scoped WittVector

open Equiv IsLocalRing SemidirectProduct TauCeti.GeneralLinear TauCeti.ProjectiveLattice
open _root_.Matrix
open scoped Pointwise

namespace TauCeti.AffineGrassmannian

universe u v

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-! ### Relative positions at a field point -/

section FieldPoint

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {S K : Type*} [CommRing S] [Field K]
  [PerfectRing K p]
  {A B : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι)}
  {Λ Λ' : ι → ProjectiveLattice (WittVector p S) (Localization.Away (p : WittVector p S))
    (ι → Localization.Away (p : WittVector p S))} {φ : S →+* K}

/-- Let `Λ` and `Λ'` be tuples of Witt vector lattices over `S`, let `φ` be a perfect field point of
`S`, and let `A` be a subset of the Iwahori–Weyl group. This says that the base changes of `Λ` and
`Λ'` along `φ` are flags whose relative position lies in `A`. -/
def HasWittChainPositionIn
    (A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι))
    (Λ Λ' : ι → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (ι → Localization.Away (p : 𝕎 S))) (φ : S →+* K) : Prop :=
  ∃ w ∈ A, HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
    (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map φ)

/-- Unfolds `TauCeti.AffineGrassmannian.HasWittChainPositionIn`. -/
theorem hasWittChainPositionIn_iff : HasWittChainPositionIn A Λ Λ' φ ↔
    ∃ w ∈ A, HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
      (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
      fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map φ) :=
  Iff.rfl

/-- Enlarging `A` weakens the condition. -/
theorem HasWittChainPositionIn.mono (h : HasWittChainPositionIn A Λ Λ' φ) (hAB : A ⊆ B) :
    HasWittChainPositionIn B Λ Λ' φ :=
  h.imp fun _ hw ↦ hw.imp_left (hAB ·)

/-- For a single label `w` the condition is that the relative position is `w`. -/
@[simp]
theorem hasWittChainPositionIn_singleton
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} :
    HasWittChainPositionIn {w} Λ Λ' φ ↔
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
        (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
        fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map φ) := by
  simp only [hasWittChainPositionIn_iff, Set.mem_singleton_iff, exists_eq_left]

/-- No relative position lies in the empty set. -/
@[simp]
theorem not_hasWittChainPositionIn_empty : ¬ HasWittChainPositionIn ∅ Λ Λ' φ := by
  simp only [hasWittChainPositionIn_iff, Set.mem_empty_iff_false, false_and, exists_false,
    not_false_eq_true]

/-- At a field point, the relative position lies in `A ∪ B` if and only if it lies in `A` or in `B`.
-/
theorem hasWittChainPositionIn_union : HasWittChainPositionIn (A ∪ B) Λ Λ' φ ↔
    HasWittChainPositionIn A Λ Λ' φ ∨ HasWittChainPositionIn B Λ Λ' φ := by
  simp only [hasWittChainPositionIn_iff, Set.mem_union, or_and_right, exists_or]

/-- Exchanging the two flags inverts their relative position. -/
theorem hasWittChainPositionIn_inv_iff :
    HasWittChainPositionIn A⁻¹ Λ' Λ φ ↔ HasWittChainPositionIn A Λ Λ' φ := by
  rw [hasWittChainPositionIn_iff, (Equiv.inv _).surjective.exists]
  simp only [Equiv.inv_apply, Set.inv_mem_inv, hasChainPosition_inv_iff, hasWittChainPositionIn_iff]

/-- The condition for the base changes of `Λ` and `Λ'` along `f : S → T` at the field point `φ` of
`T` is the condition for `Λ` and `Λ'` at the field point `φ ∘ f` of `S`. -/
theorem hasWittChainPositionIn_awayNatCastBaseChange_iff {T : Type*} [CommRing T]
    [FaithfulSMul (𝕎 T) (Localization.Away (p : 𝕎 T))] (f : S →+* T) (φ : T →+* K) :
    HasWittChainPositionIn A (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map f))
        (fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map f)) φ ↔
      HasWittChainPositionIn A Λ Λ' (φ.comp f) := by
  simp only [hasWittChainPositionIn_iff, WittVector.map_comp, awayNatCastBaseChange_comp]

/-- The condition can be tested after an extension `ψ : K → L` of perfect fields. -/
theorem hasWittChainPositionIn_comp_iff [CharP K p] {L : Type*} [Field L] [PerfectRing L p]
    (φ : S →+* K) (ψ : K →+* L) :
    HasWittChainPositionIn A Λ Λ' (ψ.comp φ) ↔ HasWittChainPositionIn A Λ Λ' φ := by
  rw [← hasWittChainPositionIn_awayNatCastBaseChange_iff]
  simp only [hasWittChainPositionIn_iff, hasChainPosition_awayNatCastBaseChange_map_iff]

end FieldPoint

/-! ### The set of primes with a given relative position -/

section PrimeSet

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {S T K : Type*} [CommRing S] [CharP S p]
  [PerfectRing S p] [CommRing T] [CharP T p] [PerfectRing T p] [Field K] [PerfectRing K p]
  {A B : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι)}
  {Λ Λ' : ι → ProjectiveLattice (WittVector p S) (Localization.Away (p : WittVector p S))
    (ι → Localization.Away (p : WittVector p S))}

/-- The set of the primes of `S` at whose residue field the tuples `Λ` and `Λ'` become flags with
relative position in `A`. -/
def wittChainPositionSet
    (A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι))
    (Λ Λ' : ι → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (ι → Localization.Away (p : 𝕎 S))) : Set (PrimeSpectrum S) :=
  {x | HasWittChainPositionIn A Λ Λ' (algebraMap S x.asIdeal.ResidueField)}

/-- **The set is determined by perfect field points.** If `φ` is a perfect field point of `S` with
kernel `x`, then `x` lies in the set if and only if `Λ` and `Λ'` become flags with relative position
in `A` along `φ`. -/
theorem mem_wittChainPositionSet_iff {x : PrimeSpectrum S} (φ : S →+* K)
    (hφ : RingHom.ker φ = x.asIdeal) :
    x ∈ wittChainPositionSet A Λ Λ' ↔ HasWittChainPositionIn A Λ Λ' φ := by
  have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
  have hφ' : x.asIdeal.primeCompl ≤ (IsUnit.submonoid K).comap φ := fun s hs ↦
    isUnit_iff_ne_zero.2 fun h ↦ hs (hφ.le h)
  have hψ : φ = (Ideal.ResidueField.lift _ φ hφ.ge hφ').comp (algebraMap S _) :=
    RingHom.ext fun s ↦ (Ideal.ResidueField.lift_algebraMap _ φ hφ.ge hφ' s).symm
  rw [hψ, hasWittChainPositionIn_comp_iff, wittChainPositionSet, Set.mem_ofPred_eq]

/-- Enlarging `A` enlarges the set. -/
theorem wittChainPositionSet_mono (h : A ⊆ B) :
    wittChainPositionSet A Λ Λ' ⊆ wittChainPositionSet B Λ Λ' :=
  fun _ hx ↦ HasWittChainPositionIn.mono hx h

/-- There is no prime where the relative position lies in the empty set. -/
@[simp]
theorem wittChainPositionSet_empty : wittChainPositionSet ∅ Λ Λ' = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ not_hasWittChainPositionIn_empty

/-- Exchanging `Λ` and `Λ'` inverts the relative positions. -/
theorem wittChainPositionSet_inv : wittChainPositionSet A⁻¹ Λ' Λ = wittChainPositionSet A Λ Λ' :=
  Set.ext fun _ ↦ hasWittChainPositionIn_inv_iff

/-- The set for a union is the union of the sets. -/
theorem wittChainPositionSet_iUnion {I : Sort*}
    (A : I → Set (PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι)) :
    wittChainPositionSet (⋃ i, A i) Λ Λ' = ⋃ i, wittChainPositionSet (A i) Λ Λ' := by
  ext x
  simp only [wittChainPositionSet, hasWittChainPositionIn_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, ⟨i, hw⟩, h⟩ ↦ ⟨i, w, hw, h⟩, fun ⟨i, w, hw, h⟩ ↦ ⟨w, ⟨i, hw⟩, h⟩⟩

/-- The set for the union of `A` and `B` is the union of the sets for `A` and for `B`. -/
theorem wittChainPositionSet_union :
    wittChainPositionSet (A ∪ B) Λ Λ' =
      wittChainPositionSet A Λ Λ' ∪ wittChainPositionSet B Λ Λ' :=
  Set.ext fun _ ↦ hasWittChainPositionIn_union

/-- **Base change.** The preimage of the set under the map of spectra given by `f : S → T` is the
set for the base changes of `Λ` and `Λ'` along `f`. -/
theorem preimage_wittChainPositionSet (f : S →+* T)
    (Λ Λ' : ι → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (ι → Localization.Away (p : 𝕎 S))) :
    PrimeSpectrum.comap f ⁻¹' wittChainPositionSet A Λ Λ' = wittChainPositionSet A
      (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map f))
      fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map f) := by
  ext x
  have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap T _) p
  rw [Set.mem_preimage, mem_wittChainPositionSet_iff ((algebraMap T x.asIdeal.ResidueField).comp f),
    mem_wittChainPositionSet_iff (algebraMap T x.asIdeal.ResidueField) (by simp),
    hasWittChainPositionIn_awayNatCastBaseChange_iff]
  rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, PrimeSpectrum.comap_asIdeal]

/-- **Only finitely many relative positions occur** at the primes of `S`, because lattices are
bounded. -/
theorem finite_setOf_nonempty_wittChainPositionSet_singleton
    (Λ Λ' : ι → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (ι → Localization.Away (p : 𝕎 S))) :
    {w | (wittChainPositionSet {w} Λ Λ').Nonempty}.Finite := by
  cases isEmpty_or_nonempty ι
  · exact Set.Subsingleton.finite fun _ _ _ _ ↦
      SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  obtain ⟨m, hm⟩ : ∃ m : ι, ∀ l, l ≤ m := Finite.exists_max id
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (Λ m).exists_isBoundedBy (Submonoid.powers (p : 𝕎 S))
  obtain ⟨_, ⟨N', rfl⟩, hN'⟩ := (Λ' m).exists_isBoundedBy (Submonoid.powers (p : 𝕎 S))
  refine (((Set.Finite.pi' fun _ ↦ Set.finite_Icc (-(N + N') : ℤ) (N + N')).prod
    Set.finite_univ).preimage (f := fun w ↦ (fun k ↦ (w.left k).toAdd, w.right))
    (Function.Injective.injOn fun w w' h ↦ SemidirectProduct.ext
      (funext fun k ↦ Multiplicative.ext (congrFun (congrArg Prod.fst h) k))
      (congrArg Prod.snd h))).subset ?_
  rintro w ⟨x, hx⟩
  have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
  obtain ⟨_, rfl, h⟩ := hasWittChainPositionIn_iff.1
    ((mem_wittChainPositionSet_iff (algebraMap S x.asIdeal.ResidueField) (by simp)).1 hx)
  refine ⟨fun k ↦ abs_le.1 (h.abs_toAdd_left_le_of_isBoundedBy
    (WittVector.irreducible p).not_isUnit (fun _ _ ↦ hm _) ?_ ?_ k), Set.mem_univ _⟩
  · simpa using hN.awayNatCastBaseChange (WittVector.map (algebraMap S x.asIdeal.ResidueField))
  · simpa using hN'.awayNatCastBaseChange (WittVector.map (algebraMap S x.asIdeal.ResidueField))

end PrimeSet

/-! ### Translates of the standard chain -/

section Translate

variable {S K : Type*} [CommRing S] [PerfectRing S p] [CommRing K] [PerfectRing K p]

/-- The translate `g L` of the standard chain `L`. -/
private noncomputable def translate (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (i : Fin n) :
    ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S)) (Fin n → Localization.Away (p : 𝕎 S)) :=
  g • standardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S)) i

private theorem awayNatCastBaseChange_translate (g : GL (Fin n) (Localization.Away (p : 𝕎 S)))
    (φ : S →+* K) (i : Fin n) : (translate g i).awayNatCastBaseChange (WittVector.map φ) =
      translate (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g)
        i := by
  rw [translate, translate, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standardChain _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))]

/-- The base change of the chain `g (1 + [c] E_ab) s L`, for the transposition `s` of `a ≠ b`. If
`b` covers `a`, this chain is a member of the panel of type `s` through `g L`. -/
private theorem awayNatCastBaseChange_translate_mul_mul {a b : Fin n} (hab : a ≠ b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S) (φ : S →+* K) (i : Fin n) :
    (translate (g * transvectionUnit hab (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)) *
      permutationGL (swap a b)) i).awayNatCastBaseChange (WittVector.map φ) =
      panelChain hab (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g)
        (φ c) i := by
  rw [translate, ← panelChain_apply, awayNatCastBaseChange_panelChain]

/-- The base change of the chain `g (1 + [c] E_ab) L`, for `a ≠ b`. If `a` covers `b`, this chain is
a member of the panel through `g L` whose type is the transposition of `a` and `b`. -/
private theorem awayNatCastBaseChange_translate_mul {a b : Fin n} (hab : a ≠ b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) (c : S) (φ : S →+* K) (i : Fin n) :
    (translate (g * transvectionUnit hab (algebraMap (𝕎 S) _ (WittVector.teichmuller p c)))
      i).awayNatCastBaseChange (WittVector.map φ) =
      translate (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g *
        transvectionUnit hab (algebraMap (𝕎 K) _ (WittVector.teichmuller p (φ c)))) i := by
  rw [awayNatCastBaseChange_translate, map_mul, map_transvectionUnit,
    Localization.awayNatCastMap_algebraMap, WittVector.map_teichmuller]

variable (p S) in
/-- The lift of `w` to a monomial matrix over `W(S)[1/p]`. -/
private noncomputable def monomial
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    GL (Fin n) (Localization.Away (p : 𝕎 S)) :=
  iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : 𝕎 S)) (p : 𝕎 S)).unit w

/-- The chains `g L` and `g m_w L` are in relative position `w`, also after base change. -/
private theorem hasChainPosition_translate_mul_monomial
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S)))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) (φ : S →+* K) :
    HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
      (fun i ↦ (translate g i).awayNatCastBaseChange (WittVector.map φ))
      fun i ↦ (translate (g * monomial p S w) i).awayNatCastBaseChange (WittVector.map φ) :=
  HasChainPosition.awayNatCastBaseChange (hB := IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S))
    (hasChainPosition_iff.2 ⟨g, fun _ ↦ rfl, fun _ ↦ (mul_smul ..).symm⟩) _ _

end Translate

/-! ### The universal chain on a root curve -/

section Line

variable {S K : Type*} [CommRing S] [CharP S p] [Field K] [PerfectRing K p]

variable (p S) in
/-- The canonical map from `S` to the perfection of `S[t]`. -/
private noncomputable def lineMap : S →+* PerfectClosure (Polynomial S) p :=
  (PerfectClosure.of (Polynomial S) p).comp Polynomial.C

/-- Let `t` be the variable in the perfection of `S[t]`, and let `s` be the transposition of `a` and
`b`. This is the matrix `g (1 + [t] E_ab) s`. If `b` covers `a`, it carries the standard chain to
the member with coordinate `t` of the panel of type `s` through `g L`. -/
private noncomputable def linePanel {a b : Fin n} (hab : a ≠ b)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S))) :
    GL (Fin n) (Localization.Away (p : 𝕎 (PerfectClosure (Polynomial S) p))) :=
  GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (lineMap p S))) g *
    transvectionUnit hab (algebraMap (𝕎 (PerfectClosure (Polynomial S) p)) _
      (WittVector.teichmuller p (PerfectClosure.of (Polynomial S) p Polynomial.X))) *
    permutationGL (swap a b)

/-- At a field point `φ` of the perfection of `S[t]`, the matrix `linePanel hab g` carries the
standard chain `L` to the chain `g (1 + [φ t] E_ab) s L`, where `g` is mapped along `φ`. -/
private theorem hasWittChainPositionIn_linePanel_iff
    {A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))}
    {a b : Fin n} (hab : a ≠ b) (g : GL (Fin n) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin n → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin n → Localization.Away (p : 𝕎 S)))
    (φ : PerfectClosure (Polynomial S) p →+* K) :
    HasWittChainPositionIn A (translate (linePanel hab g))
        (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map (lineMap p S))) φ ↔
      ∃ y ∈ A, HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) y
        (panelChain hab (GeneralLinearGroup.map (Localization.awayNatCastMap p
          (WittVector.map (φ.comp (lineMap p S)))) g)
          (φ (PerfectClosure.of (Polynomial S) p Polynomial.X)))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map (φ.comp (lineMap p S))) := by
  have hg : GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ))
      (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map (lineMap p S))) g) =
        GeneralLinearGroup.map (Localization.awayNatCastMap p
          (WittVector.map (φ.comp (lineMap p S)))) g := by
    rw [WittVector.map_comp (lineMap p S) φ, Localization.awayNatCastMap_comp p
      (WittVector.map φ) (WittVector.map (lineMap p S)), GeneralLinearGroup.map_comp,
      MonoidHom.comp_apply]
  simp only [hasWittChainPositionIn_iff, linePanel, awayNatCastBaseChange_translate_mul_mul, hg,
    WittVector.map_comp, awayNatCastBaseChange_comp]

end Line

/-! ### One step of the induction -/

section Induction

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {τ x w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- The elements below `w` in the Bruhat order. -/
private def bruhatIic
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :=
  {y | (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
    (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
    (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w)}

private theorem mem_bruhatIic :
    x ∈ bruhatIic.{v} w ↔ (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x)
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) :=
  Iff.rfl

variable {S K : Type*} [CommRing S] [PerfectRing S p] [Field K] [PerfectRing K p]

/-- **One step of a gallery.** Let `w = τ s x` with `τ` of length zero and an adjacent transposition
`s` which lengthens `x`. Then `g L` and `Λ` are in a relative position at most `w` exactly when a
member of the panel of type `s` through `g m_τ L` is in a relative position at most `x` to `Λ`. The
members of this panel are `g m_τ L` and the chains `panelChain (g m_τ) c`. -/
private theorem hasWittChainPositionIn_mul_iff [CharP K p] {k : Fin n}
    (hτ : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) τ) = 0)
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (swap k.castSucc k.succ) * x)))
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) (φ : S →+* K) :
    HasWittChainPositionIn (bruhatIic.{v} (τ * (inr (swap k.castSucc k.succ) * x)))
        (translate g) Λ φ ↔
      HasWittChainPositionIn (bruhatIic.{v} x) (translate (g * monomial p S τ)) Λ φ ∨
      ∃ c : K, ∃ y ∈ bruhatIic.{v} x,
        HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) y
          (panelChain k.castSucc_lt_succ.ne (GeneralLinearGroup.map
            (Localization.awayNatCastMap p (WittVector.map φ)) (g * monomial p S τ)) c)
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ) := by
  have hmax : (Ideal.span {(p : 𝕎 K)}).IsMaximal := by
    rw [← (WittVector.irreducible p).maximalIdeal_eq]
    infer_instance
  rw [hasWittChainPositionIn_iff, (Equiv.mulLeft τ).surjective.exists]
  simp only [Equiv.coe_mulLeft, mem_bruhatIic, map_mul _ τ,
    (hasChainPosition_translate_mul_monomial g τ φ).mul_iff_of_length_eq_zero hτ,
    RootPairing.Base.iwahoriWeylBruhatLE_mul_left_iff_of_length_eq_zero _ hτ]
  rw [exists_iwahoriWeylBruhatLE_swap_mul_iff hmax hx]
  simp only [hasWittChainPositionIn_iff, awayNatCastBaseChange_translate]
  simp only [translate,
    hasChainPosition_swap_iff_exists_panelChain (Fin.castSucc_covBy_succ k), and_or_left, exists_or,
    mem_bruhatIic]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨y, hy, _, ⟨c, rfl⟩, h⟩
    exact ⟨c, y, hy, h⟩
  · rintro ⟨c, y, hy, h⟩
    exact ⟨y, hy, _, ⟨c, rfl⟩, h⟩

/-- If `w` has length zero, then `w` is the only element below `w`, and `g L` and `Λ` are in
relative position `w` exactly when `Λ = g m_w L`. -/
private theorem hasWittChainPositionIn_iff_of_length_eq_zero
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) = 0)
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) (φ : S →+* K) :
    HasWittChainPositionIn (bruhatIic.{v} w) (translate g) Λ φ ↔
      ∀ i, (translate (g * monomial p S w) i).awayNatCastBaseChange (WittVector.map φ) =
        (Λ i).awayNatCastBaseChange (WittVector.map φ) := by
  have h₀ := hasChainPosition_translate_mul_monomial g w φ
  simp only [hasWittChainPositionIn_iff, mem_bruhatIic,
    RootPairing.Base.iwahoriWeylBruhatLE_iff_eq_of_length_eq_zero _ hw,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_left]
  exact ⟨fun h ↦ congrFun (h₀.eq_of_length_eq_zero h hw), fun h ↦ funext h ▸ h₀⟩

end Induction

/-! ### Specialization -/

section ValuationRing

variable {V K κ : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [CharP V p] [PerfectRing V p]
  [Field K] [Algebra V K] [IsFractionRing V K] [CharP K p] [PerfectRing K p]
  [Field κ] [CharP κ p] [PerfectRing κ p]
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- **Specialization over a perfect valuation ring `V`.** If `g L` and `Λ` are in a relative
position at most `w` over the fraction field of `V`, then also over the residue field. -/
private theorem HasWittChainPositionIn.of_valuationRing (φ : V →+* κ) [IsLocalHom φ]
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 V)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 V) (Localization.Away (p : 𝕎 V))
      (Fin (n + 1) → Localization.Away (p : 𝕎 V)))
    (h : HasWittChainPositionIn (bruhatIic.{v} w) (translate g) Λ (algebraMap V K)) :
    HasWittChainPositionIn (bruhatIic.{v} w) (translate g) Λ φ := by
  revert g
  refine iwahoriWeylLength_induction.{v} (fun w hw g h ↦ ?_) (fun τ k x hτ hx ih g h ↦ ?_) w
  · rw [hasWittChainPositionIn_iff_of_length_eq_zero hw] at h ⊢
    exact fun i ↦ congrArg _ (awayNatCastBaseChange_injective (WittVector.map (algebraMap V K))
      (fun a ↦ (WittVector.natCast_dvd_map_iff (CharP.cast_eq_zero V p)
        (IsFractionRing.injective V K)).1) (h i))
  · rw [affineSimpleReflection_some] at hx h ⊢
    rw [hasWittChainPositionIn_mul_iff hτ hx] at h ⊢
    set g₁ := g * monomial p V τ
    obtain h | ⟨c, y, hy, h⟩ := h
    · exact .inl (ih g₁ h)
    by_cases hc : IsLocalization.IsInteger V c
    · -- The chain of the panel is defined over `V`.
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨y', hy', h'⟩ := ih (g₁ * transvectionUnit k.castSucc_lt_succ.ne
        (algebraMap (𝕎 V) _ (WittVector.teichmuller p c)) * permutationGL (swap k.castSucc k.succ))
        ⟨y, hy, by simpa only [awayNatCastBaseChange_translate_mul_mul] using h⟩
      exact .inr ⟨φ c, y', hy', by simpa only [awayNatCastBaseChange_translate_mul_mul] using h'⟩
    · -- Otherwise use the chart at infinity, where the special point is `g₁ L`.
      obtain ⟨d, hd⟩ := (ValuationRing.isInteger_or_isInteger V c).resolve_left hc
      have hc₀ : c ≠ 0 := by
        rintro rfl
        exact hc ⟨0, map_zero _⟩
      have hφd : φ d = 0 := by
        by_contra hφd
        obtain ⟨u, rfl⟩ := isUnit_of_map_unit φ d (isUnit_iff_ne_zero.2 hφd)
        exact hc ⟨_, by rw [map_units_inv, hd, inv_inv]⟩
      refine .inl ?_
      have := ih (g₁ * transvectionUnit k.castSucc_lt_succ.ne'
        (algebraMap (𝕎 V) _ (WittVector.teichmuller p d))) ⟨y, hy, by
          simp only [awayNatCastBaseChange_translate_mul, hd]
          rwa [funext (panelChain_eq_of_mul_eq_one k.castSucc_lt_succ _
            (mul_inv_cancel₀ hc₀))] at h⟩
      simpa only [hasWittChainPositionIn_iff, awayNatCastBaseChange_translate_mul, hφd,
        WittVector.teichmuller_zero, map_zero, transvectionUnit_zero, mul_one,
        ← awayNatCastBaseChange_translate] using this

end ValuationRing

/-! ### Closedness -/

section Closed

variable {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- The condition `position (g L, Λ) ≤ w` is stable under specialization. -/
private theorem stableUnderSpecialization
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) :
    StableUnderSpecialization (wittChainPositionSet (bruhatIic.{v} w) (translate g) Λ) := by
  intro x y hxy hx
  rw [← PrimeSpectrum.le_iff_specializes, ← PrimeSpectrum.asIdeal_le_asIdeal] at hxy
  have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
  have : CharP y.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
  obtain ⟨V, φ, ψ, hφ, hψ⟩ :=
    (algebraMap S x.asIdeal.ResidueField).exists_valuationSubring_comp_algebraMap_residueField_eq
      y.asIdeal (by rwa [Ideal.ker_algebraMap_residueField])
  have : CharP V p := charP_of_ringHom_of_prime φ p
  have : IsIntegrallyClosedIn V x.asIdeal.ResidueField :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn _).1 inferInstance
  have : PerfectRing V p := IsIntegrallyClosedIn.perfectRing V x.asIdeal.ResidueField p
  have : CharP (ResidueField V) p := charP_of_ringHom_of_prime ψ p
  have : PerfectRing (ResidueField V) p :=
    (maximalIdeal.isMaximal V).isPrime.isRadical.perfectRing_quotient p
  have hg : (fun i ↦ (translate g i).awayNatCastBaseChange (WittVector.map φ)) = translate
      (GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map φ)) g) :=
    funext (awayNatCastBaseChange_translate g φ)
  rw [mem_wittChainPositionSet_iff (algebraMap S x.asIdeal.ResidueField) (by simp), ← hφ,
    ← hasWittChainPositionIn_awayNatCastBaseChange_iff, hg] at hx
  rw [mem_wittChainPositionSet_iff (algebraMap S y.asIdeal.ResidueField) (by simp),
    ← hasWittChainPositionIn_comp_iff _ ψ, hψ, ← hasWittChainPositionIn_awayNatCastBaseChange_iff,
    hg]
  exact hx.of_valuationRing _ _ _ _

/-- For `w` of length zero the condition `position (g L, Λ) ≤ w` is an equality of lattices, hence
closed. -/
private theorem isClosed_wittChainPositionSet_of_length_eq_zero
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hw : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) = 0)
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) :
    IsClosed (wittChainPositionSet (bruhatIic.{v} w) (translate g) Λ) := by
  refine (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).2
    ⟨⨆ i, wittIncidenceIdeal (translate (g * monomial p S w) i) (Λ i) ⊔
      wittIncidenceIdeal (Λ i) (translate (g * monomial p S w) i), Set.ext fun x ↦ ?_⟩
  have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
  rw [mem_wittChainPositionSet_iff (algebraMap S x.asIdeal.ResidueField) (by simp),
    hasWittChainPositionIn_iff_of_length_eq_zero hw, PrimeSpectrum.mem_zeroLocus,
    SetLike.coe_subset_coe, iSup_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← wittIncidenceIdeal_sup_le_ker_iff (CharP.cast_eq_zero _ p),
    Ideal.ker_algebraMap_residueField]

/-- **One step of a gallery, for sets of primes.** For `w = τ s x` as in
`hasWittChainPositionIn_mul_iff`, the set for `w` is the union of a set for `x` and of the image of
a set for `x` under the projection of the perfect affine line to `Spec S`. -/
private theorem wittChainPositionSet_mul_eq {k : Fin n}
    {τ x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hτ : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) τ) = 0)
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) <
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (inr (swap k.castSucc k.succ) * x)))
    (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
    (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) :
    wittChainPositionSet (bruhatIic.{v} (τ * (inr (swap k.castSucc k.succ) * x))) (translate g) Λ =
      wittChainPositionSet (bruhatIic.{v} x) (translate (g * monomial p S τ)) Λ ∪
        PrimeSpectrum.comap (lineMap p S) '' wittChainPositionSet (bruhatIic.{v} x)
          (translate (linePanel k.castSucc_lt_succ.ne (g * monomial p S τ)))
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map (lineMap p S)) := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.union_subset (fun y hy ↦ ?_) (Set.image_subset_iff.2 fun y hy ↦ ?_))
  · have : CharP y.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
    rw [mem_wittChainPositionSet_iff (algebraMap S y.asIdeal.ResidueField) (by simp),
      hasWittChainPositionIn_mul_iff hτ hx] at hy
    refine hy.imp (mem_wittChainPositionSet_iff _ (by simp)).2 fun ⟨c, hc⟩ ↦ ?_
    obtain ⟨φ, hφ, rfl⟩ := exists_ringHom_perfectClosure_polynomial p
      (algebraMap S y.asIdeal.ResidueField) c
    rw [← lineMap] at hφ
    refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩, ?_, PrimeSpectrum.ext ?_⟩
    · refine (mem_wittChainPositionSet_iff φ rfl).2
        ((hasWittChainPositionIn_linePanel_iff _ _ _ _).2 ?_)
      rwa [hφ]
    · rw [PrimeSpectrum.comap_asIdeal, RingHom.comap_ker, hφ, Ideal.ker_algebraMap_residueField]
  · have : CharP y.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
    rw [mem_wittChainPositionSet_iff (algebraMap S y.asIdeal.ResidueField) (by simp)] at hy ⊢
    exact (hasWittChainPositionIn_mul_iff hτ hx g Λ _).2 (.inl hy)
  · have : CharP y.asIdeal.ResidueField p :=
      charP_of_ringHom_of_prime (algebraMap (PerfectClosure (Polynomial S) p) _) p
    rw [mem_wittChainPositionSet_iff
      (algebraMap (PerfectClosure (Polynomial S) p) y.asIdeal.ResidueField) (by simp),
      hasWittChainPositionIn_linePanel_iff] at hy
    rw [Set.mem_preimage, mem_wittChainPositionSet_iff
      ((algebraMap (PerfectClosure (Polynomial S) p) y.asIdeal.ResidueField).comp (lineMap p S))
      (by rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField, PrimeSpectrum.comap_asIdeal])]
    exact (hasWittChainPositionIn_mul_iff hτ hx g Λ _).2 (.inr ⟨_, hy⟩)

/-- The condition `position (g L, Λ) ≤ w` is pro-constructible on `Spec S`. In the induction on the
length of `w` the ring changes, from `S` to the perfection of `S[t]`. -/
private theorem isProConstructible
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    ∀ (S : Type u) [CommRing S] [CharP S p] [PerfectRing S p]
      (g : GL (Fin (n + 1)) (Localization.Away (p : 𝕎 S)))
      (Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
        (Fin (n + 1) → Localization.Away (p : 𝕎 S))),
      IsProConstructible (wittChainPositionSet (bruhatIic.{v} w) (translate g) Λ) := by
  refine iwahoriWeylLength_induction.{v} (fun w hw S _ _ _ g Λ ↦
    (isClosed_wittChainPositionSet_of_length_eq_zero hw g Λ).isProConstructible)
    (fun τ k x hτ hx ih S _ _ _ g Λ ↦ ?_) w
  rw [affineSimpleReflection_some] at hx ⊢
  rw [wittChainPositionSet_mul_eq hτ hx]
  -- The projection of the perfect affine line to `Spec S` is a morphism of affine schemes.
  have h : ⇑(AlgebraicGeometry.Spec.map (CommRingCat.ofHom (lineMap p S))) =
      PrimeSpectrum.comap (lineMap p S) :=
    funext (AlgebraicGeometry.Spec.map_apply (CommRingCat.ofHom (lineMap p S)))
  exact (ih _ _ _).union ((ih _ _ _).image
    (h ▸ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (lineMap p S))).isSpectralMap))

variable {Λ Λ' : Fin (n + 1) → ProjectiveLattice (WittVector p S)
  (Localization.Away (p : WittVector p S)) (Fin (n + 1) → Localization.Away (p : WittVector p S))}

/-- For a point `Λ` of the affine flag variety, the condition `position (Λ, Λ') ≤ w` is closed. -/
private theorem isClosed_wittChainPositionSet_bruhatIic
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) :
    IsClosed (wittChainPositionSet (bruhatIic.{v} w) Λ Λ') := by
  obtain ⟨s, hs, hsΛ⟩ :=
    (forall_isStandardChain_awayNatCastBaseChange_iff (CharP.cast_eq_zero S p)).1 hΛ
  refine (PrimeSpectrum.isClosed_iff_of_span_eq_top hs).2 fun f hf ↦ ?_
  cases subsingleton_or_nontrivial (Localization.Away f)
  · exact Set.subsingleton_of_subsingleton.isClosed
  have : CharP (Localization.Away f) p := charP_of_ringHom_of_prime (algebraMap S _) p
  obtain ⟨g, hg⟩ := isStandardChain_iff.1 (hsΛ f hf)
  rw [preimage_wittChainPositionSet, ← funext hg]
  exact (isProConstructible w _ g _).isClosed_iff_stableUnderSpecialization.2
    (stableUnderSpecialization w g _)

/-- **The union of the strata labelled by a lower set is closed.** Let `A` be a set of elements of
the Iwahori–Weyl group which contains all elements below its members in the Bruhat order. For a
point `Λ` of the affine flag variety over a perfect ring `S` of characteristic `p` and any tuple of
lattices `Λ'`, the set of the primes of `S` at which `Λ` and `Λ'` are flags with relative position
in `A` is closed. -/
theorem isClosed_wittChainPositionSet
    {A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))}
    (hA : ∀ w ∈ A, ∀ y, (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) → y ∈ A)
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)) :
    IsClosed (wittChainPositionSet A Λ Λ') := by
  have h : wittChainPositionSet A Λ Λ' = ⋃ w ∈ A ∩ {w | (wittChainPositionSet {w} Λ Λ').Nonempty},
      wittChainPositionSet (bruhatIic.{v} w) Λ Λ' := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.iUnion₂_subset fun w hw ↦ wittChainPositionSet_mono (hA w hw.1))
    have : CharP x.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S _) p
    have hmem {B} := mem_wittChainPositionSet_iff (A := B) (Λ := Λ) (Λ' := Λ') (x := x)
      (algebraMap S x.asIdeal.ResidueField) (by simp)
    obtain ⟨w, hw, h⟩ := hasWittChainPositionIn_iff.1 (hmem.1 hx)
    exact Set.mem_biUnion ⟨hw, x, hmem.2 (hasWittChainPositionIn_iff.2 ⟨w, rfl, h⟩)⟩
      (hmem.2 (hasWittChainPositionIn_iff.2
        ⟨w, mem_bruhatIic.2 (RootPairing.Base.iwahoriWeylBruhatLE_refl _ _), h⟩))
  rw [h]
  exact ((finite_setOf_nonempty_wittChainPositionSet_singleton Λ Λ').inter_of_right A)
    |>.isClosed_biUnion fun w _ ↦ isClosed_wittChainPositionSet_bruhatIic hΛ w

/-- **Having relative position in a lower set is a closed condition.** Let `A` be a set of elements
of the Iwahori–Weyl group which contains all elements below its members in the Bruhat order, and let
`Λ` be a point of the affine flag variety over a perfect ring `S` in which `p = 0`. For every tuple
of lattices `Λ'` there is an ideal `J` of `S` such that a ring map `f : S → T` to a reduced ring
kills `J` if and only if `Λ` and `Λ'` are flags with relative position in `A` at all perfect field
points of `T`. -/
theorem exists_ideal_hasWittChainPositionIn_iff {S : Type u} [CommRing S] [PerfectRing S p]
    (hp : (p : S) = 0)
    {A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))}
    (hA : ∀ w ∈ A, ∀ y, (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) → y ∈ A)
    {Λ : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))}
    (hΛ : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K),
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
        fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ))
    (Λ' : Fin (n + 1) → ProjectiveLattice (𝕎 S) (Localization.Away (p : 𝕎 S))
      (Fin (n + 1) → Localization.Away (p : 𝕎 S))) :
    ∃ J : Ideal S, ∀ {T : Type u} [CommRing T] [IsReduced T] (f : S →+* T),
      (∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : T →+* K),
        HasWittChainPositionIn A Λ Λ' (φ.comp f)) ↔ J ≤ RingHom.ker f := by
  obtain _ | _ := subsingleton_or_charP_of_natCast_eq_zero Fact.out hp
  · exact ⟨⊥, fun f ↦ iff_of_true (fun K _ _ _ φ ↦
      (not_nontrivial S (φ.comp f).domain_nontrivial).elim) bot_le⟩
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    (isClosed_wittChainPositionSet hA (Λ' := Λ') hΛ)
  have hφ {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : S →+* K) :
      HasWittChainPositionIn A Λ Λ' φ ↔ J ≤ RingHom.ker φ := by
    rw [← mem_wittChainPositionSet_iff (x := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩) φ rfl, hJ,
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine ⟨J, fun {T} _ _ f ↦ ⟨fun h a ha ↦ ?_, fun h _ _ _ _ φ ↦ (hφ _).2 fun a ha ↦ ?_⟩⟩
  · have hT : (p : T) = 0 := by rw [← map_natCast f, hp, map_zero]
    exact eq_zero_of_forall_map_perfectField_eq_zero p hT fun _ _ _ _ φ ↦ (hφ _).1 (h φ) ha
  · rw [RingHom.mem_ker, RingHom.comp_apply, h ha, map_zero]

end Closed

end TauCeti.AffineGrassmannian
