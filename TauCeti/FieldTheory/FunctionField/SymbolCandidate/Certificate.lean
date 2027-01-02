/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic

/-!
# Certificates for symbol candidates

Let `K / k` be a function field of one variable. Explicit elements of `K₂` of a curve are given by
symbol candidates `α = ∑ n_{(f, g)} {f, g}` (`TauCeti.SymbolCandidate`) whose tame value
`TauCeti.SymbolCandidate.tame P α` is one at every place `P`; their classes in `K₂ᴹ(K)` are then
in the kernel of the tame symbol. These are infinitely many conditions, but at a place where every
function of `α` is a unit the tame value is one
(`TauCeti.SymbolCandidate.tame_of_forall_ord_eq_zero`), and the functions of `α` have finitely many
zeros and poles. A **certificate** for `α` records the remaining finite local proof data: a finite
set `S` of places, the fact that every function of `α` has order zero at each place outside `S`,
and the triviality of the tame value of `α` at each place of `S`.

The condition at a place of `S` is triviality in the units of its residue field, not triviality
of the norm of the tame value to `k`: at a place of degree larger than one the norm can be one when
the tame value is not.

## Main definitions

* `TauCeti.SymbolCandidate.divisorSupport hK α`: the places at which some function of `α` has a
  zero or a pole.
* `TauCeti.SymbolCertificate k α`: a certificate that `α` has tame value one at every place.
* `TauCeti.SymbolCertificate.ofForallTameEqOne`: the certificate, supported on
  `divisorSupport hK α`, of a candidate whose tame value is one at every place.
* `TauCeti.SymbolCertificate.ofForallOrdEqZero`: the certificate with empty support of a candidate
  whose functions have neither zeros nor poles, such as a symbol of constants.
* `TauCeti.SymbolCertificate.map`: the transport of a certificate along an isomorphism of
  function fields.

## Main results

* `TauCeti.SymbolCertificate.tame_eq_one_everywhere`: a certified candidate has tame value one at
  every place.
* `TauCeti.SymbolCertificate.nonempty_iff`: a candidate has a certificate if and only if its tame
  value is one at every place.
* `TauCeti.SymbolCertificate.divisorSupport_subset`: the support of a certificate contains every
  zero and pole of the functions of the candidate.
* `TauCeti.SymbolCertificate.milnorResidue_toK2_eq_zero`: the class in `K₂ᴹ(K)` of a certified
  candidate has residue zero at every place.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §4.
-/

public section

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace SymbolCandidate

open scoped Classical in
/-- The places at which some function of the candidate `α` has a zero or a pole: the union, over
the symbols `{f, g}` of `α`, of the supports of the divisors of `f` and `g`. -/
noncomputable def divisorSupport (hK : IsFunctionField k K) (α : SymbolCandidate K) :
    Finset (Place k K) :=
  α.support.biUnion fun fg ↦
    (Divisor.principal hK fg.1).support ∪ (Divisor.principal hK fg.2).support

/-- A place lies in `divisorSupport hK α` exactly when some function of `α` has a zero or a pole
there. -/
@[simp]
theorem mem_divisorSupport_iff (hK : IsFunctionField k K) {α : SymbolCandidate K}
    {P : Place k K} :
    P ∈ divisorSupport hK α ↔ ∃ fg ∈ α.support, P.ord (fg.1 : K) ≠ 0 ∨ P.ord (fg.2 : K) ≠ 0 := by
  simp only [divisorSupport, Finset.mem_biUnion, Finset.mem_union,
    Divisor.mem_support_principal_iff]

/-- A place lies outside `divisorSupport hK α` exactly when every function of `α` has order zero
there. -/
theorem notMem_divisorSupport_iff (hK : IsFunctionField k K) {α : SymbolCandidate K}
    {P : Place k K} :
    P ∉ divisorSupport hK α ↔ ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0 := by
  simp

end SymbolCandidate

open SymbolCandidate

variable (k) in
/-- A **certificate** that the symbol candidate `α` has tame value one at every place of `K / k`:
a finite set of places, outside which every function of `α` has order zero, together with the
triviality of the tame value of `α`, in the units of the residue field, at each of its places.
Over a function field, a certificate exists exactly when the tame value of `α` is one everywhere
(`TauCeti.SymbolCertificate.nonempty_iff`). -/
@[ext]
structure SymbolCertificate (α : SymbolCandidate K) where
  /-- The finite set of places carrying the local data. -/
  support : Finset (Place k K)
  /-- At a place outside the support, every function of the candidate has order zero. -/
  unit_outside : ∀ P ∉ support, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0
  /-- At a place of the support, the tame value of the candidate is one. -/
  tame_eq_one : ∀ P ∈ support, tame P α = 1

namespace SymbolCertificate

variable {α : SymbolCandidate K}

/-- **A certified candidate has tame value one at every place**, not only at the places of its
support. -/
theorem tame_eq_one_everywhere (c : SymbolCertificate k α) (P : Place k K) : tame P α = 1 := by
  by_cases hP : P ∈ c.support
  · exact c.tame_eq_one P hP
  · exact tame_of_forall_ord_eq_zero P (c.unit_outside P hP)

/-- **The support of a certificate contains every zero and pole** of the functions of the
candidate. -/
theorem divisorSupport_subset (hK : IsFunctionField k K) (c : SymbolCertificate k α) :
    divisorSupport hK α ⊆ c.support := fun P ↦
  not_imp_not.1 fun hP ↦ (notMem_divisorSupport_iff hK).2 (c.unit_outside P hP)

/-- A candidate with a nontrivial tame value at some place has no certificate. -/
theorem isEmpty_of_tame_ne_one {P : Place k K} (h : tame P α ≠ 1) :
    IsEmpty (SymbolCertificate k α) :=
  ⟨fun c ↦ h (c.tame_eq_one_everywhere P)⟩

/-- The certificate of a candidate whose tame value is one at every place, supported on the zeros
and poles of its functions. -/
noncomputable def ofForallTameEqOne (hK : IsFunctionField k K)
    (h : ∀ P : Place k K, tame P α = 1) : SymbolCertificate k α where
  support := divisorSupport hK α
  unit_outside _ hP := (notMem_divisorSupport_iff hK).1 hP
  tame_eq_one P _ := h P

/-- The certificate `ofForallTameEqOne` is supported on the zeros and poles of the functions of the
candidate. -/
@[simp]
theorem ofForallTameEqOne_support (hK : IsFunctionField k K)
    (h : ∀ P : Place k K, tame P α = 1) :
    (ofForallTameEqOne hK h).support = divisorSupport hK α :=
  (rfl)

/-- **Over a function field, a candidate has a certificate if and only if its tame value is one at
every place.** Then `TauCeti.SymbolCertificate.ofForallTameEqOne` is a certificate supported on the
zeros and poles of the functions of the candidate, the smallest possible support
(`TauCeti.SymbolCertificate.divisorSupport_subset`). -/
theorem nonempty_iff (hK : IsFunctionField k K) :
    Nonempty (SymbolCertificate k α) ↔ ∀ P : Place k K, tame P α = 1 :=
  ⟨fun ⟨c⟩ ↦ c.tame_eq_one_everywhere, fun h ↦ ⟨ofForallTameEqOne hK h⟩⟩

/-- The certificate with empty support of a candidate whose functions have order zero at every
place: for instance the zero candidate, or a symbol `{c, d}` of constants `c, d ∈ kˣ`. -/
def ofForallOrdEqZero
    (h : ∀ P : Place k K, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0) :
    SymbolCertificate k α where
  support := ∅
  unit_outside P _ := h P
  tame_eq_one P hP := (Finset.notMem_empty P hP).elim

/-- The certificate `ofForallOrdEqZero` has empty support. -/
@[simp]
theorem ofForallOrdEqZero_support
    (h : ∀ P : Place k K, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0) :
    (ofForallOrdEqZero (k := k) h).support = ∅ :=
  (rfl)

/-- **Transport of certificates along an isomorphism** `e : K ≃ₐ[k] K'` of function fields: a
certificate for `∑ n_{(f, g)} {f, g}` gives one for `∑ n_{(f, g)} {e f, e g}`, supported on the
transported places. -/
def map {K' : Type*} [Field K'] [Algebra k K'] (e : K ≃ₐ[k] K') (c : SymbolCertificate k α) :
    SymbolCertificate k (SymbolCandidate.map (e : K →* K') α) where
  support := c.support.map (Place.mapEquiv e).toEmbedding
  unit_outside P hP fg hfg := by
    classical
    obtain ⟨P, rfl⟩ := (Place.mapEquiv e).surjective P
    rw [SymbolCandidate.map_apply] at hfg
    obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hfg)
    simpa using c.unit_outside P (by simpa using hP) xy hxy
  tame_eq_one P hP := by
    obtain ⟨P, rfl⟩ := (Place.mapEquiv e).surjective P
    rw [Place.mapEquiv_apply, SymbolCandidate.tame_map, c.tame_eq_one_everywhere, map_one]

/-- The support of the transported certificate consists of the transported places. -/
@[simp]
theorem map_support {K' : Type*} [Field K'] [Algebra k K'] (e : K ≃ₐ[k] K')
    (c : SymbolCertificate k α) :
    (c.map e).support = c.support.map (Place.mapEquiv e).toEmbedding :=
  (rfl)

/-- **The class of a certified candidate lies in the kernel of the tame symbol**: for every place
`P` and `t` of order one at `P`, the residue `∂_P : K₂ᴹ(K) → K₁ᴹ(K_P)` kills the class of the
candidate. -/
theorem milnorResidue_toK2_eq_zero (c : SymbolCertificate k α) (P : Place k K) {t : Kˣ}
    (ht : P.ord (t : K) = 1) :
    P.valuation.milnorResidue t (by rwa [Place.ord_valuation]) (toK2 α) = 0 :=
  (milnorResidue_toK2_eq_zero_iff P ht α).2 (c.tame_eq_one_everywhere P)

end SymbolCertificate

end TauCeti
