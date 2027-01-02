/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.MarkedModel.TameKernel
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# Integral certificates for symbol candidates on a curve

Let `O` be a Dedekind domain with fraction field `F`, for instance the ring of integers of a number
field, let `C` be a curve over `F`, and let `M` be a regular proper model of `C` over `O`
(`TauCeti.RegularProperModel`). A class in `K₂` of the function field of `C` has a tame symbol at
every codimension-one point of the model: the closed points of the generic fibre `C`, and the
generic points of the irreducible components of the closed fibres. A certificate
(`TauCeti.SymbolCertificate`) of a symbol candidate `α = ∑ n_{(f, g)} {f, g}` controls the first.
An **integral certificate** (`TauCeti.IntegralCertificate M α`) controls all of them with finite
data: it adds a finite set of maximal ideals `p` of `O`, outside which the fibre of the model is
smooth and irreducible and every function of `α` has order zero along it, and at which the tame
symbol of `α` is trivial at the generic point of each component of the fibre.

The vertical condition is triviality in the unit group of the function field of the component, not
only up to torsion.

## Main definitions

* `TauCeti.IntegralCertificate M α`: integral certificates for `α` relative to the model `M`.
  Forgetting the vertical data is the projection `IntegralCertificate.toSymbolCertificate`.
* `TauCeti.IntegralCertificate.enlargePrimes`: the certificate with a larger set of primes.
* `TauCeti.IntegralCertificate.ofUnits`: the certificate of a symbol `n {c, d}` of units of `O`.
* `TauCeti.IntegralCertificate.ofMemTameKernel`: the certificate of a candidate on a smooth
  geometrically connected curve whose class lies in the tame kernel of the model.

## Main results

* `TauCeti.IntegralCertificate.sound`: the class of an integrally certified candidate is killed by
  the tame symbol at every codimension-one point of the model.
* `TauCeti.IntegralCertificate.nonempty_iff`: on a smooth geometrically connected curve, an integral
  certificate exists exactly when the class lies in the tame kernel of the model.
* `TauCeti.RegularProperModel.mem_tameKernel_iff_exists_integralCertificate`: the tame kernel of a
  model of such a curve consists of the classes of the integrally certified candidates.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §3, Remark 3.8.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open IsDedekindDomain TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate

namespace TauCeti

universe u

variable {O F : Type u} [CommRing O] [IsDedekindDomain O] [Field F] [Algebra O F]
  [IsFractionRing O F] {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of F))]

/-- An **integral certificate** for a symbol candidate `α` on the function field of `C`, relative to
a regular proper model `M` of `C` over a Dedekind domain `O` with fraction field `F`. It consists of
a certificate for `α` over `F`, which controls the tame symbols at the points of the generic fibre,
and of a finite set `primes` of maximal ideals of `O` such that

* over a maximal ideal outside `primes` the fibre of the model is smooth and irreducible, and every
  function of `α` has order zero along it;
* over a maximal ideal in `primes` the tame symbol of `α` is trivial at the generic point of every
  irreducible component of the fibre.

The generic points of the components of the closed fibres are the codimension-one points of the
model lying over the maximal ideals of `O`
(`TauCeti.RegularProperModel.coheight_eq_one_iff_isFiberGenericPoint`). -/
@[ext]
structure IntegralCertificate (M : RegularProperModel O F C (C ↘ Spec (.of F)))
    (α : SymbolCandidate C.functionField) extends SymbolCertificate F α where
  /-- The finite set of maximal ideals of the base carrying the vertical data. -/
  primes : Finset (HeightOneSpectrum O)
  /-- The fibre over a maximal ideal outside the finite set is smooth. -/
  smooth_fiber : ∀ p ∉ primes, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩)
  /-- The fibre over a maximal ideal outside the finite set is irreducible. -/
  irreducibleSpace_fiber : ∀ p ∉ primes, IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)
  /-- Every function of the candidate has order zero along the fibre over a maximal ideal outside
  the finite set. -/
  ord_eq_zero : ∀ p ∉ primes, ∀ y : CodimensionOnePoint M.X, (M.toBase y).asIdeal = p.asIdeal →
    ∀ fg ∈ α.support, M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y = 0 ∧
      M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y = 0
  /-- The tame symbol of the candidate is trivial at the generic point of every component of the
  fibre over a maximal ideal of the finite set. -/
  tameHom_eq_zero : ∀ p ∈ primes, ∀ y : CodimensionOnePoint M.X,
    (M.toBase y).asIdeal = p.asIdeal → M.tameHom y (toK2 α) = 0

namespace RegularProperModel

variable [Smooth (C ↘ Spec (.of F))] [GeometricallyConnected (C ↘ Spec (.of F))]

/-- The maximal ideals whose fibre is not smooth and irreducible, or contains a codimension-one
point at which some function of the candidate has nonzero order, are finite in number. -/
theorem finite_setOf_not_smooth_and_irreducibleSpace_or_exists_ord_ne_zero
    (M : RegularProperModel O F C (C ↘ Spec (.of F))) (α : SymbolCandidate C.functionField) :
    {p : HeightOneSpectrum O |
      ¬ (Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
        IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) ∨
      ∃ fg ∈ α.support, ∃ y : CodimensionOnePoint M.X, (M.toBase y).asIdeal = p.asIdeal ∧
        (M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y ≠ 0 ∨
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y ≠ 0)}.Finite := by
  refine (M.finite_setOf_not_smooth_and_irreducibleSpace_fiber.union
    (α.support.finite_toSet.biUnion fun fg _ ↦ (M.finite_setOf_exists_ord_ne_zero fg.1).union
      (M.finite_setOf_exists_ord_ne_zero fg.2))).subset ?_
  rintro p (hp | ⟨fg, hfg, y, hy, h | h⟩)
  · exact .inl hp
  · exact .inr (Set.mem_biUnion hfg (.inl ⟨y, hy, h⟩))
  · exact .inr (Set.mem_biUnion hfg (.inr ⟨y, hy, h⟩))

end RegularProperModel

namespace IntegralCertificate

variable {M : RegularProperModel O F C (C ↘ Spec (.of F))} {α : SymbolCandidate C.functionField}

/-- **Soundness of integral certificates.** The class of an integrally certified candidate is killed
by the tame symbol at every codimension-one point of the model: at those of the generic fibre by
the horizontal certificate, and at the generic points of the components of the closed fibres by the
vertical data. -/
theorem sound (c : IntegralCertificate M α) (y : CodimensionOnePoint M.X) :
    M.tameHom y (toK2 α) = 0 := by
  refine M.mem_tameKernel_iff.1
    (RegularProperModel.mem_tameKernel_of_mem_tameKernel_functionField_of_forall_tameHom_eq_zero
      c.toSymbolCertificate.toK2_mem_tameKernel fun p y hp ↦ ?_) y
  by_cases hpS : p ∈ c.primes
  · exact c.tameHom_eq_zero p hpS y hp
  · exact M.tameHom_toK2_eq_zero_of_forall_ord_eq_zero (c.ord_eq_zero p hpS y hp)

/-- **The class of an integrally certified candidate lies in the tame kernel of the model.** -/
theorem toK2_mem_tameKernel (c : IntegralCertificate M α) : toK2 α ∈ M.tameKernel :=
  M.mem_tameKernel_iff.2 c.sound

/-- An integral certificate with its set of primes enlarged to a finite set `S`. The tame symbols
at the added primes are trivial because the functions of the candidate have order zero there. -/
def enlargePrimes (c : IntegralCertificate M α) {S : Finset (HeightOneSpectrum O)}
    (hS : c.primes ⊆ S) : IntegralCertificate M α where
  toSymbolCertificate := c.toSymbolCertificate
  primes := S
  smooth_fiber p hp := c.smooth_fiber p (mt (@hS p) hp)
  irreducibleSpace_fiber p hp := c.irreducibleSpace_fiber p (mt (@hS p) hp)
  ord_eq_zero p hp := c.ord_eq_zero p (mt (@hS p) hp)
  tameHom_eq_zero _ _ y _ := c.sound y

/-- Enlarging the set of primes keeps the horizontal certificate. -/
@[simp]
theorem enlargePrimes_toSymbolCertificate (c : IntegralCertificate M α)
    {S : Finset (HeightOneSpectrum O)} (hS : c.primes ⊆ S) :
    (c.enlargePrimes hS).toSymbolCertificate = c.toSymbolCertificate :=
  (rfl)

/-- The set of primes of `enlargePrimes`. -/
@[simp]
theorem enlargePrimes_primes (c : IntegralCertificate M α) {S : Finset (HeightOneSpectrum O)}
    (hS : c.primes ⊆ S) : (c.enlargePrimes hS).primes = S :=
  (rfl)

/-- **The primes of an integral certificate contain every prime of bad reduction of the model and
every prime along which the candidate is not a unit**: the fibre over any other maximal ideal is
smooth and irreducible, and every function of the candidate has order zero along it. In particular
the set of primes can be empty only if every closed fibre is smooth and irreducible. By
`TauCeti.IntegralCertificate.mem_ofMemTameKernel_primes`, the certificate
`TauCeti.IntegralCertificate.ofMemTameKernel` has no primes besides these. -/
theorem mem_primes_of_not_smooth_and_irreducibleSpace_or_exists_ord_ne_zero
    (c : IntegralCertificate M α) {p : HeightOneSpectrum O}
    (hp : ¬ (Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
        IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) ∨
      ∃ fg ∈ α.support, ∃ y : CodimensionOnePoint M.X, (M.toBase y).asIdeal = p.asIdeal ∧
        (M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y ≠ 0 ∨
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y ≠ 0)) : p ∈ c.primes := by
  by_contra h
  obtain hp | ⟨fg, hfg, y, hy, hord⟩ := hp
  · exact hp ⟨c.smooth_fiber p h, c.irreducibleSpace_fiber p h⟩
  · have h0 := c.ord_eq_zero p h y hy fg hfg
    exact hord.elim (· h0.1) (· h0.2)

/-- The integral certificate of a candidate `α` whose functions have order zero at every place of
the function field and along every closed fibre: the horizontal support is empty, and the set of
primes may be any finite set containing those whose fibre is not smooth and irreducible. For a
symbol of units of the base see `TauCeti.IntegralCertificate.ofUnits`. -/
noncomputable def ofForallOrdEqZero
    (hF : ∀ P : Place F C.functionField, ∀ fg ∈ α.support,
      P.ord (fg.1 : C.functionField) = 0 ∧ P.ord (fg.2 : C.functionField) = 0)
    (hM : ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal → ∀ fg ∈ α.support,
        M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y = 0 ∧
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y = 0)
    (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    IntegralCertificate M α where
  toSymbolCertificate := .ofForallOrdEqZero hF
  primes := S
  smooth_fiber p hp := (hS p hp).1
  irreducibleSpace_fiber p hp := (hS p hp).2
  ord_eq_zero p _ := hM p
  tameHom_eq_zero p _ y hy := M.tameHom_toK2_eq_zero_of_forall_ord_eq_zero (hM p y hy)

/-- The certificate `ofForallOrdEqZero` has empty horizontal support. -/
@[simp]
theorem ofForallOrdEqZero_support
    (hF : ∀ P : Place F C.functionField, ∀ fg ∈ α.support,
      P.ord (fg.1 : C.functionField) = 0 ∧ P.ord (fg.2 : C.functionField) = 0)
    (hM : ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal → ∀ fg ∈ α.support,
        M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y = 0 ∧
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y = 0)
    (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    (ofForallOrdEqZero hF hM S hS).support = ∅ :=
  SymbolCertificate.ofForallOrdEqZero_support hF

/-- The set of primes of the certificate `ofForallOrdEqZero`. -/
@[simp]
theorem ofForallOrdEqZero_primes
    (hF : ∀ P : Place F C.functionField, ∀ fg ∈ α.support,
      P.ord (fg.1 : C.functionField) = 0 ∧ P.ord (fg.2 : C.functionField) = 0)
    (hM : ∀ p : HeightOneSpectrum O, ∀ y : CodimensionOnePoint M.X,
      (M.toBase y).asIdeal = p.asIdeal → ∀ fg ∈ α.support,
        M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y = 0 ∧
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y = 0)
    (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    (ofForallOrdEqZero hF hM S hS).primes = S :=
  (rfl)

variable (M) in
/-- **The integral certificate of a symbol of units of the base.** For `c, d ∈ Oˣ` the candidate
`n {c, d}` has an integral certificate with empty horizontal support, whose set of primes may be any
finite set containing those whose fibre is not smooth and irreducible. -/
noncomputable def ofUnits (c d : Oˣ) (n : ℤ) (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    IntegralCertificate M (Finsupp.single
      (Units.map ((algebraMap F C.functionField).comp (algebraMap O F) : O →* C.functionField) c,
        Units.map ((algebraMap F C.functionField).comp (algebraMap O F) : O →* C.functionField) d)
      n) :=
  have hsupp {fg : C.functionFieldˣ × C.functionFieldˣ} {x : C.functionFieldˣ × C.functionFieldˣ}
      (h : fg ∈ (Finsupp.single x n).support) : fg = x :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  ofForallOrdEqZero (fun P fg hfg ↦ by
      obtain rfl := hsupp hfg
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply, Place.ord_algebraMap,
        and_self])
    (fun _ y _ fg hfg ↦ by
      obtain rfl := hsupp hfg
      simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply,
        RegularProperModel.ord_functionFieldEquiv_algebraMap_units, and_self]) S hS

/-- The certificate `ofUnits` has empty horizontal support. -/
@[simp]
theorem ofUnits_support (c d : Oˣ) (n : ℤ) (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    (ofUnits M c d n S hS).support = ∅ := by
  rw [ofUnits, ofForallOrdEqZero_support]

/-- The set of primes of the certificate `ofUnits`. -/
@[simp]
theorem ofUnits_primes (c d : Oˣ) (n : ℤ) (S : Finset (HeightOneSpectrum O))
    (hS : ∀ p ∉ S, Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
      IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) :
    (ofUnits M c d n S hS).primes = S :=
  (rfl)

section Smooth

variable [Smooth (C ↘ Spec (.of F))] [GeometricallyConnected (C ↘ Spec (.of F))]

/-- The integral certificate of a candidate on a smooth geometrically connected curve whose class
lies in the tame kernel of the model. Its horizontal support consists of the zeros and poles of the
functions of the candidate, and its primes are those whose fibre is not smooth and irreducible,
together with those along whose fibre some function of the candidate has a zero or a pole. -/
noncomputable def ofMemTameKernel (hC : topologicalKrullDim C = 1) (hα : toK2 α ∈ M.tameKernel) :
    IntegralCertificate M α where
  toSymbolCertificate := .ofForallTameEqOne ((isFunctionField_functionField_iff F).2 hC)
    (toK2_mem_tameKernel_iff.1 (M.tameKernel_le_tameKernel_functionField
      (fun x ↦ by exact_mod_cast hC ▸ coheight_le_topologicalKrullDim x) hα))
  primes := (M.finite_setOf_not_smooth_and_irreducibleSpace_or_exists_ord_ne_zero α).toFinset
  smooth_fiber p hp := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hp
    exact hp.1.1
  irreducibleSpace_fiber p hp := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hp
    exact hp.1.2
  ord_eq_zero p hp y hy fg hfg := by
    by_contra h
    refine hp ((M.finite_setOf_not_smooth_and_irreducibleSpace_or_exists_ord_ne_zero
      α).mem_toFinset.2 (.inr ⟨fg, hfg, y, hy, ?_⟩))
    rwa [← not_and_or]
  tameHom_eq_zero _ _ y _ := M.mem_tameKernel_iff.1 hα y

/-- The horizontal part of `ofMemTameKernel` is the certificate supported on the zeros and poles of
the functions of the candidate. -/
@[simp]
theorem ofMemTameKernel_support (hC : topologicalKrullDim C = 1) (hα : toK2 α ∈ M.tameKernel) :
    (ofMemTameKernel hC hα).support =
      divisorSupport ((isFunctionField_functionField_iff F).2 hC) α :=
  SymbolCertificate.ofForallTameEqOne_support ..

/-- A maximal ideal is one of the primes of `ofMemTameKernel` exactly when its fibre is not smooth
and irreducible or some function of the candidate has nonzero order along it. -/
@[simp]
theorem mem_ofMemTameKernel_primes (hC : topologicalKrullDim C = 1) (hα : toK2 α ∈ M.tameKernel)
    {p : HeightOneSpectrum O} :
    p ∈ (ofMemTameKernel hC hα).primes ↔
      ¬ (Smooth (M.toBase.fiberToSpecResidueField ⟨p.asIdeal, p.isPrime⟩) ∧
        IrreducibleSpace (M.toBase.fiber ⟨p.asIdeal, p.isPrime⟩)) ∨
      ∃ fg ∈ α.support, ∃ y : CodimensionOnePoint M.X, (M.toBase y).asIdeal = p.asIdeal ∧
        (M.X.ord (M.functionFieldEquiv (fg.1 : C.functionField)) y ≠ 0 ∨
          M.X.ord (M.functionFieldEquiv (fg.2 : C.functionField)) y ≠ 0) :=
  (M.finite_setOf_not_smooth_and_irreducibleSpace_or_exists_ord_ne_zero α).mem_toFinset

/-- **Existence of integral certificates.** On a smooth geometrically connected curve, a symbol
candidate has an integral certificate relative to a regular proper model if and only if its class
lies in the tame kernel of the model. -/
theorem nonempty_iff (hC : topologicalKrullDim C = 1) :
    Nonempty (IntegralCertificate M α) ↔ toK2 α ∈ M.tameKernel :=
  ⟨fun ⟨c⟩ ↦ c.toK2_mem_tameKernel, fun h ↦ ⟨ofMemTameKernel hC h⟩⟩

end Smooth

end IntegralCertificate

namespace RegularProperModel

variable [Smooth (C ↘ Spec (.of F))] [GeometricallyConnected (C ↘ Spec (.of F))]
  (M : RegularProperModel O F C (C ↘ Spec (.of F)))

/-- **The tame kernel of a model of a smooth geometrically connected curve consists of the classes
of the integrally certified candidates.** -/
theorem mem_tameKernel_iff_exists_integralCertificate (hC : topologicalKrullDim C = 1)
    {x : MilnorK.degree C.functionField 2} :
    x ∈ M.tameKernel ↔
      ∃ α : SymbolCandidate C.functionField, toK2 α = x ∧ Nonempty (IntegralCertificate M α) := by
  simp only [IntegralCertificate.nonempty_iff hC]
  refine ⟨fun hx ↦ ?_, fun ⟨_, h, hα⟩ ↦ h ▸ hα⟩
  obtain ⟨α, rfl⟩ := toK2_surjective x
  exact ⟨α, rfl, hx⟩

end RegularProperModel

end TauCeti
