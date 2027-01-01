/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum
public import TauCeti.NumberTheory.WeilNumber.GradedPure
public import TauCeti.RepresentationTheory.Exp.Monodromy
public import TauCeti.RingTheory.Nilpotent.Log
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Weight–monodromy purity relative to a local monodromy datum

Let `D` be a local monodromy datum on a profinite group `H`: an inertia subgroup `I`, a tame
character `t : I → ℚ_ℓ`, an integer `q ≥ 2` and a Frobenius coset, with `t(Φ σ Φ⁻¹) = q⁻¹ t(σ)`
for `Φ` Frobenius. Let `ρ` be a representation of `H` on a finite-dimensional vector space `V`
over a field `E` over `ℚ_ℓ`.

A *monodromy operator* of `ρ` for `D` is a nilpotent endomorphism `N` of `V` such that some open
subgroup of inertia acts through `σ ↦ exp(t(σ) N)`. By Grothendieck's monodromy theorem every
continuous `ℓ`-adic representation of the Galois group of a local field has one for the standard
datum. The representation `ρ` is *weight–monodromy pure of weight `w`* if it has a monodromy
operator `N` such that, for every Frobenius element `Φ`, every eigenvalue of `ρ(Φ)` on the
graded piece `gr_j` of the monodromy filtration of `N`, centred at `0`, is a Weil `q`-number of
weight `w + j`. For the Galois group of a local field and its standard datum this is the
conclusion of the weight–monodromy conjecture; relative to an arbitrary datum, the inertia and
the tame character need not come from a discretely valued field.

The exponential `IsNilpotent.exp` of an endomorphism of `V` uses a `ℚ`-module structure on `V`,
which is assumed as `[Module ℚ V]`; such a structure is unique when it exists.

The definition determines an actual operator and graded action: the monodromy operator is unique
(`IsMonodromyOperator.unique`), because a value `a = t(σ) ≠ 0` on the common open subgroup
recovers `N` as `a⁻¹ log ρ(σ)`, and the twist of the tame character forces
`ρ(Φ) N ρ(Φ)⁻¹ = q⁻¹ N` (`IsMonodromyOperator.conj_frobenius`), so `ρ(Φ)` preserves the
monodromy filtration. Rescaling the tame character by `c` replaces `N` by `c⁻¹ N`, which has the
same monodromy filtration, so purity does not depend on the normalization of the tame character;
this is the special case of transport along an isomorphism of data proved in
`TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Transport`.

## Main definitions

* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator D ρ N`: `N` is nilpotent and an open subgroup
  of inertia acts through `exp(t(σ) N)`.
* `TauCeti.LocalMonodromyDatum.IsWeightMonodromyPure D ρ w`: `ρ` has a monodromy operator `N`, and
  every Frobenius element is pure of weight `w + j` on the `j`-th graded piece of the monodromy
  filtration of `N`.

## Main results

* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.unique`: the monodromy operator is unique.
* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.conj_of_coe_eq_frobClass_pow`,
  `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.conj_frobenius`: `ρ(x) N ρ(x)⁻¹ = q⁻ⁿ N` for
  `x` in the `n`-th power of the Frobenius class, and `ρ(Φ) N ρ(Φ)⁻¹ = q⁻¹ N` for every Frobenius
  element `Φ`.
* `TauCeti.LocalMonodromyDatum.IsMonodromyOperator.monodromyFiltration_le_comap`: Frobenius elements
  preserve the monodromy filtration.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_iff_of_isMonodromyOperator`: purity may be
  tested on any monodromy operator.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_of_subsingleton`: the zero representation is
  pure of every weight.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_iff_of_isMonodromyOperator_zero`: when an open
  subgroup of inertia acts trivially, purity of weight `w` means that every Frobenius element is
  pure of weight `w`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9: Proposition 9.1,
  Definition/Proposition 9.2 and Conjecture 9.3.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6 and §1.7.
-/

public section

noncomputable section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H] (D : LocalMonodromyDatum ℓ H)
  {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]
  (ρ : Representation E H V)

/-- `N` is a **monodromy operator** of the representation `ρ` for the local monodromy datum `D`:
`N` is nilpotent and some open subgroup of inertia acts through `σ ↦ exp(t(σ) N)`, where `t` is
the tame character of `D`. This is `Representation.HasExpMonodromy` for the restriction of `ρ` to
inertia. The operator is unique when it exists (`IsMonodromyOperator.unique`). -/
abbrev IsMonodromyOperator (N : End E V) : Prop :=
  Representation.HasExpMonodromy (ρ.comp D.inertia.subtype)
    (fun σ ↦ algebraMap ℚ_[ℓ] E (D.tame σ).toAdd) N

variable {D ρ} {N N' : End E V}

/-- An open subgroup of inertia acts through `σ ↦ exp(t(σ) N)`. -/
theorem IsMonodromyOperator.exists_isOpen (h : D.IsMonodromyOperator ρ N) :
    ∃ U : Subgroup D.inertia, IsOpen (U : Set D.inertia) ∧
      ∀ σ ∈ U, ρ σ = IsNilpotent.exp (algebraMap ℚ_[ℓ] E (D.tame σ).toAdd • N) :=
  Representation.HasExpMonodromy.exists_isOpen h

/-- On the open subgroup of inertia where `ρ(σ) = exp(t(σ) N)`, the logarithm of `ρ(σ)` is
`t(σ) N`. -/
theorem IsMonodromyOperator.exists_isOpen_log (h : D.IsMonodromyOperator ρ N) :
    ∃ U : Subgroup D.inertia, IsOpen (U : Set D.inertia) ∧
      ∀ σ ∈ U, IsNilpotent.log (ρ σ) = algebraMap ℚ_[ℓ] E (D.tame σ).toAdd • N := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] E).injective
  obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
  exact ⟨U, hU, fun σ hσ ↦ by rw [hρ σ hσ, IsNilpotent.log_exp (h.isNilpotent.smul _)]⟩

/-- **The monodromy operator is unique**: two monodromy operators, possibly defined on different
open subgroups of inertia, agree. -/
theorem IsMonodromyOperator.unique (h : D.IsMonodromyOperator ρ N)
    (h' : D.IsMonodromyOperator ρ N') : N = N' :=
  Representation.HasExpMonodromy.unique h h' fun U hU ↦
    (D.exists_algebraMap_tame_ne_zero_of_isOpen U hU).imp fun _ hσ ↦ ⟨hσ.1, hσ.2.isUnit⟩

/-- **Elements over a power of Frobenius scale the monodromy operator**: `ρ(x) N ρ(x)⁻¹ = q⁻ⁿ N`
for every `x` in the class `frobClass ^ n`. For `n = 0`, inertia commutes with `N`. -/
theorem IsMonodromyOperator.conj_of_coe_eq_frobClass_pow (h : D.IsMonodromyOperator ρ N) {x : H}
    {n : ℕ} (hx : (x : H ⧸ D.inertia) = D.frobClass ^ n) :
    ρ x * N * ρ x⁻¹ = ((D.q : E) ^ n)⁻¹ • N := by
  -- `ρ(x)` intertwines `ρ` on inertia with its conjugate by `x`, and conjugation by `x` scales the
  -- tame character by `q⁻ⁿ`.
  have hN : ρ x ∘ₗ N = (((D.q : E) ^ n)⁻¹ • N) ∘ₗ ρ x := by
    refine Representation.HasExpMonodromy.comp_eq_smul_comp h h
      (φ := (MulAut.conjNormal x : MulAut D.inertia).toMonoidHom)
      (ContinuousAut.continuous_mulAut_conjNormal x) (fun σ ↦ ?_) fun U hU ↦ ?_
    · simp [← Module.End.mul_eq_comp, ← map_mul]
    · obtain ⟨σ, hσ, ha⟩ := D.exists_algebraMap_tame_ne_zero_of_isOpen (E := E) U hU
      refine ⟨σ, hσ, ha.isUnit, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, D.tame_conj_of_coe_eq_frobClass_pow hx σ, map_mul,
        map_inv₀, map_pow, map_natCast]
  rw [Module.End.mul_eq_comp (ρ x) N, hN, ← Module.End.mul_eq_comp, mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, mul_one]

/-- **Frobenius twists the monodromy operator by `q⁻¹`**: `ρ(Φ) N ρ(Φ)⁻¹ = q⁻¹ N` for every
Frobenius element `Φ`. -/
theorem IsMonodromyOperator.conj_frobenius (h : D.IsMonodromyOperator ρ N) {Φ : H}
    (hΦ : Φ ∈ D.frobenius) : ρ Φ * N * ρ Φ⁻¹ = (D.q : E)⁻¹ • N := by
  simpa using h.conj_of_coe_eq_frobClass_pow (n := 1) (by simpa using hΦ)

/-- The commutation relation `N ρ(Φ) = q ρ(Φ) N` of the monodromy operator with a Frobenius
element `Φ`. -/
theorem IsMonodromyOperator.mul_frobenius (h : D.IsMonodromyOperator ρ N) {Φ : H}
    (hΦ : Φ ∈ D.frobenius) : N * ρ Φ = (D.q : E) • (ρ Φ * N) := by
  have hq : (D.q : E) ≠ 0 := D.natCast_q_ne_zero
  have h' := congrArg (· * ρ Φ) (h.conj_frobenius hΦ)
  simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, smul_mul_assoc] at h'
  rw [h', smul_smul, mul_inv_cancel₀ hq, one_smul]

/-- Elements over a power of Frobenius, in particular inertia, preserve the monodromy filtration of
the monodromy operator. -/
theorem IsMonodromyOperator.monodromyFiltration_le_comap_of_coe_eq_frobClass_pow
    (h : D.IsMonodromyOperator ρ N) {x : H} {n : ℕ}
    (hx : (x : H ⧸ D.inertia) = D.frobClass ^ n) (a : ℤ) :
    N.monodromyFiltration a ≤ (N.monodromyFiltration a).comap (ρ x) := by
  have hq : ((D.q : E) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n D.natCast_q_ne_zero)
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits x)
  have he : e.conj N = ((D.q : E) ^ n)⁻¹ • N := by
    rw [← h.conj_of_coe_eq_frobClass_pow hx]
    ext v
    simp [e, LinearEquiv.conj_apply_apply, ← LinearEquiv.coe_inv,
      ← LinearMap.GeneralLinearGroup.toLinearEquiv_inv, ← map_inv]
  rw [← Submodule.map_le_iff_le_comap]
  exact (N.map_monodromyFiltration_of_conj_eq_smul e hq he a).le

/-- **Frobenius elements preserve the monodromy filtration** of the monodromy operator. -/
theorem IsMonodromyOperator.monodromyFiltration_le_comap (h : D.IsMonodromyOperator ρ N)
    {Φ : H} (hΦ : Φ ∈ D.frobenius) (a : ℤ) :
    N.monodromyFiltration a ≤ (N.monodromyFiltration a).comap (ρ Φ) :=
  h.monodromyFiltration_le_comap_of_coe_eq_frobClass_pow (n := 1) (by simpa using hΦ) a

/-- The zero endomorphism is a monodromy operator exactly when an open subgroup of inertia acts
trivially. -/
theorem isMonodromyOperator_zero_iff :
    D.IsMonodromyOperator ρ 0 ↔
      ∃ U : Subgroup D.inertia, IsOpen (U : Set D.inertia) ∧ ∀ σ ∈ U, ρ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU, hρ⟩ ↦ ⟨IsNilpotent.zero, U, hU, fun σ hσ ↦ ?_⟩⟩
  · obtain ⟨U, hU, hρ⟩ := h.exists_isOpen
    exact ⟨U, hU, fun σ hσ ↦ by rw [hρ σ hσ, smul_zero, IsNilpotent.exp_zero]⟩
  · rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hρ σ hσ, smul_zero, IsNilpotent.exp_zero]

/-- Every endomorphism of the zero space is a monodromy operator. -/
@[simp]
theorem isMonodromyOperator_of_subsingleton [Subsingleton V] : D.IsMonodromyOperator ρ N :=
  ⟨⟨1, Subsingleton.elim _ _⟩, ⊤, isOpen_univ, fun _ _ ↦ Subsingleton.elim _ _⟩

variable (D ρ)

/-- `ρ` is **weight–monodromy pure of weight `w`** relative to the local monodromy datum `D` if it
has a monodromy operator `N` and, for every Frobenius element `Φ` and every `j`, every eigenvalue
of `ρ(Φ)` on the graded piece `gr_j` of the monodromy filtration of `N` is a Weil `q`-number of
weight `w + j`. The operator `N` is unique (`IsMonodromyOperator.unique`), so purity may be tested
on any monodromy operator (`isWeightMonodromyPure_iff_of_isMonodromyOperator`). -/
def IsWeightMonodromyPure [CharZero E] [FiniteDimensional E V] (w : ℤ) : Prop :=
  ∃ N : End E V, D.IsMonodromyOperator ρ N ∧
    ∀ Φ ∈ D.frobenius, IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ)

variable {D ρ} [CharZero E] [FiniteDimensional E V] {w : ℤ}

/-- Unfolding weight–monodromy purity: `ρ` has a monodromy operator `N` such that every Frobenius
element is pure of weight `w + j` on the `j`-th graded piece of the monodromy filtration of `N`. -/
theorem isWeightMonodromyPure_iff :
    D.IsWeightMonodromyPure ρ w ↔ ∃ N : End E V, D.IsMonodromyOperator ρ N ∧
      ∀ Φ ∈ D.frobenius, IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) :=
  Iff.rfl

/-- Purity may be tested on any monodromy operator. -/
theorem isWeightMonodromyPure_iff_of_isMonodromyOperator (hN : D.IsMonodromyOperator ρ N) :
    D.IsWeightMonodromyPure ρ w ↔
      ∀ Φ ∈ D.frobenius, IsGradedPure (D.q : ℝ) w N.monodromyFiltration (ρ Φ) :=
  ⟨fun ⟨_, hN', h⟩ ↦ hN'.unique hN ▸ h, fun h ↦ ⟨N, hN, h⟩⟩

/-- The zero representation is pure of every weight. -/
@[simp]
theorem isWeightMonodromyPure_of_subsingleton [Subsingleton V] : D.IsWeightMonodromyPure ρ w :=
  ⟨0, isMonodromyOperator_of_subsingleton, fun _ _ ↦ isGradedPure_of_subsingleton⟩

/-- If an open subgroup of inertia acts trivially, the monodromy operator is zero, its monodromy
filtration is concentrated in degree `0`, and purity of weight `w` means that every Frobenius
element is pure of weight `w`: all its eigenvalues are Weil `q`-numbers of weight `w`. -/
theorem isWeightMonodromyPure_iff_of_isMonodromyOperator_zero
    (h0 : D.IsMonodromyOperator ρ 0) :
    D.IsWeightMonodromyPure ρ w ↔ ∀ Φ ∈ D.frobenius, IsPure (D.q : ℝ) w (ρ Φ) := by
  rw [isWeightMonodromyPure_iff_of_isMonodromyOperator h0]
  refine forall₂_congr fun Φ _ ↦ ?_
  rw [isGradedPure_iff_isPure_of_eq_bot_of_eq_top
    (fun a ha ↦ Module.End.monodromyFiltration_zero_eq_bot_of_neg ha)
    (fun a ha ↦ Module.End.monodromyFiltration_zero_eq_top_of_nonneg ha), add_zero]

end LocalMonodromyDatum

end TauCeti
