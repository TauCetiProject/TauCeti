/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedTensor
import TauCeti.RepresentationTheory.Tensor.Restricted.Flath

/-!
# Flath's theorem for the finite adelic points of an affine group

Let `R` be a Dedekind domain with fraction field `K` whose completed local rings `𝒪_v` are compact,
for instance the ring of integers of a number field, and let `G = Spec H` be an affine group of
finite type over `K`. Let `τ` be an irreducible admissible representation of the group
`G(𝔸_{K,f})` of finite adelic points over an algebraically closed field `k` of characteristic zero.
This file defines the local factor of `τ` at a finite place `v`, a representation of `G(K_v)`, and
proves Flath's theorem: `τ` is the restricted tensor product of its local factors.

The local factors are irreducible and admissible, and for almost all `v` the vectors fixed by the
integral points `𝓗(𝒪_v)` of an integral model `𝓗` of `G` form a line. They are unique up to
equivalence, and they determine `τ` up to equivalence. A subgroup of `G(K_v)` fixes a nonzero vector
of the local factor at `v` exactly when it fixes a nonzero vector of `τ`.

The group `G` need not be reductive, and no property of the Hecke algebras of `G(K_v)` with respect
to `𝓗(𝒪_v)` is assumed: that almost all the spaces of fixed vectors are lines follows from the
admissibility of `τ`. The field `k` has to be algebraically closed for `τ` to be the restricted
tensor product of its local factors, and for the results which depend on this. The local factors are
irreducible, their fixed vectors are related to those of `τ`, and they are the only possible factors
of `τ`, over every field of characteristic zero.

## Implementation notes

The local factor at `v` is generated inside `τ` by a vector which does not depend on `v`. It is
defined without reference to an integral model, a compact open subgroup or the hypotheses above.
The proofs transport the theorem for abstract restricted products
(`TauCeti.RepresentationTheory.Tensor.Restricted.Flath`), which needs a compact open subgroup of
`G(K_v)` at *every* place, along the comparison for an integral model of `G` at all places. The
statements allow a model `M` away from a finite set `S` of places, because this is where an explicit
model is usually given; there `M.level v` is the whole group `G(K_v)` for `v ∈ S`.

## Main definitions

* `TauCeti.AdelicPoints.localFactor`: the local factor at `v`, on the subspace
  `TauCeti.AdelicPoints.localFactorSpace` of `τ`, with its reference vector
  `TauCeti.AdelicPoints.localFactorRef`.
* `TauCeti.AdelicPoints.tensorEquiv`: `τ` is the restricted tensor product of its local factors.

## Main results

* `TauCeti.AdelicPoints.coe_localFactor_apply`: a finite adelic point whose local components away
  from `v` are trivial acts on the local factor at `v` through its component at `v`.
* `TauCeti.AdelicPoints.isAdmissible_localFactor`,
  `TauCeti.AdelicPoints.isIrreducible_localFactor`: the local factors are admissible and
  irreducible.
* `TauCeti.AdelicPoints.eventually_invariants_localFactor_eq_span`,
  `TauCeti.AdelicPoints.eventually_finrank_invariants_localFactor_eq_one`: almost all local factors
  are unramified.
* `TauCeti.AdelicPoints.nonempty_equiv_localFactor`: uniqueness of the local factors.
* `TauCeti.AdelicPoints.nonempty_equiv_iff_forall_nonempty_equiv_localFactor`: the local factors
  determine the representation.
* `TauCeti.AdelicPoints.invariants_localFactor_eq_bot_iff`: vectors fixed by a subgroup of
  `G(K_v)`.
* `TauCeti.AdelicPoints.exists_nonempty_equiv_restrictedTensor`: the existence of the
  factorization, without reference to a choice.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183,
  Theorems 2 and 3.
* J. R. Getz, *An introduction to automorphic representations*, §7.1 and §8, Proposition 8.6.
* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.6, for the finite adelic points as a restricted product.
-/

public section

noncomputable section

open Filter IsDedekindDomain Representation
open scoped RestrictedProduct

namespace TauCeti

open IntegralModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace AdelicPoints

variable [Algebra.FiniteType K H] {k : Type*} [Field k] {U : Type*} [AddCommGroup U] [Module k U]

variable (R K H) in
/-- A chosen integral model at all places. -/
private def model : SIntegerModel R K H ∅ :=
  (SIntegerModel.nonempty ∅).some

variable (R K H) in
/-- The comparison of the finite adelic points with the restricted product for the chosen model. -/
private def comparison :
    FiniteAdelicPoints R K H ≃ₜ* Πʳ v, [LocalPoints R K H v, (model R K H).level v] :=
  (model R K H).restrictedProductContinuousMulEquiv Set.finite_empty

variable (τ : Representation k (FiniteAdelicPoints R K H) U)

/-- A representation of the finite adelic points, as a representation of the restricted product for
the chosen model. -/
private def toProduct :
    Representation k (Πʳ v, [LocalPoints R K H v, (model R K H).level v]) U :=
  τ.comp (((comparison R K H).symm :
    Πʳ v, [LocalPoints R K H v, (model R K H).level v] ≃* FiniteAdelicPoints R K H) :
    Πʳ v, [LocalPoints R K H v, (model R K H).level v] →* FiniteAdelicPoints R K H)

private instance [IsSmooth τ] : IsSmooth (toProduct τ) :=
  (isSmooth_comp_continuousMulEquiv_iff _).2 inferInstance

private instance [IsAdmissible τ] : IsAdmissible (toProduct τ) :=
  (isAdmissible_comp_continuousMulEquiv_iff _).2 inferInstance

private instance [τ.IsIrreducible] : (toProduct τ).IsIrreducible :=
  (MulEquiv.isIrreducible_comp_equiv_iff _ _).2 inferInstance

variable [DecidableEq (HeightOneSpectrum R)]

/-! ### The local factors -/

section LocalFactor

variable (v : HeightOneSpectrum R)

/-- **The space of the local factor at `v`** of a representation `τ` of the finite adelic points:
the subspace of `τ` spanned by the translates under `G(K_v)` of a chosen vector of `τ`, which does
not depend on `v`. See `TauCeti.AdelicPoints.localFactor`. -/
def localFactorSpace : Submodule k U :=
  (Representation.localFactor (toProduct τ) v).toSubmodule

/-- **The local factor at the finite place `v`** of a representation `τ` of the finite adelic points
`G(𝔸_{K,f})`, a representation of `G(K_v)`. The action is the restriction of `τ` to the finite
adelic points with trivial components away from `v` (`TauCeti.AdelicPoints.coe_localFactor_apply`).

This is meaningful if `τ` is irreducible and admissible, over an algebraically closed field of
characteristic zero. Then `τ` is the restricted tensor product of its local factors
(`TauCeti.AdelicPoints.tensorEquiv`), and this determines them up to equivalence
(`TauCeti.AdelicPoints.nonempty_equiv_localFactor`). In general the local factors may all be `0`. -/
def localFactor : Representation k (LocalPoints R K H v) (localFactorSpace τ v) :=
  (Representation.localFactor (toProduct τ) v).toRepresentation

/-- **The reference vector of the local factor at `v`.** As a vector of `τ` it does not depend on
`v` (`TauCeti.AdelicPoints.coe_localFactorRef_eq`), and for almost all `v` it is fixed by the
integral points. -/
def localFactorRef : localFactorSpace τ v :=
  Representation.localFactorRef (toProduct τ) v

/-- The reference vectors of the local factors are the same vector of `τ`. -/
theorem coe_localFactorRef_eq (v w : HeightOneSpectrum R) :
    (localFactorRef τ v : U) = localFactorRef τ w :=
  (Representation.coe_localFactorRef (toProduct τ) v).trans
    (Representation.coe_localFactorRef (toProduct τ) w).symm

/-- A finite adelic point whose local components away from `v` are trivial acts on the local factor
at `v` through its local component at `v`. -/
theorem coe_localFactor_apply {v : HeightOneSpectrum R} {x : FiniteAdelicPoints R K H}
    (hx : ∀ w ≠ v, finiteLocalProjection R K H w x = 1) (u : localFactorSpace τ v) :
    (localFactor τ v (finiteLocalProjection R K H v x) u : U) = τ x u :=
  congrArg (fun y ↦ τ y (u : U))
    (((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
      Set.finite_empty).2 ⟨rfl, hx⟩)

/-- For almost all `v` the reference vector of the local factor at `v` is fixed by the integral
points at `v` of an integral model. -/
theorem eventually_forall_mem_level_localFactor_apply_ref_eq_self [IsSmooth τ]
    {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (hS : S.Finite) :
    ∀ᶠ v in cofinite, ∀ g ∈ M.level v,
      localFactor τ v g (localFactorRef τ v) = localFactorRef τ v := by
  filter_upwards [M.eventually_level_eq (model R K H) hS Set.finite_empty,
    eventually_forall_mem_toRepresentation_localFactor_apply_ref_eq_self (toProduct τ)]
    with v h hv g hg
  exact hv g (h ▸ hg)

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

variable (R K H) in
omit [DecidableEq (HeightOneSpectrum R)] in
private theorem isCompact_level_model (v : HeightOneSpectrum R) :
    IsCompact ((model R K H).level v : Set (LocalPoints R K H v)) :=
  (model R K H).isCompact_level v (Set.notMem_empty v)

/-- The local factors of an admissible representation are admissible. -/
instance isAdmissible_localFactor [IsAdmissible τ] : IsAdmissible (localFactor τ v) :=
  Representation.isAdmissible_localFactor (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) v

end LocalFactor

/-! ### Restricted tensor products over the chosen model -/

section Transport

variable {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
  {σ : ∀ v, Representation k (LocalPoints R K H v) (W v)} {w : ∀ v, W v}
  {S : Set (HeightOneSpectrum R)} {M : SIntegerModel R K H S} {hS : S.Finite}
  {hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v}

omit [DecidableEq (HeightOneSpectrum R)] in
include hS hw in
private theorem eventually_forall_mem_level_model_apply_eq_self :
    ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v := by
  filter_upwards [hw, M.eventually_level_eq (model R K H) hS Set.finite_empty] with v hv h
  exact h ▸ hv

private theorem restrictedTensor_eq_comp_comparison
    (hw' : ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v) :
    M.restrictedTensor hS σ w hw = (Representation.restrictedTensor σ w hw').comp
      ((comparison R K H : FiniteAdelicPoints R K H ≃*
        Πʳ v, [LocalPoints R K H v, (model R K H).level v]) :
        FiniteAdelicPoints R K H →* Πʳ v, [LocalPoints R K H v, (model R K H).level v]) :=
  (M.restrictedTensor_eq (model R K H) hS Set.finite_empty hw hw').trans
    (SIntegerModel.restrictedTensor_def ..)

variable {τ} in
/-- An equivalence with `τ` over the restricted product for the chosen model gives one over the
finite adelic points. -/
private def equivOfProduct
    (hw' : ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v)
    (e : (Representation.restrictedTensor σ w hw').Equiv (toProduct τ)) :
    (M.restrictedTensor hS σ w hw).Equiv τ :=
  .mk e.toLinearEquiv fun x ↦ by
    have := e.toIntertwiningMap.isIntertwining' (comparison R K H x)
    rw [restrictedTensor_eq_comp_comparison hw']
    simpa [toProduct] using this

variable {τ} in
/-- An equivalence with `τ` over the finite adelic points gives one over the restricted product for
the chosen model. -/
private def equivToProduct
    (hw' : ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v)
    (e : (M.restrictedTensor hS σ w hw).Equiv τ) :
    (Representation.restrictedTensor σ w hw').Equiv (toProduct τ) :=
  .mk e.toLinearEquiv fun y ↦ by
    have h : Representation.restrictedTensor σ w hw' y =
        M.restrictedTensor hS σ w hw ((comparison R K H).symm y) := by
      simp [restrictedTensor_eq_comp_comparison hw']
    rw [h]
    exact e.toIntertwiningMap.isIntertwining' ((comparison R K H).symm y)

end Transport

/-! ### The factorization -/

section Flath

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  [CharZero k] [IsAdmissible τ] [τ.IsIrreducible]

variable (R K H k) in
omit [DecidableEq (HeightOneSpectrum R)] in
private theorem hasUnitProOrder_level_model (v : HeightOneSpectrum R) :
    HasUnitProOrder k ((model R K H).level v) :=
  have := isCompact_iff_compactSpace.1 (isCompact_level_model R K H v)
  hasUnitProOrder_of_algebra ℚ

/-- **The local factors are irreducible**, for an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero. -/
instance isIrreducible_localFactor (v : HeightOneSpectrum R) : (localFactor τ v).IsIrreducible :=
  Representation.isIrreducible_localFactor (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k) v

/-- The reference vectors of the local factors of an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero are nonzero. -/
theorem localFactorRef_ne_zero (v : HeightOneSpectrum R) : localFactorRef τ v ≠ 0 :=
  Representation.localFactorRef_ne_zero (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k) v

/-- **Fixed vectors of a local factor.** Let `τ` be an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero. A subgroup `J` of `G(K_v)` fixes a nonzero vector
of the local factor at `v` exactly when it fixes a nonzero vector of `τ`, where an element of
`G(K_v)` is seen as a finite adelic point with trivial components away from `v`. The lemma states
the equivalence of the negations. -/
theorem invariants_localFactor_eq_bot_iff (v : HeightOneSpectrum R)
    (J : Subgroup (LocalPoints R K H v)) :
    invariants ((localFactor τ v).comp J.subtype) = ⊥ ↔
      ∀ u : U, (∀ x : FiniteAdelicPoints R K H, finiteLocalProjection R K H v x ∈ J →
        (∀ w ≠ v, finiteLocalProjection R K H w x = 1) → τ x u = u) → u = 0 := by
  refine (Representation.invariants_localFactor_eq_bot_iff (toProduct τ)
    (model R K H).isOpen_level (isCompact_level_model R K H)
    (hasUnitProOrder_level_model R K H k) v J).trans ?_
  rw [Submodule.eq_bot_iff]
  refine forall_congr' fun u ↦ imp_congr_left ⟨fun h x hx hx' ↦ ?_, fun h g ↦ ?_⟩
  · exact (congrArg (fun y ↦ τ y u)
      (((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
        Set.finite_empty).2 ⟨rfl, hx'⟩)).symm.trans (h ⟨_, hx⟩)
  · obtain ⟨hg, hg'⟩ := ((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
      Set.finite_empty (g := (g : LocalPoints R K H v))).1 rfl
    exact h _ (hg ▸ g.property) hg'

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (hS : S.Finite)

section Unique

variable {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
  {σ : ∀ v, Representation k (LocalPoints R K H v) (W v)} {w : ∀ v, W v}
  {hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v}

/-- **Flath's theorem: uniqueness of the factors.** Let `τ` be an irreducible admissible
representation of `G(𝔸_{K,f})` over a field of characteristic zero. If `τ` is equivalent to a
restricted tensor product of representations `σ v` of the `G(K_v)`, with any reference vectors, and
`σ v` is irreducible, then `σ v` is equivalent to the local factor of `τ` at `v`. -/
theorem nonempty_equiv_localFactor (e : (M.restrictedTensor hS σ w hw).Equiv τ)
    (v : HeightOneSpectrum R) [(σ v).IsIrreducible] : Nonempty ((σ v).Equiv (localFactor τ v)) :=
  Representation.nonempty_equiv_localFactor (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)
    (equivToProduct (eventually_forall_mem_level_model_apply_eq_self (hS := hS) (hw := hw)) e) v

/-- **Flath's theorem: uniqueness of the reference lines.** Let `τ` be an irreducible admissible
representation of `G(𝔸_{K,f})` over a field of characteristic zero. If `τ` is equivalent to a
restricted tensor product of representations `σ v` with reference vectors `w v`, then for almost all
`v` every equivalence of `σ v` with the local factor of `τ` at `v` sends `w v` to a nonzero multiple
of the reference vector of the local factor. -/
theorem eventually_exists_smul_localFactorRef_eq (e : (M.restrictedTensor hS σ w hw).Equiv τ) :
    ∀ᶠ v in cofinite, ∀ f : (σ v).Equiv (localFactor τ v),
      ∃ c : kˣ, f (w v) = c • localFactorRef τ v :=
  Representation.eventually_exists_smul_localFactorRef_eq (toProduct τ)
    (model R K H).isOpen_level (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)
    (equivToProduct (eventually_forall_mem_level_model_apply_eq_self (hS := hS) (hw := hw)) e)

end Unique

variable [IsAlgClosed k]

/-- **Flath's theorem: the factorization.** An irreducible admissible representation `τ` of the
finite adelic points `G(𝔸_{K,f})` over an algebraically closed field of characteristic zero is
equivalent to the restricted tensor product of its local factors. -/
def tensorEquiv :
    (M.restrictedTensor hS (localFactor τ) (localFactorRef τ)
      (eventually_forall_mem_level_localFactor_apply_ref_eq_self τ M hS)).Equiv τ :=
  equivOfProduct
    (eventually_forall_mem_toRepresentation_localFactor_apply_ref_eq_self (toProduct τ))
    (localTensorEquiv (toProduct τ) (model R K H).isOpen_level (isCompact_level_model R K H)
      (hasUnitProOrder_level_model R K H k))

/-- The factorization sends the pure tensor of the reference vectors to the vector of `τ` which
underlies each of them. -/
theorem tensorEquiv_tprod_ref (v : HeightOneSpectrum R) :
    tensorEquiv τ M hS (RestrictedTensor.tprod k (localFactorRef τ) (localFactorRef τ)
      (by simp)) = localFactorRef τ v :=
  (localTensorEquiv_tprod_ref (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)).trans
      (Representation.coe_localFactorRef (toProduct τ) v).symm

include hS in
/-- **The spherical lines.** For an irreducible admissible representation of `G(𝔸_{K,f})` over an
algebraically closed field of characteristic zero, and for almost all `v`, the vectors of the local
factor at `v` fixed by the integral points are the multiples of the reference vector. -/
theorem eventually_invariants_localFactor_eq_span : ∀ᶠ v in cofinite,
    invariants ((localFactor τ v).comp (M.level v).subtype) =
      Submodule.span k {localFactorRef τ v} := by
  filter_upwards [M.eventually_level_eq (model R K H) hS Set.finite_empty,
    Representation.eventually_invariants_localFactor_eq_span (toProduct τ)
      (model R K H).isOpen_level (isCompact_level_model R K H)
      (hasUnitProOrder_level_model R K H k)] with v h hv
  rw [h]
  exact hv

include hS in
/-- **Almost all local factors are unramified**: for an irreducible admissible representation of
`G(𝔸_{K,f})` over an algebraically closed field of characteristic zero, and for almost all `v`, the
vectors of the local factor at `v` fixed by the integral points form a line. -/
theorem eventually_finrank_invariants_localFactor_eq_one : ∀ᶠ v in cofinite,
    Module.finrank k (invariants ((localFactor τ v).comp (M.level v).subtype)) = 1 := by
  filter_upwards [eventually_invariants_localFactor_eq_span τ M hS] with v hv
  rw [hv, finrank_span_singleton (localFactorRef_ne_zero τ v)]

/-- **Irreducible admissible representations are determined by their local factors**: two of them,
of `G(𝔸_{K,f})` over an algebraically closed field of characteristic zero, are equivalent exactly
when their local factors at every finite place are. -/
theorem nonempty_equiv_iff_forall_nonempty_equiv_localFactor {U' : Type*} [AddCommGroup U']
    [Module k U'] (τ' : Representation k (FiniteAdelicPoints R K H) U') [IsAdmissible τ']
    [τ'.IsIrreducible] :
    Nonempty (τ.Equiv τ') ↔ ∀ v, Nonempty ((localFactor τ v).Equiv (localFactor τ' v)) :=
  (Representation.nonempty_equiv_comp_iff_of_surjective _
    (comparison R K H).symm.surjective).symm.trans
    (Representation.nonempty_equiv_iff_forall_nonempty_equiv_localFactor (toProduct τ)
      (model R K H).isOpen_level (isCompact_level_model R K H)
      (hasUnitProOrder_level_model R K H k) (toProduct τ'))

end Flath

omit [Algebra.FiniteType K H] in
/-- **Flath's theorem for the finite adelic points of an affine group.** Let `G = Spec H` be an
affine group over the fraction field `K` of a Dedekind domain `R` whose completed local rings are
compact, for instance over a number field, and let `M` be an integral model of `G` away from a
finite set of places. (An affine group has such a model exactly when it is of finite type.) Every
irreducible admissible representation `τ` of `G(𝔸_{K,f})` over an algebraically closed field of
characteristic zero is equivalent to the restricted tensor product of irreducible admissible
representations `ρ v` of the `G(K_v)` with respect to nonzero vectors `w v`, where for almost all
`v` the vectors of `ρ v` fixed by the integral points are the multiples of `w v`.

The `ρ v` are unique up to equivalence (`TauCeti.AdelicPoints.nonempty_equiv_localFactor`). -/
theorem exists_nonempty_equiv_restrictedTensor.{w} {U : Type w} [AddCommGroup U] [Module k U]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    [IsAlgClosed k] [CharZero k] (τ : Representation k (FiniteAdelicPoints R K H) U)
    [IsAdmissible τ] [τ.IsIrreducible] {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)
    (hS : S.Finite) :
    ∃ (W : HeightOneSpectrum R → Type w) (_ : ∀ v, AddCommGroup (W v)) (_ : ∀ v, Module k (W v))
      (ρ : ∀ v, Representation k (LocalPoints R K H v) (W v)) (w : ∀ v, W v)
      (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, ρ v g (w v) = w v),
      (∀ v, (ρ v).IsIrreducible) ∧ (∀ v, IsAdmissible (ρ v)) ∧ (∀ v, w v ≠ 0) ∧
        (∀ᶠ v in cofinite,
          invariants ((ρ v).comp (M.level v).subtype) = Submodule.span k {w v}) ∧
        Nonempty (τ.Equiv (M.restrictedTensor hS ρ w hw)) :=
  have := M.finiteType
  ⟨fun v ↦ localFactorSpace τ v, _, _, localFactor τ, localFactorRef τ,
    eventually_forall_mem_level_localFactor_apply_ref_eq_self τ M hS,
    isIrreducible_localFactor τ, fun v ↦ isAdmissible_localFactor τ v,
    localFactorRef_ne_zero τ, eventually_invariants_localFactor_eq_span τ M hS,
    ⟨(tensorEquiv τ M hS).symm⟩⟩

end AdelicPoints

end TauCeti
