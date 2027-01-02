/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CompactLevel
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedTensor
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct.Independence
import TauCeti.RepresentationTheory.Irreducible.Cyclic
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

The local factor at `v` is generated inside `τ` by a vector which does not depend on `v`. The
definitions take no integral model and no compact open subgroup as an argument. They need `G` to be
of finite type, but they do not need the `𝒪_v` to be compact, nor any of the hypotheses above on `k`
and `τ`. Internally they use a chosen integral model of `G` at all places, which exists because `G`
is of finite type. Given the generating vector, the space and the action are described without a
model by `TauCeti.AdelicPoints.localFactorSpace_eq_span` and
`TauCeti.AdelicPoints.coe_localFactor_apply`.

The proofs transport the theorem for abstract restricted products
(`TauCeti.RepresentationTheory.Tensor.Restricted.Flath`), which needs a compact open subgroup of
`G(K_v)` at *every* place, along the comparison for an integral model of `G` at all places. The
statements allow a model `M` away from a finite set `S` of places, because this is where an explicit
model is usually given; there `M.level v` is the whole group `G(K_v)` for `v ∈ S`.

## Main definitions

* `TauCeti.AdelicPoints.localFactor`: the local factor at `v`, on the subspace
  `TauCeti.AdelicPoints.localFactorSpace` of `τ`, with its reference vector
  `TauCeti.AdelicPoints.localFactorRef`.
* `TauCeti.AdelicPoints.factorizableVector`: the vector of `τ` which generates the local factors and
  underlies the reference vectors.
* `TauCeti.AdelicPoints.tensorEquiv`: `τ` is the restricted tensor product of its local factors.

## Main results

* `TauCeti.AdelicPoints.localFactorSpace_eq_span`: the space of the local factor at `v` is spanned
  by translates of the vector `TauCeti.AdelicPoints.factorizableVector`.
* `TauCeti.AdelicPoints.isIrreducible_localFactor_of_factorizableVector_ne_zero`,
  `TauCeti.AdelicPoints.factorizableVector_ne_zero_iff`: the vector generates irreducible local
  factors if it is nonzero, and it is nonzero exactly when some nonzero vector generates irreducible
  representations of all `G(K_v)`.
* `TauCeti.AdelicPoints.coe_localFactor_apply`: a finite adelic point whose local components away
  from `v` are trivial acts on the local factor at `v` through its component at `v`.
* `TauCeti.AdelicPoints.isAdmissible_localFactor`,
  `TauCeti.AdelicPoints.isIrreducible_localFactor`: the local factors are admissible and
  irreducible.
* `TauCeti.AdelicPoints.tensorEquiv_tprod_apply_ref`: the factorization on pure tensors of
  translates of the reference vectors.
* `TauCeti.AdelicPoints.eventually_invariants_localFactor_eq_span`,
  `TauCeti.AdelicPoints.eventually_finrank_invariants_localFactor_eq_one`: almost all local factors
  are unramified.
* `TauCeti.AdelicPoints.nonempty_equiv_localFactor`: uniqueness of the local factors.
* `TauCeti.AdelicPoints.nonempty_equiv_localFactor_of_ne_zero`: the local factor at `v` is the only
  irreducible representation of `G(K_v)` with a nonzero equivariant map to `τ`.
* `TauCeti.AdelicPoints.nonempty_equiv_localFactor_of_equiv`: equivalent irreducible representations
  have equivalent local factors.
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

private theorem toProduct_apply (y : Πʳ v, [LocalPoints R K H v, (model R K H).level v]) :
    toProduct τ y = τ ((comparison R K H).symm y) :=
  (rfl)

private instance [IsSmooth τ] : IsSmooth (toProduct τ) :=
  (isSmooth_comp_continuousMulEquiv_iff _).2 inferInstance

private instance [IsAdmissible τ] : IsAdmissible (toProduct τ) :=
  (isAdmissible_comp_continuousMulEquiv_iff _).2 inferInstance

private instance [τ.IsIrreducible] : (toProduct τ).IsIrreducible :=
  (MulEquiv.isIrreducible_comp_equiv_iff _ _).2 inferInstance

variable [DecidableEq (HeightOneSpectrum R)]

/-- The element of the restricted product supported at `v` with value `g` acts as any finite adelic
point with component `g` at `v` and trivial components away from `v`. -/
private theorem toProduct_mulSingle {v : HeightOneSpectrum R} {g : LocalPoints R K H v}
    {x : FiniteAdelicPoints R K H} (hg : finiteLocalProjection R K H v x = g)
    (hx : ∀ w ≠ v, finiteLocalProjection R K H w x = 1) :
    toProduct τ (RestrictedProduct.mulSingle _ v g) = τ x := by
  rw [← ((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
    Set.finite_empty).2 ⟨hg, hx⟩, toProduct_apply, comparison]

/-- The cyclic factor at `v` of a vector `u` is spanned by the translates of `u` under the finite
adelic points with trivial components away from `v`. -/
private theorem toSubmodule_cyclicFactor_toProduct (u : U) (v : HeightOneSpectrum R) :
    (cyclicFactor (toProduct τ) u v).toSubmodule = Submodule.span k
      ((fun x ↦ τ x u) '' {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1}) := by
  rw [toSubmodule_cyclicFactor]
  congr 1
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨hg, hx⟩ := ((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
      Set.finite_empty (g := g)).1 rfl
    exact ⟨_, hx, by simp only [toProduct_mulSingle τ hg hx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨finiteLocalProjection R K H v x, by simp only [toProduct_mulSingle τ rfl hx]⟩

/-! ### The local factors -/

section LocalFactor

/-- **The vector of `τ` which generates the local factors**, and which underlies all their reference
vectors (`TauCeti.AdelicPoints.coe_localFactorRef`). It is a chosen nonzero vector whose
translates under `G(K_v)` span an irreducible representation of `G(K_v)` for every `v`, or `0` if
there is none. -/
def factorizableVector : U :=
  Representation.factorizableVector (toProduct τ)

variable (v : HeightOneSpectrum R)

-- The next three definitions are those for the abstract restricted product, applied to
-- `toProduct τ`. The proofs below apply the abstract theorems through this definitional equality.

/-- **The space of the local factor at `v`** of a representation `τ` of the finite adelic points:
the subspace of `τ` spanned by the translates under `G(K_v)` of the vector
`TauCeti.AdelicPoints.factorizableVector τ`, which does not depend on `v`
(`TauCeti.AdelicPoints.localFactorSpace_eq_span`). See `TauCeti.AdelicPoints.localFactor`. -/
def localFactorSpace : Submodule k U :=
  (Representation.localFactor (toProduct τ) v).toSubmodule

/-- **The local factor at the finite place `v`** of a representation `τ` of the finite adelic points
`G(𝔸_{K,f})`, a representation of `G(K_v)`. The action is the restriction of `τ` to the finite
adelic points with trivial components away from `v` (`TauCeti.AdelicPoints.coe_localFactor_apply`).

If the `𝒪_v` are compact, `k` has characteristic zero and `τ` is irreducible and admissible, the
local factors are irreducible, and they are the only possible factors of `τ` up to equivalence
(`TauCeti.AdelicPoints.nonempty_equiv_localFactor`). If moreover `k` is algebraically closed, then
`τ` is their restricted tensor product (`TauCeti.AdelicPoints.tensorEquiv`). In general the local
factors may all be `0`. -/
def localFactor : Representation k (LocalPoints R K H v) (localFactorSpace τ v) :=
  (Representation.localFactor (toProduct τ) v).toRepresentation

/-- **The reference vector of the local factor at `v`.** As a vector of `τ` it is
`TauCeti.AdelicPoints.factorizableVector τ` for every `v`
(`TauCeti.AdelicPoints.coe_localFactorRef`), and if `τ` is smooth, then for almost all `v` it is
fixed by the integral points. -/
def localFactorRef : localFactorSpace τ v :=
  Representation.localFactorRef (toProduct τ) v

/-- The reference vectors of the local factors are all the same vector of `τ`. -/
@[simp]
theorem coe_localFactorRef : (localFactorRef τ v : U) = factorizableVector τ :=
  Representation.coe_localFactorRef (toProduct τ) v

/-- **The space of the local factor at `v`** is spanned by the translates of
`TauCeti.AdelicPoints.factorizableVector τ` under the finite adelic points whose local components
away from `v` are trivial. -/
theorem localFactorSpace_eq_span : localFactorSpace τ v = Submodule.span k
    ((fun x ↦ τ x (factorizableVector τ)) ''
      {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1}) := by
  rw [localFactorSpace, Representation.localFactor_def, toSubmodule_cyclicFactor_toProduct,
    ← factorizableVector]

/-- The space of the local factor at `v` is zero exactly when the generating vector is. -/
theorem localFactorSpace_eq_bot_iff : localFactorSpace τ v = ⊥ ↔ factorizableVector τ = 0 := by
  rw [localFactorSpace_eq_span, Submodule.span_eq_bot]
  refine ⟨fun h ↦ h _ ⟨1, by simp, by simp⟩, fun h ↦ ?_⟩
  simp [h]

variable {τ} in
/-- If the vector `TauCeti.AdelicPoints.factorizableVector τ` is nonzero, then the local factors,
which it generates, are irreducible. -/
theorem isIrreducible_localFactor_of_factorizableVector_ne_zero (h : factorizableVector τ ≠ 0) :
    (localFactor τ v).IsIrreducible := by
  have := (isFactorizableVector_factorizableVector_of_exists
    (not_not.1 fun h' ↦ h (Representation.factorizableVector_eq_zero h'))).isIrreducible v
  rwa [← Representation.localFactor_def] at this

variable {τ} in
omit v in
/-- The vector `TauCeti.AdelicPoints.factorizableVector τ` is nonzero exactly when some vector
`u ≠ 0` generates an irreducible representation of `G(K_v)` for every `v`: that is, when `u` lies in
the span of the translates under `G(K_v)` of each nonzero vector `y` in the span of its own
translates. -/
theorem factorizableVector_ne_zero_iff : factorizableVector τ ≠ 0 ↔
    ∃ u : U, u ≠ 0 ∧ ∀ v : HeightOneSpectrum R, ∀ y ∈ Submodule.span k ((fun x ↦ τ x u) ''
        {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1}), y ≠ 0 →
      u ∈ Submodule.span k ((fun x ↦ τ x y) ''
        {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1}) := by
  have h (u : U) (hu0 : u ≠ 0) (v : HeightOneSpectrum R) :
      (cyclicFactor (toProduct τ) u v).toRepresentation.IsIrreducible ↔
        ∀ y ∈ (cyclicFactor (toProduct τ) u v).toSubmodule, y ≠ 0 →
          u ∈ (cyclicFactor (toProduct τ) y v).toSubmodule := by
    rw [cyclicFactor_def, isIrreducible_cyclicSubrepresentation_iff, and_iff_right hu0]
    simp only [cyclicFactor_def, Subrepresentation.mem_toSubmodule]
  simp only [toSubmodule_cyclicFactor_toProduct] at h
  refine ⟨fun h0 ↦ ?_, fun ⟨u, hu0, hu⟩ ↦ (isFactorizableVector_factorizableVector_of_exists
    ⟨u, hu0, fun v ↦ (h u hu0 v).2 (hu v)⟩).ne_zero⟩
  obtain ⟨u, hu⟩ := not_not.1 fun h' ↦ h0 (Representation.factorizableVector_eq_zero h')
  exact ⟨u, hu.ne_zero, fun v ↦ (h u hu.ne_zero v).1 (hu.isIrreducible v)⟩

/-- A finite adelic point whose local components away from `v` are trivial acts on the local factor
at `v` through its local component at `v`. -/
theorem coe_localFactor_apply {v : HeightOneSpectrum R} {x : FiniteAdelicPoints R K H}
    (hx : ∀ w ≠ v, finiteLocalProjection R K H w x = 1) (u : localFactorSpace τ v) :
    (localFactor τ v (finiteLocalProjection R K H v x) u : U) = τ x u :=
  (Subrepresentation.coe_toRepresentation_apply _ _ u).trans (by
    rw [MonoidHom.comp_apply, RestrictedProduct.mulSingleMonoidHom_apply,
      toProduct_mulSingle τ rfl hx])

variable {τ} in
/-- **The local factor is the only irreducible constituent.** Let `τ` be an irreducible
representation of the finite adelic points for which `TauCeti.AdelicPoints.factorizableVector τ` is
nonzero, as it is for `τ` admissible over a field of characteristic zero if the `𝒪_v` are compact
(`TauCeti.AdelicPoints.factorizableVector_ne_zero`). An irreducible representation `σ` of `G(K_v)`
with a nonzero `G(K_v)`-equivariant map to `τ` is equivalent to the local factor of `τ` at `v`. Here
an element of `G(K_v)` is seen as a finite adelic point with trivial components away from `v`. -/
theorem nonempty_equiv_localFactor_of_ne_zero [τ.IsIrreducible] (h0 : factorizableVector τ ≠ 0)
    {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k (LocalPoints R K H v) W}
    [σ.IsIrreducible] (f : W →ₗ[k] U) (hf : f ≠ 0)
    (h : ∀ x : FiniteAdelicPoints R K H, (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
      ∀ y, f (σ (finiteLocalProjection R K H v x) y) = τ x (f y)) :
    Nonempty (σ.Equiv (localFactor τ v)) :=
  Representation.nonempty_equiv_localFactor_of_ne_zero (τ := toProduct τ)
    (not_not.1 fun h' ↦ h0 (Representation.factorizableVector_eq_zero h')) v
    (f.intertwiningMap_of_isIntertwiningMap _ _ fun g y ↦ by
      obtain ⟨hx, hx'⟩ := ((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
        Set.finite_empty (g := g)).1 rfl
      rw [MonoidHom.comp_apply, RestrictedProduct.mulSingleMonoidHom_apply,
        toProduct_mulSingle τ hx hx', ← h _ hx', hx])
    fun h' ↦ hf (LinearMap.ext fun y ↦ by simpa using DFunLike.congr_fun h' y)

variable {τ} in
/-- **Equivalent irreducible representations have equivalent local factors.** For the converse see
`TauCeti.AdelicPoints.nonempty_equiv_iff_forall_nonempty_equiv_localFactor`. -/
theorem nonempty_equiv_localFactor_of_equiv [τ.IsIrreducible] {U' : Type*} [AddCommGroup U']
    [Module k U'] {τ' : Representation k (FiniteAdelicPoints R K H) U'} (e : τ.Equiv τ') :
    Nonempty ((localFactor τ v).Equiv (localFactor τ' v)) :=
  -- `toProduct τ` is by definition the restriction of `τ` along the inverse of `comparison`.
  Representation.nonempty_equiv_localFactor_of_equiv (τ := toProduct τ) (τ' := toProduct τ')
    (e.res _) v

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

/-- The local factors of an admissible representation are admissible, if the `𝒪_v` are compact. -/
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
  ((Equiv.ofEq (restrictedTensor_eq_comp_comparison hw')).trans (e.res _)).trans
    (.ofEq (MonoidHom.ext fun x ↦ by simp [toProduct_apply]))

private theorem equivOfProduct_apply
    (hw' : ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v)
    (e : (Representation.restrictedTensor σ w hw').Equiv (toProduct τ))
    (z : RestrictedTensor k W w) :
    equivOfProduct (M := M) (hS := hS) (hw := hw) hw' e z = e z := by
  simp [equivOfProduct]

variable {τ} in
/-- An equivalence with `τ` over the finite adelic points gives one over the restricted product for
the chosen model. -/
private def equivToProduct
    (hw' : ∀ᶠ v in cofinite, ∀ g ∈ (model R K H).level v, σ v g (w v) = w v)
    (e : (M.restrictedTensor hS σ w hw).Equiv τ) :
    (Representation.restrictedTensor σ w hw').Equiv (toProduct τ) :=
  (Equiv.ofEq (MonoidHom.ext fun y ↦ by
    simp [restrictedTensor_eq_comp_comparison hw'])).trans (e.res _)

end Transport

/-! ### The factorization -/

section Flath

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  [CharZero k] [IsAdmissible τ] [τ.IsIrreducible]

variable (R K H k) in
omit [DecidableEq (HeightOneSpectrum R)] in
private theorem hasUnitProOrder_level_model (v : HeightOneSpectrum R) :
    HasUnitProOrder k ((model R K H).level v) :=
  (isCompact_level_model R K H v).hasUnitProOrder_of_algebra ℚ

/-- **The local factors are irreducible**, for an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero, if the `𝒪_v` are compact. -/
instance isIrreducible_localFactor (v : HeightOneSpectrum R) : (localFactor τ v).IsIrreducible :=
  Representation.isIrreducible_localFactor (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k) v

/-- The vector `TauCeti.AdelicPoints.factorizableVector τ` is nonzero for an irreducible admissible
representation `τ` of `G(𝔸_{K,f})` over a field of characteristic zero, if the `𝒪_v` are compact. -/
theorem factorizableVector_ne_zero : factorizableVector τ ≠ 0 :=
  (isFactorizableVector_factorizableVector (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)).ne_zero

/-- The reference vectors of the local factors of an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero are nonzero, if the `𝒪_v` are compact. -/
theorem localFactorRef_ne_zero (v : HeightOneSpectrum R) : localFactorRef τ v ≠ 0 := fun h ↦
  factorizableVector_ne_zero τ (by rw [← coe_localFactorRef τ v, h, ZeroMemClass.coe_zero])

/-- **Fixed vectors of a local factor.** Let `τ` be an irreducible admissible representation of
`G(𝔸_{K,f})` over a field of characteristic zero, and let the `𝒪_v` be compact. A subgroup `J` of
`G(K_v)` fixes a nonzero vector of the local factor at `v` exactly when it fixes a nonzero vector of
`τ`, where an element of `G(K_v)` is seen as a finite adelic point with trivial components away from
`v`. The lemma states the equivalence of the negations. -/
theorem invariants_localFactor_eq_bot_iff (v : HeightOneSpectrum R)
    (J : Subgroup (LocalPoints R K H v)) :
    invariants ((localFactor τ v).comp J.subtype) = ⊥ ↔
      ∀ u : U, (∀ x : FiniteAdelicPoints R K H, finiteLocalProjection R K H v x ∈ J →
        (∀ w ≠ v, finiteLocalProjection R K H w x = 1) → τ x u = u) → u = 0 := by
  refine (Representation.invariants_localFactor_eq_bot_iff (toProduct τ)
    (model R K H).isOpen_level (isCompact_level_model R K H)
    (hasUnitProOrder_level_model R K H k) v J).trans ?_
  simp only [Submodule.eq_bot_iff, mem_invariants_comp_subtype_iff, IsMemLE.le_iff_mem_imp_mem,
    mem_stabilizer, MonoidHom.comp_apply, RestrictedProduct.mulSingleMonoidHom_apply]
  refine forall_congr' fun u ↦ imp_congr_left ⟨fun h x hx hx' ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [← toProduct_mulSingle τ rfl hx', h hx]
  · obtain ⟨hx, hx'⟩ := ((model R K H).restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff
      Set.finite_empty (g := g)).1 rfl
    rw [toProduct_mulSingle τ hx hx', h _ (hx.symm ▸ hg) hx']

variable {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S) (hS : S.Finite)

section Unique

variable {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
  {σ : ∀ v, Representation k (LocalPoints R K H v) (W v)} {w : ∀ v, W v}
  {hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v}

/-- **Flath's theorem: uniqueness of the factors.** Let `τ` be an irreducible admissible
representation of `G(𝔸_{K,f})` over a field of characteristic zero, and let the `𝒪_v` be compact. If
`τ` is equivalent to a restricted tensor product of representations `σ v` of the `G(K_v)`, with any
reference vectors, and `σ v` is irreducible, then `σ v` is equivalent to the local factor of `τ` at
`v`. -/
theorem nonempty_equiv_localFactor (e : (M.restrictedTensor hS σ w hw).Equiv τ)
    (v : HeightOneSpectrum R) [(σ v).IsIrreducible] : Nonempty ((σ v).Equiv (localFactor τ v)) :=
  Representation.nonempty_equiv_localFactor (toProduct τ) (model R K H).isOpen_level
    (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)
    (equivToProduct (eventually_forall_mem_level_model_apply_eq_self (hS := hS) (hw := hw)) e) v

/-- **Flath's theorem: uniqueness of the reference lines.** Let `τ` be an irreducible admissible
representation of `G(𝔸_{K,f})` over a field of characteristic zero, and let the `𝒪_v` be compact. If
`τ` is equivalent to a restricted tensor product of representations `σ v` with reference vectors
`w v`, then for almost all `v` every equivalence of `σ v` with the local factor of `τ` at `v` sends
`w v` to a nonzero multiple of the reference vector of the local factor. -/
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
equivalent to the restricted tensor product of its local factors, if the `𝒪_v` are compact. -/
def tensorEquiv :
    (M.restrictedTensor hS (localFactor τ) (localFactorRef τ)
      (eventually_forall_mem_level_localFactor_apply_ref_eq_self τ M hS)).Equiv τ :=
  equivOfProduct
    (eventually_forall_mem_toRepresentation_localFactor_apply_ref_eq_self (toProduct τ))
    (localTensorEquiv (toProduct τ) (model R K H).isOpen_level (isCompact_level_model R K H)
      (hasUnitProOrder_level_model R K H k))

/-- The factorization sends the pure tensor of the reference vectors to the vector of `τ` which
underlies each of them. -/
@[simp]
theorem tensorEquiv_tprod_ref :
    tensorEquiv τ M hS (RestrictedTensor.tprod k (localFactorRef τ) (localFactorRef τ)
      (by simp)) = factorizableVector τ :=
  -- `tensorEquiv` is by definition `equivOfProduct` of the abstract equivalence.
  (equivOfProduct_apply τ _ _ _).trans <|
    localTensorEquiv_tprod_ref (toProduct τ) (model R K H).isOpen_level
      (isCompact_level_model R K H) (hasUnitProOrder_level_model R K H k)

/-- **The factorization on pure tensors of translates** of the reference vectors: the pure tensor of
the translates by the local components of a finite adelic point `x` is sent to the translate by `x`
of the vector of `τ` which underlies the reference vectors. -/
theorem tensorEquiv_tprod_apply_ref (x : FiniteAdelicPoints R K H)
    (hx : {v | localFactor τ v (finiteLocalProjection R K H v x) (localFactorRef τ v) ≠
      localFactorRef τ v}.Finite) :
    tensorEquiv τ M hS (RestrictedTensor.tprod k (localFactorRef τ)
      (fun v ↦ localFactor τ v (finiteLocalProjection R K H v x) (localFactorRef τ v)) hx) =
        τ x (factorizableVector τ) := by
  rw [← M.restrictedTensor_tprod hS
    (eventually_forall_mem_level_localFactor_apply_ref_eq_self τ M hS) x (localFactorRef τ)
    (by simp), ← Equiv.coe_toIntertwiningMap, IntertwiningMap.isIntertwining,
    Equiv.coe_toIntertwiningMap, tensorEquiv_tprod_ref]

include hS in
/-- **The spherical lines.** For an irreducible admissible representation of `G(𝔸_{K,f})` over an
algebraically closed field of characteristic zero, if the `𝒪_v` are compact, then for almost all `v`
the vectors of the local factor at `v` fixed by the integral points are the multiples of the
reference vector. -/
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
`G(𝔸_{K,f})` over an algebraically closed field of characteristic zero, if the `𝒪_v` are compact,
then for almost all `v` the vectors of the local factor at `v` fixed by the integral points form a
line. -/
theorem eventually_finrank_invariants_localFactor_eq_one : ∀ᶠ v in cofinite,
    Module.finrank k (invariants ((localFactor τ v).comp (M.level v).subtype)) = 1 := by
  filter_upwards [eventually_invariants_localFactor_eq_span τ M hS] with v hv
  rw [hv, finrank_span_singleton (localFactorRef_ne_zero τ v)]

/-- **Irreducible admissible representations are determined by their local factors**: two of them,
of `G(𝔸_{K,f})` over an algebraically closed field of characteristic zero, are equivalent exactly
when their local factors at every finite place are, if the `𝒪_v` are compact. -/
theorem nonempty_equiv_iff_forall_nonempty_equiv_localFactor {U' : Type*} [AddCommGroup U']
    [Module k U'] (τ' : Representation k (FiniteAdelicPoints R K H) U') [IsAdmissible τ']
    [τ'.IsIrreducible] :
    Nonempty (τ.Equiv τ') ↔ ∀ v, Nonempty ((localFactor τ v).Equiv (localFactor τ' v)) :=
  -- `toProduct τ` is by definition the restriction of `τ` along the inverse of `comparison`.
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
