/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Flath
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Invariants

/-!
# Near equivalence of representations of the finite adelic points

Let `R` be a Dedekind domain with fraction field `K` whose completed local rings `𝒪_v` are compact,
for instance the ring of integers of a number field, and let `G = Spec H` be an affine group of
finite type over `K`. Two irreducible admissible representations of the group `G(𝔸_{K,f})` of finite
adelic points are **nearly equivalent** if their local factors at `v`, which are representations of
`G(K_v)`, are equivalent for all but finitely many finite places `v`.

Near equivalence is an equivalence relation, and it depends only on the equivalence classes of the
representations. It can be read off from any factorization: two restricted tensor products of
irreducible representations are nearly equivalent exactly when almost all of their factors are
equivalent. So changing finitely many local factors does not change the near equivalence class, and
every irreducible admissible choice of the changed factors occurs in it.

For one-dimensional representations, given by characters `χ` and `χ'` of `G(𝔸_{K,f})`, near
equivalence means that `χ` and `χ'` agree on `G(K_v)` for almost all `v`.

## Implementation notes

The relation is defined for all representations of `G(𝔸_{K,f})` through
`TauCeti.AdelicPoints.localFactor`, which depends on the choice of a vector. For irreducible
representations the local factors do not depend on this choice up to equivalence
(`TauCeti.AdelicPoints.nonempty_equiv_localFactor_of_equiv`), and for irreducible admissible ones
over a field of characteristic zero, with the `𝒪_v` compact, they are nonzero, which gives the
relation its intended meaning. For other representations the local factors may all be `0`.

The archimedean places play no role. For an irreducible admissible representation of the full group
`G(𝔸_K)` the relation applies to the tensor factor on which `G(𝔸_{K,f})` acts.

## Main definitions

* `TauCeti.AdelicPoints.IsNearlyEquivalent`: near equivalence.

## Main results

* `TauCeti.AdelicPoints.IsNearlyEquivalent.refl`, `TauCeti.AdelicPoints.IsNearlyEquivalent.symm`,
  `TauCeti.AdelicPoints.IsNearlyEquivalent.trans`: near equivalence is an equivalence relation.
* `TauCeti.AdelicPoints.IsNearlyEquivalent.of_equiv`,
  `TauCeti.AdelicPoints.isNearlyEquivalent_congr`: equivalent irreducible representations are nearly
  equivalent, and near equivalence depends only on the equivalence classes.
* `TauCeti.AdelicPoints.isNearlyEquivalent_iff_of_equiv_restrictedTensor`: the criterion for
  representations with given factorizations.
* `TauCeti.AdelicPoints.exists_isNearlyEquivalent_restrictedTensor`: finitely many local factors can
  be replaced by any irreducible admissible representations.
* `TauCeti.AdelicPoints.isNearlyEquivalent_ofLinearCharacter_iff`: near equivalence of characters.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application to
  the Gan–Gross–Prasad conjecture*, arXiv:1912.07169v3, §1.1.
* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183, for the
  local factors.
-/

public section

noncomputable section

open Filter IsDedekindDomain Representation

namespace TauCeti

open IntegralModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]

namespace AdelicPoints

variable [Algebra.FiniteType K H] [DecidableEq (HeightOneSpectrum R)] {k : Type*} [Field k]
  {U U' U'' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
  [AddCommGroup U''] [Module k U'']
  {τ : Representation k (FiniteAdelicPoints R K H) U}
  {τ' : Representation k (FiniteAdelicPoints R K H) U'}
  {τ'' : Representation k (FiniteAdelicPoints R K H) U''}

variable (τ τ') in
/-- **Near equivalence.** Two representations of the finite adelic points `G(𝔸_{K,f})` are nearly
equivalent if their local factors at `v` are equivalent representations of `G(K_v)` for all but
finitely many finite places `v`.

This is meant for irreducible admissible representations over a field of characteristic zero, with
the `𝒪_v` compact. Then the local factor at `v` is the only irreducible representation of `G(K_v)`
which occurs in the representation, up to equivalence
(`TauCeti.AdelicPoints.nonempty_equiv_localFactor_of_ne_zero`). -/
def IsNearlyEquivalent : Prop :=
  ∀ᶠ v in cofinite, Nonempty ((localFactor τ v).Equiv (localFactor τ' v))

/-- Near equivalence means that almost all local factors are equivalent. -/
theorem isNearlyEquivalent_def : IsNearlyEquivalent τ τ' ↔
    ∀ᶠ v in cofinite, Nonempty ((localFactor τ v).Equiv (localFactor τ' v)) :=
  Iff.rfl

/-- Near equivalence means that the local factors are equivalent outside some finite set of finite
places. -/
theorem isNearlyEquivalent_iff_exists_finset : IsNearlyEquivalent τ τ' ↔
    ∃ S : Finset (HeightOneSpectrum R),
      ∀ v ∉ S, Nonempty ((localFactor τ v).Equiv (localFactor τ' v)) := by
  rw [isNearlyEquivalent_def, eventually_cofinite]
  refine ⟨fun h ↦ ⟨h.toFinset, fun v hv ↦ by simpa using hv⟩, fun ⟨S, hS⟩ ↦
    S.finite_toSet.subset fun v hv ↦ ?_⟩
  by_contra hvS
  exact hv (hS v hvS)

namespace IsNearlyEquivalent

variable (τ) in
/-- Near equivalence is reflexive. -/
@[refl]
protected theorem refl : IsNearlyEquivalent τ τ :=
  isNearlyEquivalent_def.2 (.of_forall fun _ ↦ ⟨.refl _⟩)

/-- Near equivalence is symmetric. -/
@[symm]
protected theorem symm (h : IsNearlyEquivalent τ τ') : IsNearlyEquivalent τ' τ :=
  isNearlyEquivalent_def.2 ((isNearlyEquivalent_def.1 h).mono fun _ ↦ Nonempty.map .symm)

/-- Near equivalence is transitive. -/
@[trans]
protected theorem trans (h : IsNearlyEquivalent τ τ') (h' : IsNearlyEquivalent τ' τ'') :
    IsNearlyEquivalent τ τ'' := by
  rw [isNearlyEquivalent_def] at *
  filter_upwards [h, h'] with v ⟨e⟩ ⟨e'⟩
  exact ⟨e.trans e'⟩

end IsNearlyEquivalent

/-- Near equivalence is symmetric. -/
theorem isNearlyEquivalent_comm : IsNearlyEquivalent τ τ' ↔ IsNearlyEquivalent τ' τ :=
  ⟨.symm, .symm⟩

/-- **Near equivalence can be tested on any representatives of almost all local factors.** -/
theorem isNearlyEquivalent_iff_of_eventually_nonempty_equiv {W W' : HeightOneSpectrum R → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)] [∀ v, AddCommGroup (W' v)]
    [∀ v, Module k (W' v)] {σ : ∀ v, Representation k (LocalPoints R K H v) (W v)}
    {σ' : ∀ v, Representation k (LocalPoints R K H v) (W' v)}
    (hσ : ∀ᶠ v in cofinite, Nonempty ((σ v).Equiv (localFactor τ v)))
    (hσ' : ∀ᶠ v in cofinite, Nonempty ((σ' v).Equiv (localFactor τ' v))) :
    IsNearlyEquivalent τ τ' ↔ ∀ᶠ v in cofinite, Nonempty ((σ v).Equiv (σ' v)) := by
  refine isNearlyEquivalent_def.trans (eventually_congr ?_)
  filter_upwards [hσ, hσ'] with v ⟨e⟩ ⟨e'⟩
  exact ⟨fun ⟨f⟩ ↦ ⟨(e.trans f).trans e'.symm⟩, fun ⟨f⟩ ↦ ⟨(e.symm.trans f).trans e'⟩⟩

/-- **Equivalent irreducible representations are nearly equivalent.** -/
theorem IsNearlyEquivalent.of_equiv [τ.IsIrreducible] (e : τ.Equiv τ') : IsNearlyEquivalent τ τ' :=
  isNearlyEquivalent_def.2 (.of_forall fun v ↦ nonempty_equiv_localFactor_of_equiv v e)

/-- **Near equivalence depends only on the equivalence classes** of irreducible representations. -/
theorem isNearlyEquivalent_congr [τ.IsIrreducible] [τ'.IsIrreducible] {V V' : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {ρ : Representation k (FiniteAdelicPoints R K H) V}
    {ρ' : Representation k (FiniteAdelicPoints R K H) V'} (e : τ.Equiv ρ) (e' : τ'.Equiv ρ') :
    IsNearlyEquivalent τ τ' ↔ IsNearlyEquivalent ρ ρ' :=
  have h := IsNearlyEquivalent.of_equiv e
  have h' := IsNearlyEquivalent.of_equiv e'
  ⟨fun H ↦ (h.symm.trans H).trans h', fun H ↦ (h.trans H).trans h'.symm⟩

/-! ### Restricted tensor products -/

section RestrictedTensor

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] [CharZero k]
  {W W' : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module k (W v)]
  [∀ v, AddCommGroup (W' v)] [∀ v, Module k (W' v)]
  {σ : ∀ v, Representation k (LocalPoints R K H v) (W v)}
  {σ' : ∀ v, Representation k (LocalPoints R K H v) (W' v)} {w : ∀ v, W v} {w' : ∀ v, W' v}
  {S S' : Set (HeightOneSpectrum R)} {M : SIntegerModel R K H S} {M' : SIntegerModel R K H S'}
  {hS : S.Finite} {hS' : S'.Finite} {hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v}
  {hw' : ∀ᶠ v in cofinite, ∀ g ∈ M'.level v, σ' v g (w' v) = w' v}

/-- **Near equivalence of restricted tensor products.** Let `τ` and `τ'` be irreducible admissible
representations of `G(𝔸_{K,f})` over a field of characteristic zero, and let the `𝒪_v` be compact.
If `τ` and `τ'` are equivalent to restricted tensor products of representations `σ v` and `σ' v` of
the `G(K_v)`, almost all of which are irreducible, then `τ` and `τ'` are nearly equivalent exactly
when `σ v` and `σ' v` are equivalent for almost all `v`. The reference vectors and the integral
models used in the two products need not be related. -/
theorem isNearlyEquivalent_iff_of_equiv_restrictedTensor [IsAdmissible τ] [τ.IsIrreducible]
    [IsAdmissible τ'] [τ'.IsIrreducible] (hσ : ∀ᶠ v in cofinite, (σ v).IsIrreducible)
    (hσ' : ∀ᶠ v in cofinite, (σ' v).IsIrreducible) (e : (M.restrictedTensor hS σ w hw).Equiv τ)
    (e' : (M'.restrictedTensor hS' σ' w' hw').Equiv τ') :
    IsNearlyEquivalent τ τ' ↔ ∀ᶠ v in cofinite, Nonempty ((σ v).Equiv (σ' v)) :=
  isNearlyEquivalent_iff_of_eventually_nonempty_equiv
    (hσ.mono fun v _ ↦ nonempty_equiv_localFactor τ M hS e v)
    (hσ'.mono fun v _ ↦ nonempty_equiv_localFactor τ' M' hS' e' v)

variable (M hS) in
/-- **Finitely many local factors can be changed.** Let `τ` be an irreducible admissible
representation of `G(𝔸_{K,f})` over an algebraically closed field of characteristic zero, and let
the `𝒪_v` be compact. Let `σ v` be irreducible admissible representations of the `G(K_v)` such that
`σ v` is equivalent to the local factor of `τ` at `v` for almost all `v`. Then for suitable nonzero
reference vectors the restricted tensor product of the `σ v` is an irreducible admissible
representation of `G(𝔸_{K,f})` which is nearly equivalent to `τ`.

Its local factor at `v` is equivalent to `σ v` for every `v`, by
`TauCeti.AdelicPoints.nonempty_equiv_localFactor`. -/
theorem exists_isNearlyEquivalent_restrictedTensor [IsAlgClosed k] (τ : Representation k
    (FiniteAdelicPoints R K H) U) [IsAdmissible τ] [τ.IsIrreducible] [∀ v, IsAdmissible (σ v)]
    (hσ : ∀ v, (σ v).IsIrreducible)
    (h : ∀ᶠ v in cofinite, Nonempty ((σ v).Equiv (localFactor τ v))) :
    ∃ (w : ∀ v, W v) (hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v),
      (∀ v, w v ≠ 0) ∧ IsAdmissible (M.restrictedTensor hS σ w hw) ∧
        (M.restrictedTensor hS σ w hw).IsIrreducible ∧
          IsNearlyEquivalent τ (M.restrictedTensor hS σ w hw) := by
  -- Where `σ v` is equivalent to the local factor, use the vector matching its reference vector.
  have key (v) : ∃ x : W v, x ≠ 0 ∧ (Nonempty ((σ v).Equiv (localFactor τ v)) →
      ∃ e : (σ v).Equiv (localFactor τ v), e x = localFactorRef τ v) := by
    by_cases he : Nonempty ((σ v).Equiv (localFactor τ v))
    · obtain ⟨e⟩ := he
      have hx := e.apply_symm_apply (localFactorRef τ v)
      exact ⟨e.symm (localFactorRef τ v), fun h0 ↦ localFactorRef_ne_zero τ v (by
        rw [← hx, h0, map_zero]), fun _ ↦ ⟨e, hx⟩⟩
    · have := (hσ v).nontrivial
      obtain ⟨x, hx⟩ := exists_ne (0 : W v)
      exact ⟨x, hx, fun h' ↦ absurd h' he⟩
  choose w hw0 hwe using key
  have hw : ∀ᶠ v in cofinite, ∀ g ∈ M.level v, σ v g (w v) = w v := by
    filter_upwards [h, eventually_forall_mem_level_localFactor_apply_ref_eq_self τ M hS]
      with v hv href g hg
    obtain ⟨e, he⟩ := hwe v hv
    refine EquivLike.injective e ?_
    simpa [he, href g hg] using
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (w v)
  have hadm : IsAdmissible (M.restrictedTensor hS σ w hw) := by
    refine M.isAdmissible_restrictedTensor hS hw ?_
    filter_upwards [h, eventually_finrank_invariants_localFactor_eq_one τ M hS] with v ⟨e⟩ hv
    exact ((e.res (M.level v).subtype).invariantsLinearEquiv.finrank_eq.trans hv).le
  have hirr := M.isIrreducible_restrictedTensor hS hw hσ (.of_forall hw0)
  exact ⟨w, hw, hw0, hadm, hirr, (isNearlyEquivalent_iff_of_eventually_nonempty_equiv (τ := τ)
    (.of_forall fun v ↦ ⟨.refl _⟩) (.of_forall fun v ↦
      nonempty_equiv_localFactor _ M hS (.refl _) v)).2 (h.mono fun _ ↦ Nonempty.map .symm)⟩

end RestrictedTensor

/-! ### Characters -/

section Character

variable {χ χ' : FiniteAdelicPoints R K H →* kˣ}

/-- **The local factors of a character** `χ` of `G(𝔸_{K,f})` are its restrictions to the
`G(K_v)`: a character `ψ` of `G(K_v)` is the local factor at `v` if `χ` takes the value `ψ g` at the
finite adelic point with component `g` at `v` and trivial components away from `v`. -/
theorem nonempty_equiv_localFactor_ofLinearCharacter {v : HeightOneSpectrum R}
    {ψ : LocalPoints R K H v →* kˣ}
    (hψ : ∀ x : FiniteAdelicPoints R K H, (∀ w ≠ v, finiteLocalProjection R K H w x = 1) →
      ψ (finiteLocalProjection R K H v x) = χ x) :
    Nonempty ((ofLinearCharacter ψ).Equiv (localFactor (ofLinearCharacter χ) v)) := by
  -- the translates of any nonzero vector span the line
  have h0 : factorizableVector (ofLinearCharacter χ) ≠ 0 := factorizableVector_ne_zero_iff.2
    ⟨1, one_ne_zero, fun v y _ hy ↦ by
      simpa [hy] using Submodule.smul_mem _ y⁻¹
        (Submodule.subset_span ⟨1, fun w _ ↦ map_one _, by simp⟩ : y ∈ Submodule.span k
          ((fun x ↦ ofLinearCharacter χ x y) ''
            {x | ∀ w ≠ v, finiteLocalProjection R K H w x = 1}))⟩
  exact nonempty_equiv_localFactor_of_ne_zero v h0 LinearMap.id
    (fun h ↦ one_ne_zero (LinearMap.congr_fun h (1 : k))) fun x hx y ↦ by simp [hψ x hx]

/-- **Near equivalence of characters**: the one-dimensional representations of two characters of
`G(𝔸_{K,f})` are nearly equivalent exactly when, for almost all `v`, the characters agree on the
finite adelic points with trivial components away from `v`, that is, on `G(K_v)`. -/
theorem isNearlyEquivalent_ofLinearCharacter_iff :
    IsNearlyEquivalent (ofLinearCharacter χ) (ofLinearCharacter χ') ↔
      ∀ᶠ v in cofinite, ∀ x : FiniteAdelicPoints R K H,
        (∀ w ≠ v, finiteLocalProjection R K H w x = 1) → χ x = χ' x := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  -- the inclusion of `G(K_v)` in the finite adelic points
  let i (v : HeightOneSpectrum R) : LocalPoints R K H v →* FiniteAdelicPoints R K H :=
    (M.restrictedProductContinuousMulEquiv Set.finite_empty).symm.toMonoidHom.comp
      (RestrictedProduct.mulSingleMonoidHom M.level v)
  have hi {v : HeightOneSpectrum R} {g : LocalPoints R K H v} {x : FiniteAdelicPoints R K H} :
      i v g = x ↔ finiteLocalProjection R K H v x = g ∧
        ∀ w ≠ v, finiteLocalProjection R K H w x = 1 :=
    M.restrictedProductContinuousMulEquiv_symm_mulSingle_eq_iff Set.finite_empty
  refine (isNearlyEquivalent_iff_of_eventually_nonempty_equiv
    (.of_forall fun v ↦ nonempty_equiv_localFactor_ofLinearCharacter (ψ := χ.comp (i v))
      fun x hx ↦ congrArg χ (hi.2 ⟨rfl, hx⟩))
    (.of_forall fun v ↦ nonempty_equiv_localFactor_ofLinearCharacter (ψ := χ'.comp (i v))
      fun x hx ↦ congrArg χ' (hi.2 ⟨rfl, hx⟩))).trans (eventually_congr (.of_forall fun v ↦ ?_))
  rw [nonempty_equiv_ofLinearCharacter_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ MonoidHom.ext fun g ↦ h _ (hi.1 rfl).2⟩
  rw [← hi.2 ⟨rfl, hx⟩]
  exact DFunLike.congr_fun h _

end Character

end AdelicPoints

end TauCeti
