/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.Hom
public import TauCeti.Examples.Algebra.Homology.SpectralSequence.AdicNotFaithful
public import TauCeti.Examples.CategoryTheory.Filtration.Decreasing
public import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Check: the comparison theorem needs completeness

Let `E` be the cohomological spectral sequence from page `1` with `E_1^{p,−p} = ℓ^p ℤ / ℓ^{p+1} ℤ`
for `p ≥ 0` (`ℤ/ℓ`), all other positions zero and all differentials zero
(`TauCeti.Examples.AdicNotFaithful.adicConverging`). It converges in degree `0` to `ℤ` with its
`ℓ`-adic filtration (`adicConvergence`), and strongly to `ℤ_ℓ` with its `ℓ`-adic filtration
(`padicConverging`, `padicStrongConvergence`): the inclusion `ℤ → ℤ_ℓ` induces isomorphisms
`ℓ^p ℤ / ℓ^{p+1} ℤ ≅ ℓ^p ℤ_ℓ / ℓ^{p+1} ℤ_ℓ` on all graded pieces
(`bijective_grMapOfAntitone_algebraLinearMap`). The identity
of `E` and the inclusion `ℤ → ℤ_ℓ` form a morphism of weakly converging spectral sequences
(`inclHom`) whose spectral sequence component is an isomorphism, but whose abutment component is
not (`not_isIso_inclHom_h`): `1 / (1 + ℓ) ∈ ℤ_ℓ` is not an integer. The filtration of `ℤ` is not
complete (`TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration`), so the
comparison theorem for strongly converging spectral sequences does not apply.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence TauCeti.Examples.AdicNotFaithful

namespace TauCeti.Examples.AdicCompleteness

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic filtration `F^p = ℓ^p ℤ_ℓ` of the `ℤ`-module `ℤ_ℓ`, with `F^p = ℤ_ℓ` for
`p ≤ 0`. -/
noncomputable abbrev padic : FilteredObject (ModuleCat.{0} ℤ) ℤᵒᵖ :=
  adicFiltration (Ideal.span {(ℓ : ℤ)}) ℤ_[ℓ]

/-- The `ℓ`-adic filtration of the `ℤ`-module `ℤ_ℓ` is complete. -/
theorem isComplete_padic : (padic ℓ).IsComplete :=
  isComplete_adicFiltration _ _

/-- The inclusion `ℤ → ℤ_ℓ` sends `ℓ^p ℤ` into `ℓ^p ℤ_ℓ`. -/
lemma adic_step_le_comap (p : ℤ) :
    (Ideal.span {(ℓ : ℤ)} ^ p.toNat • ⊤ : Submodule ℤ ℤ) ≤
      (Ideal.span {(ℓ : ℤ)} ^ p.toNat • ⊤ : Submodule ℤ ℤ_[ℓ]).comap
        (Algebra.linearMap ℤ ℤ_[ℓ]) := fun x hx ↦ by
  rw [Submodule.mem_comap, Algebra.linearMap_apply, eq_intCast,
    PadicInt.intCast_mem_span_natCast_pow_smul_top_iff]
  exact (Ideal.mem_span_singleton_pow_smul_top_iff _ _ _).1 hx

/-- The inclusion `ℤ → ℤ_ℓ`, as a morphism of `ℓ`-adically filtered `ℤ`-modules. -/
noncomputable def incl : adic (ℓ : ℤ) ⟶ padic ℓ :=
  ofAntitoneHom (hF := antitone_adicFiltration_step _ _) (hG := antitone_adicFiltration_step _ _)
    (Algebra.linearMap ℤ ℤ_[ℓ]) (adic_step_le_comap ℓ)

/-- On elements, `incl ℓ` is the cast `ℤ → ℤ_ℓ`. -/
lemma incl_hom_apply (n : ℤ) : (incl ℓ).hom.hom n = (n : ℤ_[ℓ]) := by
  simp [incl]

/-- The inclusion `ℤ → ℤ_ℓ` induces a bijection `ℓ^p ℤ / ℓ^{p+1} ℤ → ℓ^p ℤ_ℓ / ℓ^{p+1} ℤ_ℓ` on
every graded piece. -/
theorem bijective_grMapOfAntitone_algebraLinearMap (p : ℤ) :
    Function.Bijective (grMapOfAntitone (Algebra.linearMap ℤ ℤ_[ℓ]) (adic_step_le_comap ℓ) p) := by
  have hle : (p + 1).toNat ≤ p.toNat + 1 := by lia
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    induction y using Submodule.Quotient.induction_on with | _ x
    simp only [LinearMap.mem_ker, grMapOfAntitone_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, LinearMap.coe_restrict_apply,
      Algebra.linearMap_apply, eq_intCast, PadicInt.intCast_mem_span_natCast_pow_smul_top_iff] at hy
    simpa [Submodule.Quotient.mk_eq_zero] using
      (Ideal.mem_span_singleton_pow_smul_top_iff _ _ _).2 hy
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ y
    obtain ⟨y, hy⟩ := y
    obtain ⟨u, rfl⟩ := (PadicInt.mem_span_natCast_pow_smul_top_iff _ _).1 hy
    -- `u ≡ a mod ℓ` for an integer `a`, so `ℓ^p u ≡ ℓ^p a mod ℓ^{p+1}`
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range u
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
    refine ⟨Submodule.Quotient.mk ⟨(ℓ : ℤ) ^ p.toNat * a,
      (Ideal.mem_span_singleton_pow_smul_top_iff _ _ _).2 (dvd_mul_right _ _)⟩, ?_⟩
    simp only [grMapOfAntitone_mk, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.coe_sub, LinearMap.coe_restrict_apply,
      Algebra.linearMap_apply, eq_intCast, PadicInt.mem_span_natCast_pow_smul_top_iff]
    refine (pow_dvd_pow _ hle).trans ?_
    obtain ⟨c, hc⟩ := ha
    exact ⟨-c, by push_cast; rw [pow_succ]; linear_combination -(ℓ : ℤ_[ℓ]) ^ p.toNat * hc⟩

/-- The inclusion `ℤ → ℤ_ℓ` is an isomorphism on every graded piece. -/
instance isIso_gr_map_incl (p : ℤ) : IsIso ((gr p).map (incl ℓ)) :=
  isIso_gr_map_ofAntitoneHom (hF := antitone_adicFiltration_step _ _)
    (hG := antitone_adicFiltration_step _ _) _ _ p (bijective_grMapOfAntitone_algebraLinearMap ℓ p)

/-- The spectral sequence of `adicConverging ℓ`, now converging weakly in degree `0` to `ℤ_ℓ`
with its `ℓ`-adic filtration, through the comparison isomorphisms of `adicConverging ℓ` followed
by the isomorphisms `gr^p(ℤ) ≅ gr^p(ℤ_ℓ)` induced by the inclusion. -/
noncomputable def padicConverging :
    WeaklyConvergingSpectralSequence (ModuleCat.{0} ℤ) assignment {0} where
  E := (adicConverging (ℓ : ℤ)).E
  H _ := padic ℓ
  V :=
    { hasLimitPageAt pq h := (adicConverging (ℓ : ℤ)).V.hasLimitPageAt pq h
      comparison pq h :=
        (adicConverging (ℓ : ℤ)).V.comparison pq h ≪≫ asIso ((gr _).map (incl ℓ))
      isZero_gr m _ s h := (h ⟨(s, m - s), rfl, by simp⟩).elim }

/-- The identity of the spectral sequence and the inclusion `ℤ → ℤ_ℓ` on the abutment form a
morphism of weakly converging spectral sequences. -/
noncomputable def inclHom : adicConverging (ℓ : ℤ) ⟶ padicConverging ℓ where
  f := 𝟙 _
  h _ := incl ℓ
  comm pq hpq := by
    dsimp only
    -- the limit-page instances of the source and target come from the two convergence
    -- structures, so `limitPageMap_id` matches only up to instances
    erw [limitPageMap_id, Category.id_comp]

/-- The spectral sequence component of `inclHom ℓ` is an isomorphism. -/
instance isIso_inclHom_f : IsIso (inclHom ℓ).f :=
  inferInstanceAs (IsIso (𝟙 _))

/-- **The abutment component of `inclHom ℓ` is not an isomorphism**: `1 / (1 + ℓ)` is an element
of `ℤ_ℓ` (as `ℓ` lies in the maximal ideal) which is not an integer. -/
theorem not_isIso_inclHom_h : ¬ IsIso ((inclHom ℓ).h 0) := by
  intro h
  have : IsIso (incl ℓ).hom := ((FilteredObject.isIso_iff _).1 h).1
  have hsurj : Function.Surjective (incl ℓ).hom.hom := (asIso (incl ℓ).hom).toLinearEquiv.surjective
  exact PadicInt.intCast_not_surjective fun y ↦ (hsurj y).imp fun n hn ↦ by
    rwa [incl_hom_apply] at hn

/-- `adicConverging ℓ` converges in degree `0` to `ℤ`: the `ℓ`-adic filtration of `ℤ` is
exhaustive and separated. This convergence to `ℤ` is not strong, as the `ℓ`-adic filtration of `ℤ`
is not complete (`TauCeti.Examples.DecreasingFiltration.not_isComplete_adicFiltration`); the same
spectral sequence converges strongly to `ℤ_ℓ` (`padicStrongConvergence`). -/
noncomputable def adicConvergence :
    (adicConverging (ℓ : ℤ)).E.Convergence assignment {0} (adicConverging (ℓ : ℤ)).H where
  toWeakConvergence := (adicConverging (ℓ : ℤ)).V
  isExhaustive _ _ := isExhaustive_adicFiltration _ _
  isSeparated _ _ := DecreasingFiltration.isSeparated_adicFiltration (by
    simpa using (Fact.out : ℓ.Prime).ne_one)

/-- `padicConverging ℓ` converges strongly in degree `0` to `ℤ_ℓ`. -/
noncomputable def padicStrongConvergence :
    (padicConverging ℓ).E.StrongConvergence assignment {0} (padicConverging ℓ).H where
  toWeakConvergence := (padicConverging ℓ).V
  isExhaustive _ _ := isExhaustive_adicFiltration _ _
  isSeparated _ _ := (isComplete_padic ℓ).isSeparated
  isComplete _ _ := isComplete_padic ℓ

/-- **Completeness is needed.** The morphism `inclHom ℓ`, from the converging spectral sequence
`adicConverging ℓ` (whose abutment `ℤ` is not complete) to the strongly converging
`padicConverging ℓ`, is an isomorphism on the spectral sequences but not on the abutments. -/
theorem isIso_inclHom_f_and_not_isIso_inclHom_h_and_not_isComplete_adic :
    IsIso (inclHom ℓ).f ∧ ¬ IsIso ((inclHom ℓ).h 0) ∧ ¬ (adic (ℓ : ℤ)).IsComplete :=
  ⟨inferInstance, not_isIso_inclHom_h ℓ,
    DecreasingFiltration.not_isComplete_adicFiltration
      (by exact_mod_cast (Fact.out : ℓ.Prime).two_le)⟩

end TauCeti.Examples.AdicCompleteness
