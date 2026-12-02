/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary

/-!
# Diamond operators on modular symbols

Let `Γ ≤ SL(2, ℤ)` act on an `R`-module `V` through a representation `ρ`. The group `Γ` acts on
the additive maps `φ : Δ₀ → V` on the degree-zero divisors on the cusps by
`(γ • φ)(D) = ρ(γ) φ(γ⁻¹ D)`, and on the functions `ψ : ℙ¹(ℚ) → V` on the cusps by
`(γ • ψ)(c) = ρ(γ) ψ(γ⁻¹ c)`. The modular symbols `Symb_Γ(V)` and the boundary symbols
`BSymb_Γ(V)` are exactly the fixed points of these actions, and restriction to `Δ₀` intertwines
them. In the right-action notation of Pollack–Stevens, `γ⁻¹ • φ` is the slash `φ ∣ γ`, with
`(φ ∣ γ)(D) = φ(γ D) ∣ γ`.

If `Γ` normalises a subgroup `Γ' ≤ Γ`, these actions preserve the symbols for `Γ'` (with the
restriction of `ρ` to `Γ'`), on which `Γ'` acts trivially. So `Γ / Γ'` acts on `Symb_{Γ'}(V)` and
on `BSymb_{Γ'}(V)`, the symbols for `Γ` are the fixed points, the restriction map
`BSymb_{Γ'}(V) → Symb_{Γ'}(V)` is equivariant, and the Eisenstein symbols `Eis_{Γ'}(V)` are
stable.

For `Γ₁(N) ⊴ Γ₀(N)` the quotient is `(ℤ/N)ˣ` through the lower-right entry
(`CongruenceSubgroup.Gamma0Map`), which gives the **diamond operators**: for a representation `ρ`
of `Γ₀(N)` and `d ∈ (ℤ/N)ˣ`, `⟨d⟩ φ = φ ∣ σ_d`, that is `(⟨d⟩ φ)(D) = ρ(σ_d)⁻¹ φ(σ_d D)`, for any
`σ_d ∈ Γ₀(N)` with lower-right entry `d` modulo `N`. Two choices of `σ_d` differ by an element of
`Γ₁(N)`, which fixes every `Γ₁(N)`-symbol. This is the identification of `Γ₀(N)/Γ₁(N)` by the
lower-right entry used for the diamond operators `TauCeti.diamondOp` on modular forms. Only an
action of `Γ₀(N)` on the coefficients is needed.

## Main definitions

* `TauCeti.ModularSymbol.homRep ρ`: the action of `Γ` on the additive maps `Δ₀ →+ V`.
* `TauCeti.ModularSymbol.cuspFunRep ρ`: the action of `Γ` on the functions `ℙ¹(ℚ) → V`.
* `TauCeti.ModularSymbol.symbNormalizerRep ρ h hn`,
  `TauCeti.ModularSymbol.bsymbNormalizerRep ρ h hn`: the action of `Γ` on `Symb_{Γ'}(V)` and on
  `BSymb_{Γ'}(V)` when `Γ` normalises `Γ' ≤ Γ`.
* `TauCeti.ModularSymbol.diamondSymb ρ`, `TauCeti.ModularSymbol.diamondBSymb ρ`: the diamond
  operators on `Symb_{Γ₁(N)}(V)` and on `BSymb_{Γ₁(N)}(V)`, as monoid homomorphisms from
  `(ℤ/N)ˣ` to the endomorphisms.

## Main results

* `TauCeti.ModularSymbol.mem_symb_iff_forall_homRep_eq`,
  `TauCeti.ModularSymbol.mem_bsymb_iff_forall_cuspFunRep_eq`: symbols are the fixed points.
* `TauCeti.ModularSymbol.restrictDivisor_cuspFunRep`: restriction to `Δ₀` is equivariant.
* `TauCeti.ModularSymbol.coe_mem_symb_iff_forall_symbNormalizerRep_eq`: descent,
  `Symb_Γ(V) = Symb_{Γ'}(V)^Γ`.
* `TauCeti.ModularSymbol.coe_diamondSymb_apply`: `(⟨d⟩ φ)(D) = ρ(g)⁻¹ φ(g D)` for every lift `g`
  of `d`.
* `TauCeti.ModularSymbol.coe_mem_symb_iff_forall_diamondSymb_eq`: the symbols fixed by every
  diamond operator are the `Γ₀(N)`-symbols.
* `TauCeti.ModularSymbol.coe_diamondSymb_neg_one`: `⟨-1⟩ φ = ρ(-1) ∘ φ`.
* `TauCeti.ModularSymbol.bsymbRes_comp_diamondBSymb`,
  `TauCeti.ModularSymbol.coe_diamondSymb_mem_eis`: the restriction map commutes with the diamond
  operators, which preserve `Eis_{Γ₁(N)}(V)`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  §1.2 and Definition 7.23 (diamond operators).
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup OnePoint Representation CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

section Action

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- **The action of `Γ` on additive maps on `Δ₀`**: `(γ • φ)(D) = ρ(γ) φ(γ⁻¹ D)`. -/
noncomputable def homRep : Representation R Γ (degreeZero ℤ →+ V) where
  toFun γ :=
    { toFun φ := (ρ γ).toAddMonoidHom.comp
        (φ.comp (degreeZeroRep ℤ ((γ : SL(2, ℤ))⁻¹)).toAddMonoidHom)
      map_add' φ ψ := by ext; simp
      map_smul' a φ := by ext; simp }
  map_one' := by ext; simp
  map_mul' γ η := by ext; simp

@[simp]
theorem homRep_apply (γ : Γ) (φ : degreeZero ℤ →+ V) (D : degreeZero ℤ) :
    homRep ρ γ φ D = ρ γ (φ (degreeZeroRep ℤ ((γ : SL(2, ℤ))⁻¹) D)) :=
  (rfl)

variable {ρ} in
/-- **Modular symbols are the fixed points** of the action of `Γ` on additive maps on `Δ₀`. -/
theorem mem_symb_iff_forall_homRep_eq {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ γ : Γ, homRep ρ γ φ = φ := by
  refine ⟨fun hφ γ ↦ ?_, fun h ↦ mem_symb_iff.2 fun γ D ↦ ?_⟩
  · ext D
    rw [homRep_apply, ← Subgroup.coe_inv, apply_degreeZeroRep hφ, self_inv_apply]
  · calc φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D)
        = homRep ρ γ φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) := by rw [h γ]
      _ = ρ γ (φ D) := by rw [homRep_apply, inv_self_apply]

/-- **The action of `Γ` on functions on the cusps**: `(γ • ψ)(c) = ρ(γ) ψ(γ⁻¹ c)`. -/
noncomputable def cuspFunRep : Representation R Γ (OnePoint ℚ → V) where
  toFun γ :=
    { toFun ψ c := ρ γ (ψ (mapGL ℚ ((γ : SL(2, ℤ))⁻¹) • c))
      map_add' ψ χ := by ext; simp
      map_smul' a ψ := by ext; simp }
  map_one' := by ext; simp
  map_mul' γ η := by ext; simp [mul_smul]

@[simp]
theorem cuspFunRep_apply (γ : Γ) (ψ : OnePoint ℚ → V) (c : OnePoint ℚ) :
    cuspFunRep ρ γ ψ c = ρ γ (ψ (mapGL ℚ ((γ : SL(2, ℤ))⁻¹) • c)) :=
  (rfl)

variable {ρ} in
/-- **Boundary symbols are the fixed points** of the action of `Γ` on functions on the cusps. -/
theorem mem_bsymb_iff_forall_cuspFunRep_eq {ψ : OnePoint ℚ → V} :
    ψ ∈ bsymb ρ ↔ ∀ γ : Γ, cuspFunRep ρ γ ψ = ψ := by
  refine ⟨fun hψ γ ↦ ?_, fun h ↦ mem_bsymb_iff.2 fun γ c ↦ ?_⟩
  · ext c
    rw [cuspFunRep_apply, ← Subgroup.coe_inv, apply_mapGL_smul hψ, self_inv_apply]
  · calc ψ (mapGL ℚ (γ : SL(2, ℤ)) • c)
        = cuspFunRep ρ γ ψ (mapGL ℚ (γ : SL(2, ℤ)) • c) := by rw [h γ]
      _ = ρ γ (ψ c) := by rw [cuspFunRep_apply, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
          one_smul]

/-- The action on additive maps on `Δ₀` of the restriction of `ρ` to `Γ' ≤ Γ` is the restriction
of the action of `Γ`. -/
theorem homRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    homRep (ρ.comp (Subgroup.inclusion h)) = (homRep ρ).comp (Subgroup.inclusion h) :=
  (rfl)

/-- The action on functions on the cusps of the restriction of `ρ` to `Γ' ≤ Γ` is the
restriction of the action of `Γ`. -/
theorem cuspFunRep_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    cuspFunRep (ρ.comp (Subgroup.inclusion h)) = (cuspFunRep ρ).comp (Subgroup.inclusion h) :=
  (rfl)

end Action

section Invariants

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- `Symb_Γ(V)` is the module of invariants of the action of `Γ` on additive maps on `Δ₀`. -/
theorem symb_eq_invariants : symb ρ = invariants (homRep ρ) :=
  Submodule.ext fun _ ↦ mem_symb_iff_forall_homRep_eq

/-- `BSymb_Γ(V)` is the module of invariants of the action of `Γ` on functions on the cusps. -/
theorem bsymb_eq_invariants : bsymb ρ = invariants (cuspFunRep ρ) :=
  Submodule.ext fun _ ↦ mem_bsymb_iff_forall_cuspFunRep_eq

end Invariants

section Restriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V)

/-- Restriction to `Δ₀` intertwines the actions of `Γ` on functions on the cusps and on additive
maps on `Δ₀`. -/
theorem restrictDivisor_cuspFunRep (γ : Γ) (ψ : OnePoint ℚ → V) :
    restrictDivisor R (cuspFunRep ρ γ ψ) = homRep ρ γ (restrictDivisor R ψ) :=
  addMonoidHom_ext_divisor fun a b ↦ by simp [degreeZeroGLRep_divisor, map_sub]

end Restriction

/-! ### The action of a normalising group on the symbols of a subgroup -/

section Normalizer

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {Γ Γ' : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V) (h : Γ' ≤ Γ) (hn : Γ ≤ Subgroup.normalizer (Γ' : Set SL(2, ℤ)))

include hn in
/-- If `Γ` normalises `Γ'`, then `γ ∈ Γ` maps the vectors fixed by `Γ'` to vectors fixed by `Γ'`:
`η γ x = γ (γ⁻¹ η γ) x` with `γ⁻¹ η γ ∈ Γ'`. -/
private theorem apply_inclusion_apply_of_forall {M : Type*} [AddCommMonoid M] [Module R M]
    (σ : Representation R Γ M) (γ : Γ) {x : M}
    (hx : ∀ η : Γ', σ (Subgroup.inclusion h η) x = x) (η : Γ') :
    σ (Subgroup.inclusion h η) (σ γ x) = σ γ x := by
  have hc : (γ : SL(2, ℤ))⁻¹ * η * γ ∈ Γ' :=
    (Subgroup.mem_normalizer_iff''.1 (hn γ.property) η).1 η.property
  have hη : Subgroup.inclusion h η * γ = γ * Subgroup.inclusion h ⟨_, hc⟩ :=
    Subtype.ext <| by simp [mul_assoc]
  rw [← mul_apply_eq_comp, ← map_mul, hη, map_mul, mul_apply_eq_comp, hx]

include hn in
/-- If `Γ` normalises `Γ' ≤ Γ`, the action of `Γ` on additive maps on `Δ₀` preserves the
modular symbols for `Γ'`. -/
theorem homRep_mem_symb_comp_inclusion (γ : Γ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion h))) :
    homRep ρ γ φ ∈ symb (ρ.comp (Subgroup.inclusion h)) := by
  rw [mem_symb_iff_forall_homRep_eq, homRep_comp_inclusion] at hφ ⊢
  exact apply_inclusion_apply_of_forall h hn (homRep ρ) γ hφ

include hn in
/-- If `Γ` normalises `Γ' ≤ Γ`, the action of `Γ` on functions on the cusps preserves the
boundary symbols for `Γ'`. -/
theorem cuspFunRep_mem_bsymb_comp_inclusion (γ : Γ) {ψ : OnePoint ℚ → V}
    (hψ : ψ ∈ bsymb (ρ.comp (Subgroup.inclusion h))) :
    cuspFunRep ρ γ ψ ∈ bsymb (ρ.comp (Subgroup.inclusion h)) := by
  rw [mem_bsymb_iff_forall_cuspFunRep_eq, cuspFunRep_comp_inclusion] at hψ ⊢
  exact apply_inclusion_apply_of_forall h hn (cuspFunRep ρ) γ hψ

/-- **The action of a normalising group on modular symbols.** If `Γ` normalises `Γ' ≤ Γ`, then
`Γ` acts on `Symb_{Γ'}(V)` by `(γ • φ)(D) = ρ(γ) φ(γ⁻¹ D)`. The subgroup `Γ'` acts trivially
(`TauCeti.ModularSymbol.symbNormalizerRep_inclusion`), and the fixed symbols are the modular
symbols for `Γ` (`TauCeti.ModularSymbol.coe_mem_symb_iff_forall_symbNormalizerRep_eq`). -/
noncomputable def symbNormalizerRep :
    Representation R Γ (symb (ρ.comp (Subgroup.inclusion h))) :=
  (homRep ρ).subrepresentation _ fun γ _ hφ ↦ homRep_mem_symb_comp_inclusion ρ h hn γ hφ

@[simp]
theorem coe_symbNormalizerRep_apply (γ : Γ) (φ : symb (ρ.comp (Subgroup.inclusion h))) :
    (symbNormalizerRep ρ h hn γ φ : degreeZero ℤ →+ V) = homRep ρ γ φ :=
  (rfl)

/-- The subgroup `Γ'` acts trivially on its own modular symbols. -/
@[simp]
theorem symbNormalizerRep_inclusion (η : Γ') :
    symbNormalizerRep ρ h hn (Subgroup.inclusion h η) = 1 := by
  ext φ : 2
  rw [coe_symbNormalizerRep_apply, ← MonoidHom.comp_apply (homRep ρ), ← homRep_comp_inclusion,
    mem_symb_iff_forall_homRep_eq.1 φ.property η, one_apply_eq_self]

/-- **Descent of modular symbols.** A modular symbol for `Γ'` is a modular symbol for the
normalising group `Γ` exactly when it is fixed by the action of `Γ`. -/
theorem coe_mem_symb_iff_forall_symbNormalizerRep_eq (φ : symb (ρ.comp (Subgroup.inclusion h))) :
    (φ : degreeZero ℤ →+ V) ∈ symb ρ ↔ ∀ γ : Γ, symbNormalizerRep ρ h hn γ φ = φ := by
  simp only [mem_symb_iff_forall_homRep_eq, Subtype.ext_iff, coe_symbNormalizerRep_apply]

/-- **The action of a normalising group on boundary symbols.** If `Γ` normalises `Γ' ≤ Γ`, then
`Γ` acts on `BSymb_{Γ'}(V)` by `(γ • ψ)(c) = ρ(γ) ψ(γ⁻¹ c)`. -/
noncomputable def bsymbNormalizerRep :
    Representation R Γ (bsymb (ρ.comp (Subgroup.inclusion h))) :=
  (cuspFunRep ρ).subrepresentation _ fun γ _ hψ ↦ cuspFunRep_mem_bsymb_comp_inclusion ρ h hn γ hψ

@[simp]
theorem coe_bsymbNormalizerRep_apply (γ : Γ) (ψ : bsymb (ρ.comp (Subgroup.inclusion h))) :
    (bsymbNormalizerRep ρ h hn γ ψ : OnePoint ℚ → V) = cuspFunRep ρ γ ψ :=
  (rfl)

/-- The subgroup `Γ'` acts trivially on its own boundary symbols. -/
@[simp]
theorem bsymbNormalizerRep_inclusion (η : Γ') :
    bsymbNormalizerRep ρ h hn (Subgroup.inclusion h η) = 1 := by
  ext ψ : 2
  rw [coe_bsymbNormalizerRep_apply, ← MonoidHom.comp_apply (cuspFunRep ρ),
    ← cuspFunRep_comp_inclusion, mem_bsymb_iff_forall_cuspFunRep_eq.1 ψ.property η,
    one_apply_eq_self]

/-- A boundary symbol for `Γ'` is a boundary symbol for the normalising group `Γ` exactly when
it is fixed by the action of `Γ`. -/
theorem coe_mem_bsymb_iff_forall_bsymbNormalizerRep_eq
    (ψ : bsymb (ρ.comp (Subgroup.inclusion h))) :
    (ψ : OnePoint ℚ → V) ∈ bsymb ρ ↔ ∀ γ : Γ, bsymbNormalizerRep ρ h hn γ ψ = ψ := by
  simp only [mem_bsymb_iff_forall_cuspFunRep_eq, Subtype.ext_iff, coe_bsymbNormalizerRep_apply]

end Normalizer

section NormalizerRestriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {Γ Γ' : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V) (h : Γ' ≤ Γ) (hn : Γ ≤ Subgroup.normalizer (Γ' : Set SL(2, ℤ)))

/-- The restriction map `BSymb_{Γ'}(V) → Symb_{Γ'}(V)` is equivariant for the actions of the
normalising group `Γ`. -/
theorem bsymbRes_comp_bsymbNormalizerRep (γ : Γ) :
    bsymbRes (ρ.comp (Subgroup.inclusion h)) ∘ₗ bsymbNormalizerRep ρ h hn γ =
      symbNormalizerRep ρ h hn γ ∘ₗ bsymbRes (ρ.comp (Subgroup.inclusion h)) := by
  ext ψ : 2
  simp only [LinearMap.comp_apply, coe_bsymbRes, coe_bsymbNormalizerRep_apply,
    coe_symbNormalizerRep_apply, restrictDivisor_cuspFunRep]

include hn in
/-- If `Γ` normalises `Γ' ≤ Γ`, the action of `Γ` on additive maps on `Δ₀` preserves the
Eisenstein symbols for `Γ'`. -/
theorem homRep_mem_eis_comp_inclusion (γ : Γ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ eis (ρ.comp (Subgroup.inclusion h))) :
    homRep ρ γ φ ∈ eis (ρ.comp (Subgroup.inclusion h)) := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.1 hφ
  rw [← restrictDivisor_cuspFunRep]
  exact restrictDivisor_mem_eis (cuspFunRep_mem_bsymb_comp_inclusion ρ h hn γ hψ)

end NormalizerRestriction

/-! ### Diamond operators -/

section Diamond

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {N : ℕ}

/-- A representation `σ` of `Γ₀(N)` that is trivial on `Γ₁(N)`, read as the right action
`d ↦ σ(g)⁻¹` of `(ℤ/N)ˣ`, where `g ∈ Γ₀(N)` is any lift of `d` (`diamondLift_apply`). Since
`(ℤ/N)ˣ` is commutative, a right action is again a monoid homomorphism. -/
private noncomputable def diamondLift {M : Type*} [AddCommMonoid M] [Module R M]
    (σ : Representation R (Gamma0 N) M)
    (hσ : ∀ g : Gamma0 N, (g : SL(2, ℤ)) ∈ Gamma1 N → σ g = 1) :
    Representation R (ZMod N)ˣ M :=
  (Units.coeHom _).comp
    (((Gamma0Map N).toHomUnits.liftOfSurjective Gamma0Map_toHomUnits_surjective
      ⟨σ.toHomUnits, fun g hg ↦ Units.ext <| by
        simpa using hσ g ((mem_Gamma1_iff_toHomUnits_eq_one g).2 hg)⟩).comp invMonoidHom)

private theorem diamondLift_apply {M : Type*} [AddCommMonoid M] [Module R M]
    (σ : Representation R (Gamma0 N) M)
    (hσ : ∀ g : Gamma0 N, (g : SL(2, ℤ)) ∈ Gamma1 N → σ g = 1) {d : (ZMod N)ˣ}
    (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondLift σ hσ d = σ g⁻¹ := by
  subst hg
  rw [diamondLift, MonoidHom.comp_apply, MonoidHom.comp_apply, invMonoidHom_apply, ← map_inv,
    MonoidHom.liftOfRightInverse_comp_apply, Units.coeHom_apply, MonoidHom.coe_toHomUnits]

variable (ρ : Representation R (Gamma0 N) V)

/-- **The diamond operators on modular symbols.** For a representation `ρ` of `Γ₀(N)` on `V`, the
unit `d ∈ (ℤ/N)ˣ` acts on the modular symbols `Symb_{Γ₁(N)}(V)` for the restriction of `ρ` to
`Γ₁(N)` by `⟨d⟩ φ = φ ∣ g`, that is `(⟨d⟩ φ)(D) = ρ(g)⁻¹ φ(g D)`, for any `g ∈ Γ₀(N)` whose
lower-right entry is `d` modulo `N` (`TauCeti.ModularSymbol.coe_diamondSymb_apply`). -/
noncomputable def diamondSymb :
    Representation R (ZMod N)ˣ (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  diamondLift (symbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N))
    fun g hg ↦ symbNormalizerRep_inclusion ρ _ _ ⟨g, hg⟩

/-- `⟨d⟩` is the action of the inverse of any lift `g ∈ Γ₀(N)` of `d`. -/
theorem diamondSymb_eq {d : (ZMod N)ˣ} (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondSymb ρ d =
      symbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N) g⁻¹ :=
  diamondLift_apply _ _ g hg

/-- **Evaluation of the diamond operators**: `(⟨d⟩ φ)(D) = ρ(g)⁻¹ φ(g D)` for any `g ∈ Γ₀(N)`
whose lower-right entry is `d` modulo `N`. -/
theorem coe_diamondSymb_apply {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) (D : degreeZero ℤ) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) D =
      ρ g⁻¹ ((φ : degreeZero ℤ →+ V) (degreeZeroRep ℤ (g : SL(2, ℤ)) D)) := by
  rw [diamondSymb_eq ρ g hg, coe_symbNormalizerRep_apply, homRep_apply, Subgroup.coe_inv, inv_inv]

/-- **The diamond-fixed symbols are the `Γ₀(N)`-symbols**: a modular symbol for `Γ₁(N)` is a
modular symbol for `Γ₀(N)` exactly when every diamond operator fixes it. -/
theorem coe_mem_symb_iff_forall_diamondSymb_eq
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (φ : degreeZero ℤ →+ V) ∈ symb ρ ↔ ∀ d : (ZMod N)ˣ, diamondSymb ρ d φ = φ := by
  rw [coe_mem_symb_iff_forall_symbNormalizerRep_eq _ _ (Gamma0_le_normalizer_Gamma1 N)]
  refine ⟨fun h d ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
    rw [diamondSymb_eq ρ g hg, h]
  · rw [← inv_inv g, ← diamondSymb_eq ρ g⁻¹ rfl, h]

/-- **`⟨-1⟩` acts through `ρ(-1)`.** The central element `-1 ∈ Γ₀(N)` fixes every cusp, so the
diamond operator `⟨-1⟩` is `φ ↦ ρ(-1) ∘ φ`. -/
theorem coe_diamondSymb_neg_one (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ (-1) φ : degreeZero ℤ →+ V) =
      (ρ (Gamma0.negOne N)).toAddMonoidHom.comp (φ : degreeZero ℤ →+ V) := by
  have hinv : (Gamma0.negOne N)⁻¹ = Gamma0.negOne N := Subtype.ext <| by simp
  ext D
  -- `-1` acts trivially on the cusps, hence on `Δ₀`.
  have hD : degreeZeroRep ℤ (Gamma0.negOne N : SL(2, ℤ)) D = D := Subtype.ext <| by
    simp [Gamma0.coe_negOne, ofMulAction_def]
  rw [coe_diamondSymb_apply ρ (Gamma0.negOne N)
    (Units.ext ((MonoidHom.coe_toHomUnits _ _).trans Gamma0Map_negOne)), hinv, hD]
  simp

/-- **The diamond operators on boundary symbols.** For a representation `ρ` of `Γ₀(N)` on `V`,
the unit `d ∈ (ℤ/N)ˣ` acts on the boundary symbols `BSymb_{Γ₁(N)}(V)` for the restriction of `ρ`
to `Γ₁(N)` by `(⟨d⟩ ψ)(c) = ρ(g)⁻¹ ψ(g c)`, for any `g ∈ Γ₀(N)` whose lower-right entry is `d`
modulo `N` (`TauCeti.ModularSymbol.coe_diamondBSymb_apply`). -/
noncomputable def diamondBSymb :
    Representation R (ZMod N)ˣ (bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  diamondLift (bsymbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N))
    fun g hg ↦ bsymbNormalizerRep_inclusion ρ _ _ ⟨g, hg⟩

/-- `⟨d⟩` on boundary symbols is the action of the inverse of any lift `g ∈ Γ₀(N)` of `d`. -/
theorem diamondBSymb_eq {d : (ZMod N)ˣ} (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = d) :
    diamondBSymb ρ d =
      bsymbNormalizerRep ρ (Gamma1_le_Gamma0 N) (Gamma0_le_normalizer_Gamma1 N) g⁻¹ :=
  diamondLift_apply _ _ g hg

/-- **Evaluation of the diamond operators on boundary symbols**: `(⟨d⟩ ψ)(c) = ρ(g)⁻¹ ψ(g c)` for
any `g ∈ Γ₀(N)` whose lower-right entry is `d` modulo `N`. -/
theorem coe_diamondBSymb_apply {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (ψ : bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) (c : OnePoint ℚ) :
    (diamondBSymb ρ d ψ : OnePoint ℚ → V) c =
      ρ g⁻¹ ((ψ : OnePoint ℚ → V) (mapGL ℚ (g : SL(2, ℤ)) • c)) := by
  rw [diamondBSymb_eq ρ g hg, coe_bsymbNormalizerRep_apply, cuspFunRep_apply, Subgroup.coe_inv,
    inv_inv]

/-- A boundary symbol for `Γ₁(N)` is a boundary symbol for `Γ₀(N)` exactly when every diamond
operator fixes it. -/
theorem coe_mem_bsymb_iff_forall_diamondBSymb_eq
    (ψ : bsymb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (ψ : OnePoint ℚ → V) ∈ bsymb ρ ↔ ∀ d : (ZMod N)ˣ, diamondBSymb ρ d ψ = ψ := by
  rw [coe_mem_bsymb_iff_forall_bsymbNormalizerRep_eq _ _ (Gamma0_le_normalizer_Gamma1 N)]
  refine ⟨fun h d ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
    rw [diamondBSymb_eq ρ g hg, h]
  · rw [← inv_inv g, ← diamondBSymb_eq ρ g⁻¹ rfl, h]

end Diamond

section DiamondRestriction

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V] {N : ℕ}
  (ρ : Representation R (Gamma0 N) V)

/-- The restriction map `BSymb_{Γ₁(N)}(V) → Symb_{Γ₁(N)}(V)` commutes with the diamond
operators. -/
theorem bsymbRes_comp_diamondBSymb (d : (ZMod N)ˣ) :
    bsymbRes (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) ∘ₗ diamondBSymb ρ d =
      diamondSymb ρ d ∘ₗ bsymbRes (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondBSymb_eq ρ g hg, diamondSymb_eq ρ g hg, bsymbRes_comp_bsymbNormalizerRep]

/-- **The diamond operators preserve the Eisenstein symbols** `Eis_{Γ₁(N)}(V)`. -/
theorem coe_diamondSymb_mem_eis (d : (ZMod N)ˣ)
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))}
    (hφ : (φ : degreeZero ℤ →+ V) ∈ eis (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) ∈
      eis (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  rw [diamondSymb_eq ρ g hg, coe_symbNormalizerRep_apply]
  exact homRep_mem_eis_comp_inclusion ρ _ (Gamma0_le_normalizer_Gamma1 N) _ hφ

end DiamondRestriction

end TauCeti.ModularSymbol
