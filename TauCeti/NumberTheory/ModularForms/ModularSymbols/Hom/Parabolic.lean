/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Parabolic cohomology and modular symbols modulo Eisenstein symbols

Let `Γ ≤ SL(2, ℤ)` act on an `R`-module `V` through a representation `ρ`. The **parabolic
cohomology** `H¹_par(Γ, V)` is the submodule of `H¹(Γ, V)` of the classes whose restriction to the
stabiliser `Γ_c` of every cusp `c ∈ ℙ¹(ℚ)` vanishes; on cocycles, a cocycle represents a parabolic
class iff it is a coboundary on each cusp stabiliser, with a coboundary depending on the cusp. This
is the cohomological target of the Eichler–Shimura isomorphism: a cusp form of weight `k + 2` and
level `Γ` gives a parabolic class with coefficients in the binary forms of degree `k`.

Since `Γ_{γ c} = γ Γ_c γ⁻¹` (`TauCeti.ModularSymbol.cuspStabilizer_smul_eq_map_conj`) and a class
restricts to zero on a subgroup iff it restricts to zero on its conjugates
(`groupCohomology.resNatTrans_app_map_conj_eq_zero_iff`), it suffices to test one cusp in each
`Γ`-orbit, so `H¹_par(Γ, V)` is the kernel of `H¹(Γ, V) → ∏_c H¹(Γ_c, V)` for any choice of orbit
representatives `c`.

The boundary exact sequence of modular symbols
(`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology`) identifies the image of the
connecting map `δ : Symb_Γ(V) → H¹(Γ, V)` with `H¹_par(Γ, V)` and its kernel with the Eisenstein
symbols `Eis_Γ(V)`. Hence `δ` induces an isomorphism
`Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)`, for every subgroup `Γ` and every representation `V`, with no
invertibility hypothesis. For the full modular group with trivial coefficients both sides vanish.

## Main definitions

* `TauCeti.ModularSymbol.parabolicH1 ρ`: the parabolic cohomology `H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.parabolicCharacter ρ`: for a trivial action `ρ`, the injective map from
  `H¹_par(Γ, V)` to the characters `Γ → V`.
* `TauCeti.ModularSymbol.parabolicH1Map f φ hf`: the map `H¹_par(Γ, V) → H¹_par(Γ', V')` induced by
  an equivariant map `φ : V → V'` and a homomorphism `f : Γ' → Γ` that maps cusp stabilisers into
  cusp stabilisers; `TauCeti.ModularSymbol.parabolicH1Res ρ ρ' h hρ` is the restriction to a
  subgroup `Γ' ≤ Γ`.
* `TauCeti.ModularSymbol.toParabolicH1 ρ`: the map `δ : Symb_Γ(V) → H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.symbQuotEisEquiv ρ`: the isomorphism
  `Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)` induced by `δ`.

## Main results

* `TauCeti.ModularSymbol.H1π_mem_parabolicH1_iff`: the class of a cocycle is parabolic iff the
  cocycle is a coboundary on every cusp stabiliser.
* `TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`: one cusp in each
  `Γ`-orbit suffices.
* `TauCeti.ModularSymbol.mem_parabolicH1_iff_of_isTrivial`: for a trivial action, a class is
  parabolic iff the corresponding character of `Γ` vanishes on the elements of trace `±2`.
* `TauCeti.ModularSymbol.mem_range_parabolicCharacter_iff`: the characters of the parabolic classes
  are those that vanish on the elements of trace `±2`.
* `TauCeti.ModularSymbol.range_toH1`: the image of `δ` is `H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.ker_toParabolicH1` and `TauCeti.ModularSymbol.toParabolicH1_surjective`:
  `δ : Symb_Γ(V) → H¹_par(Γ, V)` is surjective with kernel `Eis_Γ(V)`.
* `TauCeti.ModularSymbol.parabolicH1_eq_bot_of_isTrivial`: `H¹_par(SL(2, ℤ), V) = 0` for a
  trivial action.

## Implementation notes

Following Wiese, Proposition 4.14, the parabolic condition asks that each restriction is a
coboundary. Wiese's Definition 6.12 instead asks for a cocycle whose restrictions to the cusp
stabilisers are zero as cocycles; the two predicates on cocycles are different, and only the
former is invariant under adding a coboundary.

## References

* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Proposition 4.14, Theorem 5.9 (the homological counterpart) and Definition 6.12.
* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
-/

public section

open Matrix.SpecialLinearGroup OnePoint Representation groupCohomology CategoryTheory
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {Γ Γ' : Subgroup SL(2, ℤ)}

/-! ### Parabolic cohomology -/

section ParabolicH1

variable (ρ : Representation R Γ V)

/-- **Parabolic cohomology** `H¹_par(Γ, V)`: the classes in `H¹(Γ, V)` whose restriction to the
stabiliser `Γ_c` of every cusp `c ∈ ℙ¹(ℚ)` vanishes. One cusp in each `Γ`-orbit suffices
(`TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`). -/
noncomputable def parabolicH1 : Submodule R (H1 (Rep.of ρ)) :=
  ⨅ c : OnePoint ℚ,
    LinearMap.ker ((resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ)).hom

variable {ρ}

/-- A class is parabolic iff its restriction to the stabiliser of every cusp vanishes. -/
@[simp]
theorem mem_parabolicH1_iff {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  simp only [parabolicH1, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The class of a cocycle `f` is parabolic iff, for every cusp `c`, `f` is a coboundary
`γ ↦ ρ(γ) v - v` on the stabiliser `Γ_c`, for some `v` depending on `c`. -/
theorem H1π_mem_parabolicH1_iff (f : cocycles₁ (Rep.of ρ)) :
    H1π (Rep.of ρ) f ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, ∃ v : V, ∀ γ ∈ cuspStabilizer Γ c, ρ γ v - v = f γ := by
  rw [mem_parabolicH1_iff]
  exact forall_congr' fun c ↦ resNatTrans_app_H1π_eq_zero_iff (Rep.of ρ) f

/-- **One cusp in each orbit suffices.** If every `Γ`-orbit of cusps meets `s`, a class is
parabolic iff its restriction to the stabiliser of every cusp in `s` vanishes. -/
theorem mem_parabolicH1_iff_of_forall_exists_smul_mem {s : Set (OnePoint ℚ)}
    (hs : ∀ c : OnePoint ℚ, ∃ γ : Γ, mapGL ℚ (γ : SL(2, ℤ)) • c ∈ s) {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c ∈ s, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  refine ⟨fun h c _ ↦ mem_parabolicH1_iff.1 h c, fun h ↦ mem_parabolicH1_iff.2 fun c ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hs c
  rw [← resNatTrans_app_map_conj_eq_zero_iff _ γ, ← cuspStabilizer_smul_eq_map_conj]
  exact h _ hγ

/-- **Parabolic classes with trivial coefficients.** For a trivial action, a class in `H¹(Γ, V)` is
parabolic iff the corresponding homomorphism `Γ → V` vanishes on the elements of trace `2` or
`-2`. -/
theorem mem_parabolicH1_iff_of_isTrivial [ρ.IsTrivial] {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔ ∀ γ : Γ, |(γ : SL(2, ℤ)).val.trace| = 2 →
      (H1IsoOfIsTrivial (Rep.of ρ)).hom y (Additive.ofMul γ) = 0 := by
  have key (c : OnePoint ℚ) :=
    map₁_eq_zero_iff_of_isTrivial (cuspStabilizer Γ c).subtype (Rep.of ρ) y
  simp only [mem_parabolicH1_iff, resNatTrans_app]
  refine ⟨fun h γ hγ ↦ ?_, fun h c ↦ (key c).2 fun γ ↦
    h γ (exists_mem_cuspStabilizer_iff.1 ⟨c, γ.property⟩)⟩
  obtain ⟨c, hc⟩ := exists_mem_cuspStabilizer_iff.2 hγ
  exact (key c).1 (h c) ⟨γ, hc⟩

/-! ### Pullback and restriction of parabolic classes -/

section Map

variable {V' V'' : Type} [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']
  {Γ'' : Subgroup SL(2, ℤ)} {ρ' : Representation R Γ' V'} {ρ'' : Representation R Γ'' V''}

/-- **Functoriality of parabolic cohomology.** Let `f : Γ' → Γ` be a homomorphism between subgroups
of `SL(2, ℤ)` that maps the stabiliser of every cusp into the stabiliser of some cusp. Together with
a `Γ'`-equivariant map `φ : V → V'`, where `Γ'` acts on `V` through `f`, it induces a map
`H¹_par(Γ, V) → H¹_par(Γ', V')`. -/
noncomputable def parabolicH1Map (f : Γ' →* Γ) (φ : Rep.res f (Rep.of ρ) ⟶ Rep.of ρ')
    (hf : ∀ c, ∃ c', (cuspStabilizer Γ' c).map f ≤ cuspStabilizer Γ c') :
    parabolicH1 ρ →ₗ[R] parabolicH1 ρ' :=
  (groupCohomology.map f φ 1).hom.restrict fun x hx ↦ by
    induction x using H1_induction_on with | h F => ?_
    rw [H1π_comp_map_apply, H1π_mem_parabolicH1_iff]
    intro c
    obtain ⟨c', hc'⟩ := hf c
    obtain ⟨v, hv⟩ := (H1π_mem_parabolicH1_iff F).1 hx c'
    refine ⟨φ.hom v, fun γ hγ ↦ ?_⟩
    have hφ : φ.hom (ρ (f γ) v) = ρ' γ (φ.hom v) := by simpa using Rep.hom_comm_apply φ γ v
    rw [TauCeti.groupCohomology.mapCocycles₁_apply, ← hv _ (hc' ⟨γ, hγ, rfl⟩), map_sub, hφ]

/-- The class in `H¹(Γ', V')` underlying the image of a parabolic class under
`TauCeti.ModularSymbol.parabolicH1Map` is its image in group cohomology. -/
@[simp]
theorem coe_parabolicH1Map_apply {f : Γ' →* Γ} (φ : Rep.res f (Rep.of ρ) ⟶ Rep.of ρ')
    (hf : ∀ c, ∃ c', (cuspStabilizer Γ' c).map f ≤ cuspStabilizer Γ c') (x : parabolicH1 ρ) :
    (parabolicH1Map f φ hf x : H1 (Rep.of ρ')) =
      groupCohomology.map f φ 1 (x : H1 (Rep.of ρ)) :=
  (rfl)

/-- The map of parabolic classes induced by the identities is the identity. -/
@[simp]
theorem parabolicH1Map_id
    (hf : ∀ c, ∃ c', (cuspStabilizer Γ c).map (MonoidHom.id Γ) ≤ cuspStabilizer Γ c') :
    parabolicH1Map (MonoidHom.id Γ) (𝟙 (Rep.of ρ)) hf = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_parabolicH1Map_apply, groupCohomology.map_id, ModuleCat.id_apply, LinearMap.id_apply]

/-- The map of parabolic classes induced by a composition is the composition of the maps. -/
theorem parabolicH1Map_comp {f : Γ' →* Γ} {g : Γ'' →* Γ'} (φ : Rep.res f (Rep.of ρ) ⟶ Rep.of ρ')
    (ψ : Rep.res g (Rep.of ρ') ⟶ Rep.of ρ'')
    (hf : ∀ c, ∃ c', (cuspStabilizer Γ' c).map f ≤ cuspStabilizer Γ c')
    (hg : ∀ c, ∃ c', (cuspStabilizer Γ'' c).map g ≤ cuspStabilizer Γ' c')
    (hfg : ∀ c, ∃ c', (cuspStabilizer Γ'' c).map (f.comp g) ≤ cuspStabilizer Γ c') :
    parabolicH1Map (f.comp g) ((Rep.resFunctor g).map φ ≫ ψ) hfg =
      parabolicH1Map g ψ hg ∘ₗ parabolicH1Map f φ hf :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, coe_parabolicH1Map_apply, coe_parabolicH1Map_apply,
      coe_parabolicH1Map_apply, groupCohomology.map_comp, ModuleCat.comp_apply]

end Map

section Res

variable {Γ'' : Subgroup SL(2, ℤ)} {ρ' : Representation R Γ' V} {ρ'' : Representation R Γ'' V}

variable (ρ ρ') in
/-- **Restriction of parabolic classes** to a subgroup `Γ' ≤ Γ`, for a representation `ρ` of `Γ`
whose restriction to `Γ'` is `ρ'`. -/
noncomputable def parabolicH1Res (h : Γ' ≤ Γ) (hρ : ∀ γ, ρ' γ = ρ (Subgroup.inclusion h γ)) :
    parabolicH1 ρ →ₗ[R] parabolicH1 ρ' :=
  parabolicH1Map (Subgroup.inclusion h) (Rep.ofHom ⟨LinearMap.id, fun γ ↦ by ext; simp [hρ]⟩)
    fun c ↦ ⟨c, by rintro _ ⟨γ, hγ, rfl⟩; simpa using hγ⟩

/-- Restriction of parabolic classes is `TauCeti.ModularSymbol.parabolicH1Map` for the inclusion of
the subgroup and the identity of the coefficients. -/
theorem parabolicH1Res_def (h : Γ' ≤ Γ) (hρ : ∀ γ, ρ' γ = ρ (Subgroup.inclusion h γ)) :
    parabolicH1Res ρ ρ' h hρ =
      parabolicH1Map (Subgroup.inclusion h) (Rep.ofHom ⟨LinearMap.id, fun γ ↦ by ext; simp [hρ]⟩)
        fun c ↦ ⟨c, by rintro _ ⟨γ, hγ, rfl⟩; simpa using hγ⟩ :=
  (rfl)

/-- The class in `H¹(Γ', V)` underlying the restriction of a parabolic class to `Γ' ≤ Γ` is its
pullback in group cohomology along the inclusion. -/
@[simp]
theorem coe_parabolicH1Res_apply (h : Γ' ≤ Γ) (hρ : ∀ γ, ρ' γ = ρ (Subgroup.inclusion h γ))
    (x : parabolicH1 ρ) :
    (parabolicH1Res ρ ρ' h hρ x : H1 (Rep.of ρ')) =
      groupCohomology.map (A := Rep.of ρ) (B := Rep.of ρ') (Subgroup.inclusion h)
        (Rep.ofHom ⟨LinearMap.id, fun γ ↦ by ext; simp [hρ]⟩) 1 (x : H1 (Rep.of ρ)) := by
  rw [parabolicH1Res_def, coe_parabolicH1Map_apply]

/-- Restriction of parabolic classes from `Γ` to `Γ` is the identity. -/
@[simp]
theorem parabolicH1Res_refl (h : Γ ≤ Γ) (hρ : ∀ γ, ρ γ = ρ (Subgroup.inclusion h γ)) :
    parabolicH1Res ρ ρ h hρ = LinearMap.id :=
  -- by definition, the inclusion of `Γ` in itself is the identity homomorphism, and the identity of
  -- `V` as a morphism of representations is the identity morphism `𝟙`
  parabolicH1Map_id _

/-- Restriction of parabolic classes is transitive. -/
theorem parabolicH1Res_comp (h : Γ' ≤ Γ) (h' : Γ'' ≤ Γ')
    (hρ : ∀ γ, ρ' γ = ρ (Subgroup.inclusion h γ))
    (hρ' : ∀ γ, ρ'' γ = ρ' (Subgroup.inclusion h' γ)) :
    parabolicH1Res ρ' ρ'' h' hρ' ∘ₗ parabolicH1Res ρ ρ' h hρ =
      parabolicH1Res ρ ρ'' (h'.trans h) fun γ ↦ (hρ' γ).trans (hρ _) :=
  -- by definition, the inclusions of `Γ''` in `Γ'` and of `Γ'` in `Γ` compose to the inclusion of
  -- `Γ''` in `Γ`, and the identity of `V` composes with itself to the identity of `V`
  (parabolicH1Map_comp _ _ _ _ _).symm

end Res

/-! ### Parabolic classes with trivial coefficients as characters -/

variable (ρ) in
/-- For a trivial action on `V`, the character `Γ → V` of a parabolic class in `H¹(Γ, V)`. -/
noncomputable def parabolicCharacter [ρ.IsTrivial] : parabolicH1 ρ →ₗ[R] (Additive Γ →+ V) :=
  (H1IsoOfIsTrivial (Rep.of ρ)).toLinearEquiv.toLinearMap.domRestrict (parabolicH1 ρ)

/-- The character of a parabolic class is its image under
`groupCohomology.H1IsoOfIsTrivial`. -/
theorem parabolicCharacter_apply [ρ.IsTrivial] (x : parabolicH1 ρ) :
    parabolicCharacter ρ x = (H1IsoOfIsTrivial (Rep.of ρ)).hom (x : H1 (Rep.of ρ)) :=
  (rfl)

/-- For a trivial action, a parabolic class is determined by its character. -/
theorem parabolicCharacter_injective [ρ.IsTrivial] : Function.Injective (parabolicCharacter ρ) :=
  -- by definition, the character is the value of a linear equivalence at the underlying class
  (H1IsoOfIsTrivial (Rep.of ρ)).toLinearEquiv.injective.comp Subtype.val_injective

@[simp]
theorem parabolicCharacter_inj [ρ.IsTrivial] {x y : parabolicH1 ρ} :
    parabolicCharacter ρ x = parabolicCharacter ρ y ↔ x = y :=
  parabolicCharacter_injective.eq_iff

/-- The characters of the parabolic classes are the characters that vanish on the elements of trace
`2` or `-2`. -/
theorem mem_range_parabolicCharacter_iff [ρ.IsTrivial] {ψ : Additive Γ →+ V} :
    ψ ∈ LinearMap.range (parabolicCharacter ρ) ↔
      ∀ γ : Γ, |(γ : SL(2, ℤ)).val.trace| = 2 → ψ (Additive.ofMul γ) = 0 := by
  rw [parabolicCharacter, LinearMap.range_domRestrict, Submodule.mem_map_equiv,
    mem_parabolicH1_iff_of_isTrivial, ← Iso.toLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The character of a parabolic class vanishes on the elements of trace `2` or `-2`. -/
theorem parabolicCharacter_apply_ofMul_eq_zero [ρ.IsTrivial] (x : parabolicH1 ρ)
    {γ : Γ} (hγ : |(γ : SL(2, ℤ)).val.trace| = 2) :
    parabolicCharacter ρ x (Additive.ofMul γ) = 0 :=
  mem_range_parabolicCharacter_iff.1 (LinearMap.mem_range_self _ x) γ hγ

/-- For trivial actions, the map of parabolic classes induced by `f : Γ' → Γ` and `φ : V → V'` sends
a character `ψ` of `Γ` to the character `γ ↦ φ (ψ (f γ))` of `Γ'`. -/
@[simp]
theorem parabolicCharacter_parabolicH1Map_apply [ρ.IsTrivial] {V' : Type} [AddCommGroup V']
    [Module R V'] {ρ' : Representation R Γ' V'} [ρ'.IsTrivial] {f : Γ' →* Γ}
    (φ : Rep.res f (Rep.of ρ) ⟶ Rep.of ρ')
    (hf : ∀ c, ∃ c', (cuspStabilizer Γ' c).map f ≤ cuspStabilizer Γ c') (x : parabolicH1 ρ)
    (γ : Additive Γ') :
    parabolicCharacter ρ' (parabolicH1Map f φ hf x) γ =
      φ.hom (parabolicCharacter ρ x (f.toAdditive γ)) := by
  rw [parabolicCharacter_apply, parabolicCharacter_apply, coe_parabolicH1Map_apply,
    H1IsoOfIsTrivial_hom_map_apply]

/-- For trivial actions, restriction of parabolic classes is restriction of characters. -/
@[simp]
theorem parabolicCharacter_parabolicH1Res [ρ.IsTrivial] {ρ' : Representation R Γ' V} [ρ'.IsTrivial]
    (h : Γ' ≤ Γ) (hρ : ∀ γ, ρ' γ = ρ (Subgroup.inclusion h γ)) (x : parabolicH1 ρ) :
    parabolicCharacter ρ' (parabolicH1Res ρ ρ' h hρ x) =
      (parabolicCharacter ρ x).comp (Subgroup.inclusion h).toAdditive :=
  AddMonoidHom.ext fun γ ↦ by simp [parabolicH1Res_def]

/-- For a trivial action on a torsion-free module, the parabolic cohomology is torsion-free. -/
instance [ρ.IsTrivial] [Module.IsTorsionFree R V] : Module.IsTorsionFree R (parabolicH1 ρ) :=
  parabolicCharacter_injective.moduleIsTorsionFree _ (map_smul _)

/-- For a trivial action on `V`, if `r` acts injectively on `V`, a parabolic class is divisible by
`r` exactly when the values of its character are. -/
theorem exists_smul_eq_iff_forall_parabolicCharacter [ρ.IsTrivial] {r : R} (hr : IsSMulRegular V r)
    {x : parabolicH1 ρ} :
    (∃ y, r • y = x) ↔ ∀ g, ∃ v : V, r • v = parabolicCharacter ρ x g := by
  refine ⟨fun ⟨y, hy⟩ g ↦ ⟨parabolicCharacter ρ y g, by simp [← hy]⟩, fun h ↦ ?_⟩
  have hr' : Function.Injective (DistribSMul.toAddMonoidHom V r) := fun v w hvw ↦
    hr (by simpa only [DistribSMul.toAddMonoidHom_apply] using hvw)
  let ψ := (parabolicCharacter ρ x).codLift (DistribSMul.toAddMonoidHom V r) hr' fun g ↦ by
    simpa only [Set.mem_range, DistribSMul.toAddMonoidHom_apply] using h g
  have hψ (g) : r • ψ g = parabolicCharacter ρ x g := by
    rw [← DistribSMul.toAddMonoidHom_apply, AddMonoidHom.comp_codLift_apply]
  obtain ⟨y, hy⟩ := mem_range_parabolicCharacter_iff (ρ := ρ) (ψ := ψ) |>.2 fun γ hγ ↦
    hr.right_eq_zero_of_smul <| (hψ _).trans (parabolicCharacter_apply_ofMul_eq_zero x hγ)
  exact ⟨y, parabolicCharacter_injective <| AddMonoidHom.ext fun g ↦ by simp [hy, hψ]⟩

end ParabolicH1

/-! ### Modular symbols modulo Eisenstein symbols -/

section SymbQuotEis

variable (ρ : Representation R Γ V)

/-- **The image of `δ : Symb_Γ(V) → H¹(Γ, V)` is the parabolic cohomology** `H¹_par(Γ, V)`. -/
theorem range_toH1 : LinearMap.range (toH1 ρ) = parabolicH1 ρ := by
  ext y
  rw [mem_range_toH1_iff, mem_parabolicH1_iff]

variable {ρ} in
/-- The class `δ(φ)` of a modular symbol is parabolic. -/
theorem toH1_mem_parabolicH1 (φ : symb ρ) : toH1 ρ φ ∈ parabolicH1 ρ :=
  range_toH1 ρ ▸ LinearMap.mem_range_self _ φ

/-- **The map `δ : Symb_Γ(V) → H¹_par(Γ, V)`**: the class of a modular symbol, as an element of
the parabolic cohomology. -/
noncomputable def toParabolicH1 : symb ρ →ₗ[R] parabolicH1 ρ :=
  (toH1 ρ).codRestrict (parabolicH1 ρ) toH1_mem_parabolicH1

@[simp]
theorem coe_toParabolicH1_apply (φ : symb ρ) : (toParabolicH1 ρ φ : H1 (Rep.of ρ)) = toH1 ρ φ :=
  LinearMap.codRestrict_apply _ _ _

/-- Every parabolic class is the class `δ(φ)` of a modular symbol `φ`. -/
theorem toParabolicH1_surjective : Function.Surjective (toParabolicH1 ρ) := by
  rw [← LinearMap.range_eq_top, toParabolicH1, LinearMap.range_codRestrict, range_toH1,
    Submodule.comap_subtype_self]

/-- The kernel of `δ : Symb_Γ(V) → H¹_par(Γ, V)` is the module `Eis_Γ(V)` of Eisenstein
symbols. -/
theorem ker_toParabolicH1 :
    LinearMap.ker (toParabolicH1 ρ) = (eis ρ).comap (symb ρ).subtype := by
  rw [toParabolicH1, LinearMap.ker_codRestrict, ker_toH1]

/-- **Modular symbols modulo Eisenstein symbols are parabolic cohomology**: `δ` induces an
isomorphism `Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)`, for every subgroup `Γ ≤ SL(2, ℤ)` and every
representation `V`, with no invertibility hypothesis. -/
noncomputable def symbQuotEisEquiv :
    (symb ρ ⧸ (eis ρ).comap (symb ρ).subtype) ≃ₗ[R] parabolicH1 ρ :=
  (Submodule.quotEquivOfEq _ _ (ker_toParabolicH1 ρ).symm).trans
    ((toParabolicH1 ρ).quotKerEquivOfSurjective (toParabolicH1_surjective ρ))

@[simp]
theorem symbQuotEisEquiv_mk (φ : symb ρ) :
    symbQuotEisEquiv ρ (Submodule.Quotient.mk φ) = toParabolicH1 ρ φ := by
  rw [symbQuotEisEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end SymbQuotEis

/-- **Parabolic cohomology of the full modular group with trivial coefficients vanishes**:
`H¹_par(SL(2, ℤ), V) = 0` for the trivial action. -/
theorem parabolicH1_eq_bot_of_isTrivial (ρ : Representation R (⊤ : Subgroup SL(2, ℤ)) V)
    [ρ.IsTrivial] : parabolicH1 ρ = ⊥ := by
  rw [← range_toH1, LinearMap.range_eq_bot]
  refine LinearMap.ext fun φ ↦ ?_
  have hφ : φ = 0 := Subtype.ext <| by simpa [symb_trivial_eq_bot] using φ.property
  rw [hφ, map_zero, LinearMap.zero_apply]

end TauCeti.ModularSymbol
