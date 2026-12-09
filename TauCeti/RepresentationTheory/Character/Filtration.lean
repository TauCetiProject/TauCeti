/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.FDRep.Basic

import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Invariants

/-!
# Short Exact Sequences, Invariant Filtrations, Regular Characters, and Modular Non-Determination

This module develops four foundational aspects of trace characters for finite-dimensional linear
representations of monoids and groups over fields:

1. **Short exact sequences of representations and `FDRep` objects
   (`Representation.char_eq_add_of_exact`, `FDRep.char_eq_add_of_shortExact`)**: additivity of
   trace characters $\chi_{\rho_V} = \chi_{\rho_U} + \chi_{\rho_W}$ across $G$-equivariant short
   exact sequences $0 \to U \to V \to W \to 0$ over any field $k$ and monoid $G$, in both the
   unbundled `Representation` setting and the abelian category `FDRep k G`.
2. **Subrepresentations, quotients, and inclusion–exclusion
   (`Subrepresentation.quotientMk`, `Subrepresentation.char_add_char_quotient`,
   `Subrepresentation.char_sup_add_char_inf`)**: the bundled $G$-equivariant quotient projection
   $V \twoheadrightarrow V / U$, character additivity $\chi_{\rho|_U} + \chi_{\rho_{V / U}} =
   \chi_\rho$, and subrepresentation character inclusion–exclusion
   $\chi_{\rho|_{U_1 \sqcup U_2}} + \chi_{\rho|_{U_1 \sqcap U_2}} = \chi_{\rho|_{U_1}} +
   \chi_{\rho|_{U_2}}$.
3. **Pulled-back subrepresentations, subquotients, and finite invariant filtrations
   (`Subrepresentation.inclusion`, `Subrepresentation.ofLe`, `Subrepresentation.subquotient`,
   `Subrepresentation.char_eq_sum_subquotient`)**: for any ascending filtration
   $0 = F_0 \le F_1 \le \dots \le F_n = V$ of $G$-subrepresentations, the character decomposes as
   $\chi_\rho = \sum_{i = 0}^{n - 1} \chi_{F_{i + 1} / F_i}$.
4. **Regular character formula, pairing dimension recovery, Fourier expansion, and modular
   non-determination (`Representation.char_leftRegular`,
   `TauCeti.ClassFunction.characterPairing_leftRegular`,
   `Representation.char_leftRegular_eq_sum_irreducibleCharacter`,
   `Representation.zmodShearRep`, `Representation.isEmpty_equiv_zmodShearRep_trivial`,
   `Representation.char_trivial_fin_prime_eq_zero`)**: exact evaluation
   $\chi_{\mathrm{reg}}(g) = |G|\,\delta_{g, 1}$, character pairing
   $\langle \chi_{\mathrm{reg}}, \chi_\sigma \rangle_G = \dim_k W$, expansion
   $\chi_{\mathrm{reg}} = \sum_i d_i\,\chi_i$ over algebraically closed fields with $|G| \in
   k^\times$, and explicit characteristic-$p$ counterexamples on $C_p =
   \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ showing that characters neither distinguish
   non-isomorphic representations nor detect nonzero dimension in modular characteristic.

## Main declarations

- `Representation.char_apply_eq_add_of_exact`, `Representation.char_eq_add_of_exact`: character
  additivity along exact pairs of intertwining maps.
- `FDRep.char_apply_eq_add_of_shortExact`, `FDRep.char_eq_add_of_shortExact`: character additivity
  on short exact `ShortComplex (FDRep k G)` sequences.
- `Subrepresentation.quotientMk`, `Subrepresentation.char_apply_add_char_quotient`,
  `Subrepresentation.char_add_char_quotient`: bundled quotient intertwiner and quotient character
  additivity.
- `Subrepresentation.inclusion`, `Subrepresentation.char_apply_sup_add_char_inf`,
  `Subrepresentation.char_sup_add_char_inf`: inclusion intertwiner and lattice inclusion–exclusion
  for subrepresentation characters.
- `Subrepresentation.ofLe`, `Subrepresentation.subquotient`,
  `Subrepresentation.char_subquotient`, `Subrepresentation.char_apply_eq_sum_subquotient`,
  `Subrepresentation.char_eq_sum_subquotient`: pulled-back subrepresentations, successive
  subquotients, and finite invariant filtration character sums.
- `Representation.char_leftRegular`, `TauCeti.ClassFunction.characterPairing_leftRegular`,
  `TauCeti.ClassFunction.ofCharacter_leftRegular_eq_sum`,
  `Representation.char_leftRegular_apply_eq_sum_irreducibleCharacter`,
  `Representation.char_leftRegular_eq_sum_irreducibleCharacter`: regular representation character
  formula, dimension-recovering character pairing, and Fourier expansion in irreducible characters.
- `Representation.zmodShearRep`, `Representation.char_zmodShearRep_eq_char_trivial`,
  `Representation.finrank_invariants_zmodShearRep`,
  `Representation.finrank_invariants_trivial_prod`,
  `Representation.isEmpty_equiv_zmodShearRep_trivial`,
  `Representation.char_trivial_fin_prime_eq_zero`,
  `Representation.isEmpty_equiv_trivial_fin_prime_fin_zero`,
  `Representation.char_zmodShearRep_zmodTwo`,
  `Representation.char_trivial_fin_two_zmodTwo_eq_zero`: modular characteristic-$p$ failure of
  character determination and concrete `ZMod 2` witnesses.

## Attribution

The declarations in this file are ported from PaperLib:
`PaperLib/RepresentationTheory/Character/Filtration.lean` in google-deepmind/formal-papers
(commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), licensed under the Apache License 2.0.
-/

public section

open CategoryTheory

/-! ### 1. Short Exact Sequences of Representations and `FDRep` -/

namespace Representation

section ShortExact

variable {k G U V W : Type*} [Field k] [Monoid G]
  [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W]
  {ρU : Representation k G U} {ρV : Representation k G V} {ρW : Representation k G W}

/-- **Character additivity along a short exact sequence (pointwise form).** If
$0 \to U \xrightarrow{i} V \xrightarrow{\pi} W \to 0$ is a short exact sequence of $k$-linear
representations of a monoid $G$ with $V$ finite-dimensional over the field $k$, then
$\chi_{\rho_V}(g) = \chi_{\rho_U}(g) + \chi_{\rho_W}(g)$ for every $g \in G$. Note that
finite-dimensionality of $U$ and $W$ is deduced automatically from that of $V$. -/
theorem char_apply_eq_add_of_exact
    {i : IntertwiningMap ρU ρV} {π : IntertwiningMap ρV ρW}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    (g : G) :
    ρV.character g = ρU.character g + ρW.character g :=
  LinearMap.trace_eq_add_of_exact hi hπ hex
    (i.isIntertwining' g).symm (π.isIntertwining' g)

/-- **Character additivity along a short exact sequence.** If
$0 \to U \xrightarrow{i} V \xrightarrow{\pi} W \to 0$ is a short exact sequence of $k$-linear
representations of a monoid $G$ with $V$ finite-dimensional over the field $k$, then
$\chi_{\rho_V} = \chi_{\rho_U} + \chi_{\rho_W}$. -/
theorem char_eq_add_of_exact
    {i : IntertwiningMap ρU ρV} {π : IntertwiningMap ρV ρW}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    ρV.character = ρU.character + ρW.character :=
  funext (char_apply_eq_add_of_exact hi hπ hex)

end ShortExact

end Representation

namespace FDRep

section ShortExact

variable {k G : Type*} [Field k] [Monoid G]

/-- **Character additivity on short exact complexes in `FDRep` (pointwise form).** For any short
exact complex $0 \to X_1 \to X_2 \to X_3 \to 0$ in $\mathrm{FDRep}_k(G)$,
$\chi_{X_2}(g) = \chi_{X_1}(g) + \chi_{X_3}(g)$ for every $g \in G$. -/
theorem char_apply_eq_add_of_shortExact
    {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) (g : G) :
    S.X₂.character g = S.X₁.character g + S.X₃.character g := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSM : (S.map F).ShortExact := hS.map_of_exact F
  have hi : Function.Injective S.f.hom.hom.hom := hSM.moduleCat_injective_f
  have hπ : Function.Surjective S.g.hom.hom.hom := hSM.moduleCat_surjective_g
  have hex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSM.exact
  exact LinearMap.trace_eq_add_of_exact hi hπ hex
    (hom_hom_hom_comm S.f g).symm (hom_hom_hom_comm S.g g)

/-- **Character additivity on short exact complexes in `FDRep`.** For any short exact complex
$0 \to X_1 \to X_2 \to X_3 \to 0$ in $\mathrm{FDRep}_k(G)$,
$\chi_{X_2} = \chi_{X_1} + \chi_{X_3}$. -/
theorem char_eq_add_of_shortExact
    {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    S.X₂.character = S.X₁.character + S.X₃.character :=
  funext (char_apply_eq_add_of_shortExact hS)

end ShortExact

end FDRep

/-! ### 2. Subrepresentations, Quotients, Inclusion–Exclusion, and Invariant Filtrations -/

namespace Subrepresentation

section InclusionAndOfLe

variable {A G V : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  {ρ : Representation A G V}

/-- The canonical $G$-equivariant inclusion $U_1 \hookrightarrow U_2$ associated with an inclusion
$U_1 \le U_2$ of subrepresentations of $\rho$. -/
def inclusion {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Representation.IntertwiningMap U₁.toRepresentation U₂.toRepresentation where
  toLinearMap := Submodule.inclusion h
  isIntertwining' _ := by ext; rfl

/-- Definitional unfolding of `Subrepresentation.inclusion` in terms of `Submodule.inclusion`. -/
theorem inclusion_def {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    inclusion h = ⟨Submodule.inclusion h, fun _ ↦ by ext; rfl⟩ := (rfl)

/-- Coercing `inclusion h x` into the ambient module `V` agrees with coercing `x`. -/
@[simp, grind =]
theorem coe_inclusion_apply {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) (x : U₁.toSubmodule) :
    (inclusion h x : V) = (x : V) := (rfl)

/-- The underlying linear map of `Subrepresentation.inclusion h` is `Submodule.inclusion h`. -/
@[simp, grind =]
theorem toLinearMap_inclusion {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    (inclusion h).toLinearMap = Submodule.inclusion h := (rfl)

/-- The inclusion intertwining map attached to $U_1 \le U_2$ is injective. -/
theorem inclusion_injective {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Function.Injective (inclusion h) :=
  Submodule.inclusion_injective h

/-- The pulled-back subrepresentation of $U_2$ determined by an inclusion $U_1 \le U_2$ of
subrepresentations of $\rho$, realized as the equivariant range of `Subrepresentation.inclusion h`.
-/
def ofLe {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Subrepresentation U₂.toRepresentation :=
  (inclusion h).range

/-- Definitional unfolding of `Subrepresentation.ofLe` as `(inclusion h).range`. -/
theorem ofLe_def {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    ofLe h = (inclusion h).range := (rfl)

/-- The underlying submodule of `Subrepresentation.ofLe h` is the pullback of `U₁.toSubmodule`
along `U₂.toSubmodule.subtype`. -/
@[simp, grind =]
theorem toSubmodule_ofLe {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    (ofLe h).toSubmodule = U₁.toSubmodule.comap U₂.toSubmodule.subtype := by
  rw [ofLe_def, Representation.IntertwiningMap.range_toSubmodule, toLinearMap_inclusion,
    Submodule.range_inclusion]

/-- An element `x : U₂.toSubmodule` belongs to `ofLe h` if and only if `(x : V) ∈ U₁`. -/
@[simp, grind =]
theorem mem_ofLe {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) (x : U₂.toSubmodule) :
    x ∈ ofLe h ↔ (x : V) ∈ U₁ := by
  rw [← mem_toSubmodule, toSubmodule_ofLe, Submodule.mem_comap, Submodule.subtype_apply,
    mem_toSubmodule]

end InclusionAndOfLe

section QuotientAndSubquotient

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
  {ρ : Representation R G V}

/-- **The canonical quotient projection of a subrepresentation**, bundled as a $G$-equivariant
linear map $\rho \to U.\mathrm{quotient}$ with underlying linear map `U.toSubmodule.mkQ`. -/
def quotientMk (U : Subrepresentation ρ) :
    Representation.IntertwiningMap ρ U.quotient where
  toLinearMap := U.toSubmodule.mkQ
  isIntertwining' _ := by ext; rfl

/-- Definitional unfolding of `Subrepresentation.quotientMk` via `Submodule.mkQ`. -/
theorem quotientMk_def (U : Subrepresentation ρ) :
    quotientMk U = ⟨U.toSubmodule.mkQ, fun _ ↦ by ext; rfl⟩ := (rfl)

/-- The coerced function of `Subrepresentation.quotientMk U` agrees with `U.toSubmodule.mkQ`. -/
@[simp, grind =]
theorem coe_quotientMk (U : Subrepresentation ρ) :
    ⇑(quotientMk U) = ⇑U.toSubmodule.mkQ := (rfl)

/-- The underlying linear map of `Subrepresentation.quotientMk U` is `U.toSubmodule.mkQ`. -/
@[simp, grind =]
theorem toLinearMap_quotientMk (U : Subrepresentation ρ) :
    (quotientMk U).toLinearMap = U.toSubmodule.mkQ := (rfl)

/-- The bundled quotient intertwining map `U.quotientMk` is surjective. -/
theorem quotientMk_surjective (U : Subrepresentation ρ) :
    Function.Surjective U.quotientMk :=
  Submodule.mkQ_surjective U.toSubmodule

/-- The equivariant kernel of `U.quotientMk` is `U`. -/
@[simp, grind =]
theorem ker_quotientMk (U : Subrepresentation ρ) :
    U.quotientMk.ker = U := by
  apply toSubmodule_injective
  rw [Representation.IntertwiningMap.ker_toSubmodule, toLinearMap_quotientMk, Submodule.ker_mkQ]

/-- The equivariant range of `U.quotientMk` is `⊤`. -/
@[simp, grind =]
theorem range_quotientMk (U : Subrepresentation ρ) :
    U.quotientMk.range = ⊤ :=
  (Representation.IntertwiningMap.surjective_iff_range_eq_top _).mp U.quotientMk_surjective

/-- The canonical subrepresentation inclusion `U.subtype` and quotient projection `U.quotientMk`
form an exact pair $0 \to U \to V \to V / U \to 0$. -/
theorem exact_subtype_quotientMk (U : Subrepresentation ρ) :
    Function.Exact U.subtype U.quotientMk := by
  rw [coe_subtype, coe_quotientMk]
  change Function.Exact U.toSubmodule.subtype U.toSubmodule.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

/-- **The subquotient representation $U_2 / U_1$** associated with an inclusion $U_1 \le U_2$ of
subrepresentations of $\rho$, defined as the quotient of $U_2$ by the pulled-back
subrepresentation `Subrepresentation.ofLe h`. -/
def subquotient {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    Representation R G (U₂.toSubmodule ⧸ (ofLe h).toSubmodule) :=
  (ofLe h).quotient

/-- Definitional unfolding of `Subrepresentation.subquotient` as `(ofLe h).quotient`. -/
theorem subquotient_def {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) :
    subquotient h = (ofLe h).quotient := (rfl)

/-- Action of `g : G` on a coset `Submodule.Quotient.mk x` in `subquotient h`. -/
@[simp, grind =]
theorem subquotient_apply_mk {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂)
    (g : G) (x : U₂.toSubmodule) :
    subquotient h g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (U₂.toRepresentation g x) := (rfl)

end QuotientAndSubquotient

section CharacterFiltration

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V}

/-- **Subrepresentation and quotient character additivity (pointwise form).** For any
subrepresentation $U \le V$ of a finite-dimensional representation $\rho$ over a field $k$,
$\chi_{\rho|_U}(g) + \chi_{\rho_{V / U}}(g) = \chi_\rho(g)$ for every $g \in G$. -/
@[simp]
theorem char_apply_add_char_quotient (U : Subrepresentation ρ) (g : G) :
    U.toRepresentation.character g + U.quotient.character g = ρ.character g :=
  (Representation.char_apply_eq_add_of_exact U.subtype_injective U.quotientMk_surjective
    U.exact_subtype_quotientMk g).symm

/-- **Subrepresentation and quotient character additivity.** For any subrepresentation $U \le V$ of
a finite-dimensional representation $\rho$ over a field $k$,
$\chi_{\rho|_U} + \chi_{\rho_{V / U}} = \chi_\rho$. -/
@[simp]
theorem char_add_char_quotient (U : Subrepresentation ρ) :
    U.toRepresentation.character + U.quotient.character = ρ.character :=
  funext (char_apply_add_char_quotient U)

/-- **Subrepresentation character inclusion–exclusion (pointwise form).** For any two
subrepresentations $U_1, U_2 \le V$ of a finite-dimensional representation $\rho$ over a field $k$,
$\chi_{\rho|_{U_1 \sqcup U_2}}(g) + \chi_{\rho|_{U_1 \sqcap U_2}}(g) =
\chi_{\rho|_{U_1}}(g) + \chi_{\rho|_{U_2}}(g)$ for every $g \in G$. -/
theorem char_apply_sup_add_char_inf (U₁ U₂ : Subrepresentation ρ) (g : G) :
    (U₁ ⊔ U₂).toRepresentation.character g + (U₁ ⊓ U₂).toRepresentation.character g =
      U₁.toRepresentation.character g + U₂.toRepresentation.character g := by
  let i : Representation.IntertwiningMap (U₁ ⊓ U₂).toRepresentation
      (U₁.toRepresentation.prod U₂.toRepresentation) :=
    (inclusion (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).prod (-(inclusion (inf_le_right : U₁ ⊓ U₂ ≤ U₂)))
  let π : Representation.IntertwiningMap
      (U₁.toRepresentation.prod U₂.toRepresentation) (U₁ ⊔ U₂).toRepresentation :=
    { toLinearMap := (Submodule.inclusion (le_sup_left : U₁ ≤ U₁ ⊔ U₂)).coprod
        (Submodule.inclusion (le_sup_right : U₂ ≤ U₁ ⊔ U₂))
      isIntertwining' := fun h ↦
        LinearMap.ext fun p ↦ Subtype.ext (map_add (ρ h) (p.1 : V) (p.2 : V)).symm }
  have hi : Function.Injective i := fun x y hxy ↦
    Subtype.ext (congrArg (fun z : U₁.toSubmodule × U₂.toSubmodule ↦ (z.1 : V)) hxy)
  have hπ : Function.Surjective π := by
    rintro ⟨v, hv⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), Subtype.ext rfl⟩
  have hex : Function.Exact i π := by
    intro x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hv : (x.1 : V) + (x.2 : V) = 0 := congrArg Subtype.val hx
      have heq : (x.1 : V) = -(x.2 : V) := eq_neg_of_add_eq_zero_left hv
      refine ⟨⟨x.1, x.1.property, heq ▸ U₂.toSubmodule.neg_mem x.2.property⟩, Prod.ext rfl ?_⟩
      exact Subtype.ext (neg_eq_of_add_eq_zero_right hv)
    · rintro ⟨w, rfl⟩
      exact Subtype.ext (add_neg_cancel (w : V))
  have hses := Representation.char_apply_eq_add_of_exact hi hπ hex g
  rw [Representation.char_prod] at hses
  rw [add_comm, ← hses]

/-- **Subrepresentation character inclusion–exclusion.** For any two subrepresentations
$U_1, U_2 \le V$ of a finite-dimensional representation $\rho$ over a field $k$,
$\chi_{\rho|_{U_1 \sqcup U_2}} + \chi_{\rho|_{U_1 \sqcap U_2}} =
\chi_{\rho|_{U_1}} + \chi_{\rho|_{U_2}}$. -/
theorem char_sup_add_char_inf (U₁ U₂ : Subrepresentation ρ) :
    (U₁ ⊔ U₂).toRepresentation.character + (U₁ ⊓ U₂).toRepresentation.character =
      U₁.toRepresentation.character + U₂.toRepresentation.character :=
  funext (char_apply_sup_add_char_inf U₁ U₂)

/-- The character of a subquotient $U_2 / U_1$ ($U_1 \le U_2$) equals the difference
$\chi_{\rho|_{U_2}} - \chi_{\rho|_{U_1}}$. -/
@[simp]
theorem char_subquotient {U₁ U₂ : Subrepresentation ρ} (h : U₁ ≤ U₂) (g : G) :
    (subquotient h).character g =
      U₂.toRepresentation.character g - U₁.toRepresentation.character g := by
  have hadd := char_apply_add_char_quotient (ofLe h) g
  have hequiv : U₁.toRepresentation.Equiv (ofLe h).toRepresentation :=
    (inclusion h).equivOfRange (inclusion_injective h) rfl
  have hiso : (ofLe h).toRepresentation.character g = U₁.toRepresentation.character g :=
    congrFun (Representation.char_iso hequiv.symm) g
  rw [hiso, ← subquotient_def] at hadd
  exact eq_sub_of_add_eq' hadd

private lemma sum_fin_sub_telescope {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ) (a : Fin (n + 1) → M),
      ∑ i : Fin n, (a i.succ - a i.castSucc) = a (Fin.last n) - a 0
  | 0, a => by simp [Fin.last]
  | n + 1, a => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_telescope n (fun j ↦ a j.castSucc)
    have hcongr : ∑ i : Fin n, (a i.castSucc.succ - a i.castSucc.castSucc) =
        ∑ i : Fin n, (a i.succ.castSucc - a i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih, Fin.castSucc_zero, Fin.succ_last]
    abel

/-- **Character of a finite invariant filtration (pointwise form).** Given an ascending chain
$0 = F_0 \le F_1 \le \dots \le F_n = V$ of subrepresentations of a finite-dimensional
representation $\rho$ over a field $k$, the character of $\rho$ at $g \in G$ equals the sum of the
characters of the successive subquotients $F_{i + 1} / F_i$. -/
theorem char_apply_eq_sum_subquotient {n : ℕ} (F : Fin (n + 1) → Subrepresentation ρ)
    (hF : Monotone F) (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤) (g : G) :
    ρ.character g = ∑ i : Fin n, (subquotient (hF i.castSucc_le_succ)).character g := by
  simp_rw [char_subquotient]
  rw [sum_fin_sub_telescope n (fun j ↦ (F j).toRepresentation.character g)]
  have hbot : (F 0).toRepresentation.character g = 0 := by
    have : Subsingleton (F 0).toSubmodule := by
      rw [h0, toSubmodule_bot]
      infer_instance
    rw [Representation.character, Subsingleton.elim ((F 0).toRepresentation g) 0, map_zero]
  have htop : (F (Fin.last n)).toRepresentation.character g = ρ.character g := by
    have hsurj : Function.Surjective (F (Fin.last n)).subtype :=
      ((F (Fin.last n)).subtype_surjective_iff).mpr hn
    exact congrFun (Representation.char_iso
      ((F (Fin.last n)).subtype.ofBijective ⟨(F (Fin.last n)).subtype_injective, hsurj⟩)) g
  rw [hbot, htop, sub_zero]

/-- **Character of a finite invariant filtration.** Given an ascending chain
$0 = F_0 \le F_1 \le \dots \le F_n = V$ of subrepresentations of a finite-dimensional
representation $\rho$ over a field $k$, $\chi_\rho = \sum_{i = 0}^{n - 1} \chi_{F_{i + 1} / F_i}$.
-/
theorem char_eq_sum_subquotient {n : ℕ} (F : Fin (n + 1) → Subrepresentation ρ)
    (hF : Monotone F) (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤) :
    ρ.character = ∑ i : Fin n, (subquotient (hF i.castSucc_le_succ)).character := by
  ext g
  rw [char_apply_eq_sum_subquotient F hF h0 hn g, Finset.sum_apply]

end CharacterFiltration

end Subrepresentation

/-! ### 3. Regular Representation Character, Pairing Dimension Formula, and Fourier Expansion -/

namespace Representation

section LeftRegularCharacter

variable {k G : Type*} [Field k] [Group G]

/-- **Regular character formula.** For any finite group $G$ and field $k$, the trace character of
the left regular representation $k[G]$ at $g \in G$ equals $(|G|)_k$ if $g = 1$ and $0$ if
$g \ne 1$. -/
theorem char_leftRegular [Finite G] (g : G) [Decidable (g = 1)] :
    (Representation.leftRegular k G).character g =
      if g = 1 then (Nat.card G : k) else 0 := by
  rw [Representation.leftRegular, TauCeti.char_ofMulAction]
  by_cases hg : g = 1
  · subst hg
    have heq : Nat.card {x : G // (1 : G) • x = x} = Nat.card G :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ one_smul G x)
    rw [ite_eq_left rfl, heq]
  · rw [ite_eq_right hg]
    have hemp : IsEmpty {x : G // g • x = x} :=
      ⟨fun ⟨x, hx⟩ ↦ hg (mul_right_cancel (hx.trans (one_mul x).symm))⟩
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

end LeftRegularCharacter

end Representation

namespace TauCeti.ClassFunction

section LeftRegularPairing

variable {k G W : Type*} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- **Character pairing with the left regular representation.** Over any field $k$ in which $|G|$
is invertible (without requiring algebraic closure), pairing the left regular character against the
character of any finite-dimensional representation $(\sigma, W)$ recovers $(\dim_k W)_k$. -/
@[simp]
theorem characterPairing_leftRegular (σ : Representation k G W) :
    characterPairing (ofCharacter (Representation.leftRegular k G)) (ofCharacter σ) =
      Module.finrank k W := by
  classical
  rw [characterPairing_ofCharacter]
  simp_rw [Representation.char_leftRegular, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, inv_one, Representation.char_one]
  exact inv_mul_cancel_left₀ (Invertible.ne_zero (Nat.card G : k)) (Module.finrank k W : k)

end LeftRegularPairing

section LeftRegularClassFunctionExpansion

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- **Fourier expansion of the regular character in `ClassFunction k G`.** Over an algebraically
closed field $k$ in which $|G|$ is invertible, the regular character class function decomposes as
$\sum_i d_i\,\chi_i$ over the enumerated irreducible representations of $G$. -/
theorem ofCharacter_leftRegular_eq_sum :
    ofCharacter (Representation.leftRegular k G) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i : k) •
          ofCharacter (TauCeti.irreducibleRepresentation k i) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : Nat.card (Fin (Nat.card (ConjClasses G))) = Nat.card (ConjClasses G) :=
    Nat.card_fin _
  have hsum := sum_characterPairing_smul_ofCharacter
    (TauCeti.irreducibleRepresentation k)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k)
    hcard
    (ofCharacter (Representation.leftRegular k G))
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [characterPairing_symm, characterPairing_leftRegular, Module.finrank_fin_fun]

end LeftRegularClassFunctionExpansion

end TauCeti.ClassFunction

namespace Representation

section LeftRegularExpansion

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- **Regular character decomposition into irreducible characters.** Over an algebraically closed
field $k$ in which $|G|$ is invertible, the left regular character decomposes as
$\chi_{\mathrm{reg}} = \sum_i d_i\,\chi_i$. -/
theorem char_leftRegular_eq_sum_irreducibleCharacter :
    (Representation.leftRegular k G).character =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i : k) • TauCeti.irreducibleCharacter k i := by
  ext g
  have hg := congrArg (fun f : TauCeti.ClassFunction k G ↦ f.val g)
    (TauCeti.ClassFunction.ofCharacter_leftRegular_eq_sum (k := k) (G := G))
  simp only [TauCeti.ClassFunction.ofCharacter_apply, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    TauCeti.character_irreducibleRepresentation] at hg ⊢
  exact hg

/-- Pointwise form of `Representation.char_leftRegular_eq_sum_irreducibleCharacter`:
$\chi_{\mathrm{reg}}(g) = \sum_i d_i\,\chi_i(g)$ for every $g \in G$. -/
theorem char_leftRegular_apply_eq_sum_irreducibleCharacter (g : G) :
    (Representation.leftRegular k G).character g =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i : k) * TauCeti.irreducibleCharacter k i g := by
  have hg := congrFun (char_leftRegular_eq_sum_irreducibleCharacter (k := k) (G := G)) g
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg

end LeftRegularExpansion

/-! ### 4. Failure of Character Determination in Modular Characteristic -/

section ModularCounterexample

/-- The modular unipotent shear representation of
$C_p = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ on $k \times k$ over a field $k$ of prime
characteristic $p$, sending $x \in C_p$ to $(u, v) \mapsto (u + x \cdot v, v)$. -/
def zmodShearRep (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Representation k (Multiplicative (ZMod p)) (k × k) where
  toFun x := LinearMap.prod
    (LinearMap.fst k k k + (ZMod.cast x.toAdd : k) • LinearMap.snd k k k)
    (LinearMap.snd k k k)
  map_one' := by ext <;> simp
  map_mul' x y := by
    apply LinearMap.ext
    intro q
    apply Prod.ext
    · change q.1 + (ZMod.cast (x * y).toAdd : k) * q.2 =
        (q.1 + (ZMod.cast y.toAdd : k) * q.2) + (ZMod.cast x.toAdd : k) * q.2
      rw [toAdd_mul, ZMod.cast_add']
      ring
    · rfl

/-- Definitional formula for `Representation.zmodShearRep k p x` as a product of linear maps. -/
theorem zmodShearRep_def (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : Multiplicative (ZMod p)) :
    zmodShearRep k p x = LinearMap.prod
      (LinearMap.fst k k k + (ZMod.cast x.toAdd : k) • LinearMap.snd k k k)
      (LinearMap.snd k k k) := (rfl)

/-- Pointwise evaluation of `Representation.zmodShearRep k p` on `(q.1, q.2) : k × k`. -/
@[simp, grind =]
theorem zmodShearRep_apply (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : Multiplicative (ZMod p)) (q : k × k) :
    zmodShearRep k p x q = (q.1 + (ZMod.cast x.toAdd : k) * q.2, q.2) := (rfl)

/-- Every element of $C_p$ has trace $2$ on `Representation.zmodShearRep k p`. -/
@[simp]
theorem char_zmodShearRep_apply (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x : Multiplicative (ZMod p)) :
    (zmodShearRep k p).character x = 2 := by
  have hdecomp : zmodShearRep k p x = 1 + ((ZMod.cast x.toAdd : k) •
      ((LinearMap.inl k k k).comp (LinearMap.snd k k k))) := by
    ext <;> simp [Module.End.one_eq_id]
  have htr : LinearMap.trace k (k × k)
      ((LinearMap.inl k k k).comp (LinearMap.snd k k k)) = 0 := by
    rw [LinearMap.trace_comp_comm', LinearMap.snd_comp_inl, map_zero]
  rw [Representation.character, hdecomp, map_add, map_smul, htr, smul_zero, add_zero,
    LinearMap.trace_one, Module.finrank_prod, Module.finrank_self, Nat.cast_add, Nat.cast_one]
  norm_num

/-- In characteristic $p$, the modular shear representation `zmodShearRep k p` and the
$2$-dimensional trivial representation on $k \times k$ have identical characters on $C_p$. -/
theorem char_zmodShearRep_eq_char_trivial (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    (zmodShearRep k p).character =
      (Representation.trivial k (Multiplicative (ZMod p)) (k × k)).character := by
  ext x
  rw [char_zmodShearRep_apply, Representation.char_trivial, Module.finrank_prod,
    Module.finrank_self, Nat.cast_add, Nat.cast_one]
  norm_num

/-- The $C_p$-invariant subspace of `zmodShearRep k p` is the first coordinate axis
$k \times \{0\}$. -/
theorem invariants_zmodShearRep (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (zmodShearRep k p).invariants = LinearMap.range (LinearMap.inl k k k) := by
  ext ⟨u, v⟩
  simp only [mem_invariants, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨u, rfl, ?_⟩, ?_⟩
  · have hfst := congrArg Prod.fst (h (Multiplicative.ofAdd (1 : ZMod p)))
    have hv0 : v = 0 := by simpa [zmodShearRep_apply, ZMod.cast_one'] using hfst
    exact hv0.symm
  · rintro ⟨_, rfl, hv⟩
    subst hv
    intro x
    simp [zmodShearRep_apply]

/-- The $C_p$-invariant subspace of `zmodShearRep k p` has dimension $1$. -/
@[simp]
theorem finrank_invariants_zmodShearRep (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    Module.finrank k (zmodShearRep k p).invariants = 1 := by
  rw [invariants_zmodShearRep, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    Module.finrank_self]

/-- The $C_p$-invariant subspace of the $2$-dimensional trivial representation on $k \times k$ has
dimension $2$. -/
@[simp]
theorem finrank_invariants_trivial_prod (k : Type*) [Field k] (p : ℕ) :
    Module.finrank k
      (Representation.trivial k (Multiplicative (ZMod p)) (k × k)).invariants = 2 := by
  have htop : (Representation.trivial k (Multiplicative (ZMod p)) (k × k)).invariants = ⊤ := by
    ext x
    simp [mem_invariants]
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]

/-- **Modular non-determination by characters**: in prime characteristic $p$, `zmodShearRep k p` and
the $2$-dimensional trivial representation on $k \times k$ have equal characters but are not
isomorphic as representations of $C_p$. -/
theorem isEmpty_equiv_zmodShearRep_trivial (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    IsEmpty ((zmodShearRep k p).Equiv
      (Representation.trivial k (Multiplicative (ZMod p)) (k × k))) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin := e.invariantsLinearEquiv.finrank_eq
  rw [finrank_invariants_zmodShearRep, finrank_invariants_trivial_prod] at hfin
  omega

/-- In characteristic $p$, the $p$-dimensional trivial representation of $C_p$ on `Fin p → k` has
identically zero character. -/
@[simp]
theorem char_trivial_fin_prime_eq_zero (k : Type*) [Field k] (p : ℕ) [CharP k p] :
    (Representation.trivial k (Multiplicative (ZMod p)) (Fin p → k)).character = 0 := by
  ext x
  rw [Representation.char_trivial, Module.finrank_fin_fun, CharP.cast_eq_zero, Pi.zero_apply]

/-- For any prime $p$, the $p$-dimensional trivial representation on `Fin p → k` is not isomorphic
to the $0$-dimensional trivial representation on `Fin 0 → k`, even though both have character $0$ in
characteristic $p$. -/
theorem isEmpty_equiv_trivial_fin_prime_fin_zero (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] :
    IsEmpty ((Representation.trivial k (Multiplicative (ZMod p)) (Fin p → k)).Equiv
      (Representation.trivial k (Multiplicative (ZMod p)) (Fin 0 → k))) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfin
  exact (Fact.out : p.Prime).ne_zero hfin

/-- Concrete `[Nontrivial]` specialization at $p = 2$, $k = \mathbb{F}_2 = \mathrm{ZMod}\,2$:
`zmodShearRep (ZMod 2) 2` and the trivial representation on $\mathbb{F}_2^2$ share the same
character while admitting no $C_2$-equivariant linear isomorphism. -/
theorem char_zmodShearRep_zmodTwo :
    (zmodShearRep (ZMod 2) 2).character =
      (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2)).character ∧
    IsEmpty ((zmodShearRep (ZMod 2) 2).Equiv
      (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2))) :=
  ⟨char_zmodShearRep_eq_char_trivial (ZMod 2) 2, isEmpty_equiv_zmodShearRep_trivial (ZMod 2) 2⟩

/-- Concrete `[Nontrivial]` specialization at $p = 2$, $k = \mathbb{F}_2 = \mathrm{ZMod}\,2$: the
$2$-dimensional trivial representation on `Fin 2 → ZMod 2` has identically zero character and is
not isomorphic to `Fin 0 → ZMod 2`. -/
theorem char_trivial_fin_two_zmodTwo_eq_zero :
    (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (Fin 2 → ZMod 2)).character = 0 ∧
    IsEmpty ((Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (Fin 2 → ZMod 2)).Equiv
      (Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (Fin 0 → ZMod 2))) :=
  ⟨char_trivial_fin_prime_eq_zero (ZMod 2) 2,
    isEmpty_equiv_trivial_fin_prime_fin_zero (ZMod 2) 2⟩

end ModularCounterexample

end Representation

end
