/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Trace.Exact
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Invariants

/-!
# Short Exact Sequences and Invariant Filtrations

This module develops three foundational aspects of trace characters for finite-dimensional linear
representations of monoids and groups over fields:

1. **Short exact sequences of representations and `FDRep` objects
   (`Representation.char_eq_add_of_exact`, `FDRep.char_eq_add_of_shortExact`)**: additivity of
   trace characters $\chi_{\rho_V} = \chi_{\rho_U} + \chi_{\rho_W}$ across $G$-equivariant short
   exact sequences $0 \to U \to V \to W \to 0$ over any field $k$ and monoid $G$, in both the
   unbundled `Representation` setting and the abelian category `FDRep k G`.
2. **Subrepresentations, quotients, and inclusion–exclusion
   (`Subrepresentation.mkQ`, `Subrepresentation.char_add_char_quotient`,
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

## Main declarations

- `Representation.char_apply_eq_add_of_exact`, `Representation.char_eq_add_of_exact`: character
  additivity along exact pairs of intertwining maps.
- `FDRep.char_apply_eq_add_of_shortExact`, `FDRep.char_eq_add_of_shortExact`: character additivity
  on short exact `ShortComplex (FDRep k G)` sequences.
- `Subrepresentation.mkQ`, `Subrepresentation.char_apply_add_char_quotient`,
  `Subrepresentation.char_add_char_quotient`: bundled quotient intertwiner and quotient character
  additivity.
- `Subrepresentation.inclusion`, `Subrepresentation.char_apply_sup_add_char_inf`,
  `Subrepresentation.char_sup_add_char_inf`: inclusion intertwiner and lattice inclusion–exclusion
  for subrepresentation characters.
- `Subrepresentation.ofLe`, `Subrepresentation.subquotient`,
  `Subrepresentation.char_subquotient`, `Subrepresentation.char_apply_eq_sum_subquotient`,
  `Subrepresentation.char_eq_sum_subquotient`: pulled-back subrepresentations, successive
  subquotients, and finite invariant filtration character sums.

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

/-- The equivariant kernel of `U.mkQ` is `U`. -/
@[simp, grind =]
theorem ker_mkQ (U : Subrepresentation ρ) :
    U.mkQ.ker = U := by
  apply toSubmodule_injective
  rw [Representation.IntertwiningMap.ker_toSubmodule, toLinearMap_mkQ, Submodule.ker_mkQ]

/-- The equivariant range of `U.mkQ` is `⊤`. -/
@[simp, grind =]
theorem range_mkQ (U : Subrepresentation ρ) :
    U.mkQ.range = ⊤ :=
  (Representation.IntertwiningMap.surjective_iff_range_eq_top _).mp U.mkQ_surjective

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
  (Representation.char_apply_eq_add_of_exact U.subtype_injective U.mkQ_surjective
    U.exact_subtype_mkQ g).symm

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

/-- **Character of a finite invariant filtration (pointwise form).** Given an ascending chain
$0 = F_0 \le F_1 \le \dots \le F_n = V$ of subrepresentations of a finite-dimensional
representation $\rho$ over a field $k$, the character of $\rho$ at $g \in G$ equals the sum of the
characters of the successive subquotients $F_{i + 1} / F_i$. -/
theorem char_apply_eq_sum_subquotient {n : ℕ} (F : Fin (n + 1) → Subrepresentation ρ)
    (hF : Monotone F) (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤) (g : G) :
    ρ.character g = ∑ i : Fin n, (subquotient (hF i.castSucc_le_succ)).character g := by
  simp_rw [char_subquotient]
  rw [Fin.sum_univ_succ_sub_castSucc (fun j ↦ (F j).toRepresentation.character g)]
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

end
