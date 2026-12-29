/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.FieldTheory.Minpoly.DegreeBound
import TauCeti.FieldTheory.Normal.FixedField

/-!
# Artin–Schreier extensions

A root of `X ^ p - X - u` in characteristic `p` generates a Galois extension whose
automorphisms translate the root by elements of the prime field. If `u` is not of the
form `w ^ p - w` in the base field, the extension has degree `p` and its Galois group
is the additive group of `ZMod p`. Moreover `X ^ p - X - u` is irreducible exactly when `u` is
not of this form. Since `X ^ p - X - u` is separable
(`TauCeti.ArtinSchreier.separable_X_pow_sub_X_sub_C`), a root in a normal extension that is fixed
by every automorphism lies in the base field
(`TauCeti.ArtinSchreier.mem_range_algebraMap_of_fixed`).
This supplies the field-theoretic input for the ramification theory of Artin–Schreier covers.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.8.
* Mathlib: `Polynomial.splits_X_pow_char_sub_X` and `IsGalois.card_aut_eq_finrank`.
* Mathlib: `irreducible_X_pow_sub_C_of_prime` (`Mathlib/FieldTheory/KummerPolynomial.lean`), whose
  proof is adapted for `irreducible_X_pow_sub_X_sub_C`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.ArtinSchreier

/-- The roots of `X ^ p - X` in a field are the images of its prime-field elements. -/
theorem exists_zmod_eq_of_pow_eq_self {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (f : ZMod p →+* K) (r : K) (hr : r ^ p = r) : ∃ c : ZMod p, f c = r := by
  let : CharP K p := charP_of_injective_ringHom f.injective p
  have hm := (Subfield.mem_bot_iff_pow_eq_self (p := p) (x := r)).2 hr
  rw [← ZMod.fieldRange_castHom_eq_bot p, RingHom.mem_fieldRange] at hm
  rwa [Subsingleton.elim (ZMod.castHom (m := p) dvd_rfl K) f] at hm

/-- An Artin–Schreier polynomial `X ^ p - X - u` in characteristic `p` is separable. -/
theorem separable_X_pow_sub_X_sub_C {R : Type*} [CommRing R] (p : ℕ) [CharP R p] (u : R) :
    (X ^ p - X - C u).Separable := by
  simpa [sub_eq_add_neg] using
    separable_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : R) (-1) (-u) dvd_rfl (by simp)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p : ℕ} [Fact p.Prime]
variable {u : K}

section Root

-- `y` is a root of `X ^ p - X - u` in `L`, a field extension of `K`.
variable {y : L} (hy : y ^ p - y = algebraMap K L u)
include hy

private theorem integral_root : IsIntegral K y := by
  refine ⟨X ^ p - X - C u, monic_X_pow_sub_X_sub_C u (Fact.out : p.Prime).one_lt, ?_⟩
  simp [hy]

omit [Fact p.Prime] in
-- In the degenerate case `p = 0` the equation is `1 - y = u`, which makes `y` an element of `K`.
private theorem eq_algebraMap_of_eq_zero (hp : p = 0) : y = algebraMap K L (1 - u) := by
  subst hp
  rw [map_sub, map_one]
  linear_combination -hy

variable [CharP K p]

omit [Fact p.Prime] in
/-- An Artin–Schreier polynomial splits in any field containing one of its roots. -/
theorem splits : ((X ^ p - X - C u).map (algebraMap K L)).Splits := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have := Fact.mk hp
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have h0 : (X ^ p - X : L[X]).Splits := by
      exact Polynomial.splits_X_pow_char_sub_X L p
    have he : (X ^ p - X : L[X]).comp (X - C y) = (X ^ p - X - C u).map (algebraMap K L) := by
      simp only [sub_comp, pow_comp, X_comp, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X]
      rw [Polynomial.map_C, sub_pow_char, ← C_pow, ← hy, map_sub]
      ring
    rw [← he]
    exact h0.comp_X_sub_C y
  · refine Splits.of_natDegree_le_one (natDegree_map_le.trans ?_)
    rw [pow_zero]
    compute_degree

private theorem exists_translation (σ : Gal(L/K)) : ∃ c : ZMod p, (ZMod.cast c : L) = σ y - y := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  -- `σ y` is again a root of the Artin–Schreier equation.
  have hσ : σ y ^ p - σ y = algebraMap K L u := by
    rw [← map_pow, ← map_sub, hy, AlgEquiv.commutes]
  have hp : (σ y - y) ^ p = σ y - y := by
    rw [sub_pow_char]
    linear_combination hσ - hy
  rw [← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p] at hp
  exact hp

private noncomputable def translation (σ : Gal(L/K)) : ZMod p := (exists_translation hy σ).choose

private theorem translation_spec (σ : Gal(L/K)) : (ZMod.cast (translation hy σ) : L) = σ y - y :=
  (exists_translation hy σ).choose_spec

/-- The translation character sends an automorphism to the prime-field displacement of a chosen
Artin–Schreier root. The parameters `u` and `y` specify the equation and root, with `hy` witnessing
the root equation; for fixed `u`, the character is independent of the chosen root. The
multiplicative type tag matches composition in `Gal`. -/
noncomputable def translationHom : Gal(L/K) →* Multiplicative (ZMod p) where
  toFun σ := Multiplicative.ofAdd (translation hy σ)
  map_one' := by
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    apply congrArg Multiplicative.ofAdd
    apply (ZMod.castHom (m := p) dvd_rfl L).injective
    simp [translation_spec]
  map_mul' σ τ := by
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    apply congrArg Multiplicative.ofAdd
    apply (ZMod.castHom (m := p) dvd_rfl L).injective
    simp only [map_add, ZMod.castHom_apply, toAdd_ofAdd, translation_spec]
    have hfix := map_natCast σ (translation hy τ).val
    rw [← ZMod.cast_eq_val, translation_spec] at hfix
    simp only [AlgEquiv.mul_apply, map_sub] at hfix ⊢
    linear_combination hfix

/-- The translation character computes the action on the chosen root. -/
theorem aut_apply_eq_add_translationHom (σ : Gal(L/K)) :
    σ y = y + (ZMod.cast (translationHom hy σ).toAdd : L) := by
  simp [translationHom, translation_spec]

/-- The translation character is independent of the chosen root of the Artin–Schreier equation. -/
theorem translationHom_eq_of_same_u {z : L} (hz : z ^ p - z = algebraMap K L u) :
    translationHom hy = translationHom hz := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hpow : (y - z) ^ p = y - z := by
    rw [sub_pow_char]
    linear_combination hy - hz
  rw [← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p] at hpow
  obtain ⟨c, hc⟩ := hpow
  rw [ZMod.castHom_apply] at hc
  ext σ
  have h := map_natCast σ c.val
  rw [← ZMod.cast_eq_val, hc, map_sub, aut_apply_eq_add_translationHom hy σ,
    aut_apply_eq_add_translationHom hz σ] at h
  apply (ZMod.castHom dvd_rfl L).injective
  simp only [ZMod.castHom_apply]
  linear_combination h

omit [Fact p.Prime] in
/-- In a normal extension `L / K`, a root of the Artin–Schreier polynomial `X ^ p - X - u` that is
fixed by every automorphism of `L` over `K` lies in `K`: the polynomial is separable. -/
theorem mem_range_algebraMap_of_fixed [Normal K L] (hfix : ∀ σ : Gal(L/K), σ y = y) :
    y ∈ Set.range (algebraMap K L) := by
  refine mem_range_algebraMap_of_isSeparable_of_fixed ?_ hfix
  exact (separable_X_pow_sub_X_sub_C p u).of_dvd (minpoly.dvd K _ (by simp [hy]))

variable (hgen : K⟮y⟯ = ⊤)
include hgen

omit [Fact p.Prime] [CharP K p] in
-- In the degenerate case `p = 0` the generator lies in `K`, so `L = K`.
private theorem algebraMap_surjective_of_eq_zero (hp : p = 0) :
    Function.Surjective (algebraMap K L) := by
  have hbot : K⟮y⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, eq_algebraMap_of_eq_zero hy hp]
    exact IntermediateField.algebraMap_mem _ _
  intro x
  have hx : x ∈ (⊥ : IntermediateField K L) := by
    rw [← hbot, hgen]
    exact IntermediateField.mem_top
  exact IntermediateField.mem_bot.mp hx

omit [Fact p.Prime] [CharP K p] in
/-- In the degenerate case `p = 0` an Artin–Schreier generator lies in `K`, so `L = K` has degree
one over `K`. -/
theorem finrank_eq_one_of_eq_zero (hp : p = 0) : Module.finrank K L = 1 := by
  rw [← IntermediateField.bot_eq_top_iff_finrank_eq_one, ← hgen, eq_comm,
    IntermediateField.adjoin_simple_eq_bot_iff, eq_algebraMap_of_eq_zero hy hp]
  exact IntermediateField.algebraMap_mem _ _

omit [Fact p.Prime] in
/-- A field generated by an Artin–Schreier root is its polynomial's splitting field. -/
theorem isSplittingField : IsSplittingField K L (X ^ p - X - C u) := by
  refine ⟨splits hy, ?_⟩
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · have := Fact.mk hp
    have hint := integral_root hy
    refine top_unique ?_
    rw [← IntermediateField.top_toSubalgebra, ← hgen,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff,
      mem_rootSet_of_ne (monic_X_pow_sub_X_sub_C u (Fact.out : p.Prime).one_lt).ne_zero]
    simp [hy]
  · refine top_unique fun x _ ↦ ?_
    obtain ⟨r, rfl⟩ := algebraMap_surjective_of_eq_zero hy hgen hp x
    exact Subalgebra.algebraMap_mem _ r

omit [Fact p.Prime] in
/-- A generated Artin–Schreier extension is Galois, including the trivial case. -/
theorem isGalois : IsGalois K L := by
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · have := Fact.mk hp
    let := isSplittingField hy hgen
    exact .of_separable_splitting_field (separable_X_pow_sub_X_sub_C p u)
  · exact IsGalois.of_algEquiv (E := K) (AlgEquiv.ofBijective (Algebra.ofId K L)
      ⟨(algebraMap K L).injective, algebraMap_surjective_of_eq_zero hy hgen hp⟩)

/-- An automorphism of a generated Artin–Schreier extension is determined by its
translation of the generator. -/
theorem translationHom_injective : Function.Injective (translationHom hy) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  apply (PowerBasis.ofAdjoinSimpleEqTop (integral_root hy) hgen).algHom_ext
  simp only [PowerBasis.ofAdjoinSimpleEqTop_gen, AlgEquiv.coe_toAlgHom]
  rw [aut_apply_eq_add_translationHom hy σ, aut_apply_eq_add_translationHom hy τ, h]

omit [Fact p.Prime] in
/-- Every generated Artin–Schreier extension has a cyclic Galois group. -/
theorem isCyclic : IsCyclic Gal(L/K) := by
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · have := Fact.mk hp
    exact isCyclic_of_injective (translationHom hy) (translationHom_injective hy hgen)
  · have : Subsingleton Gal(L/K) := ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ by
      obtain ⟨r, rfl⟩ := algebraMap_surjective_of_eq_zero hy hgen hp x
      simp⟩
    infer_instance

-- The extension L/K is nontrivial
variable (hu : ∀ w : K, w ^ p - w ≠ u)
include hu

/-- A nontrivial Artin–Schreier class gives an extension of degree exactly `p`. -/
theorem finrank_eq : Module.finrank K L = p := by
  let := isSplittingField hy hgen
  have := IsSplittingField.finiteDimensional L (X ^ p - X - C u)
  have := isGalois hy hgen
  have hd := Subgroup.card_dvd_of_injective (translationHom hy) (translationHom_injective hy hgen)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, IsGalois.card_aut_eq_finrank] at hd
  rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hd with h | h
  · exfalso
    obtain ⟨w, hw⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 y
    apply hu w
    apply (algebraMap K L).injective
    simpa [hw] using hy
  · exact h

/-- For a nontrivial Artin–Schreier class, every prime-field translation occurs as a
unique automorphism. -/
noncomputable def autEquivZmod : Gal(L/K) ≃* Multiplicative (ZMod p) := by
  let := isSplittingField hy hgen
  have := IsSplittingField.finiteDimensional L (X ^ p - X - C u)
  have := isGalois hy hgen
  apply MulEquiv.ofBijective (translationHom hy)
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨translationHom_injective hy hgen, ?_⟩
  rw [IsGalois.card_aut_eq_finrank, finrank_eq hy hgen hu,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The Galois-group equivalence is the translation character of the chosen root. -/
@[simp]
theorem autEquivZmod_apply (σ : Gal(L/K)) : autEquivZmod hy hgen hu σ = translationHom hy σ := (rfl)

/-- The inverse Galois-group equivalence translates the generator by its argument. -/
@[simp]
theorem autEquivZmod_symm_apply (c : Multiplicative (ZMod p)) :
    (autEquivZmod hy hgen hu).symm c y = y + (ZMod.cast c.toAdd : L) := by
  rw [aut_apply_eq_add_translationHom hy, ← autEquivZmod_apply hy hgen hu,
    MulEquiv.apply_symm_apply]

end Root

omit [Fact p.Prime] in
/-- A root of any factor `g` of `X ^ p - X - u` satisfies the Artin–Schreier equation in
`AdjoinRoot g`. -/
theorem root_pow_sub_root_of_dvd {R : Type*} [CommRing R] {u : R} {g : R[X]}
    (hg : g ∣ X ^ p - X - C u) :
    AdjoinRoot.root g ^ p - AdjoinRoot.root g = algebraMap R (AdjoinRoot g) u := by
  simpa [sub_eq_zero] using AdjoinRoot.mk_eq_zero.mpr hg

section Irreducible

variable (p) [CharP K p]

omit [Fact p.Prime] in
/-- **Artin–Schreier polynomials are irreducible** as soon as they have no root: if `u` is not of
the form `w ^ p - w`, then `X ^ p - X - u` is irreducible. -/
theorem irreducible_X_pow_sub_X_sub_C (hu : ∀ w : K, w ^ p - w ≠ u) :
    Irreducible (X ^ p - X - C u : K[X]) := by
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · have := Fact.mk hp
    have hdeg : (X ^ p - X - C u : K[X]).natDegree = p := by
      rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.one_lt]
    apply irreducible_of_finrank_adjoinRoot (by rw [hdeg]; exact hp.pos)
    intro g hg hgf
    rw [hdeg]
    let : Fact (Irreducible g) := ⟨hg⟩
    exact finrank_eq (root_pow_sub_root_of_dvd hgf) (IntermediateField.adjoin_root_eq_top g) hu
  · exact absurd (by simp [hp]) (hu (1 - u))

/-- An Artin–Schreier polynomial `X ^ p - X - u` is irreducible exactly when `u` is not of the
form `w ^ p - w`. -/
theorem irreducible_X_pow_sub_X_sub_C_iff :
    Irreducible (X ^ p - X - C u : K[X]) ↔ ∀ w : K, w ^ p - w ≠ u := by
  refine ⟨fun h w hw ↦ ?_, irreducible_X_pow_sub_X_sub_C p⟩
  have hdeg := degree_eq_one_of_irreducible_of_root h (x := w) (by simp [hw])
  rw [degree_eq_natDegree h.ne_zero,
    natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt,
    Nat.cast_eq_one] at hdeg
  exact (Fact.out : p.Prime).ne_one hdeg

end Irreducible

end TauCeti.ArtinSchreier
