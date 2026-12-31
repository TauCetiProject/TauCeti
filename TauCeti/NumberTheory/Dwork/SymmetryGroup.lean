/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Algebra.BigOperators.Pi
public import TauCeti.NumberTheory.Dwork.ExponentDatum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.ZMod.Pow
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# The symmetry groups of the Dwork pencil and their characters

Let `N ≥ 1` and let `μ_N` be the group of `N`-th roots of unity in a commutative monoid `M`. The
group `μ_N^N` acts on the Dwork pencil `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` by
`(ξᵢ) · (Xᵢ, t) = (ξᵢ Xᵢ, (∏ ξᵢ)⁻¹ t)`, and the diagonal copy of `μ_N` acts trivially on
projective space. The **symmetry group** of the pencil is the quotient `H = μ_N^N / μ_N`, and the
subgroup acting on every fibre is `H₀ = {ξ : ∏ ξᵢ = 1} / μ_N`, the kernel of the product map
`H → μ_N`. The middle cohomology of the fibres splits into eigenspaces for the characters of `H₀`,
which is how the Dwork motives are cut out.

A character of `H` is recorded by an *exponent vector* `a ∈ (ℤ/Nℤ)^N` with `∑ aᵢ = 0`, through
`χ_a(ξ) = ∏ ξᵢ ^ aᵢ`; the vanishing of the sum is what makes `χ_a` trivial on the diagonal. When
`M` has enough `N`-th roots of unity (a primitive one, generating a cyclic `μ_N`), `a ↦ χ_a` is an
isomorphism from the group of such vectors onto `Hom(H, μ_N)`, and two characters `χ_a`, `χ_b`
agree on `H₀` exactly when `a - b` is a constant vector. The character of a Dwork exponent datum `a`
is `χ_a` restricted to `H₀`. Its isotypic projector `(#H₀)⁻¹ ∑_{ξ ∈ H₀} χ(ξ)⁻¹ ξ`, meaningful once
`#H₀ = N^{N-2}` is invertible in the coefficient ring, is the general character idempotent
`TauCeti.charIdempotent` of `χ` composed with a homomorphism `μ_N → Oˣ` into the units of the
coefficient ring `O`.

Permuting coordinates gives automorphisms of `H` preserving `H₀`; precomposing `χ_a` with the
automorphism of a permutation `σ` gives `χ_{a ∘ σ}`. For the reversal `X_j ↦ X_{N+1-j}`, which
normalises `H₀` in the automorphism group of the pencil, this sends `χ_a` to the character of the
reversed vector.

## Main definitions

* `TauCeti.Dwork.SymmetryGroup N M`: the group `H = μ_N^N / μ_N`.
* `TauCeti.Dwork.SymmetryGroup.prodHom`: the product map `H → μ_N`.
* `TauCeti.Dwork.SymmetryGroup.fiberSubgroup`: the subgroup `H₀`, the kernel of the product map.
* `TauCeti.Dwork.sumZeroExponents N`: the exponent vectors in `(ℤ/Nℤ)^N` with sum zero.
* `TauCeti.Dwork.SymmetryGroup.character`: the character `χ_a` of `H`.
* `TauCeti.Dwork.SymmetryGroup.characterEquiv`: `a ↦ χ_a` as an isomorphism onto `Hom(H, μ_N)`.
* `TauCeti.Dwork.SymmetryGroup.arrowCongr`: the automorphism of `H` permuting coordinates, and
  `TauCeti.Dwork.SymmetryGroup.fiberSubgroupArrowCongr`: its restriction to `H₀`.
* `TauCeti.Dwork.SymmetryGroup.rev`: the reversal `ς` of the coordinates.
* `TauCeti.Dwork.ZeroShapedDatum.character`: the character `χ_a|_{H₀}` of a zero-shaped datum.

## Main results

* `TauCeti.Dwork.SymmetryGroup.mk_eq_mk_iff`: two tuples have the same class if and only if they
  differ by a diagonal root of unity.
* `TauCeti.Dwork.SymmetryGroup.natCard_eq`, `TauCeti.Dwork.SymmetryGroup.natCard_fiberSubgroup`:
  `#H = #μ_N^{N-1}` and `#H₀ = #μ_N^{N-2}`, that is `N^{N-1}` and `N^{N-2}` when `M` has enough
  `N`-th roots of unity.
* `TauCeti.Dwork.SymmetryGroup.character_domRestrict_eq_iff`: `χ_a` and `χ_b` agree on `H₀` if and
  only if `a - b` is constant.
* `TauCeti.Dwork.ZeroShapedDatum.character_eq_iff`: two zero-shaped data have the same character
  if and only if their exponent vectors differ by a constant.
* `TauCeti.Dwork.SymmetryGroup.map_arrowCongr_fiberSubgroup`: permutations of coordinates preserve
  `H₀`, and `TauCeti.Dwork.SymmetryGroup.map_rev_fiberSubgroup`: so does the reversal.
* `TauCeti.Dwork.SymmetryGroup.character_arrowCongr`: `χ_a ∘ σ = χ_{a ∘ σ}`, and
  `TauCeti.Dwork.SymmetryGroup.character_rev`: `χ_a ∘ ς` is the character of the reversed vector.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, §3.
* T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS 47 (2011), §4.
* G. Boxer, F. Calegari, T. Gee, J. Newton and J. Thorne, *The Ramanujan and Sato–Tate
  conjectures for Bianchi modular forms*, §4.1.
-/

public section

open Finset

namespace TauCeti.Dwork

variable (N : ℕ) (M : Type*) [CommMonoid M]

/-- The **symmetry group of the Dwork pencil**, `H = μ_N^N / μ_N`: the `N`-tuples of `N`-th roots
of unity in `M`, modulo the diagonal. It acts on the pencil by scaling the coordinates. -/
abbrev SymmetryGroup : Type _ :=
  (Fin N → rootsOfUnity N M) ⧸ (Pi.constMonoidHom (Fin N) (rootsOfUnity N M)).range

namespace SymmetryGroup

variable {N M} in
/-- Two tuples of roots of unity have the same class in the symmetry group exactly when they
differ by a diagonal root of unity. -/
theorem mk_eq_mk_iff {ξ η : Fin N → rootsOfUnity N M} :
    (ξ : SymmetryGroup N M) = η ↔ ∃ ζ : rootsOfUnity N M, ∀ i, η i = ζ * ξ i := by
  rw [QuotientGroup.eq]
  simp only [MonoidHom.mem_range, Pi.constMonoidHom_apply, funext_iff, Function.const_apply,
    Pi.mul_apply, eq_inv_mul_iff_mul_eq, mul_comm (ξ _)]
  exact exists_congr fun _ ↦ forall_congr' fun _ ↦ eq_comm

/-- The **product map** `H → μ_N`, `[ξ] ↦ ∏ ξᵢ`. It is well defined because the diagonal element
of `ζ` has product `ζ ^ N = 1`. -/
def prodHom : SymmetryGroup N M →* rootsOfUnity N M :=
  QuotientGroup.lift _ Fintype.prodMonoidHom <| by
    rintro _ ⟨ζ, rfl⟩
    simp

@[simp]
theorem prodHom_mk (ξ : Fin N → rootsOfUnity N M) :
    prodHom N M (ξ : SymmetryGroup N M) = ∏ i, ξ i := by
  simp [prodHom]

/-- For `N ≥ 1` the product map is surjective: `x` is the product of `(x, 1, …, 1)`. -/
theorem prodHom_surjective [NeZero N] : Function.Surjective (prodHom N M) := fun x ↦
  ⟨(Pi.mulSingle 0 x : Fin N → rootsOfUnity N M), by simp⟩

/-- The subgroup `H₀ = {ξ : ∏ ξᵢ = 1} / μ_N` of the symmetry group, the kernel of the product map.
It acts on every fibre of the Dwork pencil. -/
def fiberSubgroup : Subgroup (SymmetryGroup N M) :=
  (prodHom N M).ker

theorem fiberSubgroup_eq_ker : fiberSubgroup N M = (prodHom N M).ker := (rfl)

variable {N M} in
theorem mem_fiberSubgroup_iff {x : SymmetryGroup N M} :
    x ∈ fiberSubgroup N M ↔ prodHom N M x = 1 :=
  Iff.rfl

variable {N M} in
@[simp]
theorem mk_mem_fiberSubgroup_iff {ξ : Fin N → rootsOfUnity N M} :
    (ξ : SymmetryGroup N M) ∈ fiberSubgroup N M ↔ ∏ i, ξ i = 1 := by
  simp [mem_fiberSubgroup_iff]

section Card

variable [Finite (rootsOfUnity N M)]

/-- `#H = #μ_N ^ (N - 1)`. -/
theorem natCard_eq : Nat.card (SymmetryGroup N M) = Nat.card (rootsOfUnity N M) ^ (N - 1) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · -- With no coordinates the group is trivial.
    have : Subsingleton (SymmetryGroup 0 M) := QuotientGroup.mk_surjective.subsingleton
    simp
  have : NeZero N := ⟨hN.ne'⟩
  have hinj : Function.Injective (Pi.constMonoidHom (Fin N) (rootsOfUnity N M)) :=
    Function.const_injective
  have hK := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
  have hG := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Pi.constMonoidHom (Fin N) (rootsOfUnity N M)).range
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin, ← hK] at hG
  have hpos : 0 < Nat.card (rootsOfUnity N M) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← hG, ← pow_succ, Nat.sub_add_cancel NeZero.one_le]

/-- `#H₀ = #μ_N ^ (N - 2)`. -/
theorem natCard_fiberSubgroup :
    Nat.card (fiberSubgroup N M) = Nat.card (rootsOfUnity N M) ^ (N - 2) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · have : Subsingleton (SymmetryGroup 0 M) := QuotientGroup.mk_surjective.subsingleton
    simp
  have : NeZero N := ⟨hN.ne'⟩
  have hG := Subgroup.card_ker_mul_card_of_surjective (prodHom_surjective N M)
  rw [← fiberSubgroup_eq_ker, natCard_eq] at hG
  obtain rfl | hN := (NeZero.one_le (n := N)).eq_or_lt
  · simpa using Nat.eq_one_of_mul_eq_one_right hG
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := rootsOfUnity N M))
  rw [hG, ← pow_succ, show N - 2 + 1 = N - 1 by omega]

end Card

/-- `#H = N ^ (N - 1)` when `M` has enough `N`-th roots of unity. -/
theorem natCard_eq_pow [HasEnoughRootsOfUnity M N] :
    Nat.card (SymmetryGroup N M) = N ^ (N - 1) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · have : Subsingleton (SymmetryGroup 0 M) := QuotientGroup.mk_surjective.subsingleton
    simp
  have : NeZero N := ⟨hN.ne'⟩
  rw [natCard_eq, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- `#H₀ = N ^ (N - 2)` when `M` has enough `N`-th roots of unity. -/
theorem natCard_fiberSubgroup_eq_pow [HasEnoughRootsOfUnity M N] :
    Nat.card (fiberSubgroup N M) = N ^ (N - 2) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · have : Subsingleton (SymmetryGroup 0 M) := QuotientGroup.mk_surjective.subsingleton
    simp
  have : NeZero N := ⟨hN.ne'⟩
  rw [natCard_fiberSubgroup, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

end SymmetryGroup

/-- The **exponent vectors with sum zero**, the kernel of `∑ : (ℤ/Nℤ)^N → ℤ/Nℤ`. They record the
characters of the symmetry group of the Dwork pencil. -/
def sumZeroExponents : AddSubgroup (Fin N → ZMod N) :=
  Fintype.sumAddMonoidHom.ker

variable {N} in
@[simp]
theorem mem_sumZeroExponents {a : Fin N → ZMod N} : a ∈ sumZeroExponents N ↔ ∑ i, a i = 0 := by
  simp [sumZeroExponents]

section Character

/-- The monomial character `ξ ↦ ∏ ξᵢ ^ aᵢ` of `μ_N^N`, the homomorphism whose restriction to the
`i`-th coordinate is `x ↦ x ^ aᵢ`. -/
private def monomialChar (a : Fin N → ZMod N) : (Fin N → rootsOfUnity N M) →* rootsOfUnity N M :=
  (Pi.monoidHomMulEquiv _ _).symm fun i ↦ powMonoidHom (a i).val

private theorem monomialChar_apply (a : Fin N → ZMod N) (ξ : Fin N → rootsOfUnity N M) :
    monomialChar N M a ξ = ∏ i, ξ i ^ (a i).val := by
  simp [monomialChar, Pi.monoidHomMulEquiv]

private theorem monomialChar_add (a b : Fin N → ZMod N) :
    monomialChar N M (a + b) = monomialChar N M a * monomialChar N M b := by
  ext ξ
  obtain rfl | hN := N.eq_zero_or_pos
  · -- With no coordinates every monomial character is trivial.
    simp [monomialChar_apply]
  have : NeZero N := ⟨hN.ne'⟩
  simp [monomialChar_apply, pow_val_add (rootsOfUnity.pow_eq_one (_ : rootsOfUnity N M)),
    prod_mul_distrib]

private theorem monomialChar_mulSingle (a : Fin N → ZMod N) (i : Fin N) (x : rootsOfUnity N M) :
    monomialChar N M a (Pi.mulSingle i x) = x ^ (a i).val :=
  -- The restriction of `monomialChar N M a` to the `i`-th coordinate is `x ↦ x ^ aᵢ`.
  DFunLike.congr_fun (congr_fun ((Pi.monoidHomMulEquiv _ _).apply_symm_apply
    fun i ↦ (powMonoidHom (a i).val : rootsOfUnity N M →* rootsOfUnity N M)) i) x

private theorem monomialChar_const (a : Fin N → ZMod N) (ζ : rootsOfUnity N M) :
    monomialChar N M a (Pi.constMonoidHom (Fin N) _ ζ) = ζ ^ (∑ i, a i).val := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp [monomialChar_apply]
  have : NeZero N := ⟨hN.ne'⟩
  simp only [monomialChar_apply, Pi.constMonoidHom_apply, Function.const_apply]
  rw [prod_pow_eq_pow_sum, ← pow_val_natCast (rootsOfUnity.pow_eq_one ζ), Nat.cast_sum]
  simp_rw [ZMod.natCast_zmod_val]

namespace SymmetryGroup

/-- The **character** `χ_a : H → μ_N`, `[ξ] ↦ ∏ ξᵢ ^ aᵢ`, of an exponent vector `a` with sum
zero. It is well defined because the diagonal element of `ζ` is sent to `ζ ^ (∑ aᵢ) = 1`. -/
def character (a : sumZeroExponents N) : SymmetryGroup N M →* rootsOfUnity N M :=
  QuotientGroup.lift _ (monomialChar N M a) <| by
    rintro _ ⟨ζ, rfl⟩
    rw [MonoidHom.mem_ker, monomialChar_const, mem_sumZeroExponents.1 a.property, ZMod.val_zero,
      pow_zero]

@[simp]
theorem character_mk (a : sumZeroExponents N) (ξ : Fin N → rootsOfUnity N M) :
    character N M a (ξ : SymmetryGroup N M) = ∏ i, ξ i ^ (a.val i).val := by
  simp [character, monomialChar_apply]

@[simp]
theorem character_add (a b : sumZeroExponents N) :
    character N M (a + b) = character N M a * character N M b :=
  QuotientGroup.monoidHom_ext _ <| by
    simp only [character, MonoidHom.mul_comp, QuotientGroup.lift_comp_mk']
    exact monomialChar_add N M a b

@[simp]
theorem character_zero : character N M 0 = 1 := by
  simpa using character_add N M 0 0

@[simp]
theorem character_neg (a : sumZeroExponents N) : character N M (-a) = (character N M a)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← character_add, neg_add_cancel, character_zero]

@[simp]
theorem character_sub (a b : sumZeroExponents N) :
    character N M (a - b) = character N M a / character N M b := by
  rw [sub_eq_add_neg, character_add, character_neg, div_eq_mul_inv]

variable {N M}

/-- When `M` has enough `N`-th roots of unity, every character `H → μ_N` is `χ_a` for exactly one
exponent vector `a` with sum zero. -/
theorem character_bijective [HasEnoughRootsOfUnity M N] :
    Function.Bijective (character N M) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · -- With no coordinates, both the exponent vectors and `H` are trivial.
    have : Subsingleton (SymmetryGroup 0 M) := QuotientGroup.mk_surjective.subsingleton
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, fun φ ↦ ⟨0, MonoidHom.ext fun x ↦ ?_⟩⟩
    rw [Subsingleton.elim x 1, map_one, map_one]
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g, hg, hpow⟩ := HasEnoughRootsOfUnity.exists_orderOf_eq_forall_exists_pow_val M N
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · -- Evaluate at the class of `Pi.mulSingle i g`.
    ext i
    have := DFunLike.congr_fun hab ((Pi.mulSingle i g : Fin N → rootsOfUnity N M) :
      SymmetryGroup N M)
    simp only [character, QuotientGroup.lift_mk, monomialChar_mulSingle] at this
    exact pow_val_injective hg this
  · -- Read off the exponents of `φ` on the generators `Pi.mulSingle i g`.
    choose a ha using fun i ↦ hpow (φ ((Pi.mulSingle i g : Fin N → rootsOfUnity N M) :
      SymmetryGroup N M))
    have hφ : φ.comp (QuotientGroup.mk' _) = monomialChar N M a := by
      refine MonoidHom.functions_ext _ _ _ fun i x ↦ ?_
      obtain ⟨k, rfl⟩ := hpow x
      -- `φ` commutes with powers, so it sends `Pi.mulSingle i (g ^ k)` to `(g ^ aᵢ) ^ k`.
      simp [monomialChar_mulSingle, Pi.mulSingle_pow, ← ha, ← pow_mul, mul_comm]
    have hsum : a ∈ sumZeroExponents N := by
      -- The diagonal element of `g` is trivial in `H`, so `g ^ (∑ aᵢ) = 1`.
      have h := DFunLike.congr_fun hφ (Pi.constMonoidHom (Fin N) _ g)
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, monomialChar_const,
        (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_range.2 ⟨g, rfl⟩), map_one] at h
      exact mem_sumZeroExponents.2 <| pow_val_injective hg <| by simpa using h.symm
    exact ⟨(⟨a, hsum⟩ : sumZeroExponents N), QuotientGroup.monoidHom_ext _ <| by
      rw [character, QuotientGroup.lift_comp_mk', hφ]⟩

variable (N M) in
/-- When `M` has enough `N`-th roots of unity, `a ↦ χ_a` identifies the exponent vectors with sum
zero with the characters `H → μ_N`. -/
noncomputable def characterEquiv [HasEnoughRootsOfUnity M N] :
    Multiplicative (sumZeroExponents N) ≃* (SymmetryGroup N M →* rootsOfUnity N M) :=
  MulEquiv.ofBijective
    ({ toFun a := character N M a.toAdd
       map_one' := character_zero N M
       map_mul' a b := character_add N M a.toAdd b.toAdd } :
      Multiplicative (sumZeroExponents N) →* (SymmetryGroup N M →* rootsOfUnity N M))
    character_bijective

@[simp]
theorem characterEquiv_apply [HasEnoughRootsOfUnity M N]
    (a : Multiplicative (sumZeroExponents N)) :
    characterEquiv N M a = character N M a.toAdd :=
  (rfl)

/-- The character of a constant exponent vector is trivial on `H₀`. -/
theorem character_domRestrict_eq_one_of_eq_const {a : sumZeroExponents N} {c : ZMod N}
    (ha : (a : Fin N → ZMod N) = fun _ ↦ c) :
    (character N M a).domRestrict (fiberSubgroup N M) = 1 := by
  ext ⟨x, hx⟩
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  rw [mk_mem_fiberSubgroup_iff] at hx
  simp [ha, prod_pow, hx]

/-- When `M` has enough `N`-th roots of unity, `χ_a` is trivial on `H₀` if and only if `a` is a
constant vector. -/
theorem character_domRestrict_eq_one_iff [HasEnoughRootsOfUnity M N] {a : sumZeroExponents N} :
    (character N M a).domRestrict (fiberSubgroup N M) = 1 ↔
      ∃ c : ZMod N, (a : Fin N → ZMod N) = fun _ ↦ c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ character_domRestrict_eq_one_of_eq_const hc⟩
  obtain rfl | hN := N.eq_zero_or_pos
  · exact ⟨0, funext fun i ↦ i.elim0⟩
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨a.val 0, funext fun i ↦ ?_⟩
  obtain ⟨g, hg, -⟩ := HasEnoughRootsOfUnity.exists_orderOf_eq_forall_exists_pow_val M N
  -- `Pi.mulSingle i g / Pi.mulSingle 0 g` lies in `H₀` and is sent to `g ^ aᵢ / g ^ a₀`.
  let ξ : Fin N → rootsOfUnity N M := Pi.mulSingle i g / Pi.mulSingle 0 g
  have hξ : (ξ : SymmetryGroup N M) ∈ fiberSubgroup N M :=
    mk_mem_fiberSubgroup_iff.2 <| by simp [ξ, prod_div_distrib]
  have := DFunLike.congr_fun h ⟨ξ, hξ⟩
  simp only [MonoidHom.domRestrict_apply, one_apply, character, QuotientGroup.lift_mk,
    ξ, map_div, monomialChar_mulSingle, div_eq_one] at this
  exact pow_val_injective hg this

/-- When `M` has enough `N`-th roots of unity, the characters `χ_a` and `χ_b` agree on `H₀` if and
only if `a - b` is a constant vector. -/
theorem character_domRestrict_eq_iff [HasEnoughRootsOfUnity M N] {a b : sumZeroExponents N} :
    (character N M a).domRestrict (fiberSubgroup N M) =
        (character N M b).domRestrict (fiberSubgroup N M) ↔
      ∃ c : ZMod N, (a : Fin N → ZMod N) - (b : Fin N → ZMod N) = fun _ ↦ c := by
  rw [← AddSubgroup.coe_sub, ← character_domRestrict_eq_one_iff (M := M), character_sub,
    MonoidHom.domRestrict_eq_one_iff, MonoidHom.ext_iff]
  simp [div_eq_one]

end SymmetryGroup

end Character

namespace SymmetryGroup

/-- The automorphism of `H` induced by a permutation `σ` of the coordinates,
`[ξ] ↦ [ξ ∘ σ⁻¹]`: the quotient of `MulEquiv.arrowCongr σ`. -/
def arrowCongr (σ : Equiv.Perm (Fin N)) : SymmetryGroup N M ≃* SymmetryGroup N M :=
  QuotientGroup.congr _ _ (MulEquiv.arrowCongr σ (MulEquiv.refl _)) <| by
    -- Permuting the coordinates of a constant tuple leaves it unchanged.
    have h : ((MulEquiv.arrowCongr σ (MulEquiv.refl (rootsOfUnity N M)) :
        (Fin N → rootsOfUnity N M) →* (Fin N → rootsOfUnity N M))).comp
          (Pi.constMonoidHom (Fin N) _) = Pi.constMonoidHom (Fin N) _ :=
      MonoidHom.ext fun ζ ↦ funext fun i ↦ by simp [MulEquiv.arrowCongr_apply]
    rw [MonoidHom.map_range, h]

@[simp]
theorem arrowCongr_mk (σ : Equiv.Perm (Fin N)) (ξ : Fin N → rootsOfUnity N M) :
    arrowCongr N M σ (ξ : SymmetryGroup N M) = ((fun i ↦ ξ (σ.symm i) : Fin N → _) :
      SymmetryGroup N M) :=
  (rfl)

@[simp]
theorem arrowCongr_one : arrowCongr N M 1 = MulEquiv.refl _ := by
  ext x
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  simp [Equiv.Perm.one_def]

theorem arrowCongr_mul (σ τ : Equiv.Perm (Fin N)) :
    arrowCongr N M (σ * τ) = (arrowCongr N M τ).trans (arrowCongr N M σ) := by
  ext x
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  simp [Equiv.Perm.mul_def]

@[simp]
theorem arrowCongr_symm (σ : Equiv.Perm (Fin N)) :
    (arrowCongr N M σ).symm = arrowCongr N M σ⁻¹ :=
  MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).2 <| by
    rw [← MulEquiv.trans_apply, ← arrowCongr_mul, mul_inv_cancel, arrowCongr_one,
      MulEquiv.refl_apply]

@[simp]
theorem prodHom_arrowCongr (σ : Equiv.Perm (Fin N)) (x : SymmetryGroup N M) :
    prodHom N M (arrowCongr N M σ x) = prodHom N M x := by
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  simpa using Equiv.prod_comp σ.symm ξ

/-- Permutations of the coordinates preserve `H₀`; in particular the reversal
`X_j ↦ X_{N+1-j}` normalises `H₀`. -/
@[simp]
theorem map_arrowCongr_fiberSubgroup (σ : Equiv.Perm (Fin N)) :
    (fiberSubgroup N M).map (arrowCongr N M σ : SymmetryGroup N M →* SymmetryGroup N M) =
      fiberSubgroup N M := by
  ext x
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, mem_fiberSubgroup_iff,
    mem_fiberSubgroup_iff, ← prodHom_arrowCongr N M σ, MulEquiv.apply_symm_apply]

/-- The automorphism of `H₀` induced by a permutation `σ` of the coordinates, the restriction of
`arrowCongr N M σ`. -/
def fiberSubgroupArrowCongr (σ : Equiv.Perm (Fin N)) : fiberSubgroup N M ≃* fiberSubgroup N M :=
  ((arrowCongr N M σ).subgroupMap (fiberSubgroup N M)).trans
    (MulEquiv.subgroupCongr (map_arrowCongr_fiberSubgroup N M σ))

@[simp]
theorem coe_fiberSubgroupArrowCongr_apply (σ : Equiv.Perm (Fin N)) (x : fiberSubgroup N M) :
    (fiberSubgroupArrowCongr N M σ x : SymmetryGroup N M) = arrowCongr N M σ x :=
  (rfl)

@[simp]
theorem fiberSubgroupArrowCongr_one : fiberSubgroupArrowCongr N M 1 = MulEquiv.refl _ :=
  MulEquiv.ext fun x ↦ Subtype.ext <| by simp

theorem fiberSubgroupArrowCongr_mul (σ τ : Equiv.Perm (Fin N)) :
    fiberSubgroupArrowCongr N M (σ * τ) =
      (fiberSubgroupArrowCongr N M τ).trans (fiberSubgroupArrowCongr N M σ) :=
  MulEquiv.ext fun x ↦ Subtype.ext <| by simp [arrowCongr_mul]

@[simp]
theorem fiberSubgroupArrowCongr_symm (σ : Equiv.Perm (Fin N)) :
    (fiberSubgroupArrowCongr N M σ).symm = fiberSubgroupArrowCongr N M σ⁻¹ :=
  MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).2 <| Subtype.ext <| by
    simp [← arrowCongr_symm]

/-- Precomposing `χ_a` with the permutation `σ` of the coordinates gives `χ_{a ∘ σ}`. -/
theorem character_arrowCongr (σ : Equiv.Perm (Fin N)) (a : sumZeroExponents N)
    (x : SymmetryGroup N M) :
    character N M a (arrowCongr N M σ x) =
      character N M ⟨a ∘ σ, mem_sumZeroExponents.2 <|
        (Equiv.sum_comp σ a).trans (mem_sumZeroExponents.1 a.property)⟩ x := by
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  simpa using (Equiv.prod_comp σ fun i ↦ ξ (σ.symm i) ^ (a.val i).val).symm

/-- The **reversal** `ς : X_j ↦ X_{N+1-j}` of the coordinates, acting on `H` by
`[ξ] ↦ [ξ ∘ rev]`. -/
def rev : SymmetryGroup N M ≃* SymmetryGroup N M :=
  arrowCongr N M Fin.revPerm

theorem rev_def : rev N M = arrowCongr N M Fin.revPerm :=
  (rfl)

@[simp]
theorem rev_mk (ξ : Fin N → rootsOfUnity N M) :
    rev N M (ξ : SymmetryGroup N M) = ((fun i ↦ ξ i.rev : Fin N → _) : SymmetryGroup N M) := by
  simp [rev]

/-- The reversal is an involution. -/
@[simp]
theorem rev_rev (x : SymmetryGroup N M) : rev N M (rev N M x) = x := by
  induction x using QuotientGroup.induction_on with | H ξ => ?_
  simp

@[simp]
theorem rev_symm : (rev N M).symm = rev N M :=
  MulEquiv.ext fun x ↦ (MulEquiv.symm_apply_eq _).2 (rev_rev N M x).symm

@[simp]
theorem prodHom_rev (x : SymmetryGroup N M) : prodHom N M (rev N M x) = prodHom N M x :=
  prodHom_arrowCongr N M Fin.revPerm x

/-- The reversal `ς` normalises `H₀`. -/
@[simp]
theorem map_rev_fiberSubgroup :
    (fiberSubgroup N M).map (rev N M : SymmetryGroup N M →* SymmetryGroup N M) =
      fiberSubgroup N M :=
  map_arrowCongr_fiberSubgroup N M Fin.revPerm

/-- Conjugating by the reversal sends `χ_a` to the character of the reversed vector. -/
theorem character_rev (a : sumZeroExponents N) (x : SymmetryGroup N M) :
    character N M a (rev N M x) =
      character N M ⟨(a : Fin N → ZMod N) ∘ Fin.rev, mem_sumZeroExponents.2 <|
        (Equiv.sum_comp Fin.revPerm (a : Fin N → ZMod N)).trans
          (mem_sumZeroExponents.1 a.property)⟩ x :=
  character_arrowCongr N M Fin.revPerm a x

end SymmetryGroup

namespace ZeroShapedDatum

variable {N} {n : ℕ}

/-- The exponent vector of a zero-shaped datum, as an exponent vector with sum zero. -/
def sumZeroExponent (D : ZeroShapedDatum N n) : sumZeroExponents N :=
  ⟨D.a, mem_sumZeroExponents.2 D.sum_eq_zero⟩

@[simp]
theorem coe_sumZeroExponent (D : ZeroShapedDatum N n) :
    (D.sumZeroExponent : Fin N → ZMod N) = D.a :=
  (rfl)

/-- The **character of a zero-shaped datum** `a`: the character `χ_a` of the symmetry group,
restricted to the subgroup `H₀` acting on the fibres of the Dwork pencil. Its isotypic projector
cuts the eigen-local-system of the datum out of the middle cohomology of the pencil. -/
def character (D : ZeroShapedDatum N n) :
    SymmetryGroup.fiberSubgroup N M →* rootsOfUnity N M :=
  (SymmetryGroup.character N M D.sumZeroExponent).domRestrict _

@[simp]
theorem character_apply (D : ZeroShapedDatum N n) (x : SymmetryGroup.fiberSubgroup N M) :
    D.character M x = SymmetryGroup.character N M D.sumZeroExponent x :=
  (rfl)

theorem character_def (D : ZeroShapedDatum N n) :
    D.character M = (SymmetryGroup.character N M D.sumZeroExponent).domRestrict
      (SymmetryGroup.fiberSubgroup N M) :=
  (rfl)

/-- When `M` has enough `N`-th roots of unity, two zero-shaped data have the same character if and
only if their exponent vectors differ by a constant vector. -/
theorem character_eq_iff [HasEnoughRootsOfUnity M N] {n' : ℕ} {D : ZeroShapedDatum N n}
    {D' : ZeroShapedDatum N n'} :
    D.character M = D'.character M ↔ ∃ c : ZMod N, D.a - D'.a = fun _ ↦ c :=
  SymmetryGroup.character_domRestrict_eq_iff

end ZeroShapedDatum

end TauCeti.Dwork
