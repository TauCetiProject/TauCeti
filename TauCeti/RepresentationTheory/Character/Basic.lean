/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.AsAlgebraHom
-- Non-public: a space of linear maps is finite-dimensional only when both spaces are.
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap

/-!
# Basic facts about characters

The trace character vanishes when the representation space is not finite-dimensional.
The character of the restriction of a representation along a monoid homomorphism `f` is the
composite of its character with `f` (`Representation.character_comp`).

The trace of a monoid-algebra action after `ρ x` is the sum of the translated character values
weighted by the algebra element's coefficients (`Representation.trace_mul_asAlgebraHom_eq_sum`).
The trace function of `k[G]` on a representation is determined by its character, and is additive
in characters (`Representation.trace_asAlgebraHom_eq_sum_of_character_eq_sum`,
`Representation.trace_asAlgebraHom_eq_of_character_eq`).

As the character vanishes in infinite dimension, a representation whose character is nonzero at
some element is finite-dimensional
(`Representation.finiteDimensional_of_character_ne_zero`).

For two representations and a homomorphism `f : H →* G` from a finite group, for instance the
inclusion of a finite subgroup, the sum `∑ h ∈ H, χ(g f(h)) χ'((g f(h))⁻¹)` is the trace of
`σ g ∘ S`, where `σ` is the conjugation action on `W →ₗ[k] V` and `S` the sum of `σ ∘ f` over `H`
(`Representation.sum_character_mul_mul_character_mul_inv_eq_trace`); no finiteness of `V` or `W`
is needed, as the character of `linHom ρ' ρ` is `g ↦ χ'(g⁻¹) χ(g)` in any dimension
(`Representation.character_linHom`). Hence, if `G` is finite and its order is zero in `k`,
`∑ g, χ(g) χ'(g⁻¹) = 0`, as the sum of `σ` over `G` is then nilpotent
(`Representation.sum_character_mul_character_inv_eq_zero_of_natCard_eq_zero`).

The trace of the action is a class function for a representation over a commutative semiring on
any additive commutative monoid (`Representation.trace_conj`). `Representation.character` and
`Representation.char_conj` ask for an additive group structure on the carrier, so this form
applies to representations such as `Representation.symmetricPower`, which is built on the
additive monoid instance of the symmetric power rather than on the one underlying its additive
group.

On a free module over a commutative ring, an element `g` acting by a scalar `c` has character
`finrank k V · c` (`Representation.character_eq_finrank_mul_of_apply_eq_smul`).

A commutator `g x g⁻¹ x⁻¹` acting by a scalar `a ≠ 1` forces the character to vanish at `g`
(`Representation.character_eq_zero_of_commutator_apply_eq_smul`): conjugating `g` by `x`
multiplies `ρ g` by that scalar while preserving the trace.

The `n`-th power map is a bijection of a group `G` whenever `n` is coprime to `|G|`
(`Nat.Coprime.pow_left_bijective`), so the average `|G|⁻¹ ∑_g χ(gⁿ)` of an irreducible character
`χ` equals the average `|G|⁻¹ ∑_g χ(g)`, which is the dimension of the invariants
(`Representation.card_inv_mul_sum_char_eq_finrank`). An irreducible representation has a nonzero
invariant vector only when it is the trivial line, so the average is `1` for the trivial
character and `0` otherwise (`Representation.card_inv_mul_sum_char_pow_eq_zero_iff_of_coprime`).

For a right action of a group `H`, written as a representation of `Hᵐᵒᵖ`, the dimension of the
invariants of a subgroup `S` whose order is finite and nonzero in the field is the average
`|S|⁻¹ ∑_{u ∈ S} tr(u)` of the character over `S`
(`Representation.natCast_finrank_invariants_comp_op_subtype`).

Over a field of characteristic zero, a finite-dimensional representation of a finite group whose
character sums to `0` has norm `∑ g, σ g = 0`
(`Representation.norm_eq_zero_of_sum_character_eq_zero`). Applied to a space of linear maps, this
shows that, for a homomorphism `i : G →* H` from a finite group and `s ∈ H`, the twisted character
sum `∑ g, χ_τ(i g * s) • ρ g` vanishes when `∑ g, χ_τ(i g) χ_ρ(g) = 0`
(`Representation.sum_character_mul_smul_eq_zero`). Hence the character sum
`∑ g, χ_τ(g⁻¹) • ρ g` of `τ` acting in a finite-dimensional `ρ` vanishes exactly when the
characters are orthogonal, that is `∑ g, χ_τ(g⁻¹) χ_ρ(g) = 0`
(`Representation.sum_character_inv_smul_eq_zero_iff`), as in
`New.IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff` in
`src/Lib/General/Groups/CharacterTheory.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), which proves
it with a tensor product.
-/

public section

universe u v w

namespace Representation

/-- The trace of the action of a monoid-algebra element `a` after `ρ x` is the sum of the
character values at `x * g` weighted by the coefficients of `a` at `g`. -/
theorem trace_mul_asAlgebraHom_eq_sum {k G V : Type*} [Field k] [Monoid G] [Fintype G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (a : MonoidAlgebra k G) (x : G) :
    LinearMap.trace k V (ρ x * ρ.asAlgebraHom a) =
      ∑ g : G, a.coeff g • ρ.character (x * g) := by
  -- This generalizes the character-sum trace calculation used for central idempotents.
  rw [asAlgebraHom_eq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [mul_smul_comm, ← map_mul ρ, map_smul, character]

/-- **Traces on the monoid algebra are additive in characters.** If the character of a
representation is a finite sum of characters of other representations, then every element of
`k[G]` acts on it with the corresponding sum of traces. -/
theorem trace_asAlgebraHom_eq_sum_of_character_eq_sum {k G V ι : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {V' : ι → Type*} [∀ i, AddCommGroup (V' i)]
    [∀ i, Module k (V' i)] {ρ : Representation k G V} {σ : ∀ i, Representation k G (V' i)}
    (s : Finset ι) (h : ρ.character = ∑ i ∈ s, (σ i).character) (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) =
      ∑ i ∈ s, LinearMap.trace k (V' i) ((σ i).asAlgebraHom a) := by
  have hlin : (LinearMap.trace k V).comp ρ.asAlgebraHom.toLinearMap =
      ∑ i ∈ s, (LinearMap.trace k (V' i)).comp (σ i).asAlgebraHom.toLinearMap :=
    MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring <| by
      simpa [character, Finset.sum_apply] using congrFun h g
  simpa using LinearMap.congr_fun hlin a

/-- **The character determines the trace on the monoid algebra.** If two representations have the
same character, then every element of `k[G]` acts on them with the same trace. -/
theorem trace_asAlgebraHom_eq_of_character_eq {k G V W : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (h : ρ.character = σ.character) (a : MonoidAlgebra k G) :
    LinearMap.trace k V (ρ.asAlgebraHom a) = LinearMap.trace k W (σ.asAlgebraHom a) := by
  simpa using trace_asAlgebraHom_eq_sum_of_character_eq_sum (σ := fun _ : Unit => σ) {()}
    (by simpa using h) a

/-- Expand the averaging projection between a translation and an arbitrary endomorphism
inside a trace. -/
theorem trace_mul_averageMap_mul {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (K : Subgroup G) [Fintype K]
    [Invertible (Fintype.card K : k)] (x : G) (A : Module.End k V) :
    LinearMap.trace k V (ρ x * averageMap (ρ.comp K.subtype) * A) =
      ⅟(Fintype.card K : k) * ∑ a : K, LinearMap.trace k V (ρ (x * a) * A) := by
  rw [averageMap_eq_invOf_card_smul_norm, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [norm, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, MonoidHom.comp_apply,
    Subgroup.subtype_apply]

/-- The character vanishes on a representation space that is not finite-dimensional. -/
theorem character_eq_zero_of_not_finite {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (h : ¬ FiniteDimensional k V) :
    ρ.character = 0 := by
  funext g
  simp [character, TauCeti.LinearMap.trace_eq_zero_of_not_finite h]

/-- A representation whose character is nonzero at some element is finite-dimensional: this is the
contrapositive of `Representation.character_eq_zero_of_not_finite`. It is typically applied at
`g = 1`, for instance over a field of characteristic zero to a character whose restriction to a
subgroup is irreducible (its value at `1` is then a degree, which is nonzero in `k`). -/
theorem finiteDimensional_of_character_ne_zero {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {g : G} (h : ρ.character g ≠ 0) :
    FiniteDimensional k V := by
  by_contra hV
  exact h (by rw [ρ.character_eq_zero_of_not_finite hV, Pi.zero_apply])

/-- The character of the restriction of `ρ` along `f : H →* G` is `ρ.character ∘ f`. -/
@[simp]
theorem character_comp {k G H V : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (f : H →* G) :
    character (ρ.comp f) = ρ.character ∘ f :=
  rfl

/-- **The character of `Hom(V, W)`, in any dimension**: the character of the conjugation action
`Representation.linHom ρ σ` on `V →ₗ[k] W` is `g ↦ χ_ρ(g⁻¹) χ_σ(g)`. This is Mathlib's
`Representation.char_linHom` without its finite-dimensionality hypotheses: otherwise one of the
characters vanishes, and so does every trace on `V →ₗ[k] W`, which is then either zero or not
finite-dimensional (`Module.finite_linearMap_iff`). -/
@[simp]
theorem character_linHom {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) (g : G) :
    (linHom ρ σ).character g = ρ.character g⁻¹ * σ.character g := by
  by_cases hfin : FiniteDimensional k V ∧ FiniteDimensional k W
  · obtain ⟨_, _⟩ := hfin
    exact char_linHom ρ σ g
  have hR : ρ.character g⁻¹ * σ.character g = 0 := by
    rcases not_and_or.mp hfin with hV | hW
    · rw [ρ.character_eq_zero_of_not_finite hV, Pi.zero_apply, zero_mul]
    · rw [σ.character_eq_zero_of_not_finite hW, Pi.zero_apply, mul_zero]
  rw [hR, character]
  by_cases hHom : Module.Finite k (V →ₗ[k] W)
  · -- `V` or `W` is zero, so `V →ₗ[k] W` is zero and so is the endomorphism `linHom ρ σ g`.
    have : Subsingleton (V →ₗ[k] W) := by
      rcases subsingleton_or_nontrivial V with hV | hV
      · infer_instance
      rcases subsingleton_or_nontrivial W with hW | hW
      · infer_instance
      exact absurd (Module.finite_linearMap_iff.mp hHom) hfin
    have h0 : linHom ρ σ g = 0 := Subsingleton.elim _ _
    rw [h0, map_zero]
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hHom, LinearMap.zero_apply]

-- Statement extracted from the proof of TauCeti.ClassFunction.invMap_ofCharacter
-- (CharacterTable/ClassFunction/Basic.lean at f7a6205b5c891464e8288d03170f3533b44d687b).
/-- The dual character evaluates the original character at the inverse, in any dimension. -/
@[simp]
theorem character_dual {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) : ρ.dual.character g = ρ.character g⁻¹ := by
  have hdual : ρ.dual = linHom ρ (trivial k G k) := by
    ext x f v
    simp only [dual_apply, Module.Dual.transpose_apply, linHom_apply, LinearMap.comp_apply,
      trivial_apply]
  rw [hdual, character_linHom, char_trivial, Module.finrank_self, Nat.cast_one, mul_one]

/-- **A coset sum of characters is a trace.** Let `χ` and `χ'` be the characters of `ρ` and `ρ'`,
let `σ = Representation.linHom ρ' ρ` be the action of `G` on `W →ₗ[k] V` by conjugation, and let
`f : H →* G` be a homomorphism from a finite group. Then `∑ h ∈ H, χ(g f(h)) χ'((g f(h))⁻¹)` is
the trace of `σ g ∘ S`, where `S = ∑ h ∈ H, σ (f h)` is the group sum `Representation.norm` of
`σ ∘ f`. For the inclusion `f` of a finite subgroup `N` the left side is the sum over the coset
`g N`; for `f = id` and `g = 1` it is `∑ g, χ(g) χ'(g⁻¹)`. Neither space need be
finite-dimensional (`Representation.character_linHom`). -/
theorem sum_character_mul_mul_character_mul_inv_eq_trace {k G H V W : Type*} [Field k] [Group G]
    [Group H] [Fintype H] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (ρ' : Representation k G W) (f : H →* G) (g : G) :
    ∑ h : H, ρ.character (g * f h) * ρ'.character (g * f h)⁻¹ =
      LinearMap.trace k _ (linHom ρ' ρ g * norm ((linHom ρ' ρ).comp f)) := by
  rw [Representation.norm, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  -- Each term is `σ.character (g * f h)`, the trace of `σ (g * f h) = σ g * σ (f h)`.
  rw [mul_comm (ρ.character _), ← character_linHom, character, MonoidHom.comp_apply, map_mul]

/-- **Characters pair to `0` when `|G|` is zero in `k`.** If the order of the finite group `G` is
zero in `k`, then `∑ g, χ(g) χ'(g⁻¹) = 0` for the characters `χ` and `χ'` of any two
representations `ρ` and `ρ'` of `G`. The sum is the trace of the group sum `S = ∑ g, σ g` of the
conjugation action `σ` of `G` on `W →ₗ[k] V`
(`Representation.sum_character_mul_mul_character_mul_inv_eq_trace`), and `S` is nilpotent:
`S ∘ S = |G| • S = 0` (`Representation.norm_mul_norm`). -/
theorem sum_character_mul_character_inv_eq_zero_of_natCard_eq_zero {k G V W : Type*} [Field k]
    [Group G] [Fintype G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (ρ' : Representation k G W) (hG : (Nat.card G : k) = 0) :
    ∑ g, ρ.character g * ρ'.character g⁻¹ = 0 := by
  let σ := linHom ρ' ρ
  have hsum : ∑ g, ρ.character g * ρ'.character g⁻¹ = LinearMap.trace k _ σ.norm := by
    simpa only [one_mul, MonoidHom.id_apply, map_one, MonoidHom.comp_id] using
      ρ.sum_character_mul_mul_character_mul_inv_eq_trace ρ' (MonoidHom.id G) 1
  have hS : σ.norm * σ.norm = 0 := by
    rw [σ.norm_mul_norm, ← Nat.cast_smul_eq_nsmul k, hG, zero_smul]
  exact hsum.trans (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hS]⟩).eq_zero

/-- The trace of the action is constant on conjugacy classes. This is `Representation.char_conj`
for a representation on an additive commutative monoid. -/
theorem trace_conj {R G M : Type*} [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
    (ρ : Representation R G M) (g h : G) :
    LinearMap.trace R M (ρ (h * g * h⁻¹)) = LinearMap.trace R M (ρ g) := by
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

/-- **The character at an element acting by a scalar.** If `g` acts on a free module `V` as
multiplication by `c`, the character of `ρ` at `g` is `finrank k V · c`. In infinite rank both
sides are zero. -/
theorem character_eq_finrank_mul_of_apply_eq_smul {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] [Module.Free k V] (ρ : Representation k G V) {g : G} {c : k}
    (h : ∀ v, ρ g v = c • v) : ρ.character g = Module.finrank k V * c := by
  have hg : ρ g = c • LinearMap.id := LinearMap.ext fun v ↦ by simp [h v]
  simp [character, hg, mul_comm]

/-- **A commutator acting by a nontrivial scalar kills the character.** If the commutator
`g x g⁻¹ x⁻¹` acts on `V` as multiplication by a scalar `a ≠ 1`, then the character of `ρ`
vanishes at `g`. No finiteness of `G` or of `V` is needed. -/
theorem character_eq_zero_of_commutator_apply_eq_smul {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) {g x : G} {a : k} (ha : a ≠ 1)
    (h : ∀ v, ρ (g * x * g⁻¹ * x⁻¹) v = a • v) : ρ.character g = 0 := by
  have hc : ρ (g * x * g⁻¹ * x⁻¹) = a • (1 : Module.End k V) :=
    LinearMap.ext fun v => (h v).trans (by simp)
  have key : ρ.character g = a * ρ.character g :=
    calc ρ.character g = ρ.character (g * x * g⁻¹ * x⁻¹ * (x * g * x⁻¹)) := by
          congr 1
          group
      _ = a * ρ.character g := by
          simp [character, map_mul ρ _ (x * g * x⁻¹), hc, ← trace_conj ρ g x]
  have h1 : (1 - a) * ρ.character g = 0 := by linear_combination key
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm ha))

section Average

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G] [Fintype G]
  [Invertible (Nat.card G : k)] [AddCommGroup V] [Module k V]

/-- **For an irreducible representation and `n` coprime to `|G|`, the average `|G|⁻¹ ∑_g χ(gⁿ)` is
`0` exactly when its character is nontrivial.** Over any field in which `|G|` is invertible. -/
theorem card_inv_mul_sum_char_pow_eq_zero_iff_of_coprime (ρ : Representation k G V)
    [ρ.IsIrreducible] {n : ℕ} (hn : (Nat.card G).Coprime n) :
    (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character (g ^ n) = 0 ↔ ρ.character ≠ fun _ => 1 := by
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  -- The `n`-th power map permutes `G`, so the average of `χ(gⁿ)` is the dimension of the
  -- invariants.
  rw [Fintype.sum_bijective _ hn.pow_left_bijective _ (ρ.character ·)
    fun _ => rfl, card_inv_mul_sum_char_eq_finrank]
  refine ⟨fun h hχ => ?_, fun hχ => by_contra fun h => hχ ?_⟩
  · rw [← card_inv_mul_sum_char_eq_finrank, hχ, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, nsmul_eq_mul, mul_one, inv_mul_cancel_of_invertible] at h
    exact one_ne_zero h
  · -- A nonzero invariant vector makes `ρ` the trivial line.
    have hne : ρ.invariants ≠ ⊥ := fun hb => h (by rw [hb, finrank_bot, Nat.cast_zero])
    funext g
    rw [‹ρ.IsIrreducible›.eq_trivial_of_invariants_ne_bot hne, char_trivial,
      ‹ρ.IsIrreducible›.finrank_eq_one_of_invariants_ne_bot hne, Nat.cast_one]

end Average

open MulOpposite Module in
/-- **The dimension of the invariants of a finite subgroup is the average of the character.**
For a right action of a group `H` on `M`, written as a representation of `Hᵐᵒᵖ`, and a subgroup
`S` of `H` whose order is finite and nonzero in `K`, `dim M^S = |S|⁻¹ ∑_{u ∈ S} tr(u | M)`. -/
theorem natCast_finrank_invariants_comp_op_subtype {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] {H : Type*} [Group H] (ρ : Representation K Hᵐᵒᵖ M)
    (S : Subgroup H) (hS : (Nat.card S : K) ≠ 0) :
    (finrank K (invariants (ρ.comp (MonoidHom.op S.subtype))) : K) =
      (Nat.card S : K)⁻¹ * ∑ᶠ u : S, ρ.character (op (u : H)) := by
  have := Nat.finite_of_card_ne_zero fun h ↦ hS (by rw [h, Nat.cast_zero])
  have := Fintype.ofFinite S
  have : Fintype Sᵐᵒᵖ := Fintype.ofEquiv S MulOpposite.opEquiv
  have hS' : Nat.card Sᵐᵒᵖ = Nat.card S := Nat.card_congr MulOpposite.opEquiv.symm
  have : Invertible (Nat.card Sᵐᵒᵖ : K) := invertibleOfNonzero (by rwa [hS'])
  rw [← card_inv_mul_sum_char_eq_finrank, hS', finsum_eq_sum_of_fintype, character_comp]
  congr 1
  exact (Fintype.sum_equiv MulOpposite.opEquiv _ _ fun _ ↦ rfl).symm

section CharZero

variable {k : Type u} {G : Type v} {V : Type w} {W : Type*} [Field k] [CharZero k] [Group G]
  [Fintype G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

open Module in
/-- **A character with vanishing sum has vanishing norm.** Over a field of characteristic zero, if
the character of a finite-dimensional representation `σ` of a finite group sums to `0`, then `σ`
has no invariants, so its norm `∑ g, σ g` is `0`. -/
theorem norm_eq_zero_of_sum_character_eq_zero [FiniteDimensional k V]
    (σ : Representation k G V) (h : ∑ g, σ.character g = 0) : σ.norm = 0 := by
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hd := σ.card_inv_mul_sum_char_eq_finrank
  rw [h, mul_zero, eq_comm, Nat.cast_eq_zero] at hd
  have hbot : σ.invariants = ⊥ := Submodule.finrank_eq_zero.mp hd
  ext v
  have hv : σ.norm v ∈ σ.invariants := fun g ↦ σ.self_norm_apply g v
  simpa [hbot] using hv

open Module in
/-- **A twisted character sum vanishes on orthogonal representations.** Over a field of
characteristic zero, let `i : G →* H` with `G` finite, `τ` a representation of `H` and `s ∈ H`. If
`χ_τ ∘ i` is orthogonal to the character of a finite-dimensional representation `ρ` of `G`, in the
sense `∑ g, χ_τ(i g) χ_ρ(g) = 0`, then `∑ g, χ_τ(i g * s) • ρ g = 0`. The representation `τ` need
not be finite-dimensional; if it is not, its character is `0`. -/
theorem sum_character_mul_smul_eq_zero {H : Type*} [Monoid H] [FiniteDimensional k V]
    (ρ : Representation k G V) (τ : Representation k H W) (i : G →* H) (s : H)
    (h : ∑ g, τ.character (i g) * ρ.character g = 0) :
    ∑ g, τ.character (i g * s) • ρ g = 0 := by
  by_cases hW : FiniteDimensional k W
  swap
  · simp [τ.character_eq_zero_of_not_finite hW]
  -- `Hom((τ ∘ i)^*, V)` has character `g ↦ χ_τ(i g) χ_ρ(g)`, so its norm vanishes.
  let σ := linHom (dual (τ.comp i)) ρ
  have hnorm := norm_eq_zero_of_sum_character_eq_zero σ (by simpa [σ, character_comp] using h)
  -- Applied to `φ ↦ φ w • v` and evaluated at `φ`, the norm gives `∑ g, φ (τ (i g) w) • ρ g v`.
  have key (w : W) (φ : Dual k W) (v : V) : ∑ g, φ (τ (i g) w) • ρ g v = 0 := by
    have := LinearMap.congr_fun (LinearMap.congr_fun hnorm ((Dual.eval k W w).smulRight v)) φ
    simpa [σ, norm, linHom_apply, dual_apply, LinearMap.sum_apply, Dual.transpose_apply] using this
  -- Contracting that sum against a basis of `W` gives the character sum.
  let b := Module.finBasis k W
  have htr (g : G) : τ.character (i g * s) = ∑ j, b.coord j (τ (i g) (τ s (b j))) := by
    rw [character, map_mul, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
    simp [LinearMap.toMatrix_apply]
  ext v
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, htr, Finset.sum_smul,
    LinearMap.zero_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ key _ _ v

/-- **The character sum vanishes iff the characters are orthogonal.** Over a field of
characteristic zero, for a finite-dimensional representation `ρ` of a finite group, the character
sum `∑ g, χ_τ(g⁻¹) • ρ g` of `τ` acting in `ρ` vanishes exactly when
`∑ g, χ_τ(g⁻¹) χ_ρ(g) = 0`. The representation `τ` need not be finite-dimensional; if it is not,
its character is `0` and both sides hold. -/
theorem sum_character_inv_smul_eq_zero_iff [FiniteDimensional k V] (ρ : Representation k G V)
    (τ : Representation k G W) :
    ∑ g, τ.character g⁻¹ • ρ g = 0 ↔ ∑ g, τ.character g⁻¹ * ρ.character g = 0 := by
  refine ⟨fun h ↦ ?_, fun hpair ↦ ?_⟩
  · simpa [map_sum, map_smul, character] using congrArg (LinearMap.trace k V) h
  -- This is the untwisted sum for the dual of `τ`, whose character is `g ↦ χ_τ(g⁻¹)`.
  · simpa using sum_character_mul_smul_eq_zero ρ (dual τ) (MonoidHom.id G) 1 (by simpa using hpair)

end CharZero

end Representation
