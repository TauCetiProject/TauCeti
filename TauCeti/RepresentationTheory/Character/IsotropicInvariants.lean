/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Character.FullyRamified
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Imprimitivity
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Isotropic invariants of fully ramified representations

Let `k` be a field, `J` a finite group, `H ≤ J` a subgroup containing every commutator, and
`θ : H →* kˣ` a fully ramified character (`MonoidHom.IsFullyRamified`) that is invariant under
conjugation by `J`. Then `(g, x) ↦ θ(g x g⁻¹ x⁻¹)` is a pairing on `J`, multiplicative in each
variable (`MonoidHom.IsFullyRamified.commutatorPairing`), trivial on `H` and nondegenerate modulo
`H`; it is the commutator pairing on the finite abelian group `J / H`. For a subgroup `U ≤ J` let
`Q = {q ∈ J | θ(q u q⁻¹ u⁻¹) = 1 for all u ∈ U}` be its orthogonal
(`MonoidHom.IsFullyRamified.orthogonal`). The pairing is perfect: `[J : Q] = [U : U ∩ H]`.

Now suppose that `k` has characteristic zero, let `ρ` be a representation of `J` on a
finite-dimensional space `E` on which `H` acts through the scalars `θ`, and suppose that `θ` is
trivial on `U ∩ H`. Then the `U`-invariants `E^U` are stable under `Q`, and:

* `[U : U ∩ H] · dim E^U = dim E`, by averaging the character of `ρ` over `U`, as that character
  vanishes off `H` and equals `dim E` on `U ∩ H`; hence `[J : Q] · dim E^U = dim E`;
* if `ρ` is irreducible, `E^U` is an irreducible representation of `Q`, and `ρ` is induced from it;
* if `ρ` is irreducible and `k` is algebraically closed, `(dim E^U)² · |H U| = |Q|`.

The hypothesis on `U ∩ H` makes `U` isotropic: `H ⊔ U ≤ Q`. This is how the Heisenberg
representation of a fully ramified character is cut down along an isotropic subgroup in the
construction of types for `p`-adic groups. For a Heisenberg group `H(V)` over a finite field, with
`H` its centre and `U` the elements `(0, i)` of an isotropic subspace `I`, the orthogonal `Q` is
the group of elements `(t, v)` with `v ∈ I^⊥`, and `E^U` has dimension `q^{dim (I^⊥ / I) / 2}`.

## Implementation notes

The proof does not go through the fully ramified theory of `Q`. Dedekind's bound on characters
(`MonoidHom.index_ker_le_index`), applied to both sides of the commutator pairing, gives the
index of `Q`. Every nonzero `Q`-stable subspace of `E` has translates spanning `E`, so its
dimension is at least `dim E / [J : Q]`, which is `dim E^U`. This gives the irreducibility, and
the imprimitivity criterion `Subrepresentation.nonempty_equiv_ind_of_iSup_map_eq_top` the
induction.

## Main statements

* `MonoidHom.IsFullyRamified.commutatorPairing`: the commutator pairing `g ↦ (x ↦ θ(g x g⁻¹ x⁻¹))`.
* `MonoidHom.IsFullyRamified.orthogonal`: the orthogonal `Q` of a subgroup `U`, with membership
  `MonoidHom.IsFullyRamified.mem_orthogonal`; it contains `H`, is normal, and contains `H ⊔ U`
  when `θ` is trivial on `U ∩ H`.
* `MonoidHom.IsFullyRamified.index_orthogonal`: `[J : Q] = [U : U ∩ H]`.
* `MonoidHom.IsFullyRamified.relIndex_mul_finrank_invariants`: `[U : U ∩ H] · dim E^U = dim E`.
* `MonoidHom.IsFullyRamified.invariantsSubrepresentation`: `E^U` as a representation of `Q`.
* `MonoidHom.IsFullyRamified.isIrreducible_toRepresentation_invariantsSubrepresentation`: it is
  irreducible.
* `MonoidHom.IsFullyRamified.nonempty_equiv_ind_invariantsSubrepresentation`: `ρ` is induced from
  it.
* `MonoidHom.IsFullyRamified.finrank_invariants_sq_mul_card_sup`: `(dim E^U)² · |H U| = |Q|`.

## References

* S. Stevens, *The supercuspidal representations of p-adic classical groups*, Invent. Math. 172
  (2008), Lemma 5.6, Corollary 5.7 and Lemma 5.12.
* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic*, arXiv:2501.18553, Lemma 3.3.4(b).
* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6, for fully ramified characters.
-/

public section

open Module Representation

namespace MonoidHom.IsFullyRamified

variable {k J E : Type*} [Field k] [Group J] [AddCommGroup E] [Module k E] {H : Subgroup J}
  {θ : H →* kˣ}

section Pairing

private theorem map_mk_eq_one {a : J} (ha : a ∈ H) (h : a = 1) : θ ⟨a, ha⟩ = 1 := by
  subst h
  exact θ.map_one

/-- **The commutator pairing of a fully ramified character.** For a fully ramified character `θ`
of `H` that is invariant under conjugation by `J`, the pairing `(g, x) ↦ θ(g x g⁻¹ x⁻¹)`, which is
multiplicative in each variable, as a homomorphism from `J` to the characters of `J`. -/
def commutatorPairing (hθ : θ.IsFullyRamified)
    (hinv : ∀ (g : J) (h : H), θ ⟨g * h * g⁻¹, hθ.normal.conj_mem h h.property g⟩ = θ h) :
    J →* J →* kˣ where
  toFun g :=
    { toFun x := θ ⟨g * x * g⁻¹ * x⁻¹, hθ.commutator_mem g x⟩
      map_one' := map_mk_eq_one _ (by group)
      map_mul' x y := by
        rw [← hinv x ⟨_, hθ.commutator_mem g y⟩, ← map_mul]
        exact congrArg θ (Subtype.ext (by simp only [Subgroup.coe_mul]; group)) }
  map_one' := MonoidHom.ext fun x ↦ by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply]
    exact map_mk_eq_one _ (by group)
  map_mul' g g' := MonoidHom.ext fun x ↦ by
    rw [MonoidHom.mul_apply, mul_comm]
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← hinv g ⟨_, hθ.commutator_mem g' x⟩, ← map_mul]
    exact congrArg θ (Subtype.ext (by simp only [Subgroup.coe_mul]; group))

variable (hθ : θ.IsFullyRamified)
  (hinv : ∀ (g : J) (h : H), θ ⟨g * h * g⁻¹, hθ.normal.conj_mem h h.property g⟩ = θ h)

/-- The commutator pairing evaluated at `(g, x)` is `θ(g x g⁻¹ x⁻¹)`. -/
@[simp]
theorem commutatorPairing_apply (g x : J) :
    hθ.commutatorPairing hinv g x = θ ⟨g * x * g⁻¹ * x⁻¹, hθ.commutator_mem g x⟩ :=
  (rfl)

/-- Exchanging the two variables inverts the commutator pairing. -/
theorem commutatorPairing_apply_swap (g x : J) :
    hθ.commutatorPairing hinv x g = (hθ.commutatorPairing hinv g x)⁻¹ := by
  rw [commutatorPairing_apply, commutatorPairing_apply, ← map_inv]
  exact congrArg θ (Subtype.ext (by simp only [InvMemClass.coe_inv]; group))

/-- The commutator pairing is trivial when its second variable lies in `H`. -/
theorem commutatorPairing_apply_of_mem (g : J) {x : J} (hx : x ∈ H) :
    hθ.commutatorPairing hinv g x = 1 := by
  have e : (⟨g * x * g⁻¹ * x⁻¹, hθ.commutator_mem g x⟩ : H) =
      ⟨g * x * g⁻¹, hθ.normal.conj_mem x hx g⟩ * (⟨x, hx⟩ : H)⁻¹ :=
    Subtype.ext (by simp only [Subgroup.coe_mul, InvMemClass.coe_inv])
  rw [commutatorPairing_apply, e, map_mul, hinv g ⟨x, hx⟩, map_inv, mul_inv_cancel]

/-- **The orthogonal of a subgroup for the commutator pairing.** For a subgroup `U ≤ J`, the
elements `q ∈ J` with `θ(q u q⁻¹ u⁻¹) = 1` for every `u ∈ U`. -/
def orthogonal (U : Subgroup J) : Subgroup J :=
  ((MonoidHom.domRestrictHom U kˣ).comp (hθ.commutatorPairing hinv)).ker

/-- Membership in the orthogonal of `U`: `θ(q u q⁻¹ u⁻¹) = 1` for every `u ∈ U`. -/
@[simp]
theorem mem_orthogonal {U : Subgroup J} {q : J} :
    q ∈ hθ.orthogonal hinv U ↔ ∀ u ∈ U, θ ⟨q * u * q⁻¹ * u⁻¹, hθ.commutator_mem q u⟩ = 1 := by
  simp [orthogonal, MonoidHom.ext_iff]

/-- The orthogonal of any subgroup contains `H`. -/
theorem le_orthogonal (U : Subgroup J) : H ≤ hθ.orthogonal hinv U := fun h hh ↦
  (hθ.mem_orthogonal hinv).2 fun u _ ↦ by
    rw [← commutatorPairing_apply hθ hinv, commutatorPairing_apply_swap,
      commutatorPairing_apply_of_mem hθ hinv u hh, inv_one]

/-- The orthogonal of a subgroup is normal. -/
theorem normal_orthogonal (U : Subgroup J) : (hθ.orthogonal hinv U).Normal :=
  .of_commutator_le J <| by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    exact fun g _ x _ ↦ hθ.le_orthogonal hinv U (hθ.commutator_mem g x)

/-- **A subgroup on which `θ` is trivial modulo `H` is isotropic.** If `θ` is trivial on `U ∩ H`,
then `H ⊔ U` lies in the orthogonal of `U`. -/
theorem sup_le_orthogonal {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    H ⊔ U ≤ hθ.orthogonal hinv U :=
  sup_le (hθ.le_orthogonal hinv U) fun _ hu ↦ (hθ.mem_orthogonal hinv).2 fun _ hv ↦
    hU _ _ (U.mul_mem (U.mul_mem (U.mul_mem hu hv) (U.inv_mem hu)) (U.inv_mem hv))

/-- **The commutator pairing is perfect.** The orthogonal `Q` of a subgroup `U` of the finite
group `J` has index `[J : Q] = [U : U ∩ H]`. -/
theorem index_orthogonal [Finite J] (U : Subgroup J) :
    (hθ.orthogonal hinv U).index = H.relIndex U := by
  have := hθ.normal
  have := hθ.normal_orthogonal hinv U
  refine le_antisymm (MonoidHom.index_ker_le_index _ (H.subgroupOf U) fun g u hu ↦
    hθ.commutatorPairing_apply_of_mem hinv g (Subgroup.mem_subgroupOf.1 hu)) ?_
  -- The pairing read from `U` into the characters of `J`; by nondegeneracy its kernel lies in
  -- `U ∩ H`.
  let P : U →* J →* kˣ := (hθ.commutatorPairing hinv).flip.comp U.subtype
  have hker : P.ker ≤ H.subgroupOf U := fun u hu ↦ by
    by_contra hnot
    obtain ⟨x, hx⟩ := hθ.exists_ne_one (u : J) (Subgroup.mem_subgroupOf.not.1 hnot)
    refine hx ?_
    rw [← commutatorPairing_apply hθ hinv, commutatorPairing_apply_swap, inv_eq_one]
    exact DFunLike.congr_fun (P.mem_ker.1 hu) x
  calc H.relIndex U ≤ P.ker.index := Subgroup.index_antitone hker
    _ ≤ (hθ.orthogonal hinv U).index :=
        MonoidHom.index_ker_le_index P _ fun u q hq ↦ (hθ.mem_orthogonal hinv).1 hq u u.property

end Pairing

section Invariants

variable (hθ : θ.IsFullyRamified) (ρ : Representation k J E)
  (hρ : ∀ (h : H) (ξ : E), ρ h ξ = (θ h : k) • ξ)

include hθ hρ

/-- **The orthogonal of `U` stabilizes the `U`-invariants.** If `H` acts on `E` by `θ` and
`θ(q u q⁻¹ u⁻¹) = 1` for every `u ∈ U`, then `ρ q` preserves the `U`-invariants of `ρ`. -/
theorem apply_mem_invariants_comp_subtype {U : Subgroup J} {q : J}
    (hq : ∀ u ∈ U, θ ⟨q * u * q⁻¹ * u⁻¹, hθ.commutator_mem q u⟩ = 1) {ξ : E}
    (hξ : ξ ∈ invariants (ρ.comp U.subtype)) : ρ q ξ ∈ invariants (ρ.comp U.subtype) := by
  rw [mem_invariants] at hξ ⊢
  rintro ⟨u, hu⟩
  -- `u q = (u q u⁻¹ q⁻¹) q u`, and `θ(u q u⁻¹ q⁻¹) = θ(q u q⁻¹ u⁻¹)⁻¹ = 1`.
  have hc : (⟨u * q * u⁻¹ * q⁻¹, hθ.commutator_mem u q⟩ : H) =
      (⟨q * u * q⁻¹ * u⁻¹, hθ.commutator_mem q u⟩ : H)⁻¹ :=
    Subtype.ext (by simp only [InvMemClass.coe_inv]; group)
  have hcomm (η : E) : ρ (u * q * u⁻¹ * q⁻¹) η = η := by
    simpa [hc, hq u hu] using hρ ⟨_, hθ.commutator_mem u q⟩ η
  have hmul : u * q = u * q * u⁻¹ * q⁻¹ * q * u := by group
  have hu' : ρ u ξ = ξ := hξ ⟨u, hu⟩
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply]
  rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, map_mul]
  simp only [mul_apply_eq_comp, hu', hcomm]

/-- **Dimension of the `U`-invariants.** In characteristic zero, if `H` acts on the
finite-dimensional space `E` by a fully ramified `θ` that is trivial on `U ∩ H`, then
`[U : U ∩ H] · dim E^U = dim E`. -/
theorem relIndex_mul_finrank_invariants [Finite J] [CharZero k] [FiniteDimensional k E]
    {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    H.relIndex U * finrank k (invariants (ρ.comp U.subtype)) = finrank k E := by
  classical
  have := Fintype.ofFinite U
  have : Invertible (Nat.card U : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hchar (u : U) : Representation.character (ρ.comp U.subtype) u =
      if u ∈ H.subgroupOf U then (finrank k E : k) else 0 := by
    split_ifs with hu
    · rw [Subgroup.mem_subgroupOf] at hu
      refine (Representation.character_eq_finrank_mul_of_apply_eq_smul (ρ.comp U.subtype)
        (c := 1) fun ξ ↦ ?_).trans (mul_one _)
      simpa [hU u hu u.property] using hρ ⟨u, hu⟩ ξ
    · exact hθ.character_eq_zero_of_notMem ρ hρ (by rwa [Subgroup.mem_subgroupOf] at hu)
  -- The character sums to `|U ∩ H| · dim E` over `U`, since it is supported on `U ∩ H`.
  have hsum : ∑ u : U, Representation.character (ρ.comp U.subtype) u =
      Nat.card (H.subgroupOf U) * finrank k E := by
    rw [Finset.sum_congr rfl fun u _ ↦ hchar u, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  -- Averaging over `|U| = |U ∩ H| · [U : U ∩ H]` gives `dim E^U = dim E / [U : U ∩ H]`.
  have h := card_inv_mul_sum_char_eq_finrank (ρ.comp U.subtype)
  rw [hsum, ← (H.subgroupOf U).card_mul_index] at h
  have h0 : (Nat.card (H.subgroupOf U) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ((H.subgroupOf U).index : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  push_cast at h
  field_simp at h
  exact_mod_cast h.symm

variable (hinv : ∀ (g : J) (h : H), θ ⟨g * h * g⁻¹, hθ.normal.conj_mem h h.property g⟩ = θ h)

/-- **The `U`-invariants as a representation of the orthogonal.** If `H` acts on `E` by `θ`, the
`U`-invariants of `ρ` form a subrepresentation of the restriction of `ρ` to the orthogonal `Q` of
`U` (`MonoidHom.IsFullyRamified.apply_mem_invariants_comp_subtype`). -/
noncomputable def invariantsSubrepresentation (U : Subgroup J) :
    Subrepresentation (ρ.comp (hθ.orthogonal hinv U).subtype) where
  toSubmodule := invariants (ρ.comp U.subtype)
  apply_mem_toSubmodule q _ hξ :=
    hθ.apply_mem_invariants_comp_subtype ρ hρ ((hθ.mem_orthogonal hinv).1 q.property) hξ

/-- The underlying submodule of `MonoidHom.IsFullyRamified.invariantsSubrepresentation` is the
space of `U`-invariants. -/
@[simp]
theorem toSubmodule_invariantsSubrepresentation (U : Subgroup J) :
    (hθ.invariantsSubrepresentation ρ hρ hinv U).toSubmodule = invariants (ρ.comp U.subtype) :=
  (rfl)

/-- Membership in `MonoidHom.IsFullyRamified.invariantsSubrepresentation`: a vector lies in it
exactly when it is fixed by every element of `U`. -/
@[simp]
theorem mem_invariantsSubrepresentation {U : Subgroup J} {ξ : E} :
    ξ ∈ hθ.invariantsSubrepresentation ρ hρ hinv U ↔ ∀ u : U, ρ u ξ = ξ :=
  Iff.rfl

/-- **Dimension of the `U`-invariants and the orthogonal.** In characteristic zero, if `H` acts on
the finite-dimensional space `E` by a fully ramified, invariant `θ` that is trivial on `U ∩ H`,
then `[J : Q] · dim E^U = dim E` for the orthogonal `Q` of `U`. -/
theorem index_orthogonal_mul_finrank_invariants [Finite J] [CharZero k] [FiniteDimensional k E]
    {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    (hθ.orthogonal hinv U).index * finrank k (invariants (ρ.comp U.subtype)) = finrank k E := by
  rw [hθ.index_orthogonal hinv U, hθ.relIndex_mul_finrank_invariants ρ hρ hU]

/-- In an irreducible representation, every nonzero subrepresentation of the restriction to the
orthogonal `Q` of `U` has dimension at least `dim E^U`, since its translates span `E`. -/
private theorem finrank_invariants_le [Finite J] [CharZero k] [FiniteDimensional k E]
    [ρ.IsIrreducible] {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1)
    (S : Subrepresentation (ρ.comp (hθ.orthogonal hinv U).subtype)) (hS : S ≠ ⊥) :
    finrank k (invariants (ρ.comp U.subtype)) ≤ finrank k S.toSubmodule := by
  have hS' : S.toSubmodule ≠ ⊥ := fun h ↦
    hS (Subrepresentation.toSubmodule_injective (h.trans Subrepresentation.toSubmodule_bot.symm))
  have hle := S.finrank_le_index_mul_finrank_of_iSup_map_eq_top (IsIrreducible.iSup_map_eq_top hS')
  rw [← hθ.index_orthogonal_mul_finrank_invariants ρ hρ hinv hU] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)

private theorem invariantsSubrepresentation_ne_bot [Finite J] [CharZero k] [FiniteDimensional k E]
    [ρ.IsIrreducible] {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    hθ.invariantsSubrepresentation ρ hρ hinv U ≠ ⊥ := by
  intro h
  have hdim := hθ.relIndex_mul_finrank_invariants ρ hρ hU
  rw [← toSubmodule_invariantsSubrepresentation hθ ρ hρ hinv, h,
    Subrepresentation.toSubmodule_bot, finrank_bot, mul_zero] at hdim
  exact (inferInstance : ρ.IsIrreducible).finrank_pos.ne hdim

/-- **The `U`-invariants are irreducible under the orthogonal.** In characteristic zero, if `ρ` is
irreducible and `H` acts on it by a fully ramified, invariant `θ` that is trivial on `U ∩ H`, then
the `U`-invariants form an irreducible representation of the orthogonal `Q` of `U`. -/
theorem isIrreducible_toRepresentation_invariantsSubrepresentation [Finite J] [CharZero k]
    [ρ.IsIrreducible] {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    (hθ.invariantsSubrepresentation ρ hρ hinv U).toRepresentation.IsIrreducible := by
  have := ρ.asModuleEquiv.finiteDimensional
  refine isIrreducible_toRepresentation_of_isAtom
    ⟨hθ.invariantsSubrepresentation_ne_bot ρ hρ hinv hU, fun S hS ↦ ?_⟩
  by_contra hS0
  have hle : S.toSubmodule ≤ invariants (ρ.comp U.subtype) := fun _ hx ↦ hS.le hx
  exact hS.ne (Subrepresentation.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le hle (hθ.finrank_invariants_le ρ hρ hinv hU S hS0)))

/-- **An irreducible representation is induced from its `U`-invariants.** In characteristic zero,
if `ρ` is irreducible and `H` acts on it by a fully ramified, invariant `θ` that is trivial on
`U ∩ H`, then `ρ` is induced from the representation of the orthogonal `Q` of `U` on the
`U`-invariants. -/
theorem nonempty_equiv_ind_invariantsSubrepresentation [Finite J] [CharZero k]
    [ρ.IsIrreducible] {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    Nonempty (ρ.Equiv (ind (hθ.orthogonal hinv U).subtype
      (hθ.invariantsSubrepresentation ρ hρ hinv U).toRepresentation)) := by
  have := ρ.asModuleEquiv.finiteDimensional
  have hW := hθ.invariantsSubrepresentation_ne_bot ρ hρ hinv hU
  refine Subrepresentation.nonempty_equiv_ind_of_iSup_map_eq_top _
    (IsIrreducible.iSup_map_eq_top fun h ↦ hW (Subrepresentation.toSubmodule_injective
      (h.trans Subrepresentation.toSubmodule_bot.symm))) ?_
  rw [toSubmodule_invariantsSubrepresentation,
    hθ.index_orthogonal_mul_finrank_invariants ρ hρ hinv hU]

/-- **The dimension count of the `U`-invariants.** Over an algebraically closed field of
characteristic zero, if `ρ` is irreducible and `H` acts on it by a fully ramified, invariant `θ`
that is trivial on `U ∩ H`, then `(dim E^U)² · |H U| = |Q|` for the orthogonal `Q` of `U`. -/
theorem finrank_invariants_sq_mul_card_sup [Finite J] [IsAlgClosed k] [CharZero k]
    [ρ.IsIrreducible] {U : Subgroup J} (hU : ∀ (u : J) (hu : u ∈ H), u ∈ U → θ ⟨u, hu⟩ = 1) :
    finrank k (invariants (ρ.comp U.subtype)) ^ 2 * Nat.card ↥(H ⊔ U) =
      Nat.card (hθ.orthogonal hinv U) := by
  have := ρ.asModuleEquiv.finiteDimensional
  have := hθ.normal
  have hdim := hθ.relIndex_mul_finrank_invariants ρ hρ hU
  have hsq := hθ.finrank_sq_eq_index ρ hρ
  -- `|H ⊔ U| = |H| · [U : U ∩ H]`, as `H` is normal.
  have hsup := Subgroup.relIndex_mul_card (H := H) (K := H ⊔ U)
  rw [Subgroup.relIndex_sup_left, inf_sup_self] at hsup
  have hj : 0 < H.relIndex U :=
    Nat.pos_of_mul_pos_right (hdim ▸ (inferInstance : ρ.IsIrreducible).finrank_pos)
  refine Nat.eq_of_mul_eq_mul_right hj ?_
  rw [← hsup]
  calc finrank k (invariants (ρ.comp U.subtype)) ^ 2 * (H.relIndex U * Nat.card H) *
        H.relIndex U
      _ = Nat.card H * (H.relIndex U * finrank k (invariants (ρ.comp U.subtype))) ^ 2 := by ring
      _ = Nat.card H * H.index := by rw [hdim, hsq]
      _ = Nat.card (hθ.orthogonal hinv U) * H.relIndex U := by
        rw [H.card_mul_index, ← (hθ.orthogonal hinv U).card_mul_index,
          hθ.index_orthogonal hinv U]

end Invariants

end MonoidHom.IsFullyRamified
