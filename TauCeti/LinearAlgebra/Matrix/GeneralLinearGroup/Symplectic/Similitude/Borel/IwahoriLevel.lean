/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Torus
-- Non-public, used only in the proofs: `ZMod.card_units`, the evaluation of the first isomorphism
-- theorem on a class, and the local ring homomorphism `PadicInt.toZMod`.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The Iwahori level subgroups `Iw(f) ⊇ Iw⁺(f)` of the symplectic similitude group

Let `B ⊆ GSp(l ⊕ l)` be the Borel subgroup (`TauCeti.GSp.borel`), the similitudes that are upper
triangular for the flag order `e_1, …, e_g, f_g, …, f_1` of the standard symplectic basis, and
`T` its diagonal torus (`TauCeti.GSp.torus`). For a ring morphism `f : R →+* S` the **Iwahori level
subgroups** are

* `Iw(f) = {γ : f(γ) ∈ B(S)}` (`TauCeti.GSp.iwahoriLevel`), the preimage of the Borel subgroup
  under reduction: the similitudes whose entries below the diagonal in flag order lie in `ker f`;
* `Iw⁺(f) = {γ ∈ Iw(f) : f(γ_{jj}) = 1 for all j}` (`TauCeti.GSp.iwahoriLevelPlus`), the kernel
  of the diagonal of the reduction (`TauCeti.GSp.iwahoriLevel.character`), the elements whose
  reduction is unipotent upper triangular.

For `R = ℤ_x`, `f` the reduction modulo the prime `x` and `l = Fin 2`, `Iw(f)` is the Iwahori
subgroup of `GSp₄(ℤ_x)` and `Iw⁺(f)` its pro-`x` Iwahori subgroup. When `f` is surjective and
reflects units, every element of `T(S)` is the diagonal of the reduction of a diagonal similitude
over `R`, so

```text
Iw(f) / Iw⁺(f) ≃* T(S)        (TauCeti.GSp.iwahoriLevel.quotientIwahoriLevelPlusEquivTorus),
```

and for the reduction modulo `x` the index is `(x - 1) ^ (g + 1)`
(`TauCeti.GSp.relIndex_iwahoriLevelPlus_toZMod`), the order of the torus `T(𝔽_x)`. The diamond
operators at an auxiliary prime of Iwahori and pro-`x` Iwahori level act through this quotient.

The Iwahori level lies in the Klingen level of the first basis vector, and the same holds for the
pro-`x` subgroups; both contain the principal congruence subgroup `Γ(f)`.

## Main definitions

* `TauCeti.GSp.iwahoriLevel`, `TauCeti.GSp.iwahoriLevelPlus`: the level subgroups `Iw(f)` and
  `Iw⁺(f)`.
* `TauCeti.GSp.iwahoriLevel.character`: the diagonal of the reduction, `Iw(f) →* T(S)`.
* `TauCeti.GSp.iwahoriLevel.quotientIwahoriLevelPlusEquivTorus`: `Iw(f) / Iw⁺(f) ≃* T(S)`.

## Main results

* `TauCeti.GSp.mem_iwahoriLevel_iff`, `TauCeti.GSp.mem_iwahoriLevelPlus_iff`: the congruence
  conditions.
* `TauCeti.GSp.iwahoriLevel.ker_character`: the kernel of the diagonal of the reduction on `Iw(f)`
  is `Iw⁺(f)`, which is therefore normal in `Iw(f)`.
* `TauCeti.GSp.iwahoriLevel.character_surjective`: the diagonal of the reduction is surjective when
  `f` is surjective and reflects units.
* `TauCeti.GSp.relIndex_iwahoriLevelPlus`: `[Iw(f) : Iw⁺(f)] = |T(S)|`; for the reduction of `ℤ_p`
  modulo `p`, `TauCeti.GSp.relIndex_iwahoriLevelPlus_toZMod` computes it as `(p - 1) ^ (g + 1)`.
* `TauCeti.GSp.iwahoriLevel_le_klingenLevel`, `TauCeti.GSp.iwahoriLevelPlus_le_klingenLevelPlus`:
  `Iw(f) ⊆ Π(f)` and `Iw⁺(f) ⊆ Π⁺(f)` at the first basis vector.
* `TauCeti.GSp.Gamma_le_iwahoriLevelPlus` and `TauCeti.GSp.iwahoriLevelPlus_le_iwahoriLevel`:
  `Γ(f) ⊆ Iw⁺(f) ⊆ Iw(f)`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §5.1: Iwahori level at the
  primes of type `U₃`.
* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*
  (2025); arXiv:2502.20645v1, Definitions 7.4.2–7.4.3: Iwahori and pro-`p` Iwahori level at
  Taylor–Wiles primes, with diamond operators through the torus.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [Fintype l] [LinearOrder l]

section Level

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

variable (l) in
/-- The **Iwahori level subgroup** `Iw(f)`: the similitudes whose reduction along `f` lies in the
Borel subgroup. For the reduction `ℤ_x → ℤ/xℤ` and `l = Fin 2` this is the Iwahori subgroup of
`GSp₄(ℤ_x)`. -/
def iwahoriLevel (f : R →+* S) : Subgroup (GSp l R) :=
  (borel l S).comap (map l f)

/-- `γ ∈ Iw(f)` exactly when its reduction along `f` lies in the Borel subgroup. -/
theorem mem_iwahoriLevel_iff_map_mem {f : R →+* S} {M : GSp l R} :
    M ∈ iwahoriLevel l f ↔ map l f M ∈ borel l S := by
  rw [iwahoriLevel, Subgroup.mem_comap]

/-- **Membership in `Iw(f)`**: the entries below the diagonal in flag order reduce to `0`. -/
@[simp]
theorem mem_iwahoriLevel_iff {f : R →+* S} {M : GSp l R} :
    M ∈ iwahoriLevel l f ↔
      ∀ a b, flagRank l b < flagRank l a →
        f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) a b) = 0 := by
  rw [mem_iwahoriLevel_iff_map_mem, mem_borel_iff_blockTriangular]
  simp [BlockTriangular]

namespace iwahoriLevel

variable (l) in
/-- The **diagonal of the reduction** on `Iw(f)`: `γ ↦ (f(γ_{jj}))_j`, a homomorphism to the
torus `T(S)`. Its kernel is `Iw⁺(f)` (`TauCeti.GSp.iwahoriLevel.ker_character`). -/
noncomputable def character (f : R →+* S) : iwahoriLevel l f →* torus l Sˣ :=
  ((borelDiag l S).comp (((map l f).comp (iwahoriLevel l f).subtype).codRestrict (borel l S)
    fun M ↦ mem_iwahoriLevel_iff_map_mem.1 M.property)).codRestrict (torus l Sˣ)
      fun _ ↦ borelDiag_mem_torus _

/-- The diagonal of the reduction of `γ` has entries `f(γ_{jj})`. -/
@[simp]
theorem coe_character_apply (f : R →+* S) (M : iwahoriLevel l f) (j : l ⊕ l) :
    ((character l f M : l ⊕ l → Sˣ) j : S) =
      f ((((M : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j j) := by
  simp [character, MonoidHom.codRestrict_apply]

end iwahoriLevel

variable (l) in
/-- The **pro-unipotent Iwahori level subgroup** `Iw⁺(f)`: the elements of `Iw(f)` whose reduction
has all diagonal entries `1`, defined as the kernel of the diagonal of the reduction
(`TauCeti.GSp.mem_iwahoriLevelPlus_iff`). For the reduction `ℤ_x → ℤ/xℤ` and `l = Fin 2` this is
the pro-`x` Iwahori subgroup of `GSp₄(ℤ_x)`. -/
noncomputable def iwahoriLevelPlus (f : R →+* S) : Subgroup (GSp l R) :=
  (iwahoriLevel.character l f).ker.map (iwahoriLevel l f).subtype

/-- `Iw⁺(f) ⊆ Iw(f)`. -/
theorem iwahoriLevelPlus_le_iwahoriLevel (f : R →+* S) :
    iwahoriLevelPlus l f ≤ iwahoriLevel l f := by
  rintro _ ⟨M, -, rfl⟩
  exact M.property

/-- **Membership in `Iw⁺(f)`**: the entries below the diagonal in flag order reduce to `0` and the
diagonal entries reduce to `1`. -/
@[simp]
theorem mem_iwahoriLevelPlus_iff {f : R →+* S} {M : GSp l R} :
    M ∈ iwahoriLevelPlus l f ↔
      (∀ a b, flagRank l b < flagRank l a →
          f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) a b) = 0) ∧
        ∀ j, f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j j) = 1 := by
  have hker (M : iwahoriLevel l f) : M ∈ (iwahoriLevel.character l f).ker ↔
      ∀ j, f ((((M : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j j) = 1 := by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [Units.ext_iff, iwahoriLevel.coe_character_apply, OneMemClass.coe_one, Pi.one_apply,
      Units.val_one]
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨mem_iwahoriLevel_iff.1 M.property, (hker M).1 hM⟩
  · rintro ⟨hM, h1⟩
    exact ⟨⟨M, mem_iwahoriLevel_iff.2 hM⟩, (hker _).2 h1, rfl⟩

namespace iwahoriLevel

/-- **The kernel of the diagonal of the reduction on `Iw(f)` is `Iw⁺(f)`.** -/
theorem ker_character (f : R →+* S) :
    (character l f).ker = (iwahoriLevelPlus l f).subgroupOf (iwahoriLevel l f) :=
  (Subgroup.comap_map_eq_self_of_injective (iwahoriLevel l f).subtype_injective _).symm

/-- **`Iw⁺(f)` is normal in `Iw(f)`.** -/
instance normal_iwahoriLevelPlus (f : R →+* S) :
    ((iwahoriLevelPlus l f).subgroupOf (iwahoriLevel l f)).Normal := by
  rw [← ker_character]
  exact MonoidHom.normal_ker _

/-- When `f` is surjective and reflects units, the diagonal of the reduction is surjective on
`Iw(f)`: an element of `T(S)` lifts to an element `s` of `T(R)`, and it is the diagonal of the
reduction of the diagonal similitude `diag(s)`. -/
theorem character_surjective {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (character l f) := by
  rintro ⟨t, ht⟩
  rw [← map_compLeft_torus (IsLocalRing.surjective_units_map_of_local_ringHom f hf inferInstance)]
    at ht
  obtain ⟨s, hs, rfl⟩ := ht
  refine ⟨⟨ofTorus l R ⟨s, hs⟩, mem_iwahoriLevel_iff_map_mem.2 (map_mem_borel f (Subtype.prop _))⟩,
    Subtype.ext (funext fun j ↦ Units.ext ?_)⟩
  simp

variable (l) in
/-- **`Iw(f) / Iw⁺(f) ≃* T(S)`** through the diagonal of the reduction, when `f` is surjective and
reflects units. For the reduction modulo a prime `x` this is the quotient of the Iwahori subgroup
by the pro-`x` Iwahori subgroup, the torus `T(𝔽_x)`. -/
noncomputable def quotientIwahoriLevelPlusEquivTorus {f : R →+* S} [IsLocalHom f]
    (hf : Function.Surjective f) :
    iwahoriLevel l f ⧸ (iwahoriLevelPlus l f).subgroupOf (iwahoriLevel l f) ≃* torus l Sˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_character f).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (character_surjective hf))

/-- The isomorphism `Iw(f) / Iw⁺(f) ≃* T(S)` sends the class of `γ` to the diagonal of its
reduction. -/
@[simp]
theorem quotientIwahoriLevelPlusEquivTorus_mk {f : R →+* S} [IsLocalHom f]
    (hf : Function.Surjective f) (M : iwahoriLevel l f) :
    quotientIwahoriLevelPlusEquivTorus l hf (QuotientGroup.mk M) = character l f M := by
  rw [quotientIwahoriLevelPlusEquivTorus, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

end iwahoriLevel

/-- **The index of `Iw⁺(f)` in `Iw(f)`** is the order of the torus `T(S)`, when `f` is surjective
and reflects units (both sides being `0` when infinite). -/
theorem relIndex_iwahoriLevelPlus {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    (iwahoriLevelPlus l f).relIndex (iwahoriLevel l f) = Nat.card (torus l Sˣ) := by
  rw [Subgroup.relIndex, ← iwahoriLevel.ker_character, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (iwahoriLevel.character_surjective hf), Subgroup.card_top]

/-- `Γ(f) ⊆ Iw⁺(f)`: an element whose reduction is `1` has unipotent upper triangular reduction. -/
theorem Gamma_le_iwahoriLevelPlus (f : R →+* S) : Gamma l f ≤ iwahoriLevelPlus l f := by
  intro M hM
  rw [mem_Gamma_iff, ← Matrix.ext_iff] at hM
  refine mem_iwahoriLevelPlus_iff.2 ⟨fun a b hab ↦ ?_, fun j ↦ by simpa using hM j j⟩
  have hab' : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hab
  simpa [Matrix.one_apply_ne hab'] using hM a b

/-- `Γ(f) ⊆ Iw(f)`. -/
theorem Gamma_le_iwahoriLevel (f : R →+* S) : Gamma l f ≤ iwahoriLevel l f :=
  (Gamma_le_iwahoriLevelPlus f).trans (iwahoriLevelPlus_le_iwahoriLevel f)

end Level

/-! ### Comparison with the Klingen level -/

section Klingen

variable {R : Type u} [CommRing R] {K : Type v} [Field K]

/-- **`Iw(f) ⊆ Π(f)`** at the least index `i`: the Borel subgroup stabilises the line of `e_i`. -/
theorem iwahoriLevel_le_klingenLevel (f : R →+* K) {i : l} (hi : IsBot i) :
    iwahoriLevel l f ≤ klingenLevel l f i := fun _ hM ↦
  mem_klingenLevel_iff_map_mem.2 (borel_le_klingenParabolic hi (mem_iwahoriLevel_iff_map_mem.1 hM))

/-- **`Iw⁺(f) ⊆ Π⁺(f)`** at the least index `i`: a unipotent upper triangular reduction fixes
`e_i`. -/
theorem iwahoriLevelPlus_le_klingenLevelPlus (f : R →+* K) {i : l} (hi : IsBot i) :
    iwahoriLevelPlus l f ≤ klingenLevelPlus l f i := by
  intro M hM
  refine mem_klingenLevelPlus_iff.2 ⟨fun k hk ↦ ?_, (mem_iwahoriLevelPlus_iff.1 hM).2 _⟩
  exact mem_klingenLevel_iff.1
    (iwahoriLevel_le_klingenLevel f hi (iwahoriLevelPlus_le_iwahoriLevel f hM)) k hk

end Klingen

/-! ### The `p`-adic Iwahori levels -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- **`[Iw(p) : Iw⁺(p)] = (p - 1) ^ (g + 1)`**, `g` the number of elements of `l`: the quotient of
the Iwahori subgroup of `GSp(l ⊕ l, ℤ_p)` by its pro-`p` Iwahori subgroup is the torus `T(𝔽_p)`,
of order `(p - 1) ^ (g + 1)`. -/
theorem relIndex_iwahoriLevelPlus_toZMod [Nonempty l] :
    (iwahoriLevelPlus l (PadicInt.toZMod (p := p))).relIndex
        (iwahoriLevel l (PadicInt.toZMod (p := p))) =
      (p - 1) ^ (Fintype.card l + 1) := by
  rw [relIndex_iwahoriLevelPlus (ZMod.ringHom_surjective _), natCard_torus,
    Nat.card_eq_fintype_card, ZMod.card_units]

end Padic

end GSp

end TauCeti
