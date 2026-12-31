/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.ScalarAction
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The central character of a representation with scalar endomorphisms

Let `ρ` be a representation of a group `G` over a commutative semiring `k` whose only intertwining
endomorphisms are the scalars, each scalar occurring once: the map `k → End_G(ρ)` is bijective. This
is the conclusion of Schur's lemma. A central element `z` of `G` acts by an intertwining
endomorphism, hence by a scalar `ω z`, and `ω` is a character of the centre of `G`, the
*central character* `Representation.centralCharacterOfBijectiveAlgebraMap` of `ρ`. It is a
character of the centre of `G`, not of the centre of the group algebra as
`TauCeti.Representation.centralCharacter` is.

The hypothesis holds for a finite-dimensional irreducible representation over an algebraically
closed field, and for the irreducible smooth representations of a `p`-adic group over `ℂ`, whatever
their dimension (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`).
The latter case is in `TauCeti.RepresentationTheory.Smooth.CentralCharacter`.

## Main definitions

* `Representation.centralCharacterOfBijectiveAlgebraMap ρ h`: the central character of `ρ`.

## Main results

* `Representation.apply_eq_centralCharacterOfBijectiveAlgebraMap_smul`: a central element `z` acts
  as multiplication by `ω z`, and `Representation.eq_centralCharacterOfBijectiveAlgebraMap_iff`:
  this determines `ω`.
* `Representation.val_centralCharacterOfBijectiveAlgebraMap_eq_of_apply_eq_smul_of_ne_zero`: over
  a field, `ω z` is the scalar by which `z` acts on any single nonzero vector.
* `Representation.ker_centralCharacterOfBijectiveAlgebraMap_eq_subgroupOf_stabilizer`: over a
  field, the kernel of the central character is cut out by the stabilizer of any nonzero vector.
* `Representation.Equiv.centralCharacterOfBijectiveAlgebraMap_eq`: equivalent representations have
  the same central character.
  `Representation.IntertwiningMap.centralCharacterOfBijectiveAlgebraMap_eq_of_ne_zero`: over a
  field, so do two representations with a nonzero intertwining map between them.
* `Representation.centralCharacterOfBijectiveAlgebraMap_charTwist`: the central character of the
  twist `χ ⊗ ρ` is the product of the restriction of `χ` to the centre and the central character
  of `ρ`.
* `Representation.centralCharacterOfBijectiveAlgebraMap_ofLinearCharacter`: the central character
  of the line of a character `χ` is the restriction of `χ` to the centre.
* `IsIrreducible.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_bijective`: an
  irreducible representation of a commutative group with scalar endomorphisms is a line.
* `Representation.IsIrreducible.exists_pow_eq_one_forall_character_mul_eq`: over an algebraically
  closed field, multiplying the argument of an irreducible character by a central element of order
  `n` multiplies the value by an `n`-th root of unity.
-/

public section

namespace Representation

open Module

variable {k G V W : Type*} [Group G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

/-- **The central character** of a representation `ρ` of `G` whose intertwining endomorphisms are
the scalars: the character `ω` of the centre of `G` with `ρ z v = ω z • v`
(`Representation.apply_eq_centralCharacterOfBijectiveAlgebraMap_smul`). -/
noncomputable def centralCharacterOfBijectiveAlgebraMap
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    Subgroup.center G →* kˣ :=
  MonoidHom.toHomUnits
    { toFun z := (RingEquiv.ofBijective _ h).symm (IntertwiningMap.centralMul ρ z
        (Submonoid.mem_center_iff.2 (Subgroup.mem_center_iff.1 z.property)))
      map_one' := by
        rw [RingEquiv.symm_apply_eq, map_one]
        ext v
        simp
      map_mul' z w := by
        rw [RingEquiv.symm_apply_eq, map_mul, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        ext v
        simp }

variable {ρ σ} (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
  (h' : Function.Bijective (algebraMap k (IntertwiningMap σ σ)))

/-- A central element acts as the scalar its central character takes. -/
theorem algebraMap_centralCharacterOfBijectiveAlgebraMap (z : Subgroup.center G) :
    algebraMap k (IntertwiningMap ρ ρ) (ρ.centralCharacterOfBijectiveAlgebraMap h z) =
      IntertwiningMap.centralMul ρ z
        (Submonoid.mem_center_iff.2 (Subgroup.mem_center_iff.1 z.property)) :=
  (RingEquiv.ofBijective _ h).apply_symm_apply _

/-- **The centre acts through the central character.** -/
theorem apply_eq_centralCharacterOfBijectiveAlgebraMap_smul (z : Subgroup.center G) (v : V) :
    ρ z v = ρ.centralCharacterOfBijectiveAlgebraMap h z • v := by
  have := DFunLike.congr_fun (algebraMap_centralCharacterOfBijectiveAlgebraMap h z) v
  simpa [IntertwiningMap.algebraMap_apply, Units.smul_def] using this.symm

/-- The restriction of `ρ` to the centre is the action through the central character. -/
theorem comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul (z : Subgroup.center G)
    (v : V) : ρ.comp (Subgroup.center G).subtype z v =
      ρ.centralCharacterOfBijectiveAlgebraMap h z • v := by
  simpa using apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h z v

/-- The central character at `z` is any scalar by which `z` acts. -/
theorem val_centralCharacterOfBijectiveAlgebraMap_eq_of_apply_eq_smul {z : Subgroup.center G}
    {c : k} (hc : ∀ v, ρ z v = c • v) : (ρ.centralCharacterOfBijectiveAlgebraMap h z : k) = c := by
  refine h.injective ?_
  ext v
  have := apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h z v
  rw [hc] at this
  simpa [IntertwiningMap.algebraMap_apply, Units.smul_def] using this.symm

/-- **Uniqueness of the central character**: it is the only character through which the centre
acts. -/
theorem eq_centralCharacterOfBijectiveAlgebraMap_iff {ω : Subgroup.center G →* kˣ} :
    ω = ρ.centralCharacterOfBijectiveAlgebraMap h ↔
      ∀ (z : Subgroup.center G) (v : V), ρ z v = ω z • v := by
  refine ⟨fun hω z v ↦ hω ▸ apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h z v,
    fun hω ↦ MonoidHom.ext fun z ↦ Units.ext ?_⟩
  exact (val_centralCharacterOfBijectiveAlgebraMap_eq_of_apply_eq_smul h (hω z)).symm

/-- The kernel of the central character consists of the central elements which act trivially. -/
theorem mem_ker_centralCharacterOfBijectiveAlgebraMap_iff {z : Subgroup.center G} :
    z ∈ (ρ.centralCharacterOfBijectiveAlgebraMap h).ker ↔ ρ z = 1 := by
  have : FaithfulSMul k V := ⟨fun hcd ↦ h.injective <| IntertwiningMap.ext <| LinearMap.ext
    fun v ↦ by simpa [IntertwiningMap.algebraMap_apply] using hcd v⟩
  simpa using mem_ker_iff_of_forall_apply_eq_smul
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h)

/-- **Equivalent representations have the same central character.** -/
theorem Equiv.centralCharacterOfBijectiveAlgebraMap_eq (e : ρ.Equiv σ) :
    ρ.centralCharacterOfBijectiveAlgebraMap h = σ.centralCharacterOfBijectiveAlgebraMap h' := by
  refine (eq_centralCharacterOfBijectiveAlgebraMap_iff h').2 fun z w ↦ ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  refine (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap z v).symm.trans ?_
  rw [apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h]
  simp [Units.smul_def]

omit h in
/-- **The central character of a twist**: `ω_{χ ⊗ ρ} = χ|_Z · ω_ρ`. -/
@[simp]
theorem centralCharacterOfBijectiveAlgebraMap_charTwist (χ : G →* kˣ)
    (h : Function.Bijective (algebraMap k (IntertwiningMap (charTwist χ ρ) (charTwist χ ρ)))) :
    (charTwist χ ρ).centralCharacterOfBijectiveAlgebraMap h =
      χ.comp (Subgroup.center G).subtype * ρ.centralCharacterOfBijectiveAlgebraMap
        ((algebraMap_intertwiningMap_charTwist_bijective_iff χ).1 h) := by
  refine ((eq_centralCharacterOfBijectiveAlgebraMap_iff h).2 fun z v ↦ ?_).symm
  rw [charTwist_apply_apply, apply_eq_centralCharacterOfBijectiveAlgebraMap_smul
    ((algebraMap_intertwiningMap_charTwist_bijective_iff χ).1 h)]
  simp [mul_smul, Units.smul_def]

/-- **The central character of a line**: for a character `χ` of `G` it is the restriction of `χ` to
the centre. -/
@[simp]
theorem centralCharacterOfBijectiveAlgebraMap_ofLinearCharacter (χ : G →* kˣ)
    (h : Function.Bijective
      (algebraMap k (IntertwiningMap (ofLinearCharacter χ) (ofLinearCharacter χ)))) :
    (ofLinearCharacter χ).centralCharacterOfBijectiveAlgebraMap h =
      χ.comp (Subgroup.center G).subtype :=
  ((eq_centralCharacterOfBijectiveAlgebraMap_iff h).2 fun z v ↦ by simp [Units.smul_def]).symm

end CommSemiring

section Field

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- Over a field, the central character at `z` is the scalar by which `z` acts on any single
nonzero vector. -/
theorem val_centralCharacterOfBijectiveAlgebraMap_eq_of_apply_eq_smul_of_ne_zero
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) {z : Subgroup.center G} {c : k}
    {v : V} (hv : v ≠ 0) (hc : ρ z v = c • v) :
    (ρ.centralCharacterOfBijectiveAlgebraMap h z : k) = c :=
  val_eq_of_forall_apply_eq_smul
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h) hv (by simpa using hc)

/-- The kernel of the central character is the intersection of the centre with the stabilizer of
any nonzero vector. -/
theorem ker_centralCharacterOfBijectiveAlgebraMap_eq_subgroupOf_stabilizer
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) {v : V} (hv : v ≠ 0) :
    (ρ.centralCharacterOfBijectiveAlgebraMap h).ker =
      (ρ.stabilizer v).subgroupOf (Subgroup.center G) := by
  rw [ker_eq_stabilizer_of_forall_apply_eq_smul
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h) hv, stabilizer_comp,
    Subgroup.comap_subtype]

/-- **Two representations with a nonzero intertwining map between them have the same central
character.** -/
theorem IntertwiningMap.centralCharacterOfBijectiveAlgebraMap_eq_of_ne_zero
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (h' : Function.Bijective (algebraMap k (IntertwiningMap σ σ))) (f : IntertwiningMap ρ σ)
    (hf : f ≠ 0) :
    ρ.centralCharacterOfBijectiveAlgebraMap h = σ.centralCharacterOfBijectiveAlgebraMap h' := by
  refine (f.res (Subgroup.center G).subtype).eq_of_forall_apply_eq_smul
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h)
    (comp_subtype_apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h') fun h0 ↦ hf ?_
  exact IntertwiningMap.ext (LinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun h0 v)

/-- **Irreducible representations of commutative groups are lines**, if their endomorphisms are the
scalars. -/
theorem IsIrreducible.finrank_eq_one_of_isMulCommutative_of_algebraMap_intertwiningMap_bijective
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) [IsMulCommutative G]
    [hρ : ρ.IsIrreducible] : finrank k V = 1 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hρ.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  have hg : g ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun x ↦ mul_comm' x g
  exact ⟨ρ.centralCharacterOfBijectiveAlgebraMap h ⟨g, hg⟩,
    apply_eq_centralCharacterOfBijectiveAlgebraMap_smul h ⟨g, hg⟩ v⟩

/-- **Irreducible characters at the multiples of a central element.** Over an algebraically closed
field, a central element `z` acts on a finite-dimensional irreducible representation by a scalar
`c`, so the character `χ` satisfies `χ (z * g) = c * χ g` for every `g`. The scalar is a root of
unity whose order divides that of `z`; if `z` has infinite order, `orderOf z = 0` and the first
condition is empty. -/
theorem IsIrreducible.exists_pow_eq_one_forall_character_mul_eq [IsAlgClosed k]
    [FiniteDimensional k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible) {z : G}
    (hz : z ∈ Subgroup.center G) :
    ∃ c : k, c ^ orderOf z = 1 ∧ ∀ g, ρ.character (z * g) = c * ρ.character g := by
  obtain ⟨c, hc⟩ := hρ.exists_forall_apply_eq_smul_of_mem_center
    (Submonoid.mem_center_iff.2 (Subgroup.mem_center_iff.1 hz))
  have hzc : ρ z = c • 1 := LinearMap.ext hc
  refine ⟨c, ?_, fun g ↦ ?_⟩
  · have := hρ.nontrivial
    refine smul_left_injective k (one_ne_zero (α := Module.End k V)) ?_
    dsimp only
    rw [one_smul, ← one_pow (M := Module.End k V) (orderOf z), ← smul_pow, ← hzc, ← map_pow,
      pow_orderOf_eq_one, map_one, one_pow]
  · rw [character, map_mul, hzc, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, character]

end Field

end Representation
