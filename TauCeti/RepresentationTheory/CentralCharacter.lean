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

The first results hold for any action of a group or monoid through a character `ω`, that is with
`ρ g v = ω g • v`, wherever `ω` comes from.

## Main definitions

* `Representation.centralCharacterOfBijectiveAlgebraMap ρ h`: the central character of `ρ`.

## Main results

* `Representation.val_eq_of_forall_apply_eq_smul`,
  `Representation.ker_eq_stabilizer_of_forall_apply_eq_smul`,
  `Representation.mem_ker_iff_of_forall_apply_eq_smul` and
  `Representation.IntertwiningMap.eq_of_forall_apply_eq_smul`: the values and the kernel of a
  character through which a group or monoid acts, and its invariance under nonzero intertwining
  maps.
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
-/

public section

namespace Representation

open Module

variable {k G V W : Type*}

section ActsThroughCharacter

/-- If a group acts on a faithful module through a character `ω`, the kernel of `ω` consists of the
elements that act trivially. -/
theorem mem_ker_iff_of_forall_apply_eq_smul [Group G] [CommSemiring k] [AddCommMonoid V]
    [Module k V] [FaithfulSMul k V] {ρ : Representation k G V} {ω : G →* kˣ}
    (hω : ∀ g v, ρ g v = ω g • v) {g : G} : g ∈ ω.ker ↔ ρ g = 1 := by
  refine ⟨fun hg ↦ LinearMap.ext fun v ↦ by simp [hω, MonoidHom.mem_ker.1 hg], fun hg ↦
    Units.ext (FaithfulSMul.eq_of_smul_eq_smul fun v : V ↦ ?_)⟩
  simpa [hg, Units.smul_def] using (hω g v).symm

variable [CommRing k] [IsCancelMulZero k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

section Monoid

variable [Monoid G] {ρ : Representation k G V} {σ : Representation k G W} {ω ω' : G →* kˣ}

/-- If a monoid acts on a torsion-free module through a character `ω`, then `ω g` is the scalar by
which `g` acts on any single nonzero vector. -/
theorem val_eq_of_forall_apply_eq_smul [IsTorsionFree k V] (hω : ∀ g v, ρ g v = ω g • v) {g : G}
    {c : k} {v : V} (hv : v ≠ 0) (hc : ρ g v = c • v) : (ω g : k) = c :=
  smul_left_injective k hv <| by simpa [Units.smul_def] using (hω g v).symm.trans hc

/-- If a monoid acts on two modules through characters, the target being torsion-free, and there is
a nonzero intertwining map between them, then the characters agree. -/
theorem IntertwiningMap.eq_of_forall_apply_eq_smul [IsTorsionFree k W]
    (hω : ∀ g v, ρ g v = ω g • v) (hω' : ∀ g w, σ g w = ω' g • w) (f : IntertwiningMap ρ σ)
    (hf : f ≠ 0) : ω = ω' := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
  refine MonoidHom.ext fun g ↦ Units.ext (val_eq_of_forall_apply_eq_smul hω' hv ?_).symm
  rw [← isIntertwining, hω, Units.smul_def, map_smul]

end Monoid

/-- If a group acts on a torsion-free module through a character `ω`, the kernel of `ω` is the
stabilizer of any nonzero vector. -/
theorem ker_eq_stabilizer_of_forall_apply_eq_smul [Group G] [IsTorsionFree k V]
    {ρ : Representation k G V} {ω : G →* kˣ} (hω : ∀ g v, ρ g v = ω g • v) {v : V} (hv : v ≠ 0) :
    ω.ker = ρ.stabilizer v := by
  ext g
  rw [MonoidHom.mem_ker, mem_stabilizer]
  exact ⟨fun hg ↦ by simp [hω, hg], fun hg ↦
    Units.ext (val_eq_of_forall_apply_eq_smul hω hv (by simpa using hg))⟩

end ActsThroughCharacter

variable [Group G]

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

end Field

end Representation
