/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Irreducible

/-!
# The central character of a representation with scalar endomorphisms

Let `ρ` be a representation of a group `G` over a commutative semiring `k` whose only intertwining
endomorphisms are the scalars, each scalar occurring once: the map `k → End_G(ρ)` is bijective. This
is the conclusion of Schur's lemma. A central element `z` of `G` acts by an intertwining
endomorphism, hence by a scalar `ω z`, and `ω` is a character of the centre of `G`, the
*central character* `Representation.centralCharacter` of `ρ`.

The hypothesis holds for a finite-dimensional irreducible representation over an algebraically
closed field, and for the irreducible smooth representations of a `p`-adic group over `ℂ`, whatever
their dimension (`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth`).
The latter case is in `TauCeti.RepresentationTheory.Smooth.CentralCharacter`.

## Main definitions

* `Representation.centralCharacter ρ h`: the central character of `ρ`.

## Main results

* `Representation.apply_eq_centralCharacter_smul`: a central element `z` acts as multiplication by
  `ω z`, and `Representation.eq_centralCharacter_iff`: this determines `ω`.
* `Representation.Equiv.centralCharacter_eq`: equivalent representations have the same central
  character. `Representation.IntertwiningMap.centralCharacter_eq_of_ne_zero`: over a field, so do
  two representations with a nonzero intertwining map between them.
* `Representation.centralCharacter_charTwist`: the central character of the twist `χ ⊗ ρ` is the
  product of the restriction of `χ` to the centre and the central character of `ρ`.
* `Representation.centralCharacter_ofLinearCharacter`: the central character of the line of a
  character `χ` is the restriction of `χ` to the centre.
* `Representation.IsIrreducible.finrank_eq_one_of_algebraMap_intertwiningMap_bijective`: an
  irreducible representation of a commutative group with scalar endomorphisms is a line.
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
(`Representation.apply_eq_centralCharacter_smul`). -/
noncomputable def centralCharacter (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) :
    Subgroup.center G →* kˣ :=
  MonoidHom.toHomUnits
    { toFun z := (RingEquiv.ofBijective _ h).symm (IntertwiningMap.centralMul ρ z z.property)
      map_one' := by
        rw [RingEquiv.symm_apply_eq, map_one]
        exact IntertwiningMap.ext (map_one ρ)
      map_mul' z w := by
        rw [RingEquiv.symm_apply_eq, map_mul, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply]
        exact IntertwiningMap.ext (map_mul ρ (z : G) w) }

variable {ρ σ} (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
  (h' : Function.Bijective (algebraMap k (IntertwiningMap σ σ)))

/-- **The centre acts through the central character.** -/
theorem apply_eq_centralCharacter_smul (z : Subgroup.center G) (v : V) :
    ρ z v = ρ.centralCharacter h z • v :=
  (DFunLike.congr_fun ((RingEquiv.ofBijective _ h).apply_symm_apply
    (IntertwiningMap.centralMul ρ z z.property)) v).symm

/-- **Uniqueness of the central character**: it is the only character through which the centre
acts. -/
theorem eq_centralCharacter_iff {ω : Subgroup.center G →* kˣ} :
    ω = ρ.centralCharacter h ↔ ∀ (z : Subgroup.center G) (v : V), ρ z v = ω z • v := by
  refine ⟨fun hω z v ↦ hω ▸ apply_eq_centralCharacter_smul h z v, fun hω ↦ ?_⟩
  refine MonoidHom.ext fun z ↦ Units.ext (h.injective (IntertwiningMap.ext (LinearMap.ext ?_)))
  exact fun v ↦ (hω z v).symm.trans (apply_eq_centralCharacter_smul h z v)

/-- The kernel of the central character consists of the central elements which act trivially. -/
theorem mem_ker_centralCharacter_iff {z : Subgroup.center G} :
    z ∈ (ρ.centralCharacter h).ker ↔ ρ z = 1 := by
  refine ⟨fun hz ↦ LinearMap.ext fun v ↦ ?_, fun hz ↦ ?_⟩
  · rw [apply_eq_centralCharacter_smul h, MonoidHom.mem_ker.1 hz, one_smul, one_apply_eq_self]
  · refine Units.ext (h.injective (IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)))
    refine (apply_eq_centralCharacter_smul h z v).symm.trans ?_
    simp [hz]

/-- **Equivalent representations have the same central character.** -/
theorem Equiv.centralCharacter_eq (e : ρ.Equiv σ) :
    ρ.centralCharacter h = σ.centralCharacter h' := by
  refine (eq_centralCharacter_iff h').2 fun z w ↦ ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  refine (IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap z v).symm.trans ?_
  rw [apply_eq_centralCharacter_smul h]
  simp [Units.smul_def]

/-- The twist of a representation with scalar endomorphisms by a character has scalar
endomorphisms. -/
theorem algebraMap_intertwiningMap_charTwist_bijective_iff (χ : G →* kˣ) :
    Function.Bijective (algebraMap k (IntertwiningMap (charTwist χ ρ) (charTwist χ ρ))) ↔
      Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  rw [← (IntertwiningMap.charTwistLinearEquiv χ (ρ := ρ) (σ := ρ)).bijective.of_comp_iff']
  refine iff_of_eq (congrArg _ (funext fun c ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)))
  simp

/-- **The central character of a twist**: `ω_{χ ⊗ ρ} = χ|_Z · ω_ρ`. -/
theorem centralCharacter_charTwist (χ : G →* kˣ)
    (h' : Function.Bijective (algebraMap k (IntertwiningMap (charTwist χ ρ) (charTwist χ ρ)))) :
    (charTwist χ ρ).centralCharacter h' =
      χ.comp (Subgroup.center G).subtype * ρ.centralCharacter h := by
  refine ((eq_centralCharacter_iff h').2 fun z v ↦ ?_).symm
  rw [charTwist_apply_apply, apply_eq_centralCharacter_smul h]
  simp [mul_smul, Units.smul_def]

/-- The line of a character has scalar endomorphisms. -/
theorem algebraMap_intertwiningMap_ofLinearCharacter_bijective (χ : G →* kˣ) :
    Function.Bijective
      (algebraMap k (IntertwiningMap (ofLinearCharacter χ) (ofLinearCharacter χ))) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ⟨f 1, IntertwiningMap.ext (LinearMap.ext_ring ?_)⟩⟩
  · simpa using DFunLike.congr_fun hab (1 : k)
  · simp

/-- **The central character of a line**: for a character `χ` of `G` it is the restriction of `χ` to
the centre. -/
theorem centralCharacter_ofLinearCharacter (χ : G →* kˣ)
    (h : Function.Bijective
      (algebraMap k (IntertwiningMap (ofLinearCharacter χ) (ofLinearCharacter χ)))) :
    (ofLinearCharacter χ).centralCharacter h = χ.comp (Subgroup.center G).subtype :=
  ((eq_centralCharacter_iff h).2 fun z v ↦ by simp [Units.smul_def]).symm

end CommSemiring

section Field

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- **Two representations with a nonzero intertwining map between them have the same central
character.** -/
theorem IntertwiningMap.centralCharacter_eq_of_ne_zero
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)))
    (h' : Function.Bijective (algebraMap k (IntertwiningMap σ σ))) {f : IntertwiningMap ρ σ}
    (hf : f ≠ 0) :
    ρ.centralCharacter h = σ.centralCharacter h' := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
  refine MonoidHom.ext fun z ↦ Units.ext (smul_left_injective k hv ?_)
  have := isIntertwining ρ σ f z v
  rw [apply_eq_centralCharacter_smul h, apply_eq_centralCharacter_smul h'] at this
  simpa [Units.smul_def] using this

/-- **Irreducible representations of commutative groups are lines**, if their endomorphisms are the
scalars. -/
theorem IsIrreducible.finrank_eq_one_of_algebraMap_intertwiningMap_bijective
    (h : Function.Bijective (algebraMap k (IntertwiningMap ρ ρ))) [IsMulCommutative G]
    [hρ : ρ.IsIrreducible] : finrank k V = 1 := by
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine hρ.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g ↦ ?_
  have hg : g ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun x ↦ mul_comm' x g
  exact ⟨ρ.centralCharacter h ⟨g, hg⟩, apply_eq_centralCharacter_smul h ⟨g, hg⟩ v⟩

end Field

end Representation
