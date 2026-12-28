/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.AlmostSimple
public import TauCeti.GroupTheory.GroupAction.Regular.Affine
import TauCeti.Algebra.Group.Action.Faithful
import TauCeti.GroupTheory.GroupAction.AlmostSimple
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Regular.MultipleTransitivity
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# The two cases of Burnside's theorem on doubly transitive groups

Let a finite group `G` act faithfully and doubly transitively on a type `Ω` with at least two
points. By Burnside's theorem (`Subgroup.IsMinimalNormal.isMulCommutative_or_isSimpleGroup`) the
socle of `G` is a minimal normal subgroup, contained in every nontrivial normal subgroup, which is
either regular and elementary abelian or a nonabelian simple group acting primitively and not
regularly. This file turns the two alternatives into the two classes of doubly transitive groups.

* **The affine case.** The socle of `G` is commutative if and only if `G` has a nontrivial
  commutative normal subgroup, if and only if `G` has a nontrivial solvable normal subgroup, if and
  only if `G` has a regular normal subgroup. Then `G` is, as a permutation group, a group of affine
  maps of a vector space of dimension `d` over the field with `p` elements, on `p ^ d` points,
  in which the socle is the group of translations; its image is the group of all affine maps
  with linear part in a group of linear automorphisms that carries any nonzero vector to any
  other. This is the case of every solvable `G`, whose socle is commutative by
  `Subgroup.isMulCommutative_socle`.
* **The almost simple case.** Otherwise `G` is almost simple (`TauCeti.IsAlmostSimple`). Its socle
  is then a nonabelian simple group with trivial centralizer
  (`TauCeti.IsAlmostSimple.isSimpleGroup_socle`, `TauCeti.IsAlmostSimple.centralizer_socle_eq_bot`),
  so conjugation embeds `G` in the automorphism group of its socle
  (`TauCeti.IsAlmostSimple.conjNormal_injective`). The socle acts primitively and, not being
  commutative, not freely (`Subgroup.isCancelSMul_iff_isMulCommutative_of_normal`), and so does
  every nontrivial normal subgroup of `G`. In `Equiv.Perm Ω`, the image of `G` normalizes the image
  of the socle (`Subgroup.normal_subgroupOf_map_range`), and conjugation embeds the normalizer of
  the image of the socle in the automorphism group of that image.

The two cases exclude one another, since the socle of an almost simple group is not commutative:
`G` is almost simple exactly when its socle is not commutative.

## Main results

* `Subgroup.isMulCommutative_socle_tfae`: the four conditions defining the affine case are
  equivalent.
* `Subgroup.exists_affineEquiv_map_socle_eq_range_constVAddHom_of_isMulCommutative`: a nontrivial
  commutative normal subgroup makes `G` a group of affine maps, with the socle as the translations.
* `Subgroup.exists_affineEquiv_map_socle_eq_range_constVAddHom_of_isSolvable`: the same for a
  solvable group `G`.
* `TauCeti.isAlmostSimple_iff_not_isMulCommutative_socle_of_isMultiplyPretransitive_two`: `G` is
  almost simple exactly when its socle is not commutative.
* `Subgroup.isPreprimitive_of_normal_of_not_isMulCommutative_socle`: in the almost simple case,
  every nontrivial normal subgroup, the socle in particular, acts primitively.
* `Subgroup.normalizerMonoidHom_map_toPermHom_socle_injective`: in the almost simple case,
  conjugation embeds the normalizer in `Equiv.Perm Ω` of the image of the socle in the automorphism
  group of that image.

## References

* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge University Press, 1911,
  §154.
* P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc. 13
  (1981), 1-22, Proposition 5.2.
* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, Theorem 4.3.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorem 4.1B.
-/

public section

universe u

open MulAction AffineEquiv

namespace Subgroup

variable {G : Type*} {Ω : Type u} [Group G] [MulAction G Ω] [Finite G] [FaithfulSMul G Ω]
  [IsMultiplyPretransitive G Ω 2]

omit [Finite G] [IsMultiplyPretransitive G Ω 2] in
/-- If the socle of a group `G` acting faithfully on `Ω` is not commutative, then `Ω` has at least
two points. -/
private theorem nontrivial_of_not_isMulCommutative_socle (h : ¬IsMulCommutative (socle G)) :
    Nontrivial Ω := by
  refine not_subsingleton_iff_nontrivial.mp fun _ ↦ h ?_
  have := FaithfulSMul.subsingleton G Ω
  infer_instance

variable (Ω) in
/-- **The affine case of Burnside's theorem.** Let a finite group `G` act faithfully and doubly
transitively on a type `Ω` with at least two points. The following are equivalent:
the socle of `G` is commutative; `G` has a nontrivial commutative normal subgroup; `G` has a
nontrivial solvable normal subgroup; `G` has a normal subgroup acting regularly on `Ω`. -/
theorem isMulCommutative_socle_tfae [Nontrivial Ω] :
    [IsMulCommutative (socle G),
      ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ IsMulCommutative M,
      ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Group.IsSolvable M,
      ∃ M : Subgroup G, M.Normal ∧ IsPretransitive M Ω ∧ IsCancelSMul M Ω].TFAE := by
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  tfae_have 1 → 2 := fun h ↦ ⟨socle G, inferInstance, hS.ne_bot, h⟩
  tfae_have 2 → 3 := fun ⟨M, hM, hne, _⟩ ↦ ⟨M, hM, hne, inferInstance⟩
  tfae_have 3 → 1 := by
    rintro ⟨M, hM, hne, _⟩
    -- The socle lies in `M`, so it is solvable, and a solvable simple group is commutative.
    have : Group.IsSolvable (socle G) := Group.isSolvable_of_isSolvable_injective
      (inclusion_injective (socle_le_of_normal_of_isMultiplyPretransitive_two Ω M hne))
    obtain ⟨-, -, hc, -⟩ | ⟨-, -, _, -⟩ := hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
    · exact hc
    · exact isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr this)
  tfae_have 4 → 1 := by
    rintro ⟨M, hM, _, _⟩
    -- A transitive group on at least two points is not trivial, so `M` contains the socle, which
    -- then acts freely.
    have hne : M ≠ ⊥ := by
      rintro rfl
      obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
      obtain ⟨m, hm⟩ := exists_smul_eq (⊥ : Subgroup G) x y
      rw [Subsingleton.elim m 1, one_smul] at hm
      exact hxy hm
    have := IsCancelSMul.of_le (X := Ω) (socle_le_of_normal_of_isMultiplyPretransitive_two Ω M hne)
    exact (isCancelSMul_iff_isMulCommutative_of_normal (socle G)).mp this
  tfae_have 1 → 4 := by
    intro h
    obtain ⟨ht, hf, -⟩ | ⟨-, -, -, hnc⟩ := hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
    · exact ⟨socle G, inferInstance, ht, hf⟩
    · exact absurd h hnc
  tfae_finish

/-- **Doubly transitive groups with a nontrivial commutative normal subgroup are affine.** Let a
finite group `G` act faithfully and doubly transitively on `Ω`, and let `M` be a nontrivial
commutative normal subgroup of `G`. Then there are a prime `p`, a vector space `V` over `ZMod p`
in the universe of `Ω` with `p ^ Module.finrank (ZMod p) V` elements, a bijection `f : Ω ≃ V` and
an injective homomorphism `φ` from `G` to the affine automorphisms of `V` such that `f` carries
the action of `g` to `φ g` and `φ` maps the socle of `G` onto the group of all translations. The
image of `φ` is the group of all affine automorphisms of `V` with linear part in a group `H` of
linear automorphisms, which carries any nonzero vector to any other. -/
theorem exists_affineEquiv_map_socle_eq_range_constVAddHom_of_isMulCommutative
    (M : Subgroup G) [M.Normal] [IsMulCommutative M] (hM : M ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (f : Ω ≃ V)
      (φ : G →* (V ≃ᵃ[ZMod p] V)) (H : Subgroup (V ≃ₗ[ZMod p] V)),
      Nat.card Ω = p ^ Module.finrank (ZMod p) V ∧ Function.Injective φ ∧
        (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        (socle G).map φ = (constVAddHom (ZMod p) V).range ∧ φ.range = H.comap linearHom ∧
        ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w := by
  -- `G` is not trivial, so it acts on at least two points, finitely many as `G` is transitive.
  have : Nontrivial Ω := not_subsingleton_iff_nontrivial.mp fun _ ↦
    have := FaithfulSMul.subsingleton G Ω
    hM (eq_bot_of_subsingleton M)
  have := isPretransitive_of_is_two_pretransitive (G := G) (α := Ω)
  obtain ⟨a⟩ := (inferInstance : Nonempty Ω)
  have : Finite Ω := .of_surjective (· • a) (exists_smul_eq G a)
  -- The socle is commutative, so it acts regularly.
  have hc : IsMulCommutative (socle G) := ((isMulCommutative_socle_tfae (G := G) Ω).out 2 1).mp
    (⟨M, inferInstance, hM, inferInstance⟩ :
      ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ IsMulCommutative M)
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  obtain ⟨ht, hf, -⟩ | ⟨-, -, -, hnc⟩ := hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
  · exact (socle G).exists_affineEquiv_map_eq_range_constVAddHom_of_isMultiplyPretransitive_two
  · exact absurd hc hnc

/-- **Solvable doubly transitive groups are affine.** Let a finite solvable group `G` act
faithfully and doubly transitively on a nonempty type `Ω`. Then there are a prime `p`, a vector
space `V` over `ZMod p` in the universe of `Ω` with `p ^ Module.finrank (ZMod p) V` elements, a
bijection `f : Ω ≃ V` and an injective homomorphism `φ` from `G` to the affine automorphisms of `V`
such that `f` carries the action of `g` to `φ g` and `φ` maps the socle of `G` onto the group of
all translations. The image of `φ` is the group of all affine automorphisms of `V` with linear part
in a group `H` of linear automorphisms, which carries any nonzero vector to any other. -/
theorem exists_affineEquiv_map_socle_eq_range_constVAddHom_of_isSolvable [Group.IsSolvable G]
    [Nonempty Ω] :
    ∃ p : ℕ, p.Prime ∧ ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (f : Ω ≃ V)
      (φ : G →* (V ≃ᵃ[ZMod p] V)) (H : Subgroup (V ≃ₗ[ZMod p] V)),
      Nat.card Ω = p ^ Module.finrank (ZMod p) V ∧ Function.Injective φ ∧
        (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        (socle G).map φ = (constVAddHom (ZMod p) V).range ∧ φ.range = H.comap linearHom ∧
        ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w := by
  obtain _ | _ := subsingleton_or_nontrivial Ω
  · -- On a single point `G` is trivial, and its socle acts regularly.
    have := FaithfulSMul.subsingleton G Ω
    have : IsPretransitive (socle G) Ω := ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
    have : IsCancelSMul (socle G) Ω := MulAction.isCancelSMul_of_subsingleton
    have : Finite Ω := Finite.of_subsingleton
    exact (socle G).exists_affineEquiv_map_eq_range_constVAddHom_of_isMultiplyPretransitive_two
  · exact exists_affineEquiv_map_socle_eq_range_constVAddHom_of_isMulCommutative (socle G)
      (isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω).ne_bot

/-- **The socle in the almost simple case.** Let a finite group `G` act faithfully and doubly
transitively on `Ω`. If the socle of `G` is not commutative, it acts primitively on `Ω`. -/
theorem isPreprimitive_socle_of_not_isMulCommutative (h : ¬IsMulCommutative (socle G)) :
    IsPreprimitive (socle G) Ω := by
  have := nontrivial_of_not_isMulCommutative_socle (Ω := Ω) h
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  obtain ⟨-, -, hc, -⟩ | ⟨hprim, -⟩ := hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
  · exact absurd hc h
  · exact hprim

/-- **Normal subgroups in the almost simple case.** Let a finite group `G` act faithfully and
doubly transitively on `Ω`. If the socle of `G` is not commutative, every nontrivial normal
subgroup of `G` acts primitively on `Ω`. -/
theorem isPreprimitive_of_normal_of_not_isMulCommutative_socle
    (h : ¬IsMulCommutative (socle G)) (M : Subgroup G) [M.Normal] (hM : M ≠ ⊥) :
    IsPreprimitive M Ω :=
  have := isPreprimitive_socle_of_not_isMulCommutative (Ω := Ω) h
  .of_le (socle_le_of_normal_of_isMultiplyPretransitive_two Ω M hM)

/-- **The normalizer of the socle in the symmetric group.** Let a finite group `G` act faithfully
and doubly transitively on `Ω`. If the socle of `G` is not commutative, conjugation embeds the
normalizer in `Equiv.Perm Ω` of the image of the socle in the automorphism group of that image:
the image acts primitively and not freely, so its centralizer in `Equiv.Perm Ω` is trivial. -/
theorem normalizerMonoidHom_map_toPermHom_socle_injective (h : ¬IsMulCommutative (socle G)) :
    Function.Injective ((socle G).map (toPermHom G Ω)).normalizerMonoidHom := by
  have := isPreprimitive_socle_of_not_isMulCommutative (Ω := Ω) h
  have : IsPreprimitive ((socle G).map (toPermHom G Ω)) Ω := by
    rwa [map_toPermHom_eq_range, isPreprimitive_range_toPermHom_iff]
  refine normalizerMonoidHom_injective_of_isPreprimitive (Ω := Ω) _ ?_
  rwa [map_toPermHom_eq_range, isCancelSMul_range_toPermHom_iff,
    isCancelSMul_iff_isMulCommutative_of_normal (G := G)]

end Subgroup

open Subgroup

namespace TauCeti

variable {G Ω : Type*} [Group G] [MulAction G Ω]

variable (Ω) in
/-- **The almost simple case of Burnside's theorem.** A finite group `G` acting faithfully and
doubly transitively on a type `Ω` is almost simple if and only if its socle is not commutative.
So exactly one of the two cases holds: the socle of `G` is commutative and `G` is affine
(`Subgroup.isMulCommutative_socle_tfae`), or `G` is almost simple. -/
theorem isAlmostSimple_iff_not_isMulCommutative_socle_of_isMultiplyPretransitive_two [Finite G]
    [FaithfulSMul G Ω] [IsMultiplyPretransitive G Ω 2] :
    IsAlmostSimple G ↔ ¬IsMulCommutative (socle G) := by
  refine ⟨IsAlmostSimple.not_isMulCommutative_socle, fun h ↦ ?_⟩
  have := nontrivial_of_not_isMulCommutative_socle (G := G) (Ω := Ω) h
  -- The socle is a simple group acting primitively and not freely, so its centralizer is trivial.
  have hS := isMinimalNormal_socle_of_isMultiplyPretransitive_two (G := G) Ω
  obtain ⟨-, -, hc, -⟩ | ⟨hprim, hf, hs, -⟩ := hS.isMulCommutative_or_isSimpleGroup (Ω := Ω)
  · exact absurd hc h
  · exact isAlmostSimple_iff_socle.mpr
      ⟨hs, h, centralizer_eq_bot_of_isPreprimitive_of_not_isCancelSMul (socle G) hf⟩

end TauCeti
