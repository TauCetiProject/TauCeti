/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.RepresentationTheory.Compact.Semisimple
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.RepresentationTheory.LinearCharacter.Semisimple

/-!
# Weight decompositions of representations of compact commutative groups

Let `ρ` be a finite-dimensional complex representation of a compact commutative group `G` whose
matrix coefficients `g ↦ f (ρ g v)` are continuous. This file proves that `ρ` is a sum of
characters: its weight spaces

`ρ.weightSpace c = {v | ∀ g, ρ g v = c g • v}`, for `c : G →* ℂ`,

span `V` (`Representation.iSup_weightSpace_eq_top_of_continuous`), and each character `c` with
`ρ.weightSpace c ≠ 0` is continuous with values in the unit circle
(`Representation.continuous_of_weightSpace_ne_bot`,
`Representation.norm_apply_eq_one_of_weightSpace_ne_bot`), so it defines an element
`Representation.pontryaginDualOfWeightSpaceNeBot` of the Pontryagin dual. Hence `V` has a basis of
weight vectors: a basis `b` and continuous characters `χⱼ : G → S¹` with `ρ g (b j) = χⱼ g • b j`
(`Representation.exists_basis_apply_eq_smul_of_continuous`).

Both statements come from complete reducibility of continuous representations of compact groups
(`Representation.isSemisimpleRepresentation_of_continuous`): a semisimple finite-dimensional
complex representation of a commutative group is the sum of its weight spaces and has a basis of
weight vectors (`Representation.iSup_weightSpace_eq_top`,
`Representation.exists_basis_mem_weightSpace`).

For the torus `T = (S¹)^ι`, every continuous character is `t ↦ ∏ᵢ tᵢ ^ aᵢ` for a unique integer
weight `a ∈ ℤ^ι` (`TauCeti.circleProductCharacter_surjective`). So a continuous finite-dimensional
complex representation of the torus has a basis in which `t` acts diagonally by the monomials
`∏ᵢ tᵢ ^ aⱼᵢ` (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`): it is a sum
of weight lines. Equivariant invariants of a torus representation, such as the equivariant Euler
class of its Borel construction or the isotropy weights at a fixed point of a torus action, are
computed through this splitting.

## Main results

* `Representation.iSup_weightSpace_eq_top_of_continuous`: the weight spaces of a continuous
  finite-dimensional complex representation of a compact commutative group span.
* `Representation.continuous_of_weightSpace_ne_bot`,
  `Representation.norm_apply_eq_one_of_weightSpace_ne_bot`: a character occurring in such a
  representation is continuous and unitary.
* `Representation.pontryaginDualOfWeightSpaceNeBot`: such a character as an element of the
  Pontryagin dual.
* `Representation.exists_basis_apply_eq_smul_of_continuous`: such a representation has a basis
  of weight vectors with continuous characters into the circle.
* `Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`: for the torus `(S¹)^ι`,
  the weights are integer vectors `a ∈ ℤ^ι`, acting by `t ↦ ∏ᵢ tᵢ ^ aᵢ`.
* `Representation.le_iSup_weightSpace_zpow_of_continuous`: a finite-dimensional stable subspace of
  a representation of the circle, with continuous matrix coefficients, lies in the sum of the weight
  spaces of the characters `z ↦ z ^ m`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II (representations of tori).
* D. Bump, *Lie Groups*, second edition, Springer GTM 225 (2013), Chapter 2, Proposition 2.1
  (complete reducibility).
-/

public section

open Module Set

namespace Representation

section Continuous

variable {G V : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

/-- A character with a nonzero weight space is read off from a matrix coefficient, so it is
continuous as soon as the matrix coefficients of `ρ` are. -/
theorem continuous_of_weightSpace_ne_bot [Monoid G] (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {c : G →* ℂ}
    (hc : ρ.weightSpace c ≠ ⊥) : Continuous c := by
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hc
  obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero ℂ hv0
  convert (hρ f v).div_const (f v) using 1
  ext g
  rw [mem_weightSpace.mp hv g, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hf]

variable [Group G] [ContinuousInv G] [CompactSpace G]

/-- A character occurring in a representation of a compact group with continuous matrix
coefficients takes values in the unit circle. -/
theorem norm_apply_eq_one_of_weightSpace_ne_bot (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {c : G →* ℂ}
    (hc : ρ.weightSpace c ≠ ⊥) (g : G) : ‖c g‖ = 1 :=
  ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group
    ⟨c, continuous_of_weightSpace_ne_bot ρ hρ hc⟩ g

/-- A character `c : G →* ℂ` occurring in a representation of a compact group with continuous
matrix coefficients, as an element of the Pontryagin dual: it is continuous
(`Representation.continuous_of_weightSpace_ne_bot`) and circle-valued
(`Representation.norm_apply_eq_one_of_weightSpace_ne_bot`). -/
def pontryaginDualOfWeightSpaceNeBot (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {c : G →* ℂ}
    (hc : ρ.weightSpace c ≠ ⊥) : PontryaginDual G where
  toFun g := ⟨c g, mem_sphere_zero_iff_norm.mpr (norm_apply_eq_one_of_weightSpace_ne_bot ρ hρ hc g)⟩
  map_one' := Circle.ext (map_one c)
  map_mul' g h := Circle.ext (map_mul c g h)
  continuous_toFun := (continuous_of_weightSpace_ne_bot ρ hρ hc).subtype_mk _

/-- The circle-valued character `ρ.pontryaginDualOfWeightSpaceNeBot hρ hc` takes the values of
`c`. -/
@[simp]
theorem coe_pontryaginDualOfWeightSpaceNeBot_apply (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {c : G →* ℂ}
    (hc : ρ.weightSpace c ≠ ⊥) (g : G) :
    (ρ.pontryaginDualOfWeightSpaceNeBot hρ hc g : ℂ) = c g := (rfl)

end Continuous

variable {G V : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **A representation of a compact commutative group is a sum of characters.** For a
finite-dimensional complex representation of a compact commutative group with continuous matrix
coefficients, the weight spaces `{v | ∀ g, ρ g v = c g • v}`, `c : G →* ℂ`, span the whole
space. -/
theorem iSup_weightSpace_eq_top_of_continuous (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ⨆ c : G →* ℂ, ρ.weightSpace c = ⊤ :=
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  iSup_weightSpace_eq_top ρ

/-- **Weight bases of representations of compact commutative groups.** A finite-dimensional
complex representation of a compact commutative group with continuous matrix coefficients has a
basis `b` of weight vectors: there are continuous characters `χⱼ : G → S¹` with
`ρ g (b j) = χⱼ g • b j` for every `g` and `j`. -/
theorem exists_basis_apply_eq_smul_of_continuous (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (χ : Fin (finrank ℂ V) → PontryaginDual G),
      ∀ g j, ρ g (b j) = (χ j g : ℂ) • b j := by
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  obtain ⟨b, c, hc⟩ := exists_basis_mem_weightSpace ρ
  -- Each weight space containing a basis vector is nonzero, so its character is in the dual.
  have hne (j) : ρ.weightSpace (c j) ≠ ⊥ := Submodule.ne_bot_iff _ |>.mpr ⟨b j, hc j, b.ne_zero j⟩
  refine ⟨b, fun j ↦ ρ.pontryaginDualOfWeightSpaceNeBot hρ (hne j), fun g j ↦ ?_⟩
  rw [coe_pontryaginDualOfWeightSpaceNeBot_apply]
  exact mem_weightSpace.mp (hc j) g

/-- **Weight bases of torus representations.** A finite-dimensional complex representation of
the torus `(S¹)^ι` with continuous matrix coefficients splits into weight lines: there are a
basis `b` and integer weights `a j ∈ ℤ^ι` such that `t` acts on `b j` by the monomial
`∏ᵢ tᵢ ^ a j i`. -/
theorem exists_basis_apply_eq_prod_zpow_smul_of_continuous {ι : Type*} [Fintype ι]
    (ρ : Representation ℂ (ι → Circle) V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun t ↦ f (ρ t v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ι → ℤ),
      ∀ t j, ρ t (b j) = (∏ i, (t i : ℂ) ^ a j i) • b j := by
  obtain ⟨b, χ, hχ⟩ := exists_basis_apply_eq_smul_of_continuous ρ hρ
  choose a ha using fun j ↦ TauCeti.circleProductCharacter_surjective (χ j)
  refine ⟨b, a, fun t j ↦ ?_⟩
  rw [hχ, ← ha, TauCeti.circleProductCharacter_apply, Circle.coe_prod]
  simp

/-- The weight space of the character `z ↦ z ^ m` of the circle group consists of the vectors on
which `z` acts by `z ^ m`. -/
theorem mem_weightSpace_coeHom_comp_zpowGroupHom {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ Circle V} {m : ℤ} {v : V} :
    v ∈ ρ.weightSpace (Circle.coeHom.comp (zpowGroupHom m)) ↔
      ∀ z : Circle, ρ z v = (z : ℂ) ^ m • v := by
  -- `Circle.coeHom` is by definition the coercion
  have h (z : Circle) : Circle.coeHom.comp (zpowGroupHom m) z = (z : ℂ) ^ m := Circle.coe_zpow z m
  simp only [mem_weightSpace, h]

/-- **Finite-dimensional stable subspaces under the circle.** Let `W` be a finite-dimensional stable
subspace of a complex representation of the circle group, on which the matrix coefficients are
continuous. Then every vector of `W` is a sum of vectors on which `z` acts by `z ^ m`, `m ∈ ℤ`. The
ambient space carries no topology and may be infinite-dimensional. -/
theorem le_iSup_weightSpace_zpow_of_continuous {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Circle V) {W : Submodule ℂ V} [FiniteDimensional ℂ W]
    (hW : ∀ z, W ≤ W.comap (ρ z))
    (hρ : ∀ (f : Module.Dual ℂ W) (w : W), Continuous fun z ↦ f (ρ.subrepresentation W hW z w)) :
    W ≤ ⨆ m : ℤ, ρ.weightSpace (Circle.coeHom.comp (zpowGroupHom m)) := by
  obtain ⟨b, a, hb⟩ := exists_basis_apply_eq_prod_zpow_smul_of_continuous
    ((ρ.subrepresentation W hW).comp (Pi.evalMonoidHom (fun _ : Unit ↦ Circle) ()))
    fun f w ↦ (hρ f w).comp (continuous_apply ())
  have hmem (i) : (b i : V) ∈ ρ.weightSpace (Circle.coeHom.comp (zpowGroupHom (a i ()))) :=
    mem_weightSpace_coeHom_comp_zpowGroupHom.2 fun z ↦ by
      simpa using congrArg Subtype.val (hb (fun _ ↦ z) i)
  have hspan : Submodule.span ℂ (Set.range b) ≤
      (⨆ m : ℤ, ρ.weightSpace (Circle.coeHom.comp (zpowGroupHom m))).comap W.subtype :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦ Submodule.mem_iSup_of_mem _ (hmem i)
  exact fun v hv ↦ hspan (b.span_eq.ge (Submodule.mem_top (x := ⟨v, hv⟩)))

end Representation
