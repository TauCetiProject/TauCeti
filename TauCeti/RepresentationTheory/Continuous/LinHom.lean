/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Character
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.RepresentationTheory.LinHom.Irreducible

/-!
# The Hom representation of two continuous representations

Given continuous representations `π` on `V` and `ρ` on `W` of a group `G`, the operators
`V →L[𝕜] W` carry the conjugation action `T ↦ ρ g ∘ T ∘ π g⁻¹`. This file builds it as a
`ContRepresentation` on the operator space, the continuous counterpart of Mathlib's
`Representation.linHom` on `V →ₗ[𝕜] W`.

Two facts make the construction worth naming. Its **invariants are exactly the continuous
intertwiners**: `ρ g ∘ T ∘ π g⁻¹ = T` for every `g` says precisely that `T` intertwines, so
`Mathlib`'s `ContIntertwiningMap π ρ` is the invariant subspace of this representation. And its
**character is `χ_π(g⁻¹) · χ_ρ(g)`**, because the operator space is the finite-dimensional
`V →ₗ[𝕜] W` with the conjugation action, whose character Mathlib computes
(`Representation.char_linHom`).

Together these turn a character integral into the dimension of a space of intertwiners: over a
compact group, Haar-averaging this representation counts its invariants, which is what
`TauCeti/RepresentationTheory/Compact/Intertwiner/Dimension.lean` does.

Restricting the two sides along the two projections of a product of groups gives the **two-sided**
Hom representation `ContRepresentation.biLinHom`: for `π` on `V` over `H` and `ρ` on `W` over `G`
it is the representation of `G × H` on `V →L[𝕜] W` on which `(g, h)` acts by
`T ↦ ρ g ∘ T ∘ π h⁻¹`. It is the same construction, restricted along the two projections, so it
needs nothing beyond what `ContRepresentation.linHom` needs. Taking `H = G`, `W = V` and `ρ = π`
specializes it to the two-sided action of `G × G` on the operators of a single representation,
which is how the Peter-Weyl block of a compact group is read.

The carrier is the operator space `V →L[𝕜] W`, not `V →ₗ[𝕜] W`: a `ContRepresentation` acts by
continuous linear maps on a topological module, and the operator norm is what makes the operators
one. In finite dimension the two carriers agree, and `ContRepresentation.conj_linHom` is
that comparison, stated as the identity that transports Mathlib's algebraic conjugation action to
this one along `LinearMap.toContinuousLinearMap`.

## Main definitions

* `ContRepresentation.dual`: over a nontrivially normed field, the contragredient group action
  `ℓ ↦ ℓ ∘ π g⁻¹` on the strong dual, as the Hom representation into the trivial scalar
  representation. It requires no inner product, finite-dimensionality or completeness of `V`.
* `ContRepresentation.linHom`: the Hom representation `T ↦ ρ g ∘ T ∘ π g⁻¹` on
  `V →L[𝕜] W`.
* `ContRepresentation.biLinHom`: its two-sided form, the representation of `G × H` on
  `V →L[𝕜] W` acting by `(g, h) • T = ρ g ∘ T ∘ π h⁻¹`.
* `ContRepresentation.invariantsEquivContIntertwiningMap`: its invariant subspace is the
  space of continuous intertwiners `π →ⁱL ρ`.
* `ContIntertwiningMap.compLinHom`: composition with `T : π →ⁱL ρ`, as an intertwiner
  `linHom σ π →ⁱL linHom σ ρ` of Hom representations.

## Main statements

* `ContRepresentation.dual_apply_apply`: evaluation is `ℓ (π g⁻¹ v)`.
* `ContRepresentation.dual_eq_linHom`: the dual is the Hom representation into the trivial line.
* `ContRepresentation.continuous_dual`: continuity of the operator-valued action passes to the
  dual.
* `ContRepresentation.continuous_linHom` and `ContRepresentation.continuous_biLinHom`: the Hom
  representation of two representations with continuous operator-valued action again has one, and
  likewise for the two-sided form.
* `ContRepresentation.linHom_apply_eq_self_iff_isIntertwining`: an operator is fixed by the
  conjugation action exactly when it intertwines, and
  `ContRepresentation.mem_linHom_invariants_iff_isIntertwining`: the same read on the invariant
  subspace.
* `ContRepresentation.character_linHom`: its character is `χ_π(g⁻¹) · χ_ρ(g)`.
* `ContRepresentation.isIrreducible_biLinHom`: irreducibility of the two-sided Hom action.
* `ContinuousOn.mapInvariants_compLinHom`: composition with an intertwining map acts on the
  invariants of Hom representations continuously in the operator.

## References

The algebraic originals are Mathlib's: `Representation.linHom` for the conjugation action,
`Representation.mem_linHom_invariants_iff_isIntertwining` and
`Representation.invariantsEquivIntertwiningMap` for the identification of its invariants with the
intertwiners — of which `ContRepresentation.linHom_apply_eq_self_iff_isIntertwining` and
`ContRepresentation.invariantsEquivContIntertwiningMap` are the continuous analogues, the first
proved by transporting the algebraic one — and `Representation.char_linHom` for the character.

The Hom representation lets a character integral count intertwiners, the compact-group form of
Mathlib's finite-group `Representation.card_inv_mul_sum_char_mul_char_eq_finrank`. The mathematical
development follows Daniel Bump, *Lie Groups*, second edition, Chapter 2.
-/

public section

open TauCeti

namespace ContRepresentation

section Definition

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The Hom representation** of two continuous representations: `G` acts on the operators
`V →L[𝕜] W` by conjugation, `T ↦ ρ g ∘ T ∘ π g⁻¹`.

This is the continuous counterpart of Mathlib's `Representation.linHom`, with the operator space
in place of the space of all linear maps; the two agree in finite dimension by
`ContRepresentation.conj_linHom`. -/
noncomputable def linHom (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) :
    ContRepresentation 𝕜 G (V →L[𝕜] W) :=
  .ofMonoidHom
    { toFun g := (ContinuousLinearMap.compL 𝕜 V W W (ρ g)).comp
        ((ContinuousLinearMap.compL 𝕜 V V W).flip (π g⁻¹))
      map_one' := by
        ext T v
        simp [ContinuousLinearMap.compL_apply, ContinuousLinearMap.one_def]
      map_mul' g h := by
        ext T v
        simp [ContinuousLinearMap.compL_apply, mul_inv_rev, map_mul π, map_mul ρ,
          mul_apply_eq_comp] }

variable (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

/-- The action operators of the Hom representation are conjugation. -/
@[simp]
theorem linHom_apply (g : G) (T : V →L[𝕜] W) :
    (linHom π ρ) g T = (ρ g).comp (T.comp (π g⁻¹)) :=
  (rfl)

/-- The Hom representation, evaluated at an operator and a vector. -/
theorem linHom_apply_apply (g : G) (T : V →L[𝕜] W) (v : V) :
    (linHom π ρ) g T v = ρ g (T (π g⁻¹ v)) := by
  rw [linHom_apply]
  rfl

/-- The contragredient group representation on `StrongDual 𝕜 V`, with continuous linear action
operators `ℓ ↦ ℓ ∘ π g⁻¹`, constructed as the Hom representation into the trivial scalar
representation. This definition assumes no inner product, finite-dimensionality or completeness
of `V`; it does not assert continuity of the operator-valued group action. -/
noncomputable def dual (π : ContRepresentation 𝕜 G V) :
    ContRepresentation 𝕜 G (StrongDual 𝕜 V) :=
  linHom π (trivial 𝕜 G 𝕜)

/-- The dual is the Hom representation into the trivial scalar representation. -/
theorem dual_eq_linHom : π.dual = linHom π (trivial 𝕜 G 𝕜) :=
  (rfl)

/-- Evaluation of the contragredient action at a functional and vector is `ell (π g⁻¹ v)`. -/
@[simp]
theorem dual_apply_apply (π : ContRepresentation 𝕜 G V) (g : G)
    (ell : StrongDual 𝕜 V) (v : V) :
    π.dual g ell v = ell (π g⁻¹ v) := by
  simp [dual]

variable [TopologicalSpace G]

/-- **The Hom representation has a continuous operator-valued action.** The inverse family
is continuous because every operator in the action is invertible. -/
theorem continuous_linHom (hπ : Continuous π) (hρ : Continuous ρ) : Continuous (linHom π ρ) := by
  have hInv (g : G) : (π g).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isUnit.mpr ((Group.isUnit g).map π)
  have hInverse : Continuous (fun g : G ↦ π g⁻¹) := by
    apply (hπ.clm_inverse hInv).congr
    intro g
    symm
    apply (hInv g).eq_inverse_of_comp_eq_id_left
    rw [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one,
      ContinuousLinearMap.one_def]
  exact ((ContinuousLinearMap.compL 𝕜 V W W).continuous.comp hρ).clm_comp
    ((ContinuousLinearMap.compL 𝕜 V V W).flip.continuous.comp hInverse)

/-- The contragredient action is continuous when the original operator-valued action is
continuous. -/
theorem continuous_dual (hπ : Continuous π) : Continuous π.dual := by
  rw [dual_eq_linHom]
  exact continuous_linHom π _ hπ continuous_const

end Definition

section BiLinHom

variable {𝕜 G H V W : Type*} [NontriviallyNormedField 𝕜] [Group G] [Group H]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The two-sided Hom representation** of `G × H` on the operators `V →L[𝕜] W`, for `π` a
representation of `H` on `V` and `ρ` one of `G` on `W`: `(g, h)` acts by `T ↦ ρ g ∘ T ∘ π h⁻¹`.

It is `ContRepresentation.linHom` of `π` against `ρ`, with the source copy restricted along the
second projection of `G × H` and the target copy along the first; the two factors are ordered so
that the first acts on the values of `T` and the second on its argument. Taking `π = ρ` is the
two-sided action of `G × G` on the operators of a single representation. -/
noncomputable def biLinHom (π : ContRepresentation 𝕜 H V) (ρ : ContRepresentation 𝕜 G W) :
    ContRepresentation 𝕜 (G × H) (V →L[𝕜] W) :=
  linHom (π.restrict (MonoidHom.snd G H)) (ρ.restrict (MonoidHom.fst G H))

variable (π : ContRepresentation 𝕜 H V) (ρ : ContRepresentation 𝕜 G W)

/-- The action operators of the two-sided Hom representation are two-sided conjugation. -/
@[simp]
theorem biLinHom_apply (p : G × H) (T : V →L[𝕜] W) :
    biLinHom π ρ p T = (ρ p.1).comp (T.comp (π p.2⁻¹)) := by
  rw [biLinHom, linHom_apply]
  rfl

/-- The two-sided Hom representation, evaluated at an operator and a vector. -/
theorem biLinHom_apply_apply (p : G × H) (T : V →L[𝕜] W) (v : V) :
    biLinHom π ρ p T v = ρ p.1 (T (π p.2⁻¹ v)) := by
  rw [biLinHom_apply]
  rfl

/-- The first factor of the two-sided Hom representation acts on the values of an operator. -/
theorem biLinHom_apply_mk_one (g : G) (T : V →L[𝕜] W) :
    biLinHom π ρ (g, 1) T = (ρ g).comp T := by
  simp [ContinuousLinearMap.one_def]

/-- The second factor of the two-sided Hom representation acts on the argument of an operator. -/
theorem biLinHom_apply_one_mk (h : H) (T : V →L[𝕜] W) :
    biLinHom π ρ (1, h) T = T.comp (π h⁻¹) := by
  simp [ContinuousLinearMap.one_def]

variable [TopologicalSpace G] [TopologicalSpace H]

/-- **The two-sided Hom representation of two representations with continuous operator-valued
action has one.** Only continuity of inversion on `H` is used, so `G` needs no topological group
structure and `H` needs no continuous multiplication. -/
theorem continuous_biLinHom [ContinuousInv H] (hπ : Continuous π) (hρ : Continuous ρ) :
    Continuous (biLinHom π ρ) := by
  have h : (biLinHom π ρ : G × H → _) = fun p =>
      (ContinuousLinearMap.compL 𝕜 V W W (ρ p.1)).comp
        ((ContinuousLinearMap.compL 𝕜 V V W).flip (π p.2⁻¹)) := by
    funext p
    ext T v
    simp
  rw [h]
  exact ((ContinuousLinearMap.compL 𝕜 V W W).continuous.comp (hρ.comp continuous_fst)).clm_comp
    ((ContinuousLinearMap.compL 𝕜 V V W).flip.continuous.comp
      (hπ.comp (continuous_inv.comp continuous_snd)))

end BiLinHom

section Invariants

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

/-- **An operator fixed by the conjugation action is exactly one that intertwines.** This is
Mathlib's `Representation.mem_linHom_invariants_iff_isIntertwining` for the algebraic Hom
representation, read on the operator space: the invariance equation `ρ g ∘ T ∘ π g⁻¹ = T` and the
intertwining equation `T ∘ π g = ρ g ∘ T` are equations of continuous linear maps exactly when
their underlying linear maps agree.

The left-hand side is the simp-normal form of `T ∈ (linHom π ρ).invariants`, which
`ContRepresentation.mem_invariants` and `ContRepresentation.linHom_apply` — both `simp` lemmas —
reduce to it; stating the lemma this way, exactly as Mathlib states its algebraic original, is what
makes it usable by `simp`. `ContRepresentation.mem_linHom_invariants_iff_isIntertwining` is the
same fact phrased in terms of the invariant subspace. -/
@[simp]
theorem linHom_apply_eq_self_iff_isIntertwining (T : V →L[𝕜] W) :
    (∀ g : G, (ρ g).comp (T.comp (π g⁻¹)) = T) ↔ ∀ g : G, T.comp (π g) = (ρ g).comp T := by
  have key := Representation.mem_linHom_invariants_iff_isIntertwining (ρ := π.toRepresentation)
    (σ := ρ.toRepresentation) (T : V →ₗ[𝕜] W)
  rw [Representation.isIntertwiningMap_iff] at key
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at key
  simp only [ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply]
  exact key

/-- **An operator is invariant in the Hom representation exactly when it intertwines.** This is
`ContRepresentation.linHom_apply_eq_self_iff_isIntertwining` phrased in terms of the invariant
subspace, the form in which the invariants of the Hom representation are consumed.

This is not a `simp` lemma: `ContRepresentation.mem_invariants` is one, so the left-hand side is
not in simp-normal form, and tagging it makes `simpNF` report "left-hand side simplifies". -/
theorem mem_linHom_invariants_iff_isIntertwining (T : V →L[𝕜] W) :
    T ∈ (linHom π ρ).invariants ↔ ∀ g : G, T.comp (π g) = (ρ g).comp T := by
  simp only [ContRepresentation.mem_invariants, linHom_apply,
    linHom_apply_eq_self_iff_isIntertwining]

/-- A continuous intertwiner is an invariant operator of the Hom representation. -/
theorem toContinuousLinearMap_mem_invariants_linHom (f : ContIntertwiningMap π ρ) :
    f.toContinuousLinearMap ∈ (linHom π ρ).invariants :=
  (mem_linHom_invariants_iff_isIntertwining π ρ _).2 f.isIntertwining'

/-- **The invariants of the Hom representation are the continuous intertwiners.** -/
noncomputable def invariantsEquivContIntertwiningMap :
    (linHom π ρ).invariants ≃ₗ[𝕜] ContIntertwiningMap π ρ where
  toFun T := ⟨(T : V →L[𝕜] W), (mem_linHom_invariants_iff_isIntertwining π ρ _).1 T.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.toContinuousLinearMap, toContinuousLinearMap_mem_invariants_linHom π ρ f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence with the intertwiners forgets the invariance proof. -/
@[simp]
theorem invariantsEquivContIntertwiningMap_apply (T : (linHom π ρ).invariants) :
    (invariantsEquivContIntertwiningMap π ρ T).toContinuousLinearMap = (T : V →L[𝕜] W) :=
  (rfl)

/-- The inverse of the equivalence with the intertwiners forgets the intertwining proof. -/
@[simp]
theorem invariantsEquivContIntertwiningMap_symm_apply (f : ContIntertwiningMap π ρ) :
    ((invariantsEquivContIntertwiningMap π ρ).symm f : V →L[𝕜] W) = f.toContinuousLinearMap :=
  (rfl)

end Invariants

section Character

section

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

/-- **The Hom representation is Mathlib's `Representation.linHom`, transported along
`LinearMap.toContinuousLinearMap`.** In finite dimension every linear map is continuous, and the
resulting identification of `V →ₗ[𝕜] W` with `V →L[𝕜] W` conjugates the algebraic conjugation
action into the one built here. -/
theorem conj_linHom (g : G) :
    (LinearMap.toContinuousLinearMap : (V →ₗ[𝕜] W) ≃ₗ[𝕜] V →L[𝕜] W).conj
        (Representation.linHom π.toRepresentation ρ.toRepresentation g)
      = ((linHom π ρ g : (V →L[𝕜] W) →L[𝕜] V →L[𝕜] W) : (V →L[𝕜] W) →ₗ[𝕜] V →L[𝕜] W) := by
  ext T v
  simp only [ContinuousLinearMap.coe_coe, linHom_apply_apply]
  simp [LinearEquiv.conj_apply, ContRepresentation.toMonoidHom_apply]

end

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)

/-- **The character of the Hom representation is `χ_π(g⁻¹) · χ_ρ(g)`.** The trace is unchanged by
transporting along `LinearMap.toContinuousLinearMap`, so this is Mathlib's
`Representation.char_linHom` read on the operator space. -/
theorem character_linHom (hπ : Continuous π) (hρ : Continuous ρ) (g : G) :
    character (linHom π ρ) (continuous_linHom π ρ hπ hρ) g
      = character π hπ g⁻¹ * character ρ hρ g := by
  have h : character (linHom π ρ) (continuous_linHom π ρ hπ hρ) g
      = (Representation.linHom π.toRepresentation ρ.toRepresentation).character g := by
    rw [character_apply, ← conj_linHom π ρ g, LinearMap.trace_conj', Representation.character]
  rw [h, Representation.char_linHom, coe_character, coe_character]

end Character

section Irreducible

variable {𝕜 G H V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜]
  [Group G] [Group H] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [FiniteDimensional 𝕜 W]

/-- The two-sided action on continuous linear maps is irreducible for finite-dimensional
irreducible source and target representations over an algebraically closed field. Neither
unitarity nor compactness of the groups is needed. -/
theorem isIrreducible_biLinHom (π : ContRepresentation 𝕜 H V)
    (ρ : ContRepresentation 𝕜 G W) (hπ : π.toRepresentation.IsIrreducible)
    (hρ : ρ.toRepresentation.IsIrreducible) :
    (biLinHom π ρ).toRepresentation.IsIrreducible := by
  apply Representation.isIrreducible_of_linearEquiv
    (LinearMap.toContinuousLinearMap : (V →ₗ[𝕜] W) ≃ₗ[𝕜] V →L[𝕜] W)
    (ρ := Representation.linHom
      (π.toRepresentation.comp (MonoidHom.snd G H))
      (ρ.toRepresentation.comp (MonoidHom.fst G H)))
  · intro p T
    ext v
    simp [Representation.linHom_apply, ContRepresentation.toMonoidHom_apply]
  · exact Representation.isIrreducible_linHom_comp_snd_comp_fst _ _ hπ hρ

end Irreducible

end ContRepresentation

/-! ### Composition with an intertwining map -/

namespace ContIntertwiningMap

open ContRepresentation

variable {𝕜 G V E F : Type*} [NontriviallyNormedField 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (σ : ContRepresentation 𝕜 G V) {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}

/-- **Composition with an intertwining map.** For `T : π →ⁱL ρ`, composition `S ↦ T ∘ S` on the
operators out of `V` intertwines the Hom representations `linHom σ π` and `linHom σ ρ`. On their
invariants, `(T.compLinHom σ).mapInvariants` sends an intertwiner `σ →ⁱL π` to its composite with
`T`: this is the action of `T` on the multiplicity spaces of `σ`. -/
noncomputable def compLinHom (T : π →ⁱL ρ) : linHom σ π →ⁱL linHom σ ρ where
  toContinuousLinearMap := ContinuousLinearMap.compL 𝕜 V E F T.toContinuousLinearMap
  isIntertwining' g := by
    ext S v
    simp [toContinuousLinearMap_apply, T.isIntertwining]

/-- Composition with `T` sends an operator `S` to `T ∘ S`. -/
@[simp]
theorem compLinHom_apply (T : π →ⁱL ρ) (S : V →L[𝕜] E) :
    T.compLinHom σ S = T.toContinuousLinearMap ∘L S :=
  (rfl)

/-- On multiplicity spaces, composition with `T` sends an intertwiner `S` to `T ∘ S`. -/
@[simp]
theorem coe_mapInvariants_compLinHom_apply (T : π →ⁱL ρ) (S : (linHom σ π).invariants) :
    ((T.compLinHom σ).mapInvariants S : V →L[𝕜] F) = T.toContinuousLinearMap ∘L S :=
  (rfl)

variable {X : Type*} [TopologicalSpace X]

/-- The action on multiplicity spaces depends continuously on the operator: a family of
intertwining maps continuous on `s` for the operator topology acts on the multiplicity spaces of
`σ` by a family continuous on `s`. -/
theorem _root_.ContinuousOn.mapInvariants_compLinHom {A : X → π →ⁱL ρ} {s : Set X}
    (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) s) :
    ContinuousOn (fun x ↦ ((A x).compLinHom σ).mapInvariants) s := by
  -- Followed by the inclusion of the target invariants, which induces the operator topology, the
  -- action is composition with `A x` restricted to the source invariants.
  rw [(ContinuousLinearMap.isInducing_postcomp (linHom σ ρ).invariants.subtypeL
    Topology.IsInducing.subtypeVal).continuousOn_iff]
  exact ((ContinuousLinearMap.precomp (V →L[𝕜] F)
    (linHom σ π).invariants.subtypeL).continuous.comp
      (ContinuousLinearMap.compL 𝕜 V E F).continuous).comp_continuousOn hA

/-- The action on multiplicity spaces of a family of intertwining maps, continuous for the operator
topology, is continuous. -/
theorem _root_.Continuous.mapInvariants_compLinHom {A : X → π →ⁱL ρ}
    (hA : Continuous fun x ↦ (A x).toContinuousLinearMap) :
    Continuous fun x ↦ ((A x).compLinHom σ).mapInvariants :=
  continuousOn_univ.mp (hA.continuousOn.mapInvariants_compLinHom σ)

end ContIntertwiningMap
