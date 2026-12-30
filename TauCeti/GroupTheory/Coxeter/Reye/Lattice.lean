/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Reye.ModTwo
public import TauCeti.LinearAlgebra.BilinearForm.Enriques.IsotropicTenSequence
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# The T246 Coxeter group as the reflection group of the Reye lattice

Let `s` be an isotropic 10-sequence for a `ℤ`-valued bilinear form `B` on `M`
(`LinearMap.BilinForm.IsotropicTenSequence`), with roots `β₀, …, β₉` of square `-2` and Reye
lattice `R = ℤβ₀ ⊕ ⋯ ⊕ ℤβ₉`. The reflection of `R` in the root `βᵢ` is

`sᵢ(x) = x + (x · βᵢ) βᵢ`

(`LinearMap.BilinForm.IsotropicTenSequence.reyeReflection`), and the *reflection group* `W` of the
Reye lattice is the subgroup of the linear automorphisms of `R` that these ten reflections generate
(`LinearMap.BilinForm.IsotropicTenSequence.reyeReflectionGroup`).

This file identifies `W` with the abstract Coxeter group `TauCeti.reyeDiagram.Group` of the T246
diagram. In the basis `β` the intersection matrix is `-A`, where `A` is the integral Gram matrix
`TauCeti.reyeDiagram.integralGramMatrix`, with `2` on the diagonal and `-1` on the edges; and `A` is
twice the canonical form of the Coxeter matrix. So the reflection `sᵢ` is, in `β`-coordinates, the
`i`-th generator `x ↦ x - (∑ⱼ xⱼ Aᵢⱼ) eᵢ` of the integral realization
`CoxeterSystem.reflectionRepresentation` of the Coxeter system, which is faithful by Tits' theorem.
Transporting it along the basis `β` gives the action
`LinearMap.BilinForm.IsotropicTenSequence.reyeAction` of the T246 Coxeter group on `R` in which the
simple generator `sᵢ` acts by the reflection in `βᵢ`. It is injective, its image is `W`, and every
element acts by an isometry of the intersection form; so the generator-to-reflection map is an
isomorphism `reyeDiagram.Group ≃* W`
(`LinearMap.BilinForm.IsotropicTenSequence.reyeActionEquiv`).

No definiteness of the form is used (the T246 group is infinite and the form indefinite): the
faithfulness is Tits' theorem for the geometric representation, which holds for every Coxeter
system. As in `IsotropicTenSequence`, no symmetry or nondegeneracy of `B` is assumed: the pairings
of the roots are known in both orders.

The Reye lattice has index two in the lattice `L` spanned by `f₁, …, f₁₀` and `δ`, which is the
whole numerical lattice in the geometric application, and `2L ⊆ R`. The reflections of `L` in the
same roots satisfy the Coxeter relations, because they do on `R`, so the action extends to
`L` (`LinearMap.BilinForm.IsotropicTenSequence.latticeAction`), again faithfully and by
isometries. Since `2L ⊆ R`, a linear map from `L` to a torsion-free module, in particular an
endomorphism of the free module `L`, is determined by its restriction to `R`
(`LinearMap.BilinForm.IsotropicTenSequence.ext_reyeLattice`), so this extension is unique.

## Main definitions

* `LinearMap.BilinForm.IsotropicTenSequence.reyeReflection`: the reflection of `R` in `βᵢ`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeReflectionGroup`: the reflection group `W`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeAction`: the action of the T246 Coxeter group on
  `R` by reflections.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeActionEquiv`: the isomorphism of the T246 Coxeter
  group with `W`.
* `LinearMap.BilinForm.IsotropicTenSequence.latticeReflection`,
  `LinearMap.BilinForm.IsotropicTenSequence.latticeAction`: the reflections of `L` in the roots and
  the action of the T246 Coxeter group on `L`.

## Main results

* `LinearMap.BilinForm.IsotropicTenSequence.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix`:
  `βᵢ · βⱼ = -Aᵢⱼ`, and `algebraMap_apply_reyeRoot_reyeRoot`: after extending scalars to `ℝ` the
  intersection matrix of the roots is `-2` times the canonical form of the T246 Coxeter matrix.
* `LinearMap.BilinForm.IsotropicTenSequence.restrict_reyeLattice`: the intersection form on `R` is
  the negative of the form of `A` in the basis `β`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeAction_simple`: the generator `sᵢ` acts by the
  reflection in `βᵢ`, and `repr_reyeAction`: in `β`-coordinates the action is the integral
  realization of the Coxeter system.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeAction_injective`: the action is faithful.
* `LinearMap.BilinForm.IsotropicTenSequence.range_reyeAction`: its image is `W`.
* `LinearMap.BilinForm.IsotropicTenSequence.pos_or_neg_repr_reyeAction_reyeBasis`: every root
  `w(βᵢ)` of `W` has all its `β`-coordinates `≥ 0` or all `≤ 0`, so no vector of mixed sign is a
  root (`LinearMap.BilinForm.IsotropicTenSequence.reyeAction_reyeBasis_ne_of_repr_pos_of_repr_neg`),
  and `LinearMap.BilinForm.IsotropicTenSequence.notMem_reyeReflectionGroup_of_repr_pos_of_repr_neg`:
  an automorphism sending some `βᵢ` to a vector of mixed sign is not in `W`.
* `LinearMap.BilinForm.IsotropicTenSequence.reyeReflectionGroup_le_isometryGroup`: `W` consists of
  isometries of the intersection form on `R`.
* `LinearMap.BilinForm.IsotropicTenSequence.latticeAction_inclusion` and
  `LinearMap.BilinForm.IsotropicTenSequence.eq_latticeAction_iff`: the action on `L` extends the
  action on `R`, and is its only extension.
* `LinearMap.BilinForm.IsotropicTenSequence.latticeAction_injective` and
  `LinearMap.BilinForm.IsotropicTenSequence.latticeAction_mem_isometryGroup`: the action on `L` is
  faithful and by isometries.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2.
* C. Peters, H. Sterk, *On K3 double planes covering Enriques surfaces*, Math. Ann. 376 (2020),
  1599–1628, Appendix A.2, Lemma A.5.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 5.4, Corollary
  (faithfulness of the geometric representation).
-/

public section

open Module Submodule TauCeti

namespace LinearMap.BilinForm.IsotropicTenSequence

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M} (s : IsotropicTenSequence B)

/-! ### The intersection matrix of the roots and the T246 Coxeter matrix -/

/-- **The intersection matrix of the roots is the negative of the integral Gram matrix of the T246
diagram**: `βᵢ · βⱼ = -Aᵢⱼ`, where `A` has `2` on the diagonal, `-1` on the edges and `0`
elsewhere. -/
theorem apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix (i j : Fin 10) :
    B (s.reyeRoot i) (s.reyeRoot j) = -reyeDiagram.integralGramMatrix i j := by
  rw [apply_reyeRoot_reyeRoot, CoxeterMatrix.integralGramMatrix_apply]
  revert i j
  decide

/-- **The real comparison**: after extending scalars to `ℝ`, the intersection matrix of the roots
is `-2` times the canonical bilinear form of the T246 Coxeter matrix on the simple roots. -/
theorem algebraMap_apply_reyeRoot_reyeRoot (i j : Fin 10) :
    algebraMap ℤ ℝ (B (s.reyeRoot i) (s.reyeRoot j)) =
      -(2 * reyeDiagram.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)) := by
  rw [apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix, map_neg,
    algebraMap_integralGramMatrix_reyeDiagram]

/-- **The intersection form on the Reye lattice** is the negative of the form of the integral Gram
matrix of the T246 diagram in the basis `β₀, …, β₉`. -/
theorem restrict_reyeLattice :
    B.restrict s.reyeLattice = -Matrix.toBilin s.reyeBasis reyeDiagram.integralGramMatrix := by
  refine LinearMap.BilinForm.ext_basis s.reyeBasis fun i j ↦ ?_
  simp [s.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix, Finsupp.single_apply]

/-- The pairing of two vectors of the Reye lattice, through the form of the integral Gram matrix of
the T246 diagram. -/
private theorem apply_coe_eq_neg_toBilin (x y : s.reyeLattice) :
    B x y = -Matrix.toBilin s.reyeBasis reyeDiagram.integralGramMatrix x y := by
  simpa using LinearMap.congr_fun₂ s.restrict_reyeLattice x y

/-! ### The reflections in the roots -/

/-- The pairing with `-βᵢ` takes the value `2` on `βᵢ`, so it defines the reflection in `βᵢ`. -/
theorem neg_flip_restrict_reyeBasis_self (i : Fin 10) :
    (-(B.restrict s.reyeLattice).flip (s.reyeBasis i)) (s.reyeBasis i) = 2 := by
  simp [s.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix]

/-- **The reflection of the Reye lattice in the root `βᵢ`**: `x ↦ x + (x · βᵢ) βᵢ`
(`LinearMap.BilinForm.IsotropicTenSequence.coe_reyeReflection_apply`). It is Mathlib's
`Module.reflection` in `βᵢ` along the pairing with `-βᵢ`. -/
noncomputable def reyeReflection (i : Fin 10) : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice :=
  Module.reflection (s.neg_flip_restrict_reyeBasis_self i)

/-- The reflection in `βᵢ` is Mathlib's `Module.reflection` in `βᵢ` along the pairing with `-βᵢ`. -/
theorem reyeReflection_def (i : Fin 10) :
    s.reyeReflection i = Module.reflection (s.neg_flip_restrict_reyeBasis_self i) := by
  rw [reyeReflection]

/-- **The reflection formula** `sᵢ(x) = x + (x · βᵢ) βᵢ`. -/
@[simp]
theorem coe_reyeReflection_apply (i : Fin 10) (x : s.reyeLattice) :
    (s.reyeReflection i x : M) = x + B x (s.reyeRoot i) • s.reyeRoot i := by
  simp [reyeReflection, Module.reflection_apply]

/-- **The reflections on the basis of roots**: `sᵢ(βⱼ) = βⱼ - Aᵢⱼ βᵢ`, where `A` is the integral
Gram matrix of the T246 diagram. -/
theorem reyeReflection_reyeBasis (i j : Fin 10) :
    s.reyeReflection i (s.reyeBasis j) =
      s.reyeBasis j - reyeDiagram.integralGramMatrix i j • s.reyeBasis i := by
  refine Subtype.ext ?_
  simp [s.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix,
    reyeDiagram.isSymm_integralGramMatrix.apply i j, sub_eq_add_neg]

/-- The reflection in `βᵢ` negates `βᵢ`. -/
@[simp]
theorem reyeReflection_reyeBasis_self (i : Fin 10) :
    s.reyeReflection i (s.reyeBasis i) = -s.reyeBasis i :=
  Module.reflection_apply_self _

/-- The reflection in `βᵢ` is an involution. -/
@[simp]
theorem reyeReflection_mul_self (i : Fin 10) : s.reyeReflection i * s.reyeReflection i = 1 :=
  mul_eq_one_iff_eq_inv.2 (Module.reflection_inv _).symm

/-- **The reflection group of the Reye lattice**: the subgroup `W` of the linear automorphisms of
`R` generated by the reflections in the ten roots `β₀, …, β₉`. -/
noncomputable def reyeReflectionGroup : Subgroup (s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) :=
  Subgroup.closure (Set.range s.reyeReflection)

/-- `W` is generated by the reflections in the roots. -/
theorem reyeReflectionGroup_def :
    s.reyeReflectionGroup = Subgroup.closure (Set.range s.reyeReflection) :=
  (rfl)

/-- Each reflection in a root lies in `W`. -/
theorem reyeReflection_mem_reyeReflectionGroup (i : Fin 10) :
    s.reyeReflection i ∈ s.reyeReflectionGroup :=
  Subgroup.subset_closure ⟨i, rfl⟩

/-! ### The action of the T246 Coxeter group -/

/-- In the coordinates of the basis `β`, the pairing with `-βᵢ` is the `i`-th row of the integral
Gram matrix of the T246 diagram. -/
private theorem linearCombination_integralGramMatrix_repr (i : Fin 10) (x : s.reyeLattice) :
    Finsupp.linearCombination ℤ (reyeDiagram.integralGramMatrix i) (s.reyeBasis.repr x) =
      -(B.restrict s.reyeLattice).flip (s.reyeBasis i) x := by
  have h := LinearMap.congr_fun (s.reyeBasis.ext (f₁ :=
    Finsupp.linearCombination ℤ (reyeDiagram.integralGramMatrix i) ∘ₗ
      (s.reyeBasis.repr : s.reyeLattice →ₗ[ℤ] Fin 10 →₀ ℤ))
    (f₂ := -(B.restrict s.reyeLattice).flip (s.reyeBasis i)) fun j ↦ by
      simp [s.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix,
        (CoxeterMatrix.isSymm_integralGramMatrix reyeDiagram).apply i j]) x
  simpa using h

/-- **The action of the T246 Coxeter group on the Reye lattice**: the integral realization
`CoxeterSystem.reflectionRepresentation` of the Coxeter system, transported along the basis
`β₀, …, β₉`. The simple generator `sᵢ` acts by the reflection in `βᵢ`
(`LinearMap.BilinForm.IsotropicTenSequence.reyeAction_simple`). -/
noncomputable def reyeAction : reyeDiagram.Group →* (s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ s.reyeLattice).toMonoidHom.comp
    (reyeDiagram.toCoxeterSystem.reflectionRepresentationOfBasis (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram s.reyeBasis).asGroupHom

/-- **In the coordinates of the basis `β`, the action is the integral realization** of the T246
Coxeter system, the reflection representation of its integral Gram matrix. -/
@[simp]
theorem repr_reyeAction (w : reyeDiagram.Group) (x : s.reyeLattice) :
    s.reyeBasis.repr (s.reyeAction w x) =
      reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
        algebraMap_integralGramMatrix_reyeDiagram w (s.reyeBasis.repr x) := by
  simp [reyeAction, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Representation.asGroupHom_apply]

/-- **The generator formula**: the simple generator `sᵢ` of the T246 Coxeter group acts on the Reye
lattice by the reflection in `βᵢ`. -/
@[simp]
theorem reyeAction_simple (i : Fin 10) :
    s.reyeAction (reyeDiagram.simple i) = s.reyeReflection i := by
  refine LinearEquiv.ext fun x ↦ s.reyeBasis.repr.injective ?_
  rw [repr_reyeAction, ← CoxeterMatrix.toCoxeterSystem_simple,
    CoxeterSystem.reflectionRepresentation_simple_apply, linearCombination_integralGramMatrix_repr,
    reyeReflection, Module.reflection_apply]
  simp [sub_eq_add_neg]

/-- **The action of the T246 Coxeter group on the Reye lattice is faithful**, by Tits' theorem for
the geometric representation. -/
theorem reyeAction_injective : Function.Injective s.reyeAction := by
  intro v w h
  refine reyeDiagram.toCoxeterSystem.reflectionRepresentationOfBasis_injective
    (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram s.reyeBasis ?_
  refine LinearMap.ext fun x ↦ s.reyeBasis.repr.injective ?_
  rw [CoxeterSystem.repr_reflectionRepresentationOfBasis,
    CoxeterSystem.repr_reflectionRepresentationOfBasis, ← repr_reyeAction, ← repr_reyeAction, h]

/-- **The image of the T246 Coxeter group is the reflection group** `W` of the Reye lattice. -/
theorem range_reyeAction : s.reyeAction.range = s.reyeReflectionGroup := by
  rw [reyeDiagram.toCoxeterSystem.range_eq_closure_range_comp_simple, reyeReflectionGroup_def]
  congr 2
  funext i
  simp

/-- An element of the Reye lattice's reflection group comes from the T246 Coxeter group. -/
theorem mem_reyeReflectionGroup_iff {g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice} :
    g ∈ s.reyeReflectionGroup ↔ ∃ w, s.reyeAction w = g := by
  rw [← range_reyeAction, MonoidHom.mem_range]

/-- **Every root of the reflection group `W` is positive or negative**: the coordinates of `w(βᵢ)`
in the basis of roots `β` are all `≥ 0` or all `≤ 0` (and not all zero). -/
theorem pos_or_neg_repr_reyeAction_reyeBasis (w : reyeDiagram.Group) (i : Fin 10) :
    0 < s.reyeBasis.repr (s.reyeAction w (s.reyeBasis i)) ∨
      s.reyeBasis.repr (s.reyeAction w (s.reyeBasis i)) < 0 := by
  rw [repr_reyeAction, Basis.repr_self]
  exact reyeDiagram.toCoxeterSystem.pos_or_neg_of_mem_reflectionRoots _ _
    (fun a b h ↦ by simpa using (Int.cast_strictMono h : (a : ℝ) < b))
    ((reyeDiagram.toCoxeterSystem.mem_reflectionRoots _ _).2 ⟨w, i, rfl⟩)

/-- **No root of `W` has coordinates of both signs**: a vector of the Reye lattice with a positive
and a negative coordinate in the basis `β` is not of the form `w(βᵢ)`. -/
theorem reyeAction_reyeBasis_ne_of_repr_pos_of_repr_neg {x : s.reyeLattice} {j k : Fin 10}
    (hj : 0 < s.reyeBasis.repr x j) (hk : s.reyeBasis.repr x k < 0) (w : reyeDiagram.Group)
    (i : Fin 10) : s.reyeAction w (s.reyeBasis i) ≠ x := by
  rintro rfl
  rcases s.pos_or_neg_repr_reyeAction_reyeBasis w i with h | h
  · exact hk.not_ge (Finsupp.le_def.1 h.le k)
  · exact hj.not_ge (Finsupp.le_def.1 h.le j)

/-- **A criterion for not lying in `W`**: an automorphism of the Reye lattice sending some root
`βᵢ` to a vector with a positive and a negative coordinate in the basis `β` is not in `W`. -/
theorem notMem_reyeReflectionGroup_of_repr_pos_of_repr_neg
    {g : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice} {i j k : Fin 10}
    (hj : 0 < s.reyeBasis.repr (g (s.reyeBasis i)) j)
    (hk : s.reyeBasis.repr (g (s.reyeBasis i)) k < 0) :
    g ∉ s.reyeReflectionGroup := by
  rw [mem_reyeReflectionGroup_iff]
  rintro ⟨w, rfl⟩
  exact s.reyeAction_reyeBasis_ne_of_repr_pos_of_repr_neg hj hk w i rfl

/-- The T246 Coxeter group acts on the Reye lattice by isometries of the intersection form. -/
@[simp]
theorem apply_reyeAction_reyeAction (w : reyeDiagram.Group) (x y : s.reyeLattice) :
    B (s.reyeAction w x) (s.reyeAction w y) = B x y := by
  rw [apply_coe_eq_neg_toBilin, apply_coe_eq_neg_toBilin, neg_inj]
  exact reyeDiagram.toCoxeterSystem.toBilin_reflectionRepresentationOfBasis
    (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram s.reyeBasis w x y

/-- **The reflection group of the Reye lattice consists of isometries** of the intersection
form. -/
theorem reyeReflectionGroup_le_isometryGroup :
    s.reyeReflectionGroup ≤ (B.restrict s.reyeLattice).isometryGroup := by
  rintro g hg
  obtain ⟨w, rfl⟩ := s.mem_reyeReflectionGroup_iff.1 hg
  exact LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by simp

/-- Each reflection in a root is an isometry of the intersection form on the Reye lattice. -/
theorem reyeReflection_mem_isometryGroup (i : Fin 10) :
    s.reyeReflection i ∈ (B.restrict s.reyeLattice).isometryGroup :=
  s.reyeReflectionGroup_le_isometryGroup (s.reyeReflection_mem_reyeReflectionGroup i)

/-- **The T246 Coxeter group is isomorphic to the reflection group of the Reye lattice**, by the
isomorphism sending the simple generator `sᵢ` to the reflection in `βᵢ`
(`LinearMap.BilinForm.IsotropicTenSequence.reyeActionEquiv_simple`). -/
noncomputable def reyeActionEquiv : reyeDiagram.Group ≃* s.reyeReflectionGroup :=
  (MonoidHom.ofInjective s.reyeAction_injective).trans (MulEquiv.subgroupCongr s.range_reyeAction)

/-- The isomorphism `reyeActionEquiv` is the action `reyeAction`. -/
@[simp]
theorem coe_reyeActionEquiv_apply (w : reyeDiagram.Group) :
    (s.reyeActionEquiv w : s.reyeLattice ≃ₗ[ℤ] s.reyeLattice) = s.reyeAction w :=
  (rfl)

/-- The isomorphism `reyeActionEquiv` sends the simple generator `sᵢ` to the reflection in
`βᵢ`. -/
theorem reyeActionEquiv_simple (i : Fin 10) :
    s.reyeActionEquiv (reyeDiagram.simple i) =
      ⟨s.reyeReflection i, s.reyeReflection_mem_reyeReflectionGroup i⟩ :=
  Subtype.ext (by simp)

/-! ### Extension to the lattice of the sequence

The Reye lattice has index two in the lattice `L` spanned by `f₁, …, f₁₀` and `δ`, and `2L ⊆ R`.
Since `2L ⊆ R`, a linear map from `L` to a torsion-free module, in particular an endomorphism of
the free module `L`, is determined by its restriction to `R`; so the action of the T246 Coxeter
group on `R` extends in at most one way to `L`. It does extend, by the reflections
`x ↦ x + (x · βᵢ) βᵢ` of `L` in the same roots. -/

/-- The inclusion of the Reye lattice into the lattice spanned by the sequence. -/
private abbrev ι : s.reyeLattice →ₗ[ℤ] s.lattice := Submodule.inclusion s.reyeLattice_le_lattice

/-- Twice a vector of the lattice spanned by the sequence, as a vector of the Reye lattice. -/
private def twice (z : s.lattice) : s.reyeLattice :=
  ⟨(2 : ℤ) • z, s.two_smul_mem_reyeLattice z.property⟩

private theorem ι_twice (z : s.lattice) : s.ι (s.twice z) = (2 : ℤ) • z :=
  Subtype.ext (by simp [twice])

/-- **A linear map on the lattice spanned by the sequence is determined by its restriction to the
Reye lattice**, when its target has no `ℤ`-torsion: `2x` lies in the Reye lattice for every `x`. -/
theorem ext_reyeLattice {N : Type*} [AddCommGroup N] [Module.IsTorsionFree ℤ N]
    {f g : s.lattice →ₗ[ℤ] N}
    (h : f ∘ₗ Submodule.inclusion s.reyeLattice_le_lattice =
      g ∘ₗ Submodule.inclusion s.reyeLattice_le_lattice) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  have hx := LinearMap.congr_fun h (s.twice x)
  simp only [LinearMap.comp_apply, s.ι_twice, map_smul] at hx
  rw [← sub_eq_zero, ← smul_right_inj (two_ne_zero (α := ℤ)), smul_sub, hx, sub_self, smul_zero]

private theorem neg_flip_restrict_lattice_self (i : Fin 10) :
    (-(B.restrict s.lattice).flip ⟨s.reyeRoot i, s.reyeRoot_mem_lattice i⟩)
      ⟨s.reyeRoot i, s.reyeRoot_mem_lattice i⟩ = 2 := by
  simp [s.apply_reyeRoot_reyeRoot_eq_neg_integralGramMatrix]

/-- **The reflection of the lattice spanned by the sequence in the root `βᵢ`**:
`x ↦ x + (x · βᵢ) βᵢ` (`LinearMap.BilinForm.IsotropicTenSequence.coe_latticeReflection_apply`).
It restricts to the reflection `reyeReflection i` of the Reye lattice
(`LinearMap.BilinForm.IsotropicTenSequence.latticeReflection_inclusion`). -/
noncomputable def latticeReflection (i : Fin 10) : s.lattice ≃ₗ[ℤ] s.lattice :=
  Module.reflection (s.neg_flip_restrict_lattice_self i)

/-- The reflection formula `sᵢ(x) = x + (x · βᵢ) βᵢ` on the lattice spanned by the sequence. -/
@[simp]
theorem coe_latticeReflection_apply (i : Fin 10) (x : s.lattice) :
    (s.latticeReflection i x : M) = x + B x (s.reyeRoot i) • s.reyeRoot i := by
  simp [latticeReflection, Module.reflection_apply]

/-- The reflection in `βᵢ` negates `βᵢ`. -/
@[simp]
theorem latticeReflection_self (i : Fin 10) :
    s.latticeReflection i ⟨s.reyeRoot i, s.reyeRoot_mem_lattice i⟩ =
      -⟨s.reyeRoot i, s.reyeRoot_mem_lattice i⟩ :=
  Module.reflection_apply_self _

/-- The reflection in `βᵢ` is an involution. -/
@[simp]
theorem latticeReflection_mul_self (i : Fin 10) :
    s.latticeReflection i * s.latticeReflection i = 1 :=
  mul_eq_one_iff_eq_inv.2 (Module.reflection_inv _).symm

/-- The reflection of the lattice in `βᵢ` restricts to the reflection of the Reye lattice. -/
@[simp]
theorem latticeReflection_inclusion (i : Fin 10) (x : s.reyeLattice) :
    s.latticeReflection i (Submodule.inclusion s.reyeLattice_le_lattice x) =
      Submodule.inclusion s.reyeLattice_le_lattice (s.reyeReflection i x) :=
  Subtype.ext (by simp)

/-- The reflections of the lattice spanned by the sequence satisfy the Coxeter relations of the
T246 diagram, because they restrict to those of the Reye lattice, which do. -/
theorem isLiftable_latticeReflection : reyeDiagram.IsLiftable s.latticeReflection := by
  intro i j
  have hpow (n : ℕ) (x : s.reyeLattice) :
      ((s.latticeReflection i * s.latticeReflection j) ^ n) (s.ι x) =
        s.ι (((s.reyeReflection i * s.reyeReflection j) ^ n) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, mul_apply_eq_comp, latticeReflection_inclusion, ih]
  have hR : (s.reyeReflection i * s.reyeReflection j) ^ reyeDiagram i j = 1 := by
    simpa [CoxeterMatrix.toCoxeterSystem_simple] using
      congrArg s.reyeAction (reyeDiagram.toCoxeterSystem.simple_mul_simple_pow i j)
  refine LinearEquiv.toLinearMap_injective (s.ext_reyeLattice (LinearMap.ext fun x ↦ ?_))
  simp [hpow, hR]

/-- **The action of the T246 Coxeter group on the lattice spanned by the sequence**, in which the
simple generator `sᵢ` acts by the reflection in `βᵢ`. It extends the action on the Reye lattice
(`LinearMap.BilinForm.IsotropicTenSequence.latticeAction_inclusion`), and is the only such extension
(`LinearMap.BilinForm.IsotropicTenSequence.eq_latticeAction_iff`). -/
noncomputable def latticeAction : reyeDiagram.Group →* (s.lattice ≃ₗ[ℤ] s.lattice) :=
  reyeDiagram.toCoxeterSystem.lift ⟨_, s.isLiftable_latticeReflection⟩

/-- The simple generator `sᵢ` acts on the lattice spanned by the sequence by the reflection in
`βᵢ`. -/
@[simp]
theorem latticeAction_simple (i : Fin 10) :
    s.latticeAction (reyeDiagram.simple i) = s.latticeReflection i := by
  rw [← CoxeterMatrix.toCoxeterSystem_simple]
  exact reyeDiagram.toCoxeterSystem.lift_apply_simple s.isLiftable_latticeReflection i

/-- **The action on the lattice spanned by the sequence extends the action on the Reye lattice.** -/
@[simp]
theorem latticeAction_inclusion (w : reyeDiagram.Group) (x : s.reyeLattice) :
    s.latticeAction w (Submodule.inclusion s.reyeLattice_le_lattice x) =
      Submodule.inclusion s.reyeLattice_le_lattice (s.reyeAction w x) := by
  induction w using reyeDiagram.toCoxeterSystem.simple_induction generalizing x with
  | simple i =>
    rw [CoxeterMatrix.toCoxeterSystem_simple, latticeAction_simple, reyeAction_simple,
      latticeReflection_inclusion]
  | one => simp
  | mul v w hv hw => simp only [map_mul, mul_apply_eq_comp, hw, hv]

/-- **The extension of the action to the lattice spanned by the sequence is unique**: an
automorphism of the lattice is the action of `w` exactly when it restricts to the action of `w` on
the Reye lattice. -/
theorem eq_latticeAction_iff {g : s.lattice ≃ₗ[ℤ] s.lattice} {w : reyeDiagram.Group} :
    g = s.latticeAction w ↔ ∀ x : s.reyeLattice,
      g (Submodule.inclusion s.reyeLattice_le_lattice x) =
        Submodule.inclusion s.reyeLattice_le_lattice (s.reyeAction w x) := by
  refine ⟨fun h x ↦ h ▸ s.latticeAction_inclusion w x, fun h ↦ ?_⟩
  refine LinearEquiv.toLinearMap_injective (s.ext_reyeLattice (LinearMap.ext fun x ↦ ?_))
  simp [h]

/-- The action of the T246 Coxeter group on the lattice spanned by the sequence is faithful. -/
theorem latticeAction_injective : Function.Injective s.latticeAction := by
  intro v w h
  refine s.reyeAction_injective (LinearEquiv.ext fun x ↦
    Submodule.inclusion_injective s.reyeLattice_le_lattice ?_)
  rw [← latticeAction_inclusion, ← latticeAction_inclusion, h]

/-- **The T246 Coxeter group acts on the lattice spanned by the sequence by isometries** of the
intersection form. Twice every vector lies in the Reye lattice, where the action is isometric. -/
@[simp]
theorem apply_latticeAction_latticeAction (w : reyeDiagram.Group) (x y : s.lattice) :
    B (s.latticeAction w x) (s.latticeAction w y) = B x y := by
  have h2 (z : s.lattice) :
      (2 : ℤ) • (s.latticeAction w z : M) = s.reyeAction w (s.twice z) := by
    rw [← Submodule.coe_smul, ← map_smul, ← s.ι_twice, latticeAction_inclusion,
      Submodule.coe_inclusion]
  have h := s.apply_reyeAction_reyeAction w (s.twice x) (s.twice y)
  rw [← h2, ← h2] at h
  simp only [twice, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  omega

/-- The action of the T246 Coxeter group on the lattice spanned by the sequence is by isometries
of the intersection form restricted to it. -/
theorem latticeAction_mem_isometryGroup (w : reyeDiagram.Group) :
    s.latticeAction w ∈ (B.restrict s.lattice).isometryGroup :=
  LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by simp

end LinearMap.BilinForm.IsotropicTenSequence
