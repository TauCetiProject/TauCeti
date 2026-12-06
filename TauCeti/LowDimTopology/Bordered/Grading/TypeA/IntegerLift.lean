/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Integer lifts of the gradings of type `A` modules

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group `G` with
a distinguished central element `λ`, and their type `A` modules by `G`-sets `S`
(`TauCeti.UngradedAInfinityRightModule.IsGraded`, with `l = λ⁻¹` the degree of the
differentials). An **integer lift** of such a grading is a homomorphism `φ : G → ℤ` with
`φ(l) = 1`, together with a map `ψ : S → ℤ` compatible with the action, `ψ(g · s) = ψ(s) - φ(g)`.
It turns the gradings into `ℤ`-gradings: the degree-`k` piece of the algebra is the sum of the
pieces `Ag g` with `φ(g) = k`, and that of the module is the sum of the pieces `Mg s` with
`ψ(s) = k` (`TauCeti.coarsenGrading`).

The bordered gradings are homological: the differentials have degree `l = λ⁻¹`, and the operation
`m_{n+1}` has degree `λ^{n-1}`. Since `φ(λ) = -1`, the lifted degrees are cohomological: `m_{n+1}`
has lifted degree `1 - n`, and the lifted module degree of an element is minus its Maslov degree
read off `λ`. So a graded type `A` module is integer graded, in the sense of the `ℤ`-graded
`A∞` modules of `TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded`, by the lifted
gradings (`TauCeti.UngradedAInfinityRightModule.IsGraded.isIntGraded_coarsenGrading`).

Over a ring of characteristic two, when the grading of a nonunital DG algebra structure on the
algebra is contained in the lifted grading of the algebra (for instance equal to it) and the
grading of the module is an internal direct sum, the module therefore
becomes a `ℤ`-graded right `A∞` module of the general theory
(`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule`), with the same operations
and with the lifted grading. This is its `ℤ`-cochain specialization: an integer grading is used
only once such a lift is supplied, and the grading-set version remains the primary one.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule`: in characteristic two,
  a graded type `A` module with an integer lift of its grading, as a `ℤ`-graded right `A∞`
  module.

## Main results

* `TauCeti.UngradedAInfinityRightModule.IsGraded.isIntGraded_coarsenGrading`: a graded type `A`
  module is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_m` and
  `TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_grading_piece`: the
  operations and the grading of the `ℤ`-graded module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of `A∞` modules by `G`-sets) and §3.3 (the grading group of the bordered algebras and
  its central element `λ`).
-/

public section

namespace TauCeti

namespace UngradedAInfinityRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {G : Type*} [Group G] {S : Type*} [MulAction G S] {Ag : G → Submodule R A}
  {Mg : S → Submodule R M} {d : A →ₗ[R] A} {l : G} {Mm : UngradedAInfinityRightModule d M}

namespace IsGraded

/-- The lift of the degree `(g₁ ⋯ gₙ)⁻¹ · l^{n-1} · s` of `m_{n+1}(m, a₁, …, aₙ)` is
`ψ(s) + φ(g₁) + ⋯ + φ(gₙ) + 1 - n`. -/
private theorem lift_smul_smul (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
    {n : ℕ} (g : Fin n → G) (s : S) :
    ψ ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s) = ψ s + ∑ i, (φ (g i)).toAdd + (1 - n) := by
  rw [hψ, hψ, map_inv, map_zpow, hl, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_inv,
    toAdd_zpow, toAdd_prod, toAdd_ofAdd]
  simp only [Function.comp_apply, smul_eq_mul, mul_one]
  ring

/-- **A graded type `A` module is integer graded by an integer lift of its grading.** Let `φ` be
a homomorphism `G → ℤ` with `φ(l) = 1` and `ψ : S → ℤ` a map with `ψ(g · s) = ψ(s) - φ(g)`. Then
the operation `m_{n+1}` of a type `A` module graded by `Mg` over `Ag` has cohomological degree
`1 - n` for the lifted gradings, whose degree-`k` pieces are the sums of the pieces `Ag g` with
`φ(g) = k` and of the pieces `Mg s` with `ψ(s) = k`. -/
theorem isIntGraded_coarsenGrading (hMm : Mm.IsGraded Ag Mg l) (φ : G →* Multiplicative ℤ)
    (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) :
    Mm.IsIntGraded (coarsenGrading Ag fun g ↦ (φ g).toAdd) (coarsenGrading Mg ψ) := by
  rw [isIntGraded_iff]
  intro n e a p x ha hx
  -- The module input: reduce to a homogeneous element `y` of a degree `s` over `p`.
  refine (coarsenGrading_le_iff.2 fun s hs y hy ↦ ?_ :
    coarsenGrading Mg ψ p ≤ (coarsenGrading Mg ψ (p + ∑ i, e i + (1 - n))).comap
      ((LinearMap.applyₗ (R := R)).flip (Mm.act n a))) hx
  rw [Submodule.mem_comap, LinearMap.flip_apply, LinearMap.applyₗ_apply_apply]
  -- The algebra inputs lie in the spans of the pieces over their degrees; by multilinearity it
  -- suffices to treat homogeneous inputs `b i ∈ Ag (g i)`.
  have hspan := ((LinearMap.applyₗ (R := R) y).compMultilinearMap (Mm.act n)).map_mem_span_image_pi
    (fun i ↦ ⋃ (g) (_ : (φ g).toAdd = e i), (Ag g : Set A)) (m := a) fun i ↦ by
      simpa [Submodule.span_iUnion₂, coarsenGrading_apply] using ha i
  refine Submodule.span_le.2 ?_ hspan
  rintro _ ⟨b, hb, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_iUnion, true_implies] at hb
  choose g hg hbg using hb
  rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply, SetLike.mem_coe]
  have hdeg := lift_smul_smul φ ψ hl hψ g s
  rw [hs, Finset.sum_congr rfl fun i _ ↦ hg i] at hdeg
  exact hdeg ▸ le_coarsenGrading Mg ψ _ (hMm.act_mem hbg hy)

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- **The `ℤ`-cochain specialization of a graded type `A` module**, in characteristic two. Let
`φ : G → ℤ` and `ψ : S → ℤ` be an integer lift of the grading of a type `A` module graded by `Mg`
over `Ag`, with `φ(l) = 1` and `ψ(g · s) = ψ(s) - φ(g)`. If the grading `𝒜` of a nonunital DG
algebra `(A, d)` is contained in the lifted grading of the algebra, `𝒜 k ⊆ ⨆_{φ(g) = k} Ag g`, and
`Mg` is an internal direct sum, the module is a `ℤ`-graded right `A∞` module over the `A∞` algebra
of `(A, d)`, graded by the lifted grading of the module and with the same operations
(`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_grading_piece`,
`TauCeti.UngradedAInfinityRightModule.IsGraded.toAInfinityRightModule_m`). -/
noncomputable def toAInfinityRightModule (hMm : Mm.IsGraded Ag Mg l)
    (φ : G →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φ l = Multiplicative.ofAdd 1)
    (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd) (h : IsNonUnitalDGAlgebra 𝒜 d)
    (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k) (hM : DirectSum.IsInternal Mg) :
    AInfinityRightModule h.toAInfinityAlgebra M :=
  Mm.toAInfinityRightModule h ((⟨Mg, hM⟩ : InternalGrading R M S).coarsen ψ) <| by
    rw [InternalGrading.coarsen_piece]
    exact (hMm.isIntGraded_coarsenGrading φ ψ hl hψ).of_le h𝒜

variable (hMm : Mm.IsGraded Ag Mg l) (φ : G →* Multiplicative ℤ) (ψ : S → ℤ)
  (hl : φ l = Multiplicative.ofAdd 1) (hψ : ∀ (g : G) (s : S), ψ (g • s) = ψ s - (φ g).toAdd)
  (h : IsNonUnitalDGAlgebra 𝒜 d) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φ g).toAdd) k)
  (hM : DirectSum.IsInternal Mg)

/-- The degree-`k` piece of the `ℤ`-cochain specialization of a graded type `A` module is the sum
of the pieces `Mg s` with `ψ(s) = k`. -/
@[simp]
theorem toAInfinityRightModule_grading_piece :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).grading.piece = coarsenGrading Mg ψ := by
  rw [toAInfinityRightModule, toAInfinityRightModule_grading, InternalGrading.coarsen_piece]

/-- The operation `m_{n+1}` of the `ℤ`-cochain specialization of a graded type `A` module is the
operation `m_{n+1}` of the type `A` module. -/
theorem toAInfinityRightModule_m (n : ℕ) (x : M) (a : Fin n → A) :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).m (n + 1) x a = Mm.act n a x := by
  rw [toAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_m]

/-- Forgetting the grading of the `ℤ`-cochain specialization of a graded type `A` module gives
back the type `A` module. -/
@[simp]
theorem toUngradedAInfinityRightModule_toAInfinityRightModule :
    (hMm.toAInfinityRightModule φ ψ hl hψ h h𝒜 hM).toUngradedAInfinityRightModule = Mm := by
  rw [toAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule]

end IsGraded

end UngradedAInfinityRightModule

end TauCeti
