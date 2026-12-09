/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.OfUngraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.TypeAA.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Integer lifts of the gradings of type `AA` bimodules

The bordered algebras `A` and `B` of Lipshitz, Ozsváth and Thurston are graded by nonabelian
groups `G_A` and `G_B` with distinguished central elements, and a type `AA` bimodule `_B M_A` by a
set `S` carrying an action of `G_Bᵐᵒᵖ` and an action of `G_A`
(`TauCeti.UngradedAInfinityBimodule.IsGraded`, with `l = λ⁻¹ ∈ G_A` the degree of the
differentials). An **integer lift** of such a grading consists of homomorphisms `φ_A : G_A → ℤ`
with `φ_A(l) = 1` and `φ_B : G_B → ℤ`, together with a map `ψ : S → ℤ` compatible with both
actions, `ψ(g · s) = ψ(s) - φ_A(g)` for `g ∈ G_A` and `ψ(op h · s) = ψ(s) - φ_B(h)` for
`h ∈ G_B`. It turns the gradings into `ℤ`-gradings: the degree-`k` pieces of the algebras are the
sums of the pieces `Ag g` with `φ_A(g) = k` and `Bg h` with `φ_B(h) = k`, and that of the bimodule
is the sum of the pieces `Mg s` with `ψ(s) = k` (`TauCeti.coarsenGrading`). This is the two-sided
counterpart of the integer lifts of type `A` modules
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`).

The bordered gradings are homological: the operation `m_{i,1,j}` has degree `λ^{i+j-1}`. Since
`φ_A(λ) = -1`, the lifted degrees are cohomological: `m_{i,1,j}` has lifted degree `1 - i - j`.
So a graded type `AA` bimodule is integer graded, in the sense of the `ℤ`-graded `A∞` bimodules of
`TauCeti.Algebra.Homology.AInfinity.Bimodule.OfUngraded`, by the lifted gradings
(`TauCeti.UngradedAInfinityBimodule.IsGraded.isIntGraded_coarsenGrading`).

Over a ring of characteristic two, when the gradings of nonunital DG algebra structures on `A`
and `B` are contained in the lifted gradings of the algebras and the grading of the bimodule is an
internal direct sum, the bimodule therefore becomes a `ℤ`-graded `A∞` bimodule of the general
theory (`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`), with the same
operations and with the lifted grading. This is its `ℤ`-cochain specialization.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`: in characteristic two, a
  graded type `AA` bimodule with an integer lift of its grading, as a `ℤ`-graded `A∞` bimodule.

## Main results

* `TauCeti.UngradedAInfinityBimodule.IsGraded.isIntGraded_coarsenGrading`: a graded type `AA`
  bimodule is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_m` and
  `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_grading_piece`: the operations
  and the grading of the `ℤ`-graded bimodule.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of `A∞` bimodules by sets with commuting group actions).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.3
  (the grading group of the bordered algebras and its central element `λ`).
-/

public section

open MulOpposite

namespace TauCeti

namespace UngradedAInfinityBimodule

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {GA GB : Type*} [Group GA]
  [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B} {S : Type*} [MulAction GA S]
  [MulAction GBᵐᵒᵖ S] {Mg : S → Submodule R M} {l : GA} {Mm : UngradedAInfinityBimodule dB dA M}

namespace IsGraded

/-- The lift of the degree `(op (h₁ ⋯ hᵢ))⁻¹ · (g₁ ⋯ gⱼ)⁻¹ · l^{i+j-1} · s` of
`m_{i,1,j}(b₁, …, bᵢ, m, a₁, …, aⱼ)` is
`φ_B(h₁) + ⋯ + φ_B(hᵢ) + ψ(s) + φ_A(g₁) + ⋯ + φ_A(gⱼ) + 1 - i - j`. -/
private theorem lift_smul_smul_smul (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ)
    (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) {i j : ℕ} (h : Fin i → GB)
    (g : Fin j → GA) (s : S) :
    ψ ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (((i + j : ℕ) : ℤ) - 1) • s) =
      ∑ k, (φB (h k)).toAdd + ψ s + ∑ k, (φA (g k)).toAdd + (1 - i - j) := by
  rw [← op_inv, hψB, hψA, hψA]
  simp [hl, map_list_prod, List.prod_ofFn, toAdd_prod]
  ring

/-- **A graded type `AA` bimodule is integer graded by an integer lift of its grading.** Let `φ_A`
and `φ_B` be homomorphisms `G_A → ℤ` and `G_B → ℤ` with `φ_A(l) = 1`, and `ψ : S → ℤ` a map with
`ψ(g · s) = ψ(s) - φ_A(g)` and `ψ(op h · s) = ψ(s) - φ_B(h)`. Then the operation `m_{i,1,j}` of a
type `AA` bimodule graded by `Mg` over `Bg` and `Ag` has cohomological degree `1 - i - j` for the
lifted gradings, whose degree-`k` pieces are the sums of the pieces `Bg h` with `φ_B(h) = k`, of
the pieces `Ag g` with `φ_A(g) = k` and of the pieces `Mg s` with `ψ(s) = k`. -/
theorem isIntGraded_coarsenGrading (hMm : Mm.IsGraded Bg Ag Mg l) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) :
    Mm.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) := by
  rw [isIntGraded_iff]
  intro i j d b p x e a hb hx ha
  -- The bimodule input: reduce to a homogeneous element `y` of a degree `s` over `p`.
  refine (coarsenGrading_le_iff (N := (coarsenGrading Mg ψ _).comap (Mm.act i j b a))).2
    (fun s hs y hy ↦ ?_) hx
  rw [Submodule.mem_comap]
  -- The left inputs lie in the spans of the pieces over their degrees; by multilinearity it
  -- suffices to treat homogeneous left inputs `b' k ∈ Bg (h k)`.
  let ev : MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M) →ₗ[R] M :=
    (LinearMap.applyₗ (R := R) y).comp
      (⟨⟨fun F ↦ F a, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
        MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M) →ₗ[R] M →ₗ[R] M)
  have hspanB := (ev.compMultilinearMap (Mm.act i j)).map_mem_span_image_pi
    (fun k ↦ ⋃ (h) (_ : (φB h).toAdd = d k), (Bg h : Set B)) (m := b) fun k ↦ by
      simpa [Submodule.span_iUnion₂, coarsenGrading_apply] using hb k
  refine Submodule.span_le.2 ?_ hspanB
  rintro _ ⟨b', hb', rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_iUnion, true_implies] at hb'
  choose h hh hbh using hb'
  simp only [ev, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.applyₗ_apply_apply, SetLike.mem_coe]
  -- Likewise for the right inputs: reduce to homogeneous right inputs `a' k ∈ Ag (g k)`.
  have hspanA :=
    ((LinearMap.applyₗ (R := R) y).compMultilinearMap (Mm.act i j b')).map_mem_span_image_pi
      (fun k ↦ ⋃ (g) (_ : (φA g).toAdd = e k), (Ag g : Set A)) (m := a)
      fun k ↦ by simpa [Submodule.span_iUnion₂, coarsenGrading_apply] using ha k
  refine Submodule.span_le.2 ?_ hspanA
  rintro _ ⟨a', ha', rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_iUnion, true_implies] at ha'
  choose g hg hag using ha'
  rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply, SetLike.mem_coe]
  have hdeg := lift_smul_smul_smul φA φB ψ hl hψA hψB h g s
  rw [hs, Finset.sum_congr rfl fun k _ ↦ hh k, Finset.sum_congr rfl fun k _ ↦ hg k] at hdeg
  exact hdeg ▸ le_coarsenGrading Mg ψ _ (hMm.act_mem hbh hag hy)

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- **The `ℤ`-cochain specialization of a graded type `AA` bimodule**, in characteristic two. Let
`φ_A : G_A → ℤ`, `φ_B : G_B → ℤ` and `ψ : S → ℤ` be an integer lift of the grading of a type `AA`
bimodule `_B M_A` graded by `Mg` over `Bg` and `Ag`, with `φ_A(l) = 1`,
`ψ(g · s) = ψ(s) - φ_A(g)` and `ψ(op h · s) = ψ(s) - φ_B(h)`. If the gradings `𝒜` and `ℬ` of
nonunital DG algebras `(A, dA)` and `(B, dB)` are contained in the lifted gradings of the
algebras, `𝒜 k ⊆ ⨆_{φ_A(g) = k} Ag g` and `ℬ k ⊆ ⨆_{φ_B(h) = k} Bg h`, and `Mg` is an internal
direct sum, the bimodule is a `ℤ`-graded `A∞` bimodule over the `A∞` algebras of `(B, dB)` and
`(A, dA)`, graded by the lifted grading of the bimodule and with the same operations
(`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_grading_piece`,
`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_m`). -/
noncomputable def toAInfinityBimodule (hMm : Mm.IsGraded Bg Ag Mg l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) :
    AInfinityBimodule hℬ.toAInfinityAlgebra h𝒜.toAInfinityAlgebra M :=
  Mm.toAInfinityBimodule hℬ h𝒜 ((⟨Mg, hM⟩ : InternalGrading R M S).coarsen ψ) <| by
    rw [InternalGrading.coarsen_piece]
    exact (hMm.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB).of_le hℬB h𝒜A

variable (hMm : Mm.IsGraded Bg Ag Mg l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)

/-- The degree-`k` piece of the `ℤ`-cochain specialization of a graded type `AA` bimodule is the
sum of the pieces `Mg s` with `ψ(s) = k`. -/
@[simp]
theorem toAInfinityBimodule_grading_piece :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).grading.piece =
      coarsenGrading Mg ψ := by
  rw [toAInfinityBimodule, toAInfinityBimodule_grading, InternalGrading.coarsen_piece]

/-- The operation `m_{i,1,j}` of the `ℤ`-cochain specialization of a graded type `AA` bimodule is
the operation `m_{i,1,j}` of the type `AA` bimodule. -/
@[simp]
theorem toAInfinityBimodule_m (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).m i j x b a =
      Mm.act i j b a x := by
  rw [toAInfinityBimodule, UngradedAInfinityBimodule.toAInfinityBimodule_m]

/-- Forgetting the grading of the `ℤ`-cochain specialization of a graded type `AA` bimodule gives
back the type `AA` bimodule. -/
@[simp]
theorem toUngradedAInfinityBimodule_toAInfinityBimodule :
    (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM).toUngradedAInfinityBimodule =
      Mm := by
  rw [toAInfinityBimodule,
    UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule]

end IsGraded

end UngradedAInfinityBimodule

end TauCeti
