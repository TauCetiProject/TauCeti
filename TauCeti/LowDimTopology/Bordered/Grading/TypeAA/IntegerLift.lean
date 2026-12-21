/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.OfUngraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.TypeAA.Basic

/-!
# Integer lifts of the gradings of type `AA` bimodules, their morphisms and homotopies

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

The same lift applies to morphisms. A morphism of graded type `AA` bimodules homogeneous of degree
`c` (`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous`) has component `f_{i,1,j}` of degree
`c λ^{i+j}`, whose lift is `φ_A(c) - i - j`. When `φ_A(c) = 0`, as for the homomorphisms of graded
bimodules, which have degree `c = 1`, the morphism is integer graded
(`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`), and so it is a
morphism between the `ℤ`-cochain specializations of the two bimodules, with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`). Likewise a homotopy
homogeneous for such a degree, whose component `h_{i,1,j}` has degree `c λ^{i+j+1}` lifting to
`-i - j - 1`, is a homotopy between the specializations of the two morphisms
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.toGradedHomotopy`).

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`: in characteristic two, a
  graded type `AA` bimodule with an integer lift of its grading, as a `ℤ`-graded `A∞` bimodule.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`: in characteristic
  two, a homogeneous morphism of graded type `AA` bimodules whose degree lifts to `0`, as a
  morphism of their `ℤ`-cochain specializations.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.toGradedHomotopy`: in
  characteristic two, a homogeneous homotopy between such morphisms, as a homotopy between their
  `ℤ`-cochain specializations.

## Main results

* `TauCeti.UngradedAInfinityBimodule.IsGraded.isIntGraded_coarsenGrading`: a graded type `AA`
  bimodule is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_m` and
  `TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule_grading_piece`: the operations
  and the grading of the `ℤ`-graded bimodule.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`: a homogeneous
  morphism whose degree lifts to `0` is integer graded by the lifted gradings.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.component_toAInfinityBimoduleHom`: the
  components of the morphism of `ℤ`-cochain specializations.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.isIntGraded_coarsenGrading` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`: the
  same for homotopies.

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

/-- **Integer lifts of homogeneous bimultilinear families.** Let `φ_A`, `φ_B` and `ψ` be an integer
lift, with `φ_A(l) = 1`, `ψ(g · s) = ψ(s) - φ_A(g)` and `ψ(op h · s) = ψ(s) - φ_B(h)`, and let `c`
be a degree with `φ_A(c) = 0`. A family `F` multilinear in `i` left inputs and `j` right inputs,
with values in the linear maps `M → M'`, which sends inputs of degrees `h₁, …, hᵢ`, `s` and
`g₁, …, gⱼ` to the degree `(op (h₁ ⋯ hᵢ))⁻¹ · (g₁ ⋯ gⱼ)⁻¹ · l^m · c⁻¹ · s` raises the lifted degree
by `-m`. The operations of type `AA` bimodules have `c = 1` and `m = i + j - 1`, and the components
of homogeneous morphisms `m = i + j`. -/
private theorem apply_mem_coarsenGrading {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mg' : S → Submodule R M'} {c : GA} (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) {i j : ℕ}
    (F : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M'))) (m : ℤ)
    (hF : ∀ (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S) (x : M),
      (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → x ∈ Mg s →
        F b a x ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ m • c⁻¹ • s))
    {d : Fin i → ℤ} {b : Fin i → B} {p : ℤ} {x : M} {e : Fin j → ℤ} {a : Fin j → A}
    (hb : ∀ k, b k ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd) (d k))
    (hx : x ∈ coarsenGrading Mg ψ p)
    (ha : ∀ k, a k ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e k)) :
    F b a x ∈ coarsenGrading Mg' ψ ((∑ k, d k) + p + (∑ k, e k) - m) := by
  -- The bimodule input: reduce to a homogeneous element `y` of a degree `s` over `p`.
  refine (coarsenGrading_le_iff (N := (coarsenGrading Mg' ψ _).comap (F b a))).2
    (fun s hs y hy ↦ ?_) hx
  rw [Submodule.mem_comap]
  -- The left inputs lie in the coarsened pieces; by multilinearity it suffices to treat
  -- homogeneous left inputs `b' k ∈ Bg (h k)`.
  refine ((LinearMap.applyₗ (R := R) y).comp (FunLike.evalLinearMap R
    (MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ A) (M →ₗ[R] M')) a)).compMultilinearMap
      F |>.map_mem_of_mem_coarsenGrading hb fun h b' hh hbh ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply]
  -- Likewise for the right inputs: reduce to homogeneous right inputs `a' k ∈ Ag (g k)`.
  refine ((LinearMap.applyₗ (R := R) y).compMultilinearMap
    (F b')).map_mem_of_mem_coarsenGrading ha fun g a' hg hag ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply]
  convert le_coarsenGrading Mg' ψ _ (hF h g b' a' s y hbh hag hy) using 2
  -- The lift of `(op (h₁ ⋯ hᵢ))⁻¹ · (g₁ ⋯ gⱼ)⁻¹ · l^m · c⁻¹ · s` is
  -- `φ_B(h₁) + ⋯ + φ_B(hᵢ) + ψ(s) + φ_A(g₁) + ⋯ + φ_A(gⱼ) - m`.
  rw [← op_inv, hψB, hψA, hψA, hψA, ← hs, ← Finset.sum_congr rfl fun k _ ↦ hh k,
    ← Finset.sum_congr rfl fun k _ ↦ hg k]
  simp [hl, hc, map_list_prod, List.prod_ofFn, toAdd_prod]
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
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) :=
  isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert apply_mem_coarsenGrading φA φB ψ hl hψA hψB (map_one φA) (Mm.act i j)
      (((i + j : ℕ) : ℤ) - 1) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [inv_one, one_smul] using hMm.act_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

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

namespace UngradedAInfinityBimoduleHom

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dA : A →ₗ[R] A}
  {dB : B →ₗ[R] B} {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {S : Type*} [MulAction GA S] [MulAction GBᵐᵒᵖ S]
  {Mg : S → Submodule R M} {Mg' : S → Submodule R M'} {l c : GA}
  {Mm : UngradedAInfinityBimodule dB dA M} {Mm' : UngradedAInfinityBimodule dB dA M'}
  {f : UngradedAInfinityBimoduleHom Mm Mm'}

namespace IsHomogeneous

/-- **A homogeneous morphism of graded type `AA` bimodules is integer graded by an integer lift.**
Let `φ_A : G_A → ℤ` and `φ_B : G_B → ℤ` be homomorphisms with `φ_A(l) = 1`, and `ψ : S → ℤ` a map
with `ψ(g · s) = ψ(s) - φ_A(g)` and `ψ(op h · s) = ψ(s) - φ_B(h)`. A morphism homogeneous of a
degree `c` with `φ_A(c) = 0`, such as a homomorphism of graded bimodules (`c = 1`), has component
`f_{i,1,j}` of cohomological degree `-i - j` for the lifted gradings. -/
theorem isIntGraded_coarsenGrading (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) :
    f.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) (coarsenGrading Mg' ψ) :=
  isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert UngradedAInfinityBimodule.IsGraded.apply_mem_coarsenGrading φA φB ψ hl hψA hψB hc
      (f.map i j) (i + j : ℕ) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [zpow_natCast] using hf.map_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- **The `ℤ`-cochain specialization of a homogeneous morphism of graded type `AA` bimodules**, in
characteristic two. Let `φ_A`, `φ_B` and `ψ` be an integer lift of the gradings of two type `AA`
bimodules graded by `Mg` and `Mg'` over `Bg` and `Ag`, under the hypotheses of
`TauCeti.UngradedAInfinityBimodule.IsGraded.toAInfinityBimodule`. A morphism between them
homogeneous of a degree `c` with `φ_A(c) = 0` is a morphism of their `ℤ`-cochain specializations,
with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.component_toAInfinityBimoduleHom`). -/
noncomputable def toAInfinityBimoduleHom (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Bg Ag Mg l) (hMm' : Mm'.IsGraded Bg Ag Mg' l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityBimoduleHom (hMm.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM)
      (hMm'.toAInfinityBimodule φA φB ψ hl hψA hψB h𝒜 hℬ h𝒜A hℬB hM') :=
  f.toAInfinityBimoduleHom hℬ h𝒜 _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hf.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB hc).of_le hℬB h𝒜A

variable (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) (hMm : Mm.IsGraded Bg Ag Mg l)
  (hMm' : Mm'.IsGraded Bg Ag Mg' l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the `ℤ`-cochain specialization of a homogeneous morphism of graded type `AA`
bimodules, with `i` left and `j` right inputs, is the component `f_{i,1,j}` of the morphism. -/
@[simp]
theorem component_toAInfinityBimoduleHom (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hf.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM').component
        i j x b a = f.map i j b a x :=
  UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom ..

end IsHomogeneous

namespace Homotopy.IsHomogeneous

variable {g : UngradedAInfinityBimoduleHom Mm Mm'} {H : Homotopy f g}

/-- **A homogeneous homotopy of graded type `AA` bimodules is integer graded by an integer lift.**
For an integer lift `φ_A`, `φ_B`, `ψ` as in
`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.isIntGraded_coarsenGrading`, a homotopy
homogeneous for a degree `c` with `φ_A(c) = 0` has component `h_{i,1,j}` of cohomological degree
`-i - j - 1` for the lifted gradings. -/
theorem isIntGraded_coarsenGrading (hH : H.IsHomogeneous Bg Ag Mg Mg' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1) :
    H.IsIntGraded (coarsenGrading Bg fun h ↦ (φB h).toAdd)
      (coarsenGrading Ag fun g ↦ (φA g).toAdd) (coarsenGrading Mg ψ) (coarsenGrading Mg' ψ) :=
  Homotopy.isIntGraded_iff.2 fun i j _ _ _ _ _ _ hb hx ha ↦ by
    convert UngradedAInfinityBimodule.IsGraded.apply_mem_coarsenGrading φA φB ψ hl hψA hψB hc
      (H.map i j) (i + j + 1 : ℕ) (fun _ _ _ _ _ _ hb ha hx ↦ by
        simpa only [zpow_natCast] using hH.map_mem hb ha hx) hb hx ha using 2
    push_cast
    ring

variable [CharP R 2] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜] {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ]
  [DirectSum.Decomposition ℬ]

/-- **The `ℤ`-cochain specialization of a homogeneous homotopy of graded type `AA` bimodules**, in
characteristic two. Under the hypotheses of
`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.toAInfinityBimoduleHom`, a homotopy between
two morphisms homogeneous of a degree `c` with `φ_A(c) = 0`, itself homogeneous for `c`, is a
homotopy between their `ℤ`-cochain specializations, with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.component_toGradedHomotopy`). -/
noncomputable def toGradedHomotopy (hH : H.IsHomogeneous Bg Ag Mg Mg' l c)
    (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) (hg : g.IsHomogeneous Bg Ag Mg Mg' l c)
    (hMm : Mm.IsGraded Bg Ag Mg l) (hMm' : Mm'.IsGraded Bg Ag Mg' l)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ)
    (hl : φA l = Multiplicative.ofAdd 1)
    (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
    (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
    (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
    (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k)
    (hM : DirectSum.IsInternal Mg) (hM' : DirectSum.IsInternal Mg') :
    AInfinityBimoduleHom.Homotopy
      (hf.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM')
      (hg.toAInfinityBimoduleHom hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM hM') :=
  H.toGradedHomotopy hℬ h𝒜 _ _ _ _ <| by
    rw [InternalGrading.coarsen_piece, InternalGrading.coarsen_piece]
    exact (hH.isIntGraded_coarsenGrading φA φB ψ hl hψA hψB hc).of_le hℬB h𝒜A

variable (hH : H.IsHomogeneous Bg Ag Mg Mg' l c) (hf : f.IsHomogeneous Bg Ag Mg Mg' l c)
  (hg : g.IsHomogeneous Bg Ag Mg Mg' l c) (hMm : Mm.IsGraded Bg Ag Mg l)
  (hMm' : Mm'.IsGraded Bg Ag Mg' l) (φA : GA →* Multiplicative ℤ)
  (φB : GB →* Multiplicative ℤ) (ψ : S → ℤ) (hl : φA l = Multiplicative.ofAdd 1)
  (hψA : ∀ (g : GA) (s : S), ψ (g • s) = ψ s - (φA g).toAdd)
  (hψB : ∀ (h : GB) (s : S), ψ (op h • s) = ψ s - (φB h).toAdd) (hc : φA c = 1)
  (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (h𝒜A : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hℬB : ∀ k, ℬ k ≤ coarsenGrading Bg (fun h ↦ (φB h).toAdd) k) (hM : DirectSum.IsInternal Mg)
  (hM' : DirectSum.IsInternal Mg')

/-- The component of the `ℤ`-cochain specialization of a homogeneous homotopy of graded type `AA`
bimodules, with `i` left and `j` right inputs, is the component `h_{i,1,j}` of the homotopy. -/
@[simp]
theorem component_toGradedHomotopy (i j : ℕ) (x : M) (b : Fin i → B) (a : Fin j → A) :
    (hH.toGradedHomotopy hf hg hMm hMm' φA φB ψ hl hψA hψB hc h𝒜 hℬ h𝒜A hℬB hM
        hM').component i j x b a = H.map i j b a x :=
  UngradedAInfinityBimoduleHom.Homotopy.component_toGradedHomotopy ..

end Homotopy.IsHomogeneous

end UngradedAInfinityBimoduleHom

end TauCeti
