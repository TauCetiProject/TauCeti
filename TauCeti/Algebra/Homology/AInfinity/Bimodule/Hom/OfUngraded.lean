/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.OfUngraded
import TauCeti.Algebra.BigOperators.Fin.SplitAt
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.Algebra.CharP.Two

/-!
# Integer gradings of morphisms and homotopies of ungraded `A∞` bimodules in characteristic two

Over a ring of characteristic two, a morphism of `ℤ`-graded `A∞` bimodules over nonunital DG
algebras `(A, dA)` on the left and `(B, dB)` on the right forgets to a morphism of the ungraded
bimodules, a morphism of type `AA` bimodules, with the same components
(`TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom`). This file constructs the
converse, as `TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule` does for bimodules.

A morphism `f` of ungraded `A∞` bimodules is **integer graded** by integer gradings `ℳ` and `ℳ'`
of its source and target over gradings `𝒜` of `A` and `ℬ` of `B`
(`TauCeti.UngradedAInfinityBimoduleHom.IsIntGraded`) when its component `f_{i,1,j}` has
cohomological degree `-i - j`: for `aₖ` of degrees `dₖ`, `x` of degree `p` and `bₖ` of degrees
`eₖ`, `f_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` has degree
`d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ - i - j`. These are the degrees of the components of a morphism
of `ℤ`-graded bimodules
(`TauCeti.AInfinityBimoduleHom.isIntGraded_toUngradedAInfinityBimoduleHom`). The identity is
integer graded, and so are composites of integer graded morphisms.

When the source and target are integer graded by internal gradings `G` and `G'`, an integer graded
morphism is a morphism of the `ℤ`-graded bimodules
(`TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom`) with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom`). It is built from its
Taylor map (`TauCeti.AInfinityBimoduleHom.ofTaylor`), the component `f_{i,1,j}` on the summand
`A^{⊗ i} ⊗ M ⊗ B^{⊗ j}` of the bar bicomodule
(`TauCeti.AInfinityBimodule.taylorOfMultilinear`). The integer grading says that this map has
degree zero in the suspended gradings, and in characteristic two the suspended component equation
`NN.taylor ∘ bicofreeLift φ = φ ∘ MM.barDifferential` is, on pure words, the relation of `f`: the
bicofree lift deconcatenates both words, giving the composite terms of the operations of the
target after `f`, and the bar differential of the source gives the composite terms of `f` after
its operations together with the differential and product terms in the left and right inputs
(`TauCeti.AInfinityBimodule.apply_barDifferential_tmul_of_tprod_of_charTwo`). The construction
preserves identities and composites.

Homotopies are treated in the same way. A homotopy between morphisms of ungraded bimodules is
integer graded (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsIntGraded`) when its component
`h_{i,1,j}` has degree `-i - j - 1`, as the components of a homotopy of morphisms of `ℤ`-graded
bimodules do (`TauCeti.AInfinityBimoduleHom.Homotopy.isIntGraded_toUngradedHomotopy`). An integer
graded homotopy between integer graded morphisms is a homotopy between the graded morphisms
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toGradedHomotopy`), built from its Taylor map by
`TauCeti.AInfinityBimoduleHom.Homotopy.ofTaylor`, with the same components, compatibly with the
zero homotopy, reversal and concatenation. In characteristic two the Koszul twist with which an odd
map passes the left inputs is the identity, so the bar map of the homotopy is the bicofree lift of
its Taylor map, and on pure words the suspended homotopy equation is the relation of the homotopy.

This is the comparison of the morphisms of type `AA` bimodules of bordered Floer theory, and of
their homotopies, with those of Tau Ceti's general theory, the two-sided counterpart of
`TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom` and
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toGradedHomotopy`.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.IsIntGraded`: the component `f_{i,1,j}` of a morphism of
  ungraded `A∞` bimodules has cohomological degree `-i - j`.
* `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom`: in characteristic two, an integer
  graded morphism of integer graded bimodules, as a morphism of `ℤ`-graded `A∞` bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsIntGraded`: the component `h_{i,1,j}` of a
  homotopy of ungraded morphisms has cohomological degree `-i - j - 1`.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toGradedHomotopy`: in characteristic two, an
  integer graded homotopy as a homotopy of morphisms of `ℤ`-graded bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom`: the components of the
  graded morphism are those of the ungraded morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom_id` and
  `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom_comp`: the construction preserves
  identities and composites.
* `TauCeti.AInfinityBimoduleHom.isIntGraded_toUngradedAInfinityBimoduleHom`: the components of a
  morphism of `ℤ`-graded bimodules are integer graded.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.component_toGradedHomotopy`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toGradedHomotopy_refl`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toGradedHomotopy_symm`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.toGradedHomotopy_trans` and
  `TauCeti.AInfinityBimoduleHom.Homotopy.isIntGraded_toUngradedHomotopy`: the same for
  homotopies, whose zero homotopy, reversal and concatenation are preserved.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂`, their
  morphisms and homotopies, with and without gradings).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Sections 4–5 (morphisms of `ℤ`-graded `A∞` modules and bimodules).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B M N P : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

attribute [local instance] Comodule.cofree

namespace UngradedAInfinityBimoduleHom

/-! ### Integer gradings -/

section IsIntGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {Mm : UngradedAInfinityBimodule dA dB M}
  {Mm' : UngradedAInfinityBimodule dA dB N} {Mm'' : UngradedAInfinityBimodule dA dB P}

/-- A morphism of ungraded `A∞` bimodules, left over `A` and right over `B`, is **integer graded**
by `ℳ` and `ℳ'` over the gradings `𝒜` of `A` and `ℬ` of `B` when its component `f_{i,1,j}` has
cohomological degree `-i - j`: for left inputs `aₖ` of degrees `dₖ`, `x` of degree `p` and right
inputs `bₖ` of degrees `eₖ`, `f_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` has degree
`d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ - i - j`. So `f_{0,1,0}` preserves the degree. This is the
two-sided counterpart of `TauCeti.UngradedAInfinityRightModuleHom.IsIntGraded`. -/
def IsIntGraded (f : UngradedAInfinityBimoduleHom Mm Mm') (𝒜 : ℤ → Submodule R A)
    (ℬ : ℤ → Submodule R B) (ℳ : ℤ → Submodule R M) (ℳ' : ℤ → Submodule R N) : Prop :=
  ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
    (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
      f.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j)

variable {f : UngradedAInfinityBimoduleHom Mm Mm'} {g : UngradedAInfinityBimoduleHom Mm' Mm''}
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {ℳ : ℤ → Submodule R M}
  {ℳ' : ℤ → Submodule R N} {ℳ'' : ℤ → Submodule R P}

/-- The definition of an integer graded morphism, unfolded. -/
theorem isIntGraded_iff : f.IsIntGraded 𝒜 ℬ ℳ ℳ' ↔
    ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
      (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
        f.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j) :=
  Iff.rfl

/-- The component `f_{i,1,j}` of an integer graded morphism has degree `-i - j`. -/
theorem IsIntGraded.map_mem (hf : f.IsIntGraded 𝒜 ℬ ℳ ℳ') {i j : ℕ} {d : Fin i → ℤ}
    {a : Fin i → A} {p : ℤ} {x : M} {e : Fin j → ℤ} {b : Fin j → B} (ha : ∀ k, a k ∈ 𝒜 (d k))
    (hx : x ∈ ℳ p) (hb : ∀ k, b k ∈ ℬ (e k)) :
    f.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j) :=
  hf i j d a p x e b ha hx hb

/-- An integer grading over gradings `𝒜` and `ℬ` of the algebras is an integer grading over any
smaller gradings `𝒜'` and `ℬ'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} {ℬ' : ℤ → Submodule R B}
    (hf : f.IsIntGraded 𝒜 ℬ ℳ ℳ') (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) (hℬ : ∀ k, ℬ' k ≤ ℬ k) :
    f.IsIntGraded 𝒜' ℬ' ℳ ℳ' :=
  fun _ _ _ _ _ _ _ _ ha hx hb ↦ hf.map_mem (fun k ↦ h𝒜 _ (ha k)) hx (fun k ↦ hℬ _ (hb k))

/-- The identity morphism is integer graded. -/
theorem isIntGraded_id [CharP R 2] : (id Mm).IsIntGraded 𝒜 ℬ ℳ ℳ := by
  intro i j d a p x e b _ hx _
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simpa using hx
  · rw [id_map_eq_zero h]
    exact zero_mem _

/-- The composite of integer graded morphisms is integer graded: the component
`(g ∘ f)_{i,1,j}` is a sum of terms
`g_{r,1,j-s}(a₁, …, a_r, f_{i-r,1,s}(a_{r+1}, …, aᵢ, x, b₁, …, b_s), b_{s+1}, …, bⱼ)`. When
`aₖ`, `x` and `bₖ` have degrees `dₖ`, `p` and `eₖ`, each such term has degree
`d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ - i - j`, independently of `r` and `s`. -/
theorem IsIntGraded.comp [CharP R 2] (hg : g.IsIntGraded 𝒜 ℬ ℳ' ℳ'')
    (hf : f.IsIntGraded 𝒜 ℬ ℳ ℳ') : (g.comp f).IsIntGraded 𝒜 ℬ ℳ ℳ'' := by
  intro i j d a p x e b ha hx hb
  rw [comp_map_apply, ungradedBimoduleComp_def]
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.sum_mem _ fun s _ ↦ ?_
  have hr : (r : ℕ) ≤ i := Nat.le_of_lt_succ r.isLt
  have hs : (s : ℕ) ≤ j := Nat.le_of_lt_succ s.isLt
  have h := hg.map_mem (d := fun k : Fin r ↦ d ⟨k, by omega⟩)
    (e := fun k : Fin (j - s) ↦ e ⟨s + k, by omega⟩) (fun _ ↦ ha _)
    (hf.map_mem (d := fun k : Fin (i - r) ↦ d ⟨r + k, by omega⟩)
      (e := fun k : Fin s ↦ e ⟨k, by omega⟩) (fun _ ↦ ha _) hx fun _ ↦ hb _)
    fun _ ↦ hb _
  convert h using 2
  -- Split the degrees of the left inputs after the first `r` and those of the right inputs after
  -- the first `s`.
  rw [Fin.sum_univ_eq_sum_add_sum_of_le hr d, Fin.sum_univ_eq_sum_add_sum_of_le hs e]
  push_cast [Nat.cast_sub hr, Nat.cast_sub hs]
  ring

end IsIntGraded

/-! ### The morphism of `ℤ`-graded bimodules -/

section ToAInfinityBimoduleHom

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {Mm : UngradedAInfinityBimodule dA dB M}
  {Mm' : UngradedAInfinityBimodule dA dB N} {Mm'' : UngradedAInfinityBimodule dA dB P}

variable [CharP R 2] (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  {G : InternalGrading R M ℤ} {G' : InternalGrading R N ℤ} {G'' : InternalGrading R P ℤ}
  (hG : Mm.IsIntGraded 𝒜 ℬ G.piece) (hG' : Mm'.IsIntGraded 𝒜 ℬ G'.piece)
  (hG'' : Mm''.IsIntGraded 𝒜 ℬ G''.piece)

/-- The Taylor map of a family `F` of components whose component `F_{i,1,j}` has degree
`-i - j + q` has degree `q` in the suspended gradings. Morphisms have `q = 0`, and homotopies
`q = -1`. -/
private theorem isHomogeneous_taylorOfMultilinear
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => A)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => B) (M →ₗ[R] N))) (q : ℤ)
    (hF : ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ)
      (b : Fin j → B), (∀ k, a k ∈ 𝒜 (d k)) → x ∈ G.piece p → (∀ k, b k ∈ ℬ (e k)) →
        F i j a b x ∈ G'.piece ((∑ k, d k) + p + (∑ k, e k) - i - j + q)) :
    LinearMap.IsHomogeneous (AInfinityBimodule.taylorOfMultilinear F)
      (AInfinityBimodule.barGrading h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra
        (Mm.toAInfinityBimodule h𝒜 hℬ G hG).grading).piece
      ((Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').grading.shift 1).piece q := by
  rw [UngradedAInfinityBimodule.toAInfinityBimodule_grading,
    UngradedAInfinityBimodule.toAInfinityBimodule_grading]
  refine AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem _ _ G
    fun i j a d ha x p hx b e hb ↦ ?_
  simp only [InternalGrading.shift_piece, h𝒜.mem_toAInfinityAlgebra_grading_piece,
    hℬ.mem_toAInfinityAlgebra_grading_piece] at ha hb hx ⊢
  rw [AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]
  have h := hF i j _ a _ x _ b ha hx hb
  -- The suspension raises each of the `i + 1 + j` input degrees and the output degree by one,
  -- which the component of degree `-i - j + q` compensates.
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  convert h using 2
  ring

/-- The suspended component equation of the Taylor map of a morphism `f` of ungraded bimodules, in
characteristic two: on pure words it is the relation of `f`. -/
private theorem taylor_comp_bicofreeLift (f : UngradedAInfinityBimoduleHom Mm Mm') :
    (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').taylor ∘ₗ
        (Comodule.bicofreeLift (AInfinityBimodule.taylorOfMultilinear f.map)).toLinearMap =
      AInfinityBimodule.taylorOfMultilinear f.map ∘ₗ
        (Mm.toAInfinityBimodule h𝒜 hℬ G hG).barDifferential :=
  TensorWords.linearMap_ext_threefold R A fun i j a x b ↦ by
    have hf := AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod f.map
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      (Mm.toAInfinityBimodule h𝒜 hℬ G hG).apply_barDifferential_tmul_of_tprod_of_charTwo
        fun i j a b x ↦ hf i j a b x,
      TensorWords.of_tprod_eq_subword, TensorWords.of_tprod_eq_subword,
      Comodule.bicofreeLift_tmul_subword]
    simp only [map_sum, zero_add]
    rw [← ungradedBimoduleComp_eq_sum_sum_subword
      (fun i j a b y ↦
        (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').taylor_tmul_of_tprod_of_charTwo i j a y b)
      fun i j a b x ↦ hf i j a b x, UngradedAInfinityBimodule.toAInfinityBimodule_ungradedAct,
      UngradedAInfinityBimodule.toAInfinityBimodule_ungradedAct]
    -- In characteristic two the relation of `f` moves the composite terms of the target
    -- operations after `f` to the other side unchanged.
    rw [← sub_eq_zero, sub_eq_add_neg, neg_eq_self_of_charTwo R, ← f.stasheff i j a b x]
    abel

/-- **An integer graded morphism of integer graded bimodules is a morphism of `ℤ`-graded
bimodules, in characteristic two.** Over a ring of characteristic two, let `Mm` and `Mm'` be
ungraded `A∞` bimodules over nonunital DG algebras `(A, dA)` and `(B, dB)`, integer graded by the
pieces of internal gradings `G` and `G'`, and `f` a morphism between them whose component
`f_{i,1,j}` has degree `-i - j`. Then `f` is a morphism of the `ℤ`-graded `A∞` bimodules
`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule` with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom`). -/
noncomputable def toAInfinityBimoduleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    AInfinityBimoduleHom (Mm.toAInfinityBimodule h𝒜 hℬ G hG)
      (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG') :=
  AInfinityBimoduleHom.ofTaylor (AInfinityBimodule.taylorOfMultilinear f.map)
    (isHomogeneous_taylorOfMultilinear h𝒜 hℬ hG hG' f.map 0 fun _ _ _ _ _ _ _ _ ha hx hb ↦ by
      simpa only [add_zero] using hf.map_mem ha hx hb)
    (taylor_comp_bicofreeLift h𝒜 hℬ hG hG' f)

variable {h𝒜 hℬ hG hG'}

/-- The Taylor map of the graded morphism built from an integer graded morphism `f` is the
component `f_{i,1,j}` on the summand `A^{⊗ i} ⊗ M ⊗ B^{⊗ j}`. -/
@[simp]
theorem taylor_toAInfinityBimoduleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf).taylor =
      AInfinityBimodule.taylorOfMultilinear f.map :=
  AInfinityBimoduleHom.taylor_ofTaylor ..

/-- The component of the graded morphism built from an integer graded morphism `f`, with `i` left
and `j` right inputs, is the component `f_{i,1,j}`. -/
@[simp]
theorem component_toAInfinityBimoduleHom (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece) (i j : ℕ) (x : M) (a : Fin i → A)
    (b : Fin j → B) :
    (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf).component i j x a b = f.map i j a b x := by
  rw [← AInfinityBimoduleHom.ungradedMap_apply,
    ← AInfinityBimoduleHom.taylor_tmul_of_tprod_of_charTwo, taylor_toAInfinityBimoduleHom,
    AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]

/-- **The construction preserves identities.** -/
@[simp]
theorem toAInfinityBimoduleHom_id :
    (id Mm).toAInfinityBimoduleHom h𝒜 hℬ hG hG isIntGraded_id =
      AInfinityBimoduleHom.id (Mm.toAInfinityBimodule h𝒜 hℬ G hG) := by
  refine AInfinityBimoduleHom.ext_component fun i j ↦ ?_
  ext x a b
  rw [component_toAInfinityBimoduleHom]
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [id_map_zero_zero, AInfinityBimoduleHom.component_zero_zero_apply,
      AInfinityBimoduleHom.taylor_one_tmul_tmul_one, AInfinityBimoduleHom.linearPart_id,
      LinearMap.id_apply]
  · rw [id_map_eq_zero h, AInfinityBimoduleHom.component_id_of_pos _ (by omega)]
    simp

/-- **The construction preserves composites.** -/
theorem toAInfinityBimoduleHom_comp (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') (hg : g.IsIntGraded 𝒜 ℬ G'.piece G''.piece)
    (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    (g.comp f).toAInfinityBimoduleHom h𝒜 hℬ hG hG'' (hg.comp hf) =
      (g.toAInfinityBimoduleHom h𝒜 hℬ hG' hG'' hg).comp
        (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf) := by
  refine AInfinityBimoduleHom.ext_component fun i j ↦ ?_
  ext x a b
  rw [component_toAInfinityBimoduleHom,
    ← AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_map,
    AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_comp, comp_map_apply, comp_map_apply]
  simp only [ungradedBimoduleComp_def, AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_map,
    component_toAInfinityBimoduleHom]

end ToAInfinityBimoduleHom

/-! ### Homotopies -/

namespace Homotopy

section IsIntGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {Mm : UngradedAInfinityBimodule dA dB M}
  {Mm' : UngradedAInfinityBimodule dA dB N} {f g : UngradedAInfinityBimoduleHom Mm Mm'}
  {H : Homotopy f g} {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {ℳ : ℤ → Submodule R M}
  {ℳ' : ℤ → Submodule R N}

/-- A homotopy between morphisms of ungraded `A∞` bimodules, left over `A` and right over `B`, is
**integer graded** by `ℳ` and `ℳ'` over the gradings `𝒜` of `A` and `ℬ` of `B` when its component
`h_{i,1,j}` has cohomological degree `-i - j - 1`, one below the components of integer graded
morphisms: for left inputs `aₖ` of degrees `dₖ`, `x` of degree `p` and right inputs `bₖ` of
degrees `eₖ`, `h_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` has degree
`d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ - i - j - 1`. This is the two-sided counterpart of
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsIntGraded`. -/
def IsIntGraded (H : Homotopy f g) (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B)
    (ℳ : ℤ → Submodule R M) (ℳ' : ℤ → Submodule R N) : Prop :=
  ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
    (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
      H.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j - 1)

/-- The definition of an integer graded homotopy, unfolded. -/
theorem isIntGraded_iff : H.IsIntGraded 𝒜 ℬ ℳ ℳ' ↔
    ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
      (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
        H.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j - 1) :=
  Iff.rfl

/-- The component `h_{i,1,j}` of an integer graded homotopy has degree `-i - j - 1`. -/
theorem IsIntGraded.map_mem (hH : H.IsIntGraded 𝒜 ℬ ℳ ℳ') {i j : ℕ} {d : Fin i → ℤ}
    {a : Fin i → A} {p : ℤ} {x : M} {e : Fin j → ℤ} {b : Fin j → B} (ha : ∀ k, a k ∈ 𝒜 (d k))
    (hx : x ∈ ℳ p) (hb : ∀ k, b k ∈ ℬ (e k)) :
    H.map i j a b x ∈ ℳ' ((∑ k, d k) + p + (∑ k, e k) - i - j - 1) :=
  hH i j d a p x e b ha hx hb

/-- An integer grading over gradings `𝒜` and `ℬ` of the algebras is an integer grading over any
smaller gradings `𝒜'` and `ℬ'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} {ℬ' : ℤ → Submodule R B}
    (hH : H.IsIntGraded 𝒜 ℬ ℳ ℳ') (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) (hℬ : ∀ k, ℬ' k ≤ ℬ k) :
    H.IsIntGraded 𝒜' ℬ' ℳ ℳ' :=
  fun _ _ _ _ _ _ _ _ ha hx hb ↦ hH.map_mem (fun k ↦ h𝒜 _ (ha k)) hx (fun k ↦ hℬ _ (hb k))

/-- The zero homotopy is integer graded. -/
theorem isIntGraded_refl [CharP R 2] : (refl f).IsIntGraded 𝒜 ℬ ℳ ℳ' :=
  fun i j _ _ _ _ _ _ _ _ _ ↦ by
    rw [refl_map, _root_.zero_apply, _root_.zero_apply, LinearMap.zero_apply]
    exact zero_mem _

/-- The reverse of an integer graded homotopy is integer graded. -/
theorem IsIntGraded.symm (hH : H.IsIntGraded 𝒜 ℬ ℳ ℳ') : H.symm.IsIntGraded 𝒜 ℬ ℳ ℳ' :=
  fun _ _ _ _ _ _ _ _ ha hx hb ↦ by
    rw [symm_map]
    exact hH.map_mem ha hx hb

/-- The concatenation of integer graded homotopies is integer graded. -/
theorem IsIntGraded.trans [CharP R 2] {k : UngradedAInfinityBimoduleHom Mm Mm'}
    {H' : Homotopy g k} (hH : H.IsIntGraded 𝒜 ℬ ℳ ℳ') (hH' : H'.IsIntGraded 𝒜 ℬ ℳ ℳ') :
    (H.trans H').IsIntGraded 𝒜 ℬ ℳ ℳ' := fun _ _ _ _ _ _ _ _ ha hx hb ↦ by
  rw [trans_map, _root_.add_apply, _root_.add_apply, LinearMap.add_apply]
  exact add_mem (hH.map_mem ha hx hb) (hH'.map_mem ha hx hb)

end IsIntGraded

section ToGradedHomotopy

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {Mm : UngradedAInfinityBimodule dA dB M}
  {Mm' : UngradedAInfinityBimodule dA dB N} {f g : UngradedAInfinityBimoduleHom Mm Mm'}

variable [CharP R 2] (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  {G : InternalGrading R M ℤ} {G' : InternalGrading R N ℤ} (hG : Mm.IsIntGraded 𝒜 ℬ G.piece)
  (hG' : Mm'.IsIntGraded 𝒜 ℬ G'.piece) (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece)
  (hg : g.IsIntGraded 𝒜 ℬ G.piece G'.piece)

/-- The suspended homotopy equation of the Taylor map of a homotopy `H` of ungraded bimodules, in
characteristic two: the Koszul twist of an odd map is the identity, so the bar map of `H` is the
bicofree lift of its Taylor map, and on pure words the equation is the relation of `H`. -/
private theorem taylor_sub_taylor (H : Homotopy f g) :
    (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf).taylor -
        (g.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hg).taylor =
      (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').taylor ∘ₗ (Comodule.Hom.cofreeLift
          (TensorProduct.map
            ((TensorWords.grading (h𝒜.toAInfinityAlgebra.grading.shift 1)).koszulTwist (-1))
            (AInfinityBimodule.taylorOfMultilinear H.map) ∘ₗ
            Comodule.leftCoactRTensor (TensorWords R B)
              (Comodule.leftCofreeCoact R (TensorWords R A) M))).toLinearMap +
        AInfinityBimodule.taylorOfMultilinear H.map ∘ₗ
          (Mm.toAInfinityBimodule h𝒜 hℬ G hG).barDifferential := by
  have hb : Comodule.Hom.cofreeLift
      ((AInfinityBimodule.taylorOfMultilinear H.map).lTensor (TensorWords R A) ∘ₗ
        Comodule.leftCoactRTensor (TensorWords R B)
          (Comodule.leftCofreeCoact R (TensorWords R A) M)) =
      Comodule.bicofreeLift (AInfinityBimodule.taylorOfMultilinear H.map) := by
    refine Comodule.Hom.toLinearMap_injective ?_
    simp only [Comodule.bicofreeLift_toLinearMap, Comodule.Hom.cofreeLift_toLinearMap,
      Comodule.cofree_coact, Comodule.cofreeCoact_def]
  rw [InternalGrading.koszulTwist_eq_id_of_charTwo, ← LinearMap.lTensor_def, hb,
    taylor_toAInfinityBimoduleHom, taylor_toAInfinityBimoduleHom]
  refine TensorWords.linearMap_ext_threefold R A fun i j a x b ↦ ?_
  have hH := AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod H.map
  rw [LinearMap.sub_apply, AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod,
    AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).apply_barDifferential_tmul_of_tprod_of_charTwo
      fun i j a b x ↦ hH i j a b x,
    TensorWords.of_tprod_eq_subword, TensorWords.of_tprod_eq_subword,
    Comodule.bicofreeLift_tmul_subword]
  simp only [map_sum, zero_add]
  rw [← ungradedBimoduleComp_eq_sum_sum_subword
    (fun i j a b y ↦
      (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').taylor_tmul_of_tprod_of_charTwo i j a y b)
    fun i j a b x ↦ hH i j a b x, UngradedAInfinityBimodule.toAInfinityBimodule_ungradedAct,
    UngradedAInfinityBimodule.toAInfinityBimodule_ungradedAct]
  -- In characteristic two the defect `f - g` of the relation of `H` is `f + g`.
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo R, ← H.stasheff i j a b x]
  abel

/-- **An integer graded homotopy is a homotopy of the graded morphisms, in characteristic two.**
Over a ring of characteristic two, let `f` and `g` be integer graded morphisms between ungraded
`A∞` bimodules over nonunital DG algebras `(A, dA)` and `(B, dB)`, integer graded by the pieces of
internal gradings `G` and `G'`, and `H` a homotopy between them whose component `h_{i,1,j}` has
degree `-i - j - 1`. Then `H` is a homotopy between the morphisms `f.toAInfinityBimoduleHom` and
`g.toAInfinityBimoduleHom` of `ℤ`-graded `A∞` bimodules, with the same components
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.component_toGradedHomotopy`). This is the converse
of `TauCeti.AInfinityBimoduleHom.Homotopy.toUngradedHomotopy`. -/
noncomputable def toGradedHomotopy (H : Homotopy f g)
    (hH : H.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    AInfinityBimoduleHom.Homotopy (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf)
      (g.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hg) :=
  AInfinityBimoduleHom.Homotopy.ofTaylor (AInfinityBimodule.taylorOfMultilinear H.map)
    (isHomogeneous_taylorOfMultilinear h𝒜 hℬ hG hG' H.map (-1)
      fun _ _ _ _ _ _ _ _ ha hx hb ↦ by
        simpa only [← sub_eq_add_neg] using hH.map_mem ha hx hb)
    (taylor_sub_taylor h𝒜 hℬ hG hG' hf hg H)

variable {h𝒜 hℬ hG hG' hf hg}

/-- The Taylor map of the graded homotopy built from an integer graded homotopy `H` is the
component `h_{i,1,j}` on the summand `A^{⊗ i} ⊗ M ⊗ B^{⊗ j}`. -/
@[simp]
theorem taylor_toGradedHomotopy (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    (H.toGradedHomotopy h𝒜 hℬ hG hG' hf hg hH).taylor =
      AInfinityBimodule.taylorOfMultilinear H.map :=
  AInfinityBimoduleHom.Homotopy.taylor_ofTaylor ..

/-- The component of the graded homotopy built from an integer graded homotopy `H`, with `i` left
and `j` right inputs, is the component `h_{i,1,j}`. -/
@[simp]
theorem component_toGradedHomotopy (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 ℬ G.piece G'.piece)
    (i j : ℕ) (x : M) (a : Fin i → A) (b : Fin j → B) :
    (H.toGradedHomotopy h𝒜 hℬ hG hG' hf hg hH).component i j x a b = H.map i j a b x := by
  rw [← AInfinityBimoduleHom.Homotopy.ungradedMap_apply,
    ← AInfinityBimoduleHom.Homotopy.taylor_tmul_of_tprod_of_charTwo, taylor_toGradedHomotopy,
    AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]

/-- **The construction sends the zero homotopy to the zero homotopy.** -/
@[simp]
theorem toGradedHomotopy_refl :
    (refl f).toGradedHomotopy h𝒜 hℬ hG hG' hf hf isIntGraded_refl =
      AInfinityBimoduleHom.Homotopy.refl (f.toAInfinityBimoduleHom h𝒜 hℬ hG hG' hf) := by
  refine AInfinityBimoduleHom.Homotopy.ext_component fun i j ↦ ?_
  ext x a b
  simp

/-- **The construction preserves reversal of homotopies.** In characteristic two the reversed
graded homotopy, with negated components, has the same components. -/
@[simp]
theorem toGradedHomotopy_symm (H : Homotopy f g) (hH : H.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    H.symm.toGradedHomotopy h𝒜 hℬ hG hG' hg hf hH.symm =
      (H.toGradedHomotopy h𝒜 hℬ hG hG' hf hg hH).symm := by
  refine AInfinityBimoduleHom.Homotopy.ext_component fun i j ↦ ?_
  ext x a b
  simp [symm_map, neg_eq_self_of_charTwo R]

/-- **The construction preserves concatenation of homotopies.** -/
@[simp]
theorem toGradedHomotopy_trans {k : UngradedAInfinityBimoduleHom Mm Mm'}
    (hk : k.IsIntGraded 𝒜 ℬ G.piece G'.piece) (H : Homotopy f g) (H' : Homotopy g k)
    (hH : H.IsIntGraded 𝒜 ℬ G.piece G'.piece) (hH' : H'.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    (H.trans H').toGradedHomotopy h𝒜 hℬ hG hG' hf hk (hH.trans hH') =
      (H.toGradedHomotopy h𝒜 hℬ hG hG' hf hg hH).trans
        (H'.toGradedHomotopy h𝒜 hℬ hG hG' hg hk hH') := by
  refine AInfinityBimoduleHom.Homotopy.ext_component fun i j ↦ ?_
  ext x a b
  simp [trans_map]

end ToGradedHomotopy

end Homotopy

end UngradedAInfinityBimoduleHom

namespace AInfinityBimoduleHom

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA}
  {hℬ : IsNonUnitalDGAlgebra ℬ dB} [CharP R 2]
  {MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M}
  {NN : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra N}

/-- **The components of a morphism of `ℤ`-graded bimodules are integer graded.** In
characteristic two, the ungraded morphism of a morphism of `ℤ`-graded `A∞` bimodules over
nonunital DG algebras is integer graded by the gradings of the bimodules: `f_{i,1,j}` has
cohomological degree `-i - j`. -/
theorem isIntGraded_toUngradedAInfinityBimoduleHom (f : AInfinityBimoduleHom MM NN) :
    f.toUngradedAInfinityBimoduleHom.IsIntGraded 𝒜 ℬ MM.grading.piece NN.grading.piece := by
  intro i j d a p x e b ha hx hb
  rw [toUngradedAInfinityBimoduleHom_map]
  exact f.component_mem_piece i j hx a d (fun k ↦ h𝒜.mem_toAInfinityAlgebra_grading_piece.2 (ha k))
    b e fun k ↦ hℬ.mem_toAInfinityAlgebra_grading_piece.2 (hb k)

/-- **The components of a homotopy of morphisms of `ℤ`-graded bimodules are integer graded.** In
characteristic two, the ungraded homotopy of a homotopy of morphisms of `ℤ`-graded `A∞` bimodules
over nonunital DG algebras is integer graded by the gradings of the bimodules: `h_{i,1,j}` has
cohomological degree `-i - j - 1`. -/
theorem Homotopy.isIntGraded_toUngradedHomotopy {f g : AInfinityBimoduleHom MM NN}
    (H : Homotopy f g) :
    H.toUngradedHomotopy.IsIntGraded 𝒜 ℬ MM.grading.piece NN.grading.piece := by
  intro i j d a p x e b ha hx hb
  rw [Homotopy.toUngradedHomotopy_map]
  convert H.component_mem_piece i j hx a d
    (fun k ↦ h𝒜.mem_toAInfinityAlgebra_grading_piece.2 (ha k)) b e
    (fun k ↦ hℬ.mem_toAInfinityAlgebra_grading_piece.2 (hb k)) using 2
  ring

end AInfinityBimoduleHom

end TauCeti
