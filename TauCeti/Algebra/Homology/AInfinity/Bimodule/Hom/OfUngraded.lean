/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.OfUngraded
import TauCeti.Algebra.CharP.Two

/-!
# Integer gradings of morphisms of ungraded `A∞` bimodules in characteristic two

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

This is the comparison of the morphisms of type `AA` bimodules of bordered Floer theory with those
of Tau Ceti's general theory, the two-sided counterpart of
`TauCeti.UngradedAInfinityRightModuleHom.toAInfinityRightModuleHom`.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.IsIntGraded`: the component `f_{i,1,j}` of a morphism of
  ungraded `A∞` bimodules has cohomological degree `-i - j`.
* `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom`: in characteristic two, an integer
  graded morphism of integer graded bimodules, as a morphism of `ℤ`-graded `A∞` bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.component_toAInfinityBimoduleHom`: the components of the
  graded morphism are those of the ungraded morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom_id` and
  `TauCeti.UngradedAInfinityBimoduleHom.toAInfinityBimoduleHom_comp`: the construction preserves
  identities and composites.
* `TauCeti.AInfinityBimoduleHom.isIntGraded_toUngradedAInfinityBimoduleHom`: the components of a
  morphism of `ℤ`-graded bimodules are integer graded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂` and
  their morphisms, with and without gradings).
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
`g_{p,1,j-q}(a₁, …, a_p, f_{i-p,1,q}(a_{p+1}, …, aᵢ, x, b₁, …, b_q), b_{q+1}, …, bⱼ)`, whose
degrees add up to `d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ - i - j`. -/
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
  -- Split the degrees of the left inputs after the first `r` and those of the right inputs after
  -- the first `s`.
  have hsplit {n k : ℕ} (c : Fin n → ℤ) (hk : k ≤ n) :
      ∑ l, c l = ∑ l : Fin k, c ⟨l, by omega⟩ + ∑ l : Fin (n - k), c ⟨k + l, by omega⟩ := by
    rw [← Fin.sum_congr' c (Nat.add_sub_cancel' hk), Fin.sum_univ_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun l _ ↦ congrArg c (Fin.ext (by simp))
  convert h using 2
  rw [hsplit d hr, hsplit e hs]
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

/-- The Taylor map of an integer graded morphism has degree zero in the suspended gradings. -/
private theorem isHomogeneous_taylorOfMultilinear (f : UngradedAInfinityBimoduleHom Mm Mm')
    (hf : f.IsIntGraded 𝒜 ℬ G.piece G'.piece) :
    LinearMap.IsHomogeneous (AInfinityBimodule.taylorOfMultilinear f.map)
      (AInfinityBimodule.barGrading h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra
        (Mm.toAInfinityBimodule h𝒜 hℬ G hG).grading).piece
      ((Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').grading.shift 1).piece 0 := by
  rw [UngradedAInfinityBimodule.toAInfinityBimodule_grading,
    UngradedAInfinityBimodule.toAInfinityBimodule_grading]
  refine AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem _ _ G
    fun i j a d ha x p hx b e hb ↦ ?_
  simp only [InternalGrading.shift_piece, h𝒜.mem_toAInfinityAlgebra_grading_piece,
    hℬ.mem_toAInfinityAlgebra_grading_piece] at ha hb hx ⊢
  rw [AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]
  have h := hf.map_mem ha hx hb
  -- The suspension raises each of the `i + 1 + j` input degrees and the output degree by one,
  -- which the component of degree `-i - j` compensates.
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
    -- The operations of the graded bimodule are those of the ungraded bimodule.
    have hact : (Mm.toAInfinityBimodule h𝒜 hℬ G hG).ungradedAct = Mm.act := by
      rw [← AInfinityBimodule.toUngradedAInfinityBimodule_act_eq,
        UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule]
    have hact' : (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').ungradedAct = Mm'.act := by
      rw [← AInfinityBimodule.toUngradedAInfinityBimodule_act_eq,
        UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule]
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      (Mm.toAInfinityBimodule h𝒜 hℬ G hG).apply_barDifferential_tmul_of_tprod_of_charTwo
        fun i j a b x ↦ hf i j a b x,
      TensorWords.of_tprod_eq_subword, TensorWords.of_tprod_eq_subword,
      AInfinityBimoduleHom.bicofreeLift_tmul_subword]
    simp only [map_sum, zero_add]
    rw [← ungradedBimoduleComp_eq_sum_sum_subword
      (fun i j a b y ↦
        (Mm'.toAInfinityBimodule h𝒜 hℬ G' hG').taylor_tmul_of_tprod_of_charTwo i j a y b)
      fun i j a b x ↦ hf i j a b x, hact, hact']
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
    (isHomogeneous_taylorOfMultilinear h𝒜 hℬ hG hG' f hf)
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

end AInfinityBimoduleHom

end TauCeti
