/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.StrictUnit
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Opposite

/-!
# Opposites of morphisms of ungraded `A∞` bimodules

An ungraded `A∞` bimodule `_B M_A` has an opposite `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`
(`TauCeti.UngradedAInfinityBimodule.op`), with the two sides exchanged and the inputs on each side
reversed. This file does the same with morphisms and homotopies: a morphism `f` from `M` to `M'`
gives a morphism from the opposite of `M` to the opposite of `M'` with the components

`f^op_{j,1,i}(c₁, …, cⱼ, m, e₁, …, eᵢ) = f_{i,1,j}(unop eᵢ, …, unop e₁, m, unop cⱼ, …, unop c₁)`,

and likewise for a homotopy. Opposites preserve identities, composites and strict unitality. So a
statement about the right action of bimodules which is functorial in the bimodule, such as the
homotopy invariance of the box tensor product of a type `AA` bimodule with a type `D` structure,
gives the corresponding statement about the left action.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.op`: the opposite of a morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.op`: the opposite of a homotopy.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.op_id` and
  `TauCeti.UngradedAInfinityBimoduleHom.op_comp`: opposites preserve identities and composites.
* `TauCeti.UngradedAInfinityBimoduleHom.isStrictlyUnital_op_iff` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.isStrictlyUnital_op_iff`: opposites of morphisms
  and homotopies are strictly unital exactly when these are.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules and their
  morphisms).
-/

public section

open MulOpposite

namespace TauCeti

open UngradedAInfinityBimodule (opFamily opFamily_apply ungradedBimoduleComp_op
  ungradedStasheffDiff_add_ungradedStasheffMul_op)

namespace UngradedAInfinityBimoduleHom

variable {R A B M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}
  {S T : Type*}

/-- The relation with `j` left and `i` right inputs of a family read on exchanged, reversed inputs
is the relation of the family with `i` left and `j` right inputs on the reversed tuples. -/
private theorem relationLHS_opFamily
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) (m : M) :
    relationLHS Mm.op Mm'.op (opFamily F) j i c e m =
      relationLHS Mm Mm' F i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l)))
        m := by
  have h := LinearMap.congr_fun (ungradedStasheffDiff_add_ungradedStasheffMul_op F _
    (opFamily_apply F) dB dA j i c e) m
  simp only [LinearMap.add_apply] at h
  rw [relationLHS_def, relationLHS_def,
    ungradedBimoduleComp_op F _ (opFamily_apply F) Mm.act _ Mm.op_act,
    ungradedBimoduleComp_op Mm'.act _ Mm'.op_act F _ (opFamily_apply F)]
  simp only [add_assoc] at h ⊢
  rw [h]

/-- **The opposite of a morphism.** A morphism `f` of ungraded `A∞` bimodules `_B M_A → _B M'_A` is
a morphism between the opposite bimodules `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ} → _{Aᵐᵒᵖ} M'_{Bᵐᵒᵖ}`
(`TauCeti.UngradedAInfinityBimodule.op`), with the two sides exchanged and the inputs on each side
reversed. -/
noncomputable def op (f : UngradedAInfinityBimoduleHom Mm Mm') :
    UngradedAInfinityBimoduleHom Mm.op Mm'.op where
  map := opFamily f.map
  stasheff j i c e m := (relationLHS_def _ j i c e m).symm.trans <| by
    rw [relationLHS_opFamily, relationLHS_eq_zero]

/-- The component `f^op_{j,1,i}(c₁, …, cⱼ, ·, e₁, …, eᵢ)` of the opposite of `f` is the component
`f_{i,1,j}(unop eᵢ, …, unop e₁, ·, unop cⱼ, …, unop c₁)`. -/
@[simp]
theorem op_map_apply (f : UngradedAInfinityBimoduleHom Mm Mm') (j i : ℕ) (c : Fin j → Aᵐᵒᵖ)
    (e : Fin i → Bᵐᵒᵖ) :
    f.op.map j i c e =
      f.map i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))) := by
  rw [op, opFamily_apply]

/-- A component of the opposite of `f` vanishes exactly when the corresponding component of `f`
does. -/
@[simp]
theorem op_map_eq_zero_iff {f : UngradedAInfinityBimoduleHom Mm Mm'} {i j : ℕ} :
    f.op.map j i = 0 ↔ f.map i j = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine MultilinearMap.ext fun b => MultilinearMap.ext fun a => ?_
    have hop : f.map i j b a = f.op.map j i (fun l => MulOpposite.op (a (Fin.rev l)))
        fun l => MulOpposite.op (b (Fin.rev l)) := by simp
    rw [hop, h, zero_apply, zero_apply, zero_apply, zero_apply]
  · ext c e m
    simp [h]

/-- If, for each number of right inputs, the components of `f` vanish from some number of left
inputs on, then, for each number of left inputs, those of its opposite vanish from some number of
right inputs on. -/
theorem exists_op_map_eq_zero (f : UngradedAInfinityBimoduleHom Mm Mm')
    (h : ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0) (j : ℕ) : ∃ K, ∀ n, K ≤ n → f.op.map j n = 0 :=
  (h j).imp fun _ hK n hn => op_map_eq_zero_iff.2 (hK n hn)

/-- The opposite of the identity morphism is the identity morphism. -/
@[simp]
theorem op_id [CharP R 2] : (id Mm).op = id Mm.op := by
  ext j i c e m
  rw [op_map_apply]
  rcases j with _ | j <;> rcases i with _ | i <;> simp

/-- The opposite of a composite is the composite of the opposites, in the same order. -/
theorem op_comp [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') : (g.comp f).op = g.op.comp f.op := by
  ext j i c e m
  rw [op_map_apply, comp_map_apply, comp_map_apply,
    ungradedBimoduleComp_op g.map _ g.op_map_apply f.map _ f.op_map_apply]

/-- If, for each number of right inputs, the components of `f` and of `g` vanish from some number of
left inputs on, so do those of `g ∘ f`. This is the counterpart for left inputs of
`TauCeti.UngradedAInfinityBimoduleHom.exists_comp_map_eq_zero`. -/
theorem exists_comp_map_eq_zero_left [CharP R 2] (g : UngradedAInfinityBimoduleHom Mm' Mm'')
    (f : UngradedAInfinityBimoduleHom Mm Mm') (hf : ∀ j, ∃ K, ∀ n, K ≤ n → f.map n j = 0)
    (hg : ∀ j, ∃ K, ∀ n, K ≤ n → g.map n j = 0) (j : ℕ) :
    ∃ K, ∀ n, K ≤ n → (g.comp f).map n j = 0 :=
  (g.op.exists_comp_map_eq_zero f.op (f.exists_op_map_eq_zero hf) (g.exists_op_map_eq_zero hg)
    j).imp fun _ hK n hn => op_map_eq_zero_iff.1 (by rw [op_comp, hK n hn])

/-- The opposite of a morphism is strictly unital exactly when the morphism is, for the unopposed
units with the two sides exchanged. -/
theorem isStrictlyUnital_op_iff {f : UngradedAInfinityBimoduleHom Mm Mm'} {ιB : S → Bᵐᵒᵖ}
    {ιA : T → Aᵐᵒᵖ} :
    f.op.IsStrictlyUnital ιA ιB ↔
      f.IsStrictlyUnital (fun s => unop (ιB s)) fun t => unop (ιA t) := by
  refine ⟨fun h => isStrictlyUnital_iff.2 fun i j b a hu => ?_,
    fun h => isStrictlyUnital_iff.2 fun j i c e hu => ?_⟩
  · have hop : f.map i j b a =
        f.op.map j i (fun l => MulOpposite.op (a (Fin.rev l)))
          fun l => MulOpposite.op (b (Fin.rev l)) := by simp
    rw [hop]
    rcases hu with ⟨l, s, hl⟩ | ⟨l, t, hl⟩
    · exact h.map_eq_zero_of_right _ (l := Fin.rev l) (t := s) (by simp [hl])
    · exact h.map_eq_zero_of_left _ (l := Fin.rev l) (s := t) (by simp [hl])
  · rw [op_map_apply]
    rcases hu with ⟨l, t, hl⟩ | ⟨l, s, hl⟩
    · exact h.map_eq_zero_of_right _ (l := Fin.rev l) (t := t) (by simp [hl])
    · exact h.map_eq_zero_of_left _ (l := Fin.rev l) (s := s) (by simp [hl])

/-- **The opposite of a strictly unital morphism is strictly unital**, for the opposites of the
units on the right, which become units on the left, and conversely. -/
theorem IsStrictlyUnital.op {f : UngradedAInfinityBimoduleHom Mm Mm'} {ιB : S → Bᵐᵒᵖ}
    {ιA : T → A} (h : f.IsStrictlyUnital (fun s => unop (ιB s)) ιA) :
    f.op.IsStrictlyUnital (fun t => MulOpposite.op (ιA t)) ιB :=
  isStrictlyUnital_op_iff.2 (by simpa only [unop_op] using h)

namespace Homotopy

variable {f g : UngradedAInfinityBimoduleHom Mm Mm'}

/-- **The opposite of a homotopy** between `f` and `g` is a homotopy between their opposites, with
the two sides exchanged and the inputs on each side reversed. -/
noncomputable def op (H : Homotopy f g) : Homotopy f.op g.op where
  map := opFamily H.map
  stasheff j i c e m := (relationLHS_def _ j i c e m).symm.trans <| by
    rw [relationLHS_opFamily, H.relationLHS_eq, op_map_apply, op_map_apply]

/-- The component `h^op_{j,1,i}(c₁, …, cⱼ, ·, e₁, …, eᵢ)` of the opposite of `H` is the component
`h_{i,1,j}(unop eᵢ, …, unop e₁, ·, unop cⱼ, …, unop c₁)`. -/
@[simp]
theorem op_map_apply (H : Homotopy f g) (j i : ℕ) (c : Fin j → Aᵐᵒᵖ) (e : Fin i → Bᵐᵒᵖ) :
    H.op.map j i c e =
      H.map i j (fun l => unop (e (Fin.rev l))) (fun l => unop (c (Fin.rev l))) := by
  rw [op, opFamily_apply]

/-- If, for each number of right inputs, the components of `H` vanish from some number of left
inputs on, then, for each number of left inputs, those of its opposite vanish from some number of
right inputs on. -/
theorem exists_op_map_eq_zero (H : Homotopy f g) (h : ∀ j, ∃ K, ∀ n, K ≤ n → H.map n j = 0)
    (j : ℕ) : ∃ K, ∀ n, K ≤ n → H.op.map j n = 0 :=
  (h j).imp fun _ hK n hn => by
    ext c e m
    simp [hK n hn]

/-- The opposite of a homotopy is strictly unital exactly when the homotopy is, for the unopposed
units with the two sides exchanged. -/
theorem isStrictlyUnital_op_iff {H : Homotopy f g} {ιB : S → Bᵐᵒᵖ}
    {ιA : T → Aᵐᵒᵖ} :
    H.op.IsStrictlyUnital ιA ιB ↔
      H.IsStrictlyUnital (fun s => unop (ιB s)) fun t => unop (ιA t) := by
  refine ⟨fun h => isStrictlyUnital_iff.2 fun i j b a hu => ?_,
    fun h => isStrictlyUnital_iff.2 fun j i c e hu => ?_⟩
  · have hop : H.map i j b a =
        H.op.map j i (fun l => MulOpposite.op (a (Fin.rev l)))
          fun l => MulOpposite.op (b (Fin.rev l)) := by simp
    rw [hop]
    rcases hu with ⟨l, s, hl⟩ | ⟨l, t, hl⟩
    · exact h.map_eq_zero_of_right _ (l := Fin.rev l) (t := s) (by simp [hl])
    · exact h.map_eq_zero_of_left _ (l := Fin.rev l) (s := t) (by simp [hl])
  · rw [op_map_apply]
    rcases hu with ⟨l, t, hl⟩ | ⟨l, s, hl⟩
    · exact h.map_eq_zero_of_right _ (l := Fin.rev l) (t := t) (by simp [hl])
    · exact h.map_eq_zero_of_left _ (l := Fin.rev l) (s := s) (by simp [hl])

/-- **The opposite of a strictly unital homotopy is strictly unital**, for the opposites of the
units on the right, which become units on the left, and conversely. -/
theorem IsStrictlyUnital.op {H : Homotopy f g} {ιB : S → Bᵐᵒᵖ}
    {ιA : T → A} (h : H.IsStrictlyUnital (fun s => unop (ιB s)) ιA) :
    H.op.IsStrictlyUnital (fun t => MulOpposite.op (ιA t)) ιB :=
  isStrictlyUnital_op_iff.2 (by simpa only [unop_op] using h)

end Homotopy

end UngradedAInfinityBimoduleHom

end TauCeti
