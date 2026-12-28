/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Bases of the middle term of a short exact sequence, with arbitrary lifts

Let `0 → A → B → C → 0` be a short exact sequence of modules, given by an injective linear map
`f : A →ₗ[R] B` and a linear map `g : B →ₗ[R] C` with `Function.Exact f g`. A basis `a` of `A`,
a basis `c` of `C` and any family `s` of lifts of `c` through `g` combine into the basis
`Module.Basis.ofExactLift` of `B`, indexed by the sum of the two index types: it is `f ∘ a` on
the left summand and `s` on the right summand.

Unlike Mathlib's `ModuleCat.Basis.ofShortExact` and `Module.Basis.sumQuot`, which fix one choice
of lifts, the lifts here are arbitrary. This is what the bracket determinants `[a s / b]` of
Reidemeister torsion need: in a short exact sequence, the determinant of `ofExactLift a c s`
with respect to a basis of `B` changes by `a.det a' * c.det c'` when `a`, `c` are replaced by
`a'`, `c'`, and does not depend on the lifts at all (`Module.Basis.det_ofExactLift`), because the
transition matrix between two such bases is block upper triangular
(`Module.Basis.toMatrix_ofExactLift`).

## Main declarations

* `Module.Basis.ofExactLift`: the basis of `B` assembled from `a`, `c` and the lifts `s`.
* `Module.Basis.eq_ofExactLift`: every basis of `B` made of the image of `a` followed by lifts
  of `c` is of this form.
* `Module.Basis.eq_reindex_ofExactLift`: the same for a basis indexed by `Fin (m + n)`.
* `Module.Basis.coe_reindex_ofExactLift`: indexed by `Fin (m + n)`, the basis `ofExactLift` is
  `Fin.append (f ∘ a) s`.
* `Module.Basis.coe_reindex_finAddFlip_ofExactLift`: further reindexed by `finAddFlip`, it is
  `Fin.append s (f ∘ a)`.
* `Module.Basis.exists_coe_eq_append_lift`: for surjective `g`, some lifts `s` of `c` give such a
  basis `Fin.append (f ∘ a) s`.
* `Module.Basis.exists_coe_eq_cons_lift`: when the kernel of `g` is the line spanned by `v ≠ 0`,
  the vector `v` followed by lifts `s` of `c` is a basis `Fin.cons v s`.
* `Module.Basis.exists_coe_eq_append_sixTerm`: iterating this along a six-term exact sequence
  `0 → A₁ → ⋯ → A₆ → 0` gives bases of `A₂`, …, `A₅` adapted to the sequence.
* `Module.Basis.ofExactLift_det_eq_mul`: the determinant with respect to such a basis of a family
  made of images of a family `x` of `A` and of lifts of a family `y` of `C` is
  `a.det x * c.det y`.
* `Module.Basis.ofExactLift_det_ofExactLift`: the determinant of one such basis with respect to
  another is `a.det a' * c.det c'`.
* `Module.Basis.det_ofExactLift`: the corresponding transformation law for the determinant with
  respect to an arbitrary basis of `B`.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3.
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §1.
-/

public section

noncomputable section

namespace Module.Basis

section Semiring

variable {R A B C : Type*} [Semiring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} {κ σ : Type*}
  (hf : Function.Injective f) (hfg : Function.Exact f g)

/-- The splitting `B ≃ₗ[R] A × C` of a short exact sequence determined by lifts `s` of a basis of
`C`. -/
private def exactLiftEquiv (c : Basis σ R C) (s : σ → B) (hs : ∀ j, g (s j) = c j) :
    B ≃ₗ[R] A × C :=
  (hfg.splitSurjectiveEquiv hf ⟨c.constr ℕ s, c.ext fun j ↦ by simp [hs]⟩).val

variable {hf hfg}

private theorem exactLiftEquiv_apply (c : Basis σ R C) (s : σ → B) (hs : ∀ j, g (s j) = c j)
    (x : A) : exactLiftEquiv hf hfg c s hs (f x) = (x, 0) := by
  rw [exactLiftEquiv, ← LinearEquiv.eq_symm_apply]
  exact LinearMap.congr_fun (hfg.splitSurjectiveEquiv hf _).property.1 x

private theorem exactLiftEquiv_apply_snd (c : Basis σ R C) (s : σ → B)
    (hs : ∀ j, g (s j) = c j) (y : B) : (exactLiftEquiv hf hfg c s hs y).2 = g y := by
  rw [exactLiftEquiv]
  exact (LinearMap.congr_fun (hfg.splitSurjectiveEquiv hf _).property.2 y).symm

private theorem exactLiftEquiv_symm_inr (c : Basis σ R C) (s : σ → B)
    (hs : ∀ j, g (s j) = c j) (j : σ) : (exactLiftEquiv hf hfg c s hs).symm (0, c j) = s j := by
  let l : { l : C →ₗ[R] B // g ∘ₗ l = .id } := ⟨c.constr ℕ s, c.ext fun j ↦ by simp [hs]⟩
  -- The inverse of `splitSurjectiveEquiv` sends a splitting `e` to the section `e.symm ∘ₗ inr`,
  -- so the first step holds by definition.
  calc (exactLiftEquiv hf hfg c s hs).symm (0, c j)
      = ((hfg.splitSurjectiveEquiv hf).symm (hfg.splitSurjectiveEquiv hf l)).val (c j) := rfl
    _ = s j := by rw [Equiv.symm_apply_apply, constr_basis]

variable (hf hfg)

/-- In a short exact sequence `0 → A → B → C → 0`, a basis `a` of `A`, a basis `c` of `C` and
lifts `s` of the vectors of `c` through `B → C` together form a basis of `B`, indexed by
`κ ⊕ σ`: the image of `a` on the left summand and the lifts `s` on the right summand. -/
def ofExactLift (a : Basis κ R A) (c : Basis σ R C) (s : σ → B) (hs : ∀ j, g (s j) = c j) :
    Basis (κ ⊕ σ) R B :=
  (a.prod c).map (exactLiftEquiv hf hfg c s hs).symm

variable (a : Basis κ R A) (c : Basis σ R C) (s : σ → B) (hs : ∀ j, g (s j) = c j)

/-- On the left summand, `ofExactLift` is the image of the basis `a` of `A`. -/
@[simp]
theorem ofExactLift_inl (i : κ) : ofExactLift hf hfg a c s hs (Sum.inl i) = f (a i) := by
  rw [ofExactLift, map_apply, LinearEquiv.symm_apply_eq, exactLiftEquiv_apply]
  ext <;> simp

/-- On the right summand, `ofExactLift` is the chosen family `s` of lifts. -/
@[simp]
theorem ofExactLift_inr (j : σ) : ofExactLift hf hfg a c s hs (Sum.inr j) = s j := by
  rw [ofExactLift, map_apply, ← exactLiftEquiv_symm_inr (hf := hf) (hfg := hfg) c s hs j]
  congr 1
  ext <;> simp

/-- The coordinates of a vector of `B` on the right summand of `ofExactLift` are the coordinates
of its image in `C`. -/
@[simp]
theorem ofExactLift_repr_inr (y : B) (j : σ) :
    (ofExactLift hf hfg a c s hs).repr y (Sum.inr j) = c.repr (g y) j := by
  simp [ofExactLift, prod_repr_inr, exactLiftEquiv_apply_snd]

/-- The coordinates of a vector of `A`, viewed in `B`, on the left summand of `ofExactLift` are
its coordinates in `a`. -/
@[simp]
theorem ofExactLift_repr_apply_inl (x : A) (i : κ) :
    (ofExactLift hf hfg a c s hs).repr (f x) (Sum.inl i) = a.repr x i := by
  simp [ofExactLift, prod_repr_inl, exactLiftEquiv_apply]

/-- A basis of `B` indexed by `κ ⊕ σ` that is the image of the basis `a` of `A` on the left
summand, and whose vectors on the right summand lift the basis `c` of `C`, is the basis
`ofExactLift` with these lifts. -/
theorem eq_ofExactLift (b : Basis (κ ⊕ σ) R B) (hb : ∀ i, b (.inl i) = f (a i))
    (hb' : ∀ j, g (b (.inr j)) = c j) :
    b = ofExactLift hf hfg a c (fun j ↦ b (.inr j)) hb' :=
  eq_of_apply_eq fun | .inl i => by simp [hb] | .inr j => by simp

/-- A basis of `B` indexed by `Fin (m + n)` that is the image of the basis `a` of `A` on the first
`m` indices, and whose last `n` vectors lift the basis `c` of `C`, is the basis `ofExactLift`
with these lifts, reindexed by `finSumFinEquiv`. -/
theorem eq_reindex_ofExactLift {m n : ℕ} (a : Basis (Fin m) R A) (c : Basis (Fin n) R C)
    (b : Basis (Fin (m + n)) R B) (hb : ∀ i, b (Fin.castAdd n i) = f (a i))
    (hb' : ∀ j, g (b (Fin.natAdd m j)) = c j) :
    b = (ofExactLift hf hfg a c (fun j ↦ b (Fin.natAdd m j)) hb').reindex finSumFinEquiv :=
  eq_of_apply_eq fun k ↦ by induction k using Fin.addCases <;> simp [hb]

/-- Reindexed by `finSumFinEquiv`, the basis `ofExactLift` lists the image of the basis `a` of `A`
followed by the lifts `s`. -/
theorem coe_reindex_ofExactLift {m n : ℕ} (a : Basis (Fin m) R A) (c : Basis (Fin n) R C)
    (s : Fin n → B) (hs : ∀ j, g (s j) = c j) :
    ⇑((ofExactLift hf hfg a c s hs).reindex finSumFinEquiv) = Fin.append (f ∘ a) s := by
  funext j
  induction j using Fin.addCases <;> simp

/-- Reindexed by `finSumFinEquiv` and then by the block swap `finAddFlip`, the basis
`ofExactLift` lists the lifts `s` followed by the image of the basis `a` of `A`. -/
theorem coe_reindex_finAddFlip_ofExactLift {m n : ℕ} (a : Basis (Fin m) R A)
    (c : Basis (Fin n) R C) (s : Fin n → B) (hs : ∀ j, g (s j) = c j) :
    ⇑(((ofExactLift hf hfg a c s hs).reindex finSumFinEquiv).reindex finAddFlip) =
      Fin.append s (f ∘ a) := by
  rw [coe_reindex, coe_reindex_ofExactLift]
  funext j
  induction j using Fin.addCases with
  | left j => simp [(Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd j m).symm]
  | right i => simp [(Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i n).symm]

include hf hfg in
/-- In a short exact sequence `0 → A → B → C → 0`, a basis `a` of `A` and a basis `c` of `C`
indexed by `Fin m` and `Fin n` give lifts `s` of `c` and a basis of `B` indexed by `Fin (m + n)`
that lists the image of `a` followed by `s`. -/
theorem exists_coe_eq_append_lift (hg : Function.Surjective g) {m n : ℕ} (a : Basis (Fin m) R A)
    (c : Basis (Fin n) R C) :
    ∃ (s : Fin n → B) (b : Basis (Fin (m + n)) R B), g ∘ s = c ∧ ⇑b = Fin.append (f ∘ a) s :=
  ⟨Function.surjInv hg ∘ c, _, funext fun _ ↦ Function.surjInv_eq hg _,
    coe_reindex_ofExactLift hf hfg a c _ fun _ ↦ Function.surjInv_eq hg _⟩

end Semiring

section Ring

/-- Let the kernel of `g : B → C` be the line spanned by a nonzero vector `v`. Then `v`, followed by
lifts `s` of a basis of `C`, is a basis of `B`. -/
theorem exists_coe_eq_cons_lift {R B C : Type*} [Ring R] [IsDomain R] [AddCommGroup B] [Module R B]
    [Module.IsTorsionFree R B] [AddCommGroup C] [Module R C] {g : B →ₗ[R] C} {v : B} (hv : v ≠ 0)
    (hker : LinearMap.ker g = Submodule.span R {v}) {n : ℕ} (c : Basis (Fin n) R C) (s : Fin n → B)
    (hs : ∀ j, g (s j) = c j) : ∃ b : Basis (Fin (n + 1)) R B, ⇑b = Fin.cons v s := by
  have hf : Function.Injective (LinearMap.toSpanSingleton R B v) :=
    smul_left_injective R hv
  have hfg : Function.Exact (LinearMap.toSpanSingleton R B v) g :=
    LinearMap.exact_iff.2 (hker.trans (LinearMap.range_toSpanSingleton v).symm)
  refine ⟨((ofExactLift hf hfg (Basis.singleton (Fin 1) R) c s hs).reindex
    finSumFinEquiv).reindex (finCongr (Nat.add_comm 1 n)), ?_⟩
  rw [coe_reindex, coe_reindex_ofExactLift, Fin.append_left_eq_cons]
  funext i
  simp

variable {R A₁ A₂ A₃ A₄ A₅ A₆ : Type*} [Ring R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂]
  [Module R A₂] [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅]
  [Module R A₅] [AddCommGroup A₆] [Module R A₆] {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃}
  {f₃ : A₃ →ₗ[R] A₄} {f₄ : A₄ →ₗ[R] A₅} {f₅ : A₅ →ₗ[R] A₆}

/-- **Bases adapted to a six-term exact sequence.** For an exact sequence
`0 → A₁ → A₂ → A₃ → A₄ → A₅ → A₆ → 0`, a basis `b₁` of `A₁`, bases `B₂`, `B₃`, `B₄` of the ranges
of `f₂`, `f₃`, `f₄` and a basis `b₆` of `A₆` give families `v`, `w`, `x`, `y` and bases
`(f₁ ∘ b₁, v)`, `(f₂ ∘ v, w)`, `(f₃ ∘ w, x)` and `(f₄ ∘ x, y)` of `A₂`, …, `A₅`, with
`f₅ ∘ y = b₆`. Of the lift equations only `f₅ ∘ y = b₆` is stated: the bases `B₂`, `B₃`, `B₄`
(which `v`, `w`, `x` lift in the proof) only fix the block lengths. -/
theorem exists_coe_eq_append_sixTerm (hf₁ : Function.Injective f₁) (h₁₂ : Function.Exact f₁ f₂)
    (h₂₃ : Function.Exact f₂ f₃) (h₃₄ : Function.Exact f₃ f₄) (h₄₅ : Function.Exact f₄ f₅)
    (hf₅ : Function.Surjective f₅) {a₁ r₂ r₃ r₄ a₆ : ℕ} (b₁ : Basis (Fin a₁) R A₁)
    (B₂ : Basis (Fin r₂) R (LinearMap.range f₂)) (B₃ : Basis (Fin r₃) R (LinearMap.range f₃))
    (B₄ : Basis (Fin r₄) R (LinearMap.range f₄)) (b₆ : Basis (Fin a₆) R A₆) :
    ∃ (v : Fin r₂ → A₂) (w : Fin r₃ → A₃) (x : Fin r₄ → A₄) (y : Fin a₆ → A₅)
      (c₂ : Basis (Fin (a₁ + r₂)) R A₂) (c₃ : Basis (Fin (r₂ + r₃)) R A₃)
      (c₄ : Basis (Fin (r₃ + r₄)) R A₄) (c₅ : Basis (Fin (r₄ + a₆)) R A₅),
      ⇑c₂ = Fin.append (f₁ ∘ b₁) v ∧ ⇑c₃ = Fin.append (f₂ ∘ v) w ∧
        ⇑c₄ = Fin.append (f₃ ∘ w) x ∧ ⇑c₅ = Fin.append (f₄ ∘ x) y ∧ f₅ ∘ y = b₆ := by
  obtain ⟨v, c₂, hv, hc₂⟩ := exists_coe_eq_append_lift hf₁ h₁₂.rangeRestrict
    f₂.surjective_rangeRestrict b₁ B₂
  obtain ⟨w, c₃, hw, hc₃⟩ := exists_coe_eq_append_lift
    (LinearMap.range f₂).injective_subtype h₂₃.range_subtype.rangeRestrict
    f₃.surjective_rangeRestrict B₂ B₃
  obtain ⟨x, c₄, hx, hc₄⟩ := exists_coe_eq_append_lift
    (LinearMap.range f₃).injective_subtype h₃₄.range_subtype.rangeRestrict
    f₄.surjective_rangeRestrict B₃ B₄
  obtain ⟨y, c₅, hy, hc₅⟩ := exists_coe_eq_append_lift
    (LinearMap.range f₄).injective_subtype h₄₅.range_subtype hf₅ B₄ b₆
  -- The first blocks of `c₃`, `c₄`, `c₅` are the lifts of the previous step, mapped forward.
  rw [← hv, LinearMap.subtype_comp_rangeRestrict_comp] at hc₃
  rw [← hw, LinearMap.subtype_comp_rangeRestrict_comp] at hc₄
  rw [← hx, LinearMap.subtype_comp_rangeRestrict_comp] at hc₅
  exact ⟨v, w, x, y, c₂, c₃, c₄, c₅, hc₂, hc₃, hc₄, hc₅, hy⟩

end Ring

section CommSemiring

variable {R A B C : Type*} [CommSemiring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} {κ σ : Type*}
  (hf : Function.Injective f) (hfg : Function.Exact f g)
  (a : Basis κ R A) (c : Basis σ R C) (s : σ → B) (hs : ∀ j, g (s j) = c j)

/-- The matrix with respect to `ofExactLift a c s` of a family `v` of `B`, made of the images of a
family `x` of `A` followed by lifts of a family `y` of `C`, is block upper triangular, with
diagonal blocks the matrices of `x` with respect to `a` and of `y` with respect to `c`. -/
theorem toMatrix_ofExactLift {κ' σ' : Type*} (x : κ' → A) (y : σ' → C) (v : κ' ⊕ σ' → B)
    (hx : ∀ i, v (.inl i) = f (x i)) (hy : ∀ j, g (v (.inr j)) = y j) :
    (ofExactLift hf hfg a c s hs).toMatrix v =
      Matrix.fromBlocks (a.toMatrix x)
        (Matrix.of fun i j ↦ (ofExactLift hf hfg a c s hs).repr (v (.inr j)) (.inl i)) 0
        (c.toMatrix y) := by
  ext (i | j) (k | l) <;> simp [toMatrix_apply, hx, hy, hfg.apply_apply_eq_zero]

end CommSemiring

section CommRing

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} {κ σ : Type*}
  (hf : Function.Injective f) (hfg : Function.Exact f g)
  (a a' : Basis κ R A) (c c' : Basis σ R C) (s s' : σ → B)
  (hs : ∀ j, g (s j) = c j) (hs' : ∀ j, g (s' j) = c' j)
  [Fintype κ] [Fintype σ] [DecidableEq κ] [DecidableEq σ]

/-- The determinant with respect to `ofExactLift a c s` of a family `v` of `B`, made of the
images of a family `x` of `A` followed by lifts of a family `y` of `C`, is `a.det x * c.det y`:
the matrix of `v` is block upper triangular. -/
theorem ofExactLift_det_eq_mul (x : κ → A) (y : σ → C) (v : κ ⊕ σ → B)
    (hx : ∀ i, v (.inl i) = f (x i)) (hy : ∀ j, g (v (.inr j)) = y j) :
    (ofExactLift hf hfg a c s hs).det v = a.det x * c.det y := by
  rw [det_apply, toMatrix_ofExactLift hf hfg a c s hs x y v hx hy, Matrix.det_fromBlocks_zero₂₁,
    det_apply, det_apply]

/-- The determinant of one basis of the form `ofExactLift` with respect to another is the
product of the determinants of the bases of `A` and of `C`; in particular it does not depend on
the lifts. -/
theorem ofExactLift_det_ofExactLift :
    (ofExactLift hf hfg a c s hs).det (ofExactLift hf hfg a' c' s' hs') = a.det a' * c.det c' :=
  ofExactLift_det_eq_mul hf hfg a c s hs a' c' _ (by simp) (by simp [hs'])

/-- Replacing the bases `a`, `c` and the lifts `s` in `ofExactLift` multiplies its determinant
with respect to any basis `b` of `B` by `a.det a' * c.det c'`. In particular the determinant
does not depend on the choice of lifts. -/
theorem det_ofExactLift (b : Basis (κ ⊕ σ) R B) :
    b.det (ofExactLift hf hfg a' c' s' hs') =
      b.det (ofExactLift hf hfg a c s hs) * (a.det a' * c.det c') := by
  rw [← ofExactLift_det_ofExactLift hf hfg a a' c c' s s' hs hs', det_mul_det]

end CommRing

end Module.Basis
