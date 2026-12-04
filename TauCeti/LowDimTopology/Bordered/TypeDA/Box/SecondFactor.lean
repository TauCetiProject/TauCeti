/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Homotopy invariance of `P ⊠ Q` in its second factor

For type `DA` bimodules `^B P_A`, `^A Q_C` and `^A Q'_C` over a ring of characteristic two, the
operations of `P` vanishing from some arity on, a homomorphism `g : Q → Q'` (`TauCeti.TypeDAHom`)
induces a homomorphism `P ⊠ g` from the box tensor product `P ⊠ Q` to `P ⊠ Q'`
(`TauCeti.TypeDAStructure.boxTypeDA`). This is the action of `P ⊠ –` on homomorphisms in the
second factor; the first factor is `TauCeti.LowDimTopology.Bordered.TypeDA.Box.Hom`. Restricted to
the box tensor products over the idempotents `P ⊠_I Q`
(`TauCeti.TypeDAStructure.boxTensorTypeDA`), these maps send identities to identities, homotopies
to homotopies and composites to composites up to homotopy, so a homotopy equivalence from `Q` to
`Q'` induces one from `P ⊠_I Q` to `P ⊠_I Q'`.

* **Boxing a mapping cone.** The mapping cone of `g` (`TauCeti.TypeDAHom.cone`) is the type `DA`
  bimodule on `Z ⊕ Z'` with the coefficient matrices `fromBlocks δₙ gₙ 0 δ'ₙ`, so its block matrix
  has the blocks of `Q` and `Q'` on the diagonal, those of `g` in the corner and none from `Z'` to
  `Z` (`TauCeti.TypeDAHom.blockMatrix_cone_inl_inl` and its companions). The coefficients of
  `P ⊠ cone g`, on the generators `Y × (Z ⊕ Z')`, are sums over paths of generators of the cone
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`). A path can never return from `Z'` to `Z`, so
  the paths from `Z` to `Z` stay in `Z`, those from `Z'` to `Z'` stay in `Z'`, and there are none
  from `Z'` to `Z`: the diagonal blocks of `P ⊠ cone g` are `P ⊠ Q` and `P ⊠ Q'`, and its lower
  corner vanishes (`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inl_inl`,
  `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inr_inr`,
  `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inr_inl`).
* **The homomorphism `P ⊠ g`** (`TauCeti.TypeDAStructure.boxTypeDAHom`) is therefore the corner of
  `P ⊠ cone g`, a homomorphism by `TauCeti.TypeDAHom.ofCorner`, and `P ⊠ cone g` is, up to the
  relabelling `Y × (Z ⊕ Z') ≃ (Y × Z) ⊕ (Y × Z')`, the mapping cone of `P ⊠ g`
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_eq_cone_coeff`). Its coefficient from `(y, z)` to
  `(y', z')` is the sum, over the cuts of `c₁, …, cₙ` into consecutive blocks and the paths of
  generators of the cone from `z` to `z'` along them, of the operation of `P` on the entries of
  the block matrix of the cone (`TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`). Only the
  paths crossing from `Z` to `Z'` in exactly one step contribute: at that step the operation of
  `P` reads a coefficient of `g`, and elsewhere coefficients of `Q` and `Q'`. This is the
  formula `δ¹_{k+1}(y, δ_Q, …, δ_Q, g, δ_{Q'}, …, δ_{Q'})` of Lipshitz, Ozsváth and Thurston.
* **Sums.** Since the operations of `P` are multilinear and only one input of each contributing
  term involves `g`, `P ⊠ (g₁ + g₂) = P ⊠ g₁ + P ⊠ g₂`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_add`) and `P ⊠ 0 = 0`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_zero`).
* **The identity.** If `P` is strictly unital (`TauCeti.TypeDAStructure.IsStrictlyUnital`) and the
  idempotents `ιA s` are idempotent cycles, `P ⊠ id` is the diagonal matrix of the idempotents
  `ιB (idem y)` on the generators `(y, z)` with `idemA y = idem z`, and zero on the others
  (`TauCeti.TypeDAStructure.IsStrictlyUnital.boxTypeDAHom_id_coeff_apply`): the identity has only
  the coefficient `ιA (idem z)` of length zero, an operation of `P` with an idempotent input
  vanishes unless it is `δ¹₂`, and `δ¹₂(y, ιA s)` is `ιB (idem y) ⊗ y` or zero. So `P ⊠ id` is the
  identity on the generators with matching idempotents, which span the box tensor product
  `P ⊠_I Q` over the idempotents (`TauCeti.TypeDAStructure.boxTensorTypeDA`), and zero on the
  others, as for type `D` structures
  (`TauCeti.TypeDAStructure.IsStrictlyUnital.boxMorphism_idMorphism_apply`).
* **Levels.** Let `D` be a type `DA` bimodule whose coefficients never lower a level `ℓ` on its
  generators. The coefficient of `P ⊠ D` along a path of generators of `D` vanishes unless the
  level weakly increases along the path
  (`TauCeti.TypeDAStructure.coeff_blockMatrix_eq_zero_of_not_monotone_comp`), so `P ⊠ D` never
  lowers the level either (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_lt`), and between
  two generators the coefficients of `P ⊠ D` only see the generators of `D` whose levels lie in
  between (`TauCeti.TypeDAStructure.boxTypeDACoeff_apply_comp`). Mapping cones of homomorphisms
  between mapping cones are of this kind, and this reads off their blocks.
* **Over the idempotents.** When `P` is compatible with right idempotents and the idempotents of
  `A` are orthogonal, the generators of `P ⊠_I cone f` are those of `P ⊠_I Q` and of `P ⊠_I Q'`,
  and the corner of `P ⊠_I cone f` is the homomorphism `P ⊠_I f`
  (`TauCeti.TypeDAStructure.boxTensorTypeDAHom`), the restriction of `P ⊠ f`. It is additive, and
  `P ⊠_I id = id` (`TauCeti.TypeDAStructure.boxTensorTypeDAHom_id`).
* **Homotopies.** A homotopy `H` between `f` and `g` is the homomorphism `(id, h)` from `Q` to the
  mapping cone of `f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`). The generators of `Q` and of
  the copy of `Q` in `cone (f + g)` span an interval of levels of the mapping cone of `(id, h)`,
  on which it is the mapping cone of the identity; so the columns of `P ⊠_I (id, h)` on
  `P ⊠_I Q` are those of `P ⊠_I id`, the identity. Its relation on the columns of `P ⊠_I Q'`
  (`TauCeti.TypeDAStructure.morphismDifferential_apply_inr`) then says that these columns form a
  homotopy `P ⊠_I H` between `P ⊠_I f` and `P ⊠_I g`
  (`TauCeti.TypeDAStructure.boxTensorTypeDAHomotopy`).
* **Composites.** For `f : Q → Q'` and `g : Q' → Q''`, the homomorphism
  `fromBlocks (g ∘ f) 0 0 g` from the mapping cone of `f` to that of the identity of `Q''`
  (`TauCeti.TypeDAHom.compConeHom`) induces `P ⊠_I` of it, whose diagonal blocks are
  `P ⊠_I (g ∘ f)` and `P ⊠_I g`, read off through intervals of levels of its mapping cone. Its
  corner does not vanish: it feeds the outputs of `f` and `g` to `P` in two different inputs. The
  relation in the corner (`TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr_of_corner`)
  says that this corner is a homotopy between `(P ⊠_I g) ∘ (P ⊠_I f)` and `P ⊠_I (g ∘ f)`
  (`TauCeti.TypeDAStructure.boxTensorTypeDAHomCompHomotopy`). Unlike the first factor, which sees
  composites exactly, the second factor sees them only up to this homotopy.
* **Homotopy invariance.** For a homotopy between `g ∘ f` and the identity of `Q`, composing the
  homotopy above with `P ⊠_I` of it shows that `(P ⊠_I g) ∘ (P ⊠_I f)` is homotopic to the identity
  of `P ⊠_I Q` (`TauCeti.TypeDAStructure.nonempty_homotopy_comp_boxTensorTypeDAHom_id`).

## Main definitions

* `TauCeti.TypeDAStructure.boxTypeDAHom`: the homomorphism `P ⊠ g` from `P ⊠ Q` to `P ⊠ Q'`.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHom`: its restriction `P ⊠_I f` over the idempotents.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHomotopy`: the homotopy `P ⊠_I H` between `P ⊠_I f` and
  `P ⊠_I g`.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHomCompHomotopy`: the homotopy between
  `(P ⊠_I g) ∘ (P ⊠_I f)` and `P ⊠_I (g ∘ f)`.

## Main results

* `TauCeti.TypeDAStructure.boxTypeDACoeff_cone_eq_cone_coeff`: `P ⊠ cone g` is the mapping cone of
  `P ⊠ g`.
* `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`: the coefficients of `P ⊠ g` as sums over
  cuts and paths.
* `TauCeti.TypeDAStructure.boxTypeDAHom_add`, `TauCeti.TypeDAStructure.boxTypeDAHom_zero` and
  `TauCeti.TypeDAStructure.boxTensorTypeDAHom_add`: `P ⊠ –` and `P ⊠_I –` are additive.
* `TauCeti.TypeDAStructure.IsStrictlyUnital.boxTypeDAHom_id_coeff_apply` and
  `TauCeti.TypeDAStructure.boxTensorTypeDAHom_id`: `P ⊠ id` for strictly unital `P`, and
  `P ⊠_I id = id`.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_apply_comp`: the coefficients of `P ⊠ D` on an interval
  of levels of `D`.
* `TauCeti.TypeDAStructure.nonempty_homotopy_comp_boxTensorTypeDAHom_id`: homotopy invariance of
  `P ⊠_I Q` in `Q`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules, the maps and homotopies they induce, and their
  homotopy invariance).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (functoriality of the box tensor product up to homotopy).
-/

public section

open Finset

namespace TauCeti

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Z Z' : Type*}

namespace TypeDAHom

/-! ### The block matrix of a mapping cone -/

section BlockMatrix

variable [Fintype Z] [Fintype Z'] {Q : TypeDAStructure dC dA ιA Z}
  {Q' : TypeDAStructure dC dA ιA Z'} (g : TypeDAHom Q Q') {n : ℕ} (c : Fin n → C)
  (x x' : Fin (n + 1))

/-- The block matrix of the mapping cone of `g` has the block matrix of `Q` on the generators of
`Q`. -/
@[simp]
theorem blockMatrix_cone_inl_inl (z z₁ : Z) :
    g.cone.blockMatrix c x x' (.inl z) (.inl z₁) = Q.blockMatrix c x x' z z₁ := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g` has the block matrix of `Q'` on the generators of
`Q'`. -/
@[simp]
theorem blockMatrix_cone_inr_inr (z' z₁' : Z') :
    g.cone.blockMatrix c x x' (.inr z') (.inr z₁') = Q'.blockMatrix c x x' z' z₁' := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g` has no entries from the generators of `Q'` to
those of `Q`. -/
@[simp]
theorem blockMatrix_cone_inr_inl (z' : Z') (z : Z) :
    g.cone.blockMatrix c x x' (.inr z') (.inl z) = 0 := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- The block matrix of the mapping cone of `g`, from the generators of `Q` to those of `Q'`: the
coefficients of `g` on the blocks of inputs on and above the diagonal, and zero below it. -/
theorem blockMatrix_cone_inl_inr (z : Z) (z' : Z') :
    g.cone.blockMatrix c x x' (.inl z) (.inr z') = if h : (x : ℕ) ≤ x' then
      g.coeff ((x' : ℕ) - x) (fun l => c ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩) z z'
    else 0 := by
  simp only [TypeDAStructure.blockMatrix_apply]
  split_ifs <;> simp

/-- Off the corner from `Z` to `Z'`, the block matrix of the mapping cone of `g` does not depend
on `g`. -/
private theorem blockMatrix_cone_eq_of_not {g₁ g₂ : TypeDAHom Q Q'} {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) {u v : Z ⊕ Z'} (h : ¬(u.isLeft ∧ v.isRight)) :
    g₁.cone.blockMatrix c x x' u v = g₂.cone.blockMatrix c x x' u v := by
  rcases u with u | u <;> rcases v with v | v <;> simp_all

/-- In the corner from `Z` to `Z'`, the block matrix of the mapping cone is additive in the
homomorphism. -/
private theorem blockMatrix_cone_add_of {g₁ g₂ : TypeDAHom Q Q'} {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) {u v : Z ⊕ Z'} (h : u.isLeft ∧ v.isRight) :
    (g₁ + g₂).cone.blockMatrix c x x' u v =
      g₁.cone.blockMatrix c x x' u v + g₂.cone.blockMatrix c x x' u v := by
  obtain ⟨a, rfl⟩ := Sum.isLeft_iff.mp h.1
  obtain ⟨b, rfl⟩ := Sum.isRight_iff.mp h.2
  simp only [blockMatrix_cone_inl_inr]
  split_ifs <;> simp

end BlockMatrix

section IdentityBlock

variable [Fintype Z] [DecidableEq Z] [CharP R 2] (Q : TypeDAStructure dC dA ιA Z)
  (hι : ∀ s, IsIdempotentElem (ιA s)) (hdι : ∀ s, dA (ιA s) = 0)

/-- The block matrix of the mapping cone of the identity, from the generators of the source to
those of the target, has entries `0` or an idempotent `ιA s`: the identity has only the diagonal
coefficient of length zero. -/
private theorem blockMatrix_cone_id_inl_inr_eq_zero_or {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) (z z' : Z) :
    (id Q hι hdι).cone.blockMatrix c x x' (.inl z) (.inr z') = 0 ∨
      ∃ s, (id Q hι hdι).cone.blockMatrix c x x' (.inl z) (.inr z') = ιA s := by
  rw [blockMatrix_cone_inl_inr]
  split_ifs
  · rw [id_coeff_apply]
    split_ifs
    · rw [Matrix.diagonal_apply]
      split_ifs
      exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
    · exact Or.inl rfl
  · exact Or.inl rfl

end IdentityBlock

end TypeDAHom

namespace TypeDAStructure

variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  [CharP R 2] (P : TypeDAStructure dA dB ιB Y) (hdB : IsUngradedDGAlgebra dB)
  (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {Q : TypeDAStructure dC dA ιA Z}
  {Q' : TypeDAStructure dC dA ιA Z'} (g : TypeDAHom Q Q')

/-! ### The box tensor product of a mapping cone -/

section ConeBlocks

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- An operation of `P` vanishes on the entries of the block matrix of a mapping cone along a path
of generators that steps back from the target block to the source block. -/
private theorem coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z') (t : Fin k)
    (ht₁ : (w t.castSucc).isRight) (ht₂ : (w t.succ).isLeft) :
    P.coeff k (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      0 := by
  obtain ⟨a, ha⟩ := Sum.isRight_iff.mp ht₁
  obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ht₂
  exact MultilinearMap.map_coord_zero _ t (by simp [ha, hb])

include hP in
/-- The block of `P ⊠ cone g` on the generators in the image of an injective map
`e : Z₀ → Z ⊕ Z'` is `P ⊠ Q₀`, if the block matrix of the cone restricts along `e` to that of `Q₀`
and the paths of generators of the cone between two points of the image that never step back from
`Z'` to `Z` stay in the image: the other paths step back from `Z'` to `Z`, where the block matrix
of the cone vanishes. -/
private theorem boxTypeDACoeff_cone_eq_of_injective {Z₀ : Type*} [Fintype Z₀] [DecidableEq Z₀]
    {Q₀ : TypeDAStructure dC dA ιA Z₀} {e : Z₀ → Z ⊕ Z'} (he : Function.Injective e)
    (hQ₀ : ∀ {n : ℕ} (c : Fin n → C) (x x' : Fin (n + 1)) (z z₁ : Z₀),
      g.cone.blockMatrix c x x' (e z) (e z₁) = Q₀.blockMatrix c x x' z z₁)
    (hstay : ∀ {k : ℕ} (w : Fin (k + 1) → Z ⊕ Z') (z z₁ : Z₀),
      Monotone (fun m => (w m).isRight) → w 0 = e z → w (Fin.last k) = e z₁ →
        ∀ m, ∃ a, w m = e a)
    (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z z₁ : Z₀) :
    P.boxTypeDACoeff g.cone hdB n c (y, e z) (y₁, e z₁) =
      P.boxTypeDACoeff Q₀ hdB n c (y, z) (y₁, z₁) := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDACoeff_eq_sum P _ hdB hK, boxTypeDACoeff_eq_sum P _ hdB hK]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  -- Reindex the paths in `Z₀` as the paths in `Z ⊕ Z'` through the image of `Z₀` alone.
  refine (Fintype.sum_of_injective (fun v => e ∘ v)
    (fun v v' h => funext fun m => he (congrFun h m)) _ _ (fun w hw => ?_)
    (fun v => by simp [he.eq_iff, hQ₀])).symm
  split_ifs with hc
  · rcases Fin.exists_isRight_castSucc_and_isLeft_succ_or_monotone w with ⟨t, ht₁, ht₂⟩ | hmono
    · rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft g c x w t ht₁ ht₂,
        Matrix.zero_apply]
    · refine absurd ?_ hw
      choose v hv using hstay w z z₁ hmono hc.2.2.1 hc.2.2.2
      exact ⟨v, funext fun m => (hv m).symm⟩
  · rfl

include hP in
/-- **The block of `P ⊠ cone g` on the generators of `P ⊠ Q` is `P ⊠ Q`**: a path of generators of
the cone from `Z` to `Z` either stays in `Z` or steps back from `Z'` to `Z`, where the block matrix
of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z z₁ : Z) :
    P.boxTypeDACoeff g.cone hdB n c (y, .inl z) (y₁, .inl z₁) =
      P.boxTypeDACoeff Q hdB n c (y, z) (y₁, z₁) :=
  P.boxTypeDACoeff_cone_eq_of_injective hdB hP g Sum.inl_injective
    (TypeDAHom.blockMatrix_cone_inl_inl g)
    (fun w _ _ hmono _ hk m => Sum.isLeft_iff.mp <| Sum.not_isRight.mp fun h => by
      simpa [hk, h, Bool.le_iff_imp] using hmono (Fin.le_last m)) n c y y₁ z z₁

include hP in
/-- **The block of `P ⊠ cone g` on the generators of `P ⊠ Q'` is `P ⊠ Q'`**: a path of generators
of the cone from `Z'` to `Z'` either stays in `Z'` or steps back from `Z'` to `Z`, where the block
matrix of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z' z₁' : Z') :
    P.boxTypeDACoeff g.cone hdB n c (y, .inr z') (y₁, .inr z₁') =
      P.boxTypeDACoeff Q' hdB n c (y, z') (y₁, z₁') :=
  P.boxTypeDACoeff_cone_eq_of_injective hdB hP g Sum.inr_injective
    (TypeDAHom.blockMatrix_cone_inr_inr g)
    (fun w _ _ hmono h0 _ m => Sum.isRight_iff.mp <| by
      simpa [h0, Bool.le_iff_imp] using hmono (Fin.zero_le m)) n c y y₁ z' z₁'

include hP in
/-- **`P ⊠ cone g` has no coefficients from the generators of `P ⊠ Q'` to those of `P ⊠ Q`**: a
path of generators of the cone from `Z'` to `Z` steps back from `Z'` to `Z`, where the block matrix
of the cone vanishes. -/
theorem boxTypeDACoeff_cone_inr_inl (n : ℕ) (c : Fin n → C) (y y₁ : Y) (z' : Z') (z₁ : Z) :
    P.boxTypeDACoeff g.cone hdB n c (y, .inr z') (y₁, .inl z₁) = 0 := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDACoeff_eq_sum P _ hdB hK]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_
  split_ifs with hc
  · rcases Fin.exists_isRight_castSucc_and_isLeft_succ_or_monotone w with ⟨t, ht₁, ht₂⟩ | hmono
    · rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft g c x w t ht₁ ht₂,
        Matrix.zero_apply]
    · have := hmono (Fin.zero_le (Fin.last k))
      simp [hc.2.2.1, hc.2.2.2, Bool.le_iff_imp] at this
  · rfl

end ConeBlocks

/-! ### The homomorphism `P ⊠ g` -/

section Hom

/-- **The homomorphism `P ⊠ g` induced on box tensor products of type `DA` bimodules** by a
homomorphism `g : Q → Q'` in the second factor, from `P ⊠ Q` to `P ⊠ Q'`, for `P` with operations
vanishing from some arity on. It is the corner of the box tensor product of `P` with the mapping
cone of `g`, whose diagonal blocks are `P ⊠ Q` and `P ⊠ Q'`; its coefficients are the sums over
cuts and paths of `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`. -/
noncomputable def boxTypeDAHom : TypeDAHom (P.boxTypeDA Q hdB hP) (P.boxTypeDA Q' hdB hP) :=
  TypeDAHom.ofCorner (P.boxTypeDA g.cone hdB hP) (Equiv.prodSumDistrib Y Z Z').symm
    (fun _ => by simp) (fun _ => by simp)
    (fun n c p p₁ => by simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP g n c p.1 p₁.1 p.2 p₁.2)
    (fun n c p p₁ => by simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP g n c p.1 p₁.1 p.2 p₁.2)

/-- The coefficients of `P ⊠ g` are the corner of `P ⊠ cone g`. -/
theorem boxTypeDAHom_coeff_apply (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP g).coeff n c p q =
      P.boxTypeDACoeff g.cone hdB n c (p.1, .inl p.2) (q.1, .inr q.2) := by
  simp [boxTypeDAHom]

/-- **`P ⊠ cone g` is the mapping cone of `P ⊠ g`**, up to the relabelling
`(Y × Z) ⊕ (Y × Z') ≃ Y × (Z ⊕ Z')` of the generators: boxing with `P` commutes with mapping
cones. -/
theorem boxTypeDACoeff_cone_eq_cone_coeff (n : ℕ) (c : Fin n → C) (i j : (Y × Z) ⊕ (Y × Z')) :
    P.boxTypeDACoeff g.cone hdB n c ((Equiv.prodSumDistrib Y Z Z').symm i)
        ((Equiv.prodSumDistrib Y Z Z').symm j) =
      (P.boxTypeDAHom hdB hP g).cone.coeff n c i j := by
  rcases i with ⟨y, z⟩ | ⟨y, z'⟩ <;> rcases j with ⟨y₁, z₁⟩ | ⟨y₁, z₁'⟩
  · simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP g n c y y₁ z z₁
  · simp [boxTypeDAHom_coeff_apply]
  · simpa using P.boxTypeDACoeff_cone_inr_inl hdB hP g n c y y₁ z' z₁
  · simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP g n c y y₁ z' z₁'

/-- **The coefficients of `P ⊠ g` as sums over cuts and paths.** If the operations of `P` vanish
from arity `K` on, the coefficient of `P ⊠ g` on `c₁, …, cₙ` from `(y, z)` to `(y', z')` is the
sum, over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n` and the paths
`inl z = w₀ → w₁ → ⋯ → w_k = inr z'` of generators of the mapping cone of `g`, of the entry from
`y` to `y'` of `δ_k` of `P` on the entries from `wₜ` to `wₜ₊₁` of the block matrix of the cone from
`xₜ` to `xₜ₊₁`. Only the paths crossing from `Z` to `Z'` in exactly one step contribute, the
block matrix of the cone giving a coefficient of `g` at that step and coefficients of `Q` and `Q'`
before and after it (`TauCeti.TypeDAHom.blockMatrix_cone_inl_inl` and its companions). -/
theorem boxTypeDAHom_coeff_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP g).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z ⊕ Z',
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = .inl p.2 ∧ w (Fin.last k) = .inr q.2 then
          P.coeff k
            (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  rw [boxTypeDAHom_coeff_apply, boxTypeDACoeff_eq_sum P _ hdB hK]

end Hom

/-! ### Sums -/

section Add

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- Along a path of generators of mapping cones from `Z` to `Z'`, the operation of `P` on the
entries of the block matrix is additive in the homomorphism: either the path steps back from `Z'`
to `Z` and all three operations vanish, or it crosses from `Z` to `Z'` in exactly one step, the
only input that depends on the homomorphism. -/
private theorem coeff_blockMatrix_cone_add (g₁ g₂ : TypeDAHom Q Q') {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z') (h₀ : (w 0).isLeft)
    (hk : (w (Fin.last k)).isRight) :
    P.coeff k (fun t =>
        (g₁ + g₂).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      P.coeff k (fun t =>
          g₁.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) +
        P.coeff k (fun t =>
          g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) := by
  by_cases hback : ∃ t : Fin k, (w t.castSucc).isRight ∧ (w t.succ).isLeft
  · -- A step back from `Z'` to `Z`.
    obtain ⟨t, ht₁, ht₂⟩ := hback
    rw [P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂,
      P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂,
      P.coeff_blockMatrix_cone_eq_zero_of_isRight_of_isLeft _ c x w t ht₁ ht₂, add_zero]
  push Not at hback
  obtain ⟨t₀, ht₀, huniq⟩ := Fin.existsUnique_isLeft_castSucc_and_isRight_succ w h₀ hk
    fun t h => by simpa using hback t h
  -- The single crossing step `t₀`: the inputs at the other steps do not depend on the
  -- homomorphism, and the input at `t₀` is additive in it.
  set a := fun t : Fin k =>
    g₁.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)
  have hsum : (fun t : Fin k =>
      (g₁ + g₂).cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Function.update a t₀
        (a t₀ + g₂.cone.blockMatrix c (x t₀.castSucc) (x t₀.succ) (w t₀.castSucc)
          (w t₀.succ)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self, TypeDAHom.blockMatrix_cone_add_of c _ _ ht₀]
    · rw [Function.update_of_ne ht,
        TypeDAHom.blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  have h₂ : (fun t : Fin k =>
      g₂.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      Function.update a t₀
        (g₂.cone.blockMatrix c (x t₀.castSucc) (x t₀.succ) (w t₀.castSucc) (w t₀.succ)) := by
    funext t
    by_cases ht : t = t₀
    · subst ht
      rw [Function.update_self]
    · rw [Function.update_of_ne ht,
        TypeDAHom.blockMatrix_cone_eq_of_not c _ _ fun h => ht (huniq t h)]
  rw [hsum, h₂, MultilinearMap.map_update_add, Function.update_eq_self]

include hP in
/-- **`P ⊠ –` is additive**: `P ⊠ (g₁ + g₂) = P ⊠ g₁ + P ⊠ g₂`. -/
@[simp]
theorem boxTypeDAHom_add (g₁ g₂ : TypeDAHom Q Q') :
    P.boxTypeDAHom hdB hP (g₁ + g₂) = P.boxTypeDAHom hdB hP g₁ + P.boxTypeDAHom hdB hP g₂ := by
  obtain ⟨K, hK⟩ := hP
  ext n c p q
  rw [TypeDAHom.add_coeff, add_apply, Matrix.add_apply, boxTypeDAHom_coeff_eq_sum P _ _ _ hK,
    boxTypeDAHom_coeff_eq_sum P _ _ _ hK, boxTypeDAHom_coeff_eq_sum P _ _ _ hK,
    ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hc
  · rw [P.coeff_blockMatrix_cone_add g₁ g₂ c x w (by simp [hc.2.2.1]) (by simp [hc.2.2.2]),
      Matrix.add_apply]
  · rw [add_zero]

include hP in
/-- **`P ⊠ 0 = 0`**: along each path of generators of the mapping cone of `0` from `Z` to `Z'`,
the block matrix vanishes at a step crossing from `Z` to `Z'`. -/
@[simp]
theorem boxTypeDAHom_zero : P.boxTypeDAHom hdB hP (0 : TypeDAHom Q Q') = 0 := by
  obtain ⟨K, hK⟩ := hP
  ext n c p q
  rw [TypeDAHom.zero_coeff, zero_apply, Matrix.zero_apply, boxTypeDAHom_coeff_eq_sum P _ _ _ hK]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => sum_eq_zero fun w _ => ?_
  split_ifs with hc
  · obtain ⟨t, ht₁, ht₂⟩ := Fin.exists_isLeft_castSucc_and_isRight_succ w (by simp [hc.2.2.1])
      (by simp [hc.2.2.2])
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ht₂
    rw [MultilinearMap.map_coord_zero _ t (by
      simp only [ha, hb, TypeDAHom.blockMatrix_cone_inl_inr, TypeDAHom.zero_coeff, zero_apply,
        Matrix.zero_apply, dite_eq_ite, ite_self]), Matrix.zero_apply]
  · rfl

end Add

/-! ### The identity -/

section Identity

variable [DecidableEq T] {idemA : Y → T} (hι : ∀ s, IsIdempotentElem (ιA s))
  (hdι : ∀ s, dA (ιA s) = 0)

include hP in
/-- **`P ⊠ id` for a strictly unital bimodule.** If `P` is strictly unital with right idempotents
`idemA` and the idempotents `ιA s` are idempotent cycles, the coefficient of `P ⊠ id` on
`c₁, …, cₙ` from `(y, z)` to `(y', z')` is `ιB (idem y)` when `n = 0`, the two generators agree
and `idemA y = idem z`, and `0` otherwise. A path of generators of the mapping cone of the identity
crosses to the target in a step whose entry is `0` or an idempotent `ιA s`, which the operations
`δ¹_{k+1}` of `P` with `k ≥ 2` annihilate; only the single step through `δ¹₂(y, ιA (idem z))`
survives. So `P ⊠ id` is the identity on the generators with matching idempotents. -/
theorem IsStrictlyUnital.boxTypeDAHom_id_coeff_apply (hPu : P.IsStrictlyUnital ιA idemA) (n : ℕ)
    (c : Fin n → C) (p q : Y × Z) :
    (P.boxTypeDAHom hdB hP (TypeDAHom.id Q hι hdι)).coeff n c p q =
      if n = 0 ∧ p = q ∧ idemA p.1 = Q.idem p.2 then ιB (P.idem p.1) else 0 := by
  obtain ⟨K, hK⟩ := hP
  rw [boxTypeDAHom_coeff_eq_sum P hdB _ _ (K := K + 2) (fun k hk => hK k (by omega)),
    sum_eq_single 1 (fun k _ hk1 => ?_) (by simp)]
  · -- The single step from `inl z` to `inr z'`, through the whole tuple `c`.
    set x₀ : Fin 2 → Fin (n + 1) := ![0, Fin.last n]
    set w₀ : Fin 2 → Z ⊕ Z := ![.inl p.2, .inr q.2]
    rw [Fintype.sum_eq_single x₀ fun x hx => sum_eq_zero fun w _ => ite_eq_right_iff.mpr
        fun h => absurd (funext fun t => by fin_cases t; exacts [h.1, h.2.1]) hx,
      Fintype.sum_eq_single w₀ fun w hw => ite_eq_right_iff.mpr
        fun h => absurd (funext fun t => by fin_cases t; exacts [h.2.2.1, h.2.2.2]) hw,
      ite_eq_left ⟨rfl, rfl, rfl, rfl⟩]
    obtain ⟨y, z⟩ := p
    obtain ⟨y', z'⟩ := q
    have hstep : (fun t : Fin 1 => (TypeDAHom.id Q hι hdι).cone.blockMatrix c (x₀ t.castSucc)
        (x₀ t.succ) (w₀ t.castSucc) (w₀ t.succ)) =
        fun _ => if n = 0 ∧ z = z' then ιA (Q.idem z) else 0 := by
      funext t
      rw [Fin.fin_one_eq_zero t]
      simp only [x₀, w₀, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [TypeDAHom.blockMatrix_cone_inl_inr, dite_eq_left (by simp), TypeDAHom.id_coeff_apply]
      by_cases hn : n = 0
      · subst hn
        simp [Matrix.diagonal_apply]
      · simp [hn]
    rw [hstep]
    by_cases h : n = 0 ∧ z = z'
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true, hPu.coeff_one_apply, true_and, Prod.mk.injEq, and_true]
    · rw [ite_eq_right h, MultilinearMap.map_coord_zero _ 0 rfl, Matrix.zero_apply,
        ite_eq_right fun h' => h ⟨h'.1, congrArg Prod.snd h'.2.1⟩]
  · -- Paths of length `0` do not reach the target, and longer ones cross to it in a step whose
    -- entry is `0` or an idempotent input of `δ¹_{k+1}` with `k ≥ 2`.
    refine sum_eq_zero fun x _ => sum_eq_zero fun w _ => ite_eq_right_iff.mpr fun hc => ?_
    obtain ⟨t, ht₁, ht₂⟩ := Fin.exists_isLeft_castSucc_and_isRight_succ w (by simp [hc.2.2.1])
      (by simp [hc.2.2.2])
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ht₂
    have hk2 : 2 ≤ k := by
      have := t.isLt
      omega
    rcases TypeDAHom.blockMatrix_cone_id_inl_inr_eq_zero_or Q hι hdι c (x t.castSucc) (x t.succ)
      a b with h0 | ⟨s, hs⟩
    · rw [MultilinearMap.map_coord_zero _ t (by simpa [ha, hb] using h0), Matrix.zero_apply]
    · rw [hPu.coeff_eq_zero hk2 _ t s (by simpa [ha, hb] using hs), Matrix.zero_apply]

end Identity

end TypeDAStructure

/-! ### Homotopy invariance in the second factor -/

namespace TypeDAStructure

variable [Fintype Y] [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y) [CharP R 2]
  (hdB : IsUngradedDGAlgebra dB)

/-! ### Box tensor products with a bimodule whose operations do not lower a level -/

section Level

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {D : TypeDAStructure dC dA ιA V}

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [DecidableEq W] [CharP R 2] in
/-- The entries of the block matrix of `D` between the images of an embedding along which the
coefficients of `D` are those of `D'` are the entries of the block matrix of `D'`. -/
private theorem blockMatrix_apply_comp {e : W → V} {D' : TypeDAStructure dC dA ιA W}
    (hDD' : ∀ n c u u', D.coeff n c (e u) (e u') = D'.coeff n c u u') {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) (u u' : W) :
    D.blockMatrix c x x' (e u) (e u') = D'.blockMatrix c x x' u u' := by
  rw [blockMatrix_apply, blockMatrix_apply]
  split_ifs <;> simp [hDD']

variable {α : Type*} [LinearOrder α] (ℓ : V → α)
  (hD : ∀ n c v v', ℓ v' < ℓ v → D.coeff n c v v' = 0)
include hD

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [CharP R 2] in
/-- The entries of the block matrix of `D` vanish between generators of decreasing level. -/
private theorem blockMatrix_eq_zero_of_lt {n : ℕ} (c : Fin n → C) (x x' : Fin (n + 1)) {v v' : V}
    (h : ℓ v' < ℓ v) : D.blockMatrix c x x' v v' = 0 := by
  rw [blockMatrix_apply]
  split_ifs <;> simp [hD _ _ _ _ h]

omit [DecidableEq Y] [DecidableEq V] [CharP R 2] in
/-- **A path of generators of `D` lowering its level contributes nothing to `P ⊠ D`.** The
operation of `P` on the entries of the block matrix of `D` along a path `w` of generators vanishes
unless the level `ℓ` weakly increases along `w`. -/
theorem coeff_blockMatrix_eq_zero_of_not_monotone_comp {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → V) (hw : ¬Monotone (ℓ ∘ w)) :
    P.coeff k (fun t => D.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) =
      0 := by
  rw [Fin.monotone_iff_le_succ] at hw
  push Not at hw
  obtain ⟨t, ht⟩ := hw
  exact MultilinearMap.map_coord_zero _ t (blockMatrix_eq_zero_of_lt ℓ hD c _ _ ht)

/-- **`P ⊠ D` does not lower a level that `D` does not lower.** If the coefficients of `D` vanish
from generators of higher level `ℓ` to generators of lower level, so do those of `P ⊠ D`, from
`(y, v)` to `(y', v')` with `ℓ v' < ℓ v`. -/
theorem boxTypeDACoeff_eq_zero_of_lt (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) {p q : Y × V} (h : ℓ q.2 < ℓ p.2) : P.boxTypeDACoeff D hdB n c p q = 0 := by
  obtain ⟨K, hK⟩ := hP
  rw [P.boxTypeDACoeff_eq_sum D hdB hK]
  refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => sum_eq_zero fun w _ =>
    ite_eq_right_iff.2 fun hc => ?_
  rw [P.coeff_blockMatrix_eq_zero_of_not_monotone_comp ℓ hD c x w fun hm => ?_, Matrix.zero_apply]
  have := hm (Fin.zero_le (Fin.last k))
  simp only [Function.comp_apply, hc.2.2.1, hc.2.2.2] at this
  exact not_le.2 h this

/-- **`P ⊠ D` on an interval of levels.** Let `e : W → V` be injective, with the coefficients of a
type `DA` bimodule `D'` on `W` those of `D` between the images of `e`, and let `u` and `u'` be
generators of `D'` such that every generator of `D` whose level lies between those of `e u` and
`e u'` is in the image of `e`. Then the coefficient of `P ⊠ D` from `(y, e u)` to `(y', e u')` is
that of `P ⊠ D'` from `(y, u)` to `(y', u')`: the paths of generators of `D` along which the level
weakly increases stay in the image of `e`, and the others contribute nothing. -/
theorem boxTypeDACoeff_apply_comp (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) {e : W → V}
    (he : Function.Injective e) {D' : TypeDAStructure dC dA ιA W}
    (hDD' : ∀ n c u u', D.coeff n c (e u) (e u') = D'.coeff n c u u') (n : ℕ) (c : Fin n → C)
    (y y' : Y) (u u' : W) (hconv : ∀ v, ℓ (e u) ≤ ℓ v → ℓ v ≤ ℓ (e u') → v ∈ Set.range e) :
    P.boxTypeDACoeff D hdB n c (y, e u) (y', e u') =
      P.boxTypeDACoeff D' hdB n c (y, u) (y', u') := by
  obtain ⟨K, hK⟩ := hP
  rw [P.boxTypeDACoeff_eq_sum D hdB hK, P.boxTypeDACoeff_eq_sum D' hdB hK]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  refine (Fintype.sum_of_injective (fun r => e ∘ r) he.comp_left _ _ (fun w hw => ?_)
    fun r => ?_).symm
  · refine ite_eq_right_iff.2 fun hc => ?_
    by_cases hm : Monotone (ℓ ∘ w)
    · -- A path along which the level weakly increases stays in the image of `e`.
      refine absurd ?_ hw
      have hw' (t : Fin (k + 1)) : w t ∈ Set.range e := by
        have h₀ := hm (Fin.zero_le t)
        have h₁ := hm (Fin.le_last t)
        simp only [Function.comp_apply, hc.2.2.1, hc.2.2.2] at h₀ h₁
        exact hconv _ h₀ h₁
      choose r hr using hw'
      exact ⟨r, funext hr⟩
    · rw [P.coeff_blockMatrix_eq_zero_of_not_monotone_comp ℓ hD c x w hm, Matrix.zero_apply]
  · simp only [Function.comp_apply, he.eq_iff, blockMatrix_apply_comp hDD']

end Level

/-! ### Box tensor products over the idempotents of a mapping cone -/

section Cone

variable [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  {Q : TypeDAStructure dC dA ιA Z} {Q' : TypeDAStructure dC dA ιA Z'}

omit [DecidableEq Z] [DecidableEq Z'] in
/-- The generators of `P ⊠ cone f` with matching idempotents are those of `P ⊠ Q` and of `P ⊠ Q'`
with matching idempotents. -/
private def boxTensorConeEquiv {Y : Type*} (idemA : Y → T) (f : TypeDAHom Q Q') :
    {p : Y × Z // idemA p.1 = Q.idem p.2} ⊕ {p : Y × Z' // idemA p.1 = Q'.idem p.2} ≃
      {p : Y × (Z ⊕ Z') // idemA p.1 = f.cone.idem p.2} where
  toFun
    | .inl p => ⟨(p.val.1, .inl p.val.2), by simpa using p.property⟩
    | .inr p => ⟨(p.val.1, .inr p.val.2), by simpa using p.property⟩
  invFun
    | ⟨(y, .inl z), h⟩ => .inl ⟨(y, z), by simpa using h⟩
    | ⟨(y, .inr z), h⟩ => .inr ⟨(y, z), by simpa using h⟩
  left_inv := by rintro (p | p) <;> rfl
  right_inv := by rintro ⟨⟨y, z | z⟩, h⟩ <;> rfl

omit [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
@[simp]
private theorem coe_boxTensorConeEquiv_inl {Y : Type*} {idemA : Y → T} (f : TypeDAHom Q Q')
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) :
    (boxTensorConeEquiv idemA f (.inl p) : Y × (Z ⊕ Z')) = (p.val.1, .inl p.val.2) :=
  rfl

omit [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
@[simp]
private theorem coe_boxTensorConeEquiv_inr {Y : Type*} {idemA : Y → T} (f : TypeDAHom Q Q')
    (p : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) :
    (boxTensorConeEquiv idemA f (.inr p) : Y × (Z ⊕ Z')) = (p.val.1, .inr p.val.2) :=
  rfl

variable (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (f : TypeDAHom Q Q')
include hP

/-! ### Restriction to the box tensor products over the idempotents -/

section BoxTensor

variable {idemA : Y → T}

variable [DecidableEq T] (hPc : P.IsRightIdemCompatible ιA idemA)
  (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)

/-- The block of `P ⊠_I cone f` on the generators of `P ⊠_I Q` is `P ⊠_I Q`. -/
private theorem boxTensorTypeDA_cone_coeff_inl_inl (n : ℕ) (c : Fin n → C)
    (p p' : {p : Y × Z // idemA p.1 = Q.idem p.2}) :
    (P.boxTensorTypeDA f.cone hPc hιA hdB hP).coeff n c (boxTensorConeEquiv idemA f (.inl p))
        (boxTensorConeEquiv idemA f (.inl p')) =
      (P.boxTensorTypeDA Q hPc hιA hdB hP).coeff n c p p' := by
  simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP f n c p.val.1 p'.val.1 p.val.2 p'.val.2

/-- The block of `P ⊠_I cone f` on the generators of `P ⊠_I Q'` is `P ⊠_I Q'`. -/
private theorem boxTensorTypeDA_cone_coeff_inr_inr (n : ℕ) (c : Fin n → C)
    (q q' : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) :
    (P.boxTensorTypeDA f.cone hPc hιA hdB hP).coeff n c (boxTensorConeEquiv idemA f (.inr q))
        (boxTensorConeEquiv idemA f (.inr q')) =
      (P.boxTensorTypeDA Q' hPc hιA hdB hP).coeff n c q q' := by
  simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP f n c q.val.1 q'.val.1 q.val.2 q'.val.2

/-- **The homomorphism `P ⊠_I f` of box tensor products over the idempotents** induced by a
homomorphism `f : Q → Q'` of the second factor, from `P ⊠_I Q` to `P ⊠_I Q'`
(`TauCeti.TypeDAStructure.boxTensorTypeDA`), when `P` is compatible with right idempotents
`idemA`, the idempotents of `A` are orthogonal and the operations of `P` vanish from some arity on.
It is the corner of `P ⊠_I cone f`, whose generators are those of `P ⊠_I Q` and of `P ⊠_I Q'`; its
coefficients are those of `P ⊠ f` (`TauCeti.TypeDAStructure.boxTensorTypeDAHom_coeff_apply`). -/
noncomputable def boxTensorTypeDAHom :
    TypeDAHom (P.boxTensorTypeDA Q hPc hιA hdB hP) (P.boxTensorTypeDA Q' hPc hιA hdB hP) :=
  TypeDAHom.ofCorner (P.boxTensorTypeDA f.cone hPc hιA hdB hP) (boxTensorConeEquiv idemA f)
    (fun _ => by simp) (fun _ => by simp) (P.boxTensorTypeDA_cone_coeff_inl_inl hdB hP f hPc hιA)
    (P.boxTensorTypeDA_cone_coeff_inr_inr hdB hP f hPc hιA)

/-- The coefficients of `P ⊠_I f` are those of `P ⊠ f` between the generators with matching
idempotents. -/
@[simp]
theorem boxTensorTypeDAHom_coeff_apply (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) :
    (P.boxTensorTypeDAHom hdB hP f hPc hιA).coeff n c p q =
      (P.boxTypeDAHom hdB hP f).coeff n c p q := by
  simp [boxTensorTypeDAHom, boxTypeDAHom_coeff_apply]

/-- **`P ⊠_I –` is additive**: `P ⊠_I (f + g) = P ⊠_I f + P ⊠_I g`. -/
theorem boxTensorTypeDAHom_add (g : TypeDAHom Q Q') :
    P.boxTensorTypeDAHom hdB hP (f + g) hPc hιA =
      P.boxTensorTypeDAHom hdB hP f hPc hιA + P.boxTensorTypeDAHom hdB hP g hPc hιA := by
  ext n c p q
  simp [boxTypeDAHom_add]

/-- `P ⊠_I 0 = 0`. -/
@[simp]
theorem boxTensorTypeDAHom_zero :
    P.boxTensorTypeDAHom hdB hP (0 : TypeDAHom Q Q') hPc hιA = 0 := by
  ext n c p q
  simp

/-- **The identity induces the identity**: for a strictly unital `P`, idempotents `ιA t` of `A`
that are idempotent cycles and idempotents `ιB s` of `B` that are idempotent cycles, `P ⊠_I id` is
the identity homomorphism of `P ⊠_I Q`. -/
theorem boxTensorTypeDAHom_id (hι : ∀ t, IsIdempotentElem (ιA t)) (hdι : ∀ t, dA (ιA t) = 0)
    (hιB : ∀ s, IsIdempotentElem (ιB s)) (hdιB : ∀ s, dB (ιB s) = 0)
    (hPu : P.IsStrictlyUnital ιA idemA) :
    P.boxTensorTypeDAHom hdB hP (TypeDAHom.id Q hι hdι) hPc hιA =
      TypeDAHom.id (P.boxTensorTypeDA Q hPc hιA hdB hP) hιB hdιB := by
  ext n c p q
  rw [boxTensorTypeDAHom_coeff_apply,
    IsStrictlyUnital.boxTypeDAHom_id_coeff_apply P hdB hP hι hdι hPu, TypeDAHom.id_coeff_apply]
  by_cases hn : n = 0
  · simp [hn, Matrix.diagonal_apply, Subtype.ext_iff, p.property]
  · simp [hn]

end BoxTensor

/-! ### Homotopies -/

section Homotopy

/-- The coefficients of `P ⊠_I f` are those of the corner of `P ⊠_I cone f`. -/
private theorem boxTensorTypeDAHom_coeff_eq [DecidableEq T] {idemA : Y → T}
    (hPc : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (f : TypeDAHom Q Q') (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) :
    (P.boxTensorTypeDAHom hdB hP f hPc hιA).coeff n c p q =
      (P.boxTensorTypeDA f.cone hPc hιA hdB hP).coeff n c (boxTensorConeEquiv idemA f (.inl p))
        (boxTensorConeEquiv idemA f (.inr q)) :=
  TypeDAHom.ofCorner_coeff_apply _ _ _ _ _ _ n c p q

/-- The level of the generators of the mapping cone of `(id, h) : Q → cone (f + g)`: `0` on those
of `Q`, `1` on those of the copy of `Q` in `cone (f + g)`, and `2` on those of `Q'`. -/
private def toConeLevel (Z Z' : Type*) : Z ⊕ (Z ⊕ Z') → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

variable [DecidableEq T] {idemA : Y → T} (hPc : P.IsRightIdemCompatible ιA idemA)
  (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hι : ∀ t, IsIdempotentElem (ιA t))
  (hdι : ∀ t, dA (ιA t) = 0) {f} {g : TypeDAHom Q Q'} (H : f.Homotopy g)

omit [DecidableEq T] in
/-- **The columns of `P ⊠ (id, h)` on the copy of `Q` are `P ⊠ id`.** The generators of `Q` and of
the copy of `Q` in `cone (f + g)` span the interval of levels `[0, 1]` of the mapping cone of
`(id, h)`, on which it is the mapping cone of the identity. -/
private theorem boxTypeDACoeff_toConeHom_cone_inl (n : ℕ) (c : Fin n → C) (y y' : Y)
    (z z' : Z) :
    P.boxTypeDACoeff (H.toConeHom hι hdι).cone hdB n c (y, .inl z) (y', .inr (.inl z')) =
      P.boxTypeDACoeff (TypeDAHom.id Q hι hdι).cone hdB n c (y, .inl z) (y', .inr z') :=
  P.boxTypeDACoeff_apply_comp hdB (toConeLevel Z Z')
    (by rintro n c (v | v | v) (v' | v' | v') h <;> simp_all [toConeLevel]) hP
    (e := Sum.map _root_.id Sum.inl) (Function.injective_id.sumMap Sum.inl_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n c y y' (.inl z) (.inr z')
    (by
      rintro (v | v | v) _ h
      · exact ⟨.inl v, rfl⟩
      · exact ⟨.inr v, rfl⟩
      · simp [toConeLevel] at h)

/-- The columns of `P ⊠_I (id, h)` on the generators of `P ⊠_I Q` are those of the identity. -/
private theorem boxTensorTypeDAHom_toConeHom_coeff_inl (hPu : P.IsStrictlyUnital ιA idemA)
    (n : ℕ) (c : Fin n → C) (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}) :
    (P.boxTensorTypeDAHom hdB hP (H.toConeHom hι hdι) hPc hιA).coeff n c p
        (boxTensorConeEquiv idemA (f + g) (.inl q)) =
      if n = 0 ∧ p = q then ιB (P.idem p.val.1) else 0 := by
  rw [boxTensorTypeDAHom_coeff_apply, boxTypeDAHom_coeff_apply, coe_boxTensorConeEquiv_inl]
  rw [P.boxTypeDACoeff_toConeHom_cone_inl hdB hP hι hdι H, ← P.boxTypeDAHom_coeff_apply hdB hP,
    IsStrictlyUnital.boxTypeDAHom_id_coeff_apply P hdB hP hι hdι hPu]
  simp [Subtype.ext_iff, p.property]

/-- **The homotopy `P ⊠_I H` between `P ⊠_I f` and `P ⊠_I g`** induced by a homotopy `H` between
homomorphisms `f` and `g` of the second factor, for a strictly unital `P` and idempotents `ιA t`
of `A` that are idempotent cycles. Its coefficients are the columns on the generators of
`P ⊠_I Q'` of the homomorphism `P ⊠_I (id, h)` from `P ⊠_I Q` to `P ⊠_I cone (f + g)`
(`TauCeti.TypeDAHom.Homotopy.toConeHom`). The relation of that homomorphism in these columns reads
`∂(P ⊠_I H) + (P ⊠_I id) ∘ (P ⊠_I (f + g)) = 0`, and `P ⊠_I id` is the identity
(`TauCeti.TypeDAStructure.boxTensorTypeDAHom_id`). -/
noncomputable def boxTensorTypeDAHomotopy (hPu : P.IsStrictlyUnital ιA idemA) :
    (P.boxTensorTypeDAHom hdB hP f hPc hιA).Homotopy (P.boxTensorTypeDAHom hdB hP g hPc hιA) where
  coeff n := (Matrix.submatrixLinearMap R _root_.id
    (boxTensorConeEquiv idemA (f + g) ∘ .inr)).compMultilinearMap
      ((P.boxTensorTypeDAHom hdB hP (H.toConeHom hι hdι) hPc hιA).coeff n)
  idem_mul_coeff n c p q := by
    simpa using (P.boxTensorTypeDAHom hdB hP (H.toConeHom hι hdι) hPc hιA).idem_mul_coeff n c p
      (boxTensorConeEquiv idemA (f + g) (.inr q))
  coeff_mul_idem n c p q := by
    simpa using (P.boxTensorTypeDAHom hdB hP (H.toConeHom hι hdι) hPc hιA).coeff_mul_idem n c p
      (boxTensorConeEquiv idemA (f + g) (.inr q))
  morphismDifferential_eq n c := by
    -- The relation of `P ⊠_I (id, h)` in the columns of `P ⊠_I Q'`.
    set U := P.boxTensorTypeDA (f + g).cone hPc hιA hdB hP
    set e := boxTensorConeEquiv idemA (f + g)
    ext p q
    have h := congrFun (congrFun ((P.boxTensorTypeDAHom hdB hP (H.toConeHom hι hdι) hPc
      hιA).morphismDifferential_eq_zero n c) p) (e (.inr q))
    rw [(P.boxTensorTypeDA Q hPc hιA hdB hP).morphismDifferential_apply_inr U
        (P.boxTensorTypeDA Q' hPc hιA hdB hP) e
        (P.boxTensorTypeDA_cone_coeff_inr_inr hdB hP (f + g) hPc hιA), Matrix.zero_apply,
      add_eq_zero_iff_eq_of_charTwo R] at h
    rw [h]
    -- Only the coefficient of length zero of the identity contributes, at `p` itself.
    simp only [e, P.boxTensorTypeDAHom_toConeHom_coeff_inl hdB hP hPc hιA hι hdι H hPu,
      Fin.val_eq_zero_iff, ite_mul, zero_mul]
    rw [sum_eq_single (0 : Fin (n + 1)) (fun k _ hk => sum_eq_zero fun p' _ => by simp [hk])
      (by simp)]
    simp only [true_and, sum_ite_eq, mem_univ, ↓reduceIte]
    have hi := U.idem_mul_coeff n c (e (.inl p)) (e (.inr q))
    rw [TypeDAStructure.coeff_congr _ (show n - ((0 : Fin (n + 1)) : ℕ) = n by simp) (a := c)
      fun l => congrArg c (Fin.ext (by rw [Fin.val_cast]; simp))]
    simp only [U, e, boxTensorTypeDA_idem, coe_boxTensorConeEquiv_inl] at hi ⊢
    rw [hi, ← boxTensorTypeDAHom_coeff_eq, boxTensorTypeDAHom_add, TypeDAHom.add_coeff, add_apply]

/-- The coefficients of `P ⊠_I H` are the coefficients of `P ⊠ (id, h)` into the generators of
`P ⊠ Q'`. -/
theorem boxTensorTypeDAHomotopy_coeff_apply (hPu : P.IsStrictlyUnital ιA idemA) (n : ℕ)
    (c : Fin n → C) (p : {p : Y × Z // idemA p.1 = Q.idem p.2})
    (q : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) :
    (P.boxTensorTypeDAHomotopy hdB hP hPc hιA hι hdι H hPu).coeff n c p q =
      (P.boxTypeDAHom hdB hP (H.toConeHom hι hdι)).coeff n c p (q.val.1, .inr q.val.2) := by
  simp [boxTensorTypeDAHomotopy]

end Homotopy

/-! ### Composites -/

section Comp

/-- The level of the generators of the mapping cone of `fromBlocks (g ∘ f) 0 0 g`, from the
mapping cone of `f : Q → Q'` to that of the identity of `Q''`: `0` on those of `Q`, `1` on the first
copy of `Q''`, `2` on those of `Q'` and `3` on the second copy of `Q''`. -/
private def compConeLevel (Z Z' Z'' : Type*) : (Z ⊕ Z') ⊕ (Z'' ⊕ Z'') → ℕ :=
  Sum.elim (Sum.elim (fun _ => 0) fun _ => 2) (Sum.elim (fun _ => 1) fun _ => 3)

variable {Z'' : Type*} [Fintype Z''] [DecidableEq Z''] {Q'' : TypeDAStructure dC dA ιA Z''}
  (hdA : IsUngradedDGAlgebra dA) (hι : ∀ t, IsIdempotentElem (ιA t)) (hdι : ∀ t, dA (ιA t) = 0)
  (g : TypeDAHom Q' Q'')

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] hP in
/-- The mapping cone of `fromBlocks (g ∘ f) 0 0 g` does not lower its level. -/
private theorem compConeHom_cone_coeff_eq_zero_of_lt (n : ℕ) (c : Fin n → C)
    (v v' : (Z ⊕ Z') ⊕ (Z'' ⊕ Z''))
    (h : compConeLevel Z Z' Z'' v' < compConeLevel Z Z' Z'' v) :
    (TypeDAHom.compConeHom hdA hι hdι g f).cone.coeff n c v v' = 0 := by
  rcases v with (v | v) | (v | v) <;> rcases v' with (v' | v') | (v' | v') <;>
    simp_all [compConeLevel]

/-- **The block of `P ⊠ fromBlocks (g ∘ f) 0 0 g` from `Q` to the first copy of `Q''` is
`P ⊠ (g ∘ f)`.** The generators of `Q` and of the first copy of `Q''` span the interval of levels
`[0, 1]`, on which the mapping cone is that of `g ∘ f`. -/
private theorem boxTypeDACoeff_compConeHom_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y' : Y) (z : Z)
    (z'' : Z'') :
    P.boxTypeDACoeff (TypeDAHom.compConeHom hdA hι hdι g f).cone hdB n c (y, .inl (.inl z))
        (y', .inr (.inl z'')) =
      P.boxTypeDACoeff (g.comp f hdA).cone hdB n c (y, .inl z) (y', .inr z'') :=
  P.boxTypeDACoeff_apply_comp hdB (compConeLevel Z Z' Z'')
    (compConeHom_cone_coeff_eq_zero_of_lt f hdA hι hdι g) hP (e := Sum.map Sum.inl Sum.inl)
    (Sum.inl_injective.sumMap Sum.inl_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n c y y' (.inl z) (.inr z'')
    (by
      rintro ((v | v) | (v | v)) _ h
      · exact ⟨.inl v, rfl⟩
      · simp [compConeLevel] at h
      · exact ⟨.inr v, rfl⟩
      · simp [compConeLevel] at h)

/-- **The block of `P ⊠ fromBlocks (g ∘ f) 0 0 g` from `Q'` to the second copy of `Q''` is
`P ⊠ g`.** The generators of `Q'` and of the second copy of `Q''` span the interval of levels
`[2, 3]`, on which the mapping cone is that of `g`. -/
private theorem boxTypeDACoeff_compConeHom_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y' : Y)
    (z' : Z') (z'' : Z'') :
    P.boxTypeDACoeff (TypeDAHom.compConeHom hdA hι hdι g f).cone hdB n c (y, .inl (.inr z'))
        (y', .inr (.inr z'')) =
      P.boxTypeDACoeff g.cone hdB n c (y, .inl z') (y', .inr z'') :=
  P.boxTypeDACoeff_apply_comp hdB (compConeLevel Z Z' Z'')
    (compConeHom_cone_coeff_eq_zero_of_lt f hdA hι hdι g) hP (e := Sum.map Sum.inr Sum.inr)
    (Sum.inr_injective.sumMap Sum.inr_injective)
    (by rintro n c (u | u) (u' | u') <;> simp) n c y y' (.inl z') (.inr z'')
    (by
      rintro ((v | v) | (v | v)) h _
      · simp [compConeLevel] at h
      · exact ⟨.inl v, rfl⟩
      · simp [compConeLevel] at h
      · exact ⟨.inr v, rfl⟩)

variable [DecidableEq T] {idemA : Y → T} (hPc : P.IsRightIdemCompatible ιA idemA)
  (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hιB : ∀ s, IsIdempotentElem (ιB s))
  (hdιB : ∀ s, dB (ιB s) = 0) (hPu : P.IsStrictlyUnital ιA idemA)

/-- The block of `P ⊠_I fromBlocks (g ∘ f) 0 0 g` from `P ⊠_I Q` to the first copy of
`P ⊠_I Q''` is `P ⊠_I (g ∘ f)`. -/
private theorem boxTensorTypeDAHom_compConeHom_coeff_inl_inl (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {p : Y × Z'' // idemA p.1 = Q''.idem p.2}) :
    (P.boxTensorTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f) hPc hιA).coeff n c
        (boxTensorConeEquiv idemA f (.inl p))
        (boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι) (.inl q)) =
      (P.boxTensorTypeDAHom hdB hP (g.comp f hdA) hPc hιA).coeff n c p q := by
  simp only [boxTensorTypeDAHom_coeff_apply, boxTypeDAHom_coeff_apply, coe_boxTensorConeEquiv_inl]
  exact P.boxTypeDACoeff_compConeHom_cone_inl_inl hdB hP f hdA hι hdι g n c _ _ _ _

/-- The block of `P ⊠_I fromBlocks (g ∘ f) 0 0 g` from `P ⊠_I Q'` to the second copy of
`P ⊠_I Q''` is `P ⊠_I g`. -/
private theorem boxTensorTypeDAHom_compConeHom_coeff_inr_inr (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z' // idemA p.1 = Q'.idem p.2}) (q : {p : Y × Z'' // idemA p.1 = Q''.idem p.2}) :
    (P.boxTensorTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f) hPc hιA).coeff n c
        (boxTensorConeEquiv idemA f (.inr p))
        (boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι) (.inr q)) =
      (P.boxTensorTypeDAHom hdB hP g hPc hιA).coeff n c p q := by
  simp only [boxTensorTypeDAHom_coeff_apply, boxTypeDAHom_coeff_apply, coe_boxTensorConeEquiv_inr]
  exact P.boxTypeDACoeff_compConeHom_cone_inr_inr hdB hP f hdA hι hdι g n c _ _ _ _

include hιB hdιB hPu in
/-- **The homotopy between `(P ⊠_I g) ∘ (P ⊠_I f)` and `P ⊠_I (g ∘ f)`** for homomorphisms
`f : Q → Q'` and `g : Q' → Q''` of the second factor, for a strictly unital `P`, idempotents `ιA t`
of `A` and `ιB s` of `B` that are idempotent cycles, and a differential `dA`. The homomorphism
`fromBlocks (g ∘ f) 0 0 g` from the mapping cone of `f` to that of the identity of `Q''`
(`TauCeti.TypeDAHom.compConeHom`) induces a homomorphism from `P ⊠_I cone f` to
`P ⊠_I cone id` whose diagonal blocks are `P ⊠_I (g ∘ f)` and `P ⊠_I g`; the coefficients of the
homotopy are its corner. Unlike the first factor, the second factor sees composites only up to
homotopy: `P ⊠_I (g ∘ f)` feeds the outputs of `f` and `g` to one operation of `P`, while
`(P ⊠_I g) ∘ (P ⊠_I f)` feeds them to two. -/
noncomputable def boxTensorTypeDAHomCompHomotopy :
    ((P.boxTensorTypeDAHom hdB hP g hPc hιA).comp (P.boxTensorTypeDAHom hdB hP f hPc hιA)
      hdB).Homotopy (P.boxTensorTypeDAHom hdB hP (g.comp f hdA) hPc hιA) where
  coeff n := (Matrix.submatrixLinearMap R (boxTensorConeEquiv idemA f ∘ .inl)
    (boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι) ∘ .inr)).compMultilinearMap
      ((P.boxTensorTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f) hPc hιA).coeff n)
  idem_mul_coeff n c p q := by
    simpa using (P.boxTensorTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f) hPc
      hιA).idem_mul_coeff n c (boxTensorConeEquiv idemA f (.inl p))
        (boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι) (.inr q))
  coeff_mul_idem n c p q := by
    simpa using (P.boxTensorTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f) hPc
      hιA).coeff_mul_idem n c (boxTensorConeEquiv idemA f (.inl p))
        (boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι) (.inr q))
  morphismDifferential_eq n c := by
    set Ψ := TypeDAHom.compConeHom hdA hι hdι g f
    set e₁ := boxTensorConeEquiv idemA f
    set e₂ := boxTensorConeEquiv idemA (TypeDAHom.id Q'' hι hdι)
    -- The corner of the target `P ⊠_I cone id` is the identity.
    have hU₂ (m : ℕ) (b : Fin m → C) (q₁ q₂ : {p : Y × Z'' // idemA p.1 = Q''.idem p.2}) :
        (P.boxTensorTypeDA (TypeDAHom.id Q'' hι hdι).cone hPc hιA hdB hP).coeff m b
            (e₂ (.inl q₁)) (e₂ (.inr q₂)) =
          (TypeDAHom.id (P.boxTensorTypeDA Q'' hPc hιA hdB hP) hιB hdιB).coeff m b q₁ q₂ := by
      rw [← P.boxTensorTypeDAHom_id hdB hP hPc hιA hι hdι hιB hdιB hPu,
        boxTensorTypeDAHom_coeff_eq]
    -- The relation of `P ⊠_I Ψ` in its corner.
    ext p q
    have h := congrFun (congrFun ((P.boxTensorTypeDAHom hdB hP Ψ hPc
      hιA).morphismDifferential_eq_zero n c) (e₁ (.inl p))) (e₂ (.inr q))
    rw [(P.boxTensorTypeDA Q hPc hιA hdB hP).morphismDifferential_apply_inl_inr_of_corner _ _
        (P.boxTensorTypeDA Q'' hPc hιA hdB hP) e₁ e₂
        (P.boxTensorTypeDA_cone_coeff_inl_inl hdB hP f hPc hιA)
        (P.boxTensorTypeDA_cone_coeff_inr_inr hdB hP _ hPc hιA), Matrix.zero_apply] at h
    simp only [e₁, ← boxTensorTypeDAHom_coeff_eq, e₂, hU₂, Ψ,
      P.boxTensorTypeDAHom_compConeHom_coeff_inl_inl hdB hP f hdA hι hdι g hPc hιA,
      P.boxTensorTypeDAHom_compConeHom_coeff_inr_inr hdB hP f hdA hι hdι g hPc hιA] at h
    -- The two composites are those of `(P ⊠_I g) ∘ (P ⊠_I f)` and of `id ∘ P ⊠_I (g ∘ f)`.
    rw [add_assoc, add_eq_zero_iff_eq_of_charTwo R] at h
    rw [h, Matrix.add_apply]
    conv_rhs => rw [TypeDAHom.comp_coeff_apply,
      ← TypeDAHom.id_comp hιB hdιB hdB (P.boxTensorTypeDAHom hdB hP (g.comp f hdA) hPc hιA),
      TypeDAHom.comp_coeff_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply]

/-- The coefficients of the homotopy between `(P ⊠_I g) ∘ (P ⊠_I f)` and `P ⊠_I (g ∘ f)` are the
coefficients of `P ⊠ fromBlocks (g ∘ f) 0 0 g` from the generators of `P ⊠ Q` to the second copy
of those of `P ⊠ Q''`. -/
theorem boxTensorTypeDAHomCompHomotopy_coeff_apply (n : ℕ) (c : Fin n → C)
    (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) (q : {p : Y × Z'' // idemA p.1 = Q''.idem p.2}) :
    (P.boxTensorTypeDAHomCompHomotopy hdB hP f hdA hι hdι g hPc hιA hιB hdιB hPu).coeff n c p q =
      (P.boxTypeDAHom hdB hP (TypeDAHom.compConeHom hdA hι hdι g f)).coeff n c
        (p.val.1, .inl p.val.2) (q.val.1, .inr q.val.2) := by
  simp [boxTensorTypeDAHomCompHomotopy]

include hPu in
/-- **Homotopy invariance of `P ⊠_I Q` in `Q`.** Let `f : Q → Q'` and `g : Q' → Q` be
homomorphisms of type `DA` bimodules and `H` a homotopy between `g ∘ f` and the identity of `Q`.
For a strictly unital `P` compatible with right idempotents, whose operations vanish from some
arity on, over orthogonal idempotents of `A` that are idempotent cycles and idempotents of `B` that
are idempotent cycles, `(P ⊠_I g) ∘ (P ⊠_I f)` is homotopic to the identity of `P ⊠_I Q`: compose
the homotopy to `P ⊠_I (g ∘ f)` (`TauCeti.TypeDAStructure.boxTensorTypeDAHomCompHomotopy`) with
`P ⊠_I H` (`TauCeti.TypeDAStructure.boxTensorTypeDAHomotopy`), and use `P ⊠_I id = id`
(`TauCeti.TypeDAStructure.boxTensorTypeDAHom_id`). Applied with `Q` and `Q'` in both orders, a
homotopy equivalence from `Q` to `Q'` induces one from `P ⊠_I Q` to `P ⊠_I Q'`. -/
theorem nonempty_homotopy_comp_boxTensorTypeDAHom_id {g : TypeDAHom Q' Q}
    (H : (g.comp f hdA).Homotopy (TypeDAHom.id Q hι hdι)) :
    Nonempty (((P.boxTensorTypeDAHom hdB hP g hPc hιA).comp
      (P.boxTensorTypeDAHom hdB hP f hPc hιA) hdB).Homotopy
        (TypeDAHom.id (P.boxTensorTypeDA Q hPc hιA hdB hP) hιB hdιB)) := by
  have H' := P.boxTensorTypeDAHomotopy hdB hP hPc hιA hι hdι H hPu
  rw [P.boxTensorTypeDAHom_id hdB hP hPc hιA hι hdι hιB hdιB hPu] at H'
  exact ⟨(P.boxTensorTypeDAHomCompHomotopy hdB hP f hdA hι hdι g hPc hιA hιB hdιB hPu).trans H'⟩

end Comp

end Cone

end TypeDAStructure

end TauCeti
