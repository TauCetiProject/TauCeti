/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence
import TauCeti.Data.Fin.Crossing

/-!
# Homotopy invariance of `P ⊠ Q` in its second factor

For type `DA` bimodules `^B P_A` and `^A Q_C`, `^A Q'_C` over a ring of characteristic two, the
operations of `P` vanishing from some arity on, a homomorphism `f : Q → Q'` (`TauCeti.TypeDAHom`)
induces a homomorphism `P ⊠ f` from the box tensor product `P ⊠ Q`
(`TauCeti.TypeDAStructure.boxTypeDA`) to `P ⊠ Q'`. Restricted to the box tensor products over the
idempotents `P ⊠_I Q` (`TauCeti.TypeDAStructure.boxTensorTypeDA`), these maps send identities to
identities, homotopies to homotopies and composites to composites up to homotopy, so a homotopy
equivalence from `Q` to `Q'` induces one from `P ⊠_I Q` to `P ⊠_I Q'`. This is the second half of
the homotopy invariance of the box tensor product of type `DA` bimodules; the first factor is
treated in `TauCeti.LowDimTopology.Bordered.TypeDA.Box.Hom`.

* **Levels.** Let `D` be a type `DA` bimodule whose coefficients never lower a level `ℓ` on its
  generators. The coefficient of `P ⊠ D` along a path of generators of `D` vanishes unless the
  level weakly increases along the path
  (`TauCeti.TypeDAStructure.coeff_blockMatrix_eq_zero_of_not_monotone_comp`), so `P ⊠ D` never
  lowers the level either (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_lt`), and between
  two generators the coefficients of `P ⊠ D` only see the generators of `D` whose levels lie in
  between (`TauCeti.TypeDAStructure.boxTypeDACoeff_apply_comp`). Mapping cones and mapping cones
  of homomorphisms between mapping cones are of this kind, and this reads off their blocks.
* **The homomorphism `P ⊠ f`** (`TauCeti.TypeDAStructure.boxTypeDAHom`). The mapping cone of `f`
  (`TauCeti.TypeDAHom.cone`) has the level `0` on the generators of `Q` and `1` on those of `Q'`,
  so `P ⊠ cone f` has the diagonal blocks `P ⊠ Q` and `P ⊠ Q'` and no coefficients from the
  second to the first. Its corner is a homomorphism (`TauCeti.TypeDAHom.ofCorner`), `P ⊠ f`, whose
  coefficients are the sums over cuts and over the paths of generators of `cone f` from `Q` to `Q'`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`). Such a path crosses from `Q` to `Q'` at
  exactly one step, through a coefficient of `f`, so `P ⊠ (f + g) = P ⊠ f + P ⊠ g`
  (`TauCeti.TypeDAStructure.boxTypeDAHom_add`).
* **The identity.** For a strictly unital `P` (`TauCeti.TypeDAStructure.IsStrictlyUnital`), only
  the path of length one through the coefficient `ιA (idem z)` of the identity of `Q` contributes
  to `P ⊠ id`, which is therefore the identity on the generators `(y, z)` whose idempotents match
  and zero on the others (`TauCeti.TypeDAStructure.boxTypeDAHom_id_coeff_apply`).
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

* `TauCeti.TypeDAStructure.boxTypeDAHom`: the homomorphism `P ⊠ f` from `P ⊠ Q` to `P ⊠ Q'`.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHom`: its restriction `P ⊠_I f` over the idempotents.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHomotopy`: the homotopy `P ⊠_I H` between `P ⊠_I f` and
  `P ⊠_I g`.
* `TauCeti.TypeDAStructure.boxTensorTypeDAHomCompHomotopy`: the homotopy between
  `(P ⊠_I g) ∘ (P ⊠_I f)` and `P ⊠_I (g ∘ f)`.

## Main results

* `TauCeti.TypeDAStructure.boxTypeDACoeff_apply_comp`: the coefficients of `P ⊠ D` on an interval
  of levels of `D`.
* `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`: the coefficients of `P ⊠ f` as sums over
  cuts and paths.
* `TauCeti.TypeDAStructure.boxTypeDAHom_add` and `TauCeti.TypeDAStructure.boxTensorTypeDAHom_add`:
  `P ⊠ –` and `P ⊠_I –` are additive.
* `TauCeti.TypeDAStructure.boxTypeDAHom_id_coeff_apply` and
  `TauCeti.TypeDAStructure.boxTensorTypeDAHom_id`: `P ⊠ id` is the projection onto the generators
  with matching idempotents, and `P ⊠_I id = id`.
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

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y : Type*} [Fintype Y] [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y)
  [CharP R 2] (hdB : IsUngradedDGAlgebra dB)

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

/-! ### The mapping cone of a homomorphism of the second factor -/

section Cone

variable {Z Z' : Type*}

/-- The level of the generators of a mapping cone: `0` on those of the source, `1` on those of the
target. -/
private def coneLevel (Z Z' : Type*) : Z ⊕ Z' → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

@[simp]
private theorem coneLevel_inl (z : Z) : coneLevel Z Z' (.inl z) = 0 :=
  rfl

@[simp]
private theorem coneLevel_inr (z' : Z') : coneLevel Z Z' (.inr z') = 1 :=
  rfl

/-- A path of generators of a mapping cone from the source to the target, along which the level
weakly increases, crosses from the source to the target at exactly one step `s`: every other step
does not raise the level. -/
private theorem exists_cone_crossing {k : ℕ} (w : Fin (k + 1) → Z ⊕ Z')
    (hm : Monotone (coneLevel Z Z' ∘ w)) {z : Z} {z' : Z'} (h₀ : w 0 = .inl z)
    (hk : w (Fin.last k) = .inr z') :
    ∃ s : Fin k, (∃ a, w s.castSucc = .inl a) ∧ (∃ b, w s.succ = .inr b) ∧
      ∀ t, t ≠ s → coneLevel Z Z' (w t.succ) ≤ coneLevel Z Z' (w t.castSucc) := by
  have hle (v : Z ⊕ Z') : coneLevel Z Z' v ≤ 1 := by rcases v <;> simp
  obtain ⟨s, hs⟩ := Fin.exists_castSucc_le_and_lt_succ (coneLevel Z Z' ∘ w) (c := 0)
    (by simp [h₀]) (by simp [hk])
  refine ⟨s, ?_, ?_, fun t ht => ?_⟩
  · rcases hw : w s.castSucc with a | a
    · exact ⟨a, rfl⟩
    · simp [hw] at hs
  · rcases hw : w s.succ with b | b
    · simp [hw] at hs
    · exact ⟨b, rfl⟩
  · by_contra hlt
    have h₁ := hle (w t.succ)
    exact ht (hm.eq_of_castSucc_le_and_lt_succ (c := 0) (by simp only [Function.comp_apply]; omega)
      hs)

variable [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  {Q : TypeDAStructure dC dA ιA Z} {Q' : TypeDAStructure dC dA ιA Z'}

omit [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- The mapping cone has no coefficients from the target to the source. -/
private theorem cone_coeff_eq_zero_of_lt (f : TypeDAHom Q Q') (n : ℕ) (c : Fin n → C)
    (v v' : Z ⊕ Z') (h : coneLevel Z Z' v' < coneLevel Z Z' v) : f.cone.coeff n c v v' = 0 := by
  rcases v with v | v <;> rcases v' with v' | v' <;> simp_all

omit [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- Off the steps from the source to the target, the entries of the block matrices of the mapping
cones of two homomorphisms agree. -/
private theorem cone_blockMatrix_eq_of_le (g g' : TypeDAHom Q Q') {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) {v v' : Z ⊕ Z'} (h : coneLevel Z Z' v' ≤ coneLevel Z Z' v) :
    g.cone.blockMatrix c x x' v v' = g'.cone.blockMatrix c x x' v v' := by
  rw [blockMatrix_apply, blockMatrix_apply]
  rcases v with v | v <;> rcases v' with v' | v' <;> split_ifs <;> simp_all

omit [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- On a step from the source to the target, the entry of the block matrix of the mapping cone of
a sum is the sum of the entries. -/
private theorem add_cone_blockMatrix_inl_inr (g g' : TypeDAHom Q Q') {n : ℕ} (c : Fin n → C)
    (x x' : Fin (n + 1)) (z : Z) (z' : Z') :
    (g + g').cone.blockMatrix c x x' (.inl z) (.inr z') =
      g.cone.blockMatrix c x x' (.inl z) (.inr z') +
        g'.cone.blockMatrix c x x' (.inl z) (.inr z') := by
  simp only [blockMatrix_apply]
  split_ifs <;> simp

omit [DecidableEq Y] [DecidableEq Z] [DecidableEq Z'] [CharP R 2] in
/-- Along a path of generators from the source to the target, the operation of `P` on the entries
of the block matrix of the mapping cone of `g + g'` is the sum of those for `g` and `g'`: the
entries agree off the single step from the source to the target, where they add. -/
private theorem coeff_add_cone_blockMatrix (g g' : TypeDAHom Q Q') {n k : ℕ} (c : Fin n → C)
    (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z') {z : Z} {z' : Z'}
    (h₀ : w 0 = .inl z) (hk : w (Fin.last k) = .inr z') :
    P.coeff k (fun t => (g + g').cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
        (w t.succ)) =
      P.coeff k (fun t => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
        (w t.succ)) +
      P.coeff k (fun t => g'.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
        (w t.succ)) := by
  by_cases hm : Monotone (coneLevel Z Z' ∘ w)
  · obtain ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hother⟩ := exists_cone_crossing w hm h₀ hk
    set G := fun t : Fin k => g.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
      (w t.succ)
    set G' := fun t : Fin k => g'.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
      (w t.succ)
    have hadd : (fun t => (g + g').cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
        (w t.succ)) = Function.update G s (G s + G' s) := by
      funext t
      by_cases ht : t = s
      · subst ht
        simp only [Function.update_self, G, G', ha, hb, add_cone_blockMatrix_inl_inr]
      · rw [Function.update_of_ne ht]
        exact cone_blockMatrix_eq_of_le _ _ c _ _ (hother t ht)
    have hG' : G' = Function.update G s (G' s) := by
      funext t
      by_cases ht : t = s
      · subst ht
        simp
      · rw [Function.update_of_ne ht]
        exact cone_blockMatrix_eq_of_le _ _ c _ _ (hother t ht)
    rw [hadd, MultilinearMap.map_update_add, Function.update_eq_self, ← hG']
  · simp [P.coeff_blockMatrix_eq_zero_of_not_monotone_comp _ (cone_coeff_eq_zero_of_lt _) c x w hm]

omit [CharP R 2] in
/-- On a step from the source to the target, the entry of the block matrix of the mapping cone of
the identity is the idempotent of the generator on an empty block between equal generators, and
`0` otherwise. -/
private theorem id_cone_blockMatrix_inl_inr [CharP R 2] (hι : ∀ t, IsIdempotentElem (ιA t))
    (hdι : ∀ t, dA (ιA t) = 0) {n : ℕ} (c : Fin n → C) (x x' : Fin (n + 1))
    (z z' : Z) :
    (TypeDAHom.id Q hι hdι).cone.blockMatrix c x x' (.inl z) (.inr z') =
      if x = x' ∧ z = z' then ιA (Q.idem z) else 0 := by
  rw [blockMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · simp only [TypeDAHom.cone_coeff_apply, Matrix.fromBlocks_apply₁₂,
      TypeDAHom.id_coeff_apply, h₂.1, tsub_self, ↓reduceIte, Matrix.diagonal_apply, h₂.2]
  · have hne : (x' : ℕ) - x ≠ 0 ∨ z ≠ z' := by
      by_cases hz : z = z'
      · exact .inl fun h => h₂ ⟨Fin.ext (by omega), hz⟩
      · exact .inr hz
    rcases hne with hne | hne
    · simp [TypeDAHom.id_coeff_apply, hne]
    · simp only [TypeDAHom.cone_coeff_apply, Matrix.fromBlocks_apply₁₂, TypeDAHom.id_coeff_apply]
      split_ifs <;> simp [hne]
  · exact absurd (h₂.1 ▸ le_rfl) h₁
  · rfl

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

/-- **The block of `P ⊠ cone f` on the generators of `Q` is `P ⊠ Q`.** -/
theorem boxTypeDACoeff_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y' : Y) (z z' : Z) :
    P.boxTypeDACoeff f.cone hdB n c (y, .inl z) (y', .inl z') =
      P.boxTypeDACoeff Q hdB n c (y, z) (y', z') :=
  P.boxTypeDACoeff_apply_comp hdB _ (cone_coeff_eq_zero_of_lt f) hP Sum.inl_injective
    (fun n c u u' => by simp) n c y y' z z' fun v _ h => by
      rcases v with v | v
      · exact ⟨v, rfl⟩
      · simp at h

/-- **The block of `P ⊠ cone f` on the generators of `Q'` is `P ⊠ Q'`.** -/
theorem boxTypeDACoeff_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y' : Y) (z z' : Z') :
    P.boxTypeDACoeff f.cone hdB n c (y, .inr z) (y', .inr z') =
      P.boxTypeDACoeff Q' hdB n c (y, z) (y', z') :=
  P.boxTypeDACoeff_apply_comp hdB _ (cone_coeff_eq_zero_of_lt f) hP Sum.inr_injective
    (fun n c u u' => by simp) n c y y' z z' fun v h _ => by
      rcases v with v | v
      · simp at h
      · exact ⟨v, rfl⟩

/-- **`P ⊠ cone f` has no coefficients from the generators of `P ⊠ Q'` to those of `P ⊠ Q`.** -/
theorem boxTypeDACoeff_cone_inr_inl (n : ℕ) (c : Fin n → C) (y y' : Y) (z : Z') (z' : Z) :
    P.boxTypeDACoeff f.cone hdB n c (y, .inr z) (y', .inl z') = 0 :=
  P.boxTypeDACoeff_eq_zero_of_lt hdB _ (cone_coeff_eq_zero_of_lt f) hP n c (by simp)

/-! ### The homomorphism `P ⊠ f` -/

/-- **The homomorphism `P ⊠ f` induced on box tensor products of type `DA` bimodules** by a
homomorphism `f : Q → Q'` of the second factor, from `P ⊠ Q` to `P ⊠ Q'`
(`TauCeti.TypeDAStructure.boxTypeDA`), when the operations of `P` vanish from some arity on. It is
the corner of `P ⊠ cone f`, whose diagonal blocks are `P ⊠ Q` and `P ⊠ Q'`
(`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inl_inl`,
`TauCeti.TypeDAStructure.boxTypeDACoeff_cone_inr_inr`); its coefficients are the sums over cuts and
paths of `TauCeti.TypeDAStructure.boxTypeDAHom_coeff_eq_sum`. -/
noncomputable def boxTypeDAHom : TypeDAHom (P.boxTypeDA Q hdB hP) (P.boxTypeDA Q' hdB hP) :=
  TypeDAHom.ofCorner (P.boxTypeDA f.cone hdB hP) (Equiv.prodSumDistrib Y Z Z').symm
    (fun _ => by simp) (fun _ => by simp)
    (fun n c p p' => by simpa using P.boxTypeDACoeff_cone_inl_inl hdB hP f n c p.1 p'.1 p.2 p'.2)
    (fun n c p p' => by simpa using P.boxTypeDACoeff_cone_inr_inr hdB hP f n c p.1 p'.1 p.2 p'.2)

/-- The coefficients of `P ⊠ f` are the corner of `P ⊠ cone f`. -/
theorem boxTypeDAHom_coeff_apply (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP f).coeff n c p q =
      P.boxTypeDACoeff f.cone hdB n c (p.1, .inl p.2) (q.1, .inr q.2) := by
  simp [boxTypeDAHom]

/-- **The coefficients of `P ⊠ f` as sums over cuts and paths.** If the operations of `P` vanish
from arity `K` on, the coefficient of `P ⊠ f` on `c₁, …, cₙ` from `(y, z)` to `(y', z')` is the
sum, over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n` and the paths
`inl z = w₀ → w₁ → ⋯ → w_k = inr z'` of generators of the mapping cone of `f`, of the coefficient
from `y` to `y'` of `δ_k` of `P` on the entries from `wₜ` to `wₜ₊₁` of the block matrix of the cone
from `xₜ` to `xₜ₊₁`. Only the paths that cross once from `Q` to `Q'`, through a coefficient of `f`,
contribute. -/
theorem boxTypeDAHom_coeff_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ)
    (c : Fin n → C) (p : Y × Z) (q : Y × Z') :
    (P.boxTypeDAHom hdB hP f).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z ⊕ Z',
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = .inl p.2 ∧
            w (Fin.last k) = .inr q.2 then
          P.coeff k (fun t => f.cone.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
            (w t.succ)) p.1 q.1
        else 0 := by
  rw [boxTypeDAHom_coeff_apply, P.boxTypeDACoeff_eq_sum _ hdB hK]

/-- **`P ⊠ –` is additive**: `P ⊠ (f + g) = P ⊠ f + P ⊠ g`. -/
theorem boxTypeDAHom_add (g : TypeDAHom Q Q') :
    P.boxTypeDAHom hdB hP (f + g) = P.boxTypeDAHom hdB hP f + P.boxTypeDAHom hdB hP g := by
  have ⟨K, hK⟩ := hP
  ext n c p q
  rw [TypeDAHom.add_coeff, add_apply, Matrix.add_apply,
    P.boxTypeDAHom_coeff_eq_sum hdB hP _ hK, P.boxTypeDAHom_coeff_eq_sum hdB hP _ hK,
    P.boxTypeDAHom_coeff_eq_sum hdB hP _ hK]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  rw [ite_add_ite, add_zero]
  split_ifs with hc
  · rw [P.coeff_add_cone_blockMatrix f g c x w hc.2.2.1 hc.2.2.2, Matrix.add_apply]
  · rfl

/-- `P ⊠ 0 = 0`. -/
@[simp]
theorem boxTypeDAHom_zero : P.boxTypeDAHom hdB hP (0 : TypeDAHom Q Q') = 0 := by
  have h₀ : (0 : TypeDAHom Q Q') + 0 = 0 := by
    ext n c p q
    simp
  have h := P.boxTypeDAHom_add hdB hP (0 : TypeDAHom Q Q') 0
  rw [h₀] at h
  ext n c p q
  have := congrArg (fun φ : TypeDAHom (P.boxTypeDA Q hdB hP) (P.boxTypeDA Q' hdB hP) =>
    φ.coeff n c p q) h
  simpa using this

/-! ### The identity of the second factor -/

section Identity

variable [DecidableEq T] {idemA : Y → T} (hι : ∀ t, IsIdempotentElem (ιA t))
  (hdι : ∀ t, dA (ιA t) = 0)

omit hP in
/-- In lengths other than `1`, a path from the source to the target of the mapping cone of the
identity contributes nothing to `P ⊠ id`, for a strictly unital `P`: the step from the source to
the target carries an idempotent of `A` or `0`, and the operations `δ¹_{k+1}` with `k ≥ 2` vanish
on idempotents. -/
private theorem coeff_id_cone_blockMatrix_eq_zero (hPu : P.IsStrictlyUnital ιA idemA) {n k : ℕ}
    (hk : k ≠ 1) (c : Fin n → C) (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → Z ⊕ Z)
    {z z' : Z} (h₀ : w 0 = .inl z) (hk' : w (Fin.last k) = .inr z') :
    P.coeff k (fun t => (TypeDAHom.id Q hι hdι).cone.blockMatrix c (x t.castSucc) (x t.succ)
      (w t.castSucc) (w t.succ)) = 0 := by
  rcases k with _ | _ | k
  · rw [show Fin.last 0 = 0 from rfl, h₀] at hk'
    simp at hk'
  · exact absurd rfl hk
  by_cases hm : Monotone (coneLevel Z Z ∘ w)
  · -- The step from the source to the target carries an idempotent or `0`.
    obtain ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := exists_cone_crossing w hm h₀ hk'
    have hs := id_cone_blockMatrix_inl_inr (Q := Q) hι hdι c (x s.castSucc) (x s.succ) a b
    rw [← ha, ← hb] at hs
    split_ifs at hs
    · exact hPu.coeff_eq_zero (by omega) _ s (Q.idem a) hs
    · exact MultilinearMap.map_coord_zero _ s hs
  · exact P.coeff_blockMatrix_eq_zero_of_not_monotone_comp _ (cone_coeff_eq_zero_of_lt _) c x w hm

/-- **The identity of `Q` induces the projection onto the generators with matching idempotents.**
Let `P` be strictly unital (`TauCeti.TypeDAStructure.IsStrictlyUnital`) for right idempotents
`idemA`, and let the idempotents `ιA t` be idempotent cycles. The coefficient of `P ⊠ id` from
`(y, z)` to `(y', z')` is the idempotent `ιB (idem y)` of `y` in length zero when
`(y, z) = (y', z')` and the right idempotent of `y` is the idempotent of `z`, and `0` otherwise:
only the step of length one through the coefficient `ιA (idem z)` of the identity contributes,
by strict unitality. So `P ⊠ id` is the identity on the generators of the box tensor product over
the idempotents, and vanishes on the others. -/
theorem boxTypeDAHom_id_coeff_apply (hPu : P.IsStrictlyUnital ιA idemA) (n : ℕ) (c : Fin n → C)
    (p q : Y × Z) :
    (P.boxTypeDAHom hdB hP (TypeDAHom.id Q hι hdι)).coeff n c p q =
      if n = 0 ∧ p = q ∧ idemA p.1 = Q.idem p.2 then ιB (P.idem p.1) else 0 := by
  have ⟨K, hK⟩ := hP
  rw [P.boxTypeDAHom_coeff_eq_sum hdB hP _ (K := K + 2) fun k hk => hK k (by omega)]
  rw [sum_eq_single 1 (fun k _ hk => ?_) (by simp)]
  · -- The paths of length one: a single step from `inl z` to `inr z'` over all of `c`.
    rw [Fintype.sum_eq_single ![0, Fin.last n] fun x hx => sum_eq_zero fun w _ =>
        ite_eq_right_iff.2 fun hc => absurd (funext (Fin.forall_fin_two.2
          ⟨by simpa using hc.1, by simpa using hc.2.1⟩)) hx,
      Fintype.sum_eq_single ![.inl p.2, .inr q.2] fun w hw => ite_eq_right_iff.2 fun hc =>
        absurd (funext (Fin.forall_fin_two.2 ⟨by simpa using hc.2.2.1,
          by simpa using hc.2.2.2⟩)) hw]
    have hentry : (fun t : Fin 1 => (TypeDAHom.id Q hι hdι).cone.blockMatrix c
        (![0, Fin.last n] t.castSucc) (![0, Fin.last n] t.succ)
        (![Sum.inl p.2, Sum.inr q.2] t.castSucc) (![Sum.inl p.2, Sum.inr q.2] t.succ)) =
        fun _ => if n = 0 ∧ p.2 = q.2 then ιA (Q.idem p.2) else 0 := by
      funext t
      rw [Fin.fin_one_eq_zero t]
      simp [id_cone_blockMatrix_inl_inr, Fin.ext_iff, eq_comm (a := 0)]
    have hcond : ![(0 : Fin (n + 1)), Fin.last n] 0 = 0 ∧
        ![(0 : Fin (n + 1)), Fin.last n] (Fin.last 1) = Fin.last n ∧
        ![(Sum.inl p.2 : Z ⊕ Z), .inr q.2] 0 = .inl p.2 ∧
        ![(Sum.inl p.2 : Z ⊕ Z), .inr q.2] (Fin.last 1) = .inr q.2 := by
      simp
    simp only [hcond, and_self, ↓reduceIte]
    rw [hentry]
    by_cases h : n = 0 ∧ p.2 = q.2
    · obtain ⟨y, z⟩ := p
      obtain ⟨y', z'⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hPu.coeff_one_apply, eq_comm (a := idemA y)]
    · simp only [h, ↓reduceIte]
      rw [MultilinearMap.map_coord_zero _ 0 rfl, Matrix.zero_apply]
      exact (ite_eq_right_iff.2 fun h' => absurd ⟨h'.1, by rw [h'.2.1]⟩ h).symm
  · -- Paths of any other length contribute nothing.
    refine sum_eq_zero fun x _ => sum_eq_zero fun w _ => ite_eq_right_iff.2 fun hc => ?_
    rw [P.coeff_id_cone_blockMatrix_eq_zero hι hdι hPu hk c x w hc.2.2.1 hc.2.2.2,
      Matrix.zero_apply]

end Identity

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
  rw [boxTensorTypeDAHom_coeff_apply, P.boxTypeDAHom_id_coeff_apply hdB hP hι hdι hPu,
    TypeDAHom.id_coeff_apply]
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
    P.boxTypeDAHom_id_coeff_apply hdB hP hι hdι hPu]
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
