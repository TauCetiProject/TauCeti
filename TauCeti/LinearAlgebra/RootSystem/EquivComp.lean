/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.RootSystem.Hom

/-!
# Composing, inverting and conjugating equivalences of root pairings

Equivalences of root pairings form a groupoid: `RootPairing.Equiv.comp` composes them,
`RootPairing.Equiv.id` is the identity and `RootPairing.Equiv.symm` inverts. This file records the
laws of that groupoid which relate composition and inversion, together with the weight- and
coweight-space linear equivalences of a composite.

Conjugation by an equivalence `e : P.Equiv Q` is then built out of those laws: it carries an
automorphism `g` of `P` to `e ∘ g ∘ e⁻¹`, an automorphism of `Q`, and does so compatibly with the
group structures, with the weight-space, coweight-space and index-set data of an automorphism, and
with the actions of the automorphism groups on weight vectors and on root indices.

The statements are about two or three root pairings with unrelated index sets, weight spaces and
coweight spaces; nothing here needs any finiteness, reducedness or crystallographic hypothesis,
except the evaluation lemmas for Mathlib's constructor `RootPairing.Equiv.mk'`, whose own definition
needs them.
Laws about a single pairing are already available from the `Group (RootPairing.Equiv P P)`
instance, so they are not restated here; only their translation into the weight maps and index
permutations of products and powers of automorphisms is recorded.

## Main definitions

* `RootPairing.Equiv.autCongr`: conjugation by an equivalence, as a group isomorphism
  `P.Aut ≃* Q.Aut`.
* `RootPairing.equivMap`: the canonical equivalence `P.Equiv (P.map e f g)` to a pushforward along
  `e : ι ≃ ι₂`, `f : M ≃ₗ[R] M₂` and `g : N ≃ₗ[R] N₂`.
* `RootPairing.mapDual` and `RootPairing.equivMapDual`: pushforward of `P` along `e : ι ≃ ι₂` and
  `f : M ≃ₗ[R] M₂` onto `M₂` paired with `Module.Dual R M₂` by evaluation, and the canonical
  equivalence `P.Equiv (P.mapDual e f)`.

## Main results

* `RootPairing.mapDual_pairing` and `RootPairing.mapDual_reflectionPerm`: the pairings of roots with
  coroots and the reflection permutations of `P.mapDual e f` are those of `P`, reindexed by `e`.
* `RootPairing.Hom.coweightMap_eq_dualMap`: between root pairings given by evaluation, the coweight
  map of a morphism is the transpose of its weight map.
* `RootPairing.Equiv.weightEquiv_symm_root`: the inverse of the weight-space equivalence on roots.
* `RootPairing.Equiv.coe_weightEquiv` and `RootPairing.Equiv.coe_coweightEquiv`: the linear maps
  underlying the weight- and coweight-space equivalences are the weight and coweight maps.
* `RootPairing.Equiv.self_comp_symm` and `RootPairing.Equiv.symm_comp_self`: an equivalence
  composes with its inverse to the identity, in both orders.
* `RootPairing.Equiv.comp_symm_toHom_of_toHom_comp`: the inverses of two equivalences intertwine the
  same morphisms as the equivalences.
* `RootPairing.Equiv.symm_symm`: inverting an equivalence twice gives it back.
* `RootPairing.Equiv.symm_comp`: the inverse of a composite is the composite of the inverses in
  the reverse order.
* `RootPairing.Equiv.weightEquiv_id` and `RootPairing.Equiv.coweightEquiv_id`: the weight- and
  coweight-space equivalences of the identity.
* `RootPairing.Equiv.weightEquiv_comp`, `RootPairing.Equiv.coweightEquiv_comp`,
  `RootPairing.Equiv.weightEquiv_symm` and `RootPairing.Equiv.coweightEquiv_symm`: the weight- and
  coweight-space equivalences of a composite and of an inverse.
* `RootPairing.Equiv.weightEquiv_autCongr`, `RootPairing.Equiv.coweightEquiv_autCongr`,
  `RootPairing.Equiv.weightMap_autCongr`, `RootPairing.Equiv.coweightMap_autCongr` and
  `RootPairing.Equiv.indexEquiv_autCongr_apply`: the weight-space map, the coweight-space map and
  the index permutation of a conjugated automorphism are the conjugates of the originals.
* `RootPairing.Equiv.smul_index_eq_indexEquiv`: an automorphism acts on root indices through its
  index permutation.
* `RootPairing.Equiv.autCongr_toHom_comp`: an equivalence intertwines an automorphism with its
  conjugate.
* `RootPairing.Equiv.autCongr_smul` and `RootPairing.Equiv.autCongr_smul_index`: conjugation
  transports the actions on weight vectors and on root indices.
* `RootPairing.Equiv.autCongr_eq_mul_mul_inv`: conjugation by an automorphism, as an equivalence, is
  conjugation in the automorphism group.
* `RootPairing.Equiv.autCongr_id`, `RootPairing.Equiv.autCongr_symm` and
  `RootPairing.Equiv.autCongr_comp`: conjugation is functorial and respects inversion.
* `RootPairing.Hom.indexEquiv_pow`, `RootPairing.Hom.weightMap_pow` and
  `RootPairing.Hom.coweightMap_pow`: the index permutation, the weight map and the coweight map of a
  power of an endomorphism are the powers of those of the endomorphism.
* `RootPairing.Equiv.toHom_mul` and `RootPairing.Equiv.toHom_pow`: taking the underlying
  endomorphism of an automorphism respects products and powers.
* `RootPairing.Equiv.indexEquiv_zpow`, `RootPairing.Equiv.weightEquiv_zpow`,
  `RootPairing.Equiv.weightMap_zpow`, `RootPairing.Equiv.coweightEquiv_zpow` and
  `RootPairing.Equiv.coweightMap_zpow`: the same for integer powers of an automorphism, with
  `RootPairing.Equiv.weightEquiv_pow` and `RootPairing.Equiv.coweightEquiv_pow` for natural powers.
* `RootPairing.Hom.weightMap_comp_of_indexEquiv` and
  `RootPairing.Hom.indexEquiv_apply_of_weightMap_comp`: intertwining of weight-space
  endomorphisms and root-index permutations.
* `RootPairing.Equiv.indexEquiv_comm_of_commute` and
  `RootPairing.Equiv.weightEquiv_comp_weightMap_of_commute`: an automorphism commuting with `σ`
  intertwines `σ` with itself on root indices and on weights.
* `RootPairing.Equiv.weightMap_mk'`, `RootPairing.Equiv.weightEquiv_mk'`,
  `RootPairing.Equiv.coweightMap_mk'`, `RootPairing.Equiv.coweightEquiv_mk'` and
  `RootPairing.Equiv.indexEquiv_mk'`: the equivalence built by `RootPairing.Equiv.mk'` from a
  root-preserving linear equivalence has that linear equivalence as its weight-space map, its
  transposed dual as its coweight-space map, and the given bijection as its index map.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing.Equiv

variable {ι ι₂ ι₃ R M N M₂ N₂ M₃ N₃ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

/-- The morphism underlying the identity equivalence is the identity. -/
@[simp]
theorem toHom_id : (RootPairing.Equiv.id P).toHom = .id P :=
  (rfl)

/-- The inverse of the weight-space equivalence sends the root with the image index to the original
root. -/
@[simp]
theorem weightEquiv_symm_root (e : P.Equiv Q) (i : ι) :
    e.weightEquiv.symm (Q.root (e.indexEquiv i)) = P.root i := by
  rw [← Hom.root_weightMap_apply P Q i e.toHom, weightEquiv_symm_weightMap]

/-- The linear map underlying the weight-space equivalence is the weight map.

Not a `simp` lemma: it would hide the linear equivalence from `simp` lemmas such as
`LinearEquiv.comp_symm`. -/
theorem coe_weightEquiv (e : P.Equiv Q) : (e.weightEquiv : M →ₗ[R] M₂) = e.weightMap :=
  LinearMap.ext fun x ↦ by rw [LinearEquiv.coe_toLinearMap, weightEquiv_apply]

/-- The linear map underlying the coweight-space equivalence is the coweight map.

Not a `simp` lemma, for the same reason as `RootPairing.Equiv.coe_weightEquiv`. -/
theorem coe_coweightEquiv (e : P.Equiv Q) : (e.coweightEquiv : N₂ →ₗ[R] N) = e.coweightMap :=
  LinearMap.ext fun y ↦ by rw [LinearEquiv.coe_toLinearMap, coweightEquiv_apply]

/-- An equivalence of root pairings composed with its inverse is the identity of the target. -/
@[simp]
theorem self_comp_symm (e : P.Equiv Q) :
    RootPairing.Equiv.comp e (RootPairing.Equiv.symm P Q e) = RootPairing.Equiv.id Q := by
  ext x <;> simp

/-- The inverse of an equivalence of root pairings composed with it is the identity of the
source. -/
@[simp]
theorem symm_comp_self (e : P.Equiv Q) :
    RootPairing.Equiv.comp (RootPairing.Equiv.symm P Q e) e = RootPairing.Equiv.id P := by
  ext x <;> simp

/-- If two equivalences intertwine the morphisms `f` and `g`, then so do their inverses. -/
theorem comp_symm_toHom_of_toHom_comp {ι₄ M₄ N₄ : Type*} [AddCommGroup M₄] [Module R M₄]
    [AddCommGroup N₄] [Module R N₄] {S' : RootPairing ι₄ R M₄ N₄} {e : P.Equiv Q}
    {e' : S.Equiv S'} {f : P.Hom S} {g : Q.Hom S'} (h : e'.toHom.comp f = g.comp e.toHom) :
    f.comp (RootPairing.Equiv.symm P Q e).toHom =
      (RootPairing.Equiv.symm S S' e').toHom.comp g := by
  have hs : e.toHom.comp (RootPairing.Equiv.symm P Q e).toHom = .id Q := by simp [← toHom_comp]
  have hs' : (RootPairing.Equiv.symm S S' e').toHom.comp e'.toHom = .id S := by
    simp [← toHom_comp]
  calc f.comp (RootPairing.Equiv.symm P Q e).toHom
    _ = (((RootPairing.Equiv.symm S S' e').toHom.comp e'.toHom).comp f).comp
          (RootPairing.Equiv.symm P Q e).toHom := by simp [hs']
    _ = ((RootPairing.Equiv.symm S S' e').toHom.comp (g.comp e.toHom)).comp
          (RootPairing.Equiv.symm P Q e).toHom := by rw [Hom.comp_assoc _ _ f, h]
    _ = (RootPairing.Equiv.symm S S' e').toHom.comp g := by simp [hs]

/-- The weight-space equivalence of the identity is the identity. -/
@[simp]
theorem weightEquiv_id : (RootPairing.Equiv.id P).weightEquiv = .refl R M :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The coweight-space equivalence of the identity is the identity. -/
@[simp]
theorem coweightEquiv_id : RootPairing.Equiv.coweightEquiv (RootPairing.Equiv.id P) = .refl R N :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The weight-space equivalence of a composite is the composite of the weight-space
equivalences. -/
@[simp]
theorem weightEquiv_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    weightEquiv (RootPairing.Equiv.comp f e) = e.weightEquiv ≪≫ₗ f.weightEquiv :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The coweight-space equivalence of a composite is the composite of the coweight-space
equivalences, in the reverse order. -/
@[simp]
theorem coweightEquiv_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    RootPairing.Equiv.coweightEquiv (RootPairing.Equiv.comp f e) =
      f.coweightEquiv ≪≫ₗ e.coweightEquiv :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The weight-space equivalence of an inverse is the inverse of the weight-space equivalence. -/
@[simp]
theorem weightEquiv_symm (e : P.Equiv Q) :
    (RootPairing.Equiv.symm P Q e).weightEquiv = e.weightEquiv.symm := by
  ext x
  simp

/-- The coweight-space equivalence of an inverse is the inverse of the coweight-space
equivalence. -/
@[simp]
theorem coweightEquiv_symm (e : P.Equiv Q) :
    (RootPairing.Equiv.symm P Q e).coweightEquiv = e.coweightEquiv.symm := by
  ext x
  simp

/-- Inverting an equivalence of root pairings twice gives it back. -/
@[simp]
theorem symm_symm (e : P.Equiv Q) :
    RootPairing.Equiv.symm Q P (RootPairing.Equiv.symm P Q e) = e := by
  ext x <;> simp

/-- The inverse of a composite of equivalences is the composite of the inverses, in the reverse
order. -/
@[simp]
theorem symm_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    RootPairing.Equiv.symm P S (RootPairing.Equiv.comp f e) =
      RootPairing.Equiv.comp (RootPairing.Equiv.symm P Q e) (RootPairing.Equiv.symm Q S f) := by
  ext x <;> simp

/-- The action of the automorphism group on root indices is through `indexEquiv`.

Not a `simp` lemma: it would rewrite the left-hand side of the `simp` lemma
`RootPairing.Equiv.autCongr_smul_index`, which is stated for the action. -/
theorem smul_index_eq_indexEquiv (g : Aut P) (i : ι) :
    g • i = g.indexEquiv i :=
  (rfl)

noncomputable section Conjugation

/-- **Conjugation by an equivalence of root pairings**, as a group isomorphism of automorphism
groups: an automorphism `g` of `P` is carried to `e ∘ g ∘ e⁻¹`. -/
def autCongr (e : P.Equiv Q) : Aut P ≃* Aut Q where
  toFun g := .comp e (.comp g (.symm P Q e))
  invFun h := .comp (.symm P Q e) (.comp h e)
  left_inv g := by ext x <;> simp
  right_inv h := by ext x <;> simp
  map_mul' g₁ g₂ := by ext x <;> simp

/-- Applying `e.autCongr` to `g` yields the composite `e ∘ g ∘ e⁻¹`. -/
theorem autCongr_apply (e : P.Equiv Q) (g : Aut P) :
    e.autCongr g = .comp e (.comp g (.symm P Q e)) :=
  (rfl)

/-- The unit of the automorphism group is the identity equivalence. -/
theorem one_eq_id : (1 : Aut P) = RootPairing.Equiv.id P :=
  (rfl)

/-- The inverse in the automorphism group is the inverse equivalence. -/
theorem inv_eq_symm (g : Aut P) : g⁻¹ = RootPairing.Equiv.symm P P g :=
  (rfl)

/-- An equivalence intertwines an automorphism with its conjugate. -/
theorem autCongr_toHom_comp (e : P.Equiv Q) (g : Aut P) :
    (e.autCongr g).toHom.comp e.toHom = e.toHom.comp g.toHom := by
  rw [autCongr_apply, ← toHom_comp, ← toHom_comp, comp_assoc, comp_assoc, symm_comp_self, id_comp]

/-- For an automorphism `f` of `Q`, conjugation by `f` as an equivalence is conjugation in the
automorphism group. -/
theorem autCongr_eq_mul_mul_inv (f g : Aut Q) : autCongr f g = f * g * f⁻¹ := by
  rw [autCongr_apply, mul_assoc, mul_eq_comp, mul_eq_comp, inv_eq_symm]

/-- The inverse of conjugation by `e` is conjugation by `e⁻¹`.

Not a `simp` lemma: it would rewrite `e.autCongr.symm` before `MulEquiv.symm_apply_apply` and
`MulEquiv.apply_symm_apply` can cancel it. -/
theorem autCongr_symm (e : P.Equiv Q) :
    e.autCongr.symm = (RootPairing.Equiv.symm P Q e).autCongr :=
  MulEquiv.ext fun h ↦ e.autCongr.injective (by ext x <;> simp [autCongr_apply])

/-- The weight-space equivalence of a conjugated automorphism is the conjugate of its
weight-space equivalence. -/
@[simp]
theorem weightEquiv_autCongr (e : P.Equiv Q) (g : Aut P) :
    weightEquiv (e.autCongr g) = e.weightEquiv.symm ≪≫ₗ g.weightEquiv ≪≫ₗ e.weightEquiv := by
  simp [autCongr_apply]

/-- The weight map of a conjugated automorphism is the conjugate of its weight map. -/
@[simp]
theorem weightMap_autCongr (e : P.Equiv Q) (g : Aut P) :
    (e.autCongr g).weightMap = e.weightMap ∘ₗ g.weightMap ∘ₗ e.weightEquiv.symm.toLinearMap := by
  ext x
  simp [autCongr_apply]

/-- The coweight-space equivalence of a conjugated automorphism is the conjugate of its
coweight-space equivalence, in the reverse order since `coweightEquiv` is contravariant. -/
@[simp]
theorem coweightEquiv_autCongr (e : P.Equiv Q) (g : Aut P) :
    RootPairing.Equiv.coweightEquiv (e.autCongr g) =
      e.coweightEquiv ≪≫ₗ g.coweightEquiv ≪≫ₗ e.coweightEquiv.symm := by
  rw [autCongr_apply, coweightEquiv_comp, coweightEquiv_comp, coweightEquiv_symm,
    ← LinearEquiv.trans_assoc]

/-- The coweight map of a conjugated automorphism is the conjugate of its coweight map, in the
reverse order since `coweightMap` is contravariant. -/
@[simp]
theorem coweightMap_autCongr (e : P.Equiv Q) (g : Aut P) :
    (e.autCongr g).coweightMap =
      e.coweightEquiv.symm.toLinearMap ∘ₗ g.coweightMap ∘ₗ e.coweightMap := by
  ext y
  simp [autCongr_apply]

/-- The index permutation of a conjugated automorphism is the conjugated index permutation. -/
@[simp]
theorem indexEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (i : ι₂) :
    (e.autCongr g).indexEquiv i = e.indexEquiv (g.indexEquiv (e.indexEquiv.symm i)) := by
  simp [autCongr_apply]

/-- Conjugation transports the action on weight vectors along `e.weightEquiv`.

Not a `simp` lemma: `RootPairing.Equiv.weightEquiv_apply` rewrites `e.weightEquiv x` in the
left-hand side to `(↑e).weightMap x`, so the statement is not in `simp`-normal form. -/
theorem autCongr_smul (e : P.Equiv Q) (g : Aut P) (x : M) :
    e.autCongr g • e.weightEquiv x = e.weightEquiv (g • x) := by
  -- Mathlib defines `DistribMulAction P.Aut M` by `w • v := weightHom P w v = w.weightEquiv v`.
  have h : e.autCongr g • e.weightEquiv x = weightEquiv (e.autCongr g) (e.weightEquiv x) := (rfl)
  have h' : g • x = g.weightEquiv x := (rfl)
  rw [h, h', weightEquiv_autCongr, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- Conjugation transports the action on root indices along `e.indexEquiv`. -/
@[simp]
theorem autCongr_smul_index (e : P.Equiv Q) (g : Aut P) (i : ι) :
    e.autCongr g • e.indexEquiv i = e.indexEquiv (g • i) := by
  rw [RootPairing.Equiv.smul_index_eq_indexEquiv, RootPairing.Equiv.smul_index_eq_indexEquiv,
    RootPairing.Equiv.indexEquiv_autCongr_apply, Equiv.symm_apply_apply]

/-- Conjugation by the identity equivalence is the identity. -/
@[simp]
theorem autCongr_id :
    (RootPairing.Equiv.id P).autCongr = MulEquiv.refl (Aut P) :=
  MulEquiv.ext fun g ↦ by
    rw [← one_eq_id, autCongr_eq_mul_mul_inv, inv_one, mul_one, one_mul, MulEquiv.refl_apply]

/-- Conjugation by a composite is the composite of the conjugations. -/
@[simp]
theorem autCongr_comp (e : P.Equiv Q) (f : Q.Equiv S) :
    (RootPairing.Equiv.comp f e).autCongr = e.autCongr.trans f.autCongr :=
  MulEquiv.ext fun g ↦ by
    simp only [RootPairing.Equiv.autCongr_apply, MulEquiv.trans_apply,
      RootPairing.Equiv.symm_comp, RootPairing.Equiv.comp_assoc]

end Conjugation

section Intertwine

/-- When the roots of `P` span, a homomorphism intertwining endomorphisms `σ` and `τ` on root
indices intertwines their weight-space endomorphisms on all of `M`. -/
theorem _root_.RootPairing.Hom.weightMap_comp_of_indexEquiv
    (hspan : Submodule.span R (Set.range P.root) = ⊤) (f : P.Hom Q)
    {σ : End P} {τ : End Q}
    (h : ∀ j, f.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (f.indexEquiv j)) :
    f.weightMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ f.weightMap := by
  refine LinearMap.ext_on_range hspan fun j ↦ ?_
  simp only [LinearMap.comp_apply, Hom.root_weightMap_apply P P j σ,
    Hom.root_weightMap_apply P Q _ f, Hom.root_weightMap_apply Q Q _ τ, h j]

/-- A homomorphism intertwining the weight-space endomorphisms of `σ` and `τ` intertwines their
index permutations. No spanning assumption is needed. -/
theorem _root_.RootPairing.Hom.indexEquiv_apply_of_weightMap_comp (f : P.Hom Q) {σ : End P}
    {τ : End Q} (hw : f.weightMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ f.weightMap) (j : ι) :
    f.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (f.indexEquiv j) := by
  apply Q.root.injective
  simpa only [LinearMap.comp_apply, Hom.root_weightMap_apply P P j σ,
    Hom.root_weightMap_apply P Q _ f, Hom.root_weightMap_apply Q Q _ τ] using
    LinearMap.congr_fun hw (P.root j)

/-- An automorphism commuting with `σ` commutes with it on root indices. -/
theorem indexEquiv_comm_of_commute {g σ : Aut P} (h : Commute g σ) (j : ι) :
    g.indexEquiv (σ.indexEquiv j) = σ.indexEquiv (g.indexEquiv j) := by
  simpa [mul_eq_comp] using congrArg (fun k : Aut P ↦ k.indexEquiv j) h.eq

/-- An automorphism commuting with `σ` intertwines the weight-space endomorphism of `σ` with
itself. -/
theorem weightEquiv_comp_weightMap_of_commute {g σ : Aut P} (h : Commute g σ) :
    g.weightEquiv.toLinearMap ∘ₗ σ.weightMap = σ.weightMap ∘ₗ g.weightEquiv.toLinearMap :=
  LinearMap.ext fun x ↦ by
    simpa using congrArg (fun k : Aut P ↦ k.weightEquiv x) h.eq

end Intertwine

section Pow

/-- The index permutation of a power of an endomorphism is the power of its index permutation. -/
@[simp]
theorem _root_.RootPairing.Hom.indexEquiv_pow (σ : End P) (n : ℕ) :
    (σ ^ n).indexEquiv = σ.indexEquiv ^ n := by
  simpa [Hom.indexHom] using map_pow (Hom.indexHom P) σ n

/-- The weight map of a power of an endomorphism is the power of its weight map. -/
@[simp]
theorem _root_.RootPairing.Hom.weightMap_pow (σ : End P) (n : ℕ) :
    (σ ^ n).weightMap = σ.weightMap ^ n := by
  simpa [Hom.weightHom] using map_pow (Hom.weightHom P) σ n

/-- The coweight map of a power of an endomorphism is the power of its coweight map. -/
@[simp]
theorem _root_.RootPairing.Hom.coweightMap_pow (σ : End P) (n : ℕ) :
    (σ ^ n).coweightMap = σ.coweightMap ^ n := by
  simpa [Hom.coweightHom, MulOpposite.op_pow] using
    congrArg MulOpposite.unop (map_pow (Hom.coweightHom P) σ n)

/-- The endomorphism underlying a product of automorphisms is the product of the underlying
endomorphisms.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites its left-hand side. -/
theorem toHom_mul (σ τ : Aut P) : (σ * τ).toHom = σ.toHom * τ.toHom := by
  rw [← toEndUnit_val, map_mul, Units.val_mul, toEndUnit_val, toEndUnit_val]

/-- Taking the underlying endomorphism commutes with natural powers. -/
@[simp]
theorem toHom_pow (σ : Aut P) (n : ℕ) : (σ ^ n).toHom = σ.toHom ^ n := by
  rw [← toEndUnit_val, map_pow, Units.val_pow_eq_pow_val, toEndUnit_val]

/-- The index permutation of an integer power of an automorphism is the integer power of its index
permutation. -/
@[simp]
theorem indexEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).indexEquiv = σ.indexEquiv ^ n := by
  rw [← indexHom_apply, map_zpow, indexHom_apply]

/-- The weight-space equivalence of a power of an automorphism is the power of its weight-space
equivalence.

Not a `simp` lemma: `(σ ^ n).weightEquiv x` otherwise simplifies to `(σ.weightEquiv ^ n) x`,
splitting the applied normal form from `(σ.weightMap ^ n) x`. -/
theorem weightEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).weightEquiv = σ.weightEquiv ^ n := by
  rw [← weightHom_apply, map_pow, weightHom_apply]

/-- The weight-space equivalence of an integer power of an automorphism is the integer power of
its weight-space equivalence. -/
@[simp]
theorem weightEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).weightEquiv = σ.weightEquiv ^ n := by
  rw [← weightHom_apply, map_zpow, weightHom_apply]

/-- The weight map of an integer power of an automorphism is the linear map underlying the integer
power of its weight-space equivalence. -/
@[simp]
theorem weightMap_zpow (σ : Aut P) (n : ℤ) :
    (σ ^ n).weightMap = (σ.weightEquiv ^ n).toLinearMap := by
  ext x
  rw [← weightEquiv_apply, weightEquiv_zpow, LinearEquiv.coe_toLinearMap]

/-- The coweight-space equivalence of a power of an automorphism is the power of its
coweight-space equivalence.

Not a `simp` lemma, for the same reason as `RootPairing.Equiv.weightEquiv_pow`. -/
theorem coweightEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).coweightEquiv = σ.coweightEquiv ^ n := by
  rw [← coweightHom_op, map_pow, MulOpposite.unop_pow, coweightHom_op]

/-- The coweight-space equivalence of an integer power of an automorphism is the integer power of
its coweight-space equivalence. -/
@[simp]
theorem coweightEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).coweightEquiv = σ.coweightEquiv ^ n := by
  rw [← coweightHom_op, map_zpow, MulOpposite.unop_zpow, coweightHom_op]

/-- The coweight map of an integer power of an automorphism is the linear map underlying the
integer power of its coweight-space equivalence. -/
@[simp]
theorem coweightMap_zpow (σ : Aut P) (n : ℤ) :
    (σ ^ n).coweightMap = (σ.coweightEquiv ^ n).toLinearMap := by
  ext y
  rw [← coweightEquiv_apply, coweightEquiv_zpow, LinearEquiv.coe_toLinearMap]

end Pow

section Mk'

variable [IsDomain R] [CharZero R] [Finite ι₂] [P.IsRootSystem] [Q.IsRootSystem]
  (f : M ≃ₗ[R] M₂) (e : ι ≃ ι₂) (hf : ∀ i, f (P.root i) = Q.root (e i))

/-- The weight map built by `RootPairing.Equiv.mk'` is the given linear equivalence. -/
@[simp]
theorem weightMap_mk' : (mk' P Q f e hf).weightMap = f.toLinearMap :=
  (rfl)

/-- The weight-space equivalence built by `RootPairing.Equiv.mk'` is the given linear
equivalence. -/
@[simp]
theorem weightEquiv_mk' : (mk' P Q f e hf).weightEquiv = f :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The coweight map built by `RootPairing.Equiv.mk'` is the transposed dual of the given linear
equivalence. -/
@[simp]
theorem coweightMap_mk' : (mk' P Q f e hf).coweightMap =
    (Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm)).toLinearMap :=
  (rfl)

/-- The coweight-space equivalence built by `RootPairing.Equiv.mk'` is the transposed dual of the
given linear equivalence. -/
@[simp]
theorem coweightEquiv_mk' : (mk' P Q f e hf).coweightEquiv =
    Q.flip.toPerfPair.trans (f.dualMap.trans P.flip.toPerfPair.symm) :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The equivalence built by `RootPairing.Equiv.mk'` acts on root indices by the given
bijection. -/
@[simp]
theorem indexEquiv_mk' : (mk' P Q f e hf).indexEquiv = e :=
  (rfl)

end Mk'

end RootPairing.Equiv

namespace RootPairing

section Map

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  (P : RootPairing ι R M N) (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂) (g : N ≃ₗ[R] N₂)

/-- The canonical equivalence of root pairings from `P` to its pushforward `P.map e f g`. -/
noncomputable def equivMap : P.Equiv (P.map e f g) where
  weightMap := f.toLinearMap
  coweightMap := g.symm.toLinearMap
  indexEquiv := e
  weight_coweight_transpose := by ext y x; simp [RootPairing.map]
  root_weightMap := by ext i; simp [RootPairing.map]
  coroot_coweightMap := by ext i; simp [RootPairing.map]
  bijective_weightMap := f.bijective
  bijective_coweightMap := g.symm.bijective

@[simp]
theorem equivMap_weightMap : (P.equivMap e f g).weightMap = f.toLinearMap :=
  (rfl)

@[simp]
theorem equivMap_weightEquiv : (P.equivMap e f g).weightEquiv = f :=
  LinearEquiv.ext fun _ ↦ by simp

@[simp]
theorem equivMap_coweightMap : (P.equivMap e f g).coweightMap = g.symm.toLinearMap :=
  (rfl)

@[simp]
theorem equivMap_coweightEquiv : (P.equivMap e f g).coweightEquiv = g.symm :=
  LinearEquiv.ext fun _ ↦ by simp

@[simp]
theorem equivMap_indexEquiv : (P.equivMap e f g).indexEquiv = e :=
  (rfl)

end Map

/-- If `P` and `Q` pair their weight modules with the linear duals by evaluation, then on coweights
a morphism from `P` to `Q` is restriction of linear forms along its weight map. -/
theorem Hom.coweightMap_eq_dualMap {ι ι₂ R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] {P : RootPairing ι R M (Module.Dual R M)}
    {Q : RootPairing ι₂ R M₂ (Module.Dual R M₂)} (hP : P.toLinearMap = Module.Dual.eval R M)
    (hQ : Q.toLinearMap = Module.Dual.eval R M₂) (f : P.Hom Q) :
    f.coweightMap = f.weightMap.dualMap := by
  ext φ x
  simpa [hP, hQ] using
    (LinearMap.congr_fun (Hom.weight_coweight_transpose_apply _ _ φ f) x).symm

section MapDual

variable {ι ι₂ R M N M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂]
  (P : RootPairing ι R M N) (e : ι ≃ ι₂) (f : M ≃ₗ[R] M₂)

/-- Transport a root pairing along `e : ι ≃ ι₂` and `f : M ≃ₗ[R] M₂` onto `M₂` paired with its
linear dual `Module.Dual R M₂` by evaluation. -/
noncomputable def mapDual : RootPairing ι₂ R M₂ (Module.Dual R M₂) :=
  P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)

instance [P.IsRootSystem] : (P.mapDual e f).IsRootSystem :=
  inferInstanceAs (P.map e f (P.flip.toPerfPair.trans f.symm.dualMap)).IsRootSystem

@[simp]
theorem mapDual_toLinearMap : (P.mapDual e f).toLinearMap = Module.Dual.eval R M₂ := by
  ext x φ; simp [mapDual, RootPairing.map]

theorem mapDual_toLinearMap_apply (x : M₂) (φ : Module.Dual R M₂) :
    (P.mapDual e f).toLinearMap x φ = φ x := by simp

@[simp]
theorem mapDual_root_apply (i : ι₂) :
    (P.mapDual e f).root i = f (P.root (e.symm i)) :=
  (rfl)

@[simp]
theorem mapDual_coroot (i : ι₂) :
    (P.mapDual e f).coroot i = (P.coroot' (e.symm i)).comp f.symm.toLinearMap := by
  ext x; simp [mapDual, RootPairing.map, coroot']

theorem mapDual_coroot_apply (i : ι₂) (x : M₂) :
    (P.mapDual e f).coroot i x = P.coroot' (e.symm i) (f.symm x) := by simp

@[simp]
theorem mapDual_reflectionPerm (i j : ι₂) :
    (P.mapDual e f).reflectionPerm i j = e (P.reflectionPerm (e.symm i) (e.symm j)) :=
  (rfl)

@[simp]
theorem mapDual_pairing (i j : ι₂) :
    (P.mapDual e f).pairing i j = P.pairing (e.symm i) (e.symm j) := by
  rw [← root_coroot_eq_pairing, mapDual_toLinearMap_apply, mapDual_coroot_apply, mapDual_root_apply,
    LinearEquiv.symm_apply_apply, root_coroot'_eq_pairing]

/-- The canonical equivalence of root pairings from `P` to `P.mapDual e f`. -/
noncomputable def equivMapDual : P.Equiv (P.mapDual e f) :=
  P.equivMap e f (P.flip.toPerfPair.trans f.symm.dualMap)

@[simp]
theorem equivMapDual_weightMap : (P.equivMapDual e f).weightMap = f.toLinearMap := by
  rw [equivMapDual, equivMap_weightMap]

@[simp]
theorem equivMapDual_weightEquiv : (P.equivMapDual e f).weightEquiv = f :=
  LinearEquiv.ext fun _ ↦ by simp

@[simp]
theorem equivMapDual_coweightMap : (P.equivMapDual e f).coweightMap =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm.toLinearMap := by
  rw [equivMapDual, equivMap_coweightMap]

@[simp]
theorem equivMapDual_coweightEquiv : (P.equivMapDual e f).coweightEquiv =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm :=
  LinearEquiv.ext fun _ ↦ by simp

@[simp]
theorem equivMapDual_indexEquiv : (P.equivMapDual e f).indexEquiv = e := by
  rw [equivMapDual, equivMap_indexEquiv]

end MapDual

end RootPairing
