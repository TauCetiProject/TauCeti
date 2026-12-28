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

* `RootPairing.Equiv.self_comp_symm` and `RootPairing.Equiv.symm_comp_self`: an equivalence
  composes with its inverse to the identity, in both orders.
* `RootPairing.Equiv.symm_symm`: inverting an equivalence twice gives it back.
* `RootPairing.Equiv.symm_comp`: the inverse of a composite is the composite of the inverses in
  the reverse order.
* `RootPairing.Equiv.weightEquiv_comp`, `RootPairing.Equiv.coweightEquiv_comp`,
  `RootPairing.Equiv.weightEquiv_symm` and `RootPairing.Equiv.coweightEquiv_symm`: the weight- and
  coweight-space equivalences of a composite and of an inverse.
* `RootPairing.Equiv.weightEquiv_autCongr`, `RootPairing.Equiv.coweightEquiv_autCongr`,
  `RootPairing.Equiv.weightEquiv_autCongr_apply`,
  `RootPairing.Equiv.coweightEquiv_autCongr_apply` and
  `RootPairing.Equiv.indexEquiv_autCongr_apply`: the weight-space map, the coweight-space map and
  the index permutation of a conjugated automorphism are the conjugates of the originals.
* `RootPairing.Equiv.smul_index_eq_indexEquiv`: an automorphism acts on root indices through its
  index permutation.
* `RootPairing.Equiv.autCongr_smul` and `RootPairing.Equiv.autCongr_smul_index`: conjugation
  transports the actions on weight vectors and on root indices.
* `RootPairing.Equiv.autCongr_eq_mul_mul_inv`: conjugation by an automorphism, as an equivalence, is
  conjugation in the automorphism group.
* `RootPairing.Equiv.autCongr_id`, `RootPairing.Equiv.autCongr_symm` and
  `RootPairing.Equiv.autCongr_comp`: conjugation is functorial and respects inversion.
* `RootPairing.Hom.indexEquiv_pow`, `RootPairing.Hom.weightMap_pow`,
  `RootPairing.Hom.coweightMap_pow`, `RootPairing.Equiv.indexEquiv_pow`,
  `RootPairing.Equiv.indexEquiv_zpow`, `RootPairing.Equiv.weightEquiv_pow`,
  `RootPairing.Equiv.weightEquiv_zpow`, `RootPairing.Equiv.coweightEquiv_pow`,
  `RootPairing.Equiv.coweightEquiv_zpow`, `RootPairing.Equiv.weightMap_pow` and
  `RootPairing.Equiv.coweightMap_pow`: the index permutation, weight map and coweight map of a
  power of an endomorphism or automorphism are the powers of those of the endomorphism or
  automorphism.
* `RootPairing.Hom.weightMap_comp_of_indexEquiv`,
  `RootPairing.Hom.indexEquiv_apply_of_weightMap_comp`,
  `RootPairing.Equiv.weightEquiv_comp_weightMap_of_indexEquiv`, and
  `RootPairing.Equiv.indexEquiv_apply_of_weightEquiv_comp_weightMap`: intertwining of weight-space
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
    (RootPairing.Equiv.symm P Q e).weightEquiv = e.weightEquiv.symm :=
  LinearEquiv.ext fun _ ↦ by simp

/-- The coweight-space equivalence of an inverse is the inverse of the coweight-space
equivalence. -/
@[simp]
theorem coweightEquiv_symm (e : P.Equiv Q) :
    (RootPairing.Equiv.symm P Q e).coweightEquiv = e.coweightEquiv.symm :=
  LinearEquiv.ext fun _ ↦ by simp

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

/-- The inverse in the automorphism group is the inverse equivalence. -/
theorem inv_eq_symm (g : Aut P) : g⁻¹ = RootPairing.Equiv.symm P P g :=
  (rfl)

/-- For an automorphism `f` of `Q`, conjugation by `f` as an equivalence is conjugation in the
automorphism group. -/
theorem autCongr_eq_mul_mul_inv (f g : Aut Q) : autCongr f g = f * g * f⁻¹ := by
  rw [autCongr_apply, mul_assoc, mul_eq_comp, mul_eq_comp, inv_eq_symm]

/-- Applying the inverse of `e.autCongr` to `h` yields `e⁻¹ ∘ h ∘ e`. -/
theorem autCongr_symm_apply (e : P.Equiv Q) (h : Aut Q) :
    e.autCongr.symm h = .comp (.symm P Q e) (.comp h e) :=
  (rfl)

/-- The inverse of conjugation by `e` is conjugation by `e⁻¹`. -/
@[simp]
theorem autCongr_symm (e : P.Equiv Q) :
    e.autCongr.symm = (RootPairing.Equiv.symm P Q e).autCongr :=
  MulEquiv.ext fun h ↦ by simp [autCongr_symm_apply, autCongr_apply]

/-- The weight-space equivalence of a conjugated automorphism is the conjugate of its
weight-space equivalence. -/
@[simp]
theorem weightEquiv_autCongr (e : P.Equiv Q) (g : Aut P) :
    weightEquiv (e.autCongr g) = e.weightEquiv.symm ≪≫ₗ g.weightEquiv ≪≫ₗ e.weightEquiv := by
  simp [autCongr_apply]

/-- The weight-space map of a conjugated automorphism is the conjugated weight-space map.

Not a `simp` lemma: `RootPairing.Equiv.weightEquiv_apply` rewrites the left-hand side to the
underlying `weightMap`, so the statement is not in `simp`-normal form. The intended interface is
`RootPairing.Equiv.weightEquiv_autCongr` or `RootPairing.Equiv.autCongr_smul`. -/
theorem weightEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (x : M₂) :
    weightEquiv (e.autCongr g) x = e.weightEquiv (g.weightEquiv (e.weightEquiv.symm x)) := by
  rw [weightEquiv_autCongr, LinearEquiv.trans_apply, LinearEquiv.trans_apply]

/-- The coweight-space equivalence of a conjugated automorphism is the conjugate of its
coweight-space equivalence, in the reverse order since `coweightEquiv` is contravariant. -/
@[simp]
theorem coweightEquiv_autCongr (e : P.Equiv Q) (g : Aut P) :
    RootPairing.Equiv.coweightEquiv (e.autCongr g) =
      e.coweightEquiv ≪≫ₗ g.coweightEquiv ≪≫ₗ e.coweightEquiv.symm := by
  rw [autCongr_apply, coweightEquiv_comp, coweightEquiv_comp, coweightEquiv_symm,
    ← LinearEquiv.trans_assoc]

/-- The coweight-space map of a conjugated automorphism is the conjugated coweight-space map. Note
that `RootPairing.Equiv.coweightEquiv` is contravariant, so the conjugation runs the other way
round than for weight spaces; applying `e.coweightEquiv` to both sides turns this into
`e.coweightEquiv ((e.autCongr g).coweightEquiv y) = g.coweightEquiv (e.coweightEquiv y)`.

Not a `simp` lemma, for the same reason as
`RootPairing.Equiv.weightEquiv_autCongr_apply`: `RootPairing.Equiv.coweightEquiv_apply` rewrites
the left-hand side to the underlying `coweightMap`. -/
theorem coweightEquiv_autCongr_apply (e : P.Equiv Q) (g : Aut P) (y : N₂) :
    RootPairing.Equiv.coweightEquiv (e.autCongr g) y =
      e.coweightEquiv.symm (g.coweightEquiv (e.coweightEquiv y)) := by
  rw [coweightEquiv_autCongr, LinearEquiv.trans_apply, LinearEquiv.trans_apply]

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
  rw [h, h', RootPairing.Equiv.weightEquiv_autCongr_apply, LinearEquiv.symm_apply_apply]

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
    -- `RootPairing.Equiv.symm P P` and `RootPairing.Equiv.id P` are the inversion and the unit of
    -- the group `RootPairing.Equiv P P`, so the inverse of the identity is `inv_one`.
    have h : RootPairing.Equiv.symm P P (RootPairing.Equiv.id P) = RootPairing.Equiv.id P :=
      inv_one
    rw [RootPairing.Equiv.autCongr_apply, h,
      RootPairing.Equiv.id_comp, RootPairing.Equiv.comp_id, MulEquiv.refl_apply]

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

/-- When the roots of `P` span, an equivalence intertwining endomorphisms `σ` and `τ` on root
indices intertwines their weight-space endomorphisms along `e.weightEquiv`. -/
theorem weightEquiv_comp_weightMap_of_indexEquiv
    (hspan : Submodule.span R (Set.range P.root) = ⊤) (e : P.Equiv Q)
    {σ : End P} {τ : End Q}
    (h : ∀ j, e.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (e.indexEquiv j)) :
    e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap :=
  (LinearMap.ext e.weightEquiv_apply : e.weightEquiv.toLinearMap = e.toHom.weightMap) ▸
    e.toHom.weightMap_comp_of_indexEquiv hspan h

/-- An equivalence intertwining the weight-space endomorphisms of `σ` and `τ` along `e.weightEquiv`
intertwines their index permutations. No spanning assumption is needed. -/
theorem indexEquiv_apply_of_weightEquiv_comp_weightMap (e : P.Equiv Q) {σ : End P} {τ : End Q}
    (hw : e.weightEquiv.toLinearMap ∘ₗ σ.weightMap = τ.weightMap ∘ₗ e.weightEquiv.toLinearMap)
    (j : ι) : e.indexEquiv (σ.indexEquiv j) = τ.indexEquiv (e.indexEquiv j) :=
  e.toHom.indexEquiv_apply_of_weightMap_comp
    ((LinearMap.ext e.weightEquiv_apply : e.weightEquiv.toLinearMap = e.toHom.weightMap) ▸ hw) j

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
    (σ ^ n).indexEquiv = σ.indexEquiv ^ n :=
  map_pow (Hom.indexHom P) σ n

/-- The weight map of a power of an endomorphism is the power of its weight map. -/
@[simp]
theorem _root_.RootPairing.Hom.weightMap_pow (σ : End P) (n : ℕ) :
    (σ ^ n).weightMap = σ.weightMap ^ n :=
  map_pow (Hom.weightHom P) σ n

/-- The coweight map of a power of an endomorphism is the power of its coweight map. -/
@[simp]
theorem _root_.RootPairing.Hom.coweightMap_pow (σ : End P) (n : ℕ) :
    (σ ^ n).coweightMap = σ.coweightMap ^ n := by
  simpa [Hom.coweightHom, MulOpposite.op_pow] using
    congrArg MulOpposite.unop (map_pow (Hom.coweightHom P) σ n)

/-- Taking the underlying endomorphism commutes with natural powers.

Not a `simp` lemma: it would rewrite the left-hand sides of `RootPairing.Equiv.weightMap_pow` and
`RootPairing.Equiv.coweightMap_pow`. -/
theorem toHom_pow (σ : Aut P) (n : ℕ) : (σ ^ n).toHom = σ.toHom ^ n :=
  map_pow ((Units.coeHom (End P)).comp (toEndUnit P).toMonoidHom) σ n

/-- The index permutation of a power of an automorphism is the power of its index permutation. -/
@[simp]
theorem indexEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).indexEquiv = σ.indexEquiv ^ n := by
  rw [← indexHom_apply, map_pow, indexHom_apply]

/-- The index permutation of an integer power of an automorphism is the integer power of its index
permutation. -/
@[simp]
theorem indexEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).indexEquiv = σ.indexEquiv ^ n := by
  rw [← indexHom_apply, map_zpow, indexHom_apply]

/-- The weight-space equivalence of a power of an automorphism is the power of its weight-space
equivalence. -/
@[simp]
theorem weightEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).weightEquiv = σ.weightEquiv ^ n := by
  rw [← weightHom_apply, map_pow, weightHom_apply]

/-- The weight-space equivalence of an integer power of an automorphism is the integer power of
its weight-space equivalence. -/
@[simp]
theorem weightEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).weightEquiv = σ.weightEquiv ^ n := by
  rw [← weightHom_apply, map_zpow, weightHom_apply]

/-- The coweight-space equivalence of a power of an automorphism is the power of its
coweight-space equivalence. -/
@[simp]
theorem coweightEquiv_pow (σ : Aut P) (n : ℕ) : (σ ^ n).coweightEquiv = σ.coweightEquiv ^ n := by
  rw [← coweightHom_op, map_pow, MulOpposite.unop_pow, coweightHom_op]

/-- The coweight-space equivalence of an integer power of an automorphism is the integer power of
its coweight-space equivalence. -/
@[simp]
theorem coweightEquiv_zpow (σ : Aut P) (n : ℤ) : (σ ^ n).coweightEquiv = σ.coweightEquiv ^ n := by
  rw [← coweightHom_op, map_zpow, MulOpposite.unop_zpow, coweightHom_op]

/-- The weight map of a product of automorphisms is the composite of their weight maps.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites its left-hand side. -/
theorem weightMap_mul (σ τ : Aut P) :
    (σ * τ).toHom.weightMap = σ.toHom.weightMap ∘ₗ τ.toHom.weightMap := by
  ext x
  simp only [mul_eq_comp, toHom_comp, Hom.comp_weightMap_apply, LinearMap.comp_apply]

/-- The weight map of a product of automorphisms applied to a weight vector is the iterated
application of their weight maps.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites its left-hand side. -/
theorem weightMap_mul_apply (σ τ : Aut P) (x : M) :
    (σ * τ).toHom.weightMap x = σ.toHom.weightMap (τ.toHom.weightMap x) := by
  rw [weightMap_mul, LinearMap.comp_apply]

/-- The weight map of a power of an automorphism is the power of its weight map. -/
@[simp]
theorem weightMap_pow (σ : Aut P) (n : ℕ) : (σ ^ n).toHom.weightMap = σ.toHom.weightMap ^ n := by
  rw [toHom_pow, Hom.weightMap_pow]

/-- The coweight map of a product of automorphisms is the composite of their coweight maps in the
opposite order.

Not a `simp` lemma: `RootPairing.Equiv.mul_eq_comp` rewrites its left-hand side. -/
theorem coweightMap_mul (σ τ : Aut P) :
    (σ * τ).toHom.coweightMap = τ.toHom.coweightMap ∘ₗ σ.toHom.coweightMap := by
  ext x
  simp only [mul_eq_comp, toHom_comp, Hom.comp_coweightMap_apply, LinearMap.comp_apply]

/-- The coweight map of a power of an automorphism is the power of its coweight map. -/
@[simp]
theorem coweightMap_pow (σ : Aut P) (n : ℕ) :
    (σ ^ n).toHom.coweightMap = σ.toHom.coweightMap ^ n := by
  rw [toHom_pow, Hom.coweightMap_pow]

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

/-- The canonical equivalence of root pairings from `P` to `P.mapDual e f`. -/
noncomputable def equivMapDual : P.Equiv (P.mapDual e f) :=
  P.equivMap e f (P.flip.toPerfPair.trans f.symm.dualMap)

@[simp]
theorem equivMapDual_weightMap : (P.equivMapDual e f).weightMap = f.toLinearMap :=
  P.equivMap_weightMap e f _

@[simp]
theorem equivMapDual_weightEquiv : (P.equivMapDual e f).weightEquiv = f :=
  P.equivMap_weightEquiv e f _

@[simp]
theorem equivMapDual_coweightMap : (P.equivMapDual e f).coweightMap =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm.toLinearMap :=
  P.equivMap_coweightMap e f _

@[simp]
theorem equivMapDual_coweightEquiv : (P.equivMapDual e f).coweightEquiv =
    (P.flip.toPerfPair.trans f.symm.dualMap).symm :=
  P.equivMap_coweightEquiv e f _

@[simp]
theorem equivMapDual_indexEquiv : (P.equivMapDual e f).indexEquiv = e :=
  P.equivMap_indexEquiv e f _

end MapDual

end RootPairing
