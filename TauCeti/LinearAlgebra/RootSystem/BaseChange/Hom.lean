/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# Extension of scalars of morphisms, equivalences and automorphisms of root pairings

Extension of scalars of root pairings (`RootPairing.baseChange`) is functorial: a morphism
`f : P ⟶ Q` over `R` extends to a morphism `P.baseChange S ⟶ Q.baseChange S`, whose weight and
coweight maps are the extensions of those of `f` and whose map on root indices is that of `f`. In
particular an action of a group on a root datum over `ℤ`, such as the Galois action on the root
datum of a reductive group, extends to an action on the rational root pairing.

The extension of an automorphism keeps its position relative to a base and to the Weyl group: it
is based exactly when the original automorphism is, and it carries the Weyl group into the Weyl
group.

An equivalence `P ≃ Q` also induces an equivalence of the dual pairings over `S`, which acts on the
coweight spaces covariantly.

## Main definitions

* `RootPairing.Hom.baseChange`, `RootPairing.Equiv.baseChange`: extension of scalars of a morphism
  and of an equivalence of root pairings.
* `RootPairing.Equiv.baseChangeHom`: the group homomorphism `P.Aut →* (P.baseChange S).Aut`.
* `RootPairing.Equiv.dualBaseChange`: the equivalence `P.flip.baseChange S ≃ Q.flip.baseChange S`
  induced by `e : P ≃ Q`.

## Main results

* `RootPairing.Equiv.root'_baseChange_coweightEquiv_symm_apply`: the values of the extended roots
  after the extension of the contragredient of an equivalence.
* `RootPairing.Equiv.baseChangeHom_smul_tmul`: the extension of `g` sends `a ⊗ x` to `a ⊗ g x`.
* `RootPairing.Equiv.baseChangeHom_injective`: an automorphism is determined by its extension.
* `RootPairing.Equiv.baseChangeHom_reflection` and
  `RootPairing.Equiv.baseChangeHom_mem_weylGroup`: extension carries reflections to reflections and
  the Weyl group into the Weyl group.
* `RootPairing.Equiv.dualBaseChange_id`, `RootPairing.Equiv.dualBaseChange_comp` and
  `RootPairing.Equiv.dualBaseChange_symm`: the equivalence of dual pairings is functorial.
* `RootPairing.Base.baseChangeHom_mem_basedAut_iff`: the extension of an automorphism preserves the
  extended base exactly when the automorphism preserves the base.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open Module TensorProduct

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}
  (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]

section Functoriality

variable [Free R N] [Module.Finite R N] [Free R N₂] [Module.Finite R N₂]

/-! ### Morphisms -/

/-- **Extension of scalars of a morphism of root pairings.** The weight and coweight maps are the
extensions of those of `f`, and the map on root indices is that of `f`. -/
noncomputable def Hom.baseChange (f : P.Hom Q) : (P.baseChange S).Hom (Q.baseChange S) where
  weightMap := f.weightMap.baseChange S
  coweightMap := f.coweightMap.baseChange S
  indexEquiv := f.indexEquiv
  weight_coweight_transpose := by
    ext y x
    simpa using congr(algebraMap R S ($f.weight_coweight_transpose y x))
  root_weightMap := by
    ext i
    simp [Hom.root_weightMap_apply]
  coroot_coweightMap := by
    ext i
    simp [Hom.coroot_coweightMap_apply]

/-- The weight map of `f.baseChange S` is the extension of the weight map of `f`. -/
@[simp]
theorem Hom.weightMap_baseChange (f : P.Hom Q) :
    (f.baseChange S).weightMap = f.weightMap.baseChange S :=
  (rfl)

/-- The coweight map of `f.baseChange S` is the extension of the coweight map of `f`. -/
@[simp]
theorem Hom.coweightMap_baseChange (f : P.Hom Q) :
    (f.baseChange S).coweightMap = f.coweightMap.baseChange S :=
  (rfl)

/-- Extension of scalars does not change the map on root indices. -/
@[simp]
theorem Hom.indexEquiv_baseChange (f : P.Hom Q) : (f.baseChange S).indexEquiv = f.indexEquiv :=
  (rfl)

/-- Extension of scalars sends the identity morphism to the identity morphism. -/
@[simp]
theorem Hom.baseChange_id : (Hom.id P).baseChange S = Hom.id (P.baseChange S) :=
  Hom.ext LinearMap.baseChange_id LinearMap.baseChange_id rfl

/-- Extension of scalars commutes with composition of morphisms. -/
@[simp]
theorem Hom.baseChange_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃]
    [Module R N₃] [Free R N₃] [Module.Finite R N₃] {T : RootPairing ι₃ R M₃ N₃}
    (g : Q.Hom T) (f : P.Hom Q) :
    (Hom.comp g f).baseChange S = Hom.comp (g.baseChange S) (f.baseChange S) :=
  Hom.ext (LinearMap.baseChange_comp _ _) (LinearMap.baseChange_comp _ _) rfl

/-! ### Equivalences -/

namespace Equiv

/-- **Extension of scalars of an equivalence of root pairings.** -/
noncomputable def baseChange (e : P.Equiv Q) : (P.baseChange S).Equiv (Q.baseChange S) :=
  { e.toHom.baseChange S with
    bijective_weightMap := (e.weightEquiv.baseChange R S M M₂).bijective
    bijective_coweightMap := (e.coweightEquiv.baseChange R S N₂ N).bijective }

/-- The underlying morphism of `e.baseChange S` is `e.toHom.baseChange S`. -/
@[simp]
theorem toHom_baseChange (e : P.Equiv Q) : (e.baseChange S).toHom = e.toHom.baseChange S :=
  (rfl)

/-- The weight equivalence of `e.baseChange S` is the extension of the weight equivalence of `e`. -/
theorem weightEquiv_baseChange (e : P.Equiv Q) (x : S ⊗[R] M) :
    (e.baseChange S).weightEquiv x = (e.weightEquiv : M →ₗ[R] M₂).baseChange S x := by
  rw [weightEquiv_apply, toHom_baseChange, Hom.weightMap_baseChange]
  exact congr(LinearMap.baseChange S $(LinearMap.ext fun y ↦ (e.weightEquiv_apply y).symm) x)

/-- The coweight equivalence of `e.baseChange S` is the extension of the coweight equivalence
of `e`. -/
theorem coweightEquiv_baseChange (e : P.Equiv Q) (y : S ⊗[R] N₂) :
    (e.baseChange S).coweightEquiv y = (e.coweightEquiv : N₂ →ₗ[R] N).baseChange S y := by
  rw [coweightEquiv_apply, toHom_baseChange, Hom.coweightMap_baseChange]
  exact congr(LinearMap.baseChange S $(LinearMap.ext fun z ↦ (e.coweightEquiv_apply z).symm) y)

/-- The extension of the contragredient action of an equivalence `e` on the coweights carries the
root functionals of the extensions as `e` carries the roots. -/
theorem root'_baseChange_coweightEquiv_symm_apply (e : P.Equiv Q) (i : ι₂) (y : S ⊗[R] N) :
    (Q.baseChange S).root' i ((e.coweightEquiv.symm : N →ₗ[R] N₂).baseChange S y) =
      (P.baseChange S).root' (e.indexEquiv.symm i) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    have h := e.root'_coweightEquiv (e.indexEquiv.symm i) y
    rw [_root_.Equiv.apply_symm_apply] at h
    simp [h]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add]

/-- Extension of scalars sends the identity equivalence to the identity equivalence. -/
@[simp]
theorem baseChange_id : (Equiv.id P).baseChange S = Equiv.id (P.baseChange S) :=
  Equiv.ext LinearMap.baseChange_id LinearMap.baseChange_id rfl

/-- Extension of scalars commutes with composition of equivalences. -/
@[simp]
theorem baseChange_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃]
    [Module R N₃] [Free R N₃] [Module.Finite R N₃] {T : RootPairing ι₃ R M₃ N₃}
    (g : Q.Equiv T) (f : P.Equiv Q) :
    (Equiv.comp g f).baseChange S = Equiv.comp (g.baseChange S) (f.baseChange S) :=
  Equiv.ext (LinearMap.baseChange_comp _ _) (LinearMap.baseChange_comp _ _) rfl

/-- Extension of scalars commutes with inversion of equivalences. -/
@[simp]
theorem baseChange_symm (e : P.Equiv Q) :
    (Equiv.symm P Q e).baseChange S =
      Equiv.symm (P.baseChange S) (Q.baseChange S) (e.baseChange S) := by
  have h : ((Equiv.symm P Q e).baseChange S).comp (e.baseChange S) = Equiv.id _ := by
    rw [← baseChange_comp, symm_comp_self, baseChange_id]
  rw [← id_comp (Q.baseChange S) (P.baseChange S) ((Equiv.symm P Q e).baseChange S),
    ← self_comp_symm (e.baseChange S), ← comp_assoc, h, comp_id]

/-! ### Automorphisms -/

variable (P)

/-- **Extension of scalars of automorphisms**, as a group homomorphism. It turns an action of a
group on `P` into an action on `P.baseChange S`. -/
noncomputable def baseChangeHom : P.Aut →* (P.baseChange S).Aut where
  toFun g := g.baseChange S
  map_one' := baseChange_id S
  map_mul' g h := baseChange_comp S g h

variable {P}

/-- `RootPairing.Equiv.baseChangeHom` evaluates to `RootPairing.Equiv.baseChange`. -/
theorem baseChangeHom_apply (g : P.Aut) : baseChangeHom P S g = g.baseChange S :=
  (rfl)

/-- Extension of scalars does not change the permutation of the root indices. -/
@[simp]
theorem indexEquiv_baseChangeHom (g : P.Aut) :
    (baseChangeHom P S g).indexEquiv = g.indexEquiv :=
  (rfl)

/-- The extension of `g` acts on weights by the extension of the action of `g`. -/
theorem baseChangeHom_smul (g : P.Aut) (x : S ⊗[R] M) :
    baseChangeHom P S g • x = (DistribSMul.toLinearMap R M g).baseChange S x :=
  (rfl)

/-- The extension of `g` sends the weight `a ⊗ x` to `a ⊗ g x`. -/
@[simp]
theorem baseChangeHom_smul_tmul (g : P.Aut) (a : S) (x : M) :
    baseChangeHom P S g • (a ⊗ₜ[R] x) = a ⊗ₜ[R] (g • x) := by
  rw [baseChangeHom_smul, LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply]

/-- An automorphism is determined by its extension of scalars. -/
theorem baseChangeHom_injective : Function.Injective (baseChangeHom P S) := by
  intro g h hgh
  refine weightHom_injective P (LinearEquiv.ext fun x ↦ P.tensorProduct_mk_injective S ?_)
  rw [weightHom_apply_eq_smul, weightHom_apply_eq_smul, TensorProduct.mk_apply,
    TensorProduct.mk_apply, ← baseChangeHom_smul_tmul, hgh, baseChangeHom_smul_tmul]

/-- The extension of the reflection in the root `i` is the reflection in the root `i` of the
extension. -/
@[simp]
theorem baseChangeHom_reflection (i : ι) :
    baseChangeHom P S (Equiv.reflection P i) = Equiv.reflection (P.baseChange S) i := by
  refine weightHom_injective _ (LinearEquiv.ext fun x ↦ ?_)
  rw [weightHom_apply_eq_smul, weightHom_apply_eq_smul]
  induction x with
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | tmul a x => simp only [baseChangeHom_smul_tmul, reflection_smul, baseChange_reflection_tmul]

/-- **Extension of scalars carries the Weyl group into the Weyl group.** -/
theorem baseChangeHom_mem_weylGroup {g : P.Aut} (hg : g ∈ P.weylGroup) :
    baseChangeHom P S g ∈ (P.baseChange S).weylGroup := by
  rw [weylGroup, ← range_domRestrict_weylGroup (P := P) (f := baseChangeHom P S)
    (baseChangeHom_reflection S)]
  exact ⟨⟨g, hg⟩, rfl⟩

/-- **Extension of scalars commutes with transport of automorphisms** along an equivalence. -/
theorem baseChangeHom_autCongr (e : P.Equiv Q) (g : P.Aut) :
    baseChangeHom Q S (e.autCongr g) = (e.baseChange S).autCongr (baseChangeHom P S g) := by
  rw [autCongr_apply, autCongr_apply, baseChangeHom_apply, baseChangeHom_apply, baseChange_comp,
    baseChange_comp, baseChange_symm]

end Equiv

/-- **The extension of an automorphism is based exactly when the automorphism is**, for the
extension of a base along a flat algebra. -/
theorem Base.baseChangeHom_mem_basedAut_iff [Flat R S] {b : P.Base} {g : P.Aut} :
    Equiv.baseChangeHom P S g ∈ (b.baseChange S).basedAut ↔ g ∈ b.basedAut := by
  simp only [Base.mem_basedAut_iff, Equiv.indexEquiv_baseChangeHom, Base.support_baseChange]

end Functoriality

/-! ### Equivalences of the dual pairings -/

namespace Equiv

variable [Free R M] [Module.Finite R M] [Free R M₂] [Module.Finite R M₂]

/-- **The equivalence of dual pairings over `S` induced by `e : P ≃ Q`**: the extension to `S` of
the inverse of `e.flip`. On coweights it is the extension of the inverse of the contravariant
coweight map of `e`. -/
noncomputable def dualBaseChange (e : P.Equiv Q) :
    (P.flip.baseChange S).Equiv (Q.flip.baseChange S) :=
  (Equiv.symm Q.flip P.flip e.flip).baseChange S

/-- `e.dualBaseChange S` is the extension to `S` of the inverse of `e.flip`. -/
theorem dualBaseChange_def (e : P.Equiv Q) :
    e.dualBaseChange S = (Equiv.symm Q.flip P.flip e.flip).baseChange S :=
  (rfl)

/-- The weight map of `e.dualBaseChange S`, which acts on the coweights of `P`, is the extension of
the inverse of the coweight equivalence of `e`. -/
@[simp]
theorem weightMap_dualBaseChange (e : P.Equiv Q) :
    (e.dualBaseChange S).toHom.weightMap =
      (e.coweightEquiv.symm : N →ₗ[R] N₂).baseChange S := by
  rw [dualBaseChange_def, toHom_baseChange, Hom.weightMap_baseChange, inv_weightMap,
    weightEquiv_flip]

/-- The coweight map of `e.dualBaseChange S`, which acts on the weights of `Q`, is the extension of
the inverse of the weight equivalence of `e`. -/
@[simp]
theorem coweightMap_dualBaseChange (e : P.Equiv Q) :
    (e.dualBaseChange S).toHom.coweightMap =
      (e.weightEquiv.symm : M₂ →ₗ[R] M).baseChange S := by
  rw [dualBaseChange_def, toHom_baseChange, Hom.coweightMap_baseChange, inv_coweightMap,
    coweightEquiv_flip]

/-- The equivalence of dual pairings over `S` permutes the root indices as `e` does. -/
@[simp]
theorem indexEquiv_dualBaseChange (e : P.Equiv Q) :
    (e.dualBaseChange S).indexEquiv = e.indexEquiv := by
  rw [dualBaseChange_def, toHom_baseChange, Hom.indexEquiv_baseChange, inv_indexEquiv, toHom_flip,
    Hom.flip_indexEquiv, _root_.Equiv.symm_symm]

/-- The action of `RootPairing.Equiv.dualBaseChange` on coweights. -/
theorem weightEquiv_dualBaseChange (e : P.Equiv Q) (x : S ⊗[R] N) :
    (e.dualBaseChange S).weightEquiv x =
      (e.coweightEquiv.symm : N →ₗ[R] N₂).baseChange S x := by
  rw [weightEquiv_apply, weightMap_dualBaseChange]

/-- The identity equivalence induces the identity on the dual pairing over `S`. -/
@[simp]
theorem dualBaseChange_id : (Equiv.id P).dualBaseChange S = Equiv.id (P.flip.baseChange S) := by
  rw [dualBaseChange_def, flip_id, ← id_comp _ _ (Equiv.symm _ _ _), symm_comp_self, baseChange_id]

/-- The equivalence of dual pairings induced by a composite is the composite of the induced
equivalences. -/
@[simp]
theorem dualBaseChange_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃]
    [Module R N₃] [Free R M₃] [Module.Finite R M₃] {T : RootPairing ι₃ R M₃ N₃}
    (f : Q.Equiv T) (e : P.Equiv Q) :
    (Equiv.comp f e).dualBaseChange S = Equiv.comp (f.dualBaseChange S) (e.dualBaseChange S) := by
  rw [dualBaseChange_def, flip_comp, symm_comp, baseChange_comp, dualBaseChange_def,
    dualBaseChange_def]

/-- The equivalence of dual pairings induced by the inverse of `e` is the inverse of the induced
equivalence. -/
@[simp]
theorem dualBaseChange_symm (e : P.Equiv Q) :
    (Equiv.symm P Q e).dualBaseChange S =
      Equiv.symm (P.flip.baseChange S) (Q.flip.baseChange S) (e.dualBaseChange S) := by
  rw [dualBaseChange_def, flip_symm, baseChange_symm, dualBaseChange_def]

/-- For an automorphism `w`, the induced equivalence of dual pairings is the extension of the dual
automorphism. -/
theorem dualBaseChange_aut (w : P.Aut) :
    dualBaseChange S w = baseChangeHom P.flip S (autFlip P w) := by
  rw [dualBaseChange_def, autFlip_apply, baseChangeHom_apply, flip_inv, inv_eq_symm]

/-- The value of the root `αᵢ` at the image of `y` under the action of `g` on `S ⊗ N` is the value
of `g⁻¹ αᵢ` at `y`. -/
theorem root'_baseChange_baseChangeHom_autFlip_smul [Free R N] [Module.Finite R N] (g : P.Aut)
    (i : ι) (y : S ⊗[R] N) :
    (P.baseChange S).root' i (baseChangeHom P.flip S (autFlip P g) • y) =
      (P.baseChange S).root' (g.indexEquiv.symm i) y := by
  rw [← dualBaseChange_aut, ← weightHom_apply_eq_smul, weightHom_apply, weightEquiv_dualBaseChange,
    root'_baseChange_coweightEquiv_symm_apply]

/-- **Automorphisms which correspond up to the Weyl group still do so on the dual pairings over
`S`**: if `g'` and the conjugate `e g e⁻¹` differ by the Weyl group of `Q`, then the extensions of
`autFlip Q g'` and `autFlip P g` correspond under `e.dualBaseChange S` up to the Weyl group. -/
theorem baseChangeHom_autFlip_mul_inv_mem_weylGroup (e : P.Equiv Q) {g : P.Aut} {g' : Q.Aut}
    (h : g' * (e.autCongr g)⁻¹ ∈ Q.weylGroup) :
    baseChangeHom Q.flip S (autFlip Q g') *
      ((e.dualBaseChange S).autCongr (baseChangeHom P.flip S (autFlip P g)))⁻¹ ∈
        (Q.flip.baseChange S).weylGroup := by
  rw [dualBaseChange_def, ← baseChangeHom_autCongr, ← map_inv, ← map_mul]
  exact baseChangeHom_mem_weylGroup S (autFlip_mul_inv_mem_weylGroup e h)

end Equiv

end RootPairing
