/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Flipping root pairings, their Cartan matrices and their morphisms

Mathlib's `RootPairing.flip` interchanges the roots and the coroots of a root pairing, and
`RootPairing.Base.flip` records that a base of `P` is a base of `P.flip` supported on the same
simple indices. Interchanging the two sides transposes every pairing `⟨αᵢ, αⱼ^∨⟩`
(`RootPairing.pairing_flip`); the first part of this file carries that transposition across the
integral structure and the Cartan matrix of a base.

The second part makes flipping act on morphisms. A morphism `f : P.Hom Q` consists of a map of
weight spaces and a contravariant, transposed map of coweight spaces, so exchanging the two maps
gives a morphism `f.flip : Q.flip.Hom P.flip` in the opposite direction; flipping is therefore a
contravariant involution, and on automorphisms it reverses products. Composing it with inversion
gives the group isomorphism `RootPairing.Equiv.autFlip P : P.Aut ≃* P.flip.Aut` between the
automorphism groups of a root datum and of its dual: it permutes the root indices as `f` does,
and acts on the coweight space by the inverse transpose `f.coweightEquiv.symm` of the action of
`f` on weights. This is how an action of a Galois group on a based root datum by
base-preserving automorphisms is transported to the dual based root datum, the input to the
construction of the Langlands dual group with its Galois action.

## Main definitions

* `RootPairing.Base.flipSupportEquiv`: the identification of the support of a base with the
  support of its flip, which the two Cartan matrices are indexed by.
* `RootPairing.Hom.flip` and `RootPairing.Equiv.flip`: the flip `Q.flip → P.flip` of a morphism,
  respectively an equivalence, `P → Q` of root pairings.
* `RootPairing.Equiv.autFlip`: the group isomorphism `P.Aut ≃* P.flip.Aut`, `f ↦ (f⁻¹).flip`.
* `RootPairing.weylGroupFlipEquiv`: its restriction `P.weylGroup ≃* P.flip.weylGroup` to the
  Weyl groups.

## Main results

* `RootPairing.flip_root'` and `RootPairing.flip_coroot'`: the root functionals of the coroot flip
  are the coroot functionals, and conversely.
* `RootPairing.pairingIn_flip`: flipping transposes the *chosen* preimage of a pairing in
  the coefficient ring `S`, not only the pairing itself.
* `RootPairing.Base.cartanMatrixIn_flip`: the Cartan matrix of the flipped base is the
  transpose of the Cartan matrix of the base, with entries in any `S` injecting into `R`;
  `RootPairing.Base.cartanMatrix_flip` is the case of integer entries.
* `RootPairing.Base.map_flip_eq_of_map_eq`: if an equivalence carries a base `b` to a base `c`, then
  its flip carries the flip of `c` to the flip of `b`.
* `RootPairing.Base.flip_map`: transporting a base along an equivalence commutes with flipping.
* `RootPairing.Base.map_flip_map_flip`: the flip of an equivalence `e` carries the dual of the base
  `b.map e` back to the dual of `b`.
* `RootPairing.Equiv.flip_mul`: flipping reverses products of automorphisms, and
  `RootPairing.Equiv.flip_mul_eq_flip_mul_flip_iff` shows that it preserves the product of two
  automorphisms only when they commute; so the inversion in `autFlip` cannot be omitted.
* `RootPairing.Equiv.indexEquiv_autFlip`, `RootPairing.Equiv.weightEquiv_autFlip` and
  `RootPairing.Equiv.coweightEquiv_autFlip`: `autFlip P f` has the index permutation of `f`, and
  its maps of weights and coweights are the inverses of the maps of coweights and weights of `f`.
* `RootPairing.Equiv.toLinearMap_weightEquiv_autFlip`: `f` and `autFlip P f` preserve the
  pairing of weights with coweights, and `RootPairing.toLinearMap_smul_weylGroupFlipEquiv_smul` is
  the case of the Weyl group.
* `RootPairing.Equiv.coweightEquiv_eq_iff`: the coweight map of an equivalence is determined by the
  pairing with weights, and `RootPairing.weylGroupFlipEquiv_smul_eq_iff` is the case of the Weyl
  group.
* `RootPairing.Equiv.fixedSubmodule_weightMap_autFlip`: `autFlip P f` fixes exactly the coweights
  fixed by the coweight-space map of `f`.
* `RootPairing.Equiv.coweightEquiv_symm_mem_fixedSubmodule_of_commute`: an automorphism commuting
  with `σ` preserves the coweights fixed by `σ`.
* `RootPairing.Equiv.autFlip_reflection` and `RootPairing.Equiv.autFlip_mem_weylGroup_iff`:
  `autFlip` sends reflections to reflections of the flipped pairing and identifies the Weyl groups
  of `P` and `P.flip`.
* `RootPairing.Equiv.autFlip_mem_stabilizer_iff`: `autFlip P f` stabilizes a set of root indices,
  such as the support of a base and hence of its flip, exactly when `f` does.
* `RootPairing.Equiv.autFlip_autCongr`: `autFlip` is natural for equivalences of root pairings.
* `RootPairing.Equiv.autFlip_toHom_comp_flip`: `autFlip` turns automorphisms intertwined by a
  morphism into automorphisms intertwined by its flip.
* `RootPairing.Equiv.autFlip_mul_inv_mem_weylGroup`: `autFlip` preserves correspondence of
  automorphisms up to the Weyl group.

## References

The classification side of this duality is `TauCeti.LinearAlgebra.RootSystem.Duality`. The dual
root datum and the inverse-transpose action of its automorphisms are as in
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.1;
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
-/
public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Flipping a root pairing transposes its integral pairing.** The pairing of the flipped pairing
is transposed by definition (`RootPairing.pairing_flip`); the content here is that the *chosen*
preimage in `S` is transposed too, which needs `algebraMap S R` to be injective. -/
@[simp] lemma pairingIn_flip
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    (P : RootPairing ι R M N) [P.IsValuedIn S] (i j : ι) :
    P.flip.pairingIn S i j = P.pairingIn S j i :=
  FaithfulSMul.algebraMap_injective S R <| by simp

variable (P : RootPairing ι R M N) in
/-- The root functionals of the coroot flip are the coroot functionals. -/
@[simp]
theorem flip_root' (i : ι) : P.flip.root' i = P.coroot' i := by
  ext x
  simp only [root', coroot', flip_toLinearMap, flip_root, LinearMap.flip_apply]

variable (P : RootPairing ι R M N) in
/-- The coroot functionals of the coroot flip are the root functionals. -/
@[simp]
theorem flip_coroot' (i : ι) : P.flip.coroot' i = P.root' i := by
  rw [← flip_root', flip_flip]

namespace Base

variable {P : RootPairing ι R M N} (b : P.Base)

/-- A base of `P` is a base of `P.flip` supported on the same simple indices
(`RootPairing.Base.flip`); this is the resulting identification of the two index types, which the
Cartan matrices of the base and of its flip are indexed by. -/
def flipSupportEquiv : b.flip.support ≃ b.support :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [flip_support]

/-- `RootPairing.Base.flipSupportEquiv` does not change the underlying root index. -/
@[simp] lemma coe_flipSupportEquiv_apply (i : b.flip.support) :
    (b.flipSupportEquiv i : ι) = i := (rfl)

/-- The inverse of `RootPairing.Base.flipSupportEquiv` does not change the underlying root
index. -/
@[simp] lemma coe_flipSupportEquiv_symm_apply (i : b.support) :
    (b.flipSupportEquiv.symm i : ι) = i := (rfl)

/-- **The Cartan matrix of the flipped base is the transpose of the Cartan matrix of the base**,
for Cartan matrices with entries in any coefficient ring `S` injecting into `R`. -/
@[simp] lemma cartanMatrixIn_flip
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R] [P.IsValuedIn S]
    (i j : b.flip.support) :
    b.flip.cartanMatrixIn S i j =
      b.cartanMatrixIn S (b.flipSupportEquiv j) (b.flipSupportEquiv i) := by
  simp [cartanMatrixIn_def]

/-- **The Cartan matrix of the flipped base is the transpose of the Cartan matrix of the base.**
This is `RootPairing.Base.cartanMatrixIn_flip` for integer entries. -/
lemma cartanMatrix_flip [CharZero R] [P.IsCrystallographic] (i j : b.flip.support) :
    b.flip.cartanMatrix i j = b.cartanMatrix (b.flipSupportEquiv j) (b.flipSupportEquiv i) :=
  b.cartanMatrixIn_flip ℤ i j

/-- Flipping a base twice returns the original base. -/
@[simp] lemma flip_flip : b.flip.flip = b := rfl

end Base

variable {ι₂ ι₃ M₂ N₂ M₃ N₃ : Type*}
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

namespace Hom

/-- **The flip of a morphism of root pairings.** A morphism `f : P.Hom Q` consists of a map of
weight spaces `M → M₂` and its transpose `N₂ → N` on coweight spaces; exchanging the two gives a
morphism `Q.flip.Hom P.flip` in the opposite direction, whose map of weight spaces is the map
`N₂ → N` of `f` and whose index bijection is the inverse of that of `f`. -/
protected def flip (f : P.Hom Q) : Q.flip.Hom P.flip where
  weightMap := f.coweightMap
  coweightMap := f.weightMap
  indexEquiv := f.indexEquiv.symm
  weight_coweight_transpose := by
    ext m n
    exact congr($f.weight_coweight_transpose n m).symm
  root_weightMap := f.coroot_coweightMap
  coroot_coweightMap := f.root_weightMap

/-- The weight-space map of the flip of `f` is the coweight-space map of `f`. -/
@[simp]
theorem flip_weightMap (f : P.Hom Q) : f.flip.weightMap = f.coweightMap :=
  (rfl)

/-- The coweight-space map of the flip of `f` is the weight-space map of `f`. -/
@[simp]
theorem flip_coweightMap (f : P.Hom Q) : f.flip.coweightMap = f.weightMap :=
  (rfl)

/-- The index bijection of the flip of `f` is the inverse of the index bijection of `f`. -/
@[simp]
theorem flip_indexEquiv (f : P.Hom Q) : f.flip.indexEquiv = f.indexEquiv.symm :=
  (rfl)

/-- Flipping a morphism of root pairings twice returns the original morphism. -/
@[simp]
theorem flip_flip (f : P.Hom Q) : f.flip.flip = f :=
  (rfl)

/-- Flipping morphisms of root pairings is injective. -/
theorem flip_injective : Function.Injective (Hom.flip : P.Hom Q → Q.flip.Hom P.flip) :=
  Function.LeftInverse.injective flip_flip

/-- The flip of the identity morphism is the identity morphism of the flipped root pairing. -/
@[simp]
theorem flip_id : (Hom.id P).flip = Hom.id P.flip :=
  (rfl)

/-- Flipping reverses the order of composition of morphisms of root pairings. -/
@[simp]
theorem flip_comp (g : Q.Hom S) (f : P.Hom Q) : (g.comp f).flip = f.flip.comp g.flip :=
  (rfl)

end Hom

namespace Equiv

/-- **The flip of an equivalence of root pairings**, the equivalence `Q.flip.Equiv P.flip`
underlying `RootPairing.Hom.flip`. -/
protected def flip (e : P.Equiv Q) : Q.flip.Equiv P.flip where
  toHom := e.toHom.flip
  bijective_weightMap := e.bijective_coweightMap
  bijective_coweightMap := e.bijective_weightMap

/-- The morphism underlying the flip of an equivalence is the flip of the underlying morphism. -/
@[simp]
theorem toHom_flip (e : P.Equiv Q) : e.flip.toHom = e.toHom.flip :=
  (rfl)

/-- Flipping an equivalence of root pairings twice returns the original equivalence. -/
@[simp]
theorem flip_flip (e : P.Equiv Q) : e.flip.flip = e :=
  (rfl)

/-- Flipping equivalences of root pairings is injective. -/
theorem flip_injective : Function.Injective (Equiv.flip : P.Equiv Q → Q.flip.Equiv P.flip) :=
  Function.LeftInverse.injective flip_flip

/-- The weight-space equivalence of the flip of `e` is the coweight-space equivalence of `e`. -/
@[simp]
theorem weightEquiv_flip (e : P.Equiv Q) : e.flip.weightEquiv = e.coweightEquiv :=
  (rfl)

/-- The coweight-space equivalence of the flip of `e` is the weight-space equivalence of `e`. -/
@[simp]
theorem coweightEquiv_flip (e : P.Equiv Q) : e.flip.coweightEquiv = e.weightEquiv :=
  (rfl)

/-- **The transport of the dual base along the flip of an equivalence.** The flip of `e : P ≃ Q`
goes from `Q.flip` to `P.flip`, and it carries the dual of the base `b.map e` of `Q` to the dual of
the base `b` of `P`. -/
@[simp]
theorem _root_.RootPairing.Base.map_flip_map_flip (b : P.Base) (e : P.Equiv Q) :
    (b.map e).flip.map e.flip = b.flip := by
  classical
  refine Base.ext (Finset.ext fun i ↦ ?_)
  simp [Base.support_map_eq]

/-- The flip of the identity equivalence is the identity equivalence of the flipped pairing. -/
@[simp]
theorem flip_id : (Equiv.id P).flip = Equiv.id P.flip :=
  (rfl)

/-- Flipping reverses the order of composition of equivalences of root pairings. -/
@[simp]
theorem flip_comp (g : Q.Equiv S) (f : P.Equiv Q) : (g.comp f).flip = f.flip.comp g.flip :=
  (rfl)

/-- Flipping commutes with inverting an equivalence of root pairings. -/
@[simp]
theorem flip_symm (e : P.Equiv Q) : (symm P Q e).flip = symm Q.flip P.flip e.flip :=
  (rfl)

/-- The inverse `P.flip ≃ Q.flip` of the flip of `e : P ≃ Q` acts on the coweight space by the
inverse of the contravariant coweight map of `e`. -/
theorem weightEquiv_symm_flip (e : P.Equiv Q) :
    (symm Q.flip P.flip e.flip).weightEquiv = e.coweightEquiv.symm := by
  rw [weightEquiv_symm, weightEquiv_flip]

/-- Flipping reverses products of automorphisms of a root pairing.

Not a `simp` lemma: `simp` rewrites the product to `RootPairing.Equiv.comp`
(`RootPairing.Equiv.mul_eq_comp`), and `RootPairing.Equiv.flip_comp` then applies. -/
theorem flip_mul (f g : P.Aut) : (f * g).flip = g.flip * f.flip :=
  (rfl)

/-- The flip of the identity automorphism is the identity automorphism. -/
@[simp]
theorem flip_one : (1 : P.Aut).flip = 1 :=
  (rfl)

/-- Flipping commutes with inverting an automorphism of a root pairing. -/
@[simp]
theorem flip_inv (f : P.Aut) : f⁻¹.flip = f.flip⁻¹ :=
  (rfl)

/-- Flipping preserves the product of two automorphisms of a root pairing exactly when they
commute. Since flipping reverses products (`RootPairing.Equiv.flip_mul`), it is not itself a group
homomorphism `P.Aut → P.flip.Aut` once `P.Aut` is nonabelian; `RootPairing.Equiv.autFlip`
composes it with inversion to obtain one. -/
theorem flip_mul_eq_flip_mul_flip_iff (f g : P.Aut) :
    (f * g).flip = f.flip * g.flip ↔ Commute f g := by
  rw [flip_mul, ← flip_mul, ← flip_mul, flip_injective.eq_iff, commute_iff_eq, eq_comm]

/-- **The automorphism groups of a root pairing and of its flip are isomorphic.** The
automorphism `f` corresponds to `(f⁻¹).flip`, which permutes the root indices as `f` does
(`RootPairing.Equiv.indexEquiv_autFlip`) and acts on the coweight space, the weight space of the
flipped pairing, by the inverse `f.coweightEquiv.symm` of the transpose of the action of `f` on
weights (`RootPairing.Equiv.weightEquiv_autFlip`). -/
noncomputable def autFlip (P : RootPairing ι R M N) : P.Aut ≃* P.flip.Aut where
  toFun f := f⁻¹.flip
  -- `P.flip.flip` is `P` by definition, so `g⁻¹.flip` is an automorphism of `P`.
  invFun g := (g⁻¹.flip : P.Aut)
  left_inv f := (flip_inv (f⁻¹.flip)).trans (inv_inv f)
  right_inv g := (flip_inv (g⁻¹.flip : P.Aut)).trans (inv_inv g)
  map_mul' f g := by rw [mul_inv_rev, flip_mul]

/-- `autFlip P f` is the flip of the inverse of `f`. -/
theorem autFlip_apply (f : P.Aut) : autFlip P f = f⁻¹.flip :=
  (rfl)

/-- The inverse of `autFlip P` sends an automorphism of `P.flip` to the flip of its inverse. -/
theorem autFlip_symm_apply (g : P.flip.Aut) : (autFlip P).symm g = (g⁻¹.flip : P.Aut) :=
  (rfl)

/-- `autFlip P f` permutes the root indices as `f` does. -/
@[simp]
theorem indexEquiv_autFlip (f : P.Aut) : (autFlip P f).indexEquiv = f.indexEquiv :=
  (rfl)

/-- `autFlip P f` acts on the coweight space by the inverse of the coweight-space map of `f`, the
transpose of its action on weights. Since an automorphism is determined by its weight-space map
(`RootPairing.Equiv.weightHom_injective`), this characterizes `autFlip`. -/
@[simp]
theorem weightEquiv_autFlip (f : P.Aut) : (autFlip P f).weightEquiv = f.coweightEquiv.symm :=
  -- Both sides apply the coweight-space map of `f⁻¹`, which is `f.coweightEquiv.symm` by the
  -- definition of `RootPairing.Equiv.symm`.
  LinearEquiv.ext fun _ ↦ rfl

/-- The coweight-space map of `autFlip P f`, a map of the weight space of `P`, is the inverse of
the weight-space map of `f`. -/
@[simp]
theorem coweightEquiv_autFlip (f : P.Aut) : (autFlip P f).coweightEquiv = f.weightEquiv.symm :=
  -- As for `RootPairing.Equiv.weightEquiv_autFlip`, with the weight-space map of `f⁻¹`.
  LinearEquiv.ext fun _ ↦ rfl

/-- `autFlip P f` acts on root indices as `f` does. -/
@[simp]
theorem autFlip_smul_index (f : P.Aut) (i : ι) : autFlip P f • i = f • i :=
  (rfl)

/-- `autFlip P f` acts on the coweight space `N` (the weight space of `P.flip`) by
`f.coweightEquiv.symm`. -/
@[simp]
theorem autFlip_smul_coweight (f : P.Aut) (y : N) :
    autFlip P f • y = f.coweightEquiv.symm y :=
  -- `P.flip.Aut` acts on the weight space `N` of `P.flip` via `weightHom P.flip`, so
  -- `autFlip P f • y` unfolds definitionally to `(autFlip P f).weightEquiv y`.
  congrArg (fun e : N ≃ₗ[R] N ↦ e y) (weightEquiv_autFlip f)

open Pointwise in
/-- `autFlip P f` acts on sets of root indices as `f` does. -/
@[simp]
theorem autFlip_smul_set (f : P.Aut) (s : Set ι) : autFlip P f • s = f • s := by
  simp only [← Set.image_smul, autFlip_smul_index]

open Pointwise in
/-- `autFlip P f` stabilizes a set of root indices exactly when `f` does. Applied to the support of
a base `b`, which is also the support of `b.flip` (`RootPairing.Base.flip_support`), this says that
`autFlip` carries the automorphisms preserving `b` onto those preserving the flipped base. -/
theorem autFlip_mem_stabilizer_iff {f : P.Aut} {s : Set ι} :
    autFlip P f ∈ MulAction.stabilizer P.flip.Aut s ↔ f ∈ MulAction.stabilizer P.Aut s := by
  simp only [MulAction.mem_stabilizer_iff, autFlip_smul_set]

/-- The coweight map of an equivalence is determined by the pairing with weights: it carries `z` to
`y` exactly when `⟨e x, z⟩ = ⟨x, y⟩` for all weights `x`. -/
theorem coweightEquiv_eq_iff {e : P.Equiv Q} {z : N₂} {y : N} :
    e.coweightEquiv z = y ↔ ∀ x, Q.toLinearMap (e.weightEquiv x) z = P.toLinearMap x y := by
  rw [← P.flip.toPerfPair.injective.eq_iff, LinearMap.ext_iff]
  simp only [LinearMap.toLinearMap_toPerfPair, flip_toLinearMap, LinearMap.flip_apply,
    toLinearMap_weightEquiv]

/-- An automorphism `f` acting on weights and `autFlip P f` acting on coweights preserve the
pairing: `⟨f x, (autFlip P f) y⟩ = ⟨x, y⟩`, so `autFlip P f` is the contragredient of `f`. -/
theorem toLinearMap_weightEquiv_autFlip (f : P.Aut) (x : M) (y : N) :
    P.toLinearMap (f.weightEquiv x) ((autFlip P f).weightEquiv y) = P.toLinearMap x y := by
  rw [toLinearMap_weightEquiv, weightEquiv_autFlip, LinearEquiv.apply_symm_apply]

/-- `autFlip P f` fixes exactly the coweights fixed by the coweight-space map of `f`, since it acts
on coweights by the inverse of that map (`RootPairing.Equiv.weightEquiv_autFlip`). -/
@[simp]
theorem fixedSubmodule_weightMap_autFlip (f : P.Aut) :
    LinearMap.fixedSubmodule (autFlip P f).weightMap = LinearMap.fixedSubmodule f.coweightMap := by
  ext y
  rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_fixedSubmodule_iff, ← weightEquiv_apply,
    weightEquiv_autFlip, LinearEquiv.symm_apply_eq, coweightEquiv_apply, eq_comm]

/-- **An automorphism `g` commuting with `σ` preserves the coweights fixed by `σ`.** It acts on
coweights by the inverse of `g.coweightEquiv`. -/
theorem coweightEquiv_symm_mem_fixedSubmodule_of_commute {g σ : P.Aut} (hg : Commute g σ) {y : N}
    (hy : y ∈ LinearMap.fixedSubmodule σ.coweightMap) :
    g.coweightEquiv.symm y ∈ LinearMap.fixedSubmodule σ.coweightMap := by
  have h := weightEquiv_comp_weightMap_of_commute (hg.map (autFlip P))
  rw [← fixedSubmodule_weightMap_autFlip, LinearMap.mem_fixedSubmodule_iff] at hy ⊢
  rw [← weightEquiv_autFlip]
  simpa [hy] using (LinearMap.congr_fun h y).symm

/-- `autFlip` sends the reflection in the root `αᵢ` to the reflection of the flipped pairing in
its root `αᵢ^∨`. -/
@[simp]
theorem autFlip_reflection (i : ι) :
    autFlip P (Equiv.reflection P i) = Equiv.reflection P.flip i := by
  apply weightHom_injective
  ext x
  simp [LinearEquiv.symm_apply_eq, ← coreflection_eq_flip_reflection]

/-- `autFlip` carries the Weyl group of `P` into the Weyl group of `P.flip`. -/
theorem autFlip_mem_weylGroup {f : P.Aut} (hf : f ∈ P.weylGroup) :
    autFlip P f ∈ P.flip.weylGroup := by
  rw [weylGroup, ← range_domRestrict_weylGroup (P := P) (f := (autFlip P).toMonoidHom)
    (autFlip_reflection (P := P))]
  exact ⟨⟨f, hf⟩, rfl⟩

/-- `autFlip P f` lies in the Weyl group of `P.flip` if and only if `f` lies in the Weyl group of
`P`. -/
@[simp]
theorem autFlip_mem_weylGroup_iff {f : P.Aut} :
    autFlip P f ∈ P.flip.weylGroup ↔ f ∈ P.weylGroup := by
  refine ⟨fun hf ↦ ?_, autFlip_mem_weylGroup⟩
  have h : (autFlip P).symm (autFlip P f) ∈ P.weylGroup :=
    autFlip_mem_weylGroup (P := P.flip) hf
  simpa only [MulEquiv.symm_apply_apply] using h

/-- **`RootPairing.Equiv.autFlip` is natural in the root pairing**: for an equivalence `e : P ≃ Q`,
it carries conjugation by `e` to conjugation by the inverse `P.flip ≃ Q.flip` of `e.flip`. -/
theorem autFlip_autCongr (e : P.Equiv Q) (f : P.Aut) :
    autFlip Q (e.autCongr f) = (Equiv.symm Q.flip P.flip e.flip).autCongr (autFlip P f) := by
  rw [autFlip_apply, autFlip_apply, ← map_inv, autCongr_apply, autCongr_apply, flip_comp,
    flip_comp, flip_symm, comp_assoc, symm_symm]

/-- **`RootPairing.Equiv.autFlip` is natural in morphisms**: if a morphism `f : P → Q` intertwines
the automorphisms `e` and `e'`, then `f.flip : Q.flip → P.flip` intertwines their duals. -/
theorem autFlip_toHom_comp_flip {e : P.Aut} {e' : Q.Aut} {f : P.Hom Q}
    (h : e'.toHom.comp f = f.comp e.toHom) :
    (autFlip P e).toHom.comp f.flip = f.flip.comp (autFlip Q e').toHom := by
  rw [autFlip_apply, autFlip_apply, toHom_flip, toHom_flip, ← Hom.flip_comp, ← Hom.flip_comp,
    inv_eq_symm, inv_eq_symm, comp_symm_toHom_of_toHom_comp h]

/-- **Dualizing preserves correspondence up to the Weyl group**: if `g'` and the conjugate `e g e⁻¹`
differ by the Weyl group of `Q`, then their duals `autFlip Q g'` and `autFlip P g` correspond under
the inverse of `e.flip` up to the Weyl group. -/
theorem autFlip_mul_inv_mem_weylGroup (e : P.Equiv Q) {g : P.Aut} {g' : Q.Aut}
    (h : g' * (e.autCongr g)⁻¹ ∈ Q.weylGroup) :
    autFlip Q g' * ((Equiv.symm Q.flip P.flip e.flip).autCongr (autFlip P g))⁻¹ ∈
      Q.flip.weylGroup := by
  rw [← autFlip_autCongr, ← map_inv, ← map_mul]
  exact autFlip_mem_weylGroup h

end Equiv

/-- **Flipping an equivalence of based root pairings**: if `e : P ≃ Q` carries the base `b` to the
base `c`, then `e.flip : Q.flip ≃ P.flip` carries the flip of `c` to the flip of `b`. -/
theorem Base.map_flip_eq_of_map_eq {b : P.Base} {c : Q.Base} {e : P.Equiv Q} (h : b.map e = c) :
    c.flip.map e.flip = b.flip := by
  classical
  subst h
  ext i
  simp

/-- **Transporting a base commutes with passing to the dual base**: the dual of the base `b.map e`
is the transport of the dual base `b.flip` along the inverse of the flip of `e`. -/
theorem Base.flip_map (b : P.Base) (e : P.Equiv Q) :
    (b.map e).flip = b.flip.map (Equiv.symm Q.flip P.flip e.flip) := by
  classical
  ext i
  simp

/-- **The Weyl groups of a root pairing and of its flip are isomorphic**, by the restriction of
`RootPairing.Equiv.autFlip`. An element `w` of the Weyl group of `P` corresponds to the element of
the Weyl group of `P.flip` acting on the coweight space `N`, the weight space of `P.flip`, by the
inverse `(w : P.Aut).coweightEquiv.symm` of the coweight action of `w`
(`RootPairing.weylGroupFlipEquiv_smul`). -/
noncomputable def weylGroupFlipEquiv (P : RootPairing ι R M N) :
    P.weylGroup ≃* P.flip.weylGroup :=
  ((Equiv.autFlip P).subgroupMap P.weylGroup).trans <| MulEquiv.subgroupCongr <| by
    ext g
    refine ⟨?_, fun hg ↦ ⟨(Equiv.autFlip P).symm g, ?_, MulEquiv.apply_symm_apply _ g⟩⟩
    · rintro ⟨f, hf, rfl⟩
      exact Equiv.autFlip_mem_weylGroup hf
    · rwa [SetLike.mem_coe, ← Equiv.autFlip_mem_weylGroup_iff, MulEquiv.apply_symm_apply]

/-- The isomorphism of Weyl groups is `RootPairing.Equiv.autFlip` on the underlying
automorphisms. -/
@[simp]
theorem coe_weylGroupFlipEquiv_apply (P : RootPairing ι R M N) (w : P.weylGroup) :
    (weylGroupFlipEquiv P w : P.flip.Aut) = Equiv.autFlip P w :=
  (rfl)

/-- The inverse isomorphism of Weyl groups is the inverse of `RootPairing.Equiv.autFlip` on the
underlying automorphisms. -/
@[simp]
theorem coe_weylGroupFlipEquiv_symm_apply (P : RootPairing ι R M N) (g : P.flip.weylGroup) :
    ((weylGroupFlipEquiv P).symm g : P.Aut) = (Equiv.autFlip P).symm g :=
  (rfl)

/-- The element of the Weyl group of `P.flip` corresponding to `w` acts on the coweight space `N`
by the inverse of the coweight action of `w`. -/
@[simp]
theorem weylGroupFlipEquiv_smul (P : RootPairing ι R M N) (w : P.weylGroup) (y : N) :
    weylGroupFlipEquiv P w • y = (w : P.Aut).coweightEquiv.symm y :=
  Equiv.autFlip_smul_coweight (w : P.Aut) y

/-- **The pairing of weights and coweights is Weyl-invariant**, for the two actions identified by
`RootPairing.weylGroupFlipEquiv`. -/
theorem toLinearMap_smul_weylGroupFlipEquiv_smul (P : RootPairing ι R M N) (w : P.weylGroup) (x : M)
    (y : N) : P.toLinearMap (w • x) (weylGroupFlipEquiv P w • y) = P.toLinearMap x y := by
  -- `P.Aut` acts on the weight space via `weightHom P`, so this holds by definition of the action.
  have hx : w • x = (w : P.Aut).weightEquiv x := rfl
  rw [hx, weylGroupFlipEquiv_smul, ← Equiv.weightEquiv_autFlip,
    Equiv.toLinearMap_weightEquiv_autFlip]

/-- The action of `w` on coweights is determined by the pairing with weights: `w` carries `y` to `z`
exactly when `⟨w x, z⟩ = ⟨x, y⟩` for all weights `x`. -/
theorem weylGroupFlipEquiv_smul_eq_iff {P : RootPairing ι R M N} {w : P.weylGroup} {y z : N} :
    weylGroupFlipEquiv P w • y = z ↔ ∀ x, P.toLinearMap (w • x) z = P.toLinearMap x y := by
  rw [weylGroupFlipEquiv_smul, LinearEquiv.symm_apply_eq, eq_comm, Equiv.coweightEquiv_eq_iff]
  -- `P.Aut` acts on the weight space via `weightHom P`, so this holds by definition of the action.
  rfl

end RootPairing
