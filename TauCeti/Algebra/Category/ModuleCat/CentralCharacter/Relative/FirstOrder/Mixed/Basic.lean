/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Basic
public import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Mixed.Basic

/-!
# The mixed second-order transport between strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra with two scalars `e` and `f` of square zero, for example
`S = k[ε, η]/(ε², η²)`, and let `D` and `E` be continuous derivations of `Λ`. Transporting the
strict character fiber `C(χ)` along `D` with parameter `e`, along `E` with parameter `f`, and then
back along `D` and back along `E` gives the mixed transport

`C(χ) ⥤ C(χ + e f (χ ∘ ⁅D, E⁆))`.

The first-order terms cancel in the character, and the positive bracket `⁅D, E⁆` remains. The mixed
compositor identifies the four successive restrictions of scalars with one, along `1 + e f ⁅D, E⁆`,
by the identity of the underlying modules.

Changing the representatives to `D + ad b` and `E + ad c` changes the bracket by the inner
derivation at `D c - E b + ⁅b, c⁆`, and multiplication by `1 + e f ⊗ (D c - E b + ⁅b, c⁆)` compares
the mixed transports. So the mixed transport depends only on the outer classes of `D` and `E`, up to
isomorphisms indexed by `b` and `c` which satisfy the identity and composition laws.

Often the bracket is known only up to an inner derivation, `⁅D, E⁆ = F + ad w`. Then `C(χ)` is
carried to the same fiber by first-order transport along `F`, with parameter `e f`, and
multiplication by `1 + e f ⊗ w` is an isomorphism from it to the mixed transport. The witness `w` is
determined by `D`, `E` and `F` up to the center, and the isomorphism depends on it.

These are the comparisons of `TauCeti.derivationLieAlgebra.mixedRestrictionIso`,
`TauCeti.derivationLieAlgebra.mixedRestrictionInnerIso` and
`TauCeti.derivationLieAlgebra.mixedRestrictionIsoOfLieEq` for the scalar extensions of `D` and `E`,
restricted to the character fibers.

## Main definitions

* `TauCeti.derivationLieAlgebra.mixedTransport`: the composite of the four transports, which is an
  equivalence of categories, additive and linear over `S`.
* `TauCeti.derivationLieAlgebra.mixedTransportIso`: the mixed compositor.
* `TauCeti.derivationLieAlgebra.mixedTransportInnerIso`: the comparison for changes of `D` and `E`
  by inner derivations.
* `TauCeti.derivationLieAlgebra.mixedTransportIsoOfLieEq`: the comparison with transport along `F`,
  if `⁅D, E⁆ = F + ad w`.

## Main results

* `TauCeti.derivationLieAlgebra.mixedTransport_eq`: the mixed transport as the composite of the
  transports through given intermediate characters, and
  `TauCeti.derivationLieAlgebra.mixedTransportCompIso` the corresponding isomorphism.
* `TauCeti.derivationLieAlgebra.mixedTransportIso_trans_mixedTransportInnerIso`: the compositor
  carries the comparison of mixed transports to that of transports along the brackets.
* `TauCeti.derivationLieAlgebra.mixedTransportInnerIso_zero`,
  `TauCeti.derivationLieAlgebra.mixedTransportInnerIso_trans` and
  `TauCeti.derivationLieAlgebra.mixedTransportInnerIso_symm`: the identity and composition laws.
* `TauCeti.derivationLieAlgebra.mixedTransportIsoOfLieEq_eq_trans`: the comparison for
  `⁅D, E⁆ = F + ad w` is the change from `F` to `⁅D, E⁆`, followed by the mixed compositor.
* `TauCeti.derivationLieAlgebra.mixedTransportIsoOfLieEq_add_center_eq_iff`: adding `z ∈ Z` to `w`
  does not change this comparison exactly when `e f χ(z)` acts as zero on `C(χ)`.
* `TauCeti.derivationLieAlgebra.mixedTransportIsoOfLieEq_trans_mixedTransportInnerIso`: changing `D`
  and `E` by inner derivations changes the witness `w`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base.
-/

public section

open CategoryTheory
open scoped TensorProduct ModuleCat.Algebra

universe w

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {Λ : Type*} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {S : Type*} [CommRing S] [Algebra k S] {e f : S} (he : e * e = 0) (hf : f * f = 0)
  {D E D' E' D'' E'' : derivationLieAlgebra k Λ}

/-- **The mixed second-order transport.** Transport strict character fibers along `D` with
parameter `e`, then along `E` with parameter `f`, and then back along `D` and back along `E`. The
fiber of `χ` goes to the fiber of `χ' = χ + e f (χ ∘ ⁅D, E⁆)`. -/
-- The body is exposed because the lemmas on the natural transformations between mixed transports
-- are only type-correct once the functors unfold to restrictions of scalars.
@[expose] noncomputable def mixedTransport (hD : Continuous (D : Module.End k Λ))
    (hE : Continuous (E : Module.End k Λ)) {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
    (h : (restrictCenter k Λ ⁅D, E⁆).firstOrderCharacter (e * f)
      (by rw [mul_mul_mul_comm, he, zero_mul]) χ = χ') :
    (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory ⥤
      (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory :=
  (firstOrderTransport e he hD rfl).functor ⋙ (firstOrderTransport f hf hE rfl).functor ⋙
    (firstOrderTransport e he hD
      (Derivation.firstOrderCharacter_firstOrderCharacter_neg ..)).inverse ⋙
    (firstOrderTransport f hf hE (by
      rw [← h, LieHom.map_lie, ← Derivation.firstOrderCharacter_commutator _ _ e he χ hf,
        Derivation.firstOrderCharacter_firstOrderCharacter_neg])).inverse

variable {hD : Continuous (D : Module.End k Λ)} {hE : Continuous (E : Module.End k Λ)}
  {hD' : Continuous (D' : Module.End k Λ)} {hE' : Continuous (E' : Module.End k Λ)}
  {hD'' : Continuous (D'' : Module.End k Λ)} {hE'' : Continuous (E'' : Module.End k Λ)}
  {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
  {h : (restrictCenter k Λ ⁅D, E⁆).firstOrderCharacter (e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) χ = χ'}

/-- **The mixed transport through given intermediate characters.** If `χ₁`, `χ₂` and `χ₃` are the
characters after the first three steps, the mixed transport is the composite of the transports
between the fibers of these characters. -/
theorem mixedTransport_eq {χ₁ χ₂ χ₃ : Subalgebra.center k Λ →ₐ[k] S}
    (h₁ : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ₁)
    (h₂ : (restrictCenter k Λ E).firstOrderCharacter f hf χ₁ = χ₂)
    (h₃ : (restrictCenter k Λ D).firstOrderCharacter e he χ₃ = χ₂)
    (h₄ : (restrictCenter k Λ E).firstOrderCharacter f hf χ' = χ₃) :
    mixedTransport.{w} he hf hD hE h =
      (firstOrderTransport e he hD h₁).functor ⋙ (firstOrderTransport f hf hE h₂).functor ⋙
        (firstOrderTransport e he hD h₃).inverse ⋙ (firstOrderTransport f hf hE h₄).inverse := by
  obtain rfl : χ₃ = (-restrictCenter k Λ D).firstOrderCharacter e he χ₂ :=
    h₃ ▸ (Derivation.firstOrderCharacter_neg_firstOrderCharacter ..).symm
  subst h₁ h₂
  rfl

section CompIso

variable {χ₁ χ₂ χ₃ : Subalgebra.center k Λ →ₐ[k] S}
  (h₁ : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ₁)
  (h₂ : (restrictCenter k Λ E).firstOrderCharacter f hf χ₁ = χ₂)
  (h₃ : (restrictCenter k Λ D).firstOrderCharacter e he χ₃ = χ₂)
  (h₄ : (restrictCenter k Λ E).firstOrderCharacter f hf χ' = χ₃)

/-- The composite of the four transports through given intermediate characters is isomorphic to the
mixed transport, by the identity on elements. This is the equality
`TauCeti.derivationLieAlgebra.mixedTransport_eq`, as an isomorphism. -/
noncomputable def mixedTransportCompIso :
    (firstOrderTransport.{w} e he hD h₁).functor ⋙ (firstOrderTransport f hf hE h₂).functor ⋙
        (firstOrderTransport e he hD h₃).inverse ⋙ (firstOrderTransport f hf hE h₄).inverse ≅
      mixedTransport.{w} he hf hD hE h :=
  eqToIso (mixedTransport_eq he hf h₁ h₂ h₃ h₄).symm

/-- The isomorphism `mixedTransportCompIso` is the identity on elements. -/
theorem mixedTransportCompIso_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportCompIso he hf (hD := hD) (hE := hE) (h := h) h₁ h₂ h₃ h₄).hom.app M).hom.hom m =
      m := by
  obtain rfl : χ₃ = (-restrictCenter k Λ D).firstOrderCharacter e he χ₂ :=
    h₃ ▸ (Derivation.firstOrderCharacter_neg_firstOrderCharacter ..).symm
  subst h₁ h₂
  -- Now the isomorphism is `eqToIso` of an equality whose two sides agree by definition, so it is
  -- the identity.
  rfl

/-- The inverse of `mixedTransportCompIso` is the identity on elements. -/
theorem mixedTransportCompIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportCompIso he hf (hD := hD) (hE := hE) (h := h) h₁ h₂ h₃ h₄).inv.app M).hom.hom m =
      m := by
  let i := mixedTransportCompIso.{w} he hf (hD := hD) (hE := hE) (h := h) h₁ h₂ h₃ h₄
  -- By definition the transports of `M` have the elements of `M`, the identity morphism is the
  -- identity on them, and a composite of morphisms is evaluated one factor after the other. So the
  -- equation `i.hom ≫ i.inv = 𝟙` at `m` is used as a term: `rw` does not identify the underlying
  -- types of `M` and of its transports, which `ModuleCat.fullSubcategory_comp_hom_hom_apply` needs.
  exact (congrArg (i.inv.app M).hom.hom
    (mixedTransportCompIso_hom_app_hom_hom_apply he hf h₁ h₂ h₃ h₄ M m)).symm.trans
      (congrArg (fun φ ↦ φ.hom.hom m) (i.hom_inv_id_app M))

end CompIso

/-- The module underlying the mixed transport of `M` is the mixed restriction of `M`. -/
@[simp]
theorem mixedTransport_obj_obj
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((mixedTransport he hf hD hE h).obj M).obj =
      (mixedRestriction he hf (baseChange S D) (baseChange S E)).obj M.obj :=
  rfl

/-- Mixed transport does not change the maps underlying morphisms. -/
@[simp]
theorem mixedTransport_map_hom
    {M N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (φ : M ⟶ N) :
    ((mixedTransport he hf hD hE h).map φ).hom =
      (mixedRestriction he hf (baseChange S D) (baseChange S E)).map φ.hom :=
  rfl

/-- An element of `M`, viewed in the mixed transport of `M`. Restriction of scalars does not change
the underlying abelian group, so this is the identity; it records the type, so that statements about
elements of mixed transports are checked without unfolding the transport. -/
-- The body is exposed for the same reason as that of `mixedTransport`.
@[expose] def mixedTransportElem
    {M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory} (x : M.obj) :
    ((mixedTransport.{w} he hf hD hE h).obj M).obj :=
  x

/-- The mixed transport is additive. -/
instance additive_mixedTransport : (mixedTransport.{w} he hf hD hE h).Additive :=
  inferInstanceAs (_ ⋙ _ ⋙ _ ⋙ _ : _ ⥤ _).Additive

/-- The mixed transport is linear over the coefficients. -/
instance linear_mixedTransport : (mixedTransport.{w} he hf hD hE h).Linear S :=
  inferInstanceAs ((_ ⋙ _ ⋙ _ ⋙ _ : _ ⥤ _).Linear S)

/-- The mixed transport is an equivalence of strict character fibers. -/
instance isEquivalence_mixedTransport : (mixedTransport.{w} he hf hD hE h).IsEquivalence :=
  inferInstanceAs (_ ⋙ _ ⋙ _ ⋙ _ : _ ⥤ _).IsEquivalence

-- The lemmas below on components are not simp lemmas: `simp` first rewrites the objects in the
-- types of their left-hand sides, by the lemmas on the objects of the functors.

/-- **The mixed compositor**: the mixed transport of `D` and `E` is the first-order transport along
the bracket `⁅D, E⁆` with parameter `e f`, by the identity of the underlying modules. -/
noncomputable def mixedTransportIso
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    (firstOrderTransport.{w} (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) hDE h).functor ≅
      mixedTransport he hf hD hE h :=
  ((relativeDiscreteCentralCharacterModules χ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (ModuleCat.restrictScalarsCongr (by rw [baseChange_lie]) ≪≫
        mixedRestrictionIso he hf (baseChange S D) (baseChange S E)))

/-- The map underlying the mixed compositor is that of mixed restrictions, after the identification
of the scalar extension of `⁅D, E⁆` with the bracket of the scalar extensions. -/
theorem mixedTransportIso_hom_app_hom
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ))
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((mixedTransportIso he hf (hD := hD) (hE := hE) (h := h) hDE).hom.app M).hom =
      (ModuleCat.restrictScalarsCongr (by rw [baseChange_lie])).hom.app M.obj ≫
        (mixedRestrictionIso he hf (baseChange S D) (baseChange S E)).hom.app M.obj :=
  (rfl)

/-- The map underlying the inverse mixed compositor is that of mixed restrictions, followed by the
identification of the bracket of the scalar extensions with the scalar extension of `⁅D, E⁆`. -/
theorem mixedTransportIso_inv_app_hom
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ))
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((mixedTransportIso he hf (hD := hD) (hE := hE) (h := h) hDE).inv.app M).hom =
      (mixedRestrictionIso he hf (baseChange S D) (baseChange S E)).inv.app M.obj ≫
        (ModuleCat.restrictScalarsCongr (by rw [baseChange_lie])).inv.app M.obj :=
  (rfl)

/-- The mixed compositor is the identity on elements. -/
theorem mixedTransportIso_hom_app_hom_hom_apply
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ))
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportIso he hf (hD := hD) (hE := hE) (h := h) hDE).hom.app M).hom.hom m = m := by
  have h₁ := mixedRestrictionIso_hom_app_apply he hf (baseChange S D) (baseChange S E) M.obj m
  rw [mixedTransportIso_hom_app_hom]
  -- The first factor `ModuleCat.restrictScalarsCongr` is the identity on elements, by
  -- `ModuleCat.restrictScalarsCongr_hom_app`, and the module underlying the transport of `M` is the
  -- restriction of scalars of `M.obj`, so `h₁` is the goal up to unfolding.
  exact h₁

/-- The inverse mixed compositor is the identity on elements. -/
theorem mixedTransportIso_inv_app_hom_hom_apply
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ))
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportIso he hf (hD := hD) (hE := hE) (h := h) hDE).inv.app M).hom.hom m = m := by
  have h₁ := mixedRestrictionIso_inv_app_apply he hf (baseChange S D) (baseChange S E) M.obj m
  rw [mixedTransportIso_inv_app_hom]
  -- The last factor `ModuleCat.restrictScalarsCongr` is the identity on elements, by
  -- `ModuleCat.restrictScalarsCongr_inv_app`, and the module underlying the mixed transport of `M`
  -- is the mixed restriction of `M.obj`, so `h₁` is the goal up to unfolding.
  exact h₁

/-- **The mixed transport depends on the derivations only up to inner derivations.** If
`D' = D + ad b` and `E' = E + ad c`, the mixed transports of `D, E` and of `D', E'` have the same
target, and multiplication by `1 + e f ⊗ (D c - E b + ⁅b, c⁆)` is an isomorphism between them. -/
noncomputable def mixedTransportInnerIso (b c : Λ) (hb : D' = D + innerDerivation k b)
    (hc : E' = E + innerDerivation k c) :
    mixedTransport.{w} he hf hD hE h ≅ mixedTransport he hf hD' hE' (χ' := χ') (by
      rw [hb, hc, add_innerDerivation_lie_add_innerDerivation,
        restrictCenter_add_innerDerivation, h]) :=
  ((relativeDiscreteCentralCharacterModules χ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (mixedRestrictionInnerIso he hf ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c)
        (baseChange_eq_add_innerDerivation S hb)
        (baseChange_eq_add_innerDerivation S hc)))

section Inner

variable (b c : Λ) (hb : D' = D + innerDerivation k b) (hc : E' = E + innerDerivation k c)

/-- The map underlying the comparison of mixed transports is that of mixed restrictions. -/
theorem mixedTransportInnerIso_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc).hom.app M).hom =
      (mixedRestrictionInnerIso he hf ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c)
        (baseChange_eq_add_innerDerivation S hb)
        (baseChange_eq_add_innerDerivation S hc)).hom.app M.obj :=
  (rfl)

omit [TopologicalSpace Λ] in
/-- The witness of the mixed comparison over `S ⊗[k] Λ`, in terms of the witnesses in `Λ`. -/
private theorem mixedWitness_baseChange (D E : derivationLieAlgebra k Λ) (b c : Λ) (r : S) :
    r • ((baseChange S D : Module.End S (S ⊗[k] Λ)) ((1 : S) ⊗ₜ[k] c) -
        (baseChange S E : Module.End S (S ⊗[k] Λ)) ((1 : S) ⊗ₜ[k] b) +
      ((1 : S) ⊗ₜ[k] b * (1 : S) ⊗ₜ[k] c - (1 : S) ⊗ₜ[k] c * (1 : S) ⊗ₜ[k] b)) =
      r ⊗ₜ[k] ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆) := by
  simp only [baseChange_tmul, smul_add, smul_sub, TensorProduct.smul_tmul', smul_eq_mul,
    Ring.lie_def, Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]

/-- The comparison of mixed transports is multiplication by
`1 + e f ⊗ (D c - E b + ⁅b, c⁆)`. -/
theorem mixedTransportInnerIso_hom_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc).hom.app M).hom.hom m =
      (1 + (e * f) ⊗ₜ[k] ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆) :
        S ⊗[k] Λ) • m := by
  have h₁ := mixedRestrictionInnerIso_hom_app_apply he hf ((1 : S) ⊗ₜ[k] b)
    ((1 : S) ⊗ₜ[k] c) (D := baseChange S D) (E := baseChange S E) (D' := baseChange S D')
    (E' := baseChange S E') (baseChange_eq_add_innerDerivation S hb)
    (baseChange_eq_add_innerDerivation S hc) M.obj m
  rw [Ring.lie_def, mixedWitness_baseChange] at h₁
  rw [mixedTransportInnerIso_hom_app_hom]
  -- The module underlying the mixed transport of `M` is the mixed restriction of `M.obj`, by
  -- definition (`mixedTransport_obj_obj`), so `h₁` is the goal up to unfolding.
  exact h₁

/-- The map underlying the inverse comparison of mixed transports is that of mixed restrictions. -/
theorem mixedTransportInnerIso_inv_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc).inv.app M).hom =
      (mixedRestrictionInnerIso he hf ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c)
        (baseChange_eq_add_innerDerivation S hb)
        (baseChange_eq_add_innerDerivation S hc)).inv.app M.obj :=
  (rfl)

/-- The inverse comparison of mixed transports is multiplication by
`1 - e f ⊗ (D c - E b + ⁅b, c⁆)`. -/
theorem mixedTransportInnerIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj) :
    ((mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc).inv.app M).hom.hom m =
      (1 - (e * f) ⊗ₜ[k] ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆) :
        S ⊗[k] Λ) • m := by
  have h₁ := mixedRestrictionInnerIso_inv_app_apply he hf ((1 : S) ⊗ₜ[k] b)
    ((1 : S) ⊗ₜ[k] c) (D := baseChange S D) (E := baseChange S E) (D' := baseChange S D')
    (E' := baseChange S E') (baseChange_eq_add_innerDerivation S hb)
    (baseChange_eq_add_innerDerivation S hc) M.obj m
  rw [Ring.lie_def, mixedWitness_baseChange] at h₁
  rw [mixedTransportInnerIso_inv_app_hom]
  -- The module underlying the mixed transport of `M` is the mixed restriction of `M.obj`, by
  -- definition (`mixedTransport_obj_obj`), so `h₁` is the goal up to unfolding.
  exact h₁

/-- Reversing the comparison of mixed transports negates both witnesses. -/
theorem mixedTransportInnerIso_symm :
    (mixedTransportInnerIso.{w} he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc).symm =
      mixedTransportInnerIso he hf (-b) (-c) (by rw [hb, map_neg, add_neg_cancel_right])
        (by rw [hc, map_neg, add_neg_cancel_right]) := by
  ext M : 4
  have := congrArg (fun i => i.hom.app M.obj) (mixedRestrictionInnerIso_symm he hf
    ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c) (D := baseChange S D) (E := baseChange S E)
    (D' := baseChange S D') (E' := baseChange S E')
    (baseChange_eq_add_innerDerivation S hb)
    (baseChange_eq_add_innerDerivation S hc))
  simp only [← TensorProduct.tmul_neg] at this
  -- By definition, the maps underlying the comparisons are those of mixed restrictions.
  exact this

/-- Zero witnesses give the identity comparison. -/
@[simp]
theorem mixedTransportInnerIso_zero :
    mixedTransportInnerIso.{w} he hf (hD := hD) (hE := hE) (hD' := hD) (hE' := hE)
      (h := h) 0 0 (by simp) (by simp) = Iso.refl _ := by
  ext M : 4
  refine (mixedTransportInnerIso_hom_app_hom he hf (hD := hD) (hE := hE) (hD' := hD) (hE' := hE)
    (h := h) 0 0 (by simp) (by simp) M).trans ?_
  simp only [TensorProduct.tmul_zero, mixedRestrictionInnerIso_zero]
  -- Both sides are the identity of the module underlying the transport of `M`.
  rfl

/-- Successive changes of both representatives add the witnesses. -/
theorem mixedTransportInnerIso_trans (u v : Λ) (hu : D'' = D' + innerDerivation k u)
    (hv : E'' = E' + innerDerivation k v) :
    mixedTransportInnerIso.{w} he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
        (h := h) b c hb hc ≪≫
      mixedTransportInnerIso he hf (hD' := hD'') (hE' := hE'') u v hu hv =
      mixedTransportInnerIso he hf (b + u) (c + v)
        (by rw [hu, hb, map_add, add_assoc]) (by rw [hv, hc, map_add, add_assoc]) := by
  ext M : 4
  have := congrArg (fun i => i.hom.app M.obj) (mixedRestrictionInnerIso_trans he hf
    ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c) ((1 : S) ⊗ₜ[k] u) ((1 : S) ⊗ₜ[k] v)
    (D := baseChange S D) (E := baseChange S E) (D' := baseChange S D') (E' := baseChange S E')
    (D'' := baseChange S D'') (E'' := baseChange S E'')
    (baseChange_eq_add_innerDerivation S hb)
    (baseChange_eq_add_innerDerivation S hc)
    (baseChange_eq_add_innerDerivation S hu)
    (baseChange_eq_add_innerDerivation S hv))
  simp only [← TensorProduct.tmul_add] at this
  -- By definition, the maps underlying the comparisons are those of mixed restrictions.
  exact this

/-- **The mixed compositor is compatible with inner changes**: under it, the comparison of mixed
transports is the comparison of transports along the brackets `⁅D, E⁆` and `⁅D', E'⁆`, whose witness
is `D c - E b + ⁅b, c⁆`. -/
theorem mixedTransportIso_trans_mixedTransportInnerIso
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ))
    (hDE' : Continuous ((⁅D', E'⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    mixedTransportIso.{w} he hf hDE ≪≫
        mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
          (h := h) b c hb hc =
      firstOrderTransportInnerIso (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) hDE hDE' h
          ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆)
          (by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation]) ≪≫
        mixedTransportIso he hf hDE' := by
  ext M : 4
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have h₁ := mixedTransportIso_hom_app_hom_hom_apply he hf (hD := hD) (hE := hE) (h := h) hDE M m
  have h₂ := mixedTransportInnerIso_hom_app_hom_hom_apply he hf (hD := hD) (hE := hE)
    (hD' := hD') (hE' := hE') (h := h) b c hb hc M m
  have h₃ := firstOrderTransportInnerIso_hom_app_hom_hom_apply (e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) (hD := hDE) (hE := hDE') (h := h)
    ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆)
    (by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation]) M m
  have h₄ := mixedTransportIso_hom_app_hom_hom_apply he hf (hD := hD') (hE := hE') (χ' := χ')
    (h := by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation,
      restrictCenter_add_innerDerivation, h]) hDE' M
  -- The components of a composite of isomorphisms are the composites of the components, and these
  -- are evaluated one after the other, by definition.
  exact ((congrArg ((mixedTransportInnerIso he hf (hD := hD) (hE := hE) (hD' := hD') (hE' := hE')
    (h := h) b c hb hc).hom.app M).hom.hom h₁).trans h₂).trans
      ((h₄ _).trans h₃).symm

end Inner

section OfLieEq

variable {F : derivationLieAlgebra k Λ} (w : Λ) (hw : ⁅D, E⁆ = F + innerDerivation k w)

/-- **The mixed transport for a bracket known up to an inner derivation.** If `⁅D, E⁆ = F + ad w`,
the first-order transport along `F` with parameter `e f` has the same target as the mixed transport
of `D` and `E`, and multiplication by `1 + e f ⊗ w` is an isomorphism between them. -/
noncomputable def mixedTransportIsoOfLieEq (hF : Continuous (F : Module.End k Λ)) :
    (firstOrderTransport.{w} (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) hF
      (show (restrictCenter k Λ F).firstOrderCharacter (e * f) _ χ = χ' by
        rw [← h, hw, restrictCenter_add_innerDerivation])).functor ≅ mixedTransport he hf hD hE h :=
  ((relativeDiscreteCentralCharacterModules χ').fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules χ).ι
      (mixedRestrictionIsoOfLieEq he hf ((1 : S) ⊗ₜ[k] w)
        (lie_baseChange_eq_add_innerDerivation S hw)))

variable (hF : Continuous (F : Module.End k Λ))
  (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory)

/-- The map underlying the comparison for `⁅D, E⁆ = F + ad w` is that of mixed restrictions. -/
theorem mixedTransportIsoOfLieEq_hom_app_hom :
    ((mixedTransportIsoOfLieEq he hf (hD := hD) (hE := hE) (h := h) w hw hF).hom.app M).hom =
      (mixedRestrictionIsoOfLieEq he hf ((1 : S) ⊗ₜ[k] w)
        (lie_baseChange_eq_add_innerDerivation S hw)).hom.app M.obj :=
  (rfl)

/-- The map underlying the inverse comparison for `⁅D, E⁆ = F + ad w` is that of mixed
restrictions. -/
theorem mixedTransportIsoOfLieEq_inv_app_hom :
    ((mixedTransportIsoOfLieEq he hf (hD := hD) (hE := hE) (h := h) w hw hF).inv.app M).hom =
      (mixedRestrictionIsoOfLieEq he hf ((1 : S) ⊗ₜ[k] w)
        (lie_baseChange_eq_add_innerDerivation S hw)).inv.app M.obj :=
  (rfl)

/-- The comparison for `⁅D, E⁆ = F + ad w` is multiplication by `1 + e f ⊗ w`. -/
theorem mixedTransportIsoOfLieEq_hom_app_hom_hom_apply (m : M.obj) :
    ((mixedTransportIsoOfLieEq he hf (hD := hD) (hE := hE) (h := h) w hw hF).hom.app M).hom.hom m =
      (1 + (e * f) ⊗ₜ[k] w : S ⊗[k] Λ) • m := by
  have h₁ := mixedRestrictionIsoOfLieEq_hom_app_apply he hf ((1 : S) ⊗ₜ[k] w)
    (lie_baseChange_eq_add_innerDerivation S hw) M.obj m
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₁
  rw [mixedTransportIsoOfLieEq_hom_app_hom]
  -- The modules underlying the transports of `M` are restrictions of scalars of `M.obj`, by
  -- definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- An isomorphism from first-order transport along `F` to the mixed transport is the comparison for
`⁅D, E⁆ = F + ad w` exactly when it is multiplication by `1 + e f ⊗ w`. -/
theorem eq_mixedTransportIsoOfLieEq_iff
    (i : (firstOrderTransport.{w} (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) hF
        (show (restrictCenter k Λ F).firstOrderCharacter (e * f) _ χ = χ' by
          rw [← h, hw, restrictCenter_add_innerDerivation])).functor ≅
      mixedTransport he hf hD hE h) :
    i = mixedTransportIsoOfLieEq he hf w hw hF ↔
      ∀ (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj),
        (i.hom.app M).hom.hom m = (1 + (e * f) ⊗ₜ[k] w : S ⊗[k] Λ) • m := by
  refine Iso.ext_iff.trans <| ModuleCat.fullSubcategory_natTrans_ext_iff.trans <|
    forall₂_congr fun M m ↦ ?_
  rw [mixedTransportIsoOfLieEq_hom_app_hom_hom_apply he hf w hw hF M m]

/-- **Central changes of the witness.** For `z` in the center, the comparisons for the witnesses
`w + z` and `w` are equal exactly when the scalar `e f χ(z)` acts as zero on the modules in the
fiber of `χ`. -/
theorem mixedTransportIsoOfLieEq_add_center_eq_iff (z : Subalgebra.center k Λ) :
    mixedTransportIsoOfLieEq.{w} he hf (hD := hD) (hE := hE) (h := h) (w + z)
        (by rw [hw, map_add, innerDerivation_eq_zero_of_mem_center k z.property, add_zero]) hF =
      mixedTransportIsoOfLieEq he hf w hw hF ↔
      ∀ (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj),
        (e * f * χ z) • m = 0 := by
  rw [eq_mixedTransportIsoOfLieEq_iff]
  refine forall₂_congr fun M m ↦ ?_
  have hz := (relativeCentralCharacterModules_iff χ M.obj).1
    ((relativeDiscreteCentralCharacterModules_iff χ M.obj).1 M.property).2 z m
  have key : (1 + (e * f) ⊗ₜ[k] (w + z) : S ⊗[k] Λ) • m = (1 + (e * f) ⊗ₜ[k] w : S ⊗[k] Λ) • m ↔
      (e * f * χ z) • m = 0 := by
    rw [TensorProduct.tmul_add, ← add_assoc, add_smul, add_eq_left,
      TensorProduct.tmul_eq_smul_one_tmul, smul_assoc, hz, smul_smul]
  rw [mixedTransportIsoOfLieEq_hom_app_hom_hom_apply]
  -- The module underlying the mixed transport of `M` is `M.obj` as an abelian group, by definition,
  -- so `key` is the goal up to unfolding.
  exact key

/-- The inverse comparison for `⁅D, E⁆ = F + ad w` is multiplication by `1 - e f ⊗ w`. -/
theorem mixedTransportIsoOfLieEq_inv_app_hom_hom_apply (m : M.obj) :
    ((mixedTransportIsoOfLieEq he hf (hD := hD) (hE := hE) (h := h) w hw hF).inv.app M).hom.hom m =
      (1 - (e * f) ⊗ₜ[k] w : S ⊗[k] Λ) • m := by
  have h₁ := mixedRestrictionIsoOfLieEq_inv_app_apply he hf ((1 : S) ⊗ₜ[k] w)
    (lie_baseChange_eq_add_innerDerivation S hw) M.obj m
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₁
  rw [mixedTransportIsoOfLieEq_inv_app_hom]
  -- The modules underlying the transports of `M` are restrictions of scalars of `M.obj`, by
  -- definition, so `h₁` is the goal up to unfolding.
  exact h₁

/-- The comparison for `⁅D, E⁆ = F + ad w` is the change from `F` to `⁅D, E⁆` by the inner
derivation at `w`, followed by the mixed compositor. -/
theorem mixedTransportIsoOfLieEq_eq_trans
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    mixedTransportIsoOfLieEq.{w} he hf (hD := hD) (hE := hE) (h := h) w hw hF =
      firstOrderTransportInnerIso (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) hF hDE
        (χ' := χ') (by rw [← h, hw, restrictCenter_add_innerDerivation]) w hw ≪≫
          mixedTransportIso he hf hDE := by
  ext M : 4
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  have h₁ := firstOrderTransportInnerIso_hom_app_hom_hom_apply (e * f)
    (by rw [mul_mul_mul_comm, he, zero_mul]) (hD := hF) (hE := hDE) (χ' := χ')
    (h := by rw [← h, hw, restrictCenter_add_innerDerivation]) w hw M m
  have h₂ := mixedTransportIso_hom_app_hom_hom_apply he hf (hD := hD) (hE := hE) (h := h) hDE M
  have h₃ := mixedTransportIsoOfLieEq_hom_app_hom_hom_apply he hf (hD := hD) (hE := hE) (h := h)
    w hw hF M m
  -- The maps underlying a composite are evaluated one after the other, by definition.
  exact h₃.trans ((h₂ _).trans h₁).symm

/-- For the zero witness the comparison is the mixed compositor. -/
@[simp]
theorem mixedTransportIsoOfLieEq_zero
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    mixedTransportIsoOfLieEq.{w} he hf (hD := hD) (hE := hE) (h := h) 0 (F := ⁅D, E⁆) (by simp)
      hDE = mixedTransportIso he hf hDE := by
  rw [mixedTransportIsoOfLieEq_eq_trans, firstOrderTransportInnerIso_zero, Iso.refl_trans]

/-- Changing `D` and `E` by the inner derivations at `b` and `c`, after the comparison for
`⁅D, E⁆ = F + ad w`, adds the witness `D c - E b + ⁅b, c⁆` to `w`. -/
theorem mixedTransportIsoOfLieEq_trans_mixedTransportInnerIso (b c : Λ)
    (hb : D' = D + innerDerivation k b) (hc : E' = E + innerDerivation k c) :
    mixedTransportIsoOfLieEq.{w} he hf (hD := hD) (hE := hE) (h := h) w hw hF ≪≫
        mixedTransportInnerIso he hf (hD' := hD') (hE' := hE') b c hb hc =
      mixedTransportIsoOfLieEq he hf
        (w + ((D : Module.End k Λ) c - (E : Module.End k Λ) b + ⁅b, c⁆))
        (by rw [hb, hc, add_innerDerivation_lie_add_innerDerivation, hw,
          map_add (innerDerivation k) w, add_assoc]) hF := by
  ext M : 4
  have := congrArg (fun i => i.hom.app M.obj)
    (mixedRestrictionIsoOfLieEq_trans_mixedRestrictionInnerIso he hf
      ((1 : S) ⊗ₜ[k] w) ((1 : S) ⊗ₜ[k] b) ((1 : S) ⊗ₜ[k] c)
      (lie_baseChange_eq_add_innerDerivation S hw) (baseChange_eq_add_innerDerivation S hb)
      (baseChange_eq_add_innerDerivation S hc))
  have hz := mixedWitness_baseChange D E b c (1 : S)
  rw [one_smul, ← Ring.lie_def] at hz
  simp only [hz, ← TensorProduct.tmul_add] at this
  -- By definition, the maps underlying the comparisons are those of mixed restrictions.
  exact this

end OfLieEq

end TauCeti.derivationLieAlgebra
