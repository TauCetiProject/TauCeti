/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# The cotangent space at the identity

For a commutative bialgebra `A` over `R`, the cotangent space at the identity is
the augmentation ideal modulo its square. Its `R`-linear dual represents
counit-valued derivations, hence the tangent space at the identity.

When this cotangent space is finite projective, the usual tensor–Hom
comparison identifies `B ⊗[R] Module.Dual R (CotangentSpace R A)` with the
`B`-valued tangent space. For a group scheme, this dual is `Lie(G)(R)`.
The coefficient algebra `B` may be noncommutative: the image of `R` is central in `B`.
On pure tensors the comparison sends `b ⊗ f` to the derivation
`a ↦ b * algebraMap R B (f (cotangentMap R A a))`. This is the scalar-extension comparison needed
to turn the coefficient-natural adjoint action into an action on one fixed finite module.

## Main declarations

* `TauCeti.Bialgebra.CotangentSpace`: the augmentation ideal modulo its square.
* `TauCeti.Bialgebra.cotangentMap`: the universal first-order displacement from
  the identity.
* `TauCeti.Bialgebra.groupLikeCotangentHom`: the additive map `g ↦ [g - 1]` from group-like
  elements to the cotangent space.
* `Derivation.cotangentLinearEquiv`: the duality between the cotangent
  space and counit-valued derivations, natural in the coefficient algebra
  (`Derivation.mapValue_cotangentLinearEquiv`).
* `Derivation.tangentScalarExtensionEquiv`: scalar extension of the
  cotangent dual when the cotangent space is finite projective.
* `TauCeti.Bialgebra.cotangentSpaceMap` maps cotangent spaces covariantly under bialgebra
  morphisms (`TauCeti.Bialgebra.cotangentSpaceMap_id`, `TauCeti.Bialgebra.cotangentSpaceMap_comp`).
* `BialgHom.range_cotangentSpaceMap`, `TauCeti.Bialgebra.cotangentSpaceMap_surjective`,
  `TauCeti.Bialgebra.ker_cotangentSpaceMap_of_surjective`,
  `TauCeti.Bialgebra.exact_cotangentSpaceMap`: the image of a cotangent map, the kernel of a
  surjective one, and right exactness
  of the cotangent sequence `ω_{A''} → ω_A → ω_{A'} → 0` when `Spec A'` is the kernel of
  `Spec A → Spec A''`.
* `BialgEquiv.cotangentSpaceEquiv`: the linear equivalence of cotangent spaces induced by an
  isomorphism of bialgebras (`BialgEquiv.cotangentSpaceEquiv_refl`,
  `BialgEquiv.cotangentSpaceEquiv_trans`).
* `Derivation.dualCotangentMap` is the differential of `Spec A' → Spec A` for
  `φ : A →ₐc[R] A'`. It is the transpose of the cotangent map
  (`Derivation.dualCotangentMap_eq_dualMap`) and agrees with precomposition of derivations
  (`Derivation.cotangentLinearEquiv_comp_cotangentSpaceMap`,
  `Derivation.cotangentLinearEquiv_dualCotangentMap`).
* `BialgHom.dualCotangentMap_injective_iff`: injectivity of the differential on cotangent duals
  is injectivity of precomposition of `R`-valued derivations.
* `Derivation.dualCotangentEquiv`: the differential of a bialgebra equivalence.
* `BialgHom.range_dualCotangentMap_bialgEquiv_comp`: the image of the differential does not change
  if the source of the homomorphism is replaced by an isomorphic monoid scheme.
* `Derivation.isComplemented_range_dualCotangentMap`: if the cotangent map is surjective, for
  instance for a closed submonoid scheme, and its target is projective, then the image of the
  differential is a direct summand.
* `Derivation.tangentScalarExtensionEquiv_eq_dualTensorHom`: scalar extension of tangent vectors
  through `dualTensorHom`.
* `LinearMap.tangentScalarExtensionEquiv_baseChange_dualMap`: the scalar extension of the
  transpose of a linear map of cotangent spaces is composition with this map.
* `BialgHom.derivationComp_bijective_of_dualCotangentMap_bijective`: if the cotangent spaces are
  finite projective, a differential that is bijective on `R`-valued tangent vectors is bijective on
  tangent vectors with values in every coefficient algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12 and §14.

The construction uses `Ideal.Cotangent.lift` to descend through the square of the
augmentation ideal and `dualTensorHomEquiv` for the finite projective tensor–Hom comparison.
-/

public section

namespace TauCeti

open _root_.Coalgebra TensorProduct

namespace Bialgebra

variable (R A : Type*) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal of a commutative bialgebra, the kernel of its counit. -/
abbrev AugmentationIdeal :=
  RingHom.ker (_root_.Bialgebra.counitAlgHom R A : A →+* R)

/-- The cotangent space at the identity of the affine monoid represented by `A`:
the augmentation ideal `ker ε` modulo its square. -/
abbrev CotangentSpace := (AugmentationIdeal R A).Cotangent

/-- The first-order displacement from the identity, sending `a` to the class of
`a - ε(a)` in the augmentation ideal modulo its square. -/
noncomputable def cotangentMap : A →ₗ[R] CotangentSpace R A :=
  (_root_.Bialgebra.counitAlgHom R A).kerCotangentMap

/-- The cotangent map is the first-order displacement along the counit, as an augmentation. -/
lemma cotangentMap_eq_kerCotangentMap :
    cotangentMap R A = (_root_.Bialgebra.counitAlgHom R A).kerCotangentMap :=
  (rfl)

/-- The cotangent map is the class of the displacement from the counit. -/
lemma cotangentMap_apply (a : A) :
    cotangentMap R A a =
      (AugmentationIdeal R A).toCotangent
        ⟨a - algebraMap R A (counit (R := R) a), by simp⟩ := by
  rw [cotangentMap_eq_kerCotangentMap, AlgHom.kerCotangentMap_apply]
  apply (AugmentationIdeal R A).toCotangent.congr_arg
  ext
  simp

/-- The cotangent map vanishes on the unit of the coordinate algebra. -/
@[simp]
lemma cotangentMap_one : cotangentMap R A 1 = 0 := by
  rw [cotangentMap_eq_kerCotangentMap, AlgHom.kerCotangentMap_one]

/-- On the augmentation ideal, the cotangent map is the quotient map. -/
@[simp]
lemma cotangentMap_augmentation (x : AugmentationIdeal R A) :
    cotangentMap R A (x : A) = (AugmentationIdeal R A).toCotangent x := by
  rw [cotangentMap_eq_kerCotangentMap]
  exact (_root_.Bialgebra.counitAlgHom R A).kerCotangentMap_coe x

/-- Every element of the cotangent space is the cotangent class of some element. -/
lemma cotangentMap_surjective : Function.Surjective (cotangentMap R A) := by
  rw [cotangentMap_eq_kerCotangentMap]
  exact (_root_.Bialgebra.counitAlgHom R A).kerCotangentMap_surjective

/-- The cotangent displacement of a product satisfies the Leibniz rule for the
action through the counit. -/
lemma cotangentMap_mul (a b : A) :
    cotangentMap R A (a * b) =
      counit (R := R) a • cotangentMap R A b +
        counit (R := R) b • cotangentMap R A a := by
  simpa only [cotangentMap_eq_kerCotangentMap, _root_.Bialgebra.counitAlgHom_apply] using
    (_root_.Bialgebra.counitAlgHom R A).kerCotangentMap_mul a b

/-- The cotangent class of a group-like element `g` is the class of `g - 1`. -/
theorem cotangentMap_val_groupLike (g : GroupLike R A) :
    cotangentMap R A g.val =
      (AugmentationIdeal R A).toCotangent
        ⟨g.val - 1, by simp [RingHom.mem_ker, g.isGroupLikeElem_val.counit_eq_one]⟩ := by
  rw [cotangentMap_apply]
  congr 2
  rw [g.isGroupLikeElem_val.counit_eq_one, map_one]

/-- The class `g ↦ [g - 1]` of a group-like element in the augmentation cotangent space. It is
additive, because `gh - 1 = (g - 1)(h - 1) + (g - 1) + (h - 1)` and `(g - 1)(h - 1)` lies in the
square of the augmentation ideal. -/
noncomputable def groupLikeCotangentHom : Additive (GroupLike R A) →+ CotangentSpace R A where
  toFun g := cotangentMap R A g.toMul.val
  map_zero' := by simp
  map_add' g h := by
    simp only [toMul_add, GroupLike.val_mul, cotangentMap_mul,
      g.toMul.isGroupLikeElem_val.counit_eq_one, h.toMul.isGroupLikeElem_val.counit_eq_one,
      one_smul, add_comm]

/-- `groupLikeCotangentHom` sends a group-like element to its cotangent class. -/
@[simp]
theorem groupLikeCotangentHom_apply (g : Additive (GroupLike R A)) :
    groupLikeCotangentHom R A g = cotangentMap R A g.toMul.val :=
  (rfl)

/-- The preimage of the augmentation ideal of `K` under a bialgebra map `f : H → K` is the
augmentation ideal of `H`, because `f` commutes with the counits. -/
@[simp]
theorem _root_.BialgHom.comap_augmentationIdeal {k H K : Type*} [CommRing k] [CommRing H]
    [CommRing K] [Bialgebra k H] [Bialgebra k K] (f : H →ₐc[k] K) :
    (TauCeti.Bialgebra.AugmentationIdeal k K).comap f =
      TauCeti.Bialgebra.AugmentationIdeal k H := by
  ext x
  simp only [Ideal.mem_comap, TauCeti.Bialgebra.AugmentationIdeal, RingHom.mem_ker]
  exact ⟨fun hx ↦ (CoalgHomClass.counit_comp_apply f x).symm.trans hx,
    fun hx ↦ (CoalgHomClass.counit_comp_apply f x).trans hx⟩

/-- A morphism of bialgebras maps the augmentation ideal into the augmentation ideal. -/
theorem _root_.BialgHom.map_augmentationIdeal_le {k H K : Type*} [CommRing k] [CommRing H]
    [CommRing K] [Bialgebra k H] [Bialgebra k K] (f : H →ₐc[k] K) :
    (TauCeti.Bialgebra.AugmentationIdeal k H).map f ≤ TauCeti.Bialgebra.AugmentationIdeal k K :=
  Ideal.map_le_iff_le_comap.2 f.comap_augmentationIdeal.ge

/-- A surjective morphism of bialgebras maps the augmentation ideal onto the augmentation
ideal. -/
theorem _root_.BialgHom.map_augmentationIdeal_of_surjective {k H K : Type*} [CommRing k]
    [CommRing H] [CommRing K] [Bialgebra k H] [Bialgebra k K] {f : H →ₐc[k] K}
    (hf : Function.Surjective f) :
    (TauCeti.Bialgebra.AugmentationIdeal k H).map (f : H →+* K) =
      TauCeti.Bialgebra.AugmentationIdeal k K := by
  rw [← f.comap_augmentationIdeal]
  exact Ideal.map_comap_of_surjective (f : H →+* K) hf _

/-- A morphism of algebras `f : H → K` between bialgebras that commutes with the counits maps
each power of the augmentation ideal into the same power of the augmentation ideal. Besides
morphisms of bialgebras, this applies to the antipode of a commutative Hopf algebra. -/
theorem _root_.AlgHom.apply_mem_augmentationIdeal_pow {k H K : Type*} [CommRing k]
    [CommRing H] [CommRing K] [Bialgebra k H] [Bialgebra k K] (f : H →ₐ[k] K)
    (hf : (_root_.Bialgebra.counitAlgHom k K).comp f = _root_.Bialgebra.counitAlgHom k H)
    {n : ℕ} {x : H} (hx : x ∈ TauCeti.Bialgebra.AugmentationIdeal k H ^ n) :
    f x ∈ TauCeti.Bialgebra.AugmentationIdeal k K ^ n := by
  refine Ideal.le_comap_pow _ n (Ideal.pow_right_mono (fun y hy ↦ ?_) n hx)
  simpa [RingHom.mem_ker] using congr($hf y).trans hy

/-- A morphism of bialgebras maps each power of the augmentation ideal into the same power of
the augmentation ideal. -/
theorem _root_.BialgHom.apply_mem_augmentationIdeal_pow {k H K : Type*} [CommRing k]
    [CommRing H] [CommRing K] [Bialgebra k H] [Bialgebra k K] (f : H →ₐc[k] K) {n : ℕ} {x : H}
    (hx : x ∈ TauCeti.Bialgebra.AugmentationIdeal k H ^ n) :
    f x ∈ TauCeti.Bialgebra.AugmentationIdeal k K ^ n :=
  (f : H →ₐ[k] K).apply_mem_augmentationIdeal_pow f.counitAlgHom_comp hx

section Map

variable {R A} {A' : Type*} [CommRing A'] [Bialgebra R A']

/-- The cotangent map of a bialgebra morphism: `φ : A →ₐc[R] A'` sends the augmentation ideal of
`A` into that of `A'`, hence the cotangent space of `A` to that of `A'`. -/
noncomputable def cotangentSpaceMap (φ : A →ₐc[R] A') :
    CotangentSpace R A →ₗ[R] CotangentSpace R A' :=
  -- `show` gives the containment proof the type `Ideal.mapCotangent` expects (comap along the
  -- algebra map `↑φ`, not along `φ`), so rewriting with `Ideal.mapCotangent_toCotangent` applies.
  Ideal.mapCotangent _ _ (φ : A →ₐ[R] A') fun x hx ↦
    show x ∈ (AugmentationIdeal R A').comap (φ : A →ₐ[R] A') from
      (BialgHom.comap_augmentationIdeal φ).ge hx

/-- The cotangent map of `φ` is `Ideal.mapCotangent` along the underlying algebra map of `φ`,
which sends the augmentation ideal of `A` into that of `A'`. -/
theorem cotangentSpaceMap_eq_mapCotangent (φ : A →ₐc[R] A') :
    cotangentSpaceMap φ =
      Ideal.mapCotangent _ _ (φ : A →ₐ[R] A') φ.comap_augmentationIdeal.ge :=
  (rfl)

/-- The cotangent map sends the class of an augmentation element to the class of its image. -/
@[simp]
lemma cotangentSpaceMap_toCotangent (φ : A →ₐc[R] A') (x : AugmentationIdeal R A) :
    cotangentSpaceMap φ ((AugmentationIdeal R A).toCotangent x) =
      (AugmentationIdeal R A').toCotangent ⟨φ x, φ.comap_augmentationIdeal.ge x.property⟩ := by
  simp only [cotangentSpaceMap, Ideal.mapCotangent_toCotangent, _root_.BialgHom.coe_toAlgHom]

/-- The cotangent map sends the displacement of `a` from the identity to that of `φ a`. -/
@[simp]
lemma cotangentSpaceMap_cotangentMap (φ : A →ₐc[R] A') (a : A) :
    cotangentSpaceMap φ (cotangentMap R A a) = cotangentMap R A' (φ a) := by
  rw [cotangentMap_apply, cotangentMap_apply, cotangentSpaceMap, Ideal.mapCotangent_toCotangent]
  congr 1
  ext
  simp [CoalgHomClass.counit_comp_apply, AlgHomClass.commutes]

/-- `BialgHom.id` induces `LinearMap.id` on the augmentation cotangent space. -/
@[simp]
lemma cotangentSpaceMap_id : cotangentSpaceMap (BialgHom.id R A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R A x
  simp only [cotangentSpaceMap_cotangentMap, _root_.BialgHom.coe_id, id_eq, LinearMap.id_apply]

/-- `cotangentSpaceMap` preserves composition `ψ.comp φ` of bialgebra homomorphisms,
so it reverses composition of the corresponding affine group scheme morphisms. -/
lemma cotangentSpaceMap_comp {A'' : Type*} [CommRing A''] [Bialgebra R A'']
    (ψ : A' →ₐc[R] A'') (φ : A →ₐc[R] A') :
    cotangentSpaceMap (ψ.comp φ) = cotangentSpaceMap ψ ∘ₗ cotangentSpaceMap φ := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R A x
  simp only [LinearMap.comp_apply, cotangentSpaceMap_cotangentMap, _root_.BialgHom.coe_comp,
    Function.comp_apply]

/-- The linear equivalence of cotangent spaces at the identity induced by an isomorphism of
commutative bialgebras. Invariants of the cotangent space, such as its Fitting ideals, are
therefore invariants of the affine group up to isomorphism. -/
noncomputable def _root_.BialgEquiv.cotangentSpaceEquiv (e : A ≃ₐc[R] A') :
    CotangentSpace R A ≃ₗ[R] CotangentSpace R A' :=
  .ofLinearMap (cotangentSpaceMap e.toBialgHom) (cotangentSpaceMap e.symm.toBialgHom)
    (by
      rw [← cotangentSpaceMap_comp, ← cotangentSpaceMap_id]
      congr 1
      ext a
      simp)
    (by
      rw [← cotangentSpaceMap_comp, ← cotangentSpaceMap_id]
      congr 1
      ext a
      simp)

/-- The underlying linear map of `e.cotangentSpaceEquiv` is `cotangentSpaceMap e`. -/
@[simp]
lemma _root_.BialgEquiv.coe_cotangentSpaceEquiv (e : A ≃ₐc[R] A') :
    (e.cotangentSpaceEquiv : CotangentSpace R A →ₗ[R] CotangentSpace R A') =
      cotangentSpaceMap e.toBialgHom :=
  (rfl)

/-- The inverse of `e.cotangentSpaceEquiv` is `e.symm.cotangentSpaceEquiv`. -/
@[simp]
lemma _root_.BialgEquiv.cotangentSpaceEquiv_symm (e : A ≃ₐc[R] A') :
    e.cotangentSpaceEquiv.symm = e.symm.cotangentSpaceEquiv :=
  (rfl)

/-- The identity bialgebra isomorphism induces the identity on the cotangent space. -/
@[simp]
lemma _root_.BialgEquiv.cotangentSpaceEquiv_refl :
    (BialgEquiv.refl R A).cotangentSpaceEquiv = LinearEquiv.refl R (CotangentSpace R A) :=
  LinearEquiv.toLinearMap_injective <| by
    rw [BialgEquiv.coe_cotangentSpaceEquiv, BialgEquiv.refl_toBialgHom, cotangentSpaceMap_id,
      LinearEquiv.refl_toLinearMap]

/-- `cotangentSpaceEquiv` sends a composite `e.trans e'` of bialgebra isomorphisms to the
composite of the induced cotangent equivalences. -/
lemma _root_.BialgEquiv.cotangentSpaceEquiv_trans {A'' : Type*} [CommRing A''] [Bialgebra R A'']
    (e : A ≃ₐc[R] A') (e' : A' ≃ₐc[R] A'') :
    (e.trans e').cotangentSpaceEquiv = e.cotangentSpaceEquiv.trans e'.cotangentSpaceEquiv :=
  LinearEquiv.toLinearMap_injective <| by
    rw [BialgEquiv.coe_cotangentSpaceEquiv, BialgEquiv.trans_toBialgHom, cotangentSpaceMap_comp,
      LinearEquiv.coe_trans, BialgEquiv.coe_cotangentSpaceEquiv,
      BialgEquiv.coe_cotangentSpaceEquiv]

/-- `e.cotangentSpaceEquiv` sends the displacement of `a` from the identity to that of `e a`. -/
@[simp]
lemma _root_.BialgEquiv.cotangentSpaceEquiv_cotangentMap (e : A ≃ₐc[R] A') (a : A) :
    e.cotangentSpaceEquiv (cotangentMap R A a) = cotangentMap R A' (e a) :=
  cotangentSpaceMap_cotangentMap e.toBialgHom a

/-- Injectivity on the cotangent space at the counit is equivalent to reflection of
membership in the square of the augmentation ideal. -/
theorem _root_.BialgHom.cotangentSpaceMap_injective_iff_comap_augmentationIdeal_sq_le
    (f : A →ₐc[R] A') :
    Function.Injective (cotangentSpaceMap f) ↔
      ((AugmentationIdeal R A') ^ 2).comap f ≤ (AugmentationIdeal R A) ^ 2 := by
  constructor
  · intro hinj x hx
    have hsq := Ideal.mem_comap.mp hx
    have hfx : f x ∈ AugmentationIdeal R A' := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hsq
    have hx' : x ∈ AugmentationIdeal R A := f.comap_augmentationIdeal.le (Ideal.mem_comap.mpr hfx)
    apply ((AugmentationIdeal R A).toCotangent_eq_zero ⟨x, hx'⟩).mp
    apply hinj
    rw [map_zero, cotangentSpaceMap_toCotangent]
    exact ((AugmentationIdeal R A').toCotangent_eq_zero _).mpr hsq
  · intro h
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    obtain ⟨x, rfl⟩ := (AugmentationIdeal R A).toCotangent_surjective v
    rw [cotangentSpaceMap_toCotangent] at hv
    exact ((AugmentationIdeal R A).toCotangent_eq_zero x).mpr
      (h (Ideal.mem_comap.mpr (((AugmentationIdeal R A').toCotangent_eq_zero _).mp hv)))

/-- The image of the cotangent map of `φ : A →ₐc[R] A'` consists of the cotangent classes of the
ideal of `A'` generated by the image of the augmentation ideal of `A`. When `φ` is the coordinate
map of a homomorphism of affine groups `G' → G`, this ideal cuts out the kernel, so the image of
`ω_G → ω_{G'}` is the conormal space of the kernel at the identity. -/
theorem _root_.BialgHom.range_cotangentSpaceMap (φ : A →ₐc[R] A') :
    LinearMap.range (cotangentSpaceMap φ) =
      (((AugmentationIdeal R A).map φ).restrictScalars R).map (cotangentMap R A') := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := (AugmentationIdeal R A).toCotangent_surjective x
    rw [← cotangentMap_augmentation, cotangentSpaceMap_cotangentMap]
    exact Submodule.mem_map_of_mem (Ideal.mem_map_of_mem _ a.property)
  · rw [Submodule.map_le_iff_le_comap]
    have hle : (AugmentationIdeal R A).map φ ≤ AugmentationIdeal R A' :=
      Ideal.map_le_iff_le_comap.mpr φ.comap_augmentationIdeal.ge
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, -, rfl⟩ := hx
      rw [Submodule.mem_comap, RingHom.coe_coe, ← cotangentSpaceMap_cotangentMap]
      exact LinearMap.mem_range_self _ _
    | zero => simp
    | add x y _ _ hx hy => simpa only [Submodule.mem_comap, map_add] using add_mem hx hy
    | smul b x hx ih =>
      -- The Leibniz rule leaves only `ε(b) • [x]`, since `x` lies in the augmentation ideal.
      have hεx : counit (R := R) x = 0 := hle hx
      rw [Submodule.mem_comap, smul_eq_mul, cotangentMap_mul, hεx, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ ih

/-- A surjective bialgebra morphism, the coordinate map of a closed immersion of affine groups,
induces a surjection of cotangent spaces at the identity. -/
theorem cotangentSpaceMap_surjective {φ : A →ₐc[R] A'} (hφ : Function.Surjective φ) :
    Function.Surjective (cotangentSpaceMap φ) := by
  intro x
  obtain ⟨a', rfl⟩ := cotangentMap_surjective R A' x
  obtain ⟨a, rfl⟩ := hφ a'
  exact ⟨cotangentMap R A a, cotangentSpaceMap_cotangentMap φ a⟩

/-- The kernel of the cotangent map of a surjective bialgebra morphism `ψ : A →ₐc[R] A'`, the
coordinate map of a closed immersion of affine groups, consists of the cotangent classes of
`ker ψ`. This is Mathlib's `Ideal.mapCotangent_ker_of_surjective`, with `A'` viewed as an
`A`-algebra through `ψ`. -/
theorem ker_cotangentSpaceMap_of_surjective {ψ : A →ₐc[R] A'} (hψ : Function.Surjective ψ) :
    LinearMap.ker (cotangentSpaceMap ψ) =
      ((RingHom.ker (ψ : A →+* A')).restrictScalars R).map (cotangentMap R A) := by
  let _ := (ψ : A →+* A').toAlgebra
  have hker : RingHom.ker (algebraMap A A') ≤ AugmentationIdeal R A := fun a ha ↦
    ψ.comap_augmentationIdeal.le (Ideal.mem_comap.mpr ((RingHom.mem_ker.mp ha).symm ▸ zero_mem _))
  have hcomap : (AugmentationIdeal R A').comap (algebraMap A A') =
      RingHom.ker (algebraMap A A') ⊔ AugmentationIdeal R A :=
    (sup_eq_right.mpr hker).symm ▸ ψ.comap_augmentationIdeal
  have hmap : LinearMap.ker (cotangentSpaceMap ψ) = (LinearMap.ker (Ideal.mapCotangent _ _
      (Algebra.ofId A A') (le_of_le_of_eq le_sup_right hcomap.symm))).restrictScalars R := by
    -- Both sides are `Ideal.mapCotangent` along `ψ`: the algebra map `A → A'` of
    -- `ψ.toAlgebra` is `ψ` by definition.
    rw [cotangentSpaceMap_eq_mapCotangent]
    rfl
  rw [hmap, Ideal.mapCotangent_ker_of_surjective hψ hcomap, inf_eq_left.mpr hker]
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, cotangentMap_augmentation R A a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, hker ha⟩, ha, (cotangentMap_augmentation R A ⟨a, hker ha⟩).symm⟩

/-- **Right exactness of the conormal sequence.** Let `φ : A'' →ₐc[R] A` and
`ψ : A →ₐc[R] A'` be morphisms of commutative bialgebras with `ψ` surjective and `ker ψ` the ideal
generated by `φ` of the augmentation ideal of `A''`; geometrically, `Spec A' → Spec A` is the
scheme-theoretic kernel of `Spec A → Spec A''`. Then the cotangent spaces at the identity form an
exact sequence `ω_{A''} → ω_A → ω_{A'}`, whose second map is surjective by
`cotangentSpaceMap_surjective`. The first map need not be injective. -/
theorem exact_cotangentSpaceMap {A'' : Type*} [CommRing A''] [Bialgebra R A'']
    {φ : A'' →ₐc[R] A} {ψ : A →ₐc[R] A'} (hψ : Function.Surjective ψ)
    (hker : RingHom.ker (ψ : A →+* A') = (AugmentationIdeal R A'').map (φ : A'' →+* A)) :
    Function.Exact (cotangentSpaceMap φ) (cotangentSpaceMap ψ) := by
  rw [LinearMap.exact_iff, ker_cotangentSpaceMap_of_surjective hψ, hker, φ.range_cotangentSpaceMap]

end Map

end Bialgebra

end TauCeti

namespace Derivation

open TauCeti _root_.Coalgebra TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [Bialgebra R A]

section Ring

variable [Ring B] [Algebra R B]

/-- Construct a counit-valued derivation from a linear map out of the cotangent space. -/
private noncomputable def ofCotangentLinearMap
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  Derivation.mk'
    ((Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toLinearMap.comp
      (f.comp (Bialgebra.cotangentMap R A)))
    fun a b => by
      apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        Bialgebra.cotangentMap_mul, map_add, _root_.map_smul,
        AlgEquiv.apply_symm_apply]
      rw [Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Bialgebra.CounitAlgebra.algEquivSelf_smul]
      simp only [AlgEquiv.apply_symm_apply, Algebra.smul_def]

private lemma algEquivSelf_ofCotangentLinearMap_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B (ofCotangentLinearMap f a) =
      f (Bialgebra.cotangentMap R A a) := by
  simp only [ofCotangentLinearMap, Derivation.coe_mk', LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply]

/-- Factor a counit-valued derivation through the cotangent space. -/
private noncomputable def toCotangentLinearMap
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    Bialgebra.CotangentSpace R A →ₗ[R] B :=
  Ideal.Cotangent.lift
    ((Bialgebra.CounitAlgebra.algEquivSelf R A B).toLinearMap.comp
      ((d : A →ₗ[R] Bialgebra.CounitAlgebra R A B).comp
        ((Bialgebra.AugmentationIdeal R A).subtype.restrictScalars R)))
    fun x y => by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.restrictScalars_apply, Submodule.coe_subtype, Derivation.coeFn_coe,
        MulMemClass.coe_mul]
      have hx : counit (R := R) (x : A) = 0 := by
        exact x.prop
      have hy : counit (R := R) (y : A) = 0 := by
        exact y.prop
      rw [Bialgebra.CounitAlgebra.algEquivSelf_apply_mul]
      simp only [hx, hy, map_zero, zero_mul, zero_add]

@[simp]
private lemma toCotangentLinearMap_toCotangent
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (x : Bialgebra.AugmentationIdeal R A) :
    toCotangentLinearMap d ((Bialgebra.AugmentationIdeal R A).toCotangent x) =
      Bialgebra.CounitAlgebra.algEquivSelf R A B (d x) := by
  simp only [toCotangentLinearMap, Ideal.Cotangent.lift_toCotangent,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.restrictScalars_apply, Submodule.coe_subtype, Derivation.coeFn_coe]

/-- Linear functionals on the cotangent space are naturally equivalent to
counit-valued derivations, i.e. tangent vectors at the identity. The equivalence
is linear over the coefficient ring, which may be noncommutative. -/
noncomputable def cotangentLinearEquiv :
    (Bialgebra.CotangentSpace R A →ₗ[R] B) ≃ₗ[B]
      Derivation R A (Bialgebra.CounitAlgebra R A B) where
  toFun := ofCotangentLinearMap
  invFun := toCotangentLinearMap
  left_inv f := by
    ext x
    obtain ⟨x, rfl⟩ :=
      (Bialgebra.AugmentationIdeal R A).toCotangent_surjective x
    rw [toCotangentLinearMap_toCotangent,
      algEquivSelf_ofCotangentLinearMap_apply,
      Bialgebra.cotangentMap_augmentation]
  right_inv d := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    rw [algEquivSelf_ofCotangentLinearMap_apply, Bialgebra.cotangentMap_apply,
      toCotangentLinearMap_toCotangent]
    simp only [map_sub, d.map_algebraMap, sub_zero]
  map_add' f g := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    simp only [algEquivSelf_ofCotangentLinearMap_apply, LinearMap.add_apply,
      _root_.add_apply, map_add]
  map_smul' b f := by
    ext a
    apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
    simp only [algEquivSelf_ofCotangentLinearMap_apply, LinearMap.smul_apply,
      RingHom.id_apply, TauCeti.algEquivSelf_derivation_smul_apply, smul_eq_mul]

private lemma cotangentLinearEquiv_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) :
    cotangentLinearEquiv (R := R) (A := A) (B := B) f =
      ofCotangentLinearMap f := rfl

/-- The cotangent-duality equivalence sends a functional to its value on the
first-order displacement. -/
@[simp]
lemma cotangentLinearEquiv_apply_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    cotangentLinearEquiv f a = f (Bialgebra.cotangentMap R A a) := by
  rw [cotangentLinearEquiv_apply]
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  rw [algEquivSelf_ofCotangentLinearMap_apply]
  -- The functional's `B`-value is transported back to the coefficient synonym.
  exact (Bialgebra.CounitAlgebra.algEquivSelf_apply
    (R := R) (A := A) (B := B)
    (f (Bialgebra.cotangentMap R A a) : Bialgebra.CounitAlgebra R A B)).symm

/-- Cotangent duality evaluates a functional on the first-order displacement, after the
canonical identification of counit-valued coefficients with the coefficient ring. -/
-- Apply before the inner cotangent evaluation introduces a coefficient-synonym coercion.
@[simp↓]
lemma algEquivSelf_cotangentLinearEquiv_apply
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B (cotangentLinearEquiv f a) =
      f (Bialgebra.cotangentMap R A a) := by
  rw [cotangentLinearEquiv_apply, algEquivSelf_ofCotangentLinearMap_apply]

/-- The inverse cotangent-duality equivalence evaluates a derivation on a
representative in the augmentation ideal. -/
@[simp]
lemma cotangentLinearEquiv_symm_toCotangent
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (x : Bialgebra.AugmentationIdeal R A) :
    (cotangentLinearEquiv (R := R) (A := A) (B := B)).symm d
        ((Bialgebra.AugmentationIdeal R A).toCotangent x) =
      Bialgebra.CounitAlgebra.algEquivSelf R A B (d x) := by
  exact toCotangentLinearMap_toCotangent d x

/-- Cotangent duality is natural in the coefficient algebra: postcomposing the derivation of a
functional `f` on the cotangent space with a homomorphism `φ` of coefficient algebras gives the
derivation of `φ ∘ f`. -/
@[simp]
theorem mapValue_cotangentLinearEquiv {C : Type*} [Ring C] [Algebra R C] (φ : B →ₐ[R] C)
    (f : Bialgebra.CotangentSpace R A →ₗ[R] B) :
    mapValue φ (cotangentLinearEquiv f) = cotangentLinearEquiv (φ.toLinearMap ∘ₗ f) := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A C).injective
  rw [← mapValueLinear_toLinearMap, algEquivSelf_mapValueLinear_apply,
    algEquivSelf_cotangentLinearEquiv_apply, algEquivSelf_cotangentLinearEquiv_apply,
    LinearMap.comp_apply]

/-- The functional on the cotangent space of the postcomposition of a derivation `d` with a
homomorphism `φ` of coefficient algebras is `φ` composed with the functional of `d`. -/
@[simp]
theorem cotangentLinearEquiv_symm_mapValue {C : Type*} [Ring C] [Algebra R C] (φ : B →ₐ[R] C)
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    cotangentLinearEquiv.symm (mapValue φ d) = φ.toLinearMap ∘ₗ cotangentLinearEquiv.symm d := by
  rw [LinearEquiv.symm_apply_eq, ← mapValue_cotangentLinearEquiv, LinearEquiv.apply_symm_apply]

end Ring

section Functoriality

variable {A' A'' : Type*} [CommRing A'] [Bialgebra R A'] [CommRing A''] [Bialgebra R A'']

/-- The differential of a bialgebra morphism `φ : A →ₐc[R] A'`, that is, of the morphism
`Spec A' → Spec A`, on Lie algebras written as duals of augmentation cotangent spaces. -/
noncomputable def dualCotangentMap (φ : A →ₐc[R] A') :
    Module.Dual R (Bialgebra.CotangentSpace R A') →ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A) :=
  (Bialgebra.cotangentSpaceMap φ).dualMap

/-- The differential of `φ` on cotangent duals is the transpose of its cotangent map. -/
theorem dualCotangentMap_eq_dualMap (φ : A →ₐc[R] A') :
    dualCotangentMap φ = (Bialgebra.cotangentSpaceMap φ).dualMap :=
  (rfl)

/-- The differential of `φ` evaluates a functional on the cotangent class of `φ a`. -/
@[simp]
lemma dualCotangentMap_apply_cotangentMap (φ : A →ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) (a : A) :
    dualCotangentMap φ y (Bialgebra.cotangentMap R A a) =
      y (Bialgebra.cotangentMap R A' (φ a)) := by
  rw [dualCotangentMap, LinearMap.dualMap_apply, Bialgebra.cotangentSpaceMap_cotangentMap]

/-- Under cotangent duality, precomposition with the cotangent map of `φ` is precomposition of
derivations along `φ`. -/
lemma cotangentLinearEquiv_comp_cotangentSpaceMap [Ring B] [Algebra R B] (φ : A →ₐc[R] A')
    (f : Bialgebra.CotangentSpace R A' →ₗ[R] B) :
    cotangentLinearEquiv (R := R) (A := A) (B := B) (f ∘ₗ Bialgebra.cotangentSpaceMap φ) =
      derivationComp (B := B) φ (cotangentLinearEquiv (R := R) (A := A') (B := B) f) := by
  ext a
  rw [cotangentLinearEquiv_apply_apply, derivationComp_apply, cotangentLinearEquiv_apply_apply,
    LinearMap.comp_apply, Bialgebra.cotangentSpaceMap_cotangentMap]
  -- Both sides are the same value of `B`, read in the two counit coefficient synonyms.
  rfl

/-- The differential on cotangent duals is precomposition of derivations along `φ`. -/
@[simp]
lemma cotangentLinearEquiv_dualCotangentMap (φ : A →ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) :
    cotangentLinearEquiv (R := R) (A := A) (B := R) (dualCotangentMap φ y) =
      derivationComp (B := R) φ (cotangentLinearEquiv (R := R) (A := A') (B := R) y) := by
  rw [dualCotangentMap, LinearMap.dualMap_apply']
  exact cotangentLinearEquiv_comp_cotangentSpaceMap φ y

/-- **The differential of a section.** If `φ ∘ χ` is the identity and pulling the tangent vector
`w` back along `φ` gives `y`, then the differential of `χ` sends `y` to `w`. -/
lemma dualCotangentMap_eq_of_derivationComp_cotangentLinearEquiv (φ : A →ₐc[R] A')
    (χ : A' →ₐc[R] A) (h : φ.comp χ = BialgHom.id R A')
    {y : Module.Dual R (Bialgebra.CotangentSpace R A)}
    {w : Module.Dual R (Bialgebra.CotangentSpace R A')}
    (hw : derivationComp (B := R) φ (cotangentLinearEquiv (R := R) (A := A') (B := R) w) =
      cotangentLinearEquiv (R := R) (A := A) (B := R) y) :
    dualCotangentMap χ y = w := by
  apply (cotangentLinearEquiv (R := R) (A := A') (B := R)).injective
  rw [cotangentLinearEquiv_dualCotangentMap, ← hw,
    derivationComp_derivationComp_eq_self_of_comp_eq_id φ χ h]

/-- The differential on cotangent duals is injective exactly when precomposition of `R`-valued
derivations along `φ` is. -/
lemma _root_.BialgHom.dualCotangentMap_injective_iff (φ : A →ₐc[R] A') :
    Function.Injective (dualCotangentMap φ) ↔
      Function.Injective (derivationComp (B := R) φ) := by
  rw [← (cotangentLinearEquiv (R := R) (A := A) (B := R)).injective.of_comp_iff,
    ← Function.Injective.of_comp_iff' _
      (cotangentLinearEquiv (R := R) (A := A') (B := R)).bijective]
  exact iff_of_eq (congrArg _ (funext (cotangentLinearEquiv_dualCotangentMap φ)))

/-- A surjective coordinate map induces an injective differential on cotangent duals. -/
lemma _root_.BialgHom.dualCotangentMap_injective_of_surjective (φ : A →ₐc[R] A')
    (hφ : Function.Surjective φ) : Function.Injective (dualCotangentMap φ) :=
  φ.dualCotangentMap_injective_iff.mpr (derivationComp_injective_of_surjective φ hφ)

/-- The differential on cotangent duals of a derivation is its precomposition along `φ`. -/
lemma dualCotangentMap_cotangentLinearEquiv_symm (φ : A →ₐc[R] A')
    (d : Derivation R A' (Bialgebra.CounitAlgebra R A' R)) :
    dualCotangentMap φ ((cotangentLinearEquiv (R := R) (A := A') (B := R)).symm d) =
      (cotangentLinearEquiv (R := R) (A := A) (B := R)).symm (derivationComp (B := R) φ d) := by
  rw [LinearEquiv.eq_symm_apply, cotangentLinearEquiv_dualCotangentMap,
    LinearEquiv.apply_symm_apply]

/-- The differential of the identity is the identity. -/
@[simp]
lemma dualCotangentMap_id : dualCotangentMap (BialgHom.id R A) = LinearMap.id := by
  rw [dualCotangentMap, TauCeti.Bialgebra.cotangentSpaceMap_id, LinearMap.dualMap_id]

/-- The differential is contravariantly functorial. -/
lemma dualCotangentMap_comp (ψ : A' →ₐc[R] A'') (φ : A →ₐc[R] A') :
    dualCotangentMap (ψ.comp φ) = dualCotangentMap φ ∘ₗ dualCotangentMap ψ := by
  exact (congrArg LinearMap.dualMap (TauCeti.Bialgebra.cotangentSpaceMap_comp ψ φ)).trans
    (LinearMap.dualMap_comp_dualMap _ _).symm

/-- If `ψ ∘ φ` is the identity on coordinate algebras, then the differential of `φ` after that of
`ψ` is the identity. In particular the differentials of an isomorphism and its inverse cancel. -/
theorem dualCotangentMap_dualCotangentMap_of_comp_eq_id {φ : A →ₐc[R] A'} {ψ : A' →ₐc[R] A}
    (h : ψ.comp φ = BialgHom.id R A) (x : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    dualCotangentMap φ (dualCotangentMap ψ x) = x := by
  rw [← LinearMap.comp_apply, ← dualCotangentMap_comp, h, dualCotangentMap_id, LinearMap.id_apply]

/-- The differential of a bialgebra equivalence, as a linear equivalence of Lie algebras written
as duals of augmentation cotangent spaces. -/
noncomputable def dualCotangentEquiv (e : A ≃ₐc[R] A') :
    Module.Dual R (Bialgebra.CotangentSpace R A') ≃ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A) :=
  LinearEquiv.ofLinearMap (dualCotangentMap e.toBialgHom)
    (dualCotangentMap e.symm.toBialgHom)
    (by rw [← dualCotangentMap_comp, BialgEquiv.symm_comp, dualCotangentMap_id])
    (by rw [← dualCotangentMap_comp, BialgEquiv.comp_symm, dualCotangentMap_id])

@[simp]
lemma dualCotangentEquiv_apply (e : A ≃ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A')) :
    dualCotangentEquiv e y = dualCotangentMap e.toBialgHom y :=
  (rfl)

@[simp]
lemma dualCotangentEquiv_symm_apply (e : A ≃ₐc[R] A')
    (y : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    (dualCotangentEquiv e).symm y = dualCotangentMap e.symm.toBialgHom y :=
  (rfl)

lemma coe_dualCotangentEquiv (e : A ≃ₐc[R] A') :
    (dualCotangentEquiv e : Module.Dual R (Bialgebra.CotangentSpace R A') →ₗ[R]
      Module.Dual R (Bialgebra.CotangentSpace R A)) = dualCotangentMap e.toBialgHom :=
  (rfl)

/-- The differential of a bialgebra equivalence is bijective on cotangent duals. -/
lemma _root_.BialgEquiv.dualCotangentMap_bijective (e : A ≃ₐc[R] A') :
    Function.Bijective (dualCotangentMap e.toBialgHom) := by
  simpa only [← coe_dualCotangentEquiv, LinearEquiv.coe_toLinearMap] using
    (dualCotangentEquiv e).bijective

/-- Replacing the source `Spec A'` of a homomorphism `Spec A' → Spec A` by an isomorphic monoid
scheme `Spec A''` does not change the image of its differential. -/
theorem _root_.BialgHom.range_dualCotangentMap_bialgEquiv_comp (φ : A →ₐc[R] A')
    (e : A' ≃ₐc[R] A'') :
    LinearMap.range (dualCotangentMap (e.toBialgHom.comp φ)) =
      LinearMap.range (dualCotangentMap φ) := by
  rw [dualCotangentMap_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr e.dualCotangentMap_bijective.2)

/-- **The image of the differential is a direct summand**, if the cotangent map is surjective and
its target is projective. The cotangent map is surjective for a closed submonoid scheme, by
`TauCeti.Bialgebra.cotangentSpaceMap_surjective`. -/
theorem isComplemented_range_dualCotangentMap
    [Module.Projective R (Bialgebra.CotangentSpace R A')] {φ : A →ₐc[R] A'}
    (hφ : Function.Surjective (Bialgebra.cotangentSpaceMap φ)) :
    IsComplemented (LinearMap.range (dualCotangentMap φ)) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Bialgebra.cotangentSpaceMap φ)
    LinearMap.id hφ
  rw [dualCotangentMap_eq_dualMap]
  refine ⟨_, LinearMap.isCompl_range_ker_of_leftInverse (g := s.dualMap) fun y ↦ ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.dualMap_comp_dualMap, hs, LinearMap.dualMap_id,
    LinearMap.id_apply]

end Functoriality

section Field

variable {k H K : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing K] [Bialgebra k K]

/-- If the map on augmentation cotangent spaces is injective, precomposition with the bialgebra
map is surjective on derivations at the counit with values in any coefficient algebra. -/
theorem _root_.BialgHom.derivationComp_surjective_of_cotangentSpaceMap_injective
    (f : H →ₐc[k] K) (hf : Function.Injective (Bialgebra.cotangentSpaceMap f))
    (B : Type*) [Ring B] [Algebra k B] : Function.Surjective (derivationComp (B := B) f) := by
  obtain ⟨s, hs⟩ := (Bialgebra.cotangentSpaceMap f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  intro d
  obtain ⟨v, rfl⟩ := (cotangentLinearEquiv (R := k) (A := H) (B := B)).surjective d
  refine ⟨cotangentLinearEquiv (v.comp s), ?_⟩
  rw [← cotangentLinearEquiv_comp_cotangentSpaceMap]
  congr 1
  rw [LinearMap.comp_assoc, hs, LinearMap.comp_id]

/-- A bialgebra morphism over a field is injective on cotangent spaces at the counit exactly
when its differential is surjective on base-field-valued tangent vectors. -/
theorem _root_.BialgHom.cotangentSpaceMap_injective_iff_derivationComp_surjective
    (f : H →ₐc[k] K) :
    Function.Injective (Bialgebra.cotangentSpaceMap f) ↔
      Function.Surjective (derivationComp (B := k) f) := by
  refine ⟨fun h ↦ f.derivationComp_surjective_of_cotangentSpaceMap_injective h k, fun h ↦ ?_⟩
  apply LinearMap.dualMap_surjective_iff.mp
  intro v
  obtain ⟨d, hd⟩ := h (cotangentLinearEquiv v)
  obtain ⟨w, rfl⟩ := (cotangentLinearEquiv (R := k) (A := K) (B := k)).surjective d
  refine ⟨w, (cotangentLinearEquiv (R := k) (A := H) (B := k)).injective ?_⟩
  simpa only [dualCotangentMap] using (cotangentLinearEquiv_dualCotangentMap f w).trans hd

end Field

section ScalarExtension

variable [Ring B] [Algebra R B]
  [Module.Finite R (Bialgebra.CotangentSpace R A)]
  [Module.Projective R (Bialgebra.CotangentSpace R A)]

/-- The tensor–Hom comparison followed by cotangent duality, before extending linearity
from the base ring to the coefficient ring. -/
private noncomputable def tangentScalarExtensionEquivBase :
    B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A) ≃ₗ[R]
      Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  TensorProduct.comm R B _ ≪≫ₗ
    dualTensorHomEquiv R (Bialgebra.CotangentSpace R A) B ≪≫ₗ
    (cotangentLinearEquiv (R := R) (A := A) (B := B)).restrictScalars R

private lemma algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B
        (tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a) =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) := by
  simp only [tangentScalarExtensionEquivBase, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, TensorProduct.comm_tmul,
    cotangentLinearEquiv_apply, algEquivSelf_ofCotangentLinearMap_apply,
    dualTensorHomEquiv_tmul, Algebra.smul_def]
  exact Algebra.commutes _ _

private lemma tangentScalarExtensionEquivBase_map_smul
    (b : B) (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) (b • x) =
      b • tangentScalarExtensionEquivBase (R := R) (A := A) (B := B) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' f =>
      ext a
      apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
      rw [TauCeti.algEquivSelf_derivation_smul_apply,
        TensorProduct.smul_tmul', algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply,
        algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply]
      exact smul_mul_assoc b b' _
  | add x y hx hy => simp [smul_add, hx, hy]

/-- Scalar extension of tangent vectors. If the cotangent space is finite projective,
`B` tensored with its dual is naturally the space of `B`-valued tangent vectors.
The equivalence is linear over the coefficient ring, which may be noncommutative. -/
noncomputable def tangentScalarExtensionEquiv :
    B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A) ≃ₗ[B]
      Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  { (tangentScalarExtensionEquivBase (R := R) (A := A) (B := B)).toEquiv with
    map_add' := (tangentScalarExtensionEquivBase
      (R := R) (A := A) (B := B)).map_add
    map_smul' := tangentScalarExtensionEquivBase_map_smul }

/-- On pure tensors, scalar extension evaluates the cotangent functional and
multiplies it by the coefficient. The bundled pure-tensor simp rule is
`tangentScalarExtensionEquiv_tmul`. -/
lemma tangentScalarExtensionEquiv_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) := by
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  -- The comparison is computed in `B`, then transported to the coefficient synonym.
  exact (algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a).trans
    (Bialgebra.CounitAlgebra.algEquivSelf_apply
      (R := R) (A := A) (B := B)
      (b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) :
        Bialgebra.CounitAlgebra R A B)).symm

/-- Scalar extension evaluates a pure tangent tensor by multiplying its coefficient by the
cotangent functional's value, in the original coefficient ring. -/
lemma algEquivSelf_tangentScalarExtensionEquiv_tmul_apply
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A B
        (tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) a) =
      b * algebraMap R B (f (Bialgebra.cotangentMap R A a)) :=
  algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a

/-- On pure tensors, scalar extension is coefficient change of the cotangent-dual tangent
vector, followed by multiplication by the tensor coefficient. -/
@[simp]
theorem tangentScalarExtensionEquiv_tmul
    (b : B) (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B) (b ⊗ₜ[R] f) =
      b • mapValue (A := A) (Algebra.ofId R B)
        (cotangentLinearEquiv (R := R) (A := A) (B := R) f) := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A B).injective
  rw [TauCeti.algEquivSelf_derivation_smul_apply,
    mapValue_apply, cotangentLinearEquiv_apply_apply]
  simp only [Algebra.ofId_apply]
  rw [Bialgebra.CounitAlgebra.algEquivSelf_apply
      (R := R) (A := A) (B := B)
      (algebraMap R B (f (Bialgebra.cotangentMap R A a)) :
        Bialgebra.CounitAlgebra R A B)]
  exact algEquivSelf_tangentScalarExtensionEquivBase_tmul_apply b f a

/-- Over the base ring itself, scalar extension sends `1 ⊗ₜ f` to `cotangentLinearEquiv f`. -/
theorem tangentScalarExtensionEquiv_one_tmul_self
    (f : Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := R) (1 ⊗ₜ[R] f) =
      cotangentLinearEquiv (R := R) (A := A) (B := R) f := by
  ext a
  apply (Bialgebra.CounitAlgebra.algEquivSelf R A R).injective
  rw [tangentScalarExtensionEquiv_tmul, TauCeti.algEquivSelf_derivation_smul_apply,
    one_mul, Algebra.ofId_self, mapValue_id, LinearMap.id_apply]

/-- Scalar extension of tangent vectors is the map `dualTensorHom` from the extended cotangent
dual to the linear maps on the cotangent space. -/
lemma tangentScalarExtensionEquiv_eq_dualTensorHom
    (z : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B) z =
      cotangentLinearEquiv (dualTensorHom R (Bialgebra.CotangentSpace R A) B
        (TensorProduct.comm R B _ z)) :=
  -- By definition the equivalence is `comm`, then `dualTensorHomEquiv`, then
  -- `cotangentLinearEquiv`; both definitions are unfolded here.
  congrArg cotangentLinearEquiv
    (LinearMap.congr_fun (toLinearMap_dualTensorHomEquiv ..) (TensorProduct.comm R B _ z))

/-- For a linear map `s` of cotangent spaces, the scalar extension of the transpose of `s` is
composition with `s` on tangent vectors, seen as linear maps on the cotangent spaces. -/
theorem _root_.LinearMap.tangentScalarExtensionEquiv_baseChange_dualMap {A' : Type*} [CommRing A']
    [Bialgebra R A'] [Module.Finite R (Bialgebra.CotangentSpace R A')]
    [Module.Projective R (Bialgebra.CotangentSpace R A')]
    (s : Bialgebra.CotangentSpace R A' →ₗ[R] Bialgebra.CotangentSpace R A)
    (z : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A)) :
    tangentScalarExtensionEquiv (R := R) (A := A') (B := B) (s.dualMap.baseChange B z) =
      cotangentLinearEquiv (cotangentLinearEquiv.symm
        (tangentScalarExtensionEquiv (R := R) (A := A) (B := B) z) ∘ₗ s) := by
  rw [tangentScalarExtensionEquiv_eq_dualTensorHom, tangentScalarExtensionEquiv_eq_dualTensorHom,
    LinearEquiv.symm_apply_apply, LinearMap.baseChange_eq_lTensor, ← LinearMap.rTensor_comm]
  have h := LinearMap.congr_fun (dualTensorHom_comp_rTensor_dualMap (P := B) s)
    (TensorProduct.comm R B _ z)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lcomp_apply'] at h
  rw [h]

/-- Scalar extension of tangent vectors intertwines the differential of `φ : A →ₐc[R] A'` on
cotangent duals with precomposition of `B`-valued derivations. -/
lemma tangentScalarExtensionEquiv_lTensor_dualCotangentMap {A' : Type*} [CommRing A']
    [Bialgebra R A'] [Module.Finite R (Bialgebra.CotangentSpace R A')]
    [Module.Projective R (Bialgebra.CotangentSpace R A')] (φ : A →ₐc[R] A')
    (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R A')) :
    tangentScalarExtensionEquiv (R := R) (A := A) (B := B)
        (LinearMap.lTensor B (dualCotangentMap φ) x) =
      derivationComp (B := B) φ
        (tangentScalarExtensionEquiv (R := R) (A := A') (B := B) x) := by
  rw [dualCotangentMap_eq_dualMap, ← LinearMap.baseChange_eq_lTensor,
    LinearMap.tangentScalarExtensionEquiv_baseChange_dualMap]
  rw [cotangentLinearEquiv_comp_cotangentSpaceMap, LinearEquiv.apply_symm_apply]

variable (B) in
/-- If the cotangent spaces of `A` and `A'` are finite projective and the differential of `φ` is
bijective on `R`-valued tangent vectors, then it is bijective on tangent vectors with values in
every `R`-algebra `B`. -/
theorem _root_.BialgHom.derivationComp_bijective_of_dualCotangentMap_bijective {A' : Type*}
    [CommRing A'] [Bialgebra R A'] [Module.Finite R (Bialgebra.CotangentSpace R A')]
    [Module.Projective R (Bialgebra.CotangentSpace R A')] {φ : A →ₐc[R] A'}
    (hφ : Function.Bijective (dualCotangentMap φ)) :
    Function.Bijective (derivationComp (B := B) φ) := by
  have h : Function.Bijective ((dualCotangentMap φ).lTensor B) :=
    ((LinearEquiv.ofBijective _ hφ).lTensor B).bijective
  have he : derivationComp (B := B) φ ∘ tangentScalarExtensionEquiv =
      tangentScalarExtensionEquiv ∘ (dualCotangentMap φ).lTensor B := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply,
      tangentScalarExtensionEquiv_lTensor_dualCotangentMap]
  rw [← Function.Bijective.of_comp_iff _ (tangentScalarExtensionEquiv (R := R)).bijective, he]
  exact tangentScalarExtensionEquiv.bijective.comp h

open TrivSqZeroExt WithConv in
/-- Extracting the infinitesimal coefficient after scalar extension to the dual numbers: the
coefficient of the cotangent-linear equivalence agrees with the infinitesimal part of the
scalar-extended tangent vector. -/
theorem algEquivSelf_cotangentLinearEquiv_rTensor_sndHom
    (z : DualNumber (Bialgebra.CounitAlgebra R A R) ⊗[R]
      Module.Dual R (Bialgebra.CotangentSpace R A)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf R A R
        (cotangentLinearEquiv (B := R)
          (TensorProduct.lid R (Module.Dual R (Bialgebra.CotangentSpace R A))
            (LinearMap.rTensor (Module.Dual R (Bialgebra.CotangentSpace R A))
              ((Bialgebra.CounitAlgebra.algEquivSelf R A R).toLinearMap ∘ₗ
                (sndHom (Bialgebra.CounitAlgebra R A R)
                  (Bialgebra.CounitAlgebra R A R)).restrictScalars R) z)) a) =
      Bialgebra.CounitAlgebra.algEquivSelf R A R
        ((Bialgebra.CounitAlgebra.algEquivSelf R A (DualNumber (Bialgebra.CounitAlgebra R A R))
          (tangentScalarExtensionEquiv (R := R) (A := A)
            (B := DualNumber (Bialgebra.CounitAlgebra R A R)) z a)).snd) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, add_apply, snd_add, hz, hw]
  | tmul c y =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      algEquivSelf_cotangentLinearEquiv_apply,
      algEquivSelf_tangentScalarExtensionEquiv_tmul_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp only [algebraMap_eq_inl', snd_mul, snd_inl, fst_inl,
      op_smul_eq_smul, smul_eq_mul]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      LinearMap.restrictScalars_apply, sndHom_apply]
    -- The coefficient synonym carries the same ring operations, with transported instances.
    erw [mul_zero, zero_add, map_mul]
    rw [AlgEquiv.commutes]
    exact mul_comm _ _

end ScalarExtension

end Derivation
