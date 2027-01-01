/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants.Hom
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Hom
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Acceptable
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Length

/-!
# Iwahori–Weyl groups and acceptable Newton points along a morphism of root data

Let `f : P.Hom Q` be a morphism of root data which carries the simple roots of a base `b` to those
of a base `c`. For example, `Q` is the root datum of `G'` and `P` that of `G`, for a central
extension `G' → G` of unramified reductive groups; or `Q` is the root datum of `G` and `P` that of
its adjoint group. The map `N₂ ⋊ W(Q) → N ⋊ W(P)` of Iwahori–Weyl groups
(`RootPairing.Hom.extendedAffineWeylGroupMap`) preserves lengths. Let `τ` and `σ` be endomorphisms
of `N₂ ⋊ W(Q)` and `N ⋊ W(P)` which this map intertwines. Then it also preserves and reflects
straightness, for `τ` and `σ`. The extension to `ℚ` of the map of cocharacters sends the dominant
Newton point of `w` to that of its image, if some twisted norm of `w` with an admissible exponent is
a translation.

Let moreover a compact group `Γ` act smoothly on `P` and `Q` through the powers of an element `φ`,
let the map of cocharacters be equivariant, and let `τ` and `σ` act on translation parts modulo the
coroot lattices as `φ`, with all elements periodic. This holds for the actions of Frobenius for
inner forms. Let `y` be a cocharacter of `Q`, with image `f(y)` in `P`. The main result says that
the acceptable Newton points for `y` and for `f(y)` then correspond bijectively. So they can be
computed after the passage to the adjoint group, or to an extension with simply connected derived
group. The map of cocharacters need be neither injective nor surjective. For the surjectivity one
lifts an element `g` of `N ⋊ W(P)` whose Kottwitz class is that of `f(y)`. The translation part of
`g` itself need not come from `Q`, but that of a suitable `σ`-conjugate of `g` does.

## Main results

* `RootPairing.Hom.extendedAffineWeylGroupMap_comp_eq`: the map of Iwahori–Weyl groups intertwines
  the conjugations by automorphisms of `Q` and `P` which are compatible with `f`.
* `RootPairing.Hom.iwahoriWeylLength_extendedAffineWeylGroupMap`: lengths are preserved.
* `RootPairing.Hom.isStraight_extendedAffineWeylGroupMap_iff`: straightness is preserved and
  reflected.
* `RootPairing.Hom.baseChange_coweightMap_dominantNewtonPoint` and
  `RootPairing.Hom.baseChange_coweightMap_twistedConjClassesNewtonPoint`: functoriality of the
  dominant Newton point of an element and of a twisted conjugacy class.
* `RootPairing.Hom.exists_forall_exists_extendedAffineWeylGroupMap_eq`: an element whose Kottwitz
  class is that of `f(y)` is `σ`-conjugate to the image of an element with Kottwitz class `y^♯`.
* `RootPairing.Hom.rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff` and
  `RootPairing.Hom.dominantNewtonPoint_extendedAffineWeylGroupMap_eq_hodgeDiamond_iff`: for an
  element with Kottwitz class `y^♯`, the bound `ν ≤ y^◇` on the Newton point, and equality in this
  bound, can be tested on the image.
* `RootPairing.Hom.bijOn_acceptableNewtonPoints`: **the acceptable Newton points for `y` and `f(y)`
  correspond bijectively.**

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5 (the
  set `B(G, μ)` and the adjoint group).
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  Lemma 3.16 (lifting along a z-extension).
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §§2–3 (Newton points and straight elements of Iwahori–Weyl groups).
-/

public section

open Function MonoidHom Representation Set TauCeti TensorProduct

namespace RootPairing.Hom

variable {ι ι₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂} [Finite ι] (f : P.Hom Q)
  {b : P.Base} {c : Q.Base} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {τ : Q.extendedAffineWeylGroup →* Q.extendedAffineWeylGroup}

/-- **The map of Iwahori–Weyl groups intertwines the conjugations by compatible automorphisms**: if
the coweight map intertwines the automorphisms `g'` of `Q` and `g` of `P`, and `τ` and `σ` are the
conjugations by `g'` and `g`, then the map intertwines `τ` and `σ`. -/
theorem extendedAffineWeylGroupMap_comp_eq {g : P.Aut} {g' : Q.Aut}
    (hg : ∀ y, f.coweightMap (g'.coweightEquiv.symm y) = g.coweightEquiv.symm (f.coweightMap y))
    (hσ : ∀ u, σ u = P.conjExtendedAffineWeylGroup g u)
    (hτ : ∀ u, τ u = Q.conjExtendedAffineWeylGroup g' u) :
    f.extendedAffineWeylGroupMap.comp τ = σ.comp f.extendedAffineWeylGroupMap :=
  MonoidHom.ext fun w ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hσ, hτ,
      f.extendedAffineWeylGroupMap_conjExtendedAffineWeylGroup hg]

/-! ### Lengths and straight elements -/

section Length

variable [Finite ι₂] [DecidableEq ι] [DecidableEq ι₂] [P.IsReduced] [Q.IsReduced]
  [Module.Free ℤ N] [Module.Finite ℤ N] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
  [Fintype P.rationalRootSystem.Component] [Fintype Q.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] [DecidableEq Q.rationalRootSystem.Component]

/-- **The map of Iwahori–Weyl groups preserves the length**, if `f` carries simple roots to simple
roots. -/
theorem iwahoriWeylLength_extendedAffineWeylGroupMap
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (w : Q.extendedAffineWeylGroup) :
    b.iwahoriWeylLength (f.extendedAffineWeylGroupMap w) = c.iwahoriWeylLength w := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι₂
  have hpos {i : ι} (hi : b.IsPos i) : c.IsPos (f.indexEquiv i) := by
    refine hi.induction_on_add (p := fun i ↦ c.IsPos (f.indexEquiv i))
      (fun j hj ↦ Base.isPos_of_mem_support (hbase j hj)) fun i j k hk h hj ↦ ?_
    refine h.add (Base.isPos_of_mem_support (hbase j hj)) ?_
    rw [← root_weightMap_apply, hk, map_add, root_weightMap_apply, root_weightMap_apply]
  have hpos' (i : ι) : c.IsPos (f.indexEquiv i) ↔ b.IsPos i := by
    refine ⟨fun hi ↦ by_contra fun hi' ↦ ?_, hpos⟩
    have hneg := hpos ((Base.IsPos.neg_iff_not b i).mpr hi')
    rw [indexNeg_neg, indexEquiv_reflectionPerm, ← indexNeg_neg, Base.IsPos.neg_iff_not] at hneg
    exact hneg hi
  rw [b.iwahoriWeylLength_eq_sum_toNat _
      (P.root'_linear_extendedAffineWeylGroup (f.extendedAffineWeylGroupMap w)),
    c.iwahoriWeylLength_eq_sum_toNat _ (Q.root'_linear_extendedAffineWeylGroup w)]
  refine Fintype.sum_equiv f.indexEquiv _ _ fun i ↦ ?_
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm
    (P.extendedAffineWeylGroupToWeylGroup (f.extendedAffineWeylGroupMap w))).surjective i
  rw [extendedAffineWeylGroupMap_apply_zero, root'_coweightMap, _root_.Equiv.symm_apply_apply,
    ← hpos' j, ← hpos', f.indexEquiv_weylGroupToPerm_extendedAffineWeylGroupMap,
    _root_.Equiv.symm_apply_apply]

/-- **Straightness is preserved and reflected.** Let `f` carry simple roots to simple roots, and let
the map of Iwahori–Weyl groups intertwine `τ` and `σ`. Then `w` is straight for `τ` exactly when its
image is straight for `σ`. -/
theorem isStraight_extendedAffineWeylGroupMap_iff
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (hστ : ∀ w, f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w))
    {w : Q.extendedAffineWeylGroup} :
    σ.IsStraight b.iwahoriWeylLength (f.extendedAffineWeylGroupMap w) ↔
      τ.IsStraight c.iwahoriWeylLength w := by
  simp only [isStraight_iff, ← map_twistedNorm _ hστ,
    f.iwahoriWeylLength_extendedAffineWeylGroupMap hbase]

end Length

/-! ### Newton points -/

/-- If a twisted norm of `w` with an admissible exponent is the translation by `y`, then the twisted
norm of the image of `w` with the same exponent is the translation by the image of `y`. -/
theorem isNormTranslation_extendedAffineWeylGroupMap
    (hστ : ∀ w, f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w))
    {w : Q.extendedAffineWeylGroup} {n : ℕ} {y : N₂}
    (h : Q.extendedAffineWeylGroup.subtype.IsNormTranslation τ w n y) :
    P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (f.extendedAffineWeylGroupMap w) n
      (f.coweightMap y) where
  ne_zero := h.ne_zero
  isPeriodicPt := h.isPeriodicPt.map hστ
  map_twistedNorm_eq := by
    rw [← map_twistedNorm _ hστ, twistedNorm_eq_cocharacterTranslation h]
    simp

variable [Finite ι₂] [P.flip.IsReduced] [Q.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Module.Free ℤ M₂] [Module.Finite ℤ M₂]

/-- **Functoriality of the dominant Newton point.** Let `f` carry simple roots to simple roots, and
let the map of Iwahori–Weyl groups intertwine `τ` and `σ`. If some twisted norm of `w` with an
admissible exponent is a translation, the extension to `ℚ` of the coweight map sends the dominant
Newton point of `w` to that of its image. -/
theorem baseChange_coweightMap_dominantNewtonPoint
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (hστ : ∀ w, f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w))
    {w : Q.extendedAffineWeylGroup}
    (hw : ∃ n y, Q.extendedAffineWeylGroup.subtype.IsNormTranslation τ w n y) :
    f.coweightMap.baseChange ℚ (c.dominantNewtonPoint τ w) =
      b.dominantNewtonPoint σ (f.extendedAffineWeylGroupMap w) := by
  obtain ⟨n, y, h⟩ := hw
  have hdom := f.flip.weightMap_dominantRepresentative (b := c.flip) (c := b.flip)
    (by simpa using hbase) y
  rw [flip_weightMap] at hdom
  rw [c.dominantNewtonPoint_eq_tmul h, LinearMap.baseChange_tmul, hdom,
    b.dominantNewtonPoint_eq_tmul (f.isNormTranslation_extendedAffineWeylGroupMap hστ h)]

/-- **Functoriality of the dominant Newton point of a twisted conjugacy class.** Let `f` carry
simple roots to simple roots, and let the map of Iwahori–Weyl groups intertwine `τ` and `σ`. If all
elements are periodic under `τ` and `σ`, the extension to `ℚ` of the coweight map sends the dominant
Newton point of a `τ`-conjugacy class to that of its image. -/
theorem baseChange_coweightMap_twistedConjClassesNewtonPoint
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (hστ : f.extendedAffineWeylGroupMap.comp τ = σ.comp f.extendedAffineWeylGroupMap)
    (hσ : ∀ g, g ∈ periodicPts σ) (hτ : ∀ w, w ∈ periodicPts τ) (C : τ.TwistedConjClasses) :
    f.coweightMap.baseChange ℚ (c.twistedConjClassesNewtonPoint hτ C) =
      b.twistedConjClassesNewtonPoint hσ (TwistedConjClasses.map _ hστ C) := by
  cases nonempty_fintype ι₂
  have := Q.finite_weylGroup_of_isAnisotropic
  obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective τ C
  rw [TwistedConjClasses.map_mk, Base.twistedConjClassesNewtonPoint_mk,
    Base.twistedConjClassesNewtonPoint_mk,
    f.baseChange_coweightMap_dominantNewtonPoint hbase (DFunLike.congr_fun hστ)
      (exists_isNormTranslation (hτ w))]

/-! ### Lifting an element with a given Kottwitz class -/

omit [Finite ι₂] [P.flip.IsReduced] [Q.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Module.Free ℤ M₂] [Module.Finite ℤ M₂] in
/-- **Lifting up to `σ`-conjugacy.** Let `Γ` act through the powers of `φ`, and let `σ` act on
translation parts modulo the coroot lattice as `φ`. Let the Kottwitz class of `g` be that of `f(y)`
for a cocharacter `y` of `Q`. Then there is a cocharacter `z` of `P` such that for every `u` with
translation part `z` modulo the coroot lattice, the `σ`-conjugate `u g σ(u)⁻¹` is the image of an
element of `N₂ ⋊ W(Q)` with translation part `y` modulo the coroot lattice. The coweight map need
not be surjective. -/
theorem exists_forall_exists_extendedAffineWeylGroupMap_eq {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
    {φ : Γ} (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ g, (σ g).val 0 - (μ φ).coweightEquiv.symm (g.val 0) ∈ P.corootSpan ℤ)
    {g : P.extendedAffineWeylGroup} {y : N₂}
    (hg : P.hodgeSharp μ (g.val 0) = P.hodgeSharp μ (f.coweightMap y)) :
    ∃ z, ∀ u : P.extendedAffineWeylGroup, u.val 0 - z ∈ P.corootSpan ℤ →
      ∃ w, f.extendedAffineWeylGroupMap w = u * g * (σ u)⁻¹ ∧ w.val 0 - y ∈ Q.corootSpan ℤ := by
  obtain ⟨z, hz⟩ := (P.hodgeSharp_eq_hodgeSharp_iff_exists_mem_corootSpan μ hφ).mp hg
  refine ⟨z, fun u hu ↦ ?_⟩
  -- The translation part of `u g σ(u)⁻¹` agrees with `f y` modulo the coroot lattice of `P`.
  have hmul (v w : P.extendedAffineWeylGroup) :
      (v * w).val 0 - (v.val 0 + w.val 0) ∈ P.corootSpan ℤ := by
    have h := map_mul P.extendedAffineWeylGroupToQuotient v w
    simpa only [extendedAffineWeylGroupToQuotient_apply, ← ofAdd_add, ← Submodule.Quotient.mk_add,
      Multiplicative.ofAdd.injective.eq_iff, Submodule.Quotient.eq, Submodule.mem_comap, map_sub,
      map_add, Submodule.subtype_apply] using h
  have hu' : (μ φ).coweightEquiv.symm (u.val 0 - z) ∈ P.corootSpan ℤ :=
    (μ φ).coweightEquiv_symm_apply_mem_corootSpan hu
  have hspan : (u * g * (σ u)⁻¹).val 0 - f.coweightMap y ∈ P.corootSpan ℤ := by
    have h := hmul (u * g * (σ u)⁻¹) (σ u)
    rw [inv_mul_cancel_right] at h
    rw [map_sub] at hu'
    convert add_mem (add_mem (sub_mem (hmul u g) h) hz) (sub_mem hu (add_mem hu' (hσ u))) using 1
    abel
  obtain ⟨q, hq, hqy⟩ : ∃ q ∈ Q.corootSpan ℤ, f.coweightMap q =
      (u * g * (σ u)⁻¹).val 0 - f.coweightMap y := by
    have hle : P.corootSpan ℤ ≤ (Q.corootSpan ℤ).map f.coweightMap := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨Q.coroot (f.indexEquiv i), Submodule.subset_span ⟨_, rfl⟩,
        by simp [coroot_coweightMap_apply]⟩
    exact hle hspan
  obtain ⟨w, hw, hwq⟩ := (f.existsUnique_extendedAffineWeylGroupMap_eq
    (g := u * g * (σ u)⁻¹) (y := q + y) (by rw [map_add, hqy, sub_add_cancel])).exists
  exact ⟨w, hw, by rwa [hwq, add_sub_cancel_right]⟩

/-! ### Acceptable Newton points -/

section Acceptable

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut} [IsSmooth (P.dualGaloisRepresentation μ)]
  [IsSmooth (Q.dualGaloisRepresentation μ')] {φ : Γ}
  (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
    P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)
  (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
  (hφ' : ∀ γ, μ' γ ∈ Subgroup.zpowers (μ' φ))
  (hτ : ∀ w, (τ w).val 0 - (μ' φ).coweightEquiv.symm (w.val 0) ∈ Q.corootSpan ℤ)
  (hστ : ∀ w, f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w))

include hf hbase hφ' hτ hστ in
/-- **The bound on the Newton point is preserved and reflected.** Suppose that `w` has the Kottwitz
class `y^♯`, and that some twisted norm of `w` with an admissible exponent is a translation. The
dominant Newton point of `w` is at most `y^◇` exactly when that of its image is at most `f(y)^◇`.
Here `f` carries simple roots to simple roots and the coweight map is equivariant for the actions of
`Γ`, which acts on `Q` through the powers of `φ`. The endomorphism `τ` acts on translation parts
modulo the coroot lattice as `φ`, for example as the Frobenius of an inner form, and `σ` is
compatible with `τ`. -/
theorem rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff
    {w : Q.extendedAffineWeylGroup} {y : N₂}
    (hw : ∃ n z, Q.extendedAffineWeylGroup.subtype.IsNormTranslation τ w n z)
    (hκ : Q.hodgeSharp μ' (w.val 0) = Q.hodgeSharp μ' y) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ)
        (b.dominantNewtonPoint σ (f.extendedAffineWeylGroupMap w))
        (b.hodgeDiamond μ (f.coweightMap y)) ↔
      (Q.flip.baseChange ℚ).rootConeLE (c.flip.baseChange ℚ) (c.dominantNewtonPoint τ w)
        (c.hodgeDiamond μ' y) := by
  rw [← f.baseChange_coweightMap_dominantNewtonPoint hbase hστ hw,
    ← f.baseChange_coweightMap_hodgeDiamond hf hbase]
  refine f.rootConeLE_baseChange_coweightMap_iff hbase ?_
  -- The images of both vectors in `ℚ ⊗ π₁(Q)` are fixed by `Γ`.
  refine (Q.baseChange_hodgeSharp_eq_zero_iff_mem_rootSpan μ' ?_).mp ?_
  · rw [map_sub, c.baseChange_mkQ_hodgeDiamond]
    exact sub_mem (coinvariantsAverage_mem_invariants _ _ _)
      (c.baseChange_mkQ_dominantNewtonPoint_mem_invariants hφ' hτ hw)
  · rw [map_sub, c.baseChange_hodgeSharp_dominantNewtonPoint
      (fun u ↦ extendedAffineWeylGroupToCoinvariants_map_of_sub_mem (hτ u)) hw, hκ,
      c.baseChange_hodgeSharp_hodgeDiamond, sub_self]

include hf hbase hφ' hτ hστ in
/-- **Equality in the bound is preserved and reflected.** Suppose that `w` has the Kottwitz class
`y^♯`. Its dominant Newton point is `y^◇` exactly when the dominant Newton point of its image is
`f(y)^◇`. The assumptions are those of
`RootPairing.Hom.rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff`. -/
theorem dominantNewtonPoint_extendedAffineWeylGroupMap_eq_hodgeDiamond_iff
    {w : Q.extendedAffineWeylGroup} {y : N₂}
    (hw : ∃ n z, Q.extendedAffineWeylGroup.subtype.IsNormTranslation τ w n z)
    (hκ : Q.hodgeSharp μ' (w.val 0) = Q.hodgeSharp μ' y) :
    b.dominantNewtonPoint σ (f.extendedAffineWeylGroupMap w) =
        b.hodgeDiamond μ (f.coweightMap y) ↔
      c.dominantNewtonPoint τ w = c.hodgeDiamond μ' y := by
  have hν := f.baseChange_coweightMap_dominantNewtonPoint hbase hστ hw
  have hy := f.baseChange_coweightMap_hodgeDiamond hf hbase y
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [← hν, heq, hy]⟩
  have hle := (f.rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff hf hbase hφ' hτ hστ
    hw hκ).mp (heq ▸ rootConeLE_refl _ _ _)
  refine (Q.flip.baseChange ℚ).rootConeLE_antisymm _ hle
    ((f.rootConeLE_baseChange_coweightMap_iff hbase
      (sub_mem_comm_iff.mp (sub_mem_rootSpan_of_rootConeLE _ _ hle))).mp ?_)
  rw [hν, heq, hy]
  exact rootConeLE_refl _ _ _

include hf hbase hφ' hτ hστ in
/-- **Acceptable Newton points do not change along a morphism of root data.** The extension to `ℚ`
of the coweight map is a bijection from the acceptable Newton points for a cocharacter `y` of `Q` to
those for its image in `P`. Here `f` carries simple roots to simple roots and the coweight map is
equivariant for the actions of `Γ`, which acts on `P` and `Q` through the powers of `φ`. Moreover
`σ` and `τ` are compatible, they act on translation parts modulo the coroot lattices as `φ`, and all
elements are periodic under them, as for the actions of Frobenius for inner forms. The coweight map
need be neither injective nor surjective. -/
theorem bijOn_acceptableNewtonPoints (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ g, (σ g).val 0 - (μ φ).coweightEquiv.symm (g.val 0) ∈ P.corootSpan ℤ)
    (hσp : ∀ g, g ∈ periodicPts σ) (hτp : ∀ w, w ∈ periodicPts τ) (y : N₂) :
    BijOn (f.coweightMap.baseChange ℚ) (c.acceptableNewtonPoints μ' τ y)
      (b.acceptableNewtonPoints μ σ (f.coweightMap y)) := by
  cases nonempty_fintype ι₂
  have := Q.finite_weylGroup_of_isAnisotropic
  have hnorm (w) := exists_isNormTranslation (hτp w)
  have hle (w : Q.extendedAffineWeylGroup) (hκ : Q.hodgeSharp μ' (w.val 0) = Q.hodgeSharp μ' y) :=
    f.rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff hf hbase hφ' hτ hστ (hnorm w) hκ
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hν, w, hw, rfl⟩ := Base.mem_acceptableNewtonPoints.mp hν
    rw [f.baseChange_coweightMap_dominantNewtonPoint hbase hστ (hnorm w)]
    refine Base.mem_acceptableNewtonPoints.mpr
      ⟨(hle w hw).mpr hν, f.extendedAffineWeylGroupMap w, ?_, rfl⟩
    rw [extendedAffineWeylGroupMap_apply_zero]
    exact f.hodgeSharp_coweightMap_eq_of_hodgeSharp_eq hf hw
  · intro ν hν ν' hν' heq
    replace hν := (Base.mem_acceptableNewtonPoints.mp hν).1
    replace hν' := (Base.mem_acceptableNewtonPoints.mp hν').1
    have hspan : ν' - ν ∈ (Q.flip.baseChange ℚ).rootSpan ℚ := by
      rw [← sub_sub_sub_cancel_left _ _ (c.hodgeDiamond μ' y)]
      exact sub_mem (sub_mem_rootSpan_of_rootConeLE _ _ hν) (sub_mem_rootSpan_of_rootConeLE _ _ hν')
    -- Both vectors are comparable with each other, as their images agree.
    exact (Q.flip.baseChange ℚ).rootConeLE_antisymm (c.flip.baseChange ℚ)
      ((f.rootConeLE_baseChange_coweightMap_iff hbase hspan).mp (heq ▸ rootConeLE_refl _ _ _))
      ((f.rootConeLE_baseChange_coweightMap_iff hbase (sub_mem_comm_iff.mp hspan)).mp
        (heq ▸ rootConeLE_refl _ _ _))
  · intro ν hν
    obtain ⟨hν, g, hg, rfl⟩ := Base.mem_acceptableNewtonPoints.mp hν
    obtain ⟨z, hz⟩ := f.exists_forall_exists_extendedAffineWeylGroupMap_eq hφ hσ hg
    obtain ⟨w, hw, hwy⟩ := hz (P.cocharacterTranslation (.ofAdd z)) (by simp)
    have hκ := Q.hodgeSharp_eq_of_sub_mem_corootSpan μ' hwy
    have hwg : b.dominantNewtonPoint σ (f.extendedAffineWeylGroupMap w) =
        b.dominantNewtonPoint σ g := by
      rw [hw, b.dominantNewtonPoint_mul_mul_inv _ (hσp _)]
    rw [← hwg] at hν ⊢
    exact ⟨c.dominantNewtonPoint τ w,
      Base.mem_acceptableNewtonPoints.mpr ⟨(hle w hκ).mp hν, w, hκ, rfl⟩,
      f.baseChange_coweightMap_dominantNewtonPoint hbase hστ (hnorm w)⟩

end Acceptable

end RootPairing.Hom
