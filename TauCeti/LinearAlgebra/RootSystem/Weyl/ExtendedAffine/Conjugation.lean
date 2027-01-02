/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
public import TauCeti.LinearAlgebra.RootSystem.Neg
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Based.Aut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Alcove

/-!
# Based automorphisms acting on `Ω` by conjugation

Let `P` be a root pairing with coweight space `N`, coweight lattice `P∨` and coroot lattice `Q∨`.
An automorphism `g` of `P` acts on `N` by the contragredient `g.coweightEquiv.symm` of its action
on weights (`RootPairing.coweightAffineHom`), preserving `P∨` and `Q∨` and inducing an action on
`P∨ / Q∨` (`RootPairing.coweightQuotientHom`). It normalizes the extended affine Weyl group
`W_ext = P∨ ⋊ W`: conjugation by `g` carries the coreflection in `αᵢ^∨` to the coreflection in
`α_{g i}^∨`, and the translation by `λ` to the translation by `g λ`.

Now let `b` be a base of a finite, reduced, irreducible, crystallographic pairing. A based
automorphism `δ` permutes the simple roots and fixes the highest root `θ`
(`RootPairing.Base.indexEquiv_highestRoot`), so it preserves the fundamental alcove

`A = {x | αᵢ(x) > 0 for every simple root αᵢ, and θ(x) < 1}`,

and hence normalizes its stabilizer `Ω = Stab_{W_ext}(A)`. This gives the conjugation action
`Γ_root → Aut(Ω)`, `δ • ω = δ ω δ⁻¹` (`RootPairing.Base.conjFundamentalAlcoveStabilizer`), the
action that enters the semidirect product `Ω ⋊ Γ_root`. Since `δ` is linear, the translation part
of `δ ω δ⁻¹` is `δ (ω 0)`, so the map `Ω → P∨ / Q∨` sending `ω` to the class of `ω 0` (an
isomorphism over an archimedean field, `RootPairing.fundamentalAlcoveStabilizerEquivQuotient`)
intertwines the conjugation action with the action of `Γ_root` on `P∨ / Q∨`
(`RootPairing.fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer`).

## Main definitions

* `RootPairing.conjExtendedAffineWeylGroup`: the action of the automorphisms of `P` on the
  extended affine Weyl group by conjugation.
* `RootPairing.Base.conjFundamentalAlcoveStabilizer`: the action of the based automorphisms on
  `Ω` by conjugation.

## Main results

* `RootPairing.coweightAffineHom_mem_extendedAffineWeylGroup`: the extended affine Weyl group
  contains the Weyl group, acting on the coweight space.
* `RootPairing.coweightAffineHom_mul_constVAdd_mul_mem_extendedAffineWeylGroup_iff`: for `x` and `y`
  in the Weyl group, `x t_v y` lies in the extended affine Weyl group exactly when `v` lies in the
  coweight lattice.
* `RootPairing.range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup`: the automorphisms
  of `P` normalize the extended affine Weyl group.
* `RootPairing.coweightAffineHom_mul_affineCoreflection_mul_inv`: an automorphism `g` conjugates the
  affine reflection `s_{αᵢ,c}` to `s_{α_{g i},c}`.
* `RootPairing.range_coweightAffineHom_le_normalizer_affineWeylGroup`: the automorphisms of `P`
  normalize the affine Weyl group.
* `RootPairing.mul_mul_inv_mul_inv_mem_affineWeylGroup_subgroupOf`: a twisted conjugate of `w` by an
  element of the affine Weyl group lies in the same coset of the affine Weyl group as `w`.
* `RootPairing.conjExtendedAffineWeylGroup_apply_zero`,
  `RootPairing.coe_conjExtendedAffineWeylGroup_of_eq_constVAdd`: an automorphism `g` acts on
  translation parts by `g`, and carries the translation by `x` to the translation by `g x`;
  `RootPairing.conjExtendedAffineWeylGroup_cocharacterTranslation` is the version for the
  translations of a root datum.
* `RootPairing.coe_conjExtendedAffineWeylGroup_neg_of_eq_mul`: `-1` carries `x t_v y`, for `x` and
  `y` automorphisms of `P`, to `x t_{-v} y`.
* `RootPairing.iterate_eq_conjExtendedAffineWeylGroup_pow`: the iterates of the conjugation by `g`
  are the conjugations by the powers of `g`.
* `RootPairing.mem_periodicPts_of_eq_conjExtendedAffineWeylGroup`: every element of the extended
  affine Weyl group is periodic under conjugation by an automorphism of finite order;
  `RootPairing.mem_periodicPts_conjExtendedAffineWeylGroup` is the case of a finite root system,
  where every automorphism has finite order.
* `RootPairing.twistedNorm_apply_zero_sub_sum_mem_corootSpan`: if `σ` acts on the translation parts
  modulo `ℤΦ^∨` as an automorphism `δ` of `P`, the translation part of the `n`-th twisted norm of
  `w` is, modulo `ℤΦ^∨`, the sum of the translates `δⁱ (w 0)` for `i < n`. This holds in the
  extended affine Weyl group of a root pairing over any commutative ring.
* `RootPairing.twistedNorm_apply_zero`, `RootPairing.twistedNorm_cocharacterTranslation`: the exact
  translation part, if `σ` acts on the translation parts as a linear map, and the twisted norm of a
  translation of a root datum.
* `RootPairing.ncard_separatingAffineRoots_coweightAffineHom`: automorphisms preserve the number of
  affine roots separating two points.
* `RootPairing.image_coweightAffineHom_eq_of_mapsTo`: if every element of a subgroup of
  automorphisms maps a set into itself, then each maps it onto itself.
* `RootPairing.image_coweightAffineHom_fundamentalAlcove`: a based automorphism preserves the
  fundamental alcove; `RootPairing.image_coweightAffineHom_closedFundamentalAlcove` is the version
  for the closed alcove.
* `RootPairing.Base.affineSimpleRoot_map_coweightAffineHom`: a based automorphism permutes the
  affine simple roots.
* `RootPairing.image_coweightAffineHom_neg_fundamentalAlcove`: a based automorphism preserves the
  opposite `-A` of the fundamental alcove.
* `RootPairing.map_basedAut_le_normalizer_fundamentalAlcoveStabilizer`: the based automorphisms
  normalize `Ω`.
* `RootPairing.fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer`: **the map
  `Ω → P∨ / Q∨` is equivariant for the actions of the based automorphisms.**

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.3 and §4 (the group `Ω`,
  its isomorphism with `P(R∨) / Q(R∨)`, and the automorphisms of the extended Dynkin diagram).
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

variable {P} in
/-- **The extended affine Weyl group contains the Weyl group**, acting on the coweight space through
`RootPairing.coweightAffineHom`. -/
theorem coweightAffineHom_mem_extendedAffineWeylGroup {w : P.Aut} (hw : w ∈ P.weylGroup) :
    P.coweightAffineHom w ∈ P.extendedAffineWeylGroup := by
  refine (Subgroup.closure_le (K := P.extendedAffineWeylGroup.comap P.coweightAffineHom)).2 ?_ hw
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, coweightAffineHom_reflection]
  exact P.toAffineEquiv_mem_extendedAffineWeylGroup (Subgroup.subset_closure ⟨i, rfl⟩)

variable {P} in
/-- **An element `x t_v y` with `x` and `y` in the Weyl group lies in the extended affine Weyl group
exactly when its translation part `v` lies in the coweight lattice.** -/
@[simp]
theorem coweightAffineHom_mul_constVAdd_mul_mem_extendedAffineWeylGroup_iff
    {x y : P.weylGroup} {v : N} :
    P.coweightAffineHom x * AffineEquiv.constVAdd R N v * P.coweightAffineHom y ∈
      P.extendedAffineWeylGroup ↔ v ∈ P.coweightLattice := by
  rw [Subgroup.mul_mem_cancel_right _ (coweightAffineHom_mem_extendedAffineWeylGroup y.property),
    Subgroup.mul_mem_cancel_left _ (coweightAffineHom_mem_extendedAffineWeylGroup x.property),
    constVAdd_mem_extendedAffineWeylGroup_iff]

/-! ### Automorphisms normalize the extended affine Weyl group -/

/-- **The automorphisms of a root pairing normalize the extended affine Weyl group** `P∨ ⋊ W`:
conjugation by `g` carries an element with linear part `w` and translation part `f 0` to the
element with linear part `g w g⁻¹` and translation part `g (f 0)`. -/
theorem range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup :
    P.coweightAffineHom.range ≤
      Subgroup.normalizer (P.extendedAffineWeylGroup : Set (N ≃ᵃ[R] N)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨g, rfl⟩ f hf
  rw [mem_extendedAffineWeylGroup_iff] at hf ⊢
  refine ⟨?_, ?_⟩
  · rw [← AffineEquiv.linearHom_apply, map_mul, map_mul, map_inv, AffineEquiv.linearHom_apply,
      AffineEquiv.linearHom_apply, linear_coweightAffineHom]
    exact g.conj_mem_closure_range_coreflection hf.1
  · -- The automorphism `g` acts linearly, so `(g f g⁻¹) 0 = g (f 0)`.
    simp only [AffineEquiv.coe_mul, Function.comp_apply, ← map_inv, coweightAffineHom_apply,
      map_zero]
    exact g.coweightEquiv_symm_apply_mem_coweightLattice hf.2

/-- **An automorphism `g` conjugates the affine reflection `s_{αᵢ,c}` to `s_{α_{g i},c}`.** -/
@[simp]
theorem coweightAffineHom_mul_affineCoreflection_mul_inv (g : P.Aut) (i : ι) (c : R) :
    P.coweightAffineHom g * P.affineCoreflection i c * (P.coweightAffineHom g)⁻¹ =
      P.affineCoreflection (g.indexEquiv i) c := by
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp [affineCoreflection_apply_eq_sub, Equiv.root'_coweightEquiv_symm_apply]

/-- **The automorphisms of a root pairing normalize the affine Weyl group** `Q∨ ⋊ W`, because they
permute the reflections that generate it. -/
theorem range_coweightAffineHom_le_normalizer_affineWeylGroup :
    P.coweightAffineHom.range ≤ Subgroup.normalizer (P.affineWeylGroup : Set (N ≃ᵃ[R] N)) := by
  refine P.affineWeylGroup_def ▸ Subgroup.le_normalizer_closure_iff.mpr ?_
  rintro _ ⟨g, rfl⟩ _ ⟨⟨i, k⟩, rfl⟩
  rw [coweightAffineHom_mul_affineCoreflection_mul_inv]
  exact Subgroup.subset_closure ⟨(_, k), rfl⟩

/-- **The action of the automorphisms of a root pairing on its extended affine Weyl group** by
conjugation, `g • f = g f g⁻¹`, where `g` acts on the coweight space through
`RootPairing.coweightAffineHom`. For the root datum of an unramified reductive group, the action
of Frobenius on the Iwahori–Weyl group is of this form. -/
noncomputable def conjExtendedAffineWeylGroup : P.Aut →* MulAut P.extendedAffineWeylGroup :=
  P.extendedAffineWeylGroup.normalizerMonoidHom.comp
    (P.coweightAffineHom.codRestrict _ fun g ↦
      P.range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup ⟨g, rfl⟩)

/-- An automorphism `g` acts on the extended affine Weyl group by `f ↦ g f g⁻¹`. -/
@[simp]
theorem coe_conjExtendedAffineWeylGroup_apply (g : P.Aut) (f : P.extendedAffineWeylGroup) :
    (P.conjExtendedAffineWeylGroup g f : N ≃ᵃ[R] N) =
      P.coweightAffineHom g * f * (P.coweightAffineHom g)⁻¹ :=
  (rfl)

/-- **Twisted conjugation by the affine Weyl group preserves its cosets.** For `g` in the affine
Weyl group and an automorphism `δ` of the root pairing, the twisted conjugate `g w (δ g δ⁻¹)⁻¹` of
an element `w` of the extended affine Weyl group lies in the same coset of the affine Weyl group as
`w`. -/
theorem mul_mul_inv_mul_inv_mem_affineWeylGroup_subgroupOf (δ : P.Aut)
    {g : P.extendedAffineWeylGroup}
    (hg : g ∈ P.affineWeylGroup.subgroupOf P.extendedAffineWeylGroup)
    (w : P.extendedAffineWeylGroup) :
    g * w * (P.conjExtendedAffineWeylGroup δ g)⁻¹ * w⁻¹ ∈
      P.affineWeylGroup.subgroupOf P.extendedAffineWeylGroup := by
  have h : P.conjExtendedAffineWeylGroup δ g ∈
      P.affineWeylGroup.subgroupOf P.extendedAffineWeylGroup := by
    rw [Subgroup.mem_subgroupOf] at hg ⊢
    rw [coe_conjExtendedAffineWeylGroup_apply]
    exact (Subgroup.mem_normalizer_iff.mp
      (P.range_coweightAffineHom_le_normalizer_affineWeylGroup ⟨δ, rfl⟩) g.val).mp hg
  simpa only [mul_assoc] using mul_mem hg
    (P.normal_affineWeylGroup_subgroupOf_extendedAffineWeylGroup.conj_mem _ (inv_mem h) w)

/-- The element `g f g⁻¹` acts on `g x` as `f` acts on `x`, followed by `g`. -/
theorem conjExtendedAffineWeylGroup_apply_coweightEquiv_symm (g : P.Aut)
    (f : P.extendedAffineWeylGroup) (x : N) :
    (P.conjExtendedAffineWeylGroup g f : N ≃ᵃ[R] N) (g.coweightEquiv.symm x) =
      g.coweightEquiv.symm (f.val x) := by
  simp only [coe_conjExtendedAffineWeylGroup_apply, ← coweightAffineHom_apply,
    AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.inv_def, AffineEquiv.symm_apply_apply]

/-- The translation part of `g f g⁻¹` is the image under `g` of the translation part of `f`. As a
`simp` lemma it applies before the action is unfolded. -/
@[simp↓]
theorem conjExtendedAffineWeylGroup_apply_zero (g : P.Aut) (f : P.extendedAffineWeylGroup) :
    (P.conjExtendedAffineWeylGroup g f : N ≃ᵃ[R] N) 0 = g.coweightEquiv.symm (f.val 0) := by
  simpa using P.conjExtendedAffineWeylGroup_apply_coweightEquiv_symm g f 0

variable {P} in
/-- An automorphism `g` carries the translation by `x` to the translation by `g x`. -/
theorem coe_conjExtendedAffineWeylGroup_of_eq_constVAdd (g : P.Aut) {f : P.extendedAffineWeylGroup}
    {x : N} (hf : f.val = AffineEquiv.constVAdd R N x) :
    (P.conjExtendedAffineWeylGroup g f : N ≃ᵃ[R] N) =
      AffineEquiv.constVAdd R N (g.coweightEquiv.symm x) := by
  rw [coe_conjExtendedAffineWeylGroup_apply, hf, AffineEquiv.mul_constVAdd_mul_inv,
    linear_coweightAffineHom]

/-- An automorphism `g` of a root datum carries the translation by the cocharacter `x` to the
translation by `g x`. -/
@[simp]
theorem conjExtendedAffineWeylGroup_cocharacterTranslation {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (P : RootPairing ι ℤ M N) (g : P.Aut) (x : Multiplicative N) :
    P.conjExtendedAffineWeylGroup g (P.cocharacterTranslation x) =
      P.cocharacterTranslation (.ofAdd (g.coweightEquiv.symm x.toAdd)) :=
  Subtype.ext (by simp)

variable {P} in
/-- **Conjugation by `-1` carries `x t_v y` to `x t_{-v} y`**, for automorphisms `x` and `y` of the
root pairing. -/
theorem coe_conjExtendedAffineWeylGroup_neg_of_eq_mul {f : P.extendedAffineWeylGroup} {x y : P.Aut}
    {v : N} (hf : (f : N ≃ᵃ[R] N) =
      P.coweightAffineHom x * AffineEquiv.constVAdd R N v * P.coweightAffineHom y) :
    (P.conjExtendedAffineWeylGroup (Equiv.neg P) f : N ≃ᵃ[R] N) =
      P.coweightAffineHom x * AffineEquiv.constVAdd R N (-v) * P.coweightAffineHom y := by
  rw [coe_conjExtendedAffineWeylGroup_apply, hf, mul_inv_eq_iff_eq_mul]
  ext z
  simp [add_comm]

variable {P} in
/-- If `σ` is conjugation by the automorphism `g`, its `n`-th iterate is conjugation by `gⁿ`. -/
theorem iterate_eq_conjExtendedAffineWeylGroup_pow
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {g : P.Aut}
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup g f) (n : ℕ) (f : P.extendedAffineWeylGroup) :
    σ^[n] f = P.conjExtendedAffineWeylGroup (g ^ n) f := by
  have h : ⇑σ = (P.conjExtendedAffineWeylGroup g • ·) :=
    funext fun f ↦ (hσ f).trans (MulAut.smul_def _ f).symm
  rw [h, smul_iterate_apply, ← map_pow, MulAut.smul_def]

variable {P} in
/-- If `σ` is conjugation by an automorphism `g` of finite order of the root pairing, every element
of the extended affine Weyl group is periodic under `σ`. -/
theorem mem_periodicPts_of_eq_conjExtendedAffineWeylGroup
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {g : P.Aut} (hg : IsOfFinOrder g)
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup g f) (f : P.extendedAffineWeylGroup) :
    f ∈ Function.periodicPts σ := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  refine Function.mk_mem_periodicPts hn ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_conjExtendedAffineWeylGroup_pow hσ, h,
    map_one, MulAut.one_apply]

/-- Every element of the extended affine Weyl group of a finite root system is periodic under
conjugation by an automorphism. -/
theorem mem_periodicPts_conjExtendedAffineWeylGroup [Finite ι] [P.IsRootSystem] (g : P.Aut)
    (f : P.extendedAffineWeylGroup) :
    f ∈ Function.periodicPts (P.conjExtendedAffineWeylGroup g).toMonoidHom :=
  have := P.finite_aut
  P.mem_periodicPts_of_eq_conjExtendedAffineWeylGroup (isOfFinOrder_of_finite g) (fun _ ↦ rfl) f

variable {P} in
/-- **The translation part of a twisted norm.** If `σ` acts on the translation parts modulo the
coroot lattice as `δ`, the translation part of `w · σ w ⋯ σ^(n-1) w` is, modulo the coroot lattice,
the sum of the translates `δⁱ (w 0)` for `i < n`. The assumption holds for conjugation by `δ`, and
for the action of Frobenius for an inner form
(`RootPairing.IsInnerFrobenius.map_apply_zero_sub_mem_corootSpan`). -/
theorem twistedNorm_apply_zero_sub_sum_mem_corootSpan
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {δ : P.Aut}
    (hσ : ∀ f, (σ f).val 0 - δ.coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ)
    (w : P.extendedAffineWeylGroup) (n : ℕ) :
    (σ.twistedNorm n w).val 0 -
      ∑ i ∈ Finset.range n, ((δ.coweightEquiv.symm : N →ₗ[R] N) ^ i) (w.val 0) ∈
        P.corootSpan ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    set S := ∑ i ∈ Finset.range n, ((δ.coweightEquiv.symm : N →ₗ[R] N) ^ i) (w.val 0)
    set u := (σ (σ.twistedNorm n w)).val 0
    have hu : (σ.twistedNorm (n + 1) w).val 0 = w.val.linear u + w.val 0 := by
      rw [MonoidHom.twistedNorm_succ, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply,
        AffineEquiv.apply_eq_linear_add]
    have hS : ∑ i ∈ Finset.range (n + 1), ((δ.coweightEquiv.symm : N →ₗ[R] N) ^ i) (w.val 0) =
        δ.coweightEquiv.symm S + w.val 0 := by
      simp [Finset.sum_range_succ', S, pow_succ']
    have h1 := P.sub_mem_corootSpan_of_mem_closure_range_coreflection
      (P.mem_extendedAffineWeylGroup_iff.mp w.property).1 (x := u)
      (P.mem_extendedAffineWeylGroup_iff.mp (σ (σ.twistedNorm n w)).property).2
    have h2 := δ.coweightEquiv_symm_apply_mem_corootSpan ih
    rw [hu, hS]
    convert add_mem (add_mem h1 (hσ (σ.twistedNorm n w))) h2 using 1
    rw [map_sub]
    abel

variable {P} in
/-- **The translation part of a twisted norm**, exactly: if `σ` acts on all translation parts as the
linear map `T`, such as an automorphism of `P`, the translation part of `w · σ w ⋯ σ^(n-1) w` is the
sum of the `(w₀ T)ⁱ (w 0)` for `i < n`, where `w₀` is the linear part of `w`. -/
theorem twistedNorm_apply_zero {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
    {T : N →ₗ[R] N} (hσ : ∀ f, (σ f).val 0 = T (f.val 0)) (w : P.extendedAffineWeylGroup) (n : ℕ) :
    (σ.twistedNorm n w).val 0 =
      ∑ i ∈ Finset.range n, ((w.val.linear.toLinearMap ∘ₗ T) ^ i) (w.val 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.apply_eq_linear_add, hσ, ih]
    simp [Finset.sum_range_succ', pow_succ']

/-- **The twisted norm of a translation.** If `σ` carries the translation by each `y` to the
translation by `T y`, for a linear map `T`, the `n`-th twisted norm of the translation by `x` is the
translation by the sum of the `Tⁱ x` for `i < n`. For conjugation by an automorphism of a root datum
the assumption is `RootPairing.conjExtendedAffineWeylGroup_cocharacterTranslation`. -/
theorem twistedNorm_cocharacterTranslation {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
    {T : N →ₗ[ℤ] N}
    (hσ : ∀ y, σ (P.cocharacterTranslation (.ofAdd y)) = P.cocharacterTranslation (.ofAdd (T y)))
    (n : ℕ) (x : N) :
    σ.twistedNorm n (P.cocharacterTranslation (.ofAdd x)) =
      P.cocharacterTranslation (.ofAdd (∑ i ∈ Finset.range n, (T ^ i) x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ, ih, hσ, ← map_mul, ← ofAdd_add]
    simp [Finset.sum_range_succ', pow_succ', add_comm]

/-- If every element of a subgroup `H` of automorphisms maps `s` into itself, then each element of
`H` maps `s` onto itself, since its inverse lies in `H` too. -/
theorem image_coweightAffineHom_eq_of_mapsTo {H : Subgroup P.Aut} {s : Set N}
    (hs : ∀ g ∈ H, MapsTo (P.coweightAffineHom g) s s) {g : P.Aut} (hg : g ∈ H) :
    P.coweightAffineHom g '' s = s := by
  refine (hs g hg).image_subset.antisymm fun y hy ↦
    ⟨P.coweightAffineHom g⁻¹ y, hs _ (inv_mem hg) hy, ?_⟩
  rw [map_inv, AffineEquiv.inv_def]
  exact AffineEquiv.apply_symm_apply _ y

/-- **Automorphisms preserve the number of affine roots separating two points**: `g` carries the
affine root `αⱼ - k` to `α_{g j} - k`. -/
theorem ncard_separatingAffineRoots_coweightAffineHom [Preorder R] (g : P.Aut) (x y : N) :
    (P.separatingAffineRoots (P.coweightAffineHom g x) (P.coweightAffineHom g y)).ncard =
      (P.separatingAffineRoots x y).ncard := by
  have h : P.separatingAffineRoots (P.coweightAffineHom g x) (P.coweightAffineHom g y) =
      (g.indexEquiv.symm.prodCongr (.refl ℤ)) ⁻¹' P.separatingAffineRoots x y := by
    ext p
    simp [Equiv.root'_coweightEquiv_symm_apply]
  rw [h, ncard_preimage_of_injective_subset_range (_root_.Equiv.injective _) (by simp)]

/-! ### Based automorphisms normalize `Ω` -/

section Alcove

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R] [IsDomain R] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {P} {b : P.Base}

omit [Preorder R] in
/-- A based automorphism permutes the simple roots and fixes the highest root. -/
private lemma indexEquiv_symm_highestRoot_and_mem_support {g : P.Aut} (hg : g ∈ b.basedAut) :
    g.indexEquiv.symm b.highestRoot = b.highestRoot ∧
      ∀ i ∈ b.support, g.indexEquiv.symm i ∈ b.support := by
  refine ⟨g.indexEquiv.symm_apply_eq.mpr
    (b.indexEquiv_highestRoot g (Base.mem_basedAut_iff_forall_mem_support.mp hg)).symm,
      fun i hi ↦ ?_⟩
  rw [← Finset.mem_coe, ← Base.mem_basedAut_iff.mp hg] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rwa [_root_.Equiv.symm_apply_apply]

/-- A based automorphism carries the fundamental alcove into itself. -/
private lemma coweightAffineHom_apply_mem_fundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut)
    {x : N} (hx : x ∈ fundamentalAlcove P b) : P.coweightAffineHom g x ∈ fundamentalAlcove P b := by
  obtain ⟨hθ, hsupp⟩ := indexEquiv_symm_highestRoot_and_mem_support hg
  rw [mem_fundamentalAlcove] at hx ⊢
  simp only [coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply, hθ]
  exact ⟨fun i hi ↦ hx.1 _ (hsupp i hi), hx.2⟩

/-- A based automorphism carries the closed fundamental alcove into itself. -/
private lemma coweightAffineHom_apply_mem_closedFundamentalAlcove {g : P.Aut}
    (hg : g ∈ b.basedAut) {x : N} (hx : x ∈ closedFundamentalAlcove P b) :
    P.coweightAffineHom g x ∈ closedFundamentalAlcove P b := by
  obtain ⟨hθ, hsupp⟩ := indexEquiv_symm_highestRoot_and_mem_support hg
  rw [mem_closedFundamentalAlcove] at hx ⊢
  simp only [coweightAffineHom_apply, Equiv.root'_coweightEquiv_symm_apply, hθ]
  exact ⟨fun i hi ↦ hx.1 _ (hsupp i hi), hx.2⟩

omit [Preorder R] in
/-- **A based automorphism `δ` permutes the affine simple roots** as it permutes the affine nodes:
it fixes `1 - θ` and carries `αᵢ` to `α_{δ i}`. -/
theorem Base.affineSimpleRoot_map_coweightAffineHom {δ : P.Aut} (hδ : δ ∈ b.basedAut)
    (k : Option b.support) (x : N) :
    b.affineSimpleRoot (k.map (b.basedAutSupportPerm ⟨δ, hδ⟩)) (P.coweightAffineHom δ x) =
      b.affineSimpleRoot k x := by
  rcases k with _ | i
  · simp [Equiv.root'_coweightEquiv_symm_apply, (indexEquiv_symm_highestRoot_and_mem_support hδ).1]
  · simp [Equiv.root'_coweightEquiv_symm_apply]

/-- **A based automorphism preserves the fundamental alcove.** -/
theorem image_coweightAffineHom_fundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut) :
    P.coweightAffineHom g '' fundamentalAlcove P b = fundamentalAlcove P b :=
  image_coweightAffineHom_eq_of_mapsTo P
    (fun _ hg _ ↦ coweightAffineHom_apply_mem_fundamentalAlcove hg) hg

/-- **A based automorphism preserves the closed fundamental alcove.** -/
theorem image_coweightAffineHom_closedFundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut) :
    P.coweightAffineHom g '' closedFundamentalAlcove P b = closedFundamentalAlcove P b :=
  image_coweightAffineHom_eq_of_mapsTo P
    (fun _ hg _ ↦ coweightAffineHom_apply_mem_closedFundamentalAlcove hg) hg

open Pointwise in
/-- **A based automorphism preserves the opposite `-A` of the fundamental alcove**, since it acts
linearly and preserves `A`. -/
theorem image_coweightAffineHom_neg_fundamentalAlcove {g : P.Aut} (hg : g ∈ b.basedAut) :
    P.coweightAffineHom g '' (-fundamentalAlcove P b) = -fundamentalAlcove P b := by
  rw [image_neg_of_apply_neg_eq_neg (g := P.coweightAffineHom g) fun x _ ↦ by simp,
    image_coweightAffineHom_fundamentalAlcove hg]

variable (P b) in
/-- **The based automorphisms normalize the stabilizer `Ω` of the fundamental alcove**, since
they normalize the extended affine Weyl group and preserve the fundamental alcove. -/
theorem map_basedAut_le_normalizer_fundamentalAlcoveStabilizer :
    b.basedAut.map P.coweightAffineHom ≤
      Subgroup.normalizer (P.fundamentalAlcoveStabilizer b : Set (N ≃ᵃ[R] N)) := by
  rw [Subgroup.le_normalizer_iff]
  rintro _ ⟨g, hg, rfl⟩ f hf
  rw [mem_fundamentalAlcoveStabilizer] at hf ⊢
  obtain ⟨hf, hfA⟩ := hf
  refine ⟨(P.range_coweightAffineHom_le_normalizer_extendedAffineWeylGroup ⟨g, rfl⟩ f).mp hf, ?_⟩
  rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, image_comp, image_comp, ← map_inv,
    image_coweightAffineHom_fundamentalAlcove (inv_mem hg), hfA,
    image_coweightAffineHom_fundamentalAlcove hg]

variable (b) in
/-- The action of the based automorphisms on the stabilizer `Ω` of the fundamental alcove by
conjugation, `δ • ω = δ ω δ⁻¹`, where `δ` acts on the coweight space through
`RootPairing.coweightAffineHom`. This is the action defining the semidirect product
`Ω ⋊ Γ_root`. -/
noncomputable def Base.conjFundamentalAlcoveStabilizer :
    b.basedAut →* MulAut (P.fundamentalAlcoveStabilizer b) :=
  (P.fundamentalAlcoveStabilizer b).normalizerMonoidHom.comp
    ((P.coweightAffineHom.comp b.basedAut.subtype).codRestrict _ fun δ ↦
      map_basedAut_le_normalizer_fundamentalAlcoveStabilizer P b ⟨δ, δ.property, rfl⟩)

/-- A based automorphism `δ` acts on `Ω` by `ω ↦ δ ω δ⁻¹`. -/
@[simp]
theorem Base.coe_conjFundamentalAlcoveStabilizer_apply (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    (b.conjFundamentalAlcoveStabilizer δ ω : N ≃ᵃ[R] N) =
      P.coweightAffineHom δ * ω * (P.coweightAffineHom δ)⁻¹ :=
  (rfl)

/-- The translation part of `δ ω δ⁻¹` is `δ (ω 0)`, since `δ` acts linearly. -/
theorem Base.conjFundamentalAlcoveStabilizer_apply_zero (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    (b.conjFundamentalAlcoveStabilizer δ ω : N ≃ᵃ[R] N) 0 =
      (δ : P.Aut).coweightEquiv.symm (ω.val 0) := by
  simp only [coe_conjFundamentalAlcoveStabilizer_apply, AffineEquiv.coe_mul, Function.comp_apply,
    ← map_inv, coweightAffineHom_apply, map_zero]

/-- **The map `Ω → P∨ / Q∨` is equivariant for the based automorphisms**: the class of the
translation part of `δ ω δ⁻¹` is the image under `δ` of the class of the translation part of `ω`.
Over an archimedean field this map is the isomorphism
`RootPairing.fundamentalAlcoveStabilizerEquivQuotient`. -/
theorem fundamentalAlcoveStabilizerToQuotient_conjFundamentalAlcoveStabilizer (δ : b.basedAut)
    (ω : P.fundamentalAlcoveStabilizer b) :
    P.fundamentalAlcoveStabilizerToQuotient b (b.conjFundamentalAlcoveStabilizer δ ω) =
      .ofAdd (P.coweightQuotientHom δ (P.fundamentalAlcoveStabilizerToQuotient b ω).toAdd) := by
  simp only [fundamentalAlcoveStabilizerToQuotient_apply, toAdd_ofAdd, coweightQuotientHom_mk,
    Base.conjFundamentalAlcoveStabilizer_apply_zero]
  refine congrArg Multiplicative.ofAdd (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  rw [coe_coweightLatticeHom_apply]

end Alcove

end RootPairing
