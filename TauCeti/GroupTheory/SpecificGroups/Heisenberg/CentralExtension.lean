/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Quadratic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.GroupExtension.Commutator
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Extraspecial

/-!
# Central extensions of elementary abelian `2`-groups are Heisenberg groups

Let `V` be a finite-dimensional vector space over the field with two elements and `C` a module
over that field. A bilinear map `B : V × V → C` defines the central extension `E_B` of `V` by `C`
on the pairs `(t, w)`, with multiplication `(t, w) * (s, v) = (t + s + B w v, w + v)` (see
`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`). This file proves that *every* central
extension `1 → C → E → V → 1` arises in this way, up to equivalence of extensions: a section of
`E → V` can be chosen so that its factor set is bilinear.

The section is built one generator of `V` at a time. Suppose a section `s` with bilinear factor set
`B` is given over a subspace `W`, let `x ∉ W`, and choose a lift `g` of `x`. Squares in `E` lie in
the kernel, so `g * g` is an element `σ` of `C`; and, the extension being central, the commutator
of `g` with an element of `E` is a linear function `κ` of the image of that element in `V`. Then
`w + a x ↦ s(w) * g ^ a` is a section over `W + ⟨x⟩` whose factor set

`(w + a x, w' + b x) ↦ a κ(w') + B(w, w') + a b σ`

is again bilinear. The statement is special to the prime two: for an odd prime `p`, the cyclic
group of order `p ^ 2` is a central extension of a group of order `p` by a group of order `p` in
which the `p`-th powers are not trivial, as they are in every `E_B`. The space `V` is assumed
finite-dimensional because the section is built by induction on a finite spanning set.

For scalar coefficients, `C = ZMod 2`, every extension is central, and the result combines with the
dependence of `E_B` on the diagonal of `B` only
(`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Quadratic`): the squaring map of an extension of
`V` by a group of order two is a quadratic form on `V`, it determines the extension up to
equivalence, and the linear automorphisms of `V` that lift to automorphisms of the extension are
exactly the isometries of this form. For an extraspecial `2`-group `E`, with `V` the quotient of
`E` by its centre, this is the classical statement that the automorphisms of `E` induce on `V` the
orthogonal group of the squaring form.

## Main results

* `GroupExtension.exists_bilinearFactorSet`: a central extension of a finite-dimensional space
  over `ZMod 2` by a module over `ZMod 2` is equivalent to the extension of a bilinear map.
* `GroupExtension.Equiv.mul_self_eq_inl`: in characteristic two, squaring in an extension
  equivalent to the extension of a bilinear map `B` is the diagonal of `B`.
* `GroupExtension.exists_quadraticForm_mul_self_eq`: the squaring map of an extension of a
  finite-dimensional space over `ZMod 2` by a group of order two is a quadratic form.
* `GroupExtension.nonempty_bilinearFactorSet_equiv_iff_toQuadraticMap_eq`: such an extension is
  equivalent to the extension of a bilinear form `B` exactly when its squaring form is the
  diagonal of `B`.
* `GroupExtension.nonempty_equiv_iff_mul_self_eq`: two such extensions are equivalent exactly
  when they have the same squaring form.
* `GroupExtension.exists_mulAut_rightHom_eq_iff_mem_orthogonalGroup`: a linear automorphism of `V`
  is induced by an automorphism of the extension exactly when it preserves the squaring form.

## References

* M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge Studies in Advanced Mathematics 10
  (2000), §23.
* D. L. Winter, *The automorphism group of an extraspecial `p`-group*, Rocky Mountain J. Math.
  **2** (1972), 159--168.
-/

public section

open Multiplicative TauCeti

open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace GroupExtension

section Central

variable {V C E : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup C]
  [Module (ZMod 2) C] [Group E] (S : GroupExtension (Multiplicative C) E (Multiplicative V))

/-! ### Extending a section with bilinear factor set -/

/-- **The factor set of the extended section**: if a map `s : V → E` has the bilinear factor set
`B` at `v` and `w`, then the map `(w, a) ↦ s w * g ^ a` of
`GroupExtension.exists_bilinMap_sup_span_singleton` has the factor set
`a • k + (a * b) • σ + B v w` at `(v, a)` and `(w, b)`. Here the square of `g` is the element `σ`
of the kernel, the commutator of `g` with `s w` is the element `k` of the kernel, and the
exponents are read off from `ZMod 2`. -/
private theorem mul_pow_val_mul_mul_pow_val (hS : S.inl.range ≤ Subgroup.center E) {s : V → E}
    {B : LinearMap.BilinMap (ZMod 2) V C} {v w : V}
    (hB : s v * s w = S.inl (ofAdd (B v w)) * s (v + w)) {g : E} {σ k : C}
    (hσ : g * g = S.inl (ofAdd σ)) (hk : ⁅g, s w⁆ = S.inl (ofAdd k)) (a b : ZMod 2) :
    s v * g ^ a.val * (s w * g ^ b.val) =
      S.inl (ofAdd (a • k + (a * b) • σ + B v w)) * (s (v + w) * g ^ (a + b).val) := by
  have hc (c : Multiplicative C) (Z : E) : Commute Z (S.inl c) :=
    Subgroup.mem_center_iff.mp (hS ⟨c, rfl⟩) Z
  -- The two relations between powers of `g`, checked on the exponents `0` and `1`.
  have hgs : g ^ a.val * s w = S.inl (ofAdd (a • k)) * (s w * g ^ a.val) := by
    obtain rfl | rfl := ZMod.eq_zero_or_eq_one a
    · simp
    · simp [ZMod.val_one, ← hk, commutatorElement_def, mul_assoc]
  have hgg : g ^ a.val * g ^ b.val = S.inl (ofAdd ((a * b) • σ)) * g ^ (a + b).val := by
    obtain rfl | rfl := ZMod.eq_zero_or_eq_one a <;>
      obtain rfl | rfl := ZMod.eq_zero_or_eq_one b <;>
      simp [ZMod.val_one, hσ, CharTwo.add_self_eq_zero]
  -- Collect the three elements of the kernel on the left; they are central.
  calc s v * g ^ a.val * (s w * g ^ b.val)
      = s v * (g ^ a.val * s w) * g ^ b.val := by simp only [mul_assoc]
    _ = S.inl (ofAdd (a • k)) * (s v * s w * (g ^ a.val * g ^ b.val)) := by
      rw [hgs, (hc _ (s v)).left_comm]
      simp only [mul_assoc]
    _ = S.inl (ofAdd (a • k)) * (S.inl (ofAdd ((a * b) • σ)) *
          (S.inl (ofAdd (B v w)) * s (v + w) * g ^ (a + b).val)) := by
      rw [hgg, (hc _ (s v * s w)).left_comm, hB]
    _ = _ := by simp only [ofAdd_add, map_mul, mul_assoc]

/-- **Extending a section with bilinear factor set by one vector**: a section of a central
extension over a subspace `W`, with bilinear factor set there, extends to such a section over
`W ⊔ span {x}`. The new section is `w + a • x ↦ s w * g ^ a` for a lift `g` of `x`. -/
private theorem exists_bilinMap_sup_span_singleton (hS : S.inl.range ≤ Subgroup.center E)
    {W : Submodule (ZMod 2) V} {s : V → E} {B : LinearMap.BilinMap (ZMod 2) V C}
    (hs : ∀ v ∈ W, S.rightHom (s v) = ofAdd v)
    (hB : ∀ v ∈ W, ∀ w ∈ W, s v * s w = S.inl (ofAdd (B v w)) * s (v + w)) {x : V}
    (hx : x ∉ W) :
    ∃ (s' : V → E) (B' : LinearMap.BilinMap (ZMod 2) V C),
      (∀ v ∈ W ⊔ Submodule.span (ZMod 2) {x}, S.rightHom (s' v) = ofAdd v) ∧
        ∀ v ∈ W ⊔ Submodule.span (ZMod 2) {x}, ∀ w ∈ W ⊔ Submodule.span (ZMod 2) {x},
          s' v * s' w = S.inl (ofAdd (B' v w)) * s' (v + w) := by
  obtain ⟨g, hg⟩ := S.rightHom_surjective (ofAdd x)
  -- The square of `g` is an element `σ` of the kernel: squares are trivial in the quotient.
  obtain ⟨σ, hσ⟩ : ∃ σ : C, g * g = S.inl (ofAdd σ) := by
    have h : g * g ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, hg, ← ofAdd_add, ZModModule.add_self]
    exact Multiplicative.exists.mp ((MonoidHom.mem_range.mp h).imp fun _ ↦ Eq.symm)
  -- The commutator of `g` with an element of `E` is a linear form `κ` of its image in `V`.
  let κ : V →ₗ[ZMod 2] C :=
    (AddMonoidHom.toMultiplicative.symm (S.liftCommutatorHom hS (ofAdd x))).toZModLinearMap 2
  have hκ (Y : E) : ⁅g, Y⁆ = S.inl (ofAdd (κ (S.rightHom Y).toAdd)) := by
    rw [← S.inl_liftCommutatorHom hS, hg]
    simp [κ]
  -- A linear form `l` with `l x = 1` vanishing on `W`, and the projection `ρ` of `W ⊔ span {x}`
  -- onto `W` along `x`.
  obtain ⟨l, hlx, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hlW (w : V) (hw : w ∈ W) : l w = 0 :=
    (Submodule.eq_bot_iff _).mp hl _ (Submodule.mem_map_of_mem hw)
  rw [ZMod.ne_zero_iff_eq_one] at hlx
  let ρ : V →ₗ[ZMod 2] V := LinearMap.id + l.smulRight x
  have hρ (v : V) (hv : v ∈ W ⊔ Submodule.span (ZMod 2) {x}) : ρ v ∈ W := by
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hwa : ρ (w + a • x) = w + (a • x + a • x) := by
      simp [ρ, hlW w hw, hlx, add_assoc]
    rwa [hwa, ZModModule.add_self, add_zero]
  have hρv (v : V) : ρ v + (l v).val • x = v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]
    simp [ρ, add_assoc, ZModModule.add_self]
  refine ⟨fun v ↦ s (ρ v) * g ^ (l v).val,
    l.smulRight (κ ∘ₗ ρ) + l.smulRight (l.smulRight σ) + B.compl₁₂ ρ ρ, fun v hv ↦ ?_,
    fun v hv w hw ↦ ?_⟩
  · rw [map_mul, hs _ (hρ v hv), map_pow, hg, ← ofAdd_nsmul, ← ofAdd_add, hρv]
  · have hk := hκ (s (ρ w))
    rw [hs _ (hρ w hw), toAdd_ofAdd] at hk
    rw [mul_pow_val_mul_mul_pow_val S hS (hB _ (hρ v hv) _ (hρ w hw)) hσ hk]
    simp [mul_smul]

/-- A central extension has, over the span of every finite set of vectors, a section with
bilinear factor set. -/
private theorem exists_bilinMap_span (hS : S.inl.range ≤ Subgroup.center E) (t : Finset V) :
    ∃ (s : V → E) (B : LinearMap.BilinMap (ZMod 2) V C),
      (∀ v ∈ Submodule.span (ZMod 2) (t : Set V), S.rightHom (s v) = ofAdd v) ∧
        ∀ v ∈ Submodule.span (ZMod 2) (t : Set V), ∀ w ∈ Submodule.span (ZMod 2) (t : Set V),
          s v * s w = S.inl (ofAdd (B v w)) * s (v + w) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, 0, by simp, by simp⟩
  | insert x t _ ih =>
    obtain ⟨s, B, hs, hB⟩ := ih
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm]
    by_cases hx : x ∈ Submodule.span (ZMod 2) (t : Set V)
    · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)]
      exact ⟨s, B, hs, hB⟩
    · exact exists_bilinMap_sup_span_singleton S hS hs hB hx

/-- **A central extension of an elementary abelian `2`-group is a Heisenberg group**: a central
extension of a finite-dimensional vector space `V` over `ZMod 2` by a module `C` over `ZMod 2` is
equivalent to the extension of a bilinear map `V × V → C`. -/
theorem exists_bilinearFactorSet [Module.Finite (ZMod 2) V]
    (hS : S.inl.range ≤ Subgroup.center E) :
    ∃ B : LinearMap.BilinMap (ZMod 2) V C,
      Nonempty (B.bilinearFactorSet.groupExtension.Equiv S) := by
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := ZMod 2) (M := V)
  obtain ⟨s, B, hs, hB⟩ := exists_bilinMap_span S hS t
  rw [ht] at hs hB
  have hs0 : s 0 = 1 := by simpa using hB 0 Submodule.mem_top 0 Submodule.mem_top
  let σ : S.Section := ⟨fun v ↦ s v.toAdd, fun v ↦ hs _ Submodule.mem_top⟩
  -- The value of `σ` at `1` is `s 0`, by the definition of `σ`.
  have hσ : σ 1 = 1 := hs0
  have hact : S.InducesAction :=
    (inducesAction_iff_smul_eq_self hS).mpr fun _ _ ↦ trivialMulDistribMulAction_smul _ _
  have hfs : TauCeti.GroupExtension.factorSet σ hσ hact = B.bilinearFactorSet := by
    ext ⟨v, w⟩ : 1
    apply S.inl_injective
    rw [TauCeti.GroupExtension.inl_factorSet, LinearMap.BilinMap.bilinearFactorSet_apply]
    exact mul_inv_eq_of_eq_mul (hB _ Submodule.mem_top _ Submodule.mem_top)
  exact ⟨B, ⟨hfs ▸ TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ hσ hact⟩⟩

end Central

/-! ### Squares in an extension equivalent to a Heisenberg group -/

/-- In characteristic two, squaring in a group extension equivalent to the extension of a bilinear
map `B` is the diagonal of `B`, evaluated at the image in the quotient. -/
theorem Equiv.mul_self_eq_inl {R W C E : Type*} [CommSemiring R] [CharP R 2] [AddCommGroup W]
    [Module R W] [AddCommGroup C] [Module R C] [Group E] {B : LinearMap.BilinMap R W C}
    {S : GroupExtension (Multiplicative C) E (Multiplicative W)}
    (F : B.bilinearFactorSet.groupExtension.Equiv S) (X : E) :
    X * X = S.inl (ofAdd (B (S.rightHom X).toAdd (S.rightHom X).toAdd)) := by
  obtain ⟨p, rfl⟩ := EquivLike.surjective F X
  -- The square of `p` in the extension of `B`, written with the maps of that extension.
  have hp : p * p = B.bilinearFactorSet.groupExtension.inl
      (ofAdd (B (B.bilinearFactorSet.groupExtension.rightHom p).toAdd
        (B.bilinearFactorSet.groupExtension.rightHom p).toAdd)) := by
    simp [← sq, HeisenbergGroup.Bilinear.bilinearExtension_sq]
  rw [← map_mul, hp, F.map_inl, F.rightHom_map]

/-! ### Extensions by a group of order two -/

section ZModTwo

variable {V E : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Group E]
  (S : GroupExtension (Multiplicative (ZMod 2)) E (Multiplicative V))

variable {S} in
/-- An extension by a group of order two that is equivalent to the extension of a bilinear form
`B` has the diagonal of `B` as its squaring form. -/
private theorem toQuadraticMap_eq_of_equiv {B : LinearMap.BilinForm (ZMod 2) V}
    (F : B.bilinearFactorSet.groupExtension.Equiv S) {Q : QuadraticForm (ZMod 2) V}
    (hQ : ∀ X : E, X * X = S.inl (ofAdd (Q (S.rightHom X).toAdd))) : B.toQuadraticMap = Q := by
  ext v
  obtain ⟨X, hX⟩ := S.rightHom_surjective (ofAdd v)
  have h := (F.mul_self_eq_inl X).symm.trans (hQ X)
  rw [hX, toAdd_ofAdd] at h
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  exact ofAdd.injective (S.inl_injective h)

variable [Module.Finite (ZMod 2) V]

/-- **The squaring map of an extension by a group of order two is a quadratic form**: for an
extension of a finite-dimensional vector space `V` over `ZMod 2` by a group of order two, the
square of an element is the value of a quadratic form on `V` at its image. -/
theorem exists_quadraticForm_mul_self_eq :
    ∃ Q : QuadraticForm (ZMod 2) V, ∀ X : E, X * X = S.inl (ofAdd (Q (S.rightHom X).toAdd)) := by
  obtain ⟨B, ⟨F⟩⟩ := S.exists_bilinearFactorSet S.range_inl_le_center_of_subsingleton_mulAut
  exact ⟨B.toQuadraticMap, F.mul_self_eq_inl⟩

variable {S} {Q : QuadraticForm (ZMod 2) V}

/-- **Recognition of a Heisenberg group by its squaring form**: an extension of a
finite-dimensional vector space over `ZMod 2` by a group of order two, with squaring form `Q`, is
equivalent to the extension of a bilinear form `B` exactly when `Q` is the diagonal of `B`. -/
theorem nonempty_bilinearFactorSet_equiv_iff_toQuadraticMap_eq
    (hQ : ∀ X : E, X * X = S.inl (ofAdd (Q (S.rightHom X).toAdd)))
    {B : LinearMap.BilinForm (ZMod 2) V} :
    Nonempty (B.bilinearFactorSet.groupExtension.Equiv S) ↔ B.toQuadraticMap = Q := by
  refine ⟨fun ⟨F⟩ ↦ toQuadraticMap_eq_of_equiv F hQ, fun h ↦ ?_⟩
  obtain ⟨B', ⟨F⟩⟩ := S.exists_bilinearFactorSet S.range_inl_le_center_of_subsingleton_mulAut
  obtain ⟨F'⟩ := LinearMap.BilinForm.nonempty_groupExtensionEquiv_iff_toQuadraticMap_eq.mpr
    (h.trans (toQuadraticMap_eq_of_equiv F hQ).symm)
  exact ⟨F'.trans F⟩

/-- **The squaring form determines the extension**: an extension of a finite-dimensional vector
space over `ZMod 2` by a group of order two, with squaring form `Q`, is equivalent to another such
extension exactly when the latter has squaring form `Q` as well. -/
theorem nonempty_equiv_iff_mul_self_eq
    (hQ : ∀ X : E, X * X = S.inl (ofAdd (Q (S.rightHom X).toAdd))) {E' : Type*} [Group E']
    {S' : GroupExtension (Multiplicative (ZMod 2)) E' (Multiplicative V)} :
    Nonempty (S.Equiv S') ↔
      ∀ X : E', X * X = S'.inl (ofAdd (Q (S'.rightHom X).toAdd)) := by
  refine ⟨fun ⟨F⟩ X ↦ ?_, fun hQ' ↦ ?_⟩
  · obtain ⟨X, rfl⟩ := EquivLike.surjective F X
    rw [← map_mul, hQ, F.map_inl, F.rightHom_map]
  · obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
    obtain ⟨F⟩ := (nonempty_bilinearFactorSet_equiv_iff_toQuadraticMap_eq hQ).mpr rfl
    obtain ⟨F'⟩ := (nonempty_bilinearFactorSet_equiv_iff_toQuadraticMap_eq hQ').mpr rfl
    exact ⟨F.symm.trans F'⟩

/-- **The automorphisms of an extension by a group of order two induce the orthogonal group of
its squaring form**: for an extension of a finite-dimensional vector space `V` over `ZMod 2` by a
group of order two, with squaring form `Q`, a linear automorphism `γ` of `V` is induced by an
automorphism of the extension exactly when `γ` preserves `Q`. -/
theorem exists_mulAut_rightHom_eq_iff_mem_orthogonalGroup
    (hQ : ∀ X : E, X * X = S.inl (ofAdd (Q (S.rightHom X).toAdd))) (γ : V ≃ₗ[ZMod 2] V) :
    (∃ α : MulAut E, ∀ X, S.rightHom (α X) = ofAdd (γ (S.rightHom X).toAdd)) ↔
      γ ∈ QuadraticMap.orthogonalGroup Q := by
  refine ⟨fun ⟨α, hα⟩ ↦ QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ ?_, fun hγ ↦ ?_⟩
  · -- `α` maps the kernel onto itself, so it fixes the kernel pointwise.
    have hker : S.inl.range.map (α : E →* E) = S.inl.range := by
      ext Y
      obtain ⟨X, rfl⟩ := α.surjective Y
      simp [S.range_inl_eq_ker_rightHom, hα]
    obtain ⟨X, hX⟩ := S.rightHom_surjective (ofAdd v)
    have h := hQ (α X)
    rw [← map_mul, hQ X, S.apply_inl_of_subsingleton_mulAut hker] at h
    simpa [hα, hX] using (ofAdd.injective (S.inl_injective h)).symm
  · obtain ⟨B, ⟨F⟩⟩ := S.exists_bilinearFactorSet S.range_inl_le_center_of_subsingleton_mulAut
    obtain rfl := toQuadraticMap_eq_of_equiv F hQ
    obtain ⟨φ, -, hφ⟩ :=
      (LinearMap.BilinForm.exists_mulAut_extension_iff_mem_orthogonalGroup B γ).mpr hγ
    refine ⟨(F.symm : E ≃* _).trans (φ.trans F), fun X ↦ ?_⟩
    -- The projection of the extension of `B`, compared with that of `S` along `F`.
    have h : (F.symm X).right = S.rightHom X := by
      rw [← FactorSet.rightHom_apply, ← FactorSet.groupExtension_rightHom, F.symm.rightHom_map]
    simp [hφ, h]

end ZModTwo

end GroupExtension
