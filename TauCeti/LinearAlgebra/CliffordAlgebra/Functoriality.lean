/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Prod.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors.Basic

/-!
# Functoriality of Clifford algebras

This file records structural properties of the algebra map induced by a quadratic isometry. Such
maps commute with Clifford conjugation and preserve the even subalgebra, and a linear map of
Clifford modules that intertwines the generators along the isometry intertwines every Clifford
element with its image. For an orthogonal product, the map induced by either summand inclusion is
injective when that summand's Clifford algebra is flat and scalar action on the complementary
Clifford algebra is faithful.

## Main results

* `CliffordAlgebra.map_involute` proves naturality of the grade involution, and
  `ExteriorAlgebra.map_involute` is its exterior-algebra case.
* `CliffordAlgebra.map_reverse` proves naturality of Clifford reversal.
* `CliffordAlgebra.map_star` proves naturality of Clifford conjugation.
* `CliffordAlgebra.map_mem_evenOdd` proves preservation of the `ℤ/2`-grading, and
  `CliffordAlgebra.mapEvenOdd` packages the induced map as a homomorphism of graded algebras.
* `CliffordAlgebra.map_mem_even` proves preservation of the even subalgebra.
* `CliffordAlgebra.comp_eq_map_comp_of_forall_ιₛₗ`: a semilinear map of Clifford modules, whose
  twist fixes the base scalars, intertwining the generators along a quadratic isometry `f`
  intertwines every `a` with `map f a`; `CliffordAlgebra.comp_eq_map_comp_of_forall_ι` is the
  linear case, and `CliffordAlgebra.map_apply_of_forall_ιₛₗ` is the pointwise form for `f = id`.
* `CliffordAlgebra.map_app_of_forall_ι`: a nonzero map of real Clifford modules intertwining the
  generators along a map `f` forces `f` to preserve the quadratic forms.
* `CliffordAlgebra.mul_eq_map_involute_mul_of_forall_ι`: an element that moves past each
  generator by an isometry `f` up to sign moves past every `a` by `map f ∘ involute`.
* `CliffordAlgebra.equivOfIsometry_toAlgHom`: the algebra homomorphism underlying
  `equivOfIsometry e` is `map e.toIsometry`.
* `CliffordAlgebra.involute_equivOfIsometry_mul_ι_eq_ι_mul_iff`: the condition
  `involute x * ι v = ι v * x` is transported by isometry equivalences.
* `CliffordAlgebra.equivOfIsometry_injective`: when the generator map is injective, for instance
  when `2` is invertible, different isometry equivalences induce different algebra equivalences.
* `CliffordAlgebra.map_evenOdd_equivOfIsometry` proves that an isometry equivalence preserves the
  `ℤ/2`-grading.
* `CliffordAlgebra.even.algEquiv_ext`: an algebra equivalence out of the even subalgebra is
  determined by its values on products of two vectors.
* `CliffordAlgebra.evenEquivOfIsometry` restricts an isometry-induced equivalence to the even
  subalgebras, with coercion and generator-level transport equations.
* `CliffordAlgebra.map_inl_injective` and `CliffordAlgebra.map_inr_injective` prove injectivity for
  left and right orthogonal summands.
-/

public section


open QuadraticMap
open scoped TensorProduct

namespace CliffordAlgebra

universe u v w


variable {R : Type u} [CommRing R]
  {M₁ : Type v} [AddCommGroup M₁] [Module R M₁]
  {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- The grade involution commutes with the algebra map induced by a quadratic isometry. -/
@[simp]
theorem map_involute (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    map f (involute x) = involute (map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Clifford reversal commutes with the algebra map induced by a quadratic isometry. -/
@[simp]
theorem map_reverse (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    map f (reverse x) = reverse (map f x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [reverse.map_mul, map_mul, hx, hy]

/-- Clifford conjugation commutes with the algebra map induced by a quadratic isometry. -/
@[simp]
theorem map_star (f : Q₁ →qᵢ Q₂) (x : CliffordAlgebra Q₁) :
    map f (star x) = star (map f x) := by
  simp only [star_def, map_reverse, map_involute]

/-- A quadratic isometry maps each piece `evenOdd Q₁ i` of the `ℤ/2`-grading into
`evenOdd Q₂ i`. -/
theorem map_evenOdd_le (f : Q₁ →qᵢ Q₂) (i : ZMod 2) :
    (evenOdd Q₁ i).map (map f).toLinearMap ≤ evenOdd Q₂ i := by
  rw [evenOdd, Submodule.map_iSup]
  refine iSup_le fun j ↦ le_trans ?_ (le_iSup _ j)
  rw [Submodule.map_pow, ι_range_map_map]
  exact pow_le_pow_left (LinearMap.map_le_range) _

/-- A quadratic isometry preserves the `ℤ/2`-grading. -/
theorem map_mem_evenOdd (f : Q₁ →qᵢ Q₂) {i : ZMod 2} {x : CliffordAlgebra Q₁}
    (hx : x ∈ evenOdd Q₁ i) : map f x ∈ evenOdd Q₂ i :=
  map_evenOdd_le f i (Submodule.mem_map_of_mem hx)

/-- A quadratic isometry sends the even Clifford subalgebra into the even Clifford subalgebra. -/
theorem map_mem_even (f : Q₁ →qᵢ Q₂) {x : CliffordAlgebra Q₁} (hx : x ∈ even Q₁) :
    map f x ∈ even Q₂ := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hx ⊢
  exact map_mem_evenOdd f hx

/-- The algebra map induced by a quadratic isometry, as a homomorphism of `ℤ/2`-graded algebras
for the gradings `evenOdd`. -/
noncomputable def mapEvenOdd (f : Q₁ →qᵢ Q₂) : evenOdd Q₁ →ₐᵍ[R] evenOdd Q₂ where
  toAlgHom := map f
  map_mem := map_mem_evenOdd f

/-- As a function, `CliffordAlgebra.mapEvenOdd f` is `CliffordAlgebra.map f`. -/
@[simp]
theorem coe_mapEvenOdd (f : Q₁ →qᵢ Q₂) : ⇑(mapEvenOdd f) = map f :=
  (rfl)

/-- The algebra map underlying `CliffordAlgebra.mapEvenOdd f` is `CliffordAlgebra.map f`. -/
@[simp]
theorem mapEvenOdd_toAlgHom (f : Q₁ →qᵢ Q₂) : (mapEvenOdd f : CliffordAlgebra Q₁ →ₐ[R] _) = map f :=
  (rfl)

/-- The identity isometry induces the identity graded algebra map. -/
@[simp]
theorem mapEvenOdd_id : mapEvenOdd (QuadraticMap.Isometry.id Q₁) = GradedAlgHom.id R (evenOdd Q₁) :=
  GradedAlgHom.ext fun x ↦ by simp [map_id]

/-- `CliffordAlgebra.mapEvenOdd` respects composition of isometries. -/
theorem mapEvenOdd_comp {M₃ : Type*} [AddCommGroup M₃] [Module R M₃] {Q₃ : QuadraticForm R M₃}
    (g : Q₂ →qᵢ Q₃) (f : Q₁ →qᵢ Q₂) :
    mapEvenOdd (g.comp f) = (mapEvenOdd g).comp (mapEvenOdd f) :=
  GradedAlgHom.ext fun x ↦ by simp [← map_comp_map]

/-- A semilinear map `U` of Clifford modules that intertwines the generators along a quadratic
isometry `f`, `U c(m) = c(f m) U`, intertwines every Clifford element `a` with `map f a`, provided
its twist `σ` fixes the scalars coming from the base ring. For complex Clifford modules of a real
quadratic form, `σ` can be complex conjugation, as for charge conjugation of spinors. -/
theorem comp_eq_map_comp_of_forall_ιₛₗ {S : Type*} [CommRing S] [Algebra R S]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module S W₁] [Module R W₁] [IsScalarTower R S W₁]
    [AddCommGroup W₂] [Module S W₂] [Module R W₂] [IsScalarTower R S W₂]
    {ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End S W₁} {ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End S W₂}
    {f : Q₁ →qᵢ Q₂} {σ : S →+* S} (hσ : ∀ r, σ (algebraMap R S r) = algebraMap R S r)
    {U : W₁ →ₛₗ[σ] W₂} (hU : ∀ m, U.comp (ρ₁ (ι Q₁ m)) = (ρ₂ (ι Q₂ (f m))).comp U)
    (a : CliffordAlgebra Q₁) :
    U.comp (ρ₁ a) = (ρ₂ (map f a)).comp U := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    ext w
    simp only [LinearMap.comp_apply, AlgHom.commutes, Module.algebraMap_end_apply]
    -- Base scalars act through `S`, where the twist `σ` fixes them.
    rw [← algebraMap_smul S r w, ← algebraMap_smul S r (U w), map_smulₛₗ, hσ]
  | ι m => rw [map_apply_ι, hU]
  | mul a b ha hb =>
    -- Reassociate to expose `U ∘ ρ₁ a`, then reassociate back to expose `U ∘ ρ₁ b`.
    simp only [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ha]
    simp only [LinearMap.comp_assoc, hb]
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- A semilinear map `U` of Clifford modules over the same quadratic space that commutes with the
generators, `U (c(m) w) = c(m) (U w)`, commutes with every Clifford element,
`U (a w) = a (U w)`, provided its twist `σ` fixes the scalars coming from the base ring. -/
theorem map_apply_of_forall_ιₛₗ {S : Type*} [CommRing S] [Algebra R S]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module S W₁] [Module R W₁] [IsScalarTower R S W₁]
    [AddCommGroup W₂] [Module S W₂] [Module R W₂] [IsScalarTower R S W₂]
    {ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End S W₁} {ρ₂ : CliffordAlgebra Q₁ →ₐ[R] Module.End S W₂}
    {σ : S →+* S} (hσ : ∀ r, σ (algebraMap R S r) = algebraMap R S r)
    {U : W₁ →ₛₗ[σ] W₂} (hU : ∀ m w, U (ρ₁ (ι Q₁ m) w) = ρ₂ (ι Q₁ m) (U w))
    (a : CliffordAlgebra Q₁) (w : W₁) :
    U (ρ₁ a w) = ρ₂ a (U w) := by
  have h := comp_eq_map_comp_of_forall_ιₛₗ (f := QuadraticMap.Isometry.id Q₁) hσ
    (fun m ↦ LinearMap.ext (hU m)) a
  simpa [map_id] using LinearMap.congr_fun h w

/-- A linear map `U` of Clifford modules that intertwines the generators along a quadratic
isometry `f`, `U c(m) = c(f m) U`, intertwines every Clifford element `a` with `map f a`. -/
theorem comp_eq_map_comp_of_forall_ι {S : Type*} [CommRing S] [Algebra R S]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module S W₁] [Module R W₁] [IsScalarTower R S W₁]
    [AddCommGroup W₂] [Module S W₂] [Module R W₂] [IsScalarTower R S W₂]
    {ρ₁ : CliffordAlgebra Q₁ →ₐ[R] Module.End S W₁} {ρ₂ : CliffordAlgebra Q₂ →ₐ[R] Module.End S W₂}
    {f : Q₁ →qᵢ Q₂} {U : W₁ →ₗ[S] W₂} (hU : ∀ m, U ∘ₗ ρ₁ (ι Q₁ m) = ρ₂ (ι Q₂ (f m)) ∘ₗ U)
    (a : CliffordAlgebra Q₁) :
    U ∘ₗ ρ₁ a = ρ₂ (map f a) ∘ₗ U :=
  comp_eq_map_comp_of_forall_ιₛₗ (fun _ ↦ rfl) hU a

/-- **A nonzero intertwiner forces an isometry**: if a map `U` of Clifford modules intertwines the
generators along a map `f`, `U c(v) = c(f v) U`, and `U w ≠ 0` for some `w`, then
`Q' (f v) = Q v` for every `v`, the condition `QuadraticMap.Isometry.map_app` for `f`. Indeed
`c(f v)² U w = U c(v)² w`, that is `Q' (f v) • U w = Q v • U w`. -/
theorem map_app_of_forall_ι {K W W' V V' : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W]
    [Module K W] [Module ℝ W] [IsScalarTower ℝ K W] [AddCommGroup W'] [Module K W'] [Module ℝ W']
    [IsScalarTower ℝ K W'] [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ V'}
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W} {ρ' : CliffordAlgebra Q' →ₐ[ℝ] Module.End K W'}
    {f : V → V'} {U : W →ₗ[K] W'}
    (hU : ∀ v, U ∘ₗ ρ (ι Q v) = ρ' (ι Q' (f v)) ∘ₗ U) {w : W} (hw : U w ≠ 0) (v : V) :
    Q' (f v) = Q v := by
  have h := LinearMap.congr_fun (hU v) (ρ (ι Q v) w)
  have h₁ : ρ (ι Q v) (ρ (ι Q v) w) = Q v • w := by
    rw [← mul_apply_eq_comp, ← map_mul, ι_sq_scalar, AlgHom.commutes,
      Module.algebraMap_end_apply]
  have h₂ : ρ' (ι Q' (f v)) (ρ' (ι Q' (f v)) (U w)) = Q' (f v) • U w := by
    rw [← mul_apply_eq_comp, ← map_mul, ι_sq_scalar, AlgHom.commutes,
      Module.algebraMap_end_apply]
  have h₃ := LinearMap.congr_fun (hU v) w
  simp only [LinearMap.comp_apply] at h h₃
  rw [h₃, h₁, LinearMap.map_smul_of_tower, h₂] at h
  have h' : (Q v - Q' (f v)) • U w = 0 := by rw [sub_smul, h, sub_self]
  rw [smul_eq_zero, sub_eq_zero] at h'
  exact (h'.resolve_right hw).symm

/-- If an element `u` of a Clifford algebra moves past every generator by a quadratic isometry `f`
of the same form, up to sign, `u * ι m = -(ι (f m) * u)`, then it moves past every Clifford
element `a` by the grade involution followed by `f`: `u * a = map f (involute a) * u`. The
generator of an anisotropic vector does this with `f` the reflection in that vector. -/
theorem mul_eq_map_involute_mul_of_forall_ι (f : Q₁ →qᵢ Q₁) {u : CliffordAlgebra Q₁}
    (hu : ∀ m, u * ι Q₁ m = -(ι Q₁ (f m) * u)) (a : CliffordAlgebra Q₁) :
    u * a = map f (involute a) * u := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι m => rw [involute_ι, map_neg, map_apply_ι, neg_mul, hu]
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, map_mul, map_mul, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, map_add, add_mul]

/-- The algebra homomorphism underlying `CliffordAlgebra.equivOfIsometry e` is
`CliffordAlgebra.map e.toIsometry`. -/
@[simp]
theorem equivOfIsometry_toAlgHom (e : Q₁.IsometryEquiv Q₂) :
    (equivOfIsometry e).toAlgHom = map e.toIsometry :=
  AlgHom.ext fun x ↦ equivOfIsometry_apply e x

/-- An isometry equivalence maps the even Clifford subalgebra onto the even Clifford subalgebra. -/
theorem map_equivOfIsometry_even (e : Q₁.IsometryEquiv Q₂) :
    (even Q₁).map (equivOfIsometry e).toAlgHom = even Q₂ := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact map_mem_even e.toIsometry hx
  · intro y hy
    refine ⟨(equivOfIsometry e).symm y, map_mem_even e.symm.toIsometry hy, ?_⟩
    exact (equivOfIsometry e).apply_symm_apply y

/-- An isometry equivalence maps the vectors of `Q₁` onto the vectors of `Q₂`. -/
theorem ι_range_map_equivOfIsometry (e : Q₁.IsometryEquiv Q₂) :
    (LinearMap.range (ι Q₁)).map (equivOfIsometry e).toLinearMap = LinearMap.range (ι Q₂) :=
  (ι_range_map_map e.toIsometry).trans <|
    (congrArg _ (LinearEquiv.range e.toLinearEquiv)).trans (Submodule.map_top _)

/-- **Different isometries induce different Clifford algebra equivalences**, when the generator
map `ι Q₂` is injective, for instance when `2` is invertible (`CliffordAlgebra.ι_injective`) or
for the zero form: an isometry is recovered from the algebra equivalence it induces on
generators. -/
theorem equivOfIsometry_injective (hι : Function.Injective (ι Q₂)) :
    Function.Injective (equivOfIsometry : Q₁.IsometryEquiv Q₂ → _) := fun e e' h ↦
  DFunLike.ext _ _ fun v ↦ hι <| by
    simpa only [equivOfIsometry_apply, map_apply_ι, IsometryEquiv.toIsometry_apply] using
      DFunLike.congr_fun h (ι Q₁ v)

/-- Two isometries induce the same Clifford algebra equivalence only if they are equal, when the
generator map `ι Q₂` is injective, for instance when `2` is invertible. -/
@[simp]
theorem equivOfIsometry_inj (hι : Function.Injective (ι Q₂)) {e e' : Q₁.IsometryEquiv Q₂} :
    equivOfIsometry e = equivOfIsometry e' ↔ e = e' :=
  (equivOfIsometry_injective hι).eq_iff

/-- An isometry equivalence preserves the `ℤ/2`-grading: it maps `evenOdd Q₁ i` onto
`evenOdd Q₂ i`. -/
theorem map_evenOdd_equivOfIsometry (e : Q₁.IsometryEquiv Q₂) (i : ZMod 2) :
    (evenOdd Q₁ i).map (equivOfIsometry e).toLinearMap = evenOdd Q₂ i := by
  rw [evenOdd, evenOdd, Submodule.map_iSup]
  refine iSup_congr fun j ↦ ?_
  rw [← ι_range_map_equivOfIsometry e]
  -- `AlgEquiv.toLinearMap` is an abbreviation for the linear map underlying the algebra map.
  exact Submodule.map_pow _ (equivOfIsometry e).toAlgHom j

/-- An element lies in `evenOdd Q₂ i` after applying the equivalence induced by an isometry
equivalence exactly when it lies in `evenOdd Q₁ i`. This is not a `simp` lemma, because `simp`
rewrites `equivOfIsometry e x` to `map e.toIsometry x` by `equivOfIsometry_apply`. -/
theorem equivOfIsometry_mem_evenOdd_iff (e : Q₁.IsometryEquiv Q₂) {x : CliffordAlgebra Q₁}
    {i : ZMod 2} : equivOfIsometry e x ∈ evenOdd Q₂ i ↔ x ∈ evenOdd Q₁ i := by
  rw [← map_evenOdd_equivOfIsometry e i]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (equivOfIsometry e).injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- The equivalence induced by an isometry equivalence sends the generator `ι Q₁ v` to
`ι Q₂ (e v)`. This is not a `simp` lemma, because `simp` rewrites `equivOfIsometry e x` to
`map e.toIsometry x` by `equivOfIsometry_apply`. -/
theorem equivOfIsometry_ι (e : Q₁.IsometryEquiv Q₂) (v : M₁) :
    equivOfIsometry e (ι Q₁ v) = ι Q₂ (e v) := by
  rw [equivOfIsometry_apply, map_apply_ι, IsometryEquiv.toIsometry_apply]

/-- **The twisted commutation of a Clifford element with a vector is transported by isometries**:
the image of `x` under the equivalence induced by `e` satisfies `α(y) ι(v) = ι(v) y` exactly when
`x` satisfies `α(x) ι(e⁻¹ v) = ι(e⁻¹ v) x`, where `α` is the grade involution. -/
theorem involute_equivOfIsometry_mul_ι_eq_ι_mul_iff (e : Q₁.IsometryEquiv Q₂)
    {x : CliffordAlgebra Q₁} {v : M₂} :
    involute (equivOfIsometry e x) * ι Q₂ v = ι Q₂ v * equivOfIsometry e x ↔
      involute x * ι Q₁ (e.symm v) = ι Q₁ (e.symm v) * x := by
  have hι : ι Q₂ v = equivOfIsometry e (ι Q₁ (e.symm v)) := by simp
  have hα : involute (equivOfIsometry e x) = equivOfIsometry e (involute x) := by
    rw [equivOfIsometry_apply, equivOfIsometry_apply, map_involute]
  rw [hι, hα, ← map_mul, ← map_mul, (equivOfIsometry e).injective.eq_iff]

/-- Mapping a unit along the equivalence induced by an isometry equivalence `e`, and back along
the one induced by `e.symm`, gives it back. -/
@[simp]
theorem units_map_equivOfIsometry_symm_units_map (e : Q₁.IsometryEquiv Q₂)
    (x : (CliffordAlgebra Q₁)ˣ) :
    Units.map (equivOfIsometry e.symm : CliffordAlgebra Q₂ →* CliffordAlgebra Q₁)
      (Units.map (equivOfIsometry e : CliffordAlgebra Q₁ →* CliffordAlgebra Q₂) x) = x :=
  Units.ext <| by
    rw [Units.coe_map, Units.coe_map, MonoidHom.coe_ofClass, MonoidHom.coe_ofClass,
      ← equivOfIsometry_symm, AlgEquiv.symm_apply_apply]

/-- Two algebra equivalences out of the even Clifford algebra which agree on products of two vectors
are equal. -/
theorem even.algEquiv_ext {A : Type*} [Ring A] [Algebra R A] {e e' : even Q₁ ≃ₐ[R] A}
    (h : ∀ v w, e ((even.ι Q₁).bilin v w) = e' ((even.ι Q₁).bilin v w)) : e = e' := by
  have h' : (e : even Q₁ →ₐ[R] A) = e' :=
    even.algHom_ext Q₁ (EvenHom.ext (LinearMap.ext₂ fun v w ↦ h v w))
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h' x

/-- The Clifford-algebra equivalence induced by a quadratic isometry equivalence, restricted to
the even subalgebras. -/
noncomputable def evenEquivOfIsometry (e : Q₁.IsometryEquiv Q₂) :
    even Q₁ ≃ₐ[R] even Q₂ :=
  ((equivOfIsometry e).subalgebraMap (even Q₁)).trans
    (Subalgebra.equivOfEq _ _ (map_equivOfIsometry_even e))

/-- After coercion, `evenEquivOfIsometry` agrees with the full Clifford-algebra equivalence. -/
@[simp]
theorem coe_evenEquivOfIsometry_apply (e : Q₁.IsometryEquiv Q₂) (x : even Q₁) :
    (evenEquivOfIsometry e x : CliffordAlgebra Q₂) =
      equivOfIsometry e (x : CliffordAlgebra Q₁) := by
  simp [evenEquivOfIsometry]

/-- On a bilinear generator, the restricted equivalence applies the isometry to both vectors. -/
@[simp]
theorem evenEquivOfIsometry_ι (e : Q₁.IsometryEquiv Q₂) (m n : M₁) :
    evenEquivOfIsometry e ((even.ι Q₁).bilin m n) =
      (even.ι Q₂).bilin (e m) (e n) := by
  apply Subtype.ext
  simp [even.ι, coe_evenEquivOfIsometry_apply, equivOfIsometry_apply]

/-- The inverse of an isometry-induced even Clifford equivalence is induced by the inverse
isometry. -/
@[simp]
theorem evenEquivOfIsometry_symm (e : Q₁.IsometryEquiv Q₂) :
    (evenEquivOfIsometry e).symm = evenEquivOfIsometry e.symm := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  apply (equivOfIsometry e).injective
  rw [← coe_evenEquivOfIsometry_apply, AlgEquiv.apply_symm_apply,
    coe_evenEquivOfIsometry_apply]
  exact ((equivOfIsometry e).apply_symm_apply (x : CliffordAlgebra Q₂)).symm

/-- Restriction to even Clifford algebras respects composition of isometry equivalences. -/
@[simp]
theorem evenEquivOfIsometry_trans {M₃ : Type*} [AddCommGroup M₃] [Module R M₃]
    {Q₃ : QuadraticForm R M₃} (e₁₂ : Q₁.IsometryEquiv Q₂)
    (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (evenEquivOfIsometry e₁₂).trans (evenEquivOfIsometry e₂₃) =
      evenEquivOfIsometry (e₁₂.trans e₂₃) := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp only [AlgEquiv.trans_apply, coe_evenEquivOfIsometry_apply]
  exact DFunLike.congr_fun (equivOfIsometry_trans e₁₂ e₂₃) (x : CliffordAlgebra Q₁)

/-- The identity isometry induces the identity on the even Clifford algebra. -/
@[simp]
theorem evenEquivOfIsometry_refl :
    evenEquivOfIsometry (QuadraticMap.IsometryEquiv.refl Q₁) = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [coe_evenEquivOfIsometry_apply, equivOfIsometry_refl]
  rfl

/-- The standard dimension-shift equivalence applies its defining algebra homomorphism. -/
@[simp]
theorem equivEven_apply (Q : QuadraticForm R M₁) (x : CliffordAlgebra Q) :
    equivEven Q x = toEven Q x := rfl

/-- The inverse standard dimension-shift equivalence applies its defining algebra homomorphism. -/
@[simp]
theorem equivEven_symm_apply (Q : QuadraticForm R M₁) (x : even (EquivEven.Q' Q)) :
    (equivEven Q).symm x = ofEven Q x := rfl

section OrthogonalProduct

variable {K : Type u} [CommRing K]
  {N₁ : Type v} [AddCommGroup N₁] [Module K N₁]
  {N₂ : Type w} [AddCommGroup N₂] [Module K N₂]

private noncomputable def decomposeTensorEquiv
    (P₁ : QuadraticForm K N₁) (P₂ : QuadraticForm K N₂) :
    CliffordAlgebra P₁ ⊗[K] CliffordAlgebra P₂ ≃ₗ[K]
      (DirectSum (ZMod 2) fun i ↦ evenOdd P₁ i) ⊗[K]
        DirectSum (ZMod 2) fun i ↦ evenOdd P₂ i :=
  ((DirectSum.decomposeAlgEquiv (evenOdd P₁)).toLinearEquiv.rTensor
      (CliffordAlgebra P₂)).trans
    ((DirectSum.decomposeAlgEquiv (evenOdd P₂)).toLinearEquiv.lTensor
      (DirectSum (ZMod 2) fun i ↦ evenOdd P₁ i))

private theorem auxEquiv_includeLeft (P₁ : QuadraticForm K N₁) (P₂ : QuadraticForm K N₂)
    (x : CliffordAlgebra P₁) :
    GradedTensorProduct.auxEquiv K (evenOdd P₁) (evenOdd P₂)
        (GradedTensorProduct.includeLeft (evenOdd P₁) (evenOdd P₂) x) =
      decomposeTensorEquiv P₁ P₂
        (Algebra.TensorProduct.includeLeft (R := K) (S := K)
          (A := CliffordAlgebra P₁) (B := CliffordAlgebra P₂) x) := by
  simp only [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.auxEquiv_tmul,
    decomposeTensorEquiv, Algebra.TensorProduct.includeLeft_apply, LinearEquiv.trans_apply,
    LinearEquiv.rTensor_tmul, LinearEquiv.lTensor_tmul]
  have h₁ : (DirectSum.decomposeAlgEquiv (evenOdd P₁)).toLinearEquiv x =
      DirectSum.decompose (evenOdd P₁) x :=
    DirectSum.decomposeAlgEquiv_apply (evenOdd P₁) x
  have h₂ : (DirectSum.decomposeAlgEquiv (evenOdd P₂)).toLinearEquiv 1 =
      DirectSum.decompose (evenOdd P₂) 1 :=
    DirectSum.decomposeAlgEquiv_apply (evenOdd P₂) 1
  rw [h₁, h₂]

private theorem gradedTensorIncludeLeft_injective
    (P₁ : QuadraticForm K N₁) (P₂ : QuadraticForm K N₂)
    [Module.Flat K (CliffordAlgebra P₁)] [FaithfulSMul K (CliffordAlgebra P₂)] :
    Function.Injective (GradedTensorProduct.includeLeft (evenOdd P₁) (evenOdd P₂)) := by
  intro x y hxy
  apply Algebra.TensorProduct.includeLeft_injective
    (R := K) (S := K) (A := CliffordAlgebra P₁) (B := CliffordAlgebra P₂)
    (FaithfulSMul.algebraMap_injective K (CliffordAlgebra P₂))
  have h := congrArg (GradedTensorProduct.auxEquiv K (evenOdd P₁) (evenOdd P₂)) hxy
  rw [auxEquiv_includeLeft, auxEquiv_includeLeft] at h
  exact (decomposeTensorEquiv P₁ P₂).injective h

/-- The Clifford-algebra map induced by the inclusion of the left summand of an orthogonal product
is injective when the left Clifford algebra is flat and scalar action on the right Clifford algebra
is faithful. -/
theorem map_inl_injective (P₁ : QuadraticForm K N₁) (P₂ : QuadraticForm K N₂)
    [Module.Flat K (CliffordAlgebra P₁)] [FaithfulSMul K (CliffordAlgebra P₂)] :
    Function.Injective (map (QuadraticMap.Isometry.inl P₁ P₂)) := by
  intro x y hxy
  apply gradedTensorIncludeLeft_injective P₁ P₂
  apply (prodEquiv P₁ P₂).symm.injective
  simpa using hxy

/-- The Clifford-algebra map induced by the inclusion of the right summand of an orthogonal product
is injective when the right Clifford algebra is flat and scalar action on the left Clifford algebra
is faithful. -/
theorem map_inr_injective (P₁ : QuadraticForm K N₁) (P₂ : QuadraticForm K N₂)
    [Module.Flat K (CliffordAlgebra P₂)] [FaithfulSMul K (CliffordAlgebra P₁)] :
    Function.Injective (map (QuadraticMap.Isometry.inr P₁ P₂)) := by
  have hinr : QuadraticMap.Isometry.inr P₁ P₂ =
      (QuadraticMap.IsometryEquiv.prodComm P₂ P₁).toIsometry.comp
        (QuadraticMap.Isometry.inl P₂ P₁) :=
    QuadraticMap.Isometry.ext fun _ ↦ by simp
  have hequiv : ⇑(map (QuadraticMap.IsometryEquiv.prodComm P₂ P₁).toIsometry) =
      ⇑(equivOfIsometry (QuadraticMap.IsometryEquiv.prodComm P₂ P₁)) :=
    funext fun x ↦ (equivOfIsometry_apply _ x).symm
  rw [hinr, ← map_comp_map, AlgHom.coe_comp, hequiv]
  exact (equivOfIsometry (QuadraticMap.IsometryEquiv.prodComm P₂ P₁)).injective.comp
    (map_inl_injective P₂ P₁)

end OrthogonalProduct

end CliffordAlgebra

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The grade involution commutes with the algebra map of exterior algebras induced by a linear
map. -/
@[simp]
theorem map_involute (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    map f (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm R N)) (map f x) :=
  -- `ExteriorAlgebra.map f` is by definition the Clifford-algebra map of `f`, viewed as an
  -- isometry of the zero quadratic forms.
  CliffordAlgebra.map_involute { f with map_app' := fun _ ↦ rfl } x

end ExteriorAlgebra
