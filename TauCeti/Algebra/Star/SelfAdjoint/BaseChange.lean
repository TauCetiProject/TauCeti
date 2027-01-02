/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Star.Basic
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Algebra.Star.SelfAdjoint.SkewUnit
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Self-adjoint parts over a quadratic algebra with involution

Let `E` be a commutative algebra over a field `F` with an involution `star`, such that `F` is
exactly the fixed ring of `star` and `E` contains a unit `t` with `star t = -t`. Over a field of
characteristic different from `2` this describes a quadratic étale algebra `E / F` with its
nontrivial involution, such as `ℂ / ℝ` with `t = i`, a quadratic field extension `F(√d) / F`
with `t = √d`, or the split algebra `F × F` with `t = (1, -1)`. (For the split algebra the
involution is the swap of the two factors; Mathlib's `star` on a product acts factorwise, so this
case needs a carrier whose `star` is the swap.)

For an `E`-module `A` with a compatible conjugate-linear involution `star`, such as the matrices
over `E` with conjugate transposition, the self-adjoint elements form an `F`-structure on `A`:

* every scalar is `a + b t` with `a b : F` (`TauCeti.exists_algebraMap_add_algebraMap_mul_eq`),
  so `E` is a quadratic algebra over `F` (`TauCeti.isQuadraticExtension_of_mem_skewAdjoint`),
  hence artinian (`TauCeti.isArtinianRing_of_mem_skewAdjoint`), and reduced
  (`TauCeti.isReduced_of_mem_skewAdjoint`), with norm `N c = star c * c`
  (`TauCeti.algebraMap_norm_eq_star_mul_self`);
* multiplication by `t` identifies the skew-adjoint elements of `A` with the self-adjoint ones
  (`TauCeti.skewAdjointEquivSelfAdjoint`);
* `c ⊗ₜ x ↦ c • x` identifies `E ⊗[F] selfAdjoint A` with `A`
  (`TauCeti.selfAdjointBaseChangeEquiv`), so the `F`-dimension of the self-adjoint part is the
  `E`-dimension of `A` (`TauCeti.finrank_selfAdjoint_submodule_eq`);
* an `E`-linear map `f` commuting with `star` restricts to `F`-linear maps of the self-adjoint and
  skew-adjoint parts, and both restrictions have determinant `det f`
  (`LinearMap.algebraMap_det_restrictSelfAdjoint`, `LinearMap.det_restrictSkewAdjoint`).

The determinant statement is what computes the modulus of a Siegel parabolic subgroup of a
unitary group: its unipotent radical is a space of hermitian (or skew-hermitian) matrices, and the
Levi factor acts on it through an `E`-linear map commuting with conjugate transposition.

For `ℂ / ℝ` and an arbitrary conjugation in place of `star`, the descent statement is
`TauCeti.realPointsEquiv`.
-/

public section

open scoped TensorProduct

open Module (finrank)

namespace TauCeti

section CommRing

variable {F E : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] {t : Eˣ}

omit [StarMul F] [TrivialStar F] in
variable [Invertible (2 : F)] in
/-- If `F` is the fixed ring of the involution of `E` and `t` is a skew-adjoint unit, every
element of `E` is `a + b t` with `a b : F`. -/
theorem exists_algebraMap_add_algebraMap_mul_eq
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (c : E) :
    ∃ a b : F, algebraMap F E a + algebraMap F E b * t = c := by
  obtain ⟨a, ha⟩ := hfix _ (selfAdjointPartAddHom F c).property
  obtain ⟨b, hb⟩ := hfix _ (selfAdjointPartAddHom F (((t⁻¹ : Eˣ) : E) • c)).property
  refine ⟨a, b, ?_⟩
  rw [ha, hb, mul_comm, ← smul_eq_mul]
  exact selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul F ht c


variable {A : Type*} [AddCommGroup A] [Module F A] [Module E A] [IsScalarTower F E A]
  [StarAddMonoid A] [StarModule F A] [StarModule E A]

/-- **Hermitian coordinates on skew-adjoint elements**: multiplication by a skew-adjoint unit `t`
of `E` identifies the skew-adjoint elements of `A` with the self-adjoint ones. -/
noncomputable def skewAdjointEquivSelfAdjoint (t : Eˣ) (ht : (t : E) ∈ skewAdjoint E) :
    skewAdjoint.submodule F A ≃ₗ[F] selfAdjoint.submodule F A where
  toFun x := ⟨(t : E) • (x : A), isSelfAdjoint_smul_of_mem_skewAdjoint ht x.property⟩
  invFun y := ⟨((t⁻¹ : Eˣ) : E) • (y : A),
    IsSelfAdjoint.smul_mem_skewAdjoint (Units.inv_mem_skewAdjoint ht) y.property⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' a x := Subtype.ext (smul_comm _ _ _)
  left_inv x := Subtype.ext (by simp [smul_smul])
  right_inv y := Subtype.ext (by simp [smul_smul])

@[simp]
theorem coe_skewAdjointEquivSelfAdjoint_apply {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E)
    (x : skewAdjoint.submodule F A) :
    (skewAdjointEquivSelfAdjoint t ht x : A) = (t : E) • (x : A) :=
  (rfl)

@[simp]
theorem coe_skewAdjointEquivSelfAdjoint_symm_apply {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E)
    (y : selfAdjoint.submodule F A) :
    ((skewAdjointEquivSelfAdjoint t ht).symm y : A) = ((t⁻¹ : Eˣ) : E) • (y : A) :=
  (rfl)

end CommRing

section Field

variable {F E : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [Invertible (2 : F)] {t : Eˣ}

variable [StarModule F E] in
/-- If `F` is the fixed ring of the involution of `E` and `t` is a skew-adjoint unit, then `E` is
a quadratic algebra over `F`, with basis `1, t`. -/
theorem isQuadraticExtension_of_mem_skewAdjoint [Nontrivial E]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) : Algebra.IsQuadraticExtension F E := by
  have hli : LinearIndependent F ![1, (t : E)] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
    have hsa (c : F) : IsSelfAdjoint (c • (1 : E)) := (IsSelfAdjoint.all c).smul (.one E)
    obtain ⟨ha, hb⟩ := IsSelfAdjoint.eq_zero_of_add_smul_eq_zero F (hsa a) (hsa b) ht <| by
      rwa [smul_comm, smul_eq_mul, mul_one]
    simp only [← Algebra.algebraMap_eq_smul_one, map_eq_zero_iff _ (algebraMap F E).injective]
      at ha hb
    exact ⟨ha, hb⟩
  have hsp : ⊤ ≤ Submodule.span F (Set.range ![1, (t : E)]) := by
    rintro c -
    obtain ⟨a, b, rfl⟩ := exists_algebraMap_add_algebraMap_mul_eq hfix ht c
    rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := Module.Basis.mk hli hsp
  exact { toFree := .of_basis B
          finrank_eq_two' := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin] }

variable [StarModule F E] in
/-- A quadratic algebra over a field, as in `isQuadraticExtension_of_mem_skewAdjoint`, is
artinian. -/
theorem isArtinianRing_of_mem_skewAdjoint [Nontrivial E]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) : IsArtinianRing E := by
  have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
  have : Module.Finite F E :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  exact IsArtinianRing.of_finite F E

variable [StarModule F E] in
/-- If `2` is invertible in the field `F`, the fixed ring of the involution of `E` is `F` and there
is a skew-adjoint unit, then `E` is reduced. -/
theorem isReduced_of_mem_skewAdjoint
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) : IsReduced E := by
  nontriviality E
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_algebraMap_add_algebraMap_mul_eq hfix ht x
  have h0 {c : F} (hc : IsNilpotent (algebraMap F E c)) : c = 0 :=
    ((IsNilpotent.map_iff (algebraMap F E).injective).1 hc).eq_zero
  -- the trace `2 a` of the nilpotent element `a + b t` is nilpotent, so `a = 0`
  have ha : a = 0 := by
    have hs : IsNilpotent (star (algebraMap F E a + algebraMap F E b * t)) := hx.map (starRingEnd E)
    have htr : (algebraMap F E a + algebraMap F E b * t) +
        star (algebraMap F E a + algebraMap F E b * t) = algebraMap F E (2 * a) := by
      simp only [star_add, star_mul, star_algebraMap, skewAdjoint.mem_iff.1 ht, map_mul, map_ofNat]
      ring
    have h := htr ▸ (Commute.all _ _).isNilpotent_add hx hs
    exact (mul_eq_zero.1 (h0 h)).resolve_left (isUnit_of_invertible 2).ne_zero
  have hb : b = 0 := by
    rw [ha, map_zero, zero_add] at hx
    have h := (Commute.all _ ((t⁻¹ : Eˣ) : E)).isNilpotent_mul_right hx
    rw [Units.mul_inv_cancel_right] at h
    exact h0 h
  simp [ha, hb]

variable [StarModule F E] in
/-- **The norm of a quadratic algebra with involution** is `N c = star c * c`, when `F` is the
fixed ring of the involution and there is a skew-adjoint unit. -/
theorem algebraMap_norm_eq_star_mul_self
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (c : E) :
    algebraMap F E (Algebra.norm F c) = star c * c := by
  nontriviality E
  have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
  have htt := skewAdjoint.mem_iff.mp ht
  obtain ⟨d, hd⟩ := hfix ((t : E) ^ 2) (by rw [IsSelfAdjoint, star_pow, htt, neg_sq])
  have hnot : (t : E) ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, ha⟩
    exact t.ne_zero (IsSelfAdjoint.eq_zero_of_mem_skewAdjoint F (ha ▸ star_algebraMap a) ht)
  obtain ⟨a, b, rfl⟩ := exists_algebraMap_add_algebraMap_mul_eq hfix ht c
  rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hnot hd.symm]
  simp only [star_add, star_mul, htt, star_algebraMap, map_sub, map_mul, map_pow, hd]
  ring

variable {A : Type*} [AddCommGroup A] [Module F A] [Module E A] [IsScalarTower F E A]
  [StarAddMonoid A] [StarModule F A] [StarModule E A]


omit [Module E A] [IsScalarTower F E A] [StarModule E A] in
/-- Every element of `E ⊗[F] selfAdjoint A` is `1 ⊗ₜ p + t ⊗ₜ q`. -/
private theorem exists_one_tmul_add_tmul_eq
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (z : E ⊗[F] selfAdjoint.submodule F A) :
    ∃ p q : selfAdjoint.submodule F A, (1 : E) ⊗ₜ p + (t : E) ⊗ₜ q = z := by
  induction z using TensorProduct.inductionOn with
  | tmul c s =>
    obtain ⟨a, b, rfl⟩ := exists_algebraMap_add_algebraMap_mul_eq hfix ht c
    refine ⟨a • s, b • s, ?_⟩
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul,
      Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    exact ⟨p + p', q + q', by simp only [TensorProduct.tmul_add]; abel⟩

/-- `c ⊗ₜ x ↦ c • x` is injective on `E ⊗[F] selfAdjoint A`. -/
private theorem liftBaseChange_subtype_selfAdjoint_injective
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) :
    Function.Injective ((selfAdjoint.submodule F A).subtype.liftBaseChange E) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
  obtain ⟨p, q, rfl⟩ := exists_one_tmul_add_tmul_eq hfix ht z
  simp only [map_add, LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply] at hz
  obtain ⟨hp, hq⟩ := IsSelfAdjoint.eq_zero_of_add_smul_eq_zero F p.property q.property ht hz
  rw [show p = 0 from Subtype.ext hp, show q = 0 from Subtype.ext hq, TensorProduct.tmul_zero,
    TensorProduct.tmul_zero, add_zero]

/-- `c ⊗ₜ x ↦ c • x` is surjective onto `A`, by
`TauCeti.selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul`. -/
private theorem liftBaseChange_subtype_selfAdjoint_surjective (ht : (t : E) ∈ skewAdjoint E) :
    Function.Surjective ((selfAdjoint.submodule F A).subtype.liftBaseChange E) := fun x ↦
  ⟨(1 : E) ⊗ₜ ⟨_, (selfAdjointPartAddHom F x).property⟩ +
      (t : E) ⊗ₜ ⟨_, (selfAdjointPartAddHom F (((t⁻¹ : Eˣ) : E) • x)).property⟩, by
    simp only [map_add, LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]
    exact selfAdjointPartAddHom_add_smul_selfAdjointPartAddHom_inv_smul F ht x⟩

variable (A) in
/-- **The self-adjoint elements form an `F`-structure**: if `F` is the fixed ring of the
involution of `E` and `E` has a skew-adjoint unit, then `c ⊗ₜ x ↦ c • x` is an isomorphism
`E ⊗[F] selfAdjoint A ≃ₗ[E] A`. -/
noncomputable def selfAdjointBaseChangeEquiv
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) :
    E ⊗[F] selfAdjoint.submodule F A ≃ₗ[E] A :=
  LinearEquiv.ofBijective ((selfAdjoint.submodule F A).subtype.liftBaseChange E)
    ⟨liftBaseChange_subtype_selfAdjoint_injective hfix ht,
      liftBaseChange_subtype_selfAdjoint_surjective ht⟩

@[simp]
theorem selfAdjointBaseChangeEquiv_tmul
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) (c : E) (x : selfAdjoint.submodule F A) :
    selfAdjointBaseChangeEquiv A hfix ht (c ⊗ₜ x) = c • (x : A) :=
  (rfl)

variable (F A) in
/-- **The self-adjoint part has the dimension of the whole module**: the `F`-dimension of the
self-adjoint elements of `A` is the `E`-dimension of `A`. For the `n × n` matrices over a
quadratic algebra `E / F` this is `n ^ 2`. -/
theorem finrank_selfAdjoint_submodule_eq [Nontrivial E]
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E))
    (ht : (t : E) ∈ skewAdjoint E) :
    finrank F (selfAdjoint.submodule F A) = finrank E A := by
  rw [← (selfAdjointBaseChangeEquiv A hfix ht).finrank_eq, Module.finrank_baseChange]

end Field

end TauCeti

namespace LinearMap

open TauCeti

variable {E A : Type*} [CommRing E] [AddCommGroup A] [Module E A] [StarAddMonoid A]

section CommRing

variable {F : Type*} [CommRing F] [StarMul F] [TrivialStar F] [Algebra F E] [Module F A]
  [IsScalarTower F E A] [StarModule F A]

variable (F) in
/-- An `E`-linear map commuting with `star`, restricted to an `F`-linear endomorphism of the
self-adjoint elements. -/
def restrictSelfAdjoint (f : A →ₗ[E] A) (hf : ∀ x, f (star x) = star (f x)) :
    selfAdjoint.submodule F A →ₗ[F] selfAdjoint.submodule F A :=
  (f.restrictScalars F).restrict fun x hx ↦
    selfAdjoint.mem_iff.mpr (by rw [restrictScalars_apply, ← hf, selfAdjoint.mem_iff.mp hx])

@[simp]
theorem coe_restrictSelfAdjoint_apply (f : A →ₗ[E] A) (hf : ∀ x, f (star x) = star (f x))
    (x : selfAdjoint.submodule F A) : (f.restrictSelfAdjoint F hf x : A) = f x :=
  (rfl)

variable (F) in
/-- An `E`-linear map commuting with `star`, restricted to an `F`-linear endomorphism of the
skew-adjoint elements. -/
def restrictSkewAdjoint (f : A →ₗ[E] A) (hf : ∀ x, f (star x) = star (f x)) :
    skewAdjoint.submodule F A →ₗ[F] skewAdjoint.submodule F A :=
  (f.restrictScalars F).restrict fun x hx ↦
    skewAdjoint.mem_iff.mpr
      (by rw [restrictScalars_apply, ← hf, skewAdjoint.mem_iff.mp hx, map_neg])

@[simp]
theorem coe_restrictSkewAdjoint_apply (f : A →ₗ[E] A) (hf : ∀ x, f (star x) = star (f x))
    (x : skewAdjoint.submodule F A) : (f.restrictSkewAdjoint F hf x : A) = f x :=
  (rfl)

variable [StarRing E] [StarModule E A]

/-- **The determinant of the skew-adjoint restriction**: an `E`-linear map commuting with `star`
has the same determinant on the skew-adjoint elements as on the self-adjoint ones, because
multiplication by a skew-adjoint unit of `E` intertwines the two restrictions. -/
theorem det_restrictSkewAdjoint {t : Eˣ} (ht : (t : E) ∈ skewAdjoint E) (f : A →ₗ[E] A)
    (hf : ∀ x, f (star x) = star (f x)) :
    LinearMap.det (f.restrictSkewAdjoint F hf) = LinearMap.det (f.restrictSelfAdjoint F hf) := by
  rw [← LinearMap.det_conj (f.restrictSkewAdjoint F hf) (skewAdjointEquivSelfAdjoint t ht)]
  congr 1
  ext y
  simp [smul_smul]

end CommRing

section Field

variable {F : Type*} [Field F] [StarMul F] [TrivialStar F] [Algebra F E] [Module F A]
  [IsScalarTower F E A] [StarModule F A] [StarRing E] [StarModule E A] [StarModule F E]
  [Invertible (2 : F)]

/-- **The determinant of the self-adjoint restriction**: if `F` is the fixed ring of the
involution of `E` and `E` has a skew-adjoint unit, an `E`-linear map `f` commuting with `star`
has the same determinant as its restriction to the self-adjoint elements. Indeed `f` is the base
change of that restriction along `TauCeti.selfAdjointBaseChangeEquiv`. -/
theorem algebraMap_det_restrictSelfAdjoint
    (hfix : ∀ c : E, IsSelfAdjoint c → c ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (f : A →ₗ[E] A) (hf : ∀ x, f (star x) = star (f x)) :
    algebraMap F E (LinearMap.det (f.restrictSelfAdjoint F hf)) = LinearMap.det f := by
  nontriviality E
  let e := selfAdjointBaseChangeEquiv A hfix ht
  let g := f.restrictSelfAdjoint F hf
  by_cases hfin : Module.Finite F (selfAdjoint.submodule F A)
  · have hcomm : f ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ g.baseChange E := by
      ext x
      simp [e, g]
    have hf' : f = (e.toLinearMap ∘ₗ g.baseChange E) ∘ₗ e.symm.toLinearMap :=
      (LinearEquiv.eq_comp_toLinearMap_symm _ _).mpr hcomm
    conv_rhs => rw [hf', LinearMap.comp_assoc]
    rw [LinearMap.det_conj, LinearMap.det_baseChange]
  · have := isQuadraticExtension_of_mem_skewAdjoint hfix ht
    have : Module.Finite F E := Module.finite_of_finrank_eq_succ
      (Algebra.IsQuadraticExtension.finrank_eq_two F E)
    have hfinA : ¬Module.Finite E A := by
      intro _
      have : Module.Finite F A := Module.Finite.trans E A
      exact hfin inferInstance
    rw [LinearMap.det_eq_one_of_not_module_finite hfin, LinearMap.det_eq_one_of_not_module_finite
      hfinA, map_one]

end Field

end LinearMap
