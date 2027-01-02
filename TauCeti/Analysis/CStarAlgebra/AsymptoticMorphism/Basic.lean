/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Topology.ContinuousMap.Bounded.Tendsto
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Contraction
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Topology.Order.Compact
public import TauCeti.Topology.ContinuousMap.Bounded.CompLeft

/-!
# Asymptotic morphisms of C⋆-algebras

An asymptotic morphism from a C⋆-algebra `A` to a C⋆-algebra `B` is a family of maps
`φ t : A → B`, `t ≥ 1`, continuous in `t`, whose additivity, scalar, multiplicativity and star
defects tend to `0` in norm as `t → ∞` (Connes–Higson; Blackadar, Definition 25.1.1). No bound,
linearity or separability is required.

Such a family is automatically asymptotically contractive, so it induces a `⋆`-homomorphism into
the asymptotic algebra, the quotient of the bounded continuous functions `[1, ∞) →ᵇ B` by those
tending to `0` (Blackadar, Propositions 25.1.3 and 25.1.4(a)). Two asymptotic morphisms are
equivalent when their difference tends to `0` pointwise, and the equivalence classes are exactly
the `⋆`-homomorphisms from `A` into the asymptotic algebra.

## Main declarations

* `TauCeti.AsymptoticMorphism`: asymptotic morphisms.
* `TauCeti.AsymptoticMorphism.limsup_norm_apply_le`: asymptotic contractivity.
* `TauCeti.AsymptoticAlgebra`: the asymptotic algebra of `B`, and
  `TauCeti.AsymptoticAlgebra.map`, its functoriality.
* `TauCeti.AsymptoticMorphism.toNonUnitalStarAlgHom`: the induced `⋆`-homomorphism.
* `TauCeti.AsymptoticMorphism.Equivalent`: asymptotic equivalence, and
  `TauCeti.AsymptoticMorphism.equivalenceClassesEquiv` identifying its classes with
  `⋆`-homomorphisms into the asymptotic algebra.
* `NonUnitalStarAlgHom.toAsymptoticMorphism`, `TauCeti.AsymptoticMorphism.postcomp` and
  `TauCeti.AsymptoticMorphism.precomp`: functoriality.
* `TauCeti.AsymptoticMorphism.reparam`: reparametrization along a function tending to infinity.

## References

* A. Connes and N. Higson, *Déformations, morphismes asymptotiques et K-théorie bivariante*,
  C. R. Acad. Sci. Paris Sér. I Math. 311 (1990), 101–106.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, §25.1.
-/

public section

open Filter Topology BoundedContinuousFunction
open scoped CStarAlgebra

namespace TauCeti

/-- An asymptotic morphism of C⋆-algebras: a family of maps `A → B` indexed by `t ≥ 1`,
continuous in `t`, which is asymptotically additive, homogeneous, multiplicative and
star-preserving. -/
structure AsymptoticMorphism (A B : Type*) [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] where
  /-- The underlying family of maps. Use the coercion to functions instead. -/
  toFun : Set.Ici (1 : ℝ) → A → B
  continuous_toFun : ∀ a, Continuous fun t ↦ toFun t a
  tendsto_add_toFun : ∀ a b,
    Tendsto (fun t ↦ toFun t (a + b) - (toFun t a + toFun t b)) atTop (𝓝 0)
  tendsto_smul_toFun : ∀ (z : ℂ) a, Tendsto (fun t ↦ toFun t (z • a) - z • toFun t a) atTop (𝓝 0)
  tendsto_mul_toFun : ∀ a b, Tendsto (fun t ↦ toFun t (a * b) - toFun t a * toFun t b) atTop (𝓝 0)
  tendsto_star_toFun : ∀ a, Tendsto (fun t ↦ toFun t (star a) - star (toFun t a)) atTop (𝓝 0)

/-- The asymptotic algebra of `B`: bounded continuous functions `[1, ∞) → B` modulo those
tending to `0` at infinity. -/
abbrev AsymptoticAlgebra (B : Type*) [NonUnitalCStarAlgebra B] : Type _ :=
  (Set.Ici (1 : ℝ) →ᵇ B) ⧸ tendstoZeroIdeal B (atTop : Filter (Set.Ici (1 : ℝ)))

namespace AsymptoticAlgebra

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- The quotient map onto the asymptotic algebra. -/
noncomputable def mk : (Set.Ici (1 : ℝ) →ᵇ B) →⋆ₙₐ[ℂ] AsymptoticAlgebra B :=
  TwoSidedIdeal.Quotient.mkStarAlgHom _

theorem mk_surjective : Function.Surjective (mk (B := B)) :=
  TwoSidedIdeal.Quotient.mkStarAlgHom_surjective _

theorem mk_eq_mkStarAlgHom :
    mk (B := B) =
      TwoSidedIdeal.Quotient.mkStarAlgHom (tendstoZeroIdeal B (atTop : Filter (Set.Ici (1 : ℝ)))) :=
  (rfl)

theorem mk_apply (f : Set.Ici (1 : ℝ) →ᵇ B) :
    mk f = TwoSidedIdeal.Quotient.mk
      (tendstoZeroIdeal B (atTop : Filter (Set.Ici (1 : ℝ)))) f := by
  rw [mk_eq_mkStarAlgHom, TwoSidedIdeal.Quotient.mkStarAlgHom_apply]

theorem mk_eq_mk_iff {f g : Set.Ici (1 : ℝ) →ᵇ B} :
    mk f = mk g ↔ Tendsto (fun t ↦ f t - g t) atTop (𝓝 0) := by
  simp only [mk_apply, TwoSidedIdeal.Quotient.eq, mem_tendstoZeroIdeal, FunLike.coe_sub, Pi.sub_def]

@[simp]
theorem mk_eq_zero_iff {f : Set.Ici (1 : ℝ) →ᵇ B} : mk f = 0 ↔ Tendsto f atTop (𝓝 0) := by
  rw [← map_zero (mk (B := B)), mk_eq_mk_iff]
  simp

variable {C D : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

/-- The `⋆`-homomorphism of asymptotic algebras induced by `g`, by pointwise composition. -/
noncomputable def map (g : B →⋆ₙₐ[ℂ] C) : AsymptoticAlgebra B →⋆ₙₐ[ℂ] AsymptoticAlgebra C :=
  TwoSidedIdeal.Quotient.liftStarAlgHom _
    (mk.comp (g.compLeftContinuousBounded (Set.Ici (1 : ℝ))
      (LipschitzWith.mk_one (NonUnitalStarAlgHom.dist_apply_le g)))) fun f hf ↦ by
      rw [NonUnitalStarAlgHom.comp_apply, mk_eq_zero_iff]
      exact (((map_continuous g).tendsto' 0 0 (map_zero g)).comp (mem_tendstoZeroIdeal.1 hf)).congr
        fun t ↦ (NonUnitalStarAlgHom.compLeftContinuousBounded_apply _ g _ f t).symm

@[simp]
theorem map_mk (g : B →⋆ₙₐ[ℂ] C) (f : Set.Ici (1 : ℝ) →ᵇ B) :
    map g (mk f) =
      mk (g.compLeftContinuousBounded (Set.Ici (1 : ℝ))
        (LipschitzWith.mk_one (NonUnitalStarAlgHom.dist_apply_le g)) f) := by
  rw [map, mk_apply f, TwoSidedIdeal.Quotient.liftStarAlgHom_mk, NonUnitalStarAlgHom.comp_apply]

@[simp]
theorem map_id : map (.id ℂ B) = .id ℂ (AsymptoticAlgebra B) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective x
    rw [map_mk]
    exact congrArg mk (BoundedContinuousFunction.ext fun _ ↦ by simp)

theorem map_comp (g : C →⋆ₙₐ[ℂ] D) (f : B →⋆ₙₐ[ℂ] C) : map (g.comp f) = (map g).comp (map f) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    obtain ⟨h, rfl⟩ := mk_surjective x
    rw [NonUnitalStarAlgHom.comp_apply, map_mk, map_mk, map_mk]
    exact congrArg mk (BoundedContinuousFunction.ext fun _ ↦ by simp)

end AsymptoticAlgebra

namespace AsymptoticMorphism

variable {A B C A' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra A']

instance : FunLike (AsymptoticMorphism A B) (Set.Ici (1 : ℝ)) (A → B) where
  coe := toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr

@[simp]
theorem coe_mk (f : Set.Ici (1 : ℝ) → A → B) (h₁ h₂ h₃ h₄ h₅) :
    ⇑(⟨f, h₁, h₂, h₃, h₄, h₅⟩ : AsymptoticMorphism A B) = f := (rfl)

@[ext]
theorem ext {φ ψ : AsymptoticMorphism A B} (h : ∀ t a, φ t a = ψ t a) : φ = ψ :=
  DFunLike.ext _ _ fun t ↦ funext (h t)

variable (φ ψ χ : AsymptoticMorphism A B)

protected theorem continuous (a : A) : Continuous fun t ↦ φ t a := φ.continuous_toFun a

theorem tendsto_add (a b : A) : Tendsto (fun t ↦ φ t (a + b) - (φ t a + φ t b)) atTop (𝓝 0) :=
  φ.tendsto_add_toFun a b

theorem tendsto_smul (z : ℂ) (a : A) : Tendsto (fun t ↦ φ t (z • a) - z • φ t a) atTop (𝓝 0) :=
  φ.tendsto_smul_toFun z a

theorem tendsto_mul (a b : A) : Tendsto (fun t ↦ φ t (a * b) - φ t a * φ t b) atTop (𝓝 0) :=
  φ.tendsto_mul_toFun a b

theorem tendsto_star (a : A) : Tendsto (fun t ↦ φ t (star a) - star (φ t a)) atTop (𝓝 0) :=
  φ.tendsto_star_toFun a

theorem tendsto_apply_zero : Tendsto (fun t ↦ φ t 0) atTop (𝓝 0) := by
  simpa using φ.tendsto_smul 0 0

private theorem eventually_norm_apply_le_one_add {a : A} (ha : ‖a‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖φ t a‖ ≤ 1 + ε := by
  obtain ⟨c, hc, hca⟩ := CStarAlgebra.exists_isSelfAdjoint_mul_self_add a ha
  have hw : Tendsto (fun t ↦ φ t c * φ t c + φ t c + φ t c + φ t (star a) * φ t a)
      atTop (𝓝 0) := by
    have h := φ.tendsto_apply_zero.sub
      ((φ.tendsto_add (c * c + c + c) (star a * a)).add <| (φ.tendsto_add (c * c + c) c).add <|
        (φ.tendsto_add (c * c) c).add <| (φ.tendsto_mul c c).add (φ.tendsto_mul (star a) a))
    simp only [add_zero, sub_zero, hca] at h
    refine h.congr fun t ↦ ?_
    abel
  have hk : Tendsto (fun t ↦ (2⁻¹ : ℝ) • (φ t c - star (φ t c))) atTop (𝓝 0) := by
    have h := φ.tendsto_star c
    rw [hc.star_eq] at h
    simpa only [smul_zero] using h.const_smul (2⁻¹ : ℝ)
  have hsmall := hw.norm.add (hk.norm.pow 2)
  rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsmall
  filter_upwards [hsmall.eventually_le_const hε,
    (φ.tendsto_star a).norm.eventually_le_const (norm_zero.trans_lt hε)] with t h1 h2
  have h3 := CStarAlgebra.norm_sq_le_one_add_norm_defects (φ t a) (φ t (star a)) (φ t c)
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (φ t a))
  nlinarith [norm_nonneg (φ t a)]

/-- An asymptotic morphism is eventually almost contractive at each point. -/
theorem eventually_norm_apply_le (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖φ t a‖ ≤ ‖a‖ + ε := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using φ.tendsto_apply_zero.norm.eventually_le_const (norm_zero.trans_lt hε)
  have hr : 0 < ‖a‖ := norm_pos_iff.2 ha
  set b : A := (‖a‖ : ℂ)⁻¹ • a with hb
  have hb1 : ‖b‖ ≤ 1 := by
    rw [hb, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hr.ne']
  have hab : (‖a‖ : ℂ) • b = a := by
    rw [hb, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  have h := φ.tendsto_smul (‖a‖ : ℂ) b
  rw [hab] at h
  filter_upwards [h.norm.eventually_le_const (norm_zero.trans_lt (half_pos hε)),
    φ.eventually_norm_apply_le_one_add hb1 (div_pos (half_pos hε) hr)] with t h1 h2
  have h3 := norm_le_norm_add_norm_sub' (φ t a) ((‖a‖ : ℂ) • φ t b)
  rw [norm_smul, Complex.norm_real, norm_norm] at h3
  have h4 := mul_le_mul_of_nonneg_left h2 hr.le
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne'] at h4
  linarith

theorem exists_norm_apply_le (a : A) : ∃ C, ∀ t, ‖φ t a‖ ≤ C :=
  (φ.continuous a).exists_forall_norm_le_of_eventually_le (φ.eventually_norm_apply_le a one_pos)

/-- **Asymptotic contractivity** (Blackadar, Proposition 25.1.3). -/
theorem limsup_norm_apply_le (a : A) : limsup (fun t ↦ ‖φ t a‖) atTop ≤ ‖a‖ :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _) (φ.eventually_norm_apply_le a hε)

/-- The trajectory `t ↦ φ t a` as a bounded continuous function. -/
noncomputable def trajectory (a : A) : Set.Ici (1 : ℝ) →ᵇ B :=
  .ofNormedAddCommGroup (fun t ↦ φ t a) (φ.continuous a) (φ.exists_norm_apply_le a).choose
    (φ.exists_norm_apply_le a).choose_spec

@[simp]
theorem trajectory_apply (a : A) (t : Set.Ici (1 : ℝ)) : φ.trajectory a t = φ t a := (rfl)

/-- The `⋆`-homomorphism into the asymptotic algebra induced by an asymptotic morphism
(Blackadar, Proposition 25.1.4(a)). -/
noncomputable def toNonUnitalStarAlgHom : A →⋆ₙₐ[ℂ] AsymptoticAlgebra B where
  toFun a := AsymptoticAlgebra.mk (φ.trajectory a)
  map_smul' z a := by
    rw [MonoidHom.id_apply, ← map_smul, AsymptoticAlgebra.mk_eq_mk_iff]
    simpa using φ.tendsto_smul z a
  map_zero' := by
    rw [← map_zero (AsymptoticAlgebra.mk (B := B)), AsymptoticAlgebra.mk_eq_mk_iff]
    simpa using φ.tendsto_apply_zero
  map_add' a b := by
    rw [← map_add, AsymptoticAlgebra.mk_eq_mk_iff]
    simpa using φ.tendsto_add a b
  map_mul' a b := by
    rw [← map_mul, AsymptoticAlgebra.mk_eq_mk_iff]
    simpa using φ.tendsto_mul a b
  map_star' a := by
    rw [← map_star, AsymptoticAlgebra.mk_eq_mk_iff]
    simpa using φ.tendsto_star a

@[simp]
theorem toNonUnitalStarAlgHom_apply (a : A) :
    φ.toNonUnitalStarAlgHom a = AsymptoticAlgebra.mk (φ.trajectory a) := (rfl)

/-- A family of bounded continuous functions lifting a `⋆`-homomorphism into the asymptotic
algebra is an asymptotic morphism. -/
def _root_.NonUnitalStarAlgHom.liftAsymptoticMorphism (F : A →⋆ₙₐ[ℂ] AsymptoticAlgebra B)
    (f : A → (Set.Ici (1 : ℝ) →ᵇ B))
    (hf : ∀ a, AsymptoticAlgebra.mk (f a) = F a) : AsymptoticMorphism A B where
  toFun t a := f a t
  continuous_toFun a := (f a).continuous
  tendsto_add_toFun a b := by
    have h : AsymptoticAlgebra.mk (f (a + b)) = AsymptoticAlgebra.mk (f a + f b) := by
      simp only [map_add, hf]
    simpa using AsymptoticAlgebra.mk_eq_mk_iff.1 h
  tendsto_smul_toFun z a := by
    have h : AsymptoticAlgebra.mk (f (z • a)) = AsymptoticAlgebra.mk (z • f a) := by
      simp only [map_smul, hf]
    simpa using AsymptoticAlgebra.mk_eq_mk_iff.1 h
  tendsto_mul_toFun a b := by
    have h : AsymptoticAlgebra.mk (f (a * b)) = AsymptoticAlgebra.mk (f a * f b) := by
      simp only [map_mul, hf]
    simpa using AsymptoticAlgebra.mk_eq_mk_iff.1 h
  tendsto_star_toFun a := by
    have h : AsymptoticAlgebra.mk (f (star a)) = AsymptoticAlgebra.mk (star (f a)) := by
      simp only [map_star, hf]
    simpa using AsymptoticAlgebra.mk_eq_mk_iff.1 h

@[simp]
theorem _root_.NonUnitalStarAlgHom.liftAsymptoticMorphism_apply (F : A →⋆ₙₐ[ℂ] AsymptoticAlgebra B)
    (f : A → (Set.Ici (1 : ℝ) →ᵇ B)) (hf : ∀ a, AsymptoticAlgebra.mk (f a) = F a)
    (t : Set.Ici (1 : ℝ)) (a : A) : F.liftAsymptoticMorphism f hf t a = f a t := (rfl)

@[simp]
theorem _root_.NonUnitalStarAlgHom.toNonUnitalStarAlgHom_liftAsymptoticMorphism
    (F : A →⋆ₙₐ[ℂ] AsymptoticAlgebra B)
    (f : A → (Set.Ici (1 : ℝ) →ᵇ B)) (hf : ∀ a, AsymptoticAlgebra.mk (f a) = F a) :
    (F.liftAsymptoticMorphism f hf).toNonUnitalStarAlgHom = F :=
  NonUnitalStarAlgHom.ext fun a ↦ (congrArg AsymptoticAlgebra.mk (by ext t; simp)).trans (hf a)

theorem toNonUnitalStarAlgHom_surjective :
    Function.Surjective (toNonUnitalStarAlgHom : AsymptoticMorphism A B → _) := fun F ↦ by
  choose f hf using fun a ↦ AsymptoticAlgebra.mk_surjective (F a)
  exact ⟨F.liftAsymptoticMorphism f hf, F.toNonUnitalStarAlgHom_liftAsymptoticMorphism f hf⟩

/-- Asymptotic equivalence: the difference tends to `0` at every point. -/
def Equivalent : Prop := ∀ a, Tendsto (fun t ↦ φ t a - ψ t a) atTop (𝓝 0)

theorem equivalent_def : φ.Equivalent ψ ↔ ∀ a, Tendsto (fun t ↦ φ t a - ψ t a) atTop (𝓝 0) :=
  Iff.rfl

theorem equivalent_iff_toNonUnitalStarAlgHom_eq :
    φ.Equivalent ψ ↔ φ.toNonUnitalStarAlgHom = ψ.toNonUnitalStarAlgHom := by
  simp only [DFunLike.ext_iff, toNonUnitalStarAlgHom_apply, AsymptoticAlgebra.mk_eq_mk_iff,
    trajectory_apply, equivalent_def]

@[refl]
protected theorem Equivalent.refl : φ.Equivalent φ :=
  (equivalent_iff_toNonUnitalStarAlgHom_eq φ φ).2 rfl

variable {φ ψ χ}

@[symm]
protected theorem Equivalent.symm (h : φ.Equivalent ψ) : ψ.Equivalent φ :=
  (equivalent_iff_toNonUnitalStarAlgHom_eq ψ φ).2
    ((equivalent_iff_toNonUnitalStarAlgHom_eq φ ψ).1 h).symm

@[trans]
protected theorem Equivalent.trans (h : φ.Equivalent ψ) (h' : ψ.Equivalent χ) :
    φ.Equivalent χ :=
  (equivalent_iff_toNonUnitalStarAlgHom_eq φ χ).2
    (((equivalent_iff_toNonUnitalStarAlgHom_eq φ ψ).1 h).trans
      ((equivalent_iff_toNonUnitalStarAlgHom_eq ψ χ).1 h'))

variable (A B) in
/-- The setoid of asymptotic equivalence. -/
def equivalentSetoid : Setoid (AsymptoticMorphism A B) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

@[simp]
theorem equivalentSetoid_r : equivalentSetoid A B φ ψ ↔ φ.Equivalent ψ := Iff.rfl

variable (A B) in
/-- Equivalence classes of asymptotic morphisms are the `⋆`-homomorphisms into the asymptotic
algebra. -/
noncomputable def equivalenceClassesEquiv :
    Quotient (equivalentSetoid A B) ≃ (A →⋆ₙₐ[ℂ] AsymptoticAlgebra B) :=
  (Quotient.congrRight fun φ ψ ↦ equivalent_iff_toNonUnitalStarAlgHom_eq φ ψ).trans
    (Setoid.quotientKerEquivOfSurjective _ toNonUnitalStarAlgHom_surjective)

@[simp]
theorem equivalenceClassesEquiv_mk (φ : AsymptoticMorphism A B) :
    equivalenceClassesEquiv A B (Quotient.mk _ φ) = φ.toNonUnitalStarAlgHom := (rfl)

private theorem exists_forall_norm_le_of_tendsto_sub (φ : AsymptoticMorphism A B)
    (f : Set.Ici (1 : ℝ) → A → B) (a : A) (hf : Continuous fun t ↦ f t a)
    (h : Tendsto (fun t ↦ f t a - φ t a) atTop (𝓝 0)) : ∃ C, ∀ t, ‖f t a‖ ≤ C := by
  refine hf.exists_forall_norm_le_of_eventually_le (M := ‖a‖ + 1 + 1) ?_
  filter_upwards [φ.eventually_norm_apply_le a one_pos,
    h.norm.eventually_le_const (norm_zero.trans_lt one_pos)] with t h1 h2
  have := norm_le_norm_add_norm_sub' (f t a) (φ t a)
  linarith

/-- A family continuous in `t` which differs from an asymptotic morphism by a family tending to
`0` is an asymptotic morphism. -/
noncomputable def ofTendstoSub (φ : AsymptoticMorphism A B) (f : Set.Ici (1 : ℝ) → A → B)
    (hf : ∀ a, Continuous fun t ↦ f t a)
    (h : ∀ a, Tendsto (fun t ↦ f t a - φ t a) atTop (𝓝 0)) : AsymptoticMorphism A B :=
  φ.toNonUnitalStarAlgHom.liftAsymptoticMorphism
    (fun a ↦ .ofNormedAddCommGroup (fun t ↦ f t a) (hf a)
      (exists_forall_norm_le_of_tendsto_sub φ f a (hf a) (h a)).choose
      (exists_forall_norm_le_of_tendsto_sub φ f a (hf a) (h a)).choose_spec)
    fun a ↦ by
      rw [toNonUnitalStarAlgHom_apply, AsymptoticAlgebra.mk_eq_mk_iff]
      simpa using h a

@[simp]
theorem ofTendstoSub_apply (φ : AsymptoticMorphism A B) (f : Set.Ici (1 : ℝ) → A → B)
    (hf : ∀ a, Continuous fun t ↦ f t a)
    (h : ∀ a, Tendsto (fun t ↦ f t a - φ t a) atTop (𝓝 0)) (t : Set.Ici (1 : ℝ)) (a : A) :
    φ.ofTendstoSub f hf h t a = f t a := (rfl)

theorem ofTendstoSub_equivalent (φ : AsymptoticMorphism A B) (f : Set.Ici (1 : ℝ) → A → B)
    (hf : ∀ a, Continuous fun t ↦ f t a)
    (h : ∀ a, Tendsto (fun t ↦ f t a - φ t a) atTop (𝓝 0)) :
    (φ.ofTendstoSub f hf h).Equivalent φ := h

/-- Composition of an asymptotic morphism with a `⋆`-homomorphism on the target. -/
def postcomp (φ : AsymptoticMorphism A B) (g : B →⋆ₙₐ[ℂ] C) : AsymptoticMorphism A C :=
  have hg : Tendsto g (𝓝 0) (𝓝 0) := (map_continuous g).tendsto' 0 0 (map_zero g)
  { toFun := fun t a ↦ g (φ t a)
    continuous_toFun := fun a ↦ (map_continuous g).comp (φ.continuous a)
    tendsto_add_toFun := fun a b ↦ by
      simpa [Function.comp_def] using hg.comp (φ.tendsto_add a b)
    tendsto_smul_toFun := fun z a ↦ by
      simpa [Function.comp_def] using hg.comp (φ.tendsto_smul z a)
    tendsto_mul_toFun := fun a b ↦ by
      simpa [Function.comp_def] using hg.comp (φ.tendsto_mul a b)
    tendsto_star_toFun := fun a ↦ by
      simpa [Function.comp_def, map_star] using hg.comp (φ.tendsto_star a) }

@[simp]
theorem postcomp_apply (φ : AsymptoticMorphism A B) (g : B →⋆ₙₐ[ℂ] C) (t : Set.Ici (1 : ℝ))
    (a : A) : φ.postcomp g t a = g (φ t a) := (rfl)

@[simp]
theorem toNonUnitalStarAlgHom_postcomp (φ : AsymptoticMorphism A B) (g : B →⋆ₙₐ[ℂ] C) :
    (φ.postcomp g).toNonUnitalStarAlgHom = (AsymptoticAlgebra.map g).comp φ.toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun _ ↦ by
    rw [NonUnitalStarAlgHom.comp_apply, toNonUnitalStarAlgHom_apply, toNonUnitalStarAlgHom_apply,
      AsymptoticAlgebra.map_mk]
    exact congrArg _ (BoundedContinuousFunction.ext fun _ ↦ by simp)

/-- Composition of an asymptotic morphism with a `⋆`-homomorphism on the source. -/
def precomp (φ : AsymptoticMorphism A B) (g : A' →⋆ₙₐ[ℂ] A) : AsymptoticMorphism A' B where
  toFun t a := φ t (g a)
  continuous_toFun a := φ.continuous (g a)
  tendsto_add_toFun a b := by simpa only [map_add] using φ.tendsto_add (g a) (g b)
  tendsto_smul_toFun z a := by simpa only [map_smul] using φ.tendsto_smul z (g a)
  tendsto_mul_toFun a b := by simpa only [map_mul] using φ.tendsto_mul (g a) (g b)
  tendsto_star_toFun a := by simpa only [map_star] using φ.tendsto_star (g a)

@[simp]
theorem precomp_apply (φ : AsymptoticMorphism A B) (g : A' →⋆ₙₐ[ℂ] A) (t : Set.Ici (1 : ℝ))
    (a : A') : φ.precomp g t a = φ t (g a) := (rfl)

@[simp]
theorem toNonUnitalStarAlgHom_precomp (φ : AsymptoticMorphism A B) (g : A' →⋆ₙₐ[ℂ] A) :
    (φ.precomp g).toNonUnitalStarAlgHom = φ.toNonUnitalStarAlgHom.comp g :=
  NonUnitalStarAlgHom.ext fun _ ↦ congrArg AsymptoticAlgebra.mk (by ext t; simp)

@[simp]
theorem postcomp_id (φ : AsymptoticMorphism A B) : φ.postcomp (.id ℂ B) = φ := by
  ext
  simp

theorem postcomp_postcomp {D : Type*} [NonUnitalCStarAlgebra D] (φ : AsymptoticMorphism A B)
    (g : B →⋆ₙₐ[ℂ] C) (g' : C →⋆ₙₐ[ℂ] D) :
    (φ.postcomp g).postcomp g' = φ.postcomp (g'.comp g) := by
  ext
  simp

@[simp]
theorem precomp_id (φ : AsymptoticMorphism A B) : φ.precomp (.id ℂ A) = φ := by
  ext
  simp

theorem precomp_precomp {A'' : Type*} [NonUnitalCStarAlgebra A''] (φ : AsymptoticMorphism A B)
    (g : A' →⋆ₙₐ[ℂ] A) (g' : A'' →⋆ₙₐ[ℂ] A') :
    (φ.precomp g).precomp g' = φ.precomp (g.comp g') := by
  ext
  simp

theorem postcomp_precomp (φ : AsymptoticMorphism A B) (g : A' →⋆ₙₐ[ℂ] A) (g' : B →⋆ₙₐ[ℂ] C) :
    (φ.precomp g).postcomp g' = (φ.postcomp g').precomp g := by
  ext
  simp

/-- Reparametrization of an asymptotic morphism along `r` tending to infinity. -/
def reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) : AsymptoticMorphism A B where
  toFun t a := φ (r t) a
  continuous_toFun a := (φ.continuous a).comp r.continuous
  tendsto_add_toFun a b := (φ.tendsto_add a b).comp hr
  tendsto_smul_toFun z a := (φ.tendsto_smul z a).comp hr
  tendsto_mul_toFun a b := (φ.tendsto_mul a b).comp hr
  tendsto_star_toFun a := (φ.tendsto_star a).comp hr

@[simp]
theorem reparam_apply (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (t : Set.Ici (1 : ℝ)) (a : A) :
    φ.reparam r hr t a = φ (r t) a := (rfl)

@[simp]
theorem reparam_id (φ : AsymptoticMorphism A B) :
    φ.reparam (ContinuousMap.id _) (by simpa only [ContinuousMap.coe_id] using tendsto_id) =
      φ := by
  ext
  simp

theorem reparam_reparam (φ : AsymptoticMorphism A B)
    (r r' : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ))) (hr : Tendsto r atTop atTop)
    (hr' : Tendsto r' atTop atTop) :
    (φ.reparam r hr).reparam r' hr' =
      φ.reparam (r.comp r') (by simpa only [ContinuousMap.coe_comp] using hr.comp hr') := by
  ext
  simp

theorem postcomp_reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (g : B →⋆ₙₐ[ℂ] C) :
    (φ.reparam r hr).postcomp g = (φ.postcomp g).reparam r hr := by
  ext
  simp

theorem precomp_reparam (φ : AsymptoticMorphism A B) (r : C(Set.Ici (1 : ℝ), Set.Ici (1 : ℝ)))
    (hr : Tendsto r atTop atTop) (g : A' →⋆ₙₐ[ℂ] A) :
    (φ.reparam r hr).precomp g = (φ.precomp g).reparam r hr := by
  ext
  simp

theorem Equivalent.postcomp (h : φ.Equivalent ψ) (g : B →⋆ₙₐ[ℂ] C) :
    (φ.postcomp g).Equivalent (ψ.postcomp g) := fun a ↦ by
  simpa [Function.comp_def] using
    ((map_continuous g).tendsto' 0 0 (map_zero g)).comp (h a)

theorem Equivalent.precomp (h : φ.Equivalent ψ) (g : A' →⋆ₙₐ[ℂ] A) :
    (φ.precomp g).Equivalent (ψ.precomp g) := fun a ↦ h (g a)

end AsymptoticMorphism

end TauCeti

namespace NonUnitalStarAlgHom

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

open TauCeti

/-- A `⋆`-homomorphism, as a constant asymptotic morphism. -/
def toAsymptoticMorphism (g : A →⋆ₙₐ[ℂ] B) : AsymptoticMorphism A B where
  toFun _ a := g a
  continuous_toFun _ := continuous_const
  tendsto_add_toFun _ _ := by simp
  tendsto_smul_toFun _ _ := by simp
  tendsto_mul_toFun _ _ := by simp
  tendsto_star_toFun _ := by simp [map_star]

@[simp]
theorem toAsymptoticMorphism_apply (g : A →⋆ₙₐ[ℂ] B) (t : Set.Ici (1 : ℝ)) (a : A) :
    g.toAsymptoticMorphism t a = g a := (rfl)

@[simp]
theorem postcomp_toAsymptoticMorphism (g : A →⋆ₙₐ[ℂ] B) (h : B →⋆ₙₐ[ℂ] C) :
    g.toAsymptoticMorphism.postcomp h = (h.comp g).toAsymptoticMorphism := (rfl)

@[simp]
theorem precomp_toAsymptoticMorphism (g : A →⋆ₙₐ[ℂ] B) (h : C →⋆ₙₐ[ℂ] A) :
    g.toAsymptoticMorphism.precomp h = (g.comp h).toAsymptoticMorphism := (rfl)

end NonUnitalStarAlgHom
