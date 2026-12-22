/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import TauCeti.RepresentationTheory.Coinduced.ClassSum
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Delta forms in coinduced character levels

Let `φ : H →* G` be a homomorphism of groups, `ρ` a representation of `H` on `V`, `K` a subgroup
of `G` and `χ : K →* R` a character. The **delta form** at `x : G` made from `v : V` is the function

`δ_{x,v}(y) = ∑_{h ∈ H, x⁻¹ φ(h) y ∈ K} χ(x⁻¹ φ(h) y) • ρ(h)⁻¹ v`

(`Representation.coindDeltaFun`). It is coinduced along `φ` and transforms by `χ` on the right, so
it lies in the `χ`-weight space of the restriction to `K` of the coinduced representation; as a
function of `v` it is linear (`Representation.coindDeltaForm`). The sum is a `finsum`: when it has
infinitely many terms, the delta form is `0`.

For injective `φ` this is the delta form `TauCeti.deltaForm` of the subgroup `φ(H)`, acting on `V`
through `ρ`. So it is supported on the double coset `φ(H) x K`, and if the stabiliser
`φ(H) ∩ x K x⁻¹` is finite it is the reproducing kernel of evaluation at `x` for the
stabiliser-weighted class sum: for a unitary `ρ` and a unitary character `χ`, the class-sum inner
product of `δ_{x,v}` with a form `f` of the same level is `⟪v, f(x)⟫`. For algebraic modular forms
these are the forms supported on one class, and the inner product formula is the reproducing
property of Gross's class-sum inner product.

## Main definitions

* `Representation.coindDeltaFun ρ φ χ x v`: the function `δ_{x,v}`.
* `Representation.coindDeltaForm ρ φ χ x`: the linear map `v ↦ δ_{x,v}` into the `χ`-weight space
  of the coinduced representation.

## Main results

* `Representation.coindDeltaFun_mul_left`, `Representation.coindDeltaFun_mul_right`: the two
  transformation laws `δ_{x,v}(φ(h) y) = ρ(h) δ_{x,v}(y)` and `δ_{x,v}(y k) = χ(k) • δ_{x,v}(y)`.
* `Representation.coindDeltaFun_eq_zero_of_mk_ne`: `δ_{x,v}` vanishes off `φ(H) x K`, and
  `Representation.coindDeltaFun_eq_zero_of_infinite`: its value is `0` where its sum has infinitely
  many terms.
* `Representation.coindDeltaFun_add`, `Representation.coindDeltaFun_smul`: it is linear in `v`,
  with no finiteness assumption.
* `Representation.doubleCosetClassSum_coindDeltaFun`: for injective `φ` and finite stabiliser of
  `x`, the class sum of `g ↦ L g (δ_{x,v}(g))` is `L x v` for additive maps `L g` satisfying the
  transformation law of `δ` at `(x, v)`.
* `Representation.doubleCosetClassSum_inner_coindDeltaForm`,
  `Representation.weightSpaceCoindClassSumInnerCore_inner_coindDeltaForm`: the reproducing
  property `⟪δ_{x,v}, f⟫ = ⟪v, f(x)⟫` for the stabiliser-weighted class-sum inner product.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

Adapted from `New.deltaFun`, `New.deltaForm`, `New.rightRegular_deltaFun`, `New.deltaFun_map_mul`
and `New.classSum_deltaForm` in `src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`, and from
`New.Rows.classForm` and `New.Rows.inner_classForm` in `src/New/OneLift/TestedForms.lean`, of
the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from grh-lean, Copyright 2026 Anthropic, PBC). There the sums are over a finite set of
transporters of a level of finite type; here they are `finsum`s and no finiteness is assumed in
the definition.
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace Representation

variable {H G : Type*} [Group H] [Group G] {K : Subgroup G}

section Semiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) (χ : K →* R)

/-! ### The delta form and its transformation laws -/

/-- **The delta form** at `x` made from `v`: `y ↦ ∑ χ(x⁻¹ φ(h) y) • ρ(h)⁻¹ v`, the sum over the
`h ∈ H` with `x⁻¹ φ(h) y ∈ K`. It is a `finsum`, so it is `0` when it has infinitely many nonzero
terms. -/
noncomputable def coindDeltaFun (x : G) (v : V) (y : G) : V :=
  ∑ᶠ h : {h : H // x⁻¹ * φ h * y ∈ K}, χ ⟨_, h.property⟩ • ρ (h : H)⁻¹ v

/-- The rewrite lemma that expands `Representation.coindDeltaFun` into its defining `finsum`. -/
theorem coindDeltaFun_def (x : G) (v : V) (y : G) :
    coindDeltaFun ρ φ χ x v y =
      ∑ᶠ h : {h : H // x⁻¹ * φ h * y ∈ K}, χ ⟨_, h.property⟩ • ρ (h : H)⁻¹ v :=
  (rfl)

/-- **The delta form is coinduced**: `δ_{x,v}(φ(h₀) y) = ρ(h₀) δ_{x,v}(y)`. -/
@[simp]
theorem coindDeltaFun_mul_left (x : G) (v : V) (h₀ : H) (y : G) :
    coindDeltaFun ρ φ χ x v (φ h₀ * y) = ρ h₀ (coindDeltaFun ρ φ χ x v y) := by
  have hinj : Function.Injective (ρ h₀) := fun a b hab ↦ by
    simpa only [inv_self_apply] using congrArg (ρ h₀⁻¹) hab
  -- Reindex the sum at `φ(h₀) y` by `h ↦ h h₀⁻¹`.
  let e : {h : H // x⁻¹ * φ h * y ∈ K} ≃ {h : H // x⁻¹ * φ h * (φ h₀ * y) ∈ K} :=
    (_root_.Equiv.mulRight h₀⁻¹).subtypeEquiv fun h ↦ by simp [mul_assoc]
  rw [coindDeltaFun_def, coindDeltaFun_def]
  refine Eq.trans ?_ ((ρ h₀).toAddMonoidHom.map_finsum_of_injective hinj _).symm
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun h ↦ ?_
  have hχ : χ ⟨_, (e h).property⟩ = χ ⟨_, h.property⟩ :=
    congrArg χ (Subtype.ext (by simp [e, mul_assoc]))
  rw [hχ]
  simp [e, mul_apply_eq_comp]

/-- **The delta form transforms by `χ` on the right**: `δ_{x,v}(y k) = χ(k) • δ_{x,v}(y)`. -/
@[simp]
theorem coindDeltaFun_mul_right (x : G) (v : V) (y : G) (k : K) :
    coindDeltaFun ρ φ χ x v (y * k) = χ k • coindDeltaFun ρ φ χ x v y := by
  -- The index sets at `y k` and at `y` are the same.
  let e : {h : H // x⁻¹ * φ h * y ∈ K} ≃ {h : H // x⁻¹ * φ h * (y * k) ∈ K} :=
    (_root_.Equiv.refl H).subtypeEquiv fun h ↦ by
      rw [_root_.Equiv.refl_apply, ← mul_assoc, K.mul_mem_cancel_right k.property]
  rw [coindDeltaFun_def, coindDeltaFun_def, ((Group.isUnit k).map χ).smul_finsum,
    ← finsum_comp_equiv e]
  refine finsum_congr fun h ↦ ?_
  have hχ : χ ⟨_, (e h).property⟩ = χ k * χ ⟨_, h.property⟩ := by
    rw [mul_comm, ← map_mul]
    exact congrArg χ (Subtype.ext (by simp [e, mul_assoc]))
  rw [hχ, mul_smul]
  simp only [e, Equiv.subtypeEquiv_apply, _root_.Equiv.refl_apply]

/-- The delta form at `x` vanishes off the double coset `φ(H) x K`. -/
@[simp]
theorem coindDeltaFun_eq_zero_of_mk_ne {x y : G} (v : V)
    (hy : DoubleCoset.mk φ.range K y ≠ DoubleCoset.mk φ.range K x) :
    coindDeltaFun ρ φ χ x v y = 0 := by
  have : IsEmpty {h : H // x⁻¹ * φ h * y ∈ K} := ⟨fun h ↦ hy (DoubleCoset.eq.mpr
    ⟨φ h, ⟨h, rfl⟩, (x⁻¹ * φ h * y)⁻¹, K.inv_mem h.property, by group⟩)⟩
  rw [coindDeltaFun_def]
  exact finsum_of_isEmpty _

/-- With infinitely many terms the delta form is the junk value `0` of `finsum`: every term made
from `v ≠ 0` is nonzero, as `χ` takes unit values and `ρ(h)⁻¹` is injective. -/
theorem coindDeltaFun_eq_zero_of_infinite {x y : G} (v : V)
    (h : Infinite {h : H // x⁻¹ * φ h * y ∈ K}) : coindDeltaFun ρ φ χ x v y = 0 := by
  by_cases hv : v = 0
  · simp [coindDeltaFun_def, hv]
  rw [coindDeltaFun_def]
  refine finsum_of_infinite_support ?_
  rw [Set.eq_univ_of_forall fun h ↦ Function.mem_support.2 fun h0 ↦ hv (by
    simpa only [self_inv_apply, map_zero] using
      congrArg (ρ (h : H)) (((Group.isUnit _).map χ).smul_eq_zero.1 h0))]
  exact Set.infinite_univ

/-- The delta form is additive in the vector it is made from. No finiteness is needed: with
infinitely many terms all three delta forms are `0`. -/
theorem coindDeltaFun_add (x : G) (v w : V) (y : G) :
    coindDeltaFun ρ φ χ x (v + w) y = coindDeltaFun ρ φ χ x v y + coindDeltaFun ρ φ χ x w y := by
  rcases finite_or_infinite {h : H // x⁻¹ * φ h * y ∈ K} with h | h
  · simp only [coindDeltaFun_def, map_add, smul_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · simp only [coindDeltaFun_eq_zero_of_infinite ρ φ χ _ h, add_zero]

/-- The delta form commutes with scalars: `δ_{x, r • v} = r • δ_{x,v}`. -/
theorem coindDeltaFun_smul (x : G) (r : R) (v : V) (y : G) :
    coindDeltaFun ρ φ χ x (r • v) y = r • coindDeltaFun ρ φ χ x v y := by
  rcases finite_or_infinite {h : H // x⁻¹ * φ h * y ∈ K} with h | h
  · simp only [coindDeltaFun_def, smul_finsum' r (Set.toFinite _), map_smul]
    exact finsum_congr fun h ↦ smul_comm _ _ _
  · simp only [coindDeltaFun_eq_zero_of_infinite ρ φ χ _ h, smul_zero]

/-- **The delta form as a vector of the coinduced character level**: `v ↦ δ_{x,v}`, a linear map
into the `χ`-weight space of the restriction to `K` of the representation coinduced from `ρ`
along `φ`. -/
noncomputable def coindDeltaForm (x : G) : V →ₗ[R] weightSpace ((coind φ ρ).comp K.subtype) χ where
  toFun v := ⟨⟨coindDeltaFun ρ φ χ x v, fun h y ↦ coindDeltaFun_mul_left ρ φ χ x v h y⟩,
    mem_weightSpace_coind_comp_subtype_iff.mpr fun k y ↦ coindDeltaFun_mul_right ρ φ χ x v y k⟩
  map_add' v w := Subtype.ext (Subtype.ext (funext (coindDeltaFun_add ρ φ χ x v w)))
  map_smul' r v := Subtype.ext (Subtype.ext (funext (coindDeltaFun_smul ρ φ χ x r v)))

/-- The function underlying `Representation.coindDeltaForm` is `Representation.coindDeltaFun`. -/
@[simp]
theorem coindDeltaForm_apply_val_val (x : G) (v : V) :
    (coindDeltaForm ρ φ χ x v).val.val = coindDeltaFun ρ φ χ x v :=
  (rfl)

/-! ### The class sum of a delta form -/

/-- **The class sum of a delta form.** Let `φ` be injective and `φ(H) ∩ x K x⁻¹` finite, and let
`L g : V →+ W'` be additive maps to a `ℚ`-vector space with `L (φ(h) x k) (χ(k) • ρ(h) v) = L x v`.
Then the stabiliser-weighted class sum of `g ↦ L g (δ_{x,v}(g))` is `L x v`. -/
theorem doubleCosetClassSum_coindDeltaFun {W' : Type*} [AddCommGroup W'] [Module ℚ W']
    (hφ : Function.Injective φ) (x : G) [Finite (mackeySubgroup x K φ.range)] (v : V)
    (L : G → V →+ W') (hL : ∀ (h : H) (k : K), L (φ h * x * k) (χ k • ρ h v) = L x v) :
    doubleCosetClassSum φ.range K (fun g ↦ L g (coindDeltaFun ρ φ χ x v g)) = L x v := by
  -- Let `φ(H)` act on `V` through `ρ`; then `δ_{x,v}` is the delta form of `φ(H)`.
  let e := MonoidHom.ofInjective hφ
  let _ : SMul φ.range V := ⟨fun γ w ↦ ρ (e.symm γ) w⟩
  have he (γ : φ.range) : (γ : G) = φ (e.symm γ) := by
    rw [← MonoidHom.ofInjective_apply hφ, MulEquiv.apply_symm_apply]
  have hδ (y : G) : coindDeltaFun ρ φ χ x v y = deltaForm φ.range χ x v y := by
    let f : {h : H // x⁻¹ * φ h * y ∈ K} ≃ {γ : φ.range // x⁻¹ * γ * y ∈ K} :=
      e.toEquiv.subtypeEquiv fun h ↦ by simp [e, MonoidHom.ofInjective_apply]
    rw [coindDeltaFun_def, deltaForm_def, ← finsum_comp_equiv f]
    refine finsum_congr fun h ↦ ?_
    have hχ : χ ⟨_, (f h).property⟩ = χ ⟨_, h.property⟩ :=
      congrArg χ (Subtype.ext (by simp [f, e, MonoidHom.ofInjective_apply]))
    rw [hχ]
    -- The local action of `φ(H)` is `ρ ∘ e.symm` by definition.
    change _ = _ • ρ (e.symm (e h)⁻¹) v
    rw [← map_inv, MulEquiv.symm_apply_apply]
  simp only [hδ]
  refine doubleCosetClassSum_deltaForm x v L fun γ k ↦ ?_
  rw [he γ]
  exact hL _ k

end Semiring

section Inner

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : Representation 𝕜 H V} (φ : H →* G) {χ : K →* 𝕜}

/-- **The reproducing property of a delta form.** For injective `φ`, a unitary representation
`ρ`, a unitary character `χ` and a finite stabiliser `φ(H) ∩ x K x⁻¹`, the stabiliser-weighted
class sum of `⟪δ_{x,v}, f⟫` is `⟪v, f(x)⟫` for every coinduced function `f` of level `(K, χ)`. -/
theorem doubleCosetClassSum_inner_coindDeltaForm (hφ : Function.Injective φ)
    (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1) (x : G)
    [Finite (mackeySubgroup x K φ.range)] (v : V) (f : weightSpace ((coind φ ρ).comp K.subtype) χ) :
    doubleCosetClassSum φ.range K
        (fun g ↦ ⟪(coindDeltaForm ρ φ χ x v).val.val g, f.val.val g⟫_𝕜) =
      ⟪v, f.val.val x⟫_𝕜 := by
  refine doubleCosetClassSum_coindDeltaFun ρ φ χ hφ x v
    (fun g ↦ (innerₛₗ 𝕜).flip (f.val.val g) |>.toAddMonoidHom) fun h k ↦ ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, innerₛₗ_apply_apply,
    weightSpaceCoind_val_mul_mul f, inner_smul_left, inner_smul_right, ← mul_assoc]
  have h1 : χ k * (starRingEnd 𝕜) (χ k) = 1 := by
    simpa only [hχ, RCLike.ofReal_one, one_pow] using RCLike.mul_conj (χ k)
  rw [h1, one_mul]
  simpa only [innerₛₗ_apply_apply] using hρ.apply h v (f.val.val x)

/-- **The reproducing property for the class-sum inner product** on a coinduced character level
with finitely many classes and finite stabilisers: `⟪δ_{x,v}, f⟫ = ⟪v, f(x)⟫`, for injective `φ`,
a unitary representation `ρ` and a unitary character `χ`. -/
theorem weightSpaceCoindClassSumInnerCore_inner_coindDeltaForm
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)]
    (hstab : ∀ q : DoubleCoset.Quotient (φ.range : Set G) K,
      Finite (mackeySubgroup q.out K φ.range))
    (hφ : Function.Injective φ) (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1)
    (x : G) (v : V) (f : weightSpace ((coind φ ρ).comp K.subtype) χ) :
    (weightSpaceCoindClassSumInnerCore ρ φ χ hstab).inner (coindDeltaForm ρ φ χ x v) f =
      ⟪v, f.val.val x⟫_𝕜 := by
  have := hstab (DoubleCoset.mk φ.range K x)
  have : Finite (mackeySubgroup x K φ.range) :=
    Finite.of_equiv _ (nonempty_mulEquiv_mackeySubgroup_of_mk_eq
      (DoubleCoset.out_eq' (DoubleCoset.mk φ.range K x))).some.toEquiv
  rw [weightSpaceCoindClassSumInnerCore_inner]
  exact doubleCosetClassSum_inner_coindDeltaForm φ hφ hρ hχ x v f

end Inner

end Representation
