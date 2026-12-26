/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import TauCeti.RepresentationTheory.Coinduced.ClassSum

/-!
# Delta forms in coinduced character levels

Let `φ : H →* G` be a homomorphism of groups, `ρ` a representation of `H` on `V`, `K` a subgroup
of `G` and `χ : K →* R` a character. The **delta form** at `x : G` made from `v : V` is the function

`δ_{x,v}(y) = ∑_{h ∈ H, x⁻¹ φ(h) y ∈ K} χ(x⁻¹ φ(h) y) • ρ(h)⁻¹ v`

(`Representation.coindDeltaForm`). The sum is a `finsum`: when it has infinitely many terms, the
delta form is `0`.

For injective `φ` this is the delta form `TauCeti.deltaForm` of the subgroup `φ(H)`, acting on `V`
through `ρ` (`Representation.coindDeltaForm_eq_deltaForm`), and its properties follow from those
of `TauCeti.deltaForm`. It is coinduced along `φ` and transforms by `χ` on the right, so it lies
in the `χ`-weight space of the restriction to `K` of the coinduced representation; as a function
of `v` it is linear (`Representation.coindDeltaFormₗ`). It is supported on the double coset
`φ(H) x K`, and if the stabiliser `φ(H) ∩ x K x⁻¹` is finite it is the reproducing kernel of
evaluation at `x` for the stabiliser-weighted class sum: for a pairing `P` with
`P(ρ'(h) v, ρ(h) w) = P(v, w)` and characters `χ'`, `χ` with `σ(χ'(k)) χ(k) = 1`, the class sum
of `P(δ_{x,v}, f)`, for the delta form of `ρ'` of level `(K, χ')` and a form `f` of `ρ` of level
`(K, χ)`, is `P(v, f(x))`, and in particular the class-sum inner product of `δ_{x,v}` with `f` is
`⟪v, f(x)⟫` for a unitary `ρ` and a unitary character `χ`. For algebraic modular forms
these are the forms supported on one class, and the inner product formula is the reproducing
property of Gross's class-sum inner product.

## Main definitions

* `Representation.coindDeltaForm ρ φ χ x v`: the function `δ_{x,v}`.
* `Representation.rangeDistribMulAction ρ hφ`: for injective `φ`, the action of `φ(H)` on `V`
  through `ρ`.
* `Representation.coindDeltaFormₗ ρ χ hφ x`: for injective `φ`, the linear map `v ↦ δ_{x,v}`
  into the `χ`-weight space of the coinduced representation.

## Main results

* `Representation.coindDeltaForm_eq_deltaForm`: for injective `φ`, `δ_{x,v}` is the delta form
  `TauCeti.deltaForm` of `φ(H)`.
* `Representation.coindDeltaForm_mul_left`, `Representation.coindDeltaForm_mul_right`: the two
  transformation laws `δ_{x,v}(φ(h) y) = ρ(h) δ_{x,v}(y)` and `δ_{x,v}(y k) = χ(k) • δ_{x,v}(y)`.
* `Representation.coindDeltaForm_eq_zero_of_mk_ne`: `δ_{x,v}` vanishes off `φ(H) x K`, and
  `Representation.coindDeltaForm_eq_zero_of_infinite`: it is `0` for an infinite stabiliser.
* `Representation.coindDeltaForm_apply_mul_mul_of_eq_bot`,
  `Representation.coindDeltaForm_self_of_eq_bot`: its values on `φ(H) x K` for a trivial
  stabiliser, `δ_{x,v}(φ(h) x k) = χ(k) • ρ(h) v` and `δ_{x,v}(x) = v`.
* `Representation.coindDeltaForm_add`, `Representation.coindDeltaForm_smul`: it is linear in `v`.
* `Representation.doubleCosetClassSum_coindDeltaForm`: for a finite stabiliser of `x`, the class
  sum of `g ↦ L g (δ_{x,v}(g))` is `L x v` for additive maps `L g` satisfying the transformation
  law of `δ` at `(x, v)`.
* `Representation.doubleCosetClassSum_pairing_coindDeltaForm`: the reproducing property
  `P(δ_{x,v}, f) = P(v, f(x))` for an invariant pairing `P`, and
  `Representation.doubleCosetClassSum_inner_coindDeltaForm`,
  `Representation.weightSpaceCoindClassSumInnerCore_inner_coindDeltaForm`: its case
  `⟪δ_{x,v}, f⟫ = ⟪v, f(x)⟫` for the stabiliser-weighted class-sum inner product.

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

/-! ### The delta form -/

/-- **The delta form** at `x` made from `v`: `y ↦ ∑ χ(x⁻¹ φ(h) y) • ρ(h)⁻¹ v`, the sum over the
`h ∈ H` with `x⁻¹ φ(h) y ∈ K`. It is a `finsum`, so it is `0` when it has infinitely many nonzero
terms. For injective `φ` it is the delta form `TauCeti.deltaForm` of `φ(H)`
(`Representation.coindDeltaForm_eq_deltaForm`). -/
noncomputable def coindDeltaForm (x : G) (v : V) (y : G) : V :=
  ∑ᶠ h : {h : H // x⁻¹ * φ h * y ∈ K}, χ ⟨_, h.property⟩ • ρ (h : H)⁻¹ v

/-- The rewrite lemma that expands `Representation.coindDeltaForm` into its defining `finsum`. -/
theorem coindDeltaForm_def (x : G) (v : V) (y : G) :
    coindDeltaForm ρ φ χ x v y =
      ∑ᶠ h : {h : H // x⁻¹ * φ h * y ∈ K}, χ ⟨_, h.property⟩ • ρ (h : H)⁻¹ v :=
  (rfl)

/-- **The coinduced delta form is a delta form.** For injective `φ`, let `φ(H)` act on `V`
through `ρ`, that is `φ(h) • w = ρ(h) w`. Then `δ_{x,v}` is the delta form `TauCeti.deltaForm` of
the subgroup `φ(H)`. -/
theorem coindDeltaForm_eq_deltaForm [SMul φ.range V] (hφ : Function.Injective φ)
    (hsmul : ∀ (h : H) (w : V), φ.rangeRestrict h • w = ρ h w) (x : G) (v : V) :
    coindDeltaForm ρ φ χ x v = deltaForm φ.range χ x v := by
  funext y
  let e := MonoidHom.ofInjective hφ
  let f : {h : H // x⁻¹ * φ h * y ∈ K} ≃ {γ : φ.range // x⁻¹ * γ * y ∈ K} :=
    e.toEquiv.subtypeEquiv fun h ↦ by simp [e, MonoidHom.ofInjective_apply]
  rw [coindDeltaForm_def, deltaForm_def, ← finsum_comp_equiv f]
  refine finsum_congr fun h ↦ ?_
  have hf : (f h : φ.range) = φ.rangeRestrict (h : H) :=
    Subtype.ext (by simp [f, e, MonoidHom.ofInjective_apply])
  have hχ : χ ⟨_, (f h).property⟩ = χ ⟨_, h.property⟩ :=
    congrArg χ (Subtype.ext (by simp [hf]))
  rw [hχ, hf, ← map_inv, hsmul]

/-- The action of `φ(H)` on `V` through `ρ`, for injective `φ`: `φ(h) • w = ρ(h) w`
(`Representation.rangeDistribMulAction_smul`). It is not an instance, as it depends on the
injectivity of `φ`; with it, `Representation.coindDeltaForm_eq_deltaForm` applies. -/
noncomputable abbrev rangeDistribMulAction {φ : H →* G} (hφ : Function.Injective φ) :
    DistribMulAction φ.range V :=
  DistribMulAction.compHom V (ρ.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom)

/-- The action `Representation.rangeDistribMulAction` of `φ(H)` is `φ(h) • w = ρ(h) w`. -/
theorem rangeDistribMulAction_smul {φ : H →* G} (hφ : Function.Injective φ) (h : H) (w : V) :
    letI := rangeDistribMulAction ρ hφ
    φ.rangeRestrict h • w = ρ h w := by
  have he : φ.rangeRestrict h = MonoidHom.ofInjective hφ h :=
    Subtype.ext (by rw [MonoidHom.coe_rangeRestrict, MonoidHom.ofInjective_apply])
  -- `DistribMulAction.compHom` acts by `γ • w = ρ (e⁻¹ γ) w`, by definition.
  change ρ ((MonoidHom.ofInjective hφ).symm (φ.rangeRestrict h)) w = ρ h w
  rw [he, MulEquiv.symm_apply_apply]

/-- The action `Representation.rangeDistribMulAction` of `φ(H)` commutes with scalars. -/
theorem rangeDistribMulAction_smulCommClass {φ : H →* G} (hφ : Function.Injective φ) :
    letI := rangeDistribMulAction ρ hφ
    SMulCommClass R φ.range V :=
  let _ := rangeDistribMulAction ρ hφ
  -- `γ • w` is `ρ (e⁻¹ γ) w`, by definition of `DistribMulAction.compHom`, a linear map.
  ⟨fun r _ w ↦ ((ρ _).map_smul r w).symm⟩

/-! ### The transformation laws -/

variable {φ}

/-- **The delta form is coinduced**: `δ_{x,v}(φ(h₀) y) = ρ(h₀) δ_{x,v}(y)`. -/
theorem coindDeltaForm_mul_left (hφ : Function.Injective φ) (x : G) (v : V) (h₀ : H) (y : G) :
    coindDeltaForm ρ φ χ x v (φ h₀ * y) = ρ h₀ (coindDeltaForm ρ φ χ x v y) := by
  let _ := rangeDistribMulAction ρ hφ
  have _ := rangeDistribMulAction_smulCommClass ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ),
    ← φ.coe_rangeRestrict h₀,
    deltaForm_mul_left, rangeDistribMulAction_smul ρ hφ]

/-- **The delta form transforms by `χ` on the right**: `δ_{x,v}(y k) = χ(k) • δ_{x,v}(y)`. -/
theorem coindDeltaForm_mul_right (hφ : Function.Injective φ) (x : G) (v : V) (y : G) (k : K) :
    coindDeltaForm ρ φ χ x v (y * k) = χ k • coindDeltaForm ρ φ χ x v y := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_mul_right χ x v y k fun _ ↦ Commute.all _ _

/-- The delta form at `x` vanishes off the double coset `φ(H) x K`. -/
theorem coindDeltaForm_eq_zero_of_mk_ne (hφ : Function.Injective φ) {x y : G} (v : V)
    (hy : DoubleCoset.mk φ.range K y ≠ DoubleCoset.mk φ.range K x) :
    coindDeltaForm ρ φ χ x v y = 0 := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_eq_zero_of_mk_ne χ v hy

/-- The delta form made from `0` is `0`. -/
@[simp]
theorem coindDeltaForm_zero (x : G) : coindDeltaForm ρ φ χ x 0 = 0 := by
  funext y
  simp [coindDeltaForm_def]

/-- If the stabiliser `φ(H) ∩ x K x⁻¹` is infinite, the delta form at `x` is the junk value
`0`. -/
@[simp]
theorem coindDeltaForm_eq_zero_of_infinite (hφ : Function.Injective φ) {x : G}
    [Infinite (mackeySubgroup x K φ.range)] (v : V) : coindDeltaForm ρ φ χ x v = 0 := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_eq_zero_of_infinite χ v

/-- **The delta form on a free double coset**: if `φ(H) ∩ x K x⁻¹` is trivial, then
`δ_{x,v}(φ(h) x k) = χ(k) • ρ(h) v`. -/
theorem coindDeltaForm_apply_mul_mul_of_eq_bot (hφ : Function.Injective φ) {x : G} (v : V)
    (hx : mackeySubgroup x K φ.range = ⊥) (h : H) (k : K) :
    coindDeltaForm ρ φ χ x v (φ h * x * k) = χ k • ρ h v := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ),
    ← φ.coe_rangeRestrict h, deltaForm_apply_mul_mul_of_eq_bot χ v hx,
    rangeDistribMulAction_smul ρ hφ]

/-- **The delta form at its base point, for a trivial stabiliser**: if `φ(H) ∩ x K x⁻¹` is
trivial, then `δ_{x,v}(x) = v`. -/
@[simp]
theorem coindDeltaForm_self_of_eq_bot (hφ : Function.Injective φ) {x : G} (v : V)
    (hx : mackeySubgroup x K φ.range = ⊥) : coindDeltaForm ρ φ χ x v x = v := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_self_of_eq_bot χ v hx

/-- The delta form is additive in the vector it is made from: `δ_{x,v+w} = δ_{x,v} + δ_{x,w}`. -/
theorem coindDeltaForm_add (hφ : Function.Injective φ) (x : G) (v w : V) :
    coindDeltaForm ρ φ χ x (v + w) = coindDeltaForm ρ φ χ x v + coindDeltaForm ρ φ χ x w := by
  let _ := rangeDistribMulAction ρ hφ
  simp only [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_add χ x v w

/-- The delta form commutes with scalars: `δ_{x, r • v} = r • δ_{x,v}`. -/
theorem coindDeltaForm_smul (hφ : Function.Injective φ) (x : G) (r : R) (v : V) :
    coindDeltaForm ρ φ χ x (r • v) = r • coindDeltaForm ρ φ χ x v := by
  let _ := rangeDistribMulAction ρ hφ
  have _ := rangeDistribMulAction_smulCommClass ρ hφ
  simp only [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  exact deltaForm_smul χ x r v

/-- **The delta form as a vector of the coinduced character level**: for injective `φ`, the
linear map `v ↦ δ_{x,v}` into the `χ`-weight space of the restriction to `K` of the
representation coinduced from `ρ` along `φ`. -/
noncomputable def coindDeltaFormₗ (hφ : Function.Injective φ) (x : G) :
    V →ₗ[R] weightSpace ((coind φ ρ).comp K.subtype) χ where
  toFun v := ⟨⟨coindDeltaForm ρ φ χ x v, fun h y ↦ coindDeltaForm_mul_left ρ χ hφ x v h y⟩,
    mem_weightSpace_coind_comp_subtype_iff.mpr fun k y ↦ coindDeltaForm_mul_right ρ χ hφ x v y k⟩
  map_add' v w := Subtype.ext (Subtype.ext (coindDeltaForm_add ρ χ hφ x v w))
  map_smul' r v := Subtype.ext (Subtype.ext (coindDeltaForm_smul ρ χ hφ x r v))

/-- The function underlying `Representation.coindDeltaFormₗ` is `Representation.coindDeltaForm`. -/
@[simp]
theorem coindDeltaFormₗ_apply_val_val (hφ : Function.Injective φ) (x : G) (v : V) :
    (coindDeltaFormₗ ρ χ hφ x v).val.val = coindDeltaForm ρ φ χ x v :=
  (rfl)

/-! ### The class sum of a delta form -/

/-- **The class sum of a delta form.** Let `φ` be injective and `φ(H) ∩ x K x⁻¹` finite, and let
`L g : V →+ W'` be additive maps to a `ℚ`-vector space with `L (φ(h) x k) (χ(k) • ρ(h) v) = L x v`.
Then the stabiliser-weighted class sum of `g ↦ L g (δ_{x,v}(g))` is `L x v`. -/
theorem doubleCosetClassSum_coindDeltaForm {W' : Type*} [AddCommGroup W'] [Module ℚ W']
    (hφ : Function.Injective φ) (x : G) [Finite (mackeySubgroup x K φ.range)] (v : V)
    (L : G → V →+ W') (hL : ∀ (h : H) (k : K), L (φ h * x * k) (χ k • ρ h v) = L x v) :
    doubleCosetClassSum φ.range K (fun g ↦ L g (coindDeltaForm ρ φ χ x v g)) = L x v := by
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ φ χ hφ (rangeDistribMulAction_smul ρ hφ)]
  refine doubleCosetClassSum_deltaForm x v L fun γ k ↦ ?_
  obtain ⟨h, rfl⟩ := φ.rangeRestrict_surjective γ
  rw [rangeDistribMulAction_smul ρ hφ, φ.coe_rangeRestrict]
  exact hL h k

end Semiring

section Pairing

variable {R V W M' : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddCommGroup M'] [Module R M'] [Module ℚ M'] {ρ : Representation R H V}
  {ρ' : Representation R H W} {φ : H →* G} {χ χ' : K →* R}

/-- **The reproducing property of a delta form, for a pairing.** Let `φ` be injective,
`φ(H) ∩ x K x⁻¹` finite, `P` a `σ`-sesquilinear pairing of `W` with `V` such that
`P(ρ'(h) v, ρ(h) w) = P(v, w)`, and `χ'`, `χ` characters with `σ(χ'(k)) χ(k) = 1`. Then the
stabiliser-weighted class sum of `P(δ_{x,v}, f)`, for the delta form `δ_{x,v}` of `ρ'` and `χ'`,
is `P(v, f(x))` for every function `f` coinduced from `ρ` of level `(K, χ)`. -/
theorem doubleCosetClassSum_pairing_coindDeltaForm (hφ : Function.Injective φ) {σ : R →+* R}
    (P : W →ₛₗ[σ] V →ₗ[R] M') (hP : ∀ (h : H) (v : W) (w : V), P (ρ' h v) (ρ h w) = P v w)
    (hχ : ∀ k, σ (χ' k) * χ k = 1) (x : G) [Finite (mackeySubgroup x K φ.range)] (v : W)
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ) :
    doubleCosetClassSum φ.range K (fun g ↦ P (coindDeltaForm ρ' φ χ' x v g) (f.val.val g)) =
      P v (f.val.val x) := by
  let _ := rangeDistribMulAction ρ' hφ
  let _ := rangeDistribMulAction ρ hφ
  rw [coindDeltaForm_eq_deltaForm ρ' φ χ' hφ (rangeDistribMulAction_smul ρ' hφ)]
  refine doubleCosetClassSum_pairing_deltaForm P v (fun γ ↦ ?_) hχ fun γ k ↦ ?_
  · obtain ⟨h, rfl⟩ := φ.rangeRestrict_surjective γ
    rw [rangeDistribMulAction_smul ρ' hφ, rangeDistribMulAction_smul ρ hφ, hP]
  · obtain ⟨h, rfl⟩ := φ.rangeRestrict_surjective γ
    rw [rangeDistribMulAction_smul ρ hφ, φ.coe_rangeRestrict]
    exact weightSpaceCoind_val_mul_mul f h x k

end Pairing

section Inner

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : Representation 𝕜 H V} {φ : H →* G} {χ : K →* 𝕜}

/-- **The reproducing property of a delta form.** For injective `φ`, a unitary representation
`ρ`, a unitary character `χ` and a finite stabiliser `φ(H) ∩ x K x⁻¹`, the stabiliser-weighted
class sum of `⟪δ_{x,v}, f⟫` is `⟪v, f(x)⟫` for every coinduced function `f` of level `(K, χ)`. -/
theorem doubleCosetClassSum_inner_coindDeltaForm (hφ : Function.Injective φ)
    (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1) (x : G)
    [Finite (mackeySubgroup x K φ.range)] (v : V) (f : weightSpace ((coind φ ρ).comp K.subtype) χ) :
    doubleCosetClassSum φ.range K (fun g ↦ ⟪coindDeltaForm ρ φ χ x v g, f.val.val g⟫_𝕜) =
      ⟪v, f.val.val x⟫_𝕜 := by
  refine doubleCosetClassSum_pairing_coindDeltaForm hφ (innerₛₗ 𝕜) (fun h v w ↦ ?_)
    (fun k ↦ ?_) x v f
  · exact hρ.apply h v w
  · simpa only [hχ, RCLike.ofReal_one, one_pow] using RCLike.conj_mul (χ k)

/-- **The reproducing property for the class-sum inner product** on a coinduced character level
with finitely many classes and finite stabilisers: `⟪δ_{x,v}, f⟫ = ⟪v, f(x)⟫`, for injective `φ`,
a unitary representation `ρ` and a unitary character `χ`. -/
theorem weightSpaceCoindClassSumInnerCore_inner_coindDeltaForm
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)]
    (hstab : ∀ q : DoubleCoset.Quotient (φ.range : Set G) K,
      Finite (mackeySubgroup q.out K φ.range))
    (hφ : Function.Injective φ) (hρ : IsInvariantSesqForm ρ (innerₛₗ 𝕜)) (hχ : ∀ k, ‖χ k‖ = 1)
    (x : G) (v : V) (f : weightSpace ((coind φ ρ).comp K.subtype) χ) :
    (weightSpaceCoindClassSumInnerCore ρ φ χ hstab).inner (coindDeltaFormₗ ρ χ hφ x v) f =
      ⟪v, f.val.val x⟫_𝕜 := by
  have := hstab (DoubleCoset.mk φ.range K x)
  have : Finite (mackeySubgroup x K φ.range) :=
    Finite.of_equiv _ (nonempty_mulEquiv_mackeySubgroup_of_mk_eq
      (DoubleCoset.out_eq' (DoubleCoset.mk φ.range K x))).some.toEquiv
  rw [weightSpaceCoindClassSumInnerCore_inner]
  simp only [coindDeltaFormₗ_apply_val_val]
  exact doubleCosetClassSum_inner_coindDeltaForm hφ hρ hχ x v f

end Inner

end Representation
