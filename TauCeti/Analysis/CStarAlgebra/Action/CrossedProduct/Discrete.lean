/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Discrete
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.CStarAlgebra.Representation.GNS

/-!
# Full crossed products by discrete groups

Let `G` be a discrete group with counting measure and `α` an action of `G` on a unital
C⋆-algebra `A`. The point mass `δ_1 ⊗ 1` is a unit of the twisted convolution algebra
(`ConvolutionAlgebra.single_one_one_mul`), so the full crossed product `A ⋊_α G` is a unital
C⋆-algebra (`FullCrossedProduct.instCStarAlgebra`). The point masses `δ_g ⊗ 1` are unitaries of
`A ⋊_α G` forming a homomorphism `FullCrossedProduct.groupUnitary : G →* unitary (A ⋊_α G)`, and
the point masses `δ_1 ⊗ a` form a unital ⋆-homomorphism `FullCrossedProduct.coefficient` from `A`.
Every point mass factors as `δ_g ⊗ a = (δ_1 ⊗ a) (δ_g ⊗ 1)`
(`FullCrossedProduct.of_single_eq_coefficient_mul_groupUnitary`), and the canonical unitaries
implement the action, `u_g a = α_g(a) u_g` (`FullCrossedProduct.groupUnitary_mul_coefficient`).

**Universal property.** A covariant pair `(ρ, u)` in a unital C⋆-algebra `B`, a unital
⋆-homomorphism `ρ : A → B` and a homomorphism `u : G → unitary B` with `u_g ρ(a) = ρ(α_g a) u_g`
(`FullCrossedProduct.CovariantPair`), integrates to the unique unital ⋆-homomorphism
`A ⋊_α G → B` restricting to `ρ` and `u` (`FullCrossedProduct.liftCovariant`). It acts by
`f ↦ ∑ g, ρ(f(g)) u_g`, which is bounded by the full seminorm and multiplicative because, composed
with a faithful representation of `B`, it is the integrated form of a covariant representation. The
target `B` may live in any universe and no continuity is required of `u`, since `G` is discrete.

For the trivial action on `ℂ` this is the full group C⋆-algebra `C*(G)` of the discrete group
`G`, the closed span of the unitaries `groupUnitary g` (`dense_span_range_groupUnitary`). Its
universal property (`FullCrossedProduct.liftUnitary`) identifies unital ⋆-homomorphisms
`C*(G) → B` into a unital C⋆-algebra `B` with homomorphisms `G →* unitary B`.

## Main definitions

* `TauCeti.CStarAction.FullCrossedProduct.instCStarAlgebra`: for unital `A`, the full crossed
  product by a discrete group is a unital C⋆-algebra with unit the image of `δ_1 ⊗ 1`.
* `TauCeti.CStarAction.FullCrossedProduct.groupUnitary`: the canonical unitaries `δ_g ⊗ 1`.
* `TauCeti.CStarAction.FullCrossedProduct.coefficient`: the coefficient inclusion `a ↦ δ_1 ⊗ a`.
* `TauCeti.CStarAction.FullCrossedProduct.CovariantPair`: covariant pairs in a unital C⋆-algebra.
* `TauCeti.CStarAction.FullCrossedProduct.liftCovariant`: unital ⋆-homomorphisms out of `A ⋊_α G`
  are the covariant pairs.
* `TauCeti.CStarAction.FullCrossedProduct.liftUnitary`: unital ⋆-homomorphisms out of `C*(G)` are
  the unitary representations of `G` in unital C⋆-algebras.

## Main statements

* `TauCeti.CStarAction.FullCrossedProduct.groupUnitary_mul_coefficient`: covariance,
  `u_g a = α_g(a) u_g`.
* `TauCeti.CStarAction.FullCrossedProduct.starAlgHom_ext_coefficient_groupUnitary`: unital
  ⋆-homomorphisms out of `A ⋊_α G` are determined on coefficients and canonical unitaries.
* `TauCeti.CStarAction.FullCrossedProduct.liftCovariant_coefficient` and
  `TauCeti.CStarAction.FullCrossedProduct.liftCovariant_groupUnitary`: the universal property of
  `A ⋊_α G`.
* `TauCeti.CStarAction.FullCrossedProduct.dense_span_range_groupUnitary`: the canonical unitaries
  span a dense subspace of `C*(G)`.
* `TauCeti.CStarAction.FullCrossedProduct.liftUnitary_groupUnitary` and
  `TauCeti.CStarAction.FullCrossedProduct.starAlgHom_ext_groupUnitary`: the universal property of
  `C*(G)`.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2 (Proposition 2.39 for the universal
  property of the full crossed product).
* K. R. Davidson, *C*-Algebras by Example*, Chapter VII (the full group C⋆-algebra of a discrete
  group and its universal property) and Chapter VIII (crossed products by `ℤ`).
-/

public section

noncomputable section

open MeasureTheory
open scoped CompactlySupported CStarAlgebra

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]

namespace FullCrossedProduct

open ConvolutionAlgebra

variable [BorelSpace G] [CStarAlgebra A] (α : CStarAction G A)

/-- For a unital coefficient algebra, the full crossed product by a discrete group is a unital
ring with unit the image of `δ_1 ⊗ 1`. -/
instance : Ring (FullCrossedProduct α Measure.count) where
  __ : NonUnitalRing (FullCrossedProduct α Measure.count) := inferInstance
  one := of α Measure.count (single 1 1)
  -- The unit is `of (single 1 1)` by definition, so `map_mul` applies to `1 * of f`.
  one_mul x :=
    induction_on x (isClosed_eq (continuous_const.mul continuous_id) continuous_id) fun f =>
      (map_mul (of α Measure.count) (single 1 1) f).symm.trans
        (congrArg _ (single_one_one_mul f))
  mul_one x :=
    induction_on x (isClosed_eq (continuous_id.mul continuous_const) continuous_id) fun f =>
      (map_mul (of α Measure.count) f (single 1 1)).symm.trans
        (congrArg _ (mul_single_one_one f))

/-- The unit of the full crossed product by a discrete group is the image of `δ_1 ⊗ 1`. -/
@[simp]
theorem of_single_one_one : of α Measure.count (single 1 1) = 1 :=
  (rfl)

/-- For a unital coefficient algebra, the full crossed product by a discrete group is a
`ℂ`-algebra, with `algebraMap ℂ _ c = c • 1`. -/
instance : Algebra ℂ (FullCrossedProduct α Measure.count) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- **The full crossed product of a unital C⋆-algebra by a discrete group is a unital
C⋆-algebra**, with unit the image of `δ_1 ⊗ 1`. -/
instance instCStarAlgebra : CStarAlgebra (FullCrossedProduct α Measure.count) where
  __ : NonUnitalCStarAlgebra (FullCrossedProduct α Measure.count) := inferInstance
  __ : Ring (FullCrossedProduct α Measure.count) := inferInstance
  __ : Algebra ℂ (FullCrossedProduct α Measure.count) := inferInstance

/-- The canonical unitaries `δ_g ⊗ 1` of the full crossed product by a discrete group. -/
def groupUnitary : G →* unitary (FullCrossedProduct α Measure.count) where
  toFun g := ⟨of α Measure.count (single g 1), by
    rw [Unitary.mem_iff, ← map_star, star_single, ← map_mul, ← map_mul, single_mul_single,
      single_mul_single]
    simp [of_single_one_one]⟩
  map_one' := Subtype.ext (of_single_one_one α)
  map_mul' g h := Subtype.ext <| by
    rw [MulMemClass.coe_mul]
    simp only [← map_mul, single_mul_single, map_one, one_mul]

/-- The canonical unitary `groupUnitary α g` is the image of `δ_g ⊗ 1`. -/
theorem coe_groupUnitary (g : G) :
    (groupUnitary α g : FullCrossedProduct α Measure.count) = of α Measure.count (single g 1) :=
  (rfl)

/-! ### Coefficients and the universal property of covariant pairs -/

/-- The coefficient inclusion `a ↦ δ_1 ⊗ a` of the unital coefficient algebra into its full crossed
product by a discrete group, as a unital ⋆-homomorphism. -/
def coefficient : A →⋆ₐ[ℂ] FullCrossedProduct α Measure.count where
  toFun a := of α Measure.count (single 1 a)
  map_one' := of_single_one_one α
  map_mul' a b := by rw [← map_mul, single_mul_single, one_mul, one_apply]
  map_zero' := by rw [single_zero, map_zero]
  map_add' a b := by rw [single_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, single_smul, map_smul,
      of_single_one_one]
  map_star' a := by rw [← map_star, star_single, inv_one, one_apply]

/-- The coefficient inclusion sends `a` to the image of the point mass `δ_1 ⊗ a`. -/
theorem coefficient_apply (a : A) :
    coefficient α a = of α Measure.count (single 1 a) :=
  (rfl)

/-- **Every point mass is a coefficient times a canonical unitary**:
`δ_g ⊗ a = (δ_1 ⊗ a) (δ_g ⊗ 1)`. -/
theorem of_single_eq_coefficient_mul_groupUnitary (g : G) (a : A) :
    of α Measure.count (single g a) = coefficient α a * groupUnitary α g := by
  rw [coefficient_apply, coe_groupUnitary, ← map_mul, single_mul_single, one_mul, map_one,
    mul_one]

/-- **Covariance in the full crossed product**: the canonical unitaries implement the action,
`u_g a = α_g(a) u_g`. -/
theorem groupUnitary_mul_coefficient (g : G) (a : A) :
    (groupUnitary α g : FullCrossedProduct α Measure.count) * coefficient α a =
      coefficient α (α g a) * groupUnitary α g := by
  rw [← of_single_eq_coefficient_mul_groupUnitary, coe_groupUnitary, coefficient_apply, ← map_mul,
    single_mul_single, mul_one, one_mul]

variable {α}

/-- **Unital ⋆-homomorphisms out of a discrete full crossed product are determined by their values
on coefficients and on the canonical unitaries.** -/
theorem starAlgHom_ext_coefficient_groupUnitary {B : Type*} [CStarAlgebra B]
    {φ ψ : FullCrossedProduct α Measure.count →⋆ₐ[ℂ] B}
    (h₁ : φ.comp (coefficient α) = ψ.comp (coefficient α))
    (h₂ : ∀ g, φ (groupUnitary α g) = ψ (groupUnitary α g)) : φ = ψ := by
  have h : φ.toNonUnitalStarAlgHom = ψ.toNonUnitalStarAlgHom := by
    refine starAlgHom_ext (NonUnitalStarAlgHom.ext fun f => ?_)
    rw [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.comp_apply,
      ← sum_single f (finite_support_ofConv f).coe_toFinset.ge, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [StarAlgHom.coe_toNonUnitalStarAlgHom, of_single_eq_coefficient_mul_groupUnitary,
      map_mul, h₂ g]
    rw [← StarAlgHom.comp_apply, h₁, StarAlgHom.comp_apply]
  exact StarAlgHom.ext fun x => congr($h x)

variable {B : Type*} [CStarAlgebra B]

/-- A **covariant pair** for an action `α` of a discrete group `G` on a unital C⋆-algebra `A`, in a
unital C⋆-algebra `B`: a unital ⋆-homomorphism `ρ : A → B` and a homomorphism `u : G → unitary B`
implementing the action, `u_g ρ(a) = ρ(α_g a) u_g`. No continuity in `g` is required, so this is
the datum of a ⋆-homomorphism out of the full crossed product by a discrete group
(`liftCovariant`). -/
@[ext]
structure CovariantPair (α : CStarAction G A) (B : Type*) [CStarAlgebra B] where
  /-- The unital coefficient ⋆-homomorphism `ρ`. -/
  coefficient : A →⋆ₐ[ℂ] B
  /-- The homomorphism `u` into the unitary group. -/
  group : G →* unitary B
  /-- Covariance: `u_g ρ(a) = ρ(α_g a) u_g`. -/
  covariance (g : G) (a : A) : (group g : B) * coefficient a = coefficient (α g a) * group g

private theorem integrable_covariant (p : CovariantPair α B) (f : C_c(G, A)) :
    Integrable (fun g => p.coefficient (f g) * (p.group g : B)) Measure.count :=
  continuous_of_discreteTopology.integrable_of_hasCompactSupport
    ((f.hasCompactSupport.comp_left (map_zero p.coefficient)).mul_right)

/-- The integrated form `f ↦ ∫ ρ(f(g)) u_g` of a covariant pair, as a linear map on the
convolution algebra. -/
private def integralCovariant (p : CovariantPair α B) :
    ConvolutionAlgebra α Measure.count →ₗ[ℂ] B where
  toFun f := ∫ g, p.coefficient (f.ofConv g) * (p.group g : B) ∂Measure.count
  map_add' f h := by
    simp only [ofConv_add, CompactlySupportedContinuousMap.coe_add, Pi.add_apply, map_add,
      add_mul]
    exact integral_add (integrable_covariant p _) (integrable_covariant p _)
  map_smul' c f := by
    simp only [ofConv_smul, CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, map_smul,
      smul_mul_assoc, RingHom.id_apply]
    exact integral_smul c _

private theorem integralCovariant_apply (p : CovariantPair α B)
    (f : ConvolutionAlgebra α Measure.count) :
    integralCovariant p f = ∫ g, p.coefficient (f.ofConv g) * (p.group g : B) ∂Measure.count :=
  rfl

private theorem integralCovariant_single (p : CovariantPair α B) (g : G) (a : A) :
    integralCovariant p (single g a) = p.coefficient a * p.group g := by
  rw [integralCovariant_apply, integral_count_eq_single g fun r hr => by
    rw [ofConv_single_of_ne hr, map_zero, zero_mul], ofConv_single_same]

/-- The covariant representation on `H` obtained by composing a covariant pair in `B` with a
representation `π` of `B`. -/
private def covariantPairRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : CovariantPair α B) :
    CovariantRepresentation α H where
  coefficient := (π.comp p.coefficient).toNonUnitalStarAlgHom
  group := .ofMonoidHom (π.toMonoidHom.comp ((unitary B).subtype.comp p.group))
  isUnitary := (ContRepresentation.isUnitary_iff_mem_unitary _).2 fun g =>
    Unitary.map_mem π (p.group g).property
  continuous_orbit _ := continuous_of_discreteTopology
  covariance g a v := by
    simpa [← ContRepresentation.toMonoidHom_apply] using
      congr($(congrArg π (p.covariance g a)) v)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem covariantPairRep_coefficient_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : CovariantPair α B)
    (a : A) : (covariantPairRep π p).coefficient a = π (p.coefficient a) :=
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
private theorem covariantPairRep_group_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : CovariantPair α B)
    (g : G) : (covariantPairRep π p).group g = π (p.group g) :=
  rfl

/-- A representation of `B` carries the integrated form of a covariant pair in `B` to the
integrated form of the corresponding covariant representation. -/
private theorem map_integralCovariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (p : CovariantPair α B)
    (f : ConvolutionAlgebra α Measure.count) :
    π (integralCovariant p f) = (covariantPairRep π p).integratedStarAlgHom Measure.count f := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  let Φ : B →L[ℂ] H := (ContinuousLinearMap.apply ℂ H ξ).comp
    { toLinearMap := (π : B →ₗ[ℂ] (H →L[ℂ] H)), cont := map_continuous π }
  have hΦ (b : B) : Φ b = π b ξ := rfl
  rw [← hΦ, integralCovariant_apply, ← Φ.integral_comp_comm (integrable_covariant p _),
    CovariantRepresentation.integratedStarAlgHom_apply,
    CovariantRepresentation.integratedOperator_apply]
  simp [hΦ, covariantPairRep_group_apply, covariantPairRep_coefficient_apply]

/-- The integrated form of a covariant pair in a unital C⋆-algebra, as a ⋆-homomorphism on the
convolution algebra. It is multiplicative and preserves the star because a faithful representation
of `B` carries it to the integrated form of a covariant representation. -/
private def integralCovariantStarAlgHom (p : CovariantPair α B) :
    ConvolutionAlgebra α Measure.count →⋆ₙₐ[ℂ] B where
  __ := integralCovariant p
  map_zero' := map_zero (integralCovariant p)
  map_mul' f h := by
    obtain ⟨H, _, _, _, π, hπ⟩ := TauCeti.CStarAlgebra.exists_faithful_representation B
    apply hπ
    simp only [LinearMap.toFun_eq_coe, map_mul, map_integralCovariant π p]
  map_star' f := by
    obtain ⟨H, _, _, _, π, hπ⟩ := TauCeti.CStarAlgebra.exists_faithful_representation B
    apply hπ
    simp only [LinearMap.toFun_eq_coe, map_star, map_integralCovariant π p]

private theorem integralCovariantStarAlgHom_apply (p : CovariantPair α B)
    (f : ConvolutionAlgebra α Measure.count) :
    integralCovariantStarAlgHom p f = integralCovariant p f :=
  rfl

private theorem norm_integralCovariantStarAlgHom_le (p : CovariantPair α B)
    (f : ConvolutionAlgebra α Measure.count) :
    ‖integralCovariantStarAlgHom p f‖ ≤ ConvolutionAlgebra.fullSeminorm α Measure.count f := by
  obtain ⟨H, _, _, _, π, hπ⟩ := TauCeti.CStarAlgebra.exists_faithful_representation B
  rw [← NonUnitalStarAlgHom.norm_map π hπ]
  exact (congrArg norm (map_integralCovariant π p f)).trans_le
    (ConvolutionAlgebra.norm_integratedStarAlgHom_le_fullSeminorm _ f)

/-- The unital ⋆-homomorphism out of `A ⋊_α G` integrating a covariant pair. -/
private def liftCovariantAux (p : CovariantPair α B) :
    FullCrossedProduct α Measure.count →⋆ₐ[ℂ] B :=
  let L := lift (integralCovariantStarAlgHom p) (norm_integralCovariantStarAlgHom_le p)
  have hL : L 1 = 1 := by
    rw [← of_single_one_one, lift_of, integralCovariantStarAlgHom_apply,
      integralCovariant_single, map_one, map_one, OneMemClass.coe_one, one_mul]
  { toFun := L
    map_one' := hL
    map_mul' := map_mul L
    map_zero' := map_zero L
    map_add' := map_add L
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hL, Algebra.algebraMap_eq_smul_one]
    map_star' := map_star L }

private theorem liftCovariantAux_of (p : CovariantPair α B)
    (f : ConvolutionAlgebra α Measure.count) :
    liftCovariantAux p (of α Measure.count f) = integralCovariant p f :=
  lift_of _ _ f

private theorem liftCovariantAux_single (p : CovariantPair α B) (g : G) (a : A) :
    liftCovariantAux p (of α Measure.count (single g a)) = p.coefficient a * p.group g := by
  rw [liftCovariantAux_of, integralCovariant_single]

private theorem liftCovariantAux_coefficient (p : CovariantPair α B) (a : A) :
    liftCovariantAux p (coefficient α a) = p.coefficient a := by
  rw [coefficient_apply, liftCovariantAux_single, map_one, OneMemClass.coe_one, mul_one]

private theorem liftCovariantAux_groupUnitary (p : CovariantPair α B) (g : G) :
    liftCovariantAux p (groupUnitary α g) = p.group g := by
  rw [coe_groupUnitary, liftCovariantAux_single, map_one, one_mul]

variable (α B) in
/-- **The universal property of the full crossed product by a discrete group.** For a unital
coefficient algebra `A`, unital ⋆-homomorphisms from `A ⋊_α G` into a unital C⋆-algebra `B`, in any
universe, are the covariant pairs `(ρ, u)` in `B`: a pair integrates to the unique unital
⋆-homomorphism restricting to `ρ` on coefficients and to `u` on the canonical unitaries, acting by
`f ↦ ∫ ρ(f(g)) u_g` on compactly supported functions (`liftCovariant_of`). -/
def liftCovariant : CovariantPair α B ≃ (FullCrossedProduct α Measure.count →⋆ₐ[ℂ] B) where
  toFun := liftCovariantAux
  invFun φ :=
    { coefficient := φ.comp (coefficient α)
      group :=
        { toFun g := ⟨φ (groupUnitary α g), Unitary.map_mem φ (groupUnitary α g).property⟩
          map_one' := Subtype.ext (by simp)
          map_mul' g h := Subtype.ext (by simp) }
      covariance g a := by
        simp only [StarAlgHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_mul,
          groupUnitary_mul_coefficient] }
  left_inv p := CovariantPair.ext (StarAlgHom.ext fun a => liftCovariantAux_coefficient p a)
    (MonoidHom.ext fun g => Subtype.ext (liftCovariantAux_groupUnitary p g))
  right_inv φ := starAlgHom_ext_coefficient_groupUnitary
    (StarAlgHom.ext fun a => liftCovariantAux_coefficient _ a)
    fun g => liftCovariantAux_groupUnitary _ g

/-- On compactly supported functions, the ⋆-homomorphism integrating a covariant pair `(ρ, u)` acts
by `f ↦ ∫ ρ(f(g)) u_g` against counting measure. -/
theorem liftCovariant_of (p : CovariantPair α B) (f : ConvolutionAlgebra α Measure.count) :
    liftCovariant α B p (of α Measure.count f) =
      ∫ g, p.coefficient (f.ofConv g) * (p.group g : B) ∂Measure.count :=
  liftCovariantAux_of p f

/-- The ⋆-homomorphism integrating a covariant pair `(ρ, u)` restricts to `ρ` on coefficients. -/
@[simp]
theorem liftCovariant_coefficient (p : CovariantPair α B) (a : A) :
    liftCovariant α B p (coefficient α a) = p.coefficient a :=
  liftCovariantAux_coefficient p a

/-- The ⋆-homomorphism integrating a covariant pair `(ρ, u)` sends each canonical unitary
`groupUnitary g` to `u g`. -/
@[simp]
theorem liftCovariant_groupUnitary (p : CovariantPair α B) (g : G) :
    liftCovariant α B p (groupUnitary α g) = p.group g :=
  liftCovariantAux_groupUnitary p g

/-- The covariant pair corresponding to a unital ⋆-homomorphism out of `A ⋊_α G` is its
restriction to coefficients and to the canonical unitaries. -/
@[simp]
theorem liftCovariant_symm_apply_coefficient
    (φ : FullCrossedProduct α Measure.count →⋆ₐ[ℂ] B) :
    ((liftCovariant α B).symm φ).coefficient = φ.comp (coefficient α) :=
  (rfl)

/-- The covariant pair corresponding to a unital ⋆-homomorphism out of `A ⋊_α G` is its
restriction to coefficients and to the canonical unitaries. -/
@[simp]
theorem liftCovariant_symm_apply_group_coe (φ : FullCrossedProduct α Measure.count →⋆ₐ[ℂ] B)
    (g : G) : (((liftCovariant α B).symm φ).group g : B) = φ (groupUnitary α g) :=
  (rfl)

/-! ### The full group C⋆-algebra of a discrete group -/

section GroupAlgebra

/-- In the full group C⋆-algebra `C*(G)` of a discrete group, the image of `δ_g ⊗ c` is
`c • groupUnitary g`. -/
@[simp]
theorem of_single_eq_smul_groupUnitary (g : G) (c : ℂ) :
    of (trivial : CStarAction G ℂ) Measure.count (single g c) =
      c • (groupUnitary (trivial : CStarAction G ℂ) g :
        FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count) := by
  rw [coe_groupUnitary, ← map_smul, ← single_smul, smul_eq_mul, mul_one]

/-- The canonical unitaries span a dense subspace of the full group C⋆-algebra `C*(G)` of a
discrete group. -/
theorem dense_span_range_groupUnitary :
    Dense (Submodule.span ℂ (Set.range fun g => (groupUnitary (trivial : CStarAction G ℂ) g :
      FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count)) :
        Set (FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count)) := by
  refine (denseRange_of (α := (trivial : CStarAction G ℂ)) (μ := Measure.count)).mono ?_
  rintro _ ⟨f, rfl⟩
  rw [← sum_single f (finite_support_ofConv f).coe_toFinset.ge, map_sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [of_single_eq_smul_groupUnitary]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- **⋆-homomorphisms out of the full group C⋆-algebra of a discrete group are determined by their
values on the canonical unitaries.** -/
@[ext]
theorem starAlgHom_ext_groupUnitary
    {φ ψ : FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count →⋆ₐ[ℂ] B}
    (h : ∀ g, φ (groupUnitary (trivial : CStarAction G ℂ) g) =
      ψ (groupUnitary (trivial : CStarAction G ℂ) g)) : φ = ψ :=
  starAlgHom_ext_coefficient_groupUnitary (StarAlgHom.ext fun c => by
    simpa using (AlgHomClass.commutes (φ.comp (coefficient _)) c).trans
      (AlgHomClass.commutes (ψ.comp (coefficient _)) c).symm) h

/-- For the trivial action on `ℂ`, every unitary representation of `G` forms a covariant pair with
the unital ⋆-homomorphism `ℂ → B`. -/
private def unitaryCovariantPair (u : G →* unitary B) :
    CovariantPair (trivial : CStarAction G ℂ) B where
  coefficient := StarAlgHom.ofId ℂ B
  group := u
  covariance g c := by simp [Algebra.algebraMap_eq_smul_one]

variable (G B) in
/-- **The universal property of the full group C⋆-algebra of a discrete group.** Unital
⋆-homomorphisms from `C*(G)` into a unital C⋆-algebra `B`, in any universe, are the
homomorphisms `G →* unitary B`: a unitary representation `u` integrates to the unique unital
⋆-homomorphism sending `groupUnitary g` to `u g`, acting by `f ↦ ∫ f(g) u_g` on compactly
supported functions (`liftUnitary_of`). -/
def liftUnitary :
    (G →* unitary B) ≃ (FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count →⋆ₐ[ℂ] B) where
  toFun u := liftCovariant _ B (unitaryCovariantPair u)
  invFun φ := ((liftCovariant _ B).symm φ).group
  left_inv _ := MonoidHom.ext fun g => Subtype.ext (liftCovariant_groupUnitary _ g)
  right_inv _ := starAlgHom_ext_groupUnitary fun g => liftCovariant_groupUnitary _ g

/-- On compactly supported functions, the ⋆-homomorphism integrating `u` acts by
`f ↦ ∫ f(g) u_g` against counting measure. -/
theorem liftUnitary_of (u : G →* unitary B)
    (f : ConvolutionAlgebra (trivial : CStarAction G ℂ) Measure.count) :
    liftUnitary G B u (of trivial Measure.count f) =
      ∫ g, f.ofConv g • (u g : B) ∂Measure.count := by
  rw [liftUnitary, Equiv.coe_fn_mk, liftCovariant_of]
  simp [unitaryCovariantPair, Algebra.algebraMap_eq_smul_one]

/-- The ⋆-homomorphism integrating `u` sends each canonical unitary `groupUnitary g` to `u g`. -/
@[simp]
theorem liftUnitary_groupUnitary (u : G →* unitary B) (g : G) :
    liftUnitary G B u (groupUnitary (trivial : CStarAction G ℂ) g) = u g :=
  liftCovariant_groupUnitary _ g

/-- The unitary representation corresponding to a unital ⋆-homomorphism out of `C*(G)` is its
restriction to the canonical unitaries. -/
@[simp]
theorem liftUnitary_symm_apply_coe
    (φ : FullCrossedProduct (trivial : CStarAction G ℂ) Measure.count →⋆ₐ[ℂ] B) (g : G) :
    ((liftUnitary G B).symm φ g : B) = φ (groupUnitary (trivial : CStarAction G ℂ) g) :=
  (rfl)

end GroupAlgebra

end FullCrossedProduct

end TauCeti.CStarAction
