/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.FullSeminorm
public import TauCeti.Analysis.CStarAlgebra.Completion

/-!
# The full twisted crossed product of a central multiplier cocycle

Let `α` be a point-norm continuous action of a locally compact group `G : Type u` on a possibly
nonunital C⋆-algebra `A : Type v`, let `ω` be a normalized continuous central multiplier cocycle of
`α`, and let `μ` be a left Haar measure on `G`. The *full twisted crossed product*
`A ⋊_(α, ω) G` is the completion of the cocycle-twisted convolution algebra on `C_c(G, A)`, with
product `(f *_ω g)(s) = ∫ r, f(r) α_r(g(r⁻¹s)) ω(r, r⁻¹s) dμ(r)`, in the full C⋆-seminorm
`‖f‖ᵤ = sup ‖(π ⋊ U)(f)‖`, the supremum over twisted covariant pairs `(π, U)` on Hilbert spaces in
the universe `max u v`. For `A = ℂ` with the trivial action and a scalar cocycle this is the
twisted group C⋆-algebra `C*(G, ω)`.

The convolution algebra already carries its L¹ norm, so the full seminorm lives on the type synonym
`CentralCocycle.FullConvolutionAlgebra ω μ`. Since the full seminorm is a submultiplicative,
star-invariant seminorm satisfying the C⋆-identity, the completion
`CentralCocycle.FullCrossedProduct ω μ` is a nonunital C⋆-algebra. The canonical ⋆-homomorphism
`FullCrossedProduct.of` from the convolution algebra has dense range and `‖of f‖ = ‖f‖ᵤ`. It is
injective whenever `μ` is inner regular for compact sets on sets of finite measure
(`μ.InnerRegularCompactLTTop`), because the full seminorm is then a norm.

Every integrated form `π ⋊ U` of a twisted covariant pair, on a Hilbert space in any universe,
extends uniquely to a ⋆-homomorphism `CentralCovariantPair.integratedFull` on the full twisted
crossed product. The norm of `A ⋊_(α, ω) G` is the supremum of the norms of these extensions,
`FullCrossedProduct.norm_le_iff`. No unit, separability or σ-finiteness is assumed.

## Main definitions

* `TauCeti.CStarAction.CentralCocycle.FullConvolutionAlgebra`: the cocycle-twisted convolution
  algebra with the full C⋆-seminorm.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct`: the full twisted crossed product
  `A ⋊_(α, ω) G`, a nonunital C⋆-algebra.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.of`: the canonical ⋆-homomorphism from the
  convolution algebra, with dense range.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.lift`: extension of a ⋆-homomorphism
  bounded by the full seminorm to the full twisted crossed product.
* `TauCeti.CStarAction.CentralCovariantPair.integratedFull`: the extension of the integrated form of
  a twisted covariant pair to the full twisted crossed product.

## Main statements

* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.norm_of`: `‖of f‖ = ‖f‖ᵤ`.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.of_injective`: given
  `μ.InnerRegularCompactLTTop`, the canonical map is injective.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.starAlgHom_ext`: ⋆-homomorphisms out of
  the full twisted crossed product are determined on the convolution algebra.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.norm_le_iff`: the norm of the full twisted
  crossed product is the least bound for the integrated forms of twisted covariant pairs.
* `TauCeti.CStarAction.CentralCocycle.FullCrossedProduct.of_eq_of_iff`: two elements of the
  convolution algebra have the same image exactly when all their integrated forms agree.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2 (the universal norm and the full
  crossed product in the untwisted case, whose construction in
  `TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full` this file follows).
-/

public section

noncomputable section

open MeasureTheory UniformSpace

namespace TauCeti.CStarAction

universe u v w

variable {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A} {ω : CentralCocycle α} {μ : Measure G}

namespace CentralCocycle

variable (ω μ) in
/-- The cocycle-twisted convolution algebra `ω.ConvolutionAlgebra μ` on `C_c(G, A)`, with the full
C⋆-seminorm `ConvolutionAlgebra.fullSeminorm ω μ` in place of the L¹ norm. Its completion is the
full twisted crossed product `FullCrossedProduct ω μ`. Use `FullConvolutionAlgebra.toFull` and
`FullConvolutionAlgebra.ofFull` to pass to and from `ω.ConvolutionAlgebra μ`. -/
@[expose] def FullConvolutionAlgebra : Type (max u v) :=
  ω.ConvolutionAlgebra μ

namespace FullConvolutionAlgebra

/-- Regard an element of the twisted convolution algebra as an element with the full seminorm. -/
def toFull : ω.ConvolutionAlgebra μ ≃ FullConvolutionAlgebra ω μ :=
  Equiv.refl _

/-- The element of the twisted convolution algebra underlying an element with the full
seminorm. -/
def ofFull : FullConvolutionAlgebra ω μ ≃ ω.ConvolutionAlgebra μ :=
  Equiv.refl _

@[simp]
theorem toFull_symm : (toFull (ω := ω) (μ := μ)).symm = ofFull :=
  (rfl)

@[simp]
theorem ofFull_symm : (ofFull (ω := ω) (μ := μ)).symm = toFull :=
  (rfl)

@[simp]
theorem ofFull_toFull (f : ω.ConvolutionAlgebra μ) : ofFull (toFull f) = f :=
  (rfl)

@[simp]
theorem toFull_ofFull (f : FullConvolutionAlgebra ω μ) : toFull (ofFull f) = f :=
  (rfl)

variable [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure]

instance : NonUnitalRing (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (NonUnitalRing (ω.ConvolutionAlgebra μ))

instance : Module ℂ (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (Module ℂ (ω.ConvolutionAlgebra μ))

instance : IsScalarTower ℂ (FullConvolutionAlgebra ω μ) (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (IsScalarTower ℂ (ω.ConvolutionAlgebra μ) (ω.ConvolutionAlgebra μ))

instance : SMulCommClass ℂ (FullConvolutionAlgebra ω μ) (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (SMulCommClass ℂ (ω.ConvolutionAlgebra μ) (ω.ConvolutionAlgebra μ))

@[simp]
theorem toFull_zero : toFull (0 : ω.ConvolutionAlgebra μ) = 0 :=
  (rfl)

@[simp]
theorem toFull_add (f g : ω.ConvolutionAlgebra μ) : toFull (f + g) = toFull f + toFull g :=
  (rfl)

@[simp]
theorem toFull_neg (f : ω.ConvolutionAlgebra μ) : toFull (-f) = -toFull f :=
  (rfl)

@[simp]
theorem toFull_sub (f g : ω.ConvolutionAlgebra μ) : toFull (f - g) = toFull f - toFull g :=
  (rfl)

@[simp]
theorem toFull_mul (f g : ω.ConvolutionAlgebra μ) : toFull (f * g) = toFull f * toFull g :=
  (rfl)

@[simp]
theorem toFull_smul (c : ℂ) (f : ω.ConvolutionAlgebra μ) : toFull (c • f) = c • toFull f :=
  (rfl)

@[simp]
theorem ofFull_zero : ofFull (0 : FullConvolutionAlgebra ω μ) = 0 :=
  (rfl)

@[simp]
theorem ofFull_add (f g : FullConvolutionAlgebra ω μ) : ofFull (f + g) = ofFull f + ofFull g :=
  (rfl)

@[simp]
theorem ofFull_neg (f : FullConvolutionAlgebra ω μ) : ofFull (-f) = -ofFull f :=
  (rfl)

@[simp]
theorem ofFull_sub (f g : FullConvolutionAlgebra ω μ) : ofFull (f - g) = ofFull f - ofFull g :=
  (rfl)

@[simp]
theorem ofFull_mul (f g : FullConvolutionAlgebra ω μ) : ofFull (f * g) = ofFull f * ofFull g :=
  (rfl)

@[simp]
theorem ofFull_smul (c : ℂ) (f : FullConvolutionAlgebra ω μ) : ofFull (c • f) = c • ofFull f :=
  (rfl)

variable [LocallyCompactSpace G]

instance : StarRing (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (StarRing (ω.ConvolutionAlgebra μ))

instance : StarModule ℂ (FullConvolutionAlgebra ω μ) :=
  inferInstanceAs (StarModule ℂ (ω.ConvolutionAlgebra μ))

@[simp]
theorem toFull_star (f : ω.ConvolutionAlgebra μ) : toFull (star f) = star (toFull f) :=
  (rfl)

@[simp]
theorem ofFull_star (f : FullConvolutionAlgebra ω μ) : ofFull (star f) = star (ofFull f) :=
  (rfl)

variable (ω μ) in
/-- `FullConvolutionAlgebra.toFull` as an isomorphism of ⋆-algebras. -/
def toFullStarAlgEquiv : ω.ConvolutionAlgebra μ ≃⋆ₐ[ℂ] FullConvolutionAlgebra ω μ where
  __ := toFull
  map_mul' _ _ := (rfl)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  map_star' _ := (rfl)

@[simp]
theorem toFullStarAlgEquiv_apply (f : ω.ConvolutionAlgebra μ) :
    toFullStarAlgEquiv ω μ f = toFull f :=
  (rfl)

@[simp]
theorem toFullStarAlgEquiv_symm_apply (f : FullConvolutionAlgebra ω μ) :
    (toFullStarAlgEquiv ω μ).symm f = ofFull f :=
  (rfl)

/-- The full seminorm makes the twisted convolution algebra a seminormed group. -/
instance : SeminormedAddCommGroup (FullConvolutionAlgebra ω μ) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (FullConvolutionAlgebra ω μ) _
    (ConvolutionAlgebra.fullSeminorm ω μ).toAddGroupSeminorm

/-- The norm of an element of the full convolution algebra is its full seminorm. -/
@[simp]
theorem norm_toFull (f : ω.ConvolutionAlgebra μ) :
    ‖toFull f‖ = ConvolutionAlgebra.fullSeminorm ω μ f :=
  (rfl)

/-- The norm of an element of the full convolution algebra is the full seminorm of the underlying
element of the twisted convolution algebra. -/
theorem norm_def (f : FullConvolutionAlgebra ω μ) :
    ‖f‖ = ConvolutionAlgebra.fullSeminorm ω μ (ofFull f) :=
  (rfl)

instance : NormedSpace ℂ (FullConvolutionAlgebra ω μ) where
  __ : Module ℂ (FullConvolutionAlgebra ω μ) := inferInstance
  norm_smul_le c f := by
    simp only [norm_def, ofFull_smul]
    exact (map_smul_eq_mul _ _ _).le

/-- The full seminorm is submultiplicative, so the twisted convolution algebra is a seminormed
ring for it. -/
instance : NonUnitalSeminormedRing (FullConvolutionAlgebra ω μ) where
  __ : SeminormedAddCommGroup (FullConvolutionAlgebra ω μ) := inferInstance
  __ : NonUnitalRing (FullConvolutionAlgebra ω μ) := inferInstance
  norm_mul_le f g := by
    simpa only [norm_def, ofFull_mul] using
      ConvolutionAlgebra.fullSeminorm_mul_le (ofFull f) (ofFull g)

/-- The twisted involution is isometric for the full seminorm. -/
instance : NormedStarGroup (FullConvolutionAlgebra ω μ) where
  norm_star_le f := by
    simp only [norm_def, ofFull_star, ConvolutionAlgebra.fullSeminorm_star, le_refl]

/-- The full seminorm satisfies the C⋆-identity on the twisted convolution algebra. -/
theorem norm_star_mul_self (f : FullConvolutionAlgebra ω μ) : ‖star f * f‖ = ‖f‖ * ‖f‖ := by
  simpa only [norm_def, ofFull_mul, ofFull_star] using
    ConvolutionAlgebra.fullSeminorm_star_mul_self (ofFull f)

end FullConvolutionAlgebra

end CentralCocycle

open CentralCocycle CentralCocycle.FullConvolutionAlgebra

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure]

namespace CentralCocycle

variable (ω μ) in
/-- The full twisted crossed product `A ⋊_(α, ω) G` of the C⋆-dynamical system `(A, G, α)` and the
central multiplier cocycle `ω`: the completion of the cocycle-twisted convolution algebra in the
full C⋆-seminorm. It is a nonunital C⋆-algebra, and the canonical map `FullCrossedProduct.of` from
the twisted convolution algebra has dense range. For `A = ℂ` with the trivial action and a scalar
cocycle it is the twisted group C⋆-algebra `C*(G, ω)`. -/
@[expose] def FullCrossedProduct : Type (max u v) :=
  Completion (FullConvolutionAlgebra ω μ)

namespace FullCrossedProduct

/-- The completion of the twisted convolution algebra in the full seminorm is a C⋆-algebra. -/
instance : NonUnitalCStarAlgebra (Completion (FullConvolutionAlgebra ω μ)) where
  toCStarRing := Completion.cstarRing fun f => (norm_star_mul_self f).ge

/-- The full twisted crossed product is a nonunital C⋆-algebra. -/
instance : NonUnitalCStarAlgebra (FullCrossedProduct ω μ) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Completion (FullConvolutionAlgebra ω μ)))

variable (ω μ) in
/-- The canonical ⋆-homomorphism from the twisted convolution algebra into the full crossed
product. -/
def of : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ] FullCrossedProduct ω μ :=
  (Completion.coeNonUnitalStarAlgHom ℂ).comp (toFullStarAlgEquiv ω μ).toNonUnitalStarAlgHom

/-- The image of `f` under the completion map of `FullConvolutionAlgebra ω μ` is `of ω μ f`. -/
@[simp]
theorem coe_toFull_eq_of (f : ω.ConvolutionAlgebra μ) :
    ((toFull f : Completion (FullConvolutionAlgebra ω μ)) : FullCrossedProduct ω μ) = of ω μ f :=
  (congrFun (Completion.coe_coeNonUnitalStarAlgHom ℂ) (toFull f)).symm

/-- The norm of the image of `f` in the full twisted crossed product is its full seminorm `‖f‖ᵤ`. -/
@[simp]
theorem norm_of (f : ω.ConvolutionAlgebra μ) :
    ‖of ω μ f‖ = ConvolutionAlgebra.fullSeminorm ω μ f := by
  rw [← coe_toFull_eq_of]
  exact Completion.norm_coe (toFull f)

/-- The image of `f` in the full twisted crossed product has norm at most its L¹ norm. -/
theorem norm_of_le (f : ω.ConvolutionAlgebra μ) : ‖of ω μ f‖ ≤ ‖f‖ :=
  (norm_of f).trans_le (ConvolutionAlgebra.fullSeminorm_le_norm f)

/-- The canonical map is continuous for the L¹ topology on the twisted convolution algebra. -/
theorem continuous_of : Continuous (of ω μ) :=
  AddMonoidHomClass.continuous_of_bound (of ω μ) 1 fun f => by
    simpa only [one_mul] using norm_of_le f

/-- The twisted convolution algebra is dense in the full twisted crossed product. -/
theorem denseRange_of : DenseRange (of ω μ) := by
  rw [show ⇑(of ω μ) =
      fun f ↦ ((toFull f : Completion (FullConvolutionAlgebra ω μ)) : FullCrossedProduct ω μ) from
    funext fun f ↦ (coe_toFull_eq_of f).symm]
  exact Completion.denseRange_coe.comp toFull.surjective.denseRange (Completion.continuous_coe _)

/-- Compactly supported continuous functions `C_c(G, A)` map densely into
`FullCrossedProduct ω μ`. -/
theorem denseRange_of_comp_toConv :
    DenseRange ((of ω μ) ∘ ConvolutionAlgebra.toConv) := by
  rw [DenseRange, (Function.RightInverse.surjective ConvolutionAlgebra.toConv_ofConv).range_comp]
  exact denseRange_of

/-- To prove a closed property of every element of the full twisted crossed product, it suffices to
prove it on the twisted convolution algebra. -/
@[elab_as_elim]
theorem induction_on {p : FullCrossedProduct ω μ → Prop} (x : FullCrossedProduct ω μ)
    (hp : IsClosed {x | p x}) (ih : ∀ f, p (of ω μ f)) : p x :=
  Completion.induction_on (p := p) x hp fun f => coe_toFull_eq_of (ofFull f) ▸ ih (ofFull f)

/-- If `μ` is inner regular for compact sets on sets of finite measure, the canonical map from the
twisted convolution algebra into the full twisted crossed product is injective. -/
theorem of_injective [μ.InnerRegularCompactLTTop] : Function.Injective (of ω μ) :=
  (injective_iff_map_eq_zero (of ω μ)).2 fun f hf =>
    ConvolutionAlgebra.fullSeminorm_eq_zero_iff.1 (by rw [← norm_of, hf, norm_zero])

open scoped CStarAlgebra in
/-- ⋆-homomorphisms from the full twisted crossed product into a C⋆-algebra are determined by their
values on the twisted convolution algebra. -/
@[ext]
theorem starAlgHom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : FullCrossedProduct ω μ →⋆ₙₐ[ℂ] B} (h : φ.comp (of ω μ) = ψ.comp (of ω μ)) :
    φ = ψ :=
  NonUnitalStarAlgHom.ext fun x => induction_on x (isClosed_eq (map_continuous φ)
    (map_continuous ψ)) fun f => congr($h f)

/-- Continuous linear maps out of the full twisted crossed product are determined by their values on
the twisted convolution algebra. -/
@[ext]
theorem continuousLinearMap_ext {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E]
    [Module ℂ E] {S T : FullCrossedProduct ω μ →L[ℂ] E}
    (h : ∀ f, S (of ω μ f) = T (of ω μ f)) : S = T :=
  ContinuousLinearMap.ext fun x => induction_on x (isClosed_eq S.continuous T.continuous) h

variable {D : Type*} [NonUnitalCStarAlgebra D]
  (ρ : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ] D)
  (hρ : ∀ f, ‖ρ f‖ ≤ ConvolutionAlgebra.fullSeminorm ω μ f)

/-- Extend a ⋆-homomorphism bounded by the full seminorm to the full twisted crossed product.
Its values on compactly supported coefficients are given by `lift_of`, and these determine
it uniquely by `starAlgHom_ext`. -/
def lift : FullCrossedProduct ω μ →⋆ₙₐ[ℂ] D :=
  (ρ.comp (toFullStarAlgEquiv ω μ).symm.toNonUnitalStarAlgHom).fromCompletion <|
    AddMonoidHomClass.continuous_of_bound _ 1 fun f => by simpa [norm_def] using hρ (ofFull f)

/-- The extension agrees with the original ⋆-homomorphism on compactly supported coefficients. -/
@[simp]
theorem lift_of (f : ω.ConvolutionAlgebra μ) : lift ρ hρ (of ω μ f) = ρ f := by
  rw [← coe_toFull_eq_of]
  -- `lift ρ hρ` is by definition the extension from the completion of `FullConvolutionAlgebra ω μ`.
  exact (NonUnitalStarAlgHom.fromCompletion_apply_coe _ _ (toFull f)).trans (by simp)

/-- Composing the extension with the canonical map recovers the original ⋆-homomorphism. -/
@[simp]
theorem lift_comp_of : (lift ρ hρ).comp (of ω μ) = ρ :=
  NonUnitalStarAlgHom.ext (lift_of ρ hρ)

end FullCrossedProduct

end CentralCocycle

namespace CentralCovariantPair

open FullCrossedProduct

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (P : CentralCovariantPair H α ω)

variable (μ) in
/-- The integrated form `π ⋊ U` of a twisted covariant pair on a Hilbert space in any universe,
extended by continuity to a ⋆-homomorphism on the full twisted crossed product. -/
def integratedFull : FullCrossedProduct ω μ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  lift (P.integratedStarAlgHom μ)
    (ConvolutionAlgebra.norm_integratedStarAlgHom_le_fullSeminorm P)

/-- On the twisted convolution algebra, the extended integrated form is the integrated form. -/
@[simp]
theorem integratedFull_of (f : ω.ConvolutionAlgebra μ) :
    P.integratedFull μ (of ω μ f) = P.integratedStarAlgHom μ f :=
  lift_of _ _ f

/-- The vector formula for the extended integrated form on the twisted convolution algebra:
`(π ⋊ U)(f) ξ = ∫ π(f(s)) U_s ξ dμ(s)`. -/
theorem integratedFull_of_apply (f : ω.ConvolutionAlgebra μ) (ξ : H) :
    P.integratedFull μ (of ω μ f) ξ =
      ∫ s, P.pi (f.ofConv s) ((P.unitaryMap s : H →L[ℂ] H) ξ) ∂μ := by
  rw [integratedFull_of, integratedStarAlgHom_apply, integratedOperator_apply]

@[simp]
theorem integratedFull_comp_of :
    (P.integratedFull μ).comp (of ω μ) = P.integratedStarAlgHom μ :=
  NonUnitalStarAlgHom.ext (integratedFull_of P)

end CentralCovariantPair

namespace CentralCocycle.FullCrossedProduct

/-- The norm of the full twisted crossed product is the least bound for the extended integrated
forms of twisted covariant pairs on Hilbert spaces in the universe `max u v`. -/
theorem norm_le_iff {x : FullCrossedProduct ω μ} {c : ℝ} :
    ‖x‖ ≤ c ↔
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (P : CentralCovariantPair H α ω), ‖P.integratedFull μ x‖ ≤ c := by
  refine ⟨fun h _ _ _ _ P => (NonUnitalStarAlgHom.norm_apply_le _ x).trans h, fun h => ?_⟩
  -- Approximate `x` by `of f` within `ε`: every integrated form is then within `ε` at `f`, so the
  -- full seminorm of `f` is at most `c + ε`.
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨f, hf⟩ := (denseRange_of (ω := ω) (μ := μ)).exists_dist_lt x (half_pos hε)
  have hf' : ‖x - of ω μ f‖ < ε / 2 := by rwa [← dist_eq_norm]
  have hfc : ‖of ω μ f‖ ≤ c + ε / 2 := by
    rw [norm_of, ConvolutionAlgebra.fullSeminorm_le_iff]
    intro H _ _ _ P
    rw [← P.integratedFull_of]
    calc ‖P.integratedFull μ (of ω μ f)‖
        ≤ ‖P.integratedFull μ x‖ + ‖P.integratedFull μ (x - of ω μ f)‖ := by
          rw [map_sub, norm_sub_rev]
          exact norm_le_insert' _ _
      _ ≤ c + ε / 2 :=
          add_le_add (h H P) ((NonUnitalStarAlgHom.norm_apply_le _ _).trans hf'.le)
  calc ‖x‖ ≤ ‖of ω μ f‖ + ‖x - of ω μ f‖ := norm_le_insert' x (of ω μ f)
    _ < c + ε := by linarith

/-- Two elements of the twisted convolution algebra have the same image in the full twisted crossed
product exactly when their integrated forms agree for every twisted covariant pair on a Hilbert
space in the universe `max u v`. -/
theorem of_eq_of_iff {f g : ω.ConvolutionAlgebra μ} :
    of ω μ f = of ω μ g ↔
      ∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (P : CentralCovariantPair H α ω),
          P.integratedStarAlgHom μ f = P.integratedStarAlgHom μ g := by
  refine ⟨fun h H _ _ _ P => by simpa using congr(P.integratedFull μ $h), fun h => ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_of]
  refine le_antisymm (ConvolutionAlgebra.fullSeminorm_le_iff.2 fun H _ _ _ P => ?_)
    (apply_nonneg _ _)
  rw [map_sub, h H P, sub_self, norm_zero]

end CentralCocycle.FullCrossedProduct

end TauCeti.CStarAction
