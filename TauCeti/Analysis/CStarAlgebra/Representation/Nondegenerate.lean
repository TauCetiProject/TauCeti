/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.Normed.Module.Multiplier
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Nondegenerate representations and their extension to multipliers

A representation `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` of a possibly nonunital C⋆-algebra on a Hilbert
space is *nondegenerate* when the vectors `π a ξ` span a dense subspace of `H`. Equivalently, no
nonzero vector is annihilated by every `π a`, and `π e ξ → ξ` along any left approximate unit `e`.

A nondegenerate representation extends uniquely to a unital star-algebra homomorphism
`π' := π.multiplierExtension hπ : 𝓜(ℂ, A) →⋆ₐ[ℂ] (H →L[ℂ] H)` of the multiplier algebra. It is
characterized by `π' m * π a = π (m * a)`, and it is the strong limit of `π (m * e)` along any
left approximate unit `e`, norm-bounded or not. Its underlying algebra homomorphism is
`ContinuousLinearMap.multiplierExtension`; the centralizer identities imply preservation of star.
This extension is how covariant pairs `(π, U)`
with unitary multipliers `U_s` are obtained from nondegenerate representations of crossed products.

## Main declarations

* `NonUnitalStarAlgHom.IsNondegenerate`: density of the span of the vectors `π a ξ`, unfolded by
  `isNondegenerate_iff_dense`.
* `NonUnitalStarAlgHom.IsNondegenerate.map_one`, `NonUnitalStarAlgHom.isNondegenerate_of_map_one`,
  `NonUnitalStarAlgHom.IsNondegenerate.toStarAlgHom`: a representation of a unital C⋆-algebra is
  nondegenerate exactly when it sends `1` to `1`, and therefore upgrades to a unital
  `⋆`-algebra homomorphism.
* `NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero`: nondegeneracy means that no
  nonzero vector is killed by the whole representation.
* `NonUnitalStarAlgHom.IsNondegenerate.dense_range_of_forall_apply_eq_zero`: if no nonzero
  positive continuous linear functional vanishes at `h`, then `π h` has dense range.
* `NonUnitalStarAlgHom.isNondegenerate_iff_tendsto`: nondegeneracy means that the representation
  of a left approximate unit, norm-bounded or not, converges strongly to the identity.
* `NonUnitalStarAlgHom.IsNondegenerate.norm_vectorPositiveFunctional`: the vector functional
  `a ↦ ⟪ξ, π a ξ⟫` of a nondegenerate representation has norm `‖ξ‖ ^ 2`, so a unit vector gives a
  state.
* `NonUnitalStarAlgHom.topologicalClosure_span_range_comp_eq`,
  `NonUnitalStarAlgHom.isNondegenerate_iff_dense_span_comp`, and
  `NonUnitalStarAlgHom.IsNondegenerate.dense_range_of_denseRange_mul_left`: nondegeneracy can be
  checked on any dense subset of `A`, and `π h` has dense range whenever `h * A` is dense in `A`.
* `NonUnitalStarAlgHom.multiplierExtension`: the extension to the multiplier algebra, with its
  characterizing identities `multiplierExtension_mul_eq_fst` and
  `mul_multiplierExtension_eq_snd`, the uniqueness statement
  `eq_multiplierExtension_of_apply_coe`, the strong-limit formula
  `tendsto_multiplierExtension_apply`, and `mapsTo_multiplierExtension`: a closed set invariant
  under `π` is invariant under `π'`.
* `NonUnitalStarAlgHom.isNondegenerate_of_subsingleton_space`,
  `NonUnitalStarAlgHom.not_isNondegenerate_of_subsingleton_domain`,
  `NonUnitalStarAlgHom.isNondegenerate_conjStarAlgEquiv_comp_iff`: degenerate-carrier edge cases
  and invariance of nondegeneracy under unitary equivalence.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Section 1.1 and Proposition 2.39.
* Iain Raeburn and Dana Williams, *Morita Equivalence and Continuous-Trace C*-Algebras*,
  Corollary 2.51.
-/

public section

noncomputable section

open Filter TauCeti Topology
open scoped CStarAlgebra ComplexOrder MultiplierAlgebra InnerProductSpace WithCStarModule

namespace NonUnitalStarAlgHom

variable {A H : Type*} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A representation of a C⋆-algebra on a Hilbert space is *nondegenerate* when the vectors
`π a ξ` span a dense subspace. -/
def IsNondegenerate (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Dense (Submodule.span ℂ (⋃ a, Set.range (π a)) : Set H)

variable {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- Unfolding lemma: nondegeneracy is density of the span of the vectors `π a ξ`. -/
theorem isNondegenerate_iff_dense :
    π.IsNondegenerate ↔ Dense (Submodule.span ℂ (⋃ a, Set.range (π a)) : Set H) :=
  Iff.rfl

/-- Operators agreeing after composition with every operator of a nondegenerate representation
are equal. -/
theorem IsNondegenerate.ext (hπ : π.IsNondegenerate) {S T : H →L[ℂ] H}
    (h : ∀ a, S * π a = T * π a) : S = T := by
  refine ContinuousLinearMap.ext_on hπ fun x hx => ?_
  obtain ⟨a, ξ, rfl⟩ := Set.mem_iUnion.1 hx
  simpa using congr($(h a) ξ)

/-- A representation of a unital C⋆-algebra sending the identity to the identity operator is
nondegenerate. -/
theorem isNondegenerate_of_map_one {B : Type*} [CStarAlgebra B] {ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : ρ 1 = 1) : ρ.IsNondegenerate := fun ξ =>
  subset_closure <| Submodule.subset_span <| Set.mem_iUnion.2 ⟨1, ξ, by simp [hρ]⟩

/-- A nondegenerate representation of a unital C⋆-algebra sends the identity to the identity
operator. -/
theorem IsNondegenerate.map_one {B : Type*} [CStarAlgebra B] {ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : ρ.IsNondegenerate) : ρ 1 = 1 :=
  hρ.ext fun b => by rw [← map_mul, one_mul, one_mul]

/-- Upgrade a nondegenerate representation of a unital C⋆-algebra to a unital `⋆`-algebra
homomorphism. -/
def IsNondegenerate.toStarAlgHom {B : Type*} [CStarAlgebra B] {ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hρ : ρ.IsNondegenerate) : B →⋆ₐ[ℂ] (H →L[ℂ] H) where
  __ := ρ
  map_one' := hρ.map_one
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, hρ.map_one]

/-- Coercing `hρ.toStarAlgHom` to a function recovers `ρ`. -/
@[simp]
theorem IsNondegenerate.coe_toStarAlgHom {B : Type*} [CStarAlgebra B]
    {ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : ρ.IsNondegenerate) :
    ⇑hρ.toStarAlgHom = ρ :=
  (rfl)

/-- Coercing `hρ.toStarAlgHom` to a non-unital `⋆`-algebra homomorphism recovers `ρ`. -/
@[simp]
theorem IsNondegenerate.toNonUnitalStarAlgHom_toStarAlgHom {B : Type*} [CStarAlgebra B]
    {ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : ρ.IsNondegenerate) :
    hρ.toStarAlgHom.toNonUnitalStarAlgHom = ρ :=
  (rfl)

/-- The Banach-module extension, before recording preservation of star. -/
private def extensionAlgHom (hπ : π.IsNondegenerate) : 𝓜(ℂ, A) →ₐ[ℂ] (H →L[ℂ] H) := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  let ρ : A →L[ℂ] H →L[ℂ] H := (LinearMap.ofClass π).mkContinuous 1
    (fun a => by simpa only [LinearMap.coe_ofClass, one_mul] using norm_apply_le π a)
  exact ρ.multiplierExtension (map_mul π) hπ hl.eventually_norm hl.tendsto_mul_right

private theorem extensionAlgHom_mul (hπ : π.IsNondegenerate) (m : 𝓜(ℂ, A)) (a : A) :
    extensionAlgHom hπ m * π a = π (m.fst a) := by
  dsimp only [extensionAlgHom]
  exact ContinuousLinearMap.multiplierExtension_mul_eq_fst ..

private theorem eq_extensionAlgHom (hπ : π.IsNondegenerate) {m : 𝓜(ℂ, A)} {T : H →L[ℂ] H}
    (hT : ∀ a, T * π a = π (m.fst a)) : T = extensionAlgHom hπ m := by
  dsimp only [extensionAlgHom]
  exact (ContinuousLinearMap.eq_multiplierExtension_iff ..).2 hT

private theorem mul_extensionAlgHom (hπ : π.IsNondegenerate) (m : 𝓜(ℂ, A)) (a : A) :
    π a * extensionAlgHom hπ m = π (m.snd a) :=
  hπ.ext fun b => by rw [mul_assoc, extensionAlgHom_mul, ← map_mul, ← map_mul, m.central]

/-- The extension of a nondegenerate representation to the multiplier algebra: the unique
operator `π' m` with `π' m * π a = π (m * a)` for every `a`. -/
def multiplierExtension (hπ : π.IsNondegenerate) : 𝓜(ℂ, A) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toAlgHom := extensionAlgHom hπ
  map_star' m := (eq_extensionAlgHom hπ fun a => by
    rw [DoubleCentralizer.star_fst, map_star π, ← mul_extensionAlgHom hπ, star_mul,
      ← map_star π, star_star]
    rfl).symm

variable (hπ : π.IsNondegenerate)

/-- The defining identity `π' m * π a = π (m * a)` of the multiplier extension. -/
@[simp]
theorem multiplierExtension_mul_eq_fst (m : 𝓜(ℂ, A)) (a : A) :
    π.multiplierExtension hπ m * π a = π (m.fst a) :=
  extensionAlgHom_mul hπ m a

/-- The right-handed identity `π a * π' m = π (a * m)` of the multiplier extension. -/
@[simp]
theorem mul_multiplierExtension_eq_snd (m : 𝓜(ℂ, A)) (a : A) :
    π a * π.multiplierExtension hπ m = π (m.snd a) :=
  mul_extensionAlgHom hπ m a

/-- The multiplier extension sends `π a ξ` to `π (m * a) ξ`. -/
@[simp]
theorem multiplierExtension_apply_apply (m : 𝓜(ℂ, A)) (a : A) (ξ : H) :
    π.multiplierExtension hπ m (π a ξ) = π (m.fst a) ξ :=
  congr($(multiplierExtension_mul_eq_fst hπ m a) ξ)

/-- An operator equals `π' m` exactly when it satisfies the defining identity. -/
theorem eq_multiplierExtension_iff {m : 𝓜(ℂ, A)} {T : H →L[ℂ] H} :
    T = π.multiplierExtension hπ m ↔ ∀ a, T * π a = π (m.fst a) :=
  ⟨fun h a => h ▸ multiplierExtension_mul_eq_fst hπ m a, eq_extensionAlgHom hπ⟩

/-- The multiplier extension restricts to `π` on `A`. -/
@[simp]
theorem multiplierExtension_coe (a : A) : π.multiplierExtension hπ (a : 𝓜(ℂ, A)) = π a :=
  ((eq_multiplierExtension_iff hπ).2 fun b => by simp).symm

/-- The multiplier extension is the only multiplicative map on `𝓜(ℂ, A)` extending `π`. -/
theorem eq_multiplierExtension_of_apply_coe {F : Type*} [FunLike F 𝓜(ℂ, A) (H →L[ℂ] H)]
    [MulHomClass F 𝓜(ℂ, A) (H →L[ℂ] H)] (ψ : F) (hψ : ∀ a : A, ψ a = π a) :
    ⇑ψ = π.multiplierExtension hπ := by
  funext m
  refine (eq_multiplierExtension_iff hπ).2 fun a => ?_
  rw [← hψ, ← map_mul, DoubleCentralizer.mul_coe_eq_coe_fst, hψ]

omit hπ in
/-- A representation on a Hilbert space `H` is nondegenerate exactly when its action on `H`, as a
Hilbert C⋆-module over `ℂ`, is. -/
theorem isNondegenerateAction_compToAdjointableMap_iff :
    π.compToAdjointableMap.IsNondegenerateAction ↔ π.IsNondegenerate := by
  have h : (Set.range fun p : A × H => π.compToAdjointableMap p.1 p.2) = ⋃ a, Set.range (π a) :=
    Set.ext fun _ => by simp [Prod.exists]
  rw [isNondegenerateAction_iff_dense, h, isNondegenerate_iff_dense]

omit hπ in
/-- Along any net `e` with `e * a → a` for all `a : A`, norm-bounded or not, a representation is
nondegenerate exactly when `π e` converges strongly to the identity. This is
`NonUnitalStarAlgHom.isNondegenerateAction_iff_tendsto` for the Hilbert C⋆-module `H` over `ℂ`. -/
theorem isNondegenerate_iff_tendsto {l : Filter A} [l.NeBot] (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) :
    π.IsNondegenerate ↔ ∀ ξ, Tendsto (fun e => π e ξ) l (𝓝 ξ) := by
  simp [← isNondegenerateAction_compToAdjointableMap_iff, isNondegenerateAction_iff_tendsto hl]

/-- Along any net `e` with `e * a → a` for all `a : A`, norm-bounded or not, the operators
`π (m * e)` converge strongly to the multiplier extension `π' m`. -/
theorem tendsto_multiplierExtension_apply {l : Filter A} (hl : ∀ a, Tendsto (· * a) l (𝓝 a))
    (m : 𝓜(ℂ, A)) (ξ : H) :
    Tendsto (fun e => π (m.fst e) ξ) l (𝓝 (π.multiplierExtension hπ m ξ)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  simpa [Function.comp_def] using ((π.multiplierExtension hπ m).continuous.tendsto ξ).comp
    ((isNondegenerate_iff_tendsto hl).1 hπ ξ)

/-- A closed set invariant under every operator of a nondegenerate representation is invariant
under its multiplier extension. -/
theorem mapsTo_multiplierExtension {S : Set H} (hS : IsClosed S)
    (h : ∀ a, Set.MapsTo (π a) S S) (m : 𝓜(ℂ, A)) :
    Set.MapsTo (π.multiplierExtension hπ m) S S := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  exact fun ξ hξ => hS.mem_of_tendsto
    (tendsto_multiplierExtension_apply hπ hl.tendsto_mul_right m ξ)
    (.of_forall fun e => h (m.fst e) hξ)

/-- Strict continuity of a norm-bounded family of multipliers gives strong continuity of its image
under the multiplier extension: if `x ↦ u x * a` is norm continuous for every `a` and
`‖u x‖ ≤ C`, then `x ↦ π' (u x) ξ` is continuous for every vector `ξ`. Only the left half of
strict continuity is needed. This applies to strictly continuous unitary multiplier groups. -/
theorem continuous_multiplierExtension_apply {X : Type*} [TopologicalSpace X]
    {u : X → 𝓜(ℂ, A)} (hu : ∀ a, Continuous fun x => (u x).fst a) {C : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (ξ : H) : Continuous fun x => π.multiplierExtension hπ (u x) ξ := by
  refine ContinuousLinearMap.continuous_apply_of_dense_span
    (f := fun x => π.multiplierExtension hπ (u x)) hπ
    (fun x => (norm_apply_le (π.multiplierExtension hπ).toNonUnitalStarAlgHom _).trans (hC x))
    (fun _ hx => ?_) ξ
  obtain ⟨a, η, rfl⟩ := Set.mem_iUnion.1 hx
  simp only [multiplierExtension_apply_apply]
  fun_prop

/-- The vector functional of `ξ` for a nondegenerate representation has norm `‖ξ‖ ^ 2`. -/
theorem IsNondegenerate.norm_vectorPositiveFunctional [PartialOrder A] [StarOrderedRing A]
    (hπ : π.IsNondegenerate) (ξ : H) :
    ‖(π.vectorPositiveFunctional ξ : A →L[ℂ] ℂ)‖ = ‖ξ‖ ^ 2 := by
  have hl := CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hlim : Tendsto (π.vectorPositiveFunctional ξ) (CStarAlgebra.approximateUnit A)
      (𝓝 ⟪ξ, ξ⟫_ℂ) :=
    (tendsto_const_nhds.inner
      ((isNondegenerate_iff_tendsto hl.tendsto_mul_right).1 hπ ξ)).congr
        fun a ↦ (π.vectorPositiveFunctional_apply ξ a).symm
  refine Complex.ofReal_injective <|
    (tendsto_nhds_unique ((π.vectorPositiveFunctional ξ).tendsto_nhds_opNorm hl) hlim).trans ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- A representation is nondegenerate exactly when no nonzero vector is annihilated by every
operator of the representation. -/
theorem isNondegenerate_iff_forall_apply_eq_zero :
    π.IsNondegenerate ↔ ∀ ξ, (∀ a, π a ξ = 0) → ξ = 0 := by
  refine ⟨fun hπ ξ h => ?_, fun h => ?_⟩
  · let := CStarAlgebra.spectralOrder A
    have := CStarAlgebra.spectralOrderedRing A
    have hl := CStarAlgebra.increasingApproximateUnit A
    have := hl.neBot
    exact tendsto_nhds_unique
      ((isNondegenerate_iff_tendsto hl.tendsto_mul_right).1 hπ ξ) (by simp [h])
  · rw [IsNondegenerate, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    refine fun ξ hξ => h ξ fun a => ext_inner_left ℂ fun v => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    exact (Submodule.mem_orthogonal _ _).1 hξ _ <|
      Submodule.subset_span <| Set.mem_iUnion.2 ⟨star a, v, rfl⟩

/-- If no nonzero positive continuous linear functional on `A` vanishes at `h`, then `π h` has
dense range for every nondegenerate representation `π` of `A`. -/
theorem IsNondegenerate.dense_range_of_forall_apply_eq_zero [PartialOrder A] [StarOrderedRing A]
    (hπ : π.IsNondegenerate) {h : A} (hpos : ∀ φ : A →P[ℂ] ℂ, φ h = 0 → φ = 0) :
    Dense (Set.range (π h)) := by
  refine ContinuousLinearMap.adjoint_injective_iff_denseRange.1
    ((injective_iff_map_eq_zero _).2 fun v hπhv => ?_)
  have hv : π.vectorPositiveFunctional v = 0 := hpos _ <| by
    rw [vectorPositiveFunctional_apply, ← ContinuousLinearMap.adjoint_inner_left, hπhv,
      inner_zero_left]
  refine (isNondegenerate_iff_forall_apply_eq_zero.1 hπ) v fun b => ?_
  have hval : ⟪v, π (star b * b) v⟫_ℂ = 0 := by
    rw [← vectorPositiveFunctional_apply, hv]
    simp
  rw [TauCeti.inner_star_mul_right] at hval
  exact inner_self_eq_zero.1 hval

/-- Restricting a Hilbert-space representation of `A` to a dense subset `Set.range g` generates the
same closed essential subspace of `H`. -/
theorem topologicalClosure_span_range_comp_eq {ι : Type*} {g : ι → A} (hg : DenseRange g)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (Submodule.span ℂ (⋃ i, Set.range (π (g i)))).topologicalClosure =
      (Submodule.span ℂ (⋃ a, Set.range (π a))).topologicalClosure :=
  hg.topologicalClosure_span_iUnion_range_comp_eq (R := ℂ) (L := fun a => ⇑(π a)) fun _ =>
    by fun_prop

/-- For any `g : ι → A` with dense range, `π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)` is nondegenerate if and only
if the vectors `π (g i) ξ` span a dense subspace of `H`. -/
theorem isNondegenerate_iff_dense_span_comp {ι : Type*} {g : ι → A} (hg : DenseRange g) :
    π.IsNondegenerate ↔ Dense (Submodule.span ℂ (⋃ i, Set.range (π (g i))) : Set H) := by
  simp_rw [isNondegenerate_iff_dense, Submodule.dense_iff_topologicalClosure_eq_top,
    topologicalClosure_span_range_comp_eq hg]

/-- If `h * A` is dense in `A`, then `π h` has dense range for every nondegenerate representation
`π` of `A`. -/
theorem IsNondegenerate.dense_range_of_denseRange_mul_left (hπ : π.IsNondegenerate) {h : A}
    (hd : DenseRange fun b : A => h * b) : Dense (Set.range (π h)) := by
  have hsub :
      Submodule.span ℂ (⋃ b : A, Set.range (π (h * b))) ≤ LinearMap.range (π h : H →ₗ[ℂ] H) := by
    refine Submodule.span_le.2 (Set.iUnion_subset fun b => ?_)
    rw [map_mul]
    exact Set.range_comp_subset_range (π b) (π h)
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range]
  exact ((isNondegenerate_iff_dense_span_comp hd).1 hπ).mono hsub

/-- Every representation on a zero Hilbert space is nondegenerate. -/
@[simp]
theorem isNondegenerate_of_subsingleton_space [Subsingleton H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    π.IsNondegenerate :=
  isNondegenerate_iff_forall_apply_eq_zero.2 fun ξ _ => Subsingleton.elim ξ 0

/-- Some operator of a nondegenerate representation on a nonzero Hilbert space is nonzero. -/
theorem IsNondegenerate.exists_apply_ne_zero [Nontrivial H] (hπ : π.IsNondegenerate) :
    ∃ a, π a ≠ 0 := by
  by_contra! h
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  exact hξ <| isNondegenerate_iff_forall_apply_eq_zero.1 hπ ξ fun a => by
    rw [h a, _root_.zero_apply]

/-- No representation of a zero C⋆-algebra on a nontrivial Hilbert space is nondegenerate. -/
@[simp]
theorem not_isNondegenerate_of_subsingleton_domain [Subsingleton A] [Nontrivial H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : ¬ π.IsNondegenerate := fun hπ =>
  let ⟨a, ha⟩ := hπ.exists_apply_ne_zero
  ha (by rw [Subsingleton.elim a 0, map_zero])

/-- Conjugating a representation by a linear isometric equivalence preserves nondegeneracy. -/
@[simp]
theorem isNondegenerate_conjStarAlgEquiv_comp_iff {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (U : H ≃ₗᵢ[ℂ] K) :
    (U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp π).IsNondegenerate ↔ π.IsNondegenerate := by
  simp only [isNondegenerate_iff_forall_apply_eq_zero, comp_apply,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    map_eq_zero_iff U U.injective]
  refine ⟨fun h ξ hξ => U.injective ?_, fun h η hη => U.symm.injective ?_⟩
  · simpa only [map_zero] using h (U ξ) fun a => by simpa only [U.symm_apply_apply] using hξ a
  · simpa only [map_zero] using h (U.symm η) hη

/-- Precomposing a representation with a star homomorphism of dense range preserves and reflects
nondegeneracy. -/
theorem isNondegenerate_comp_iff {B : Type*} [NonUnitalCStarAlgebra B] {φ : B →⋆ₙₐ[ℂ] A}
    (hφ : DenseRange φ) : (π.comp φ).IsNondegenerate ↔ π.IsNondegenerate := by
  rw [isNondegenerate_iff_dense_span_comp hφ, isNondegenerate_iff_dense]
  simp only [comp_apply]

end NonUnitalStarAlgHom
