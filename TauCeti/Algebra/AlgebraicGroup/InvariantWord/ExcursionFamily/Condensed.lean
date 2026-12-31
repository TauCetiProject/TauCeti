/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Discretization
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Localization
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.InvariantWord.GenericTuple
import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.PiTensorProduct.FiniteType
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.Topology.DenseRange
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Condensed excursion families

Let `Γ` be a monoid with a topology, for instance a topological group, with a homomorphism
`q : Γ →* Q`, and let `k` be a topological ring, for instance `ℤ_ℓ`. An excursion family `Θ` for `Γ`
with values in a `k`-algebra `A` without a topology is *condensed* if each function
`Θₙ f : Γⁿ → A` is FG-continuous on the compact subsets of `Γⁿ` (`TauCeti.FGContinuousOnCompacts`).
For Hausdorff `Γ` this means that the `Θₙ f` are maps of condensed sets from `Γⁿ` to the relatively
discrete condensed algebra of `A`. This is the continuity condition of Fargues and Scholze.

Suppose that `k` is noetherian and profinite, and that `Γ` is weakly locally compact. Let
`i : D →* Γ` be a homomorphism from an abstract group with dense image. A condensed family is
determined by its restriction to `D`. The converse problem is to extend a family from `D` to `Γ`.
This file does so for the points of an affine group `Spec H`, if `D` is a discretization of `Γ`:
each crossed cocycle of `D` extends to a condensed crossed cocycle of `Γ`
(`TauCeti.CrossedCocycle.IsDiscretization`).

The main theorem extends excursion families from a discretization `D` that is a finitely generated
group, if `q` is locally constant. Let `K` be a flat `k`-algebra such that `K ⊗ H` has a left
cointegral with value `1` at the unit, for instance `K = ℚ_ℓ` for a reductive group. Let `A` be a
`k`-algebra that embeds in `K ⊗ A`. Then restriction is a bijection from the condensed excursion
families of `Γ` with values in `A` to all excursion families of `D` with values in `A`. If `A` is a
`K`-algebra, both sets are in bijection with the homomorphisms to `A` from the ring of invariant
functions on the scheme of crossed cocycles of `D`, the ring of functions on the coarse quotient.

For the proof, the excursion family of the universal crossed cocycle of `D` extends to `Γ`. Its
values are functions on the scheme of crossed cocycles. On `D` they are invariant functions, and by
density this holds on `Γ`. After extension of scalars to `K` each excursion family is an image of
this one, and its values on `Γ` are in `A`, again by density.

## Main definitions

* `TauCeti.InvariantWordAlgebra.ExcursionFamily.IsCondensed`: condensed excursion families.
* `TauCeti.CrossedCocycle.IsDiscretization.excursionFamilyRestrictEquiv`: restriction to a
  discretization as a bijection.
* `TauCeti.CrossedCocycle.IsDiscretization.excursionFamilyEquivCocycleInvariants`: the bijection
  between condensed excursion families with values in a `K`-algebra and points of the coarse
  quotient for a discretization.

## Main results

* `TauCeti.InvariantWordAlgebra.ExcursionFamily.isCondensed_ofCocycle`: the excursion family of a
  condensed crossed cocycle is condensed, if `q` is locally constant.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.IsCondensed.eq_of_comap_eq`: a condensed family is
  determined on a dense subgroup, if `Γ` is weakly locally compact.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.IsCondensed.exists_map_eq_of_comap_eq_map`: a
  condensed family has values in a subalgebra if this holds on a dense subgroup and `Γ` is weakly
  locally compact.
* `TauCeti.CrossedCocycle.IsDiscretization.exists_comap_eq_cocycleComparison`: the family of
  invariant functions on the crossed cocycles of a discretization extends to a condensed family.
  This does not need a cointegral.
* `TauCeti.CrossedCocycle.IsDiscretization.exists_excursionFamily_isCondensed_comap_eq`: the
  extension of excursion families from a discretization.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1 and the discussion after Proposition VIII.3.7.
-/

public section

noncomputable section

open CategoryTheory TensorProduct WithConv
open TauCeti.crossedCocycleFunctor

universe u v w x y a b

namespace TauCeti

namespace InvariantWordAlgebra.ExcursionFamily

section Defs

variable {k : Type u} [CommRing k] [TopologicalSpace k] {Q : Type v} [Group Q] {Γ : Type w}
  [MulOne Γ] [TopologicalSpace Γ] {N : CommAlgCat.{a} k ⥤ GrpCat.{b}}
  {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n)} {q : Γ →* Q}

section Semiring

variable {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- An excursion family `Θ` for a topological group `Γ` is *condensed* if all its values
`Θₙ f : Γⁿ → A` are FG-continuous on compact subsets. -/
def IsCondensed (Θ : ExcursionFamily N φ hφ q A) : Prop :=
  ∀ n (f : invariants N φ hφ n), FGContinuousOnCompacts k fun γ ↦ Θ.toAlgHom n f γ

/-- An excursion family is condensed exactly when all its values are FG-continuous on compact
subsets. -/
theorem isCondensed_iff {Θ : ExcursionFamily N φ hφ q A} : Θ.IsCondensed ↔
    ∀ n (f : invariants N φ hφ n), FGContinuousOnCompacts k fun γ ↦ Θ.toAlgHom n f γ := .rfl

/-- For a discrete group, each excursion family is condensed. -/
theorem isCondensed_of_discreteTopology [DiscreteTopology Γ] (Θ : ExcursionFamily N φ hφ q A) :
    Θ.IsCondensed :=
  fun _ _ ↦ .of_isLocallyConstant (.of_discrete _)

/-- A homomorphism of the coefficients preserves condensed families. -/
theorem IsCondensed.map {Θ : ExcursionFamily N φ hφ q A} (hΘ : Θ.IsCondensed) (ψ : A →ₐ[k] B) :
    (Θ.map ψ).IsCondensed :=
  fun n f ↦ by simpa [Function.comp_def] using (hΘ n f).map ψ.toLinearMap

/-- The restriction of a condensed family along a continuous homomorphism is condensed. -/
theorem IsCondensed.comap {Γ' : Type*} [MulOne Γ'] [TopologicalSpace Γ'] {q' : Γ' →* Q}
    {Θ : ExcursionFamily N φ hφ q' A} (hΘ : Θ.IsCondensed) {g : Γ →* Γ'} (hg : q'.comp g = q)
    (hgc : Continuous g) : (Θ.comap g hg).IsCondensed :=
  fun n f ↦ by
    simpa using (hΘ n f).comp (g := fun γ : Fin n → Γ ↦ g ∘ γ) (by fun_prop)

end Semiring

variable [IsTopologicalRing k] [CompactSpace k] [T2Space k] [IsNoetherianRing k]
  {A : Type*} [Semiring A] [Algebra k A] {B : Type*} [Semiring B] [Algebra k B]

/-- Over a noetherian profinite ring, an excursion family is condensed exactly when its image under
an injective homomorphism of the coefficients is condensed. -/
theorem isCondensed_map_iff {ψ : A →ₐ[k] B} (hψ : Function.Injective ψ)
    {Θ : ExcursionFamily N φ hφ q A} : (Θ.map ψ).IsCondensed ↔ Θ.IsCondensed :=
  ⟨fun h n f ↦ (ψ.toLinearMap.fgContinuousOnCompacts_comp_iff_of_injective hψ).1
    (by simpa using h n f), fun h ↦ h.map ψ⟩

variable [WeaklyLocallyCompactSpace Γ] {D : Type*} [MulOne D] {qD : D →* Q} {i : D →* Γ}
  (hi : q.comp i = qD)

/-- **Condensed families are determined on a dense subgroup.** Over a noetherian profinite ring,
two condensed families of a weakly locally compact group agree if their restrictions along a
homomorphism with dense image agree. -/
theorem IsCondensed.eq_of_comap_eq {Θ Θ' : ExcursionFamily N φ hφ q B} (hΘ : Θ.IsCondensed)
    (hΘ' : Θ'.IsCondensed) (hd : DenseRange i) (h : Θ.comap i hi = Θ'.comap i hi) : Θ = Θ' :=
  -- An algebra over a ring is a ring.
  let _ : Ring B := Algebra.semiringToRing k
  ext_apply fun n f ↦ hd.forall_of_forall_comp ((hΘ n f).isClosed_eq (hΘ' n f)) fun δ ↦ by
    simpa using congrArg (fun Ξ ↦ Ξ.toAlgHom n f δ) h

/-- **Descent of the coefficients.** Let `ψ : A → B` be an injective homomorphism of algebras over
a noetherian profinite ring, and let `Γ` be weakly locally compact. If the restriction of a
condensed family of `Γ` with values in `B` to a dense subgroup has values in `A`, then the condensed
family comes from a condensed family with values in `A`. -/
theorem IsCondensed.exists_map_eq_of_comap_eq_map {ψ : A →ₐ[k] B} (hψ : Function.Injective ψ)
    {Θ : ExcursionFamily N φ hφ q B} (hΘ : Θ.IsCondensed) (hd : DenseRange i)
    {Ξ : ExcursionFamily N φ hφ qD A} (h : Θ.comap i hi = Ξ.map ψ) :
    ∃ Θ' : ExcursionFamily N φ hφ q A, Θ'.IsCondensed ∧ Θ'.map ψ = Θ ∧ Θ'.comap i hi = Ξ := by
  -- An algebra over a ring is a ring.
  let _ : Ring B := Algebra.semiringToRing k
  -- The values are in the range of `ψ`, because their classes modulo this range vanish on a dense
  -- subset.
  let π := (LinearMap.range ψ.toLinearMap).mkQ
  have hπ (b : B) : π b = 0 ↔ b ∈ ψ.range := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, AlgHom.mem_range]
    simp only [AlgHom.toLinearMap_apply]
  obtain ⟨Θ', rfl⟩ := exists_map_eq hψ Θ fun n f γ ↦ (hπ _).1 <|
    hd.forall_of_forall_comp (((hΘ n f).map π).isClosed_eq (.const 0)) (fun δ ↦ by
      have hδ := congrArg (fun Ξ ↦ Ξ.toAlgHom n f δ) h
      rw [comap_apply, map_apply] at hδ
      exact (hπ _).2 ⟨_, hδ.symm⟩) γ
  exact ⟨Θ', (isCondensed_map_iff hψ).1 hΘ, rfl, map_injective hψ (by rw [map_comap, h])⟩

end Defs

end InvariantWordAlgebra.ExcursionFamily

open InvariantWordAlgebra

/-- The functor of points of the affine group `Spec H` on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k : Type u} [CommRing k] [TopologicalSpace k] {H : Type a} [CommRing H] [HopfAlgebra k H]
  {Q : Type v} [Group Q] {Γ : Type w} [Monoid Γ] [TopologicalSpace Γ]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q) (g : 𝐏[k, H].obj R),
    𝐏[k, H].map b (φ R x g) = φ T x (𝐏[k, H].map b g)}
  {q : Γ →* Q}

/-- **The excursion family of a condensed crossed cocycle is condensed.** Here `q` is locally
constant. The coordinate algebra `H` can be in another universe than the algebras of values, if it
is small. -/
theorem InvariantWordAlgebra.ExcursionFamily.isCondensed_ofCocycle [IsTopologicalRing k]
    {H : Type y} [CommRing H] [HopfAlgebra k H] [Small.{a} H]
    {φ : ∀ R, Q →* MulAut ((𝐏[k, H] : CommAlgCat.{a} k ⥤ _).obj R)}
    {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (b : R ⟶ T) (x : Q) (g : 𝐏[k, H].obj R),
      𝐏[k, H].map b (φ R x g) = φ T x (𝐏[k, H].map b g)}
    (hq : IsLocallyConstant q)
    {S : CommAlgCat.{a} k} {c : CrossedCocycle ((φ S).comp q)}
    (hc : IsCondensedFamily (R := k) (H := H) (A := S) c) :
    (ofCocycle (hφ := hφ) c).IsCondensed := fun n f ↦ by
  have : Small.{a} k := small_of_injective ((equivShrink.{a} H).injective.comp
    (Bialgebra.algebraMap_injective (R := k) H))
  have : Small.{a} (⨂[k] _ : Fin n, H) := by
    rw [← small_univ_iff, ← Submodule.top_coe (R := k), ← PiTensorProduct.span_tprod_eq_top]
    exact Submodule.small_span _
  -- The values of `c` at `γ` are the image of the generic tuple under a morphism `p γ`.
  choose p hp using fun γ : Fin n → Γ ↦ exists_map_genericTuple_eq (φ := φ) (hφ := hφ)
    (x := c.toSemidirectHom ∘ γ) (s := q ∘ γ) fun i ↦ c.right_toSemidirectHom (γ i)
  let e := Shrink.algEquiv.{a} k (⨂[k] _ : Fin n, H)
  let y (γ : Fin n → Γ) := (p γ).hom.comp e.symm.toAlgHom
  have hy (γ : Fin n → Γ) (i : Fin n) (h : H) :
      y γ (PiTensorProduct.singleAlgHom (A := fun _ ↦ H) i h) = (c (γ i)).ofConv h := by
    have h' := (HopfAlgebra.pointsFunctor_map_eq_mapValue (p γ) _).symm.trans <|
      (points_map_left _ φ hφ (p γ) _).symm.trans <|
        (congrArg SemidirectProduct.left (congrFun (hp γ) i)).trans (c.left_toSemidirectHom (γ i))
    rw [genericTuple_left] at h'
    simpa only [y, e, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      HopfAlgebra.univTuple_ofConv] using congr(($h').ofConv h)
  have hyc : IsCondensedFamily (R := k) fun γ ↦ toConv (y γ) := by
    refine (isCondensedFamily_iff_of_adjoin_eq_top
      (s := ⋃ i, Set.range (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ H) i))
      (PiTensorProduct.eq_top_of_forall_range_singleAlgHom_le fun i ↦ ?_)).2 fun t ht ↦ ?_
    · rintro _ ⟨h, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_iUnion_of_mem i ⟨h, rfl⟩)
    · obtain ⟨i, h, rfl⟩ := Set.mem_iUnion.1 ht
      simpa only [ofConv_toConv, hy] using
        (isCondensedFamily_iff.1 hc h).comp (continuous_apply (A := fun _ ↦ Γ) i)
  have hf (γ : Fin n → Γ) : (ofCocycle (hφ := hφ) c).toAlgHom n f γ =
      y γ (e (f.val _ (genericTuple φ hφ (q ∘ γ)))) := by
    rw [ofCocycle_apply, ← hp γ, ← (mem_invariants.1 f.property).1]
    simp only [y, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  simpa only [hf] using hq.comp_left.fgContinuousOnCompacts_apply
    (F := fun s γ ↦ y γ (e (f.val _ (genericTuple φ hφ s)))) fun s ↦
      isCondensedFamily_iff.1 hyc _

namespace CrossedCocycle.IsDiscretization

variable [IsTopologicalRing k] [CompactSpace k] [T2Space k] [IsNoetherianRing k]
  [WeaklyLocallyCompactSpace Γ] {D : Type x} [Group D] {i : D →* Γ}

/-- **Extension of the family of invariant functions.** Let `D` be a discretization of a weakly
locally compact `Γ` that is small relative to the universe of `H`, for instance a countable group.
Let `q` be locally constant, and let `k` be noetherian and profinite. The comparison from the
invariant word algebra of `D` to the invariant functions on the crossed cocycles of `D`, as an
excursion family for `D`, extends to a condensed excursion family for `Γ`. There is no condition on
the affine group and no torsion condition, so the image of this family under each homomorphism of
the coefficients is an extension too. -/
theorem exists_comap_eq_cocycleComparison [Small.{a} D] (h : IsDiscretization φ q i)
    (hq : IsLocallyConstant q) :
    ∃ Θ : ExcursionFamily 𝐏[k, H] φ hφ q (cocycleInvariants 𝐏[k, H] φ hφ (q.comp i)),
      Θ.IsCondensed ∧ Θ.comap i rfl =
        ExcursionFamily.homEquiv (cocycleComparison 𝐏[k, H] φ hφ (q.comp i)) := by
  obtain ⟨B, ⟨e⟩⟩ := CommHopfAlgCat.isCorepresentable_crossedCocycleFunctor_pointsFunctor (H := H)
    (fun R ↦ (φ R).comp (q.comp i)) fun _ _ b d g ↦ hφ b (q (i d)) g
  -- By definition, the value of the functor at `B` is this type of crossed cocycles.
  let c : CrossedCocycle ((φ B).comp (q.comp i)) := e.homEquiv (𝟙 B)
  obtain ⟨c', hc', hcc'⟩ := h.exists_isCondensedFamily B c
  let j := evalUniversal 𝐏[k, H] φ hφ (q.comp i) e
  -- The family of `c` is the image of the comparison under the evaluation at `c`.
  have hc : (ExcursionFamily.ofCocycle (hφ := hφ) c').comap i rfl =
      (ExcursionFamily.homEquiv (cocycleComparison 𝐏[k, H] φ hφ (q.comp i))).map j := by
    rw [ExcursionFamily.comap_ofCocycle, ← ExcursionFamily.homEquiv_comp,
      ← Equiv.symm_apply_eq, ExcursionFamily.homEquiv_symm_ofCocycle,
      CrossedCocycle.ext (c' := c) fun d ↦ (c'.comapOfEq_apply i _ d).trans (hcc' d)]
    exact AlgHom.ext fun z ↦ (evalCocycle_apply c z).trans (evalUniversal_apply ..).symm
  obtain ⟨Θ, hΘ, -, hΘ'⟩ := (ExcursionFamily.isCondensed_ofCocycle (hφ := hφ) hq
    hc').exists_map_eq_of_comap_eq_map rfl (evalUniversal_injective ..) h.denseRange hc
  exact ⟨Θ, hΘ, hΘ'⟩

variable [Group.FG D] {K : Type y} [CommRing K] [Algebra k K] [Module.Flat k K]
  {l : Module.Dual K (K ⊗[k] H)}

/-- **Extension of excursion families.** Let `D` be a finitely generated group that is a
discretization of a weakly locally compact `Γ`, and let `q` be locally constant. Let `k` be
noetherian and profinite. Let `K` be a flat `k`-algebra such that `K ⊗ H` has a left cointegral with
value `1` at the unit. If `A` embeds in `K ⊗ A`, then each excursion family of `D` with values in
`A` is the restriction of a condensed excursion family of `Γ`. -/
theorem exists_excursionFamily_isCondensed_comap_eq (h : IsDiscretization φ q i)
    (hq : IsLocallyConstant q) (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {A : Type*} [Semiring A]
    [Algebra k A]
    (hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A))
    (Ξ : ExcursionFamily 𝐏[k, H] φ hφ (q.comp i) A) :
    ∃ Θ : ExcursionFamily 𝐏[k, H] φ hφ q A, Θ.IsCondensed ∧ Θ.comap i rfl = Ξ := by
  have : Countable D := IsMulFG.countable D
  obtain ⟨Θ₁, hΘ₁, hΘ₁'⟩ := h.exists_comap_eq_cocycleComparison (hφ := hφ) hq
  obtain ⟨χ, hχ⟩ := (comp_cocycleComparison_bijective φ hφ (q.comp i) hl hl1 (K ⊗[k] A)).2
    (Algebra.TensorProduct.includeRight.comp (ExcursionFamily.homEquiv.symm Ξ))
  obtain ⟨Θ, hΘ, -, hΘ'⟩ := (hΘ₁.map χ).exists_map_eq_of_comap_eq_map rfl hA h.denseRange
    (Ξ := Ξ) (by
      rw [← ExcursionFamily.map_comap, hΘ₁', ← ExcursionFamily.homEquiv_comp]
      simpa using congrArg ExcursionFamily.homEquiv hχ)
  exact ⟨Θ, hΘ, hΘ'⟩

/-- **Restriction to a discretization**, as a bijection from the condensed excursion families of
`Γ` to the excursion families of `D`. The hypotheses are those of
`TauCeti.CrossedCocycle.IsDiscretization.exists_excursionFamily_isCondensed_comap_eq`. -/
def excursionFamilyRestrictEquiv (h : IsDiscretization φ q i) (hq : IsLocallyConstant q)
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {A : Type*} [Semiring A] [Algebra k A]
    (hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)) :
    {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed} ≃
      ExcursionFamily 𝐏[k, H] φ hφ (q.comp i) A :=
  .ofBijective (fun Θ ↦ Θ.val.comap i rfl)
    ⟨fun Θ Θ' e ↦ Subtype.ext (Θ.property.eq_of_comap_eq rfl Θ'.property h.denseRange e),
      fun Ξ ↦
        have ⟨Θ, hΘ, e⟩ := h.exists_excursionFamily_isCondensed_comap_eq hq hl hl1 hA Ξ
        ⟨⟨Θ, hΘ⟩, e⟩⟩

@[simp]
theorem excursionFamilyRestrictEquiv_apply (h : IsDiscretization φ q i) (hq : IsLocallyConstant q)
    (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {A : Type*} [Semiring A] [Algebra k A]
    (hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A))
    (Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q A // Θ.IsCondensed}) :
    h.excursionFamilyRestrictEquiv hq hl hl1 hA Θ = Θ.val.comap i rfl :=
  (rfl)

/-- The extension of an excursion family of the discretization restricts to this family. -/
@[simp]
theorem comap_excursionFamilyRestrictEquiv_symm (h : IsDiscretization φ q i)
    (hq : IsLocallyConstant q) (hl : IsLeftCointegral l) (hl1 : l 1 = 1) {A : Type*} [Semiring A]
    [Algebra k A]
    (hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A))
    (Ξ : ExcursionFamily 𝐏[k, H] φ hφ (q.comp i) A) :
    ((h.excursionFamilyRestrictEquiv hq hl hl1 hA).symm Ξ).val.comap i rfl = Ξ :=
  (h.excursionFamilyRestrictEquiv hq hl hl1 hA).apply_symm_apply Ξ

section CocycleInvariants

variable (h : IsDiscretization φ q i) (hq : IsLocallyConstant q) (hl : IsLeftCointegral l)
  (hl1 : l 1 = 1)

section Semiring

variable {B : Type*} [Semiring B] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

/-- **Condensed excursion families are points of the coarse quotient.** Let `D` be a finitely
generated group that is a discretization of a weakly locally compact `Γ`, and let `q` be locally
constant. Let `k` be noetherian and profinite. Let `K` be a flat `k`-algebra such that `K ⊗ H` has a
left cointegral with value `1` at the unit, and let `B` be a `K`-algebra, not necessarily
commutative. The condensed excursion families of `Γ` with values in `B` correspond to the
homomorphisms to `B` from the ring of invariant functions on the crossed cocycles of `D`. -/
def excursionFamilyEquivCocycleInvariants :
    {Θ : ExcursionFamily 𝐏[k, H] φ hφ q B // Θ.IsCondensed} ≃
      (cocycleInvariants 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] B) :=
  -- `K ⊗ B → B`, `c ⊗ b ↦ c • b` is a retraction of `B → K ⊗ B`.
  have hB : Function.LeftInverse (AlgHom.liftEquiv k K B B (.id k B))
      (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B) := fun b ↦ by simp
  (h.excursionFamilyRestrictEquiv hq hl hl1 hB.injective).trans <|
    ExcursionFamily.homEquiv.symm.trans
      (Equiv.ofBijective _ (comp_cocycleComparison_bijective φ hφ (q.comp i) hl hl1 B)).symm

/-- The point of the coarse quotient of a condensed excursion family `Θ` is determined by the
restriction of `Θ` to `D`, as a homomorphism from the invariant word algebra of `D`. -/
@[simp]
theorem excursionFamilyEquivCocycleInvariants_apply_cocycleComparison
    (Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q B // Θ.IsCondensed})
    (x : InvariantWordAlgebra 𝐏[k, H] φ hφ (q.comp i)) :
    h.excursionFamilyEquivCocycleInvariants hq hl hl1 Θ (cocycleComparison _ φ hφ (q.comp i) x) =
      ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) x := by
  rw [excursionFamilyEquivCocycleInvariants, Equiv.trans_apply, Equiv.trans_apply,
    excursionFamilyRestrictEquiv_apply]
  exact DFunLike.congr_fun (Equiv.ofBijective_apply_symm_apply _
    (comp_cocycleComparison_bijective φ hφ (q.comp i) hl hl1 B) _) x

/-- The condensed excursion family of a point `χ` of the coarse quotient restricts to the excursion
family of `D` that `χ` defines through the comparison. -/
@[simp]
theorem comap_excursionFamilyEquivCocycleInvariants_symm
    (χ : cocycleInvariants 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] B) :
    ((h.excursionFamilyEquivCocycleInvariants hq hl hl1).symm χ).val.comap i rfl =
      ExcursionFamily.homEquiv (χ.comp (cocycleComparison _ φ hφ (q.comp i))) := by
  obtain ⟨Θ, rfl⟩ := (h.excursionFamilyEquivCocycleInvariants hq hl hl1).surjective χ
  rw [Equiv.symm_apply_apply, ← Equiv.symm_apply_eq]
  exact AlgHom.ext fun x ↦
    (h.excursionFamilyEquivCocycleInvariants_apply_cocycleComparison hq hl hl1 Θ x).symm

end Semiring

/-- If `Θ` is the excursion family of a crossed cocycle `c` of `Γ`, then the point of the coarse
quotient is the evaluation of invariant functions at the restriction of `c` to `D`. -/
theorem excursionFamilyEquivCocycleInvariants_apply_of_eq_ofCocycle {B : Type a} [CommRing B]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {Θ : {Θ : ExcursionFamily 𝐏[k, H] φ hφ q B // Θ.IsCondensed}}
    {c : CrossedCocycle ((φ (.of k B)).comp q)} (hc : Θ.val = ExcursionFamily.ofCocycle c)
    (F : cocycleInvariants 𝐏[k, H] φ hφ (q.comp i)) :
    h.excursionFamilyEquivCocycleInvariants hq hl hl1 Θ F =
      F.val (.of k B) (c.comapOfEq i rfl) := by
  -- The evaluation at the restriction of `c` to `D`.
  let ev : cocycleInvariants 𝐏[k, H] φ hφ (q.comp i) →ₐ[k] B :=
    ((Pi.evalAlgHom k (fun _ : CrossedCocycle ((φ (.of k B)).comp (q.comp i)) ↦ B)
      (c.comapOfEq i rfl)).comp (Pi.evalAlgHom k _ (CommAlgCat.of k B))).comp
        (cocycleInvariants 𝐏[k, H] φ hφ (q.comp i)).val
  -- By definition, `ev` is this evaluation.
  have hev (F) : ev F = F.val (.of k B) (c.comapOfEq i rfl) := rfl
  suffices h.excursionFamilyEquivCocycleInvariants hq hl hl1 Θ = ev by rw [this, hev]
  refine (comp_cocycleComparison_bijective φ hφ (q.comp i) hl hl1 B).injective
    (AlgHom.ext fun x ↦ ?_)
  have hΘ : ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) =
      evalCocycle (c.comapOfEq i rfl) := by
    rw [hc, ExcursionFamily.comap_ofCocycle]
    exact ExcursionFamily.homEquiv_symm_ofCocycle (R := .of k B) (c.comapOfEq i rfl)
  exact (h.excursionFamilyEquivCocycleInvariants_apply_cocycleComparison hq hl hl1 _ x).trans <|
    (DFunLike.congr_fun hΘ x).trans <| (evalCocycle_apply _ x).trans (hev _).symm

end CocycleInvariants

end CrossedCocycle.IsDiscretization

end TauCeti
