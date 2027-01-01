/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.ModuliSpace.Count.Support

/-!
# Counting rigid solutions of the associativity family in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold of dimension `2n`. Fix a neck length `L > 4`, and for
`τ ∈ ℝ` let `S_τ` be the sphere with three moving input ends of the member `(L, τ)` of the
associativity family, with Floer data `K_τ` and `J_τ`. Let `x i`, `i = 0, 1, 2`, be contractible
one-periodic orbits at the inputs and `y` at the output, with cap classes `κ i` and `κ'`. If
`τ` varies in a set `Q` of dimension `d`, the space of pairs `(τ, u)` of a parameter `τ ∈ Q` and a
Floer solution `u` on `S_τ` with these orbits has expected dimension `d` more than the index of `u`
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityIndex`), so a pair is rigid if this
index is `-d`. This file sorts the rigid pairs by the class `A` of `u` in the period group
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.associativityClass`), and counts them class by class.
There are two cases of interest:

* `d = 0` and `Q = {τ}`: the solutions of index `0` on the single sphere `S_τ`. Their counts are the
  coefficients of an operation with three inputs;
* `d = 1` and `Q = [τ₀, τ₁]`: the pairs in which `u` has index `-1`. Their counts are the candidate
  coefficients of a homotopy between the operations of `S_{τ₀}` and `S_{τ₁}`. For `Q = [-1, 2]` and
  data which for `τ ≤ -1` and `τ ≥ 2` are the plumbed data of `(x₁ x₂) x₃` and `x₁ (x₂ x₃)`, these
  are the two operations counted on the plumbed spheres of neck length `L`.

The number `d` is a label: no relation with `Q` is assumed. Neither the chain homotopy equation nor
the comparison of these operations with the composed products, which needs the limit of long necks
`L → ∞`, is proved here.

* If the class `A` contains a rigid pair, then
  `μ(y, κ') = 2 c₁(A) + ∑ i, μ(x i, κ i) - 2n + d` for the gradings `μ`.
* Recapping the orbits shifts the class: the count in the class `A` for the caps `B i + κ i` and
  `B' + κ'` is the count in the class `A + ∑ i, B i - B'` for the original caps.
* For smooth tame data, cylindrical on the ends for `τ` in a compact set `P ⊇ Q`, with nondegenerate
  orbits, only finitely many classes of area less than a given `Λ` have a nonzero count, also if the
  areas of the spherical classes are dense in `ℝ`.

The count is `Set.ncard`, which is `0` for an infinite set, so it is the number of rigid pairs only
when there are finitely many. That there are finitely many for regular data is not proved here.
The data `K_τ` and `J_τ` here are arbitrary. The glued data of the associativity family, such as
`TauCeti.Floer.associativityPerturbation`, are constant for `τ ≤ -1` and for `τ ≥ 2`, so for them
the parameters to count over for `d = 1` are those in a compact interval, not all of `ℝ`: over a
half-line of constant data a single solution would count infinitely often.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `rigidAssociativitySpace`: the rigid pairs `(τ, u)` of class `A` with `τ ∈ Q`.
* `associativityCount`: their number.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianGrading_eq_of_nonempty_rigidAssociativitySpace`: the grading of the output.
* `rigidAssociativitySpace_singleton` and `associativityCount_singleton`: over a single parameter
  `τ` the rigid pairs are the solutions on the sphere `S_τ`, for the data `K_τ` and `J_τ`.
* `rigidAssociativitySpace_vadd` and `associativityCount_vadd`: the recapping laws.
* `finite_setOf_associativityCount_ne_zero_and_area_lt`: finitely many classes with a nonzero count
  below every area level.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  counts of solutions by their classes.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Basic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ℝ} {H : Fin 3 → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
  (hL : 4 < L) (hσ : σ.IsSymplectic)
  (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
  (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
  (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
  (d : ℕ) (Q : Set ℝ) (K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ)
  (J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}
  (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (A : SphericalPeriodGroup a ch)

/-- The **space of rigid pairs of class `A` of the associativity family** over a set `Q` of
parameters of dimension `d`: the pairs `(τ, u)` of a parameter `τ ∈ Q` and a map `u : S_τ → M` on
the sphere of the member `(L, τ)` which is a Floer solution for `K_τ` and `J_τ` with contractible
orbits `x i` at the inputs and `y` at the output, of index `-d`, and of class `A` relative to the
cap classes `κ i` and `κ'` of the orbits. For `d = 0` and `Q = {τ}` these are the solutions of index
`0` on the sphere `S_τ`. For `d = 1` and an interval `Q` they are the isolated pairs of a
one-parameter family, for regular data. -/
def rigidAssociativitySpace :
    Set (Σ τ : ℝ,
      C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M)) :=
  {f | f.1 ∈ Q ∧ ∃ (u : ℝ × ℝ → M)
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) f.1)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) f.1) (K f.1) (J f.1)
      (fun i ↦ (x i).val) y.val u),
    hu.associativityIndex hL hσ hc hHs hHouts κ κ' = -d ∧ hu.associativityClass hL κ κ' = A ∧
      ∀ z, f.2 z = u z}

/-- The **number of rigid pairs of class `A` of the associativity family** over a set `Q` of
parameters of dimension `d`, with contractible orbits `x i` and `y`, relative to the cap classes
`κ i` and `κ'` of the orbits. It is `0` if there are infinitely many. -/
noncomputable def associativityCount : ℕ :=
  (rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A).ncard

/-- The defining equation of `TauCeti.SmoothTwoForm.associativityCount`. -/
theorem associativityCount_def : associativityCount hL hσ hc hHs hHouts d Q K J κ κ' A =
    (rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A).ncard :=
  (rfl)

/-- **The rigid pairs over a single parameter.** The rigid pairs of class `A` over `{τ}` are the
pairs of `τ` and a map `S_τ → M` which is the restriction of a Floer solution for `K_τ` and `J_τ` of
index `-d` and class `A`. For `d = 0` these are the solutions of index `0` on the sphere `S_τ`. -/
theorem rigidAssociativitySpace_singleton (τ : ℝ) :
    rigidAssociativitySpace hL hσ hc hHs hHouts d {τ} K J κ κ' A =
      Sigma.mk τ '' {f :
          C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M) |
        ∃ (u : ℝ × ℝ → M)
          (hu : IsFloerPuncturedSphere σ
            (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
            (fun i ↦ (x i).val) y.val u),
          hu.associativityIndex hL hσ hc hHs hHouts κ κ' = -d ∧
            hu.associativityClass hL κ κ' = A ∧ ∀ z, f z = u z} := by
  ext ⟨τ', f⟩
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨f, h, rfl⟩
  · rintro ⟨g, h, hg⟩
    cases hg
    exact ⟨rfl, h⟩

/-- **The count over a single parameter.** The number of rigid pairs of class `A` over `{τ}` is the
number of maps `S_τ → M` which are restrictions of Floer solutions for `K_τ` and `J_τ` of index `-d`
and class `A`, read as `0` if there are infinitely many. In particular it depends only on the data
on the sphere `S_τ`. -/
theorem associativityCount_singleton (τ : ℝ) :
    associativityCount hL hσ hc hHs hHouts d {τ} K J κ κ' A =
      {f : C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M) |
        ∃ (u : ℝ × ℝ → M)
          (hu : IsFloerPuncturedSphere σ
            (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ) (K τ) (J τ)
            (fun i ↦ (x i).val) y.val u),
          hu.associativityIndex hL hσ hc hHs hHouts κ κ' = -d ∧
            hu.associativityClass hL κ κ' = A ∧ ∀ z, f z = u z}.ncard := by
  rw [associativityCount_def, rigidAssociativitySpace_singleton,
    ncard_image_of_injective _ sigma_mk_injective]

variable {hL hσ hc hHs hHouts d Q K J κ κ' A}

@[simp]
theorem mem_rigidAssociativitySpace
    {f : Σ τ : ℝ,
      C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M)} :
    f ∈ rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A ↔ f.1 ∈ Q ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) f.1)
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) f.1) (K f.1) (J f.1)
        (fun i ↦ (x i).val) y.val u),
      hu.associativityIndex hL hσ hc hHs hHouts κ κ' = -d ∧
        hu.associativityClass hL κ κ' = A ∧ ∀ z, f.2 z = u z :=
  Iff.rfl

/-- The pair of a parameter `τ` and the restriction to `S_τ` of a Floer solution `u` lies in the
rigid space of class `A` exactly when `τ ∈ Q` and `u` has index `-d` and class `A`. -/
theorem mem_rigidAssociativitySpace_iff_of_forall_apply_eq
    {f : Σ τ : ℝ,
      C(movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), M)}
    {u : ℝ × ℝ → M} (h : ∀ z, f.2 z = u z)
    (hu : IsFloerPuncturedSphere σ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) f.1)
      (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) f.1) (K f.1) (J f.1)
      (fun i ↦ (x i).val) y.val u) :
    f ∈ rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A ↔
      f.1 ∈ Q ∧ hu.associativityIndex hL hσ hc hHs hHouts κ κ' = -d ∧
        hu.associativityClass hL κ κ' = A := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, hv, hv₁, hvA, hfv⟩ ↦ ?_, fun ⟨h₁, hA⟩ ↦
    ⟨u, hu, h₁, hA, h⟩⟩
  have huv : EqOn u v (movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) f.1)) :=
    fun z hz ↦ (h ⟨z, hz⟩).symm.trans (hfv ⟨z, hz⟩)
  exact ⟨(hu.associativityIndex_congr hL hσ hc hHs hHouts hv huv κ κ').trans hv₁,
    (hu.associativityClass_congr hL hv huv κ κ').trans hvA⟩

variable (hL hσ hc hHs hHouts d Q K J κ κ') in
/-- The spaces of rigid pairs of different classes are disjoint. -/
theorem pairwise_disjoint_rigidAssociativitySpace :
    Pairwise (Disjoint on rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ') := by
  refine fun A A' hA ↦ disjoint_left.2 fun f ⟨_, u, hu, _, huA, hf⟩ hf' ↦ hA ?_
  exact huA.symm.trans
    ((mem_rigidAssociativitySpace_iff_of_forall_apply_eq hf hu).1 hf').2.2

/-- **The grading of the output of a rigid pair.** If the class `A` contains a rigid pair of the
associativity family, then `μ(y, κ') = 2 c₁(A) + ∑ i, μ(x i, κ i) - 2n + d`, where `2n` is the
dimension of the manifold. -/
theorem hamiltonianGrading_eq_of_nonempty_rigidAssociativitySpace
    (h : (rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A).Nonempty) :
    CappedOrbit.hamiltonianGrading hσ hc hHouts ⟨y, κ'⟩ =
      2 * PeriodGroup.chern _ _ A +
        ∑ i, CappedOrbit.hamiltonianGrading hσ hc (hHs i) ⟨x i, κ i⟩ -
        Module.finrank ℝ E + d := by
  obtain ⟨_, -, u, hu, h₁, rfl, -⟩ := h
  rw [hu.associativityIndex_def] at h₁
  linarith

/-- A class with a nonzero count contains a rigid pair. -/
theorem nonempty_rigidAssociativitySpace_of_associativityCount_ne_zero
    (h : associativityCount hL hσ hc hHs hHouts d Q K J κ κ' A ≠ 0) :
    (rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' A).Nonempty :=
  nonempty_of_ncard_ne_zero h

section Recapping

variable [PathConnectedSpace M]

variable (hL hσ hc hHs hHouts d Q K J κ κ' A)

/-- **The recapping law of the rigid spaces.** The rigid pairs of class `A` relative to the cap
classes `B i + κ i` and `B' + κ'` are those of class `A + ∑ i, B i - B'` relative to the `κ i` and
`κ'`. -/
@[simp]
theorem rigidAssociativitySpace_vadd (B : Fin 3 → SphericalPeriodGroup a ch)
    (B' : SphericalPeriodGroup a ch) :
    rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J (fun i ↦ B i +ᵥ κ i) (B' +ᵥ κ') A =
      rigidAssociativitySpace hL hσ hc hHs hHouts d Q K J κ κ' (A + ∑ i, B i - B') := by
  ext f
  simp only [mem_rigidAssociativitySpace]
  refine and_congr_right' <| exists₂_congr fun u hu ↦ ?_
  rw [hu.associativityIndex_eq_associativityIndex hL hσ hc hHs hHouts _ κ _ κ',
    hu.associativityClass_vadd]
  exact and_congr_right' <| and_congr_left' ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **The recapping law of the counts.** The count in the class `A` relative to the cap classes
`B i + κ i` and `B' + κ'` is the count in the class `A + ∑ i, B i - B'` relative to the `κ i` and
`κ'`. -/
@[simp]
theorem associativityCount_vadd (B : Fin 3 → SphericalPeriodGroup a ch)
    (B' : SphericalPeriodGroup a ch) :
    associativityCount hL hσ hc hHs hHouts d Q K J (fun i ↦ B i +ᵥ κ i) (B' +ᵥ κ') A =
      associativityCount hL hσ hc hHs hHouts d Q K J κ κ' (A + ∑ i, B i - B') := by
  rw [associativityCount_def, associativityCount_def, rigidAssociativitySpace_vadd]

end Recapping

end Basic

section Finite

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L T₀ : ℝ} {d : ℕ} {P Q : Set ℝ} {K : ℝ → ℂ → M → ℂ →L[ℝ] ℝ} {H : Fin 3 → ℝ → M → ℝ}
  {Hout : ℝ → M → ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : ∀ i, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1}

/-- **Finitely many classes below every area level have a nonzero count.** Let `σ` be a symplectic
form on a closed manifold `M`, and `a` its integral on spherical classes. Let `K_τ` and `J_τ` be
Floer data on the spheres of the members `(L, τ)`, smooth jointly in `τ`, which for `τ` in a compact
set `P` are, beyond the height `T₀`, `H_i(t) dt` and `Jin i t` on the input end `i` and `Hout(t) dt`
and `Jout t` on the output end, with `J_τ` tamed by `σ` and nondegenerate one-periodic orbits of the
`H_i` and of `Hout`. Then for all contractible orbits `x i` and `y` with cap classes `κ i` and `κ'`
and every `Λ` only finitely many classes `A` of area less than `Λ` have a nonzero count over a given
subset `Q` of `P`.
Only finitely many of these classes contain a solution at all, by
`TauCeti.SmoothTwoForm.finite_setOf_associativityClass_eq_and_area_lt`. -/
theorem finite_setOf_associativityCount_ne_zero_and_area_lt (hL : 4 < L) (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hc : ∀ p b, ch (hurewiczIntHom M p 1 b) = hσ.isNondegenerate.firstChernHom p b)
    (hP : IsCompact P) (hQ : Q ⊆ P)
    (hK : ∀ τ, ∀ z ∈ movingEndsDomain (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ),
      ∀ (x : M) (v : ℂ), ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (ℝ × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((τ, z), x))
    (hKin : ∀ τ ∈ P, ∀ i z x v, T₀ ≤ z.re →
      K τ (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z) x
        (associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i *
          (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ τ ∈ P, ∀ z x v, z.re ≤ -T₀ →
      K τ (inf.cylindricalEndLift z) x (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H i)))
    (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry Hout))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α (uncurry J))
      ({q : ℝ × (ℝ × ℝ) | q.2 ∈ movingEndsDomain
        (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) q.1)} ×ˢ (extChartAt I α).target))
    (hJt : ∀ τ ∈ P, ∀ z ∈ movingEndsDomain
      (associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ), ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J τ z x))
    (hJin : ∀ τ ∈ P, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * Real.pi * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * Real.pi * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) x = Jin i t x)
    (hJout : ∀ τ ∈ P, ∀ s t x, T₀ ≤ s → J τ (endChart inf (-s, t)) x = Jout t x)
    (hnd : ∀ i, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H i t)) 0 1) (p 0))
    (hndout : ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (Hout t)) 0 1) (p 0))
    (κ : ∀ i, OrbitCapClass a ch (x i)) (κ' : OrbitCapClass a ch y) (Λ : ℝ) :
    {A | associativityCount hL hσ hc hHs hHouts d Q K J κ κ' A ≠ 0 ∧
      PeriodGroup.area _ _ A < Λ}.Finite := by
  refine (finite_setOf_associativityClass_eq_and_area_lt hL hP hK hKin hKout hH hHs hHout hHouts hJ
    hJin hJout hnd hndout hσ hJt ha κ κ' Λ).subset fun A ⟨hA, hΛ⟩ ↦ ⟨?_, hΛ⟩
  obtain ⟨f, hf, u, hu, -, huA, -⟩ :=
    nonempty_rigidAssociativitySpace_of_associativityCount_ne_zero hA
  exact ⟨f.1, hQ hf, u, hu, huA⟩

end Finite

end TauCeti.SmoothTwoForm
