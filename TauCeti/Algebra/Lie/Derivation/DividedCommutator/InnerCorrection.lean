/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.CompletedDifferential
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection

/-!
# Inner corrections for continuous differentials of the center

Let `π : A → B` be a deformation of topological algebras with parameter `h`, let
`c : F → Z(B)` be a chart of the center, for the coordinate algebra `F` of the `ι`-tuples of Laurent
series, and let `x (i,j)` be lifts of `c q_(i,j)` to `A` which tend to zero as `j → -∞`, uniformly
in `i`. A continuous differential `ξ = ∑ f_(i,j) dq_(i,j)` of `F` gives the derivation
`D_ξ = ∑ c (f_(i,j)) * δ_(x (i,j))` of `B`, where `δ_x (π a) = π ((x * a - a * x) / h)`
(`AlgHom.completedDifferentialToDerivation`).

Let `α` be a continuous endomorphism of `A` with `π (α (x (i,j))) = π (x (i,j))`. This file studies
the convergent sum

`b (α, ξ) = ∑ c (f_(i,j)) * π ((α (x (i,j)) - x (i,j)) / h)`

of the divided changes of the lifts (`AlgHom.completedDividedDifference`). It has two properties.

* **Conjugation.** If a monoid `H` acts on `A` and `B` by automorphisms compatible with `π` which
  fix `h` and the elements `c f`, then
  `g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b (g, ξ))` and `b (g g', ξ) = b (g, ξ) + g (b (g', ξ))`
  (`AlgHom.isInnerCorrection_completedDifferentialToDerivation`).
* **Exact differentials.** For `z` in `F` let `s z` be the ordered substitution of the lifts
  `x (i,j)` in `z`, which is a lift of `c z`. Then `b (α, dz) = π ((α (s z) - s z) / h)`
  (`AlgHom.completedDividedDifference_d`). The same lift computes the derivation,
  `D_(dz) = δ_(s z)` (`AlgHom.completedDifferentialToDerivation_d`).

For another lift `w = s z + h * e` of `c z` one has `δ_w = D_(dz) + ad (π e)`, and if `α` fixes `h`
the divided change of `w` is `b (α, dz) + π (α e) - π e`, by
`AlgHom.dividedDifference_eq_add_of_eq_add_mul`. The effect of a change of the lifts `x (i,j)` is
similar (`AlgHom.completedDividedDifference_eq_add`).

## Main definitions

* `AlgHom.completedDividedDifference`: the map `ξ ↦ b (α, ξ)`.

## Main results

* `AlgHom.completedDividedDifference_eq_add`: the change of the lifts.
* `AlgHom.completedDividedDifference_d`: the value at an exact differential.
* `AlgHom.isInnerCorrection_completedDifferentialToDerivation`: the elements `b (g, ξ)` are an inner
  correction of `D_ξ`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations of the completed enveloping algebra at the critical level.
-/

public section

namespace AlgHom

open Filter TauCeti TauCeti.LaurentCoordinateAlgebra Topology
open TauCeti.LaurentCoordinateAlgebra.CompletedDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

section Construction

variable {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [TopologicalSpace A]
  [ContinuousSub A] [Ring B] [Algebra k B] [UniformSpace B] [IsUniformAddGroup B]
  [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  (π : A →ₐ[k] B) (h : A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hπ : Continuous π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
  {α : A →ₐ[k] A} (hα : Continuous α)
  {x : ι × ℤ → equalizer (π.comp α) π} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))

/-- **The divided difference on continuous differentials.** Let `π : A → B` be a deformation with
parameter `h`, let `c` be a chart of the center of `B`, and let `α` be a continuous endomorphism
of `A`. For elements `x (i,j)` of `A` with `π (α (x (i,j))) = π (x (i,j))` which tend to zero as
`j → -∞`, uniformly in `i`, this map sends `∑ f_(i,j) dq_(i,j)` to the convergent sum
`∑ c (f_(i,j)) * π ((α (x (i,j)) - x (i,j)) / h)`. The elements `x (i,j)` are meant to be lifts of
`c q_(i,j)`. -/
noncomputable def completedDividedDifference :
    CompletedDifferential ι k →ₛₗ[((Subalgebra.center k B).val.comp c :
      LaurentCoordinateAlgebra ι k →+* B)] B :=
  centerLift c hc _ (((continuous_dividedDifference π h hregular hkernel hind hπ hα).tendsto' 0 0
    (map_zero _)).comp hx)

local notation "b" => completedDividedDifference π h hregular hkernel hπ hind c hc

/-- The divided difference at `∑ f_(i,j) dq_(i,j)` is the sum of the series
`∑ c (f_(i,j)) * π ((α (x (i,j)) - x (i,j)) / h)`. -/
theorem hasSum_completedDividedDifference (ξ : CompletedDifferential ι k) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) * dividedDifference π h hregular hkernel α (x p))
      (b hα hx ξ) :=
  hasSum_centerLift c hc _ ξ

/-- The divided difference depends continuously on the differential. -/
theorem continuous_completedDividedDifference : Continuous (b hα hx) :=
  continuous_centerLift c hc _

/-- The divided difference at `dq_(i,j)` is that of `x (i,j)`. -/
@[simp]
theorem completedDividedDifference_d_coord (i : ι) (j : ℤ) :
    b hα hx (d ι k (coord i j)) = dividedDifference π h hregular hkernel α (x (i, j)) :=
  centerLift_d_coord c hc _ i j

/-- **Change of the lifts.** Let `π` be an open quotient map, and let the continuous endomorphism
`α` fix `h` and induce an endomorphism `α'` of `B` which fixes the central elements `c f`. If
`y (i,j) = x (i,j) + h * e (i,j)`, then the divided differences at `∑ f_(i,j) dq_(i,j)` for the two
choices differ by `α' β - β`, for the sum `β = ∑ c (f_(i,j)) * π (e (i,j))`. This is the sum which
appears in `AlgHom.exists_completedDifferentialToDerivation_eq_add`. -/
theorem completedDividedDifference_eq_add (hopen : IsOpenQuotientMap π) (hαh : α h = h)
    {α' : B →ₐ[k] B} (hαα' : ∀ a, π (α a) = α' (π a)) (hfix : ∀ f, α' (c f) = c f)
    {y : ι × ℤ → equalizer (π.comp α) π} (hy : Tendsto y (comap Prod.snd atBot) (𝓝 0))
    {e : ι × ℤ → A} (he : ∀ p, (y p : A) = x p + h * e p) {ξ : CompletedDifferential ι k} {β : B}
    (hβ : HasSum (fun p ↦ (c (coeff p ξ) : B) * π (e p)) β) :
    completedDividedDifference π h hregular hkernel hopen.continuous hind c hc hα hy ξ =
      completedDividedDifference π h hregular hkernel hopen.continuous hind c hc hα hx ξ +
        (α' β - β) := by
  have hα' : Continuous α' :=
    hopen.isQuotientMap.continuous_iff.2 <| (hopen.continuous.comp hα).congr hαα'
  refine (hasSum_completedDividedDifference π h hregular hkernel _ hind c hc hα hy ξ).unique ?_
  refine ((hasSum_completedDividedDifference π h hregular hkernel _ hind c hc hα hx ξ).add
    ((hβ.map α' hα').sub hβ)).congr_fun fun p ↦ ?_
  rw [dividedDifference_eq_add_of_eq_add_mul π h hregular hkernel hαh (he p), Function.comp_apply,
    map_mul, hfix, hαα', mul_add, mul_sub]

end Construction

/-! ### Exact differentials -/

section Exact

variable {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [UniformSpace A]
  [IsUniformAddGroup A] [Ring B] [Algebra k B] [UniformSpace B] [IsUniformAddGroup B]
  [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  (π : A →ₐ[k] B) (h : A) (hcentral : h ∈ Subalgebra.center k A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hπ : Continuous π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
  {α : A →ₐ[k] A} (hα : Continuous α)
  {x : ι × ℤ → equalizer (π.comp α) π} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
  (hxc : ∀ p, π (x p) = c (coord p.1 p.2))

local notation "b" => completedDividedDifference π h hregular hkernel hπ hind c hc

variable [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

include hπ hα in
omit [IsUniformAddGroup B] [IsLinearTopology B B] [CompleteSpace B] in
/-- If `α` does not move the elements `x (i,j)` modulo the kernel of `π`, then it does not move the
values of their ordered substitution modulo the kernel of `π`. -/
theorem orderedLift_mem_equalizer [LinearOrder ι] (z : LaurentCoordinateAlgebra ι k) :
    orderedLift (fun p ↦ (x p : A)) ((continuous_subtypeVal.tendsto' 0 0
      (Subalgebra.coe_zero _)).comp hx) z ∈ equalizer (π.comp α) π :=
  orderedLift_mem_subalgebra _ (isClosed_eq (hπ.comp hα) hπ) (fun p ↦ (x p).property) z

include hcentral hxc in
/-- **The divided difference at an exact differential.** Let `A` be complete and Hausdorff with a
topology defined by left ideals, let `x (i,j)` be lifts of `c q_(i,j)`, and let `w` be the value at
`z` of the ordered substitution `q_(i,j) ↦ x (i,j)`, which is a lift of `c z`. Then the divided
difference at `dz` is `π ((α w - w) / h)`. -/
theorem completedDividedDifference_d [LinearOrder ι] (z : LaurentCoordinateAlgebra ι k)
    {w : equalizer (π.comp α) π}
    (hw : (w : A) = orderedLift (fun p ↦ (x p : A))
      ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx) z) :
    b hα hx (d ι k z) = dividedDifference π h hregular hkernel α w := by
  rw [show w = ⟨_, orderedLift_mem_equalizer π hπ hα hx z⟩ from Subtype.ext hw]
  refine map_d_eq_map_orderedLift (fun r m ↦ by simp [Algebra.smul_def])
    (continuous_completedDividedDifference π h hregular hkernel hπ hind c hc hα hx)
    (continuous_dividedDifference π h hregular hkernel hind hπ hα)
    (dividedDifference_one π h hregular hkernel) (π.comp (equalizer (π.comp α) π).val) _ hxc
    (fun p ↦ completedDividedDifference_d_coord ..) (fun p v f hv ↦ ?_) _ z
  have hv' : π v = c f := by simpa using hv
  rw [dividedDifference_mul π h hregular hkernel hcentral, hxc, hv',
    Subalgebra.mem_center_iff.1 (c f).property]
  simp

end Exact

/-! ### Conjugation of the derivations -/

section Conjugation

variable {ι k A B H : Type*} [CommRing k] [Ring A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] [Ring B] [Algebra k B] [UniformSpace B] [IsUniformAddGroup B]
  [SeparatelyContinuousMul B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  [ContinuousConstSMul k B] [Monoid H]
  (π : A →ₐ[k] B) (h : A) (hcentral : h ∈ Subalgebra.center k A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hopen : IsOpenQuotientMap π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
  {ρ : H →* (A ≃ₐ[k] A)} {ρ' : H →* (B ≃ₐ[k] B)} (hρ : ∀ g, Continuous (ρ g))
  (hρh : ∀ g, ρ g h = h) (hequiv : ∀ g a, π (ρ g a) = ρ' g (π a))
  (hfix : ∀ g f, ρ' g (c f) = c f)
  {x : ι × ℤ → (Subalgebra.center k B).comap π} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
  (hxρ : ∀ g p, (x p : A) ∈ equalizer (π.comp (ρ g).toAlgHom) π)

include hρh hequiv hfix in
/-- **Conjugating the derivation of a continuous differential.** Let a monoid `H` act on `A` by
continuous automorphisms which fix `h`, compatibly with an action on `B` which fixes the central
elements `c f`, and let `x (i,j)` be elements of `A` with central image, which `H` fixes. Then for
`ξ = ∑ f_(i,j) dq_(i,j)` and `b (g, ξ) = ∑ c (f_(i,j)) * π ((g (x (i,j)) - x (i,j)) / h)` one has
`g ∘ D_ξ ∘ g⁻¹ = D_ξ + ad (b (g, ξ))` and `b (g g', ξ) = b (g, ξ) + g (b (g', ξ))`. -/
theorem isInnerCorrection_completedDifferentialToDerivation (ξ : CompletedDifferential ι k) :
    derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (B ≃ₐ[k] B) B).comp ρ')
      (completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc hx ξ :
        derivationLieAlgebra k B)
      fun g ↦ completedDividedDifference π h hregular hkernel hopen.continuous hind c hc
        (α := (ρ g).toAlgHom) (hρ g) (x := fun p ↦ ⟨x p, hxρ g p⟩)
        (tendsto_subtype_rng.2 ((continuous_subtypeVal.tendsto'
          (0 : (Subalgebra.center k B).comap π) 0 (Subalgebra.coe_zero _)).comp hx)) ξ := by
  have hρ' (g : H) : Continuous (ρ' g) :=
    hopen.isQuotientMap.continuous_iff.2 <| (hopen.continuous.comp (hρ g)).congr (hequiv g)
  -- the correction of the divided commutator with a single lift
  have hx₁ (p : ι × ℤ) : derivationLieAlgebra.IsInnerCorrection
      ((MulSemiringAction.toRingAut (B ≃ₐ[k] B) B).comp ρ')
      (centerDividedDerivation π h hopen.surjective hcentral hregular hkernel (x p))
      fun g ↦ dividedDifference π h hregular hkernel (ρ g).toAlgHom ⟨x p, hxρ g p⟩ := by
    refine derivationLieAlgebra.isInnerCorrection_dividedDifference hopen.surjective hcentral
      hregular hkernel hρh hequiv (hxρ · p) fun a ↦ ?_
    obtain ⟨q, hq⟩ := exists_mul_eq_commutator_of_map_mem_center π h hkernel (x p).property a
    exact ⟨q, hq, centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ (x p) hq⟩
  refine .of_hasSum (fun g ↦ by simpa using hρ' g)
    (fun p ↦ (hx₁ p).center_smul (c (coeff p ξ)) fun g ↦ by simpa using hfix g _)
    (fun b ↦ ?_) fun g ↦ ?_
  · simpa using hasSum_completedDifferentialToDerivation_apply π h hcentral hregular hkernel hopen
      hind c hc hx ξ b
  · exact hasSum_completedDividedDifference π h hregular hkernel hopen.continuous hind c hc (hρ g)
      _ ξ

end Conjugation

end AlgHom
