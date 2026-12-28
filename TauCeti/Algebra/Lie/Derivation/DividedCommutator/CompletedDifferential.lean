/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.CompletedDifferential
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.Outer
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.OrderedLift

/-!
# From continuous differentials of the center to outer derivations

Let `π : A → B` be a deformation of topological algebras with parameter `h`: an open quotient map
whose kernel consists of the multiples of the central regular element `h`, such that multiplication
by `h` induces the topology of `A`. Every lift `x : A` of a central element `z` of `B` gives the
derivation `δ_x (π a) = π ((x * a - a * x) / h)` of `B`, and its class in the continuous outer
derivations depends only on `z` (`AlgHom.centerToOuterDerivation`). By the universal property of the
Kähler differentials this gives a map on finite sums `∑ f dz`
(`AlgHom.cotangentToOuterDerivation`).

This file extends the map to infinite sums. We suppose that `B` is complete and Hausdorff with a
topology defined by left ideals, and that a chart of the center is given: a continuous homomorphism
`c : F → Z(B)` from the coordinate algebra of the `ι`-tuples of Laurent series, that is, central
elements `c q_(i,j)` which tend to zero as `j → -∞`, uniformly in `i`. Choose lifts `x (i,j)` of
these elements to `A` which also tend to zero as `j → -∞`, uniformly in `i`. Then for a continuous
differential `ξ = ∑ f_(i,j) dq_(i,j)` of `F`

`D_ξ (b) = ∑ c (f_(i,j)) * δ_(x (i,j)) b`

converges and defines a continuous derivation of `B`, linear and continuous in `ξ`. Its class

`θ : Ω_cont(F) → OutDer_cont(B)`, `θ (∑ f_(i,j) dq_(i,j)) = [D_ξ]`,

does not depend on the lifts: another choice `x (i,j) + h * b (i,j)` changes `D_ξ` by the inner
derivation of the convergent sum `∑ c (f_(i,j)) * π (b (i,j))`.

**Exact differentials.** The quotient `OutDer_cont(B)` by the inner derivations need not be
separated, so `θ (dz) = [δ_x]`, for a lift `x` of `c z`, does not follow by continuity from the case
that `z` is a polynomial. The argument needs representatives: the ordered substitution
`TauCeti.LaurentCoordinateAlgebra.orderedLift` is a continuous linear lift `s z` of `c z`, and
`D_(dz) = δ_(s z)` holds as an identity of derivations, for monomials by the Leibniz rule and in
general by continuity. For this part `A` is also assumed to be complete and Hausdorff with a
topology defined by left ideals, so that the ordered substitution exists. The construction of `θ`
and its independence of the lifts do not need this.

## Main definitions

* `AlgHom.completedDifferentialToDerivation`: the derivation `D_ξ`, for a choice of lifts.
* `AlgHom.completedDifferentialToOuterDerivation`: the map `θ`.

## Main results

* `AlgHom.exists_completedDifferentialToDerivation_eq_add`: the change of the lifts.
* `AlgHom.completedDifferentialToOuterDerivation_eq`: `θ` does not depend on the lifts.
* `AlgHom.map_orderedLift_eq_center`: the ordered lift `s z` is a lift of `c z`.
* `AlgHom.completedDifferentialToDerivation_d`: `D_(dz) = δ_(s z)` for the ordered lift `s z`, if
  `A` is complete and Hausdorff with a topology defined by left ideals.
* `AlgHom.completedDifferentialToOuterDerivation_d`: under the same assumption, `θ (dz) = [δ_x]` for
  every lift `x` of `c z`.
* `AlgHom.hasSum_restrictCenter_completedDifferentialToOuterDerivation`: the action of `θ ξ` on the
  center is `w ↦ ∑ c (f_(i,j)) * {c q_(i,j), w}`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, where this map is considered for the completed enveloping algebra at the critical
  level.
-/

public section

namespace AlgHom

open Filter TauCeti TauCeti.LaurentCoordinateAlgebra Topology
open TauCeti.LaurentCoordinateAlgebra.CompletedDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

section Construction

variable {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] [Ring B] [Algebra k B] [UniformSpace B] [IsUniformAddGroup B]
  [SeparatelyContinuousMul B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  [ContinuousConstSMul k B]
  (π : A →ₐ[k] B) (h : A) (hcentral : h ∈ Subalgebra.center k A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hopen : IsOpenQuotientMap π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)

/-- The derivation given by divided commutators with a lift, for an open quotient map. -/
local notation "δc" => centerContinuousDividedDerivation π h (IsOpenQuotientMap.surjective hopen)
  hcentral hregular hkernel (continuous_centerDividedDerivation π h hcentral hregular hkernel
    (IsOpenQuotientMap.isQuotientMap hopen) hind)

omit [SeparatelyContinuousMul B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B] in
/-- The derivations given by divided commutators with elements which tend to zero tend to zero
locally uniformly. -/
private theorem tendsto_centerContinuousDividedDerivation {κ : Type*} {l : Filter κ}
    {x : κ → (Subalgebra.center k B).comap π} (hx : Tendsto x l (𝓝 0)) (b : B) :
    Tendsto (fun y : κ × B ↦ ((δc (x y.1) : derivationLieAlgebra k B) : Module.End k B) y.2)
      (l ×ˢ 𝓝 b) (𝓝 0) := by
  have h₁ := (continuous_centerDividedDerivation_uncurry π h hcentral hregular hkernel hopen
    hind).tendsto (0, b)
  rw [nhds_prod_eq] at h₁
  simpa [Function.comp_def] using h₁.comp (hx.prodMap tendsto_id)

variable {x : ι × ℤ → (Subalgebra.center k B).comap π}
  (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))

/-- **The derivation of `B` attached to a continuous differential**, for a deformation `π : A → B`
with parameter `h`, a chart `c` of the center of `B` and elements `x (i,j)` of `A` which tend to
zero as `j → -∞`, uniformly in `i`. It sends `∑ f_(i,j) dq_(i,j)` to the derivation
`∑ c (f_(i,j)) * δ_(x (i,j))`, where `δ_x` is given by divided commutators with `x`. The elements
`x (i,j)` are meant to be lifts of `c q_(i,j)`. -/
noncomputable def completedDifferentialToDerivation :
    CompletedDifferential ι k →ₛₗ[(c : LaurentCoordinateAlgebra ι k →+* Subalgebra.center k B)]
      continuousDerivationLieAlgebra k B :=
  toDerivation c hc (δ := fun p ↦ δc (x p))
    (tendsto_centerContinuousDividedDerivation π h hcentral hregular hkernel hopen hind hx)

local notation "D" =>
  completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc

/-- The value of the derivation attached to `∑ f_(i,j) dq_(i,j)` is the sum of the series
`∑ c (f_(i,j)) * δ_(x (i,j)) b`. -/
theorem hasSum_completedDifferentialToDerivation_apply (ξ : CompletedDifferential ι k) (b : B) :
    HasSum (fun p ↦ (c (coeff p ξ) : B) * (centerDividedDerivation π h hopen.surjective hcentral
      hregular hkernel (x p) : Module.End k B) b)
      (((D hx ξ : derivationLieAlgebra k B) : Module.End k B) b) := by
  unfold completedDifferentialToDerivation
  simpa only [coe_centerContinuousDividedDerivation] using
    hasSum_toDerivation_apply c hc (δ := fun p ↦ δc (x p)) _ ξ b

/-- The derivation attached to a continuous differential depends continuously on it. -/
theorem continuous_completedDifferentialToDerivation : Continuous (D hx) := by
  unfold completedDifferentialToDerivation
  exact continuous_toDerivation c hc _

/-- The derivation attached to `dq_(i,j)` is given by divided commutators with `x (i,j)`. -/
@[simp]
theorem completedDifferentialToDerivation_d_coord (i : ι) (j : ℤ) :
    D hx (d ι k (coord i j)) = δc (x (i, j)) := by
  rw [completedDifferentialToDerivation, toDerivation_d_coord]

/-- **Change of the lifts.** Let `x (i,j)` and `y (i,j)` tend to zero as `j → -∞`, uniformly in `i`.
If `y (i,j) = x (i,j) + h * b (i,j)`, then the derivations attached to `∑ f_(i,j) dq_(i,j)` by the
two choices differ by the inner derivation of the convergent sum `∑ c (f_(i,j)) * π (b (i,j))`. -/
theorem exists_completedDifferentialToDerivation_eq_add
    {y : ι × ℤ → (Subalgebra.center k B).comap π} (hy : Tendsto y (comap Prod.snd atBot) (𝓝 0))
    {b : ι × ℤ → A} (hb : ∀ p, (y p : A) = x p + h * b p) (ξ : CompletedDifferential ι k) :
    ∃ β : B, HasSum (fun p ↦ (c (coeff p ξ) : B) * π (b p)) β ∧
      D hy ξ = D hx ξ + continuousInnerDerivation k β := by
  -- the elements `b (i,j)` tend to zero since multiplication by `h` induces the topology
  have hb₀ : Tendsto b (comap Prod.snd atBot) (𝓝 0) := by
    rw [hind.tendsto_nhds_iff]
    have hsub := ((continuous_subtypeVal.tendsto _).comp hy).sub
      ((continuous_subtypeVal.tendsto _).comp hx)
    simpa [Function.comp_def, hb] using hsub
  have hπb : Tendsto (fun p ↦ π (b p)) (comap Prod.snd atBot) (𝓝 0) :=
    (hopen.continuous.tendsto' 0 0 (map_zero π)).comp hb₀
  have hβ := hasSum_centerLift c hc hπb ξ
  refine ⟨_, hβ, continuousDerivationLieAlgebra.ext fun a ↦ ?_⟩
  have hD {z : ι × ℤ → (Subalgebra.center k B).comap π}
      (hz : Tendsto z (comap Prod.snd atBot) (𝓝 0)) :=
    hasSum_completedDifferentialToDerivation_apply π h hcentral hregular hkernel hopen hind c hc
      hz ξ a
  have hβa := (hβ.map (AddMonoidHom.mulRight a) (continuous_mul_const a)).sub
    (hβ.map (AddMonoidHom.mulLeft a) (continuous_const_mul a))
  refine (hD hy).unique ?_
  convert ((hD hx).add hβa).congr_fun fun p ↦ ?_ using 1
  · simp [Ring.lie_def]
  · have ha := Subalgebra.mem_center_iff.1 (c (coeff p ξ)).property a
    rw [centerDividedDerivation_eq_add_innerDerivation π h hopen.surjective hcentral hregular
      hkernel (hb p)]
    simp [Ring.lie_def, mul_add, mul_sub, ← mul_assoc, ha]

/-- **The map `θ` from continuous differentials of the center to outer derivations**, for a
deformation `π : A → B` with parameter `h` and a chart `c` of the center of `B`: the class of the
derivation `∑ c (f_(i,j)) * δ_(x (i,j))` attached to `∑ f_(i,j) dq_(i,j)` by lifts `x (i,j)` of
`c q_(i,j)` which tend to zero as `j → -∞`, uniformly in `i`. It does not depend on the lifts
(`AlgHom.completedDifferentialToOuterDerivation_eq`). The construction itself does not use that the
`x (i,j)` lift `c q_(i,j)`; the statements which need it, on the anchor and on exact differentials,
have it as a hypothesis. -/
noncomputable def completedDifferentialToOuterDerivation :
    CompletedDifferential ι k →ₛₗ[(c : LaurentCoordinateAlgebra ι k →+* Subalgebra.center k B)]
      ContinuousOuterDerivation k B where
  toFun ξ := LieIdeal.mkQ _ (D hx ξ)
  map_add' ξ η := by rw [map_add, map_add]
  map_smul' f ξ := by rw [map_smulₛₗ, ContinuousOuterDerivation.mkQ_center_smul]

local notation "θ" =>
  completedDifferentialToOuterDerivation π h hcentral hregular hkernel hopen hind c hc

/-- The value of `θ` is the class of the derivation attached to the differential by the lifts. -/
theorem completedDifferentialToOuterDerivation_apply (ξ : CompletedDifferential ι k) :
    θ hx ξ = LieIdeal.mkQ _ (D hx ξ) :=
  (rfl)

/-- The value of `θ` at `dq_(i,j)` is the class of the derivation given by divided commutators with
`x (i,j)`. -/
@[simp]
theorem completedDifferentialToOuterDerivation_d_coord (i : ι) (j : ℤ) :
    θ hx (d ι k (coord i j)) = LieIdeal.mkQ _ (δc (x (i, j))) := by
  rw [completedDifferentialToOuterDerivation_apply, completedDifferentialToDerivation_d_coord]

/-- The outer derivation `θ ξ` depends continuously on `ξ`. -/
theorem continuous_completedDifferentialToOuterDerivation : Continuous (θ hx) :=
  (LieIdeal.isOpenQuotientMap_mkQ _).continuous.comp
    (continuous_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc hx)

/-- **The map `θ` does not depend on the lifts**: two families of lifts of the same central
elements, both tending to zero as `j → -∞`, uniformly in `i`, define the same map. -/
theorem completedDifferentialToOuterDerivation_eq {y : ι × ℤ → (Subalgebra.center k B).comap π}
    (hy : Tendsto y (comap Prod.snd atBot) (𝓝 0)) (hxy : ∀ p, π (x p) = π (y p)) :
    θ hx = θ hy := by
  choose b hb using fun p ↦ hkernel (y p - x p) (by rw [map_sub, hxy, sub_self])
  refine LinearMap.ext fun ξ ↦ ContinuousOuterDerivation.mkQ_eq_mkQ_iff.2 ?_
  obtain ⟨β, -, hβ⟩ := exists_completedDifferentialToDerivation_eq_add π h hcentral hregular hkernel
    hopen hind c hc hx hy (b := b) (fun p ↦ by rw [hb, add_sub_cancel]) ξ
  exact ⟨β, hβ⟩

/-- **The anchor of `θ`**: the outer derivation attached to `∑ f_(i,j) dq_(i,j)` acts on the center
by the sum of the series `∑ c (f_(i,j)) * {c q_(i,j), w}`, for the bracket
`AlgHom.centerDividedCommutator` defined by the deformation. -/
theorem hasSum_restrictCenter_completedDifferentialToOuterDerivation
    (hxc : ∀ p, π (x p) = c (coord p.1 p.2)) (ξ : CompletedDifferential ι k)
    (w : Subalgebra.center k B) :
    HasSum (fun p ↦ c (coeff p ξ) * centerDividedCommutator π h hopen.surjective hcentral hregular
      hkernel (c (coord p.1 p.2)) w) (ContinuousOuterDerivation.restrictCenter k B (θ hx ξ) w) := by
  have hval : IsInducing (Subalgebra.center k B).val := .subtypeVal
  refine (hval.hasSum_iff _ _).1 ?_
  rw [completedDifferentialToOuterDerivation_apply, ContinuousOuterDerivation.restrictCenter_mkQ]
  convert hasSum_completedDifferentialToDerivation_apply π h hcentral hregular hkernel hopen hind c
    hc hx ξ w using 2 with p
  · have hp : π.subalgebraComap (Subalgebra.center k B) (x p) = c (coord p.1 p.2) :=
      Subtype.ext ((subalgebraComap_coe_apply π _ _).trans (hxc p))
    simp [← hp, ← restrictCenter_centerDividedDerivation]
  · simp

end Construction

/-! ### Exact differentials -/

section Exact

variable {ι k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [UniformSpace A]
  [IsTopologicalRing A] [Ring B] [Algebra k B] [UniformSpace B]
  [IsUniformAddGroup B] [SeparatelyContinuousMul B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B] [ContinuousConstSMul k B]
  (π : A →ₐ[k] B) (h : A) (hcentral : h ∈ Subalgebra.center k A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) (hopen : IsOpenQuotientMap π)
  (hind : IsInducing (h * ·))
  (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
  {x : ι × ℤ → (Subalgebra.center k B).comap π} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
  (hxc : ∀ p, π (x p) = c (coord p.1 p.2))

local notation "δc" => centerContinuousDividedDerivation π h (IsOpenQuotientMap.surjective hopen)
  hcentral hregular hkernel (continuous_centerDividedDerivation π h hcentral hregular hkernel
    (IsOpenQuotientMap.isQuotientMap hopen) hind)

local notation "D" =>
  completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc

local notation "θ" =>
  completedDifferentialToOuterDerivation π h hcentral hregular hkernel hopen hind c hc

include hxc in
/-- The derivation attached to the differential of a product of coordinates is given by divided
commutators with the product of the lifts in the same order. -/
private theorem completedDifferentialToDerivation_d_prod (l : List (ι × ℤ)) :
    D hx (d ι k (l.map fun p ↦ coord p.1 p.2).prod) = δc (l.map x).prod := by
  have hπ (y : (Subalgebra.center k B).comap π) {z : LaurentCoordinateAlgebra ι k}
      (hy : π y = c z) : π.subalgebraComap (Subalgebra.center k B) y = c z :=
    Subtype.ext ((subalgebraComap_coe_apply π _ _).trans hy)
  induction l with
  | nil =>
    refine Subtype.ext ?_
    simpa using (centerDividedDerivation_eq_zero_of_mem_center π h hopen.surjective hcentral
      hregular hkernel (x := 1) (one_mem _)).symm
  | cons p l ih =>
    have hl : π.subalgebraComap (Subalgebra.center k B) (l.map x).prod =
        c (l.map fun p ↦ coord p.1 p.2).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun q _ ↦ hπ _ (hxc q))
    have hmul := centerDividedDerivation_mul π h hopen.surjective hcentral hregular hkernel (x p)
      (l.map x).prod
    rw [hπ _ (hxc p), hl] at hmul
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Derivation.leibniz, map_add,
      map_smulₛₗ, map_smulₛₗ, ih, completedDifferentialToDerivation_d_coord]
    exact Subtype.ext (by simpa using hmul.symm)

variable [IsUniformAddGroup A] [IsLinearTopology A A] [CompleteSpace A] [T2Space A]

include hopen hc hxc in
omit [IsTopologicalRing A] [IsUniformAddGroup B] [SeparatelyContinuousMul B] [IsLinearTopology B B]
  [CompleteSpace B] [ContinuousConstSMul k B] in
/-- The ordered substitution of lifts `x (i,j)` of the central elements `c q_(i,j)` lifts `c`: its
value at `z` is a lift of `c z`. -/
theorem map_orderedLift_eq_center [LinearOrder ι] (z : LaurentCoordinateAlgebra ι k) :
    π (orderedLift (fun p ↦ (x p : A))
      ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx) z) = c z := by
  simpa using map_orderedLift _ π hopen.continuous ((Subalgebra.center k B).val.comp c)
    (continuous_subtypeVal.comp hc) (by simpa using hxc) z

include hxc in
/-- **The representative of an exact differential.** Let `A` be complete and Hausdorff with a
topology defined by left ideals, let `x (i,j)` be lifts of `c q_(i,j)`, and let `w` be the value at
`z` of the ordered substitution `q_(i,j) ↦ x (i,j)`, which is a lift of `c z`. Then the derivation
attached to `dz` is given by divided commutators with `w`. This is an identity of derivations, not
only of classes modulo inner derivations. -/
theorem completedDifferentialToDerivation_d [LinearOrder ι] (z : LaurentCoordinateAlgebra ι k)
    {w : (Subalgebra.center k B).comap π}
    (hw : (w : A) = orderedLift (fun p ↦ (x p : A))
      ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx) z) :
    D hx (d ι k z) = δc w := by
  have hx' : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0) :=
    (continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx
  -- the ordered substitution with values in the lifts of central elements
  let s : LaurentCoordinateAlgebra ι k →ₗ[k] (Subalgebra.center k B).comap π :=
    { toFun := fun z ↦ ⟨orderedLift _ hx' z, by
        rw [Subalgebra.mem_comap, map_orderedLift_eq_center π hopen c hc hx hxc]
        exact (c z).property⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp)
      map_smul' := fun r z ↦ Subtype.ext (by simp) }
  have hs : Continuous s := (orderedLift _ hx').continuous.subtype_mk _
  have hsA (z : LaurentCoordinateAlgebra ι k) : (s z : A) = orderedLift _ hx' z := rfl
  have hsw : s z = w := Subtype.ext ((hsA z).trans hw.symm)
  rw [← hsw]
  -- the two sides as continuous linear functions of `z`
  let φ : LaurentCoordinateAlgebra ι k →ₗ[k] continuousDerivationLieAlgebra k B :=
    { toFun := fun z ↦ D hx (d ι k z)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        rw [Derivation.map_smul, ← algebraMap_smul (LaurentCoordinateAlgebra ι k) r, map_smulₛₗ]
        ext b
        simp [Algebra.smul_def] }
  have hφ : Continuous φ :=
    (continuous_completedDifferentialToDerivation π h hcentral hregular hkernel hopen hind c hc
      hx).comp continuous_d
  have hψ : Continuous (δc ∘ₗ s) :=
    (continuous_centerContinuousDividedDerivation π h _ hcentral hregular hkernel _
      hopen.continuous hind).comp hs
  refine LinearMap.congr_fun
    (LaurentCoordinateAlgebra.linearMap_ext_of_continuous hφ hψ fun m ↦ ?_) z
  have hsm : s (ofMvPolynomial ι k (MvPolynomial.monomial m 1)) =
      ((orderedFactors m).map x).prod := by
    refine Subtype.ext ?_
    rw [hsA, orderedLift_monomial, ← orderedProd_eq_prod_map_orderedFactors]
    exact (map_orderedProd ((Subalgebra.center k B).comap π).val x m).symm
  rw [LinearMap.comp_apply, hsm, ← orderedProd_coord, orderedProd_eq_prod_map_orderedFactors]
  exact completedDifferentialToDerivation_d_prod π h hcentral hregular hkernel hopen hind c hc hx
    hxc _

include hxc in
/-- **The value of `θ` at an exact differential** `dz` is the outer derivation attached to the
central element `c z`: the class of the derivation given by divided commutators with any lift of
`c z`. Here `A` is complete and Hausdorff with a topology defined by left ideals, and the `x (i,j)`
are lifts of `c q_(i,j)`. -/
theorem completedDifferentialToOuterDerivation_d (z : LaurentCoordinateAlgebra ι k) :
    θ hx (d ι k z) = centerToOuterDerivation π h hopen.surjective hcentral hregular hkernel
      (continuous_centerDividedDerivation π h hcentral hregular hkernel hopen.isQuotientMap hind)
        (c z) := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hx' : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0) :=
    (continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx
  have hw := map_orderedLift_eq_center π hopen c hc hx hxc z
  let w : (Subalgebra.center k B).comap π :=
    ⟨orderedLift _ hx' z, (Subalgebra.mem_comap _ _ _).2 (hw ▸ (c z).property)⟩
  have hwz : π.subalgebraComap (Subalgebra.center k B) w = c z :=
    Subtype.ext ((subalgebraComap_coe_apply π _ w).trans hw)
  rw [completedDifferentialToOuterDerivation_apply, ← hwz, centerToOuterDerivation_subalgebraComap,
    completedDifferentialToDerivation_d π h hcentral hregular hkernel hopen hind c hc hx hxc z
      (w := w) rfl]

end Exact

end AlgHom
