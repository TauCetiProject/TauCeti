/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import TauCeti.Algebra.Algebra.DividedDifference
public import TauCeti.Algebra.Lie.Derivation.BaseChange
public import TauCeti.Algebra.Lie.Derivation.Continuous
public import TauCeti.Algebra.Lie.Derivation.FirstOrder
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Derivations equivariant up to an inner correction

Let a monoid `H` act on an associative `R`-algebra `A` by ring automorphisms `a h`. A derivation
`δ` of `A` whose class modulo inner derivations is fixed by `H` satisfies
`a h ∘ δ ∘ (a h)⁻¹ = δ + ad (b h)` for some elements `b h` of `A`. These elements are determined
only up to the center, so the identity does not say how `b (g * h)` is related to `b g` and `b h`.
`TauCeti.derivationLieAlgebra.IsInnerCorrection a δ b` asks in addition that they form a cocycle,
`b (g * h) = b g + a g (b h)`, in the sense of Mathlib's `groupCohomology.IsCocycle₁`. It is this
condition on the actual elements, and not only on the inner derivations `ad (b h)`, that makes the
comparisons of modules twisted by `H` and deformed along `δ` compose coherently.

The pairs `(δ, b)` are closed under sums and under multiplication by the central elements which `H`
fixes. Two such pairs `(δ, b)` and `(δ', c)` have the bracket `⁅δ, δ'⁆` with the correction
`h ↦ δ (c h) - δ' (b h) + ⁅b h, c h⁆` (`IsInnerCorrection.lie`). Replacing `δ` by
`δ + ad c` replaces `b h` by `b h + (a h c - c)`
(`IsInnerCorrection.add_innerDerivation`), and a central cocycle can be added to `b`
(`IsInnerCorrection.add_center`). Conversely two corrections of `δ` differ by a central cocycle
(`IsInnerCorrection.sub_mem_center`). If `H` is a group which fixes the center, this cocycle is a
homomorphism to a commutative group, so the corrections agree on the commutator subgroup of `H`
(`IsInnerCorrection.apply_eq_of_mem_commutator`), and they are equal if `H` is perfect
(`IsInnerCorrection.unique`). If `A` has a topology and `H` acts continuously,
the pairs are also closed under convergent series (`IsInnerCorrection.of_hasSum`), and a continuous
derivation has a correction as soon as another one with the same outer class has
(`IsInnerCorrection.exists_of_mkQ_eq`, and `IsInnerCorrection.exists_baseChange_of_mkQ_eq` for the
extensions of derivations to a coefficient ring). They can be transported along isomorphisms of
rings (`IsInnerCorrection.of_ringEquiv`) and along changes of the coefficient ring
(`IsInnerCorrection.map_baseChange`).

Such pairs come from deformations (`isInnerCorrection_of_mul_eq`). Let `π : B → A` be a surjective
ring homomorphism, equivariant for actions of `H`, and let `t : B` be central, left-regular and
fixed by `H`; for instance `A = B / t B`. Let `z : B` be such that all commutators `z * x - x * z`
and all differences `h • z - z` are divisible by `t`. If a derivation `δ` of `A` satisfies
`δ (π x) = π ((z * x - x * z) / t)` for all `x`, and `b h = π ((h • z - z) / t)` for all `h`, then
`δ` and `b` form such a pair. For actions by `R`-algebra automorphisms, `b h` is the divided
difference `AlgHom.dividedDifference` at `z` of the action of `h`
(`isInnerCorrection_dividedDifference`).

Infinitesimal inner automorphisms correct every derivation (`isInnerCorrection_neg_smul_apply`): if
`a h = 1 + e • ad (y h)` for a scalar `e` of square zero, with `y (g * h) = y g + y h`, the elements
`-(e • δ (y h))` are a correction of `δ`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the
  outer derivations of the completed enveloping algebra at the critical level which are obtained by
  deforming the level.
-/

public section

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- For an action `a` of a monoid `H` on `A` by ring automorphisms, `IsInnerCorrection a δ b` says
that conjugating the derivation `δ` by `a h` adds the inner derivation `ad (b h)`, and that the
elements `b h` form a `1`-cocycle for the action, `b (g * h) = b g + a g (b h)`. -/
structure IsInnerCorrection (a : H →* RingAut A) (δ : derivationLieAlgebra R A) (b : H → A) :
    Prop where
  /-- Moving `a h` past `δ` costs a commutator with `b h`. -/
  conj_apply (h : H) (x : A) :
    a h ((δ : Module.End R A) x) = (δ : Module.End R A) (a h x) + ⁅b h, a h x⁆
  /-- The elements `b h` form a cocycle for the action of `H` on `A` through `a`. -/
  isCocycle₁ : letI := MulSemiringAction.compHom A a; groupCohomology.IsCocycle₁ b

/-- The conjugation identity and the product law `b (g * h) = b g + a g (b h)` make `b` a
correction of `δ`. -/
theorem IsInnerCorrection.of_apply_mul {a : H →* RingAut A} {δ : derivationLieAlgebra R A}
    {b : H → A}
    (hconj : ∀ h x, a h ((δ : Module.End R A) x) =
      (δ : Module.End R A) (a h x) + ⁅b h, a h x⁆)
    (hmul : ∀ g h, b (g * h) = b g + a g (b h)) : IsInnerCorrection a δ b where
  conj_apply := hconj
  isCocycle₁ g h := by
    rw [hmul, MulAction.compHom_smul_def, RingAut.smul_def, add_comm]

/-- The zero function is a correction of `δ` exactly when `δ` commutes with the action. -/
theorem isInnerCorrection_zero_right_iff {a : H →* RingAut A} {δ : derivationLieAlgebra R A} :
    IsInnerCorrection a δ 0 ↔
      ∀ h x, a h ((δ : Module.End R A) x) = (δ : Module.End R A) (a h x) :=
  ⟨fun hb h x ↦ by simpa using hb.conj_apply h x,
    fun hδ ↦ .of_apply_mul (by simp [hδ]) (by simp)⟩

namespace IsInnerCorrection

variable {a : H →* RingAut A} {δ δ' : derivationLieAlgebra R A} {b b' : H → A}

/-- The product law for the correction. -/
theorem apply_mul (hb : IsInnerCorrection a δ b) (g h : H) : b (g * h) = b g + a g (b h) :=
  letI := MulSemiringAction.compHom A a
  (hb.isCocycle₁ g h).trans <| by rw [MulAction.compHom_smul_def, RingAut.smul_def, add_comm]

/-- The correction at the identity vanishes. -/
theorem apply_one (hb : IsInnerCorrection a δ b) : b 1 = 0 :=
  letI := MulSemiringAction.compHom A a
  groupCohomology.map_one_of_isCocycle₁ hb.isCocycle₁

/-- The product law for the elements `(a h)⁻¹ (b h)`. -/
theorem symm_apply_mul (hb : IsInnerCorrection a δ b) (g h : H) :
    (a (g * h)).symm (b (g * h)) = (a h).symm ((a g).symm (b g)) + (a h).symm (b h) := by
  rw [RingEquiv.symm_apply_eq, map_mul, RingAut.mul_apply, map_add, map_add]
  simp [hb.apply_mul]

/-- The correction at an inverse. -/
theorem apply_inv {G : Type*} [Group G] {a : G →* RingAut A} {b : G → A}
    (hb : IsInnerCorrection a δ b) (g : G) : b g⁻¹ = -a g⁻¹ (b g) := by
  let := MulSemiringAction.compHom A a
  simpa [MulAction.compHom_smul_def] using
    (neg_eq_iff_eq_neg.mpr (groupCohomology.map_inv_of_isCocycle₁ hb.isCocycle₁ g⁻¹)).symm

/-- Restricting the action along a homomorphism of monoids restricts the correction. -/
theorem comp {K : Type*} [Monoid K] (hb : IsInnerCorrection a δ b) (f : K →* H) :
    IsInnerCorrection (a.comp f) δ (b ∘ f) where
  conj_apply k := hb.conj_apply (f k)
  isCocycle₁ :=
    letI := MulSemiringAction.compHom A a
    letI := MulSemiringAction.compHom A (a.comp f)
    hb.isCocycle₁.comp_mulHom (f : K →ₙ* H) fun _ _ ↦ rfl

/-- The corrections of two derivations add up to a correction of their sum. -/
theorem add (hb : IsInnerCorrection a δ b) (hb' : IsInnerCorrection a δ' b') :
    IsInnerCorrection a (δ + δ') (b + b') where
  conj_apply h x := by
    simp only [AddMemClass.coe_add, LinearMap.add_apply, map_add, hb.conj_apply,
      hb'.conj_apply, Pi.add_apply, add_lie]
    abel
  isCocycle₁ :=
    letI := MulSemiringAction.compHom A a
    hb.isCocycle₁.add hb'.isCocycle₁

/-- A central element fixed by the action multiplies a derivation and its correction. -/
theorem center_smul (hb : IsInnerCorrection a δ b) (z : Subalgebra.center R A)
    (hz : ∀ h, a h z = z) : IsInnerCorrection a (z • δ) fun h ↦ (z : A) * b h := by
  refine .of_apply_mul (fun h x ↦ ?_) fun g h ↦ by simp [hb.apply_mul, hz, mul_add]
  simp only [center_smul_apply, map_mul, hz, hb.conj_apply, mul_add, Ring.lie_def, mul_sub,
    ← mul_assoc, Subalgebra.mem_center_iff.mp z.property (a h x)]

/-- **The correction of a bracket.** If `b` and `c` are corrections of `δ` and `δ'`, then
`δ (c h) - δ' (b h) + ⁅b h, c h⁆` is a correction of `⁅δ, δ'⁆`. -/
theorem lie {c : H → A} (hb : IsInnerCorrection a δ b) (hc : IsInnerCorrection a δ' c) :
    IsInnerCorrection a ⁅δ, δ'⁆ fun h ↦
      (δ : Module.End R A) (c h) - (δ' : Module.End R A) (b h) + ⁅b h, c h⁆ := by
  refine .of_apply_mul (fun h x ↦ ?_) fun g h ↦ ?_
  · simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      map_sub, map_add, hb.conj_apply, hc.conj_apply, derivationLieAlgebra.leibniz]
    noncomm_ring
  · have hlie : a g ⁅b h, c h⁆ = ⁅a g (b h), a g (c h)⁆ := by simp [Ring.lie_def]
    simp only [hb.apply_mul, hc.apply_mul, map_add, map_sub, hb.conj_apply, hc.conj_apply, hlie,
      add_lie, lie_add]
    rw [← lie_skew (a g (b h)) (c g)]
    abel

/-- For an action by automorphisms which fix the scalars, a scalar multiplies a derivation and its
correction. -/
theorem smul (hb : IsInnerCorrection a δ b)
    (ha : ∀ h (r : R), a h (algebraMap R A r) = algebraMap R A r) (r : R) :
    IsInnerCorrection a (r • δ) (r • b) := by
  convert hb.center_smul (algebraMap R _ r) (by simpa using fun h ↦ ha h r) using 1 <;>
    ext x <;> simp [Algebra.smul_def]

/-- The negative of a correction is a correction of the negative derivation. -/
theorem neg (hb : IsInnerCorrection a δ b) : IsInnerCorrection a (-δ) (-b) := by
  simpa [Pi.neg_def] using hb.center_smul (-1) (by simp)

/-- Replacing `δ` by `δ + ad c` replaces the correction `b h` by `b h + (a h c - c)`. -/
theorem add_innerDerivation (hb : IsInnerCorrection a δ b) (c : A) :
    IsInnerCorrection a (δ + innerDerivation R c) fun h ↦ b h + (a h c - c) where
  conj_apply h := ringEquiv_apply_add_innerDerivation_apply (hb.conj_apply h) c
  isCocycle₁ :=
    letI := MulSemiringAction.compHom A a
    hb.isCocycle₁.add <| groupCohomology.IsCoboundary₁.isCocycle₁ ⟨c, fun _ ↦ rfl⟩

/-- A cocycle with central values can be added to the correction, for the same derivation. The
correction is therefore additional data: the derivation determines it only up to such cocycles. -/
theorem add_center (hb : IsInnerCorrection a δ b) {z : H → A}
    (hz : ∀ h, z h ∈ Subalgebra.center R A)
    (hcoc : letI := MulSemiringAction.compHom A a; groupCohomology.IsCocycle₁ z) :
    IsInnerCorrection a δ (b + z) := by
  have hz' : IsInnerCorrection a (0 : derivationLieAlgebra R A) z :=
    ⟨fun h x ↦ by simp [Ring.lie_def, Subalgebra.mem_center_iff.mp (hz h)], hcoc⟩
  simpa using hb.add hz'

/-- Two corrections of the same derivation differ by central elements. -/
theorem sub_mem_center (hb : IsInnerCorrection a δ b) (hb' : IsInnerCorrection a δ b') (h : H) :
    b h - b' h ∈ Subalgebra.center R A := by
  refine (TauCeti.LieAlgebra.ad_eq_zero_iff_mem_center (R := R) _).1 (LinearMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := (a h).surjective x
  simpa [sub_eq_zero] using (hb.conj_apply h y).symm.trans (hb'.conj_apply h y)

/-- **Uniqueness of the correction on commutators.** If a group acts trivially on the center of
`A`, two corrections of the same derivation agree on its commutator subgroup. -/
theorem apply_eq_of_mem_commutator {G : Type*} [Group G] {a : G →* RingAut A} {b b' : G → A}
    (hb : IsInnerCorrection a δ b) (hb' : IsInnerCorrection a δ b')
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R A, a g z = z) {g : G} (hg : g ∈ commutator G) :
    b g = b' g := by
  -- The difference is a homomorphism to the additive group of `A`, which is commutative.
  let d : G →* Multiplicative A := MonoidHom.mk' (fun g ↦ .ofAdd (b g - b' g)) fun g h ↦ by
    rw [← ofAdd_add, hb.apply_mul, hb'.apply_mul, add_sub_add_comm, ← map_sub,
      hfix g _ (hb.sub_mem_center hb' h)]
  exact sub_eq_zero.1 (Group.Abelianization.commutator_le_ker d hg)

/-- **Uniqueness of the correction for perfect groups.** If a perfect group acts trivially on the
center of `A`, a derivation of `A` has at most one correction. -/
theorem unique {G : Type*} [Group G] [Group.IsPerfect G] {a : G →* RingAut A} {b b' : G → A}
    (hb : IsInnerCorrection a δ b) (hb' : IsInnerCorrection a δ b')
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R A, a g z = z) : b = b' :=
  funext fun _ ↦ hb.apply_eq_of_mem_commutator hb' hfix Group.IsPerfect.mem_commutator

end IsInnerCorrection

/-- **Transport of inner corrections.** Let `e : A ≃ B` be an isomorphism of rings which intertwines
actions of `H` and derivations `δ` and `δ'`, which may be linear over different rings. A correction
`b` of `δ'` gives the correction `e⁻¹ ∘ b` of `δ`. -/
theorem IsInnerCorrection.of_ringEquiv {S B : Type*} [CommRing S] [Ring B] [Algebra S B]
    {a : H →* RingAut A} {a' : H →* RingAut B} {δ : derivationLieAlgebra R A}
    {δ' : derivationLieAlgebra S B} {b : H → B} (hb : IsInnerCorrection a' δ' b) (e : A ≃+* B)
    (ha : ∀ h x, e (a h x) = a' h (e x))
    (hδ : ∀ x, e ((δ : Module.End R A) x) = (δ' : Module.End S B) (e x)) :
    IsInnerCorrection a δ fun h ↦ e.symm (b h) := by
  refine .of_apply_mul (fun h x ↦ e.injective ?_) fun g h ↦ e.injective ?_
  · simp [ha, hδ, hb.conj_apply, Ring.lie_def]
  · simp [ha, hb.apply_mul]

open scoped TensorProduct in
/-- **Change of coefficients for inner corrections.** Let `g : S → T` be a homomorphism of
commutative `R`-algebras, and let `H` act on `S ⊗[R] A` and on `T ⊗[R] A`, the latter by
automorphisms which fix the coefficients `T`, such that `g ⊗ id` intertwines the actions. If `b` is
a correction of the extension of `D` to `S ⊗[R] A`, then `(g ⊗ id) ∘ b` is a correction of its
extension to `T ⊗[R] A`. -/
theorem IsInnerCorrection.map_baseChange {S T : Type*} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] (g : S →ₐ[R] T) {aS : H →* RingAut (S ⊗[R] A)} {aT : H →* RingAut (T ⊗[R] A)}
    (hT : ∀ h t, aT h (algebraMap T (T ⊗[R] A) t) = algebraMap T (T ⊗[R] A) t)
    (hg : ∀ h x, Algebra.TensorProduct.map g (AlgHom.id R A) (aS h x) =
      aT h (Algebra.TensorProduct.map g (AlgHom.id R A) x))
    {D : derivationLieAlgebra R A} {b : H → S ⊗[R] A}
    (hb : IsInnerCorrection aS (baseChange S D) b) :
    IsInnerCorrection aT (baseChange T D)
      fun h ↦ Algebra.TensorProduct.map g (AlgHom.id R A) (b h) := by
  have hsmul (h : H) := map_smul_of_commutes (aT h) (map_mul (aT h)) (hT h)
  refine .of_apply_mul (fun h x ↦ ?_) fun g' h ↦ ?_
  · induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, lie_add, hx, hy]
      abel
    | tmul t l =>
      have hl := congrArg (Algebra.TensorProduct.map g (AlgHom.id R A)) (hb.conj_apply h (1 ⊗ₜ l))
      simp only [hg, map_baseChange_apply, map_add, map_sub, map_mul, Ring.lie_def,
        Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hl
      have ht : t ⊗ₜ[R] l = t • ((1 : T) ⊗ₜ[R] l) := by simp [TensorProduct.smul_tmul']
      simp only [ht, map_smul, hsmul, hl, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_add,
        smul_sub]
  · rw [hb.apply_mul, map_add, hg]

/-- **Corrections of a convergent series.** Let `H` act on `A` by continuous automorphisms. If the
derivations `δ i` have the corrections `b i`, and the series `δ x = ∑ δ i x` and `b h = ∑ b i h`
converge for all `x` and `h`, then `b` is a correction of `δ`. -/
theorem IsInnerCorrection.of_hasSum {ι : Type*} [TopologicalSpace A] [IsTopologicalAddGroup A]
    [SeparatelyContinuousMul A] [T2Space A] {a : H →* RingAut A} (ha : ∀ h, Continuous (a h))
    {δ : ι → derivationLieAlgebra R A} {b : ι → H → A} (hb : ∀ i, IsInnerCorrection a (δ i) (b i))
    {δ₀ : derivationLieAlgebra R A} {b₀ : H → A}
    (hδ : ∀ x, HasSum (fun i ↦ (δ i : Module.End R A) x) ((δ₀ : Module.End R A) x))
    (hb₀ : ∀ h, HasSum (b · h) (b₀ h)) : IsInnerCorrection a δ₀ b₀ := by
  refine .of_apply_mul (fun h x ↦ ?_) fun g h ↦ ?_
  · refine ((hδ x).map (a h) (ha h)).unique ?_
    have hr := (hb₀ h).map (AddMonoidHom.mulRight (a h x)) (continuous_mul_const _)
    have hl := (hb₀ h).map (AddMonoidHom.mulLeft (a h x)) (continuous_const_mul _)
    exact ((hδ (a h x)).add (hr.sub hl)).congr_fun fun i ↦ (hb i).conj_apply h x
  · exact (hb₀ (g * h)).unique <| ((hb₀ g).add ((hb₀ h).map (a g) (ha g))).congr_fun
      fun i ↦ (hb i).apply_mul g h

/-- **Corrections depend only on the outer class.** If a continuous derivation `D` has a correction
`b`, so has every continuous derivation `D'` with the same outer class: for some `c`, the elements
`b h + (a h c - c)` are a correction of `D'`. -/
theorem IsInnerCorrection.exists_of_mkQ_eq [TopologicalSpace A] [IsTopologicalAddGroup A]
    [SeparatelyContinuousMul A] {a : H →* RingAut A} {D D' : continuousDerivationLieAlgebra R A}
    {b : H → A} (hb : IsInnerCorrection a (D : derivationLieAlgebra R A) b)
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation R A) = LieIdeal.mkQ _ D') :
    ∃ c : A, IsInnerCorrection a (D' : derivationLieAlgebra R A) fun h ↦ b h + (a h c - c) := by
  obtain ⟨c, rfl⟩ := ContinuousOuterDerivation.mkQ_eq_mkQ_iff.1 hD
  exact ⟨c, by simpa using hb.add_innerDerivation c⟩

open scoped TensorProduct in
/-- **Corrections over a coefficient ring `S` depend only on the outer class over `R`.** If the
extension `S ⊗ D` of a continuous derivation `D` of `A` has a correction `b`, so has `S ⊗ D'` for
every continuous derivation `D'` with the same outer class: for some `c : A`, the elements
`b h + (a h (1 ⊗ c) - 1 ⊗ c)` are a correction of `S ⊗ D'`. -/
theorem IsInnerCorrection.exists_baseChange_of_mkQ_eq [TopologicalSpace A]
    [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] {S : Type*} [CommRing S] [Algebra R S]
    {a : H →* RingAut (S ⊗[R] A)} {D D' : continuousDerivationLieAlgebra R A} {b : H → S ⊗[R] A}
    (hb : IsInnerCorrection a (baseChange S (D : derivationLieAlgebra R A)) b)
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation R A) = LieIdeal.mkQ _ D') :
    ∃ c : A, IsInnerCorrection a (baseChange S (D' : derivationLieAlgebra R A))
      fun h ↦ b h + (a h (1 ⊗ₜ c) - 1 ⊗ₜ c) := by
  obtain ⟨c, rfl⟩ := ContinuousOuterDerivation.mkQ_eq_mkQ_iff.1 hD
  exact ⟨c, by simpa using hb.add_innerDerivation ((1 : S) ⊗ₜ[R] c)⟩

/-- The inner derivation `ad c` has the correction `h ↦ a h c - c`. -/
theorem isInnerCorrection_innerDerivation (a : H →* RingAut A) (c : A) :
    IsInnerCorrection a (innerDerivation R c) fun h ↦ a h c - c := by
  simpa using (isInnerCorrection_zero_right_iff (a := a) (δ := (0 : derivationLieAlgebra R A)).2
    (by simp)).add_innerDerivation c

/-- **The correction of a derivation under infinitesimal inner automorphisms.** Let `H` act on `A`
by the automorphisms `1 + e • ad (y h)`, with `y (g * h) = y g + y h`. For every derivation `δ`,
conjugation by the action of `h` adds the inner derivation of `-(e • δ (y h))` to `δ`, since
`[δ, ad y] = ad (δ y)`, and these elements form a cocycle. -/
theorem isInnerCorrection_neg_smul_apply {e : R} (he : e * e = 0) {a : H →* RingAut A} {y : H → A}
    (hy : ∀ h x, a h x = firstOrderAlgEquiv e he (innerDerivation R (y h)) x)
    (hadd : ∀ g h, y (g * h) = y g + y h) (δ : derivationLieAlgebra R A) :
    IsInnerCorrection a δ fun h ↦ -(e • (δ : Module.End R A) (y h)) := by
  -- The identity `[δ, ad u] = ad (δ u)`, applied to `w`.
  have hδ (u w : A) : (δ : Module.End R A) ⁅u, w⁆ =
      ⁅(δ : Module.End R A) u, w⁆ + ⁅u, (δ : Module.End R A) w⁆ := by
    have h := congrArg (fun D : derivationLieAlgebra R A ↦ (D : Module.End R A) w)
      (lie_innerDerivation R δ u)
    simpa only [LieSubalgebra.coe_bracket, LieHom.lie_apply, Module.End.lie_apply,
      coe_innerDerivation, LieAlgebra.ad_apply, sub_eq_iff_eq_add] using h
  refine .of_apply_mul (fun h x ↦ ?_) fun g h ↦ ?_
  · simp only [hy, firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply, map_add,
      map_smul, hδ, neg_lie, smul_lie, lie_add, lie_smul, smul_add, smul_neg, smul_smul, he,
      zero_smul]
    abel
  · simp only [hy, hadd, firstOrderAlgEquiv_apply, coe_innerDerivation, map_add, map_neg, map_smul,
      smul_add, smul_smul, he, zero_smul]
    abel

/-- **Divided differences are an inner correction of the divided commutator.** Let `π : B → A` be a
surjective ring homomorphism, equivariant for actions `a'` and `a` of `H`, and let `t : B` be
central, left-regular and fixed by `H`. Suppose that for some `z : B` the derivation `δ` is the
divided commutator `δ (π x) = π ((z * x - x * z) / t)`, and that `b h = π ((a' h z - z) / t)`.
Then `a h ∘ δ ∘ (a h)⁻¹ = δ + ad (b h)` and `b (g * h) = b g + a g (b h)`. -/
theorem isInnerCorrection_of_mul_eq {B : Type*} [Ring B] {a : H →* RingAut A}
    {a' : H →* RingAut B} {π : B →+* A} (hπ : Function.Surjective π)
    (hequiv : ∀ h x, π (a' h x) = a h (π x)) {t : B} (ht : ∀ x, Commute t x)
    (hreg : IsLeftRegular t) (hfix : ∀ h, a' h t = t) {z : B} {δ : derivationLieAlgebra R A}
    {b : H → A} (hδ : ∀ x, ∃ q, t * q = z * x - x * z ∧ (δ : Module.End R A) (π x) = π q)
    (hb : ∀ h, ∃ q, t * q = a' h z - z ∧ b h = π q) : IsInnerCorrection a δ b := by
  refine .of_apply_mul (fun h y ↦ ?_) fun g h ↦ ?_
  · obtain ⟨x, rfl⟩ := hπ y
    obtain ⟨q, hq, hδq⟩ := hδ x
    obtain ⟨q', hq', hδq'⟩ := hδ (a' h x)
    obtain ⟨p, hp, hbp⟩ := hb h
    have key : a' h q = q' + (p * a' h x - a' h x * p) := by
      refine hreg ?_
      have hq := congrArg (a' h) hq
      simp only [map_mul, map_sub, hfix] at hq
      calc t * a' h q = a' h z * a' h x - a' h x * a' h z := hq
        _ = (z * a' h x - a' h x * z) + ((a' h z - z) * a' h x - a' h x * (a' h z - z)) := by
          noncomm_ring
        _ = t * (q' + (p * a' h x - a' h x * p)) := by
          -- Move the central element `t` out of `a' h x * (t * p)`.
          rw [← hq', ← hp, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            (ht (a' h x)).eq]
    rw [hδq, ← hequiv, key, ← hequiv, hδq', hbp, Ring.lie_def]
    simp only [map_add, map_sub, map_mul]
  · obtain ⟨p, hp, hbp⟩ := hb g
    obtain ⟨q, hq, hbq⟩ := hb h
    obtain ⟨s, hs, hbs⟩ := hb (g * h)
    have key : s = p + a' g q := by
      refine hreg ?_
      have hq := congrArg (a' g) hq
      simp only [map_mul, map_sub, hfix] at hq
      simp only [mul_add, hs, hp, hq, map_mul, RingAut.mul_apply]
      abel
    rw [hbs, key, hbp, hbq, map_add, hequiv]

/-- **The divided differences of an action are an inner correction of the divided commutator.** Let
`π : B → A` be a surjective homomorphism of `R`-algebras whose kernel consists of multiples of a
central left regular element `t`. Let a monoid `H` act on `B` by algebra automorphisms `ρ h` which
fix `t` and induce automorphisms `ρ' h` of `A`. Let `z : B` be a lift of an element of `A` fixed by
`H`, and let `δ` be the derivation `π x ↦ π ((z * x - x * z) / t)` of `A`. Then
`ρ' h ∘ δ ∘ (ρ' h)⁻¹ = δ + ad (b h)` for the divided differences `b h = π ((ρ h z - z) / t)`, and
`b (g * h) = b g + ρ' g (b h)`. -/
theorem isInnerCorrection_dividedDifference {B : Type*} [Ring B] [Algebra R B]
    {π : B →ₐ[R] A} (hπ : Function.Surjective π) {t : B} (hcentral : t ∈ Subalgebra.center R B)
    (hregular : IsLeftRegular t) (hkernel : ∀ y, π y = 0 → ∃ q, t * q = y)
    {ρ : H →* (B ≃ₐ[R] B)} {ρ' : H →* (A ≃ₐ[R] A)} (hfix : ∀ h, ρ h t = t)
    (hequiv : ∀ h x, π (ρ h x) = ρ' h (π x)) {z : B}
    (hz : ∀ h, z ∈ AlgHom.equalizer (π.comp (ρ h).toAlgHom) π) {δ : derivationLieAlgebra R A}
    (hδ : ∀ x, ∃ q, t * q = z * x - x * z ∧ (δ : Module.End R A) (π x) = π q) :
    IsInnerCorrection ((MulSemiringAction.toRingAut (A ≃ₐ[R] A) A).comp ρ') δ
      fun h ↦ π.dividedDifference t hregular hkernel (ρ h).toAlgHom ⟨z, hz h⟩ :=
  isInnerCorrection_of_mul_eq (a' := (MulSemiringAction.toRingAut (B ≃ₐ[R] B) B).comp ρ)
    (π := (π : B →+* A)) hπ (fun h x ↦ by simpa using hequiv h x)
    (fun x ↦ (Subalgebra.mem_center_iff.1 hcentral x).symm) hregular
    (fun h ↦ by simpa using hfix h) hδ fun h ↦
      (π.exists_mul_eq_sub_of_mem_equalizer t hkernel (hz h)).imp fun _ hq ↦
        ⟨by simpa using hq, π.dividedDifference_eq_of_mul_eq t hregular hkernel hq⟩

end TauCeti.derivationLieAlgebra
