/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# Adically continuous crossed cocycles with values in an affine group scheme

Let `I` be an ideal of a commutative ring `R`, and let a topological group `Θ` act on an affine
group scheme `G` over `R`. For an `R`-algebra `A` without topology, a crossed cocycle
`c : Θ → G(A)` is `I`-adically continuous if for each `n` its congruence kernel
`{θ | c θ = 1 in G(A / Iⁿ A)}` is open. This condition is useful only if `A` is `I`-adically
separated: if `I A = A`, then it holds for every `c`. So a crossed cocycle with values in `G(A)` for
a general `A` is called relatively `I`-adically continuous if it is the image of an `I`-adically
continuous crossed cocycle over a noetherian `I`-adically separated `R`-algebra. The algebra `A`
itself need not be separated. For example, the elements of `I` can be invertible in `A`. For
`R = ℤ_ℓ` and `I = (ℓ)` this is the `ℓ`-adic continuity of Langlands parameters of Dat, Helm,
Kurinczuk and Moss.

## Main definitions

* `TauCeti.CrossedCocycle.IsAdicallyContinuous`: every congruence kernel is open.
* `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous`: scalar extension of an adically
  continuous crossed cocycle over a noetherian adically separated algebra.

## Main results

* `TauCeti.CrossedCocycle.isAdicallyContinuous_iff_isLocallyConstant`: the condition says that
  every reduction of the crossed cocycle is locally constant.
* `TauCeti.CrossedCocycle.IsAdicallyContinuous.map`,
  `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous.map`: both conditions are stable under
  scalar extension.
* `TauCeti.CrossedCocycle.isRelativelyAdicallyContinuous_iff`: over a noetherian adically
  separated algebra the two conditions agree.
* `TauCeti.CrossedCocycle.IsAdicallyContinuous.eq_of_eqOn_dense`: over an adically separated
  algebra, an adically continuous crossed cocycle is determined by its values on a dense subset.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*,
  arXiv:2009.06708, Section 4.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped Topology

universe u v w w'

namespace TauCeti.CrossedCocycle

section LocallyConstant

variable {Θ N : Type*} [Group Θ] [TopologicalSpace Θ] [SeparatelyContinuousMul Θ] [Group N]
  {α : Θ →* MulAut N}

/-- A crossed cocycle on a topological group is locally constant as soon as it is trivial on a
neighbourhood of `1`. -/
theorem isLocallyConstant_of_mem_nhds_one (c : CrossedCocycle α) (hc : {θ | c θ = 1} ∈ 𝓝 1) :
    IsLocallyConstant c := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun θ ↦ ?_
  have ht : Filter.Tendsto (θ⁻¹ * ·) (𝓝 θ) (𝓝 1) := by
    simpa using (continuous_const_mul θ⁻¹).tendsto θ
  filter_upwards [ht hc] with δ hδ
  have hδ' : c (θ⁻¹ * δ) = 1 := hδ
  rw [← mul_inv_cancel_left θ δ, c.apply_mul, hδ', _root_.map_one, mul_one]

/-- A crossed cocycle on a topological group is locally constant if and only if the set where it is
trivial is open. -/
theorem isLocallyConstant_iff_isOpen (c : CrossedCocycle α) :
    IsLocallyConstant c ↔ IsOpen {θ | c θ = 1} :=
  ⟨fun h ↦ h.isOpen_fiber 1,
    fun h ↦ c.isLocallyConstant_of_mem_nhds_one (h.mem_nhds c.apply_one)⟩

end LocallyConstant

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {A B : Type w'}
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {I : Ideal R}

section Monoid

variable {Θ : Type w} [Monoid Θ] [TopologicalSpace Θ] {ρ : Θ →* Aut H}

/-- A crossed cocycle `c` with values in the `A`-points of an affine group scheme over `R` is
**`I`-adically continuous** if for each `n` the set of the `θ` for which `c θ` is trivial modulo
`Iⁿ A` is open. -/
def IsAdicallyContinuous (I : Ideal R) (c : CrossedCocycle (pointsAction ρ A)) : Prop :=
  ∀ n : ℕ, IsOpen {θ | AlgHom.mapValue
    (Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))) (c θ) = 1}

/-- The defining property of `TauCeti.CrossedCocycle.IsAdicallyContinuous`. -/
theorem isAdicallyContinuous_iff {c : CrossedCocycle (pointsAction ρ A)} :
    c.IsAdicallyContinuous I ↔ ∀ n : ℕ, IsOpen {θ | AlgHom.mapValue
      (Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))) (c θ) = 1} :=
  Iff.rfl

/-- The unit crossed cocycle is adically continuous. -/
@[simp]
theorem isAdicallyContinuous_one :
    (1 : CrossedCocycle (pointsAction ρ A)).IsAdicallyContinuous I :=
  fun n ↦ by simp

/-- On a discrete source every crossed cocycle is adically continuous. -/
theorem isAdicallyContinuous_of_discreteTopology [DiscreteTopology Θ]
    (c : CrossedCocycle (pointsAction ρ A)) : c.IsAdicallyContinuous I :=
  fun _ ↦ isOpen_discrete _

/-- A crossed cocycle with values in the `A`-points of an affine group scheme over `R` is
**relatively `I`-adically continuous** if it is the scalar extension of an `I`-adically continuous
crossed cocycle along a homomorphism `B → A` from a noetherian `I`-adically separated
`R`-algebra `B`. -/
def IsRelativelyAdicallyContinuous (I : Ideal R) (c : CrossedCocycle (pointsAction ρ A)) : Prop :=
  ∃ (B : Type w') (_ : CommRing B) (_ : Algebra R B) (f : B →ₐ[R] A)
    (b : CrossedCocycle (pointsAction ρ B)), IsNoetherianRing B ∧ IsHausdorff I B ∧
      b.IsAdicallyContinuous I ∧ b.map (AlgHom.mapValue f) (mapValue_pointsAction ρ f) = c

/-- The defining property of `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous`. -/
theorem isRelativelyAdicallyContinuous_iff_exists {c : CrossedCocycle (pointsAction ρ A)} :
    c.IsRelativelyAdicallyContinuous I ↔
      ∃ (B : Type w') (_ : CommRing B) (_ : Algebra R B) (f : B →ₐ[R] A)
        (b : CrossedCocycle (pointsAction ρ B)), IsNoetherianRing B ∧ IsHausdorff I B ∧
          b.IsAdicallyContinuous I ∧ b.map (AlgHom.mapValue f) (mapValue_pointsAction ρ f) = c :=
  Iff.rfl

/-- Over a noetherian adically separated algebra, an adically continuous crossed cocycle is
relatively adically continuous. -/
theorem IsAdicallyContinuous.isRelativelyAdicallyContinuous [IsNoetherianRing A]
    [IsHausdorff I A] {c : CrossedCocycle (pointsAction ρ A)} (hc : c.IsAdicallyContinuous I) :
    c.IsRelativelyAdicallyContinuous I :=
  ⟨A, _, _, AlgHom.id R A, c, ‹_›, ‹_›, hc, ext fun _ ↦ by simp⟩

/-- Relative adic continuity is stable under every scalar extension `A → B`. Neither algebra has to
be noetherian or adically separated. -/
theorem IsRelativelyAdicallyContinuous.map {c : CrossedCocycle (pointsAction ρ A)}
    (hc : c.IsRelativelyAdicallyContinuous I) (f : A →ₐ[R] B) :
    (c.map (AlgHom.mapValue f)
      (mapValue_pointsAction ρ f)).IsRelativelyAdicallyContinuous I := by
  obtain ⟨C, _, _, g, b, hC, hC', hb, rfl⟩ := hc
  exact ⟨C, _, _, f.comp g, b, hC, hC', hb, ext fun _ ↦ by simp [AlgHom.comp_assoc]⟩

end Monoid

variable {Θ : Type w} [Group Θ] [TopologicalSpace Θ] [SeparatelyContinuousMul Θ] {ρ : Θ →* Aut H}

/-- A crossed cocycle on a topological group is adically continuous if and only if its reduction
modulo each `Iⁿ A` is locally constant. -/
theorem isAdicallyContinuous_iff_isLocallyConstant {c : CrossedCocycle (pointsAction ρ A)} :
    c.IsAdicallyContinuous I ↔ ∀ n : ℕ, IsLocallyConstant fun θ ↦ AlgHom.mapValue
      (Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))) (c θ) := by
  refine forall_congr' fun n ↦ ?_
  let q := Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))
  have hq : ⇑(c.map (AlgHom.mapValue q) (mapValue_pointsAction ρ q)) =
      fun θ ↦ AlgHom.mapValue q (c θ) :=
    funext fun θ ↦ c.map_apply _ _ θ
  have h := (c.map (AlgHom.mapValue q) (mapValue_pointsAction ρ q)).isLocallyConstant_iff_isOpen
  rw [hq] at h
  exact h.symm

/-- Adic continuity is stable under scalar extension. -/
theorem IsAdicallyContinuous.map {c : CrossedCocycle (pointsAction ρ A)}
    (hc : c.IsAdicallyContinuous I) (f : A →ₐ[R] B) :
    (c.map (AlgHom.mapValue f) (mapValue_pointsAction ρ f)).IsAdicallyContinuous I := by
  rw [isAdicallyContinuous_iff_isLocallyConstant] at hc ⊢
  intro n
  -- the homomorphism `A / Iⁿ A → B / Iⁿ B` induced by `f`
  let g : A ⧸ (I ^ n).map (algebraMap R A) →ₐ[R] B ⧸ (I ^ n).map (algebraMap R B) :=
    Ideal.quotientMapₐ _ f <| by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, f.comp_algebraMap]
      exact Ideal.le_comap_map
  have hg : g.comp (Ideal.Quotient.mkₐ R _) = (Ideal.Quotient.mkₐ R _).comp f :=
    AlgHom.ext fun _ ↦ by simp [g]
  convert (hc n).comp (AlgHom.mapValue g) using 2 with θ
  simp [← AlgHom.comp_assoc, hg]

/-- Over a noetherian adically separated algebra, relative adic continuity is adic continuity: each
congruence kernel is open. -/
theorem isRelativelyAdicallyContinuous_iff [IsNoetherianRing A] [IsHausdorff I A]
    {c : CrossedCocycle (pointsAction ρ A)} :
    c.IsRelativelyAdicallyContinuous I ↔ c.IsAdicallyContinuous I := by
  refine ⟨?_, IsAdicallyContinuous.isRelativelyAdicallyContinuous⟩
  rintro ⟨B, _, _, f, b, -, -, hb, rfl⟩
  exact hb.map f

/-- Over an adically separated algebra, two adically continuous crossed cocycles that agree on a
dense subset are equal. -/
theorem IsAdicallyContinuous.eq_of_eqOn_dense [IsHausdorff I A]
    {c c' : CrossedCocycle (pointsAction ρ A)} (hc : c.IsAdicallyContinuous I)
    (hc' : c'.IsAdicallyContinuous I) {s : Set Θ} (hs : Dense s) (h : Set.EqOn c c' s) :
    c = c' := by
  rw [isAdicallyContinuous_iff_isLocallyConstant] at hc hc'
  refine CrossedCocycle.ext fun θ ↦ WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  refine (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ ?_
  -- the reductions modulo `Iⁿ A` are locally constant and agree on `s`
  let _ : TopologicalSpace (WithConv (H →ₐ[R] A ⧸ (I ^ n).map (algebraMap R A))) := ⊥
  have : DiscreteTopology (WithConv (H →ₐ[R] A ⧸ (I ^ n).map (algebraMap R A))) := ⟨rfl⟩
  have key := congrFun ((hc n).continuous.ext_on hs (hc' n).continuous
    fun δ hδ ↦ congrArg _ (h hδ)) θ
  have hx := DFunLike.congr_fun (congrArg WithConv.ofConv key) x
  rw [Ideal.smul_top_eq_map, SModEq.sub_mem, Submodule.restrictScalars_mem,
    ← Ideal.Quotient.eq]
  simpa using hx

end TauCeti.CrossedCocycle
