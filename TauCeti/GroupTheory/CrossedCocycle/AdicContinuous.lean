/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Continuous

/-!
# Adically continuous crossed cocycles with values in an affine group scheme

Let `I` be an ideal of a commutative ring `R`, and let a topological group `Θ` act on an affine
group scheme `G` over `R`. For an `R`-algebra `A` without topology, a crossed cocycle
`c : Θ → G(A)` is `I`-adically continuous if for each `n` its congruence kernel
`{θ | c θ = 1 in G(A / Iⁿ A)}` is open. In other words, the preimage under `c` of each principal
congruence subgroup of level `Iⁿ A` (`TauCeti.HopfAlgebra.congruenceSubgroup`) is open. This
condition is useful only if `A` is `I`-adically separated: if `I A = A`, then it holds for every
`c`. So a crossed cocycle with values in `G(A)` for a general `A` is called relatively `I`-adically
continuous if it is the image of an `I`-adically continuous crossed cocycle over a noetherian
`I`-adically separated `R`-algebra. The algebra `A` itself need not be separated. For
example, the elements of `I` can be invertible in `A`. For `R = ℤ_ℓ` and `I = (ℓ)` this is
the `ℓ`-adic continuity of Langlands parameters of Dat, Helm, Kurinczuk and Moss.

As for L-parameters, the action on `G` is an action `ρ` of a monoid `Q`, and `Θ` acts
through a homomorphism `η : Θ →* Q`. So the conditions apply to the restriction of a crossed
cocycle along `f : Θ' →* Θ`, which is a crossed cocycle for `η.comp f`, and to the crossed cocycle
of an L-parameter. For an action of `Θ` itself, take `η = MonoidHom.id Θ`.

## Main definitions

* `TauCeti.CrossedCocycle.IsAdicallyContinuous`: every congruence kernel is open.
* `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous`: scalar extension of an adically
  continuous crossed cocycle over a noetherian adically separated algebra.

## Main results

* `TauCeti.CrossedCocycle.isAdicallyContinuous_iff_forall_isOpen_ker`,
  `TauCeti.CrossedCocycle.isAdicallyContinuous_iff_isLocallyConstant`: the condition says that
  every reduction of the crossed cocycle has open kernel, or is locally constant.
* `TauCeti.CrossedCocycle.IsAdicallyContinuous.map`,
  `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous.map`: both conditions are stable under
  scalar extension.
* `TauCeti.CrossedCocycle.IsAdicallyContinuous.comap`,
  `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous.comap`: both conditions are stable under
  restriction along a continuous homomorphism.
* `TauCeti.CrossedCocycle.isAdicallyContinuous_smul_iff`: if the action has open kernel, gauge
  preserves and reflects adic continuity.
* `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous.isAdicallyContinuous`: relative adic
  continuity implies adic continuity over every algebra.
* `TauCeti.CrossedCocycle.isRelativelyAdicallyContinuous_iff_isAdicallyContinuous`: over a
  noetherian adically separated algebra the two conditions agree.
* `TauCeti.CrossedCocycle.IsAdicallyContinuous.eq_of_eqOn_dense`: over an adically separated
  algebra, an adically continuous crossed cocycle is determined by its values on a dense subset.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*,
  arXiv:2009.06708, Section 4.1.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

universe u v w

namespace TauCeti.CrossedCocycle

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {A : Type w} [CommRing A]
  [Algebra R A] {I : Ideal R} {Q : Type*} [Monoid Q] {ρ : Q →* Aut H}

section Monoid

variable {Θ : Type*} [Monoid Θ] [TopologicalSpace Θ] {η : Θ →* Q}
  {c : CrossedCocycle ((pointsAction ρ A).comp η)}

/-- A crossed cocycle `c` with values in the `A`-points of an affine group scheme over `R` is
**`I`-adically continuous** if for each `n` the preimage under `c` of the principal congruence
subgroup of level `Iⁿ A` is open. -/
def IsAdicallyContinuous (I : Ideal R) (c : CrossedCocycle ((pointsAction ρ A).comp η)) : Prop :=
  ∀ n : ℕ, IsOpen (c ⁻¹' (HopfAlgebra.congruenceSubgroup R H ((I ^ n).map (algebraMap R A)) :
    Set (WithConv (H →ₐ[R] A))))

/-- The defining property of `TauCeti.CrossedCocycle.IsAdicallyContinuous`. -/
theorem isAdicallyContinuous_iff :
    c.IsAdicallyContinuous I ↔ ∀ n : ℕ,
      IsOpen (c ⁻¹' (HopfAlgebra.congruenceSubgroup R H ((I ^ n).map (algebraMap R A)) :
        Set (WithConv (H →ₐ[R] A)))) :=
  Iff.rfl

/-- A locally constant crossed cocycle is adically continuous. -/
theorem isAdicallyContinuous_of_isLocallyConstant (hc : IsLocallyConstant c) :
    c.IsAdicallyContinuous I :=
  fun _ ↦ hc _

/-- The unit crossed cocycle is adically continuous. -/
@[simp]
theorem isAdicallyContinuous_one :
    (1 : CrossedCocycle ((pointsAction ρ A).comp η)).IsAdicallyContinuous I :=
  isAdicallyContinuous_of_isLocallyConstant (IsLocallyConstant.const 1)

/-- On a discrete source every crossed cocycle is adically continuous. -/
theorem isAdicallyContinuous_of_discreteTopology [DiscreteTopology Θ]
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) : c.IsAdicallyContinuous I :=
  isAdicallyContinuous_of_isLocallyConstant (IsLocallyConstant.of_discrete c)

/-- Adic continuity is stable under restriction along a continuous homomorphism. -/
theorem IsAdicallyContinuous.comap {Θ' : Type*} [Monoid Θ'] [TopologicalSpace Θ']
    (hc : c.IsAdicallyContinuous I) {f : Θ' →* Θ} (hf : Continuous f) :
    IsAdicallyContinuous (η := η.comp f) I (c.comap f) := by
  intro n
  have hcf : ⇑c ∘ ⇑f = ⇑(c.comap f) := (funext (comap_apply c f)).symm
  have h := (hc n).preimage hf
  rw [← Set.preimage_comp, hcf] at h
  exact h

/-- A crossed cocycle with values in the `A`-points of an affine group scheme over `R` is
**relatively `I`-adically continuous** if it is the scalar extension of an `I`-adically continuous
crossed cocycle along a homomorphism `B → A` from a noetherian `I`-adically separated
`R`-algebra `B`. -/
def IsRelativelyAdicallyContinuous (I : Ideal R)
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) : Prop :=
  ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B) (f : B →ₐ[R] A)
    (b : CrossedCocycle ((pointsAction ρ B).comp η)), IsNoetherianRing B ∧ IsHausdorff I B ∧
      b.IsAdicallyContinuous I ∧
        b.map (AlgHom.mapValue f) (fun θ ↦ mapValue_pointsAction ρ f (η θ)) = c

/-- The defining property of `TauCeti.CrossedCocycle.IsRelativelyAdicallyContinuous`. -/
theorem isRelativelyAdicallyContinuous_iff_exists :
    c.IsRelativelyAdicallyContinuous I ↔
      ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B) (f : B →ₐ[R] A)
        (b : CrossedCocycle ((pointsAction ρ B).comp η)), IsNoetherianRing B ∧ IsHausdorff I B ∧
          b.IsAdicallyContinuous I ∧
            b.map (AlgHom.mapValue f) (fun θ ↦ mapValue_pointsAction ρ f (η θ)) = c :=
  Iff.rfl

/-- Over a noetherian adically separated algebra, an adically continuous crossed cocycle is
relatively adically continuous. -/
theorem IsAdicallyContinuous.isRelativelyAdicallyContinuous [IsNoetherianRing A]
    [IsHausdorff I A] (hc : c.IsAdicallyContinuous I) : c.IsRelativelyAdicallyContinuous I :=
  ⟨A, _, _, AlgHom.id R A, c, ‹_›, ‹_›, hc, ext fun _ ↦ by simp⟩

/-- Relative adic continuity is stable under every scalar extension `A → B`. Neither algebra has to
be noetherian or adically separated. -/
theorem IsRelativelyAdicallyContinuous.map {B : Type w} [CommRing B] [Algebra R B]
    (hc : c.IsRelativelyAdicallyContinuous I) (f : A →ₐ[R] B) :
    (c.map (AlgHom.mapValue f)
      (fun θ ↦ mapValue_pointsAction ρ f (η θ))).IsRelativelyAdicallyContinuous I := by
  obtain ⟨C, _, _, g, b, hC, hC', hb, rfl⟩ := hc
  exact ⟨C, _, _, f.comp g, b, hC, hC', hb, ext fun _ ↦ by simp [AlgHom.comp_assoc]⟩

/-- Relative adic continuity is stable under restriction along a continuous homomorphism. -/
theorem IsRelativelyAdicallyContinuous.comap {Θ' : Type*} [Monoid Θ'] [TopologicalSpace Θ']
    (hc : c.IsRelativelyAdicallyContinuous I) {f : Θ' →* Θ} (hf : Continuous f) :
    IsRelativelyAdicallyContinuous (η := η.comp f) I (c.comap f) := by
  obtain ⟨B, _, _, g, b, hB, hB', hb, rfl⟩ := hc
  exact ⟨B, _, _, g, b.comap f, hB, hB', hb.comap hf, ext fun _ ↦ by simp⟩

end Monoid

variable {Θ : Type*} [Group Θ] [TopologicalSpace Θ] {η : Θ →* Q}
  {c : CrossedCocycle ((pointsAction ρ A).comp η)}

/-- A crossed cocycle on a group is adically continuous if and only if its reduction modulo each
`Iⁿ A` has open kernel. -/
theorem isAdicallyContinuous_iff_forall_isOpen_ker :
    c.IsAdicallyContinuous I ↔ ∀ n : ℕ, IsOpen ((c.map
      (α' := (pointsAction ρ (A ⧸ (I ^ n).map (algebraMap R A))).comp η)
      (AlgHom.mapValue (Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))))
      (fun θ ↦ mapValue_pointsAction ρ _ (η θ))).ker : Set Θ) := by
  refine forall_congr' fun n ↦ iff_of_eq (congrArg IsOpen (Set.ext fun θ ↦ ?_))
  simp [mem_ker, HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one]

variable [SeparatelyContinuousMul Θ]

/-- A crossed cocycle on a topological group is adically continuous if and only if its reduction
modulo each `Iⁿ A` is locally constant. -/
theorem isAdicallyContinuous_iff_isLocallyConstant :
    c.IsAdicallyContinuous I ↔ ∀ n : ℕ, IsLocallyConstant (c.map
      (α' := (pointsAction ρ (A ⧸ (I ^ n).map (algebraMap R A))).comp η)
      (AlgHom.mapValue (Ideal.Quotient.mkₐ R ((I ^ n).map (algebraMap R A))))
      (fun θ ↦ mapValue_pointsAction ρ _ (η θ))) := by
  simp only [isAdicallyContinuous_iff_forall_isOpen_ker, isLocallyConstant_iff_isOpen_ker]

/-- Adic continuity is stable under scalar extension. -/
theorem IsAdicallyContinuous.map {B : Type*} [CommRing B] [Algebra R B]
    (hc : c.IsAdicallyContinuous I) (f : A →ₐ[R] B) :
    (c.map (AlgHom.mapValue f)
      (fun θ ↦ mapValue_pointsAction ρ f (η θ))).IsAdicallyContinuous I := by
  rw [isAdicallyContinuous_iff_forall_isOpen_ker] at hc ⊢
  refine fun n ↦ Subgroup.isOpen_mono (fun θ hθ ↦ ?_) (hc n)
  have hI : (I ^ n).map (algebraMap R A) ≤ ((I ^ n).map (algebraMap R B)).comap f :=
    Ideal.map_le_iff_le_comap.2 fun r hr ↦ by
      simpa using Ideal.mem_map_of_mem (algebraMap R B) hr
  rw [mem_ker, map_apply, ← HopfAlgebra.mem_congruenceSubgroup_iff_mapValue_eq_one] at hθ ⊢
  rw [map_apply]
  exact HopfAlgebra.congruenceSubgroup_le_comap_mapValue f hI hθ

/-- If the action on the affine group scheme has open kernel, the gauge transforms of an adically
continuous crossed cocycle are adically continuous. -/
theorem IsAdicallyContinuous.smul (hc : c.IsAdicallyContinuous I)
    (hη : IsOpen ((ρ.comp η).ker : Set Θ)) (h : WithConv (H →ₐ[R] A)) :
    (h • c).IsAdicallyContinuous I := by
  rw [isAdicallyContinuous_iff_isLocallyConstant] at hc ⊢
  intro n
  rw [map_smul]
  refine isLocallyConstant_smul (hc n) (Subgroup.isOpen_mono (fun θ hθ ↦ ?_) hη) _
  rw [← pointsAction_comp]
  exact ker_le_ker_pointsAction _ _ hθ

/-- If the action on the affine group scheme has open kernel, a crossed cocycle is adically
continuous if and only if one of its gauge transforms is. -/
theorem isAdicallyContinuous_smul_iff (hη : IsOpen ((ρ.comp η).ker : Set Θ))
    (h : WithConv (H →ₐ[R] A)) : (h • c).IsAdicallyContinuous I ↔ c.IsAdicallyContinuous I :=
  ⟨fun hc ↦ by simpa using hc.smul hη h⁻¹, fun hc ↦ hc.smul hη h⟩

/-- A relatively adically continuous crossed cocycle is adically continuous. The algebra `A` does
not have to be noetherian or adically separated. -/
theorem IsRelativelyAdicallyContinuous.isAdicallyContinuous
    (hc : c.IsRelativelyAdicallyContinuous I) : c.IsAdicallyContinuous I := by
  obtain ⟨B, _, _, f, b, -, -, hb, rfl⟩ := hc
  exact hb.map f

/-- Over a noetherian adically separated algebra, relative adic continuity is adic continuity: each
congruence kernel is open. -/
theorem isRelativelyAdicallyContinuous_iff_isAdicallyContinuous [IsNoetherianRing A]
    [IsHausdorff I A] : c.IsRelativelyAdicallyContinuous I ↔ c.IsAdicallyContinuous I :=
  ⟨fun h ↦ h.isAdicallyContinuous, fun h ↦ h.isRelativelyAdicallyContinuous⟩

/-- Over an adically separated algebra, two adically continuous crossed cocycles that agree on a
dense subset are equal. -/
theorem IsAdicallyContinuous.eq_of_eqOn_dense [IsHausdorff I A]
    {c' : CrossedCocycle ((pointsAction ρ A).comp η)} (hc : c.IsAdicallyContinuous I)
    (hc' : c'.IsAdicallyContinuous I) {s : Set Θ} (hs : Dense s) (h : Set.EqOn c c' s) :
    c = c' := by
  rw [isAdicallyContinuous_iff_isLocallyConstant] at hc hc'
  refine CrossedCocycle.ext fun θ ↦ WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
  refine (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ ?_
  -- the reductions modulo `Iⁿ A` are locally constant and agree on `s`
  let _ : TopologicalSpace (WithConv (H →ₐ[R] A ⧸ (I ^ n).map (algebraMap R A))) := ⊥
  have : DiscreteTopology (WithConv (H →ₐ[R] A ⧸ (I ^ n).map (algebraMap R A))) := ⟨rfl⟩
  have key := congrFun ((hc n).continuous.ext_on hs (hc' n).continuous
    fun δ hδ ↦ by simp [h hδ]) θ
  have hx := DFunLike.congr_fun (congrArg WithConv.ofConv key) x
  rw [Ideal.smul_top_eq_map, SModEq.sub_mem, Submodule.restrictScalars_mem,
    ← Ideal.Quotient.eq]
  simpa using hx

end TauCeti.CrossedCocycle
