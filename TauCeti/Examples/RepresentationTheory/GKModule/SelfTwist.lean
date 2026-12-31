/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.SelfTwist

/-!
# Checks for self-twists

* The group of characters acts freely on the lines: a line has no nontrivial self-twist, and two
  twists of a line are equivalent only if the characters agree.
* Let `G` act by right translation on the functions on `G`. Then every character of `G` is a
  self-twist, by multiplication. So a character of order three, for example a faithful character of
  the cyclic group of order three, is a self-twist that is not quadratic. That self-twists are
  quadratic is special to `GL₂`.
-/

public section

open TauCeti TauCeti.GKModule TauCeti.GKModule.CommutingAction LieCharacterTwist

namespace TauCeti.Examples.SelfTwist

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Group K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad] {G : Type*} [Group G]

/-- Two twists of a line are equivalent only if the characters agree. -/
example {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
    {M : GKModule Ad V} {A : CommutingAction M G} (hV : Module.finrank k V = 1)
    {χ ψ : PairCharacter Ad} {ω η : G →* kˣ} (h : (A.twist χ ω).IsEquivalent (A.twist ψ η)) :
    χ = ψ ∧ ω = η := by
  have h' : (χ⁻¹ * ψ, ω⁻¹ * η) ∈ A.selfTwists := mem_selfTwists.2 <|
    (A.isEquivalent_twist_mul ψ χ⁻¹ η ω⁻¹).symm.trans
      ((h.symm.twist χ⁻¹ ω⁻¹).trans (A.isEquivalent_untwist χ ω))
  rw [selfTwists_eq_bot_of_finrank_eq_one hV, Subgroup.mem_bot, Prod.mk_eq_one] at h'
  exact ⟨inv_mul_eq_one.1 h'.1, MonoidHom.ext fun g ↦ inv_mul_eq_one.1 (DFunLike.congr_fun h'.2 g)⟩

variable (Ad G) in
/-- The right translation action of `G` on the functions on `G`, with trivial actions of `𝔤` and
`K`. -/
def functions : (GKModule.trivial Ad (G → k)).CommutingAction G where
  ρ :=
    { toFun g := (TrivialLieModule.equiv k 𝔤 (G → k)).symm.conj (LinearMap.funLeft k k (· * g))
      map_one' := LinearMap.ext fun f ↦ (TrivialLieModule.equiv k 𝔤 (G → k)).injective
        (funext fun x ↦ by simp)
      map_mul' g h := LinearMap.ext fun f ↦ (TrivialLieModule.equiv k 𝔤 (G → k)).injective
        (funext fun x ↦ by simp [mul_assoc]) }
  map_lie g x f := by
    simp only [trivial_lie_zero 𝔤 (TrivialLieModule k 𝔤 (G → k)), map_zero]
  map_ρ g a f := by simp

/-- The action on the functions on `G` is right translation. -/
theorem equiv_functions_apply (g : G) (f : TrivialLieModule k 𝔤 (G → k)) (x : G) :
    TrivialLieModule.equiv k 𝔤 (G → k) ((functions Ad G).ρ g f) x =
      TrivialLieModule.equiv k 𝔤 (G → k) f (x * g) := by
  simp [functions]

/-- Every character of `G` is a self-twist of the functions on `G`. -/
theorem mem_selfTwists_functions (ω : G →* kˣ) : (1, ω) ∈ (functions Ad G).selfTwists := by
  let e := TrivialLieModule.equiv k 𝔤 (G → k)
  let m : (G → k) ≃ₗ[k] (G → k) := LinearEquiv.piCongrRight fun x ↦ LinearEquiv.smulOfUnit (ω x)
  let q := ((LieCharacterTwist.linearEquiv (1 : PairCharacter Ad).toLieCharacter _).trans e).trans
    (m.trans e.symm)
  have hq (f) (x : G) : e (q f) x = ω x * e (ofTwist f) x := by
    simp [q, m, LinearEquiv.smulOfUnit, Units.smul_def]
  refine mem_selfTwists.2 <| isEquivalent_iff.2
    ⟨⟨{ q.toLinearMap with map_lie' := fun {x f} ↦ ?_ }, fun a f ↦ ?_⟩, ⟨fun g f ↦ ?_⟩,
      q.bijective⟩
  · have hf : ⁅x, f⁆ = 0 := ofTwist_injective <| by
      simp [trivial_lie_zero 𝔤 (TrivialLieModule k 𝔤 (G → k))]
    exact (congrArg q hf).trans <| (map_zero q).trans
      (trivial_lie_zero 𝔤 (TrivialLieModule k 𝔤 (G → k)) x (q f)).symm
  · rw [GKModule.trivial_ρ_apply]
    exact congrArg q (ofTwist_injective (by simp))
  · refine e.injective (funext fun x ↦ ?_)
    refine (hq _ x).trans ?_
    refine Eq.trans ?_ (equiv_functions_apply g (q f) x).symm
    rw [hq, map_mul, Units.val_mul, CommutingAction.ofTwist_twist_ρ, map_smul, Pi.smul_apply,
      equiv_functions_apply, smul_eq_mul, mul_assoc]

/-- A self-twist need not be quadratic: a character of order three is a self-twist of the functions
on `G`. -/
example {ω : G →* kˣ} (hω : orderOf ω = 3) :
    ∃ p ∈ (functions Ad G).selfTwists, orderOf p = 3 :=
  ⟨(1, ω), mem_selfTwists_functions ω, by simp [Prod.orderOf, hω]⟩

end TauCeti.Examples.SelfTwist
