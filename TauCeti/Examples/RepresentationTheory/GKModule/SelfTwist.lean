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
  the cyclic group of order three, is a self-twist that is not quadratic. That self-twists along
  the determinant are quadratic is a theorem about irreducible admissible modules for `GL₂`; the
  module of functions on `G` is not irreducible.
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
  have h𝔤 (x : 𝔤) (f) : q ⁅x, f⁆ = ⁅x, q f⁆ := by
    have hf : ⁅x, f⁆ = 0 := ofTwist_injective <| by
      simp [trivial_lie_zero 𝔤 (TrivialLieModule k 𝔤 (G → k))]
    rw [hf, map_zero, trivial_lie_zero]
  have hK (a f) : q (((GKModule.trivial Ad (G → k)).twist 1).ρ a f) =
      (GKModule.trivial Ad (G → k)).ρ a (q f) := by
    have hf : ((GKModule.trivial Ad (G → k)).twist 1).ρ a f = f := ofTwist_injective (by simp)
    rw [hf, GKModule.trivial_ρ_apply]
  have hG (g f) : q (((functions Ad G).twist 1 ω).ρ g f) = (functions Ad G).ρ g (q f) := by
    refine e.injective (funext fun x ↦ ?_)
    rw [hq, equiv_functions_apply, hq, map_mul, Units.val_mul, CommutingAction.ofTwist_twist_ρ,
      map_smul, Pi.smul_apply, equiv_functions_apply, smul_eq_mul, mul_assoc]
  let Q : ((GKModule.trivial Ad (G → k)).twist 1).Hom (GKModule.trivial Ad (G → k)) :=
    ⟨{ q.toLinearMap with map_lie' := h𝔤 _ _ }, hK⟩
  -- By definition of `Q`, its underlying map is `q`.
  have hQ (f) : Q f = q f := rfl
  refine mem_selfTwists.2 <| isEquivalent_iff.2 ⟨Q, ⟨fun g f ↦ ?_⟩, ?_⟩
  · simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, hQ, hG]
  · rw [funext hQ]
    exact q.bijective

/-- A self-twist need not be quadratic: a character of order three is a self-twist of the functions
on `G`. -/
example {ω : G →* kˣ} (hω : orderOf ω = 3) :
    ∃ p ∈ (functions Ad G).selfTwists, orderOf p = 3 :=
  ⟨(1, ω), mem_selfTwists_functions ω, by simp [Prod.orderOf, hω]⟩

end TauCeti.Examples.SelfTwist
