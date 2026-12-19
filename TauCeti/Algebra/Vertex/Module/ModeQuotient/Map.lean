/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback
public import TauCeti.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Vertex morphisms on the derivative mode quotient

A morphism of formal vertex algebras commutes with translation. Applying it to each
coefficient of the finitely supported mode space therefore respects the derivative relation
and induces a linear map on the canonical mode quotient. These maps preserve identity and
composition, and intertwine pullback of every full weak-module action.

Surjectivity on states gives surjectivity of the quotient map. A representative lies in its kernel
exactly when its image is a target derivative relation, and the quotient map is injective exactly
when the morphism reflects every target derivative relation. State injectivity alone does not
suffice.

The action-descent API identifies the newly killed mode relations of an actual full weak
module. An action annihilating these relations factors uniquely through a surjective mode
map, with a formula for every integer generator. Reflection makes annihilation automatic.
This is the action-descent step before relative induction and its all-vector Jacobi-defect
quotient in roadmap 3.0a; construction of the induced module and Gₙ remains separate.

The derivative and quotient descent follow the mode-space construction in Popov's Lean_VOA,
`VOA/Modules/ZhuVermaAnArchVhat.lean` and its ModeData and RepMU companions, revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. The varying-vertex-algebra morphism is a derived
extension using the native morphism's translation identity. Popov formalized the source;
Leonardo Rastelli contributed the informal mathematics.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.2.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.Hom

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W}
  {C : FormalVertexAxioms R U}

private theorem mapRange_comp_modeDerivation (f : A.Hom B) :
    (Finsupp.mapRange.linearMap f.toLinearMap).comp A.modeDerivation =
      B.modeDerivation.comp (Finsupp.mapRange.linearMap f.toLinearMap) := by
  apply Finsupp.lhom_ext
  intro m a
  simp only [LinearMap.comp_apply, modeDerivation_single, map_add, map_smul,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coe_toLinearMap,
    map_translation]

private theorem range_modeDerivation_le_comap (f : A.Hom B) :
    LinearMap.range A.modeDerivation ≤
      (LinearMap.range B.modeDerivation).comap
        (Finsupp.mapRange.linearMap f.toLinearMap) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨Finsupp.mapRange.linearMap f.toLinearMap y,
    (LinearMap.congr_fun (mapRange_comp_modeDerivation f) y).symm⟩

/-- A vertex morphism maps the derivative mode quotient by applying it to each state. -/
def modeQuotientMap (f : A.Hom B) : ModeQuotient A →ₗ[R] ModeQuotient B :=
  (LinearMap.range A.modeDerivation).mapQ (LinearMap.range B.modeDerivation)
    (Finsupp.mapRange.linearMap f.toLinearMap) (range_modeDerivation_le_comap f)

/-- The induced map evaluates by the canonical quotient map on a finite mode vector. -/
@[simp]
theorem modeQuotientMap_mk (f : A.Hom B) (y : ℤ →₀ V) :
    f.modeQuotientMap (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (Finsupp.mapRange.linearMap f.toLinearMap y) :=
  (rfl)

/-- Every integer-indexed generator maps to the generator of the image state. -/
@[simp]
theorem modeQuotientMap_generator (f : A.Hom B) (a : V) (m : ℤ) :
    f.modeQuotientMap (ModeQuotient.generator A a m) =
      ModeQuotient.generator B (f a) m := by
  simp only [← ModeQuotient.mk_single, modeQuotientMap_mk,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coe_toLinearMap]

/-- The identity vertex morphism induces the identity on the mode quotient. -/
@[simp]
theorem modeQuotientMap_id (A : FormalVertexAxioms R V) :
    (Hom.id A).modeQuotientMap = LinearMap.id := by
  simpa only [modeQuotientMap, toLinearMap_id, Finsupp.mapRange.linearMap_id] using
    Submodule.mapQ_id (LinearMap.range A.modeDerivation)

/-- Mode-quotient maps preserve composition of vertex morphisms. -/
@[simp]
theorem modeQuotientMap_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).modeQuotientMap = g.modeQuotientMap.comp f.modeQuotientMap := by
  simpa only [modeQuotientMap, toLinearMap_comp, Finsupp.mapRange.linearMap_comp] using
    (Submodule.mapQ_comp (LinearMap.range A.modeDerivation)
      (LinearMap.range B.modeDerivation) (LinearMap.range C.modeDerivation)
      (Finsupp.mapRange.linearMap f.toLinearMap) (Finsupp.mapRange.linearMap g.toLinearMap)
      (range_modeDerivation_le_comap f) (range_modeDerivation_le_comap g))

/-- Surjectivity on states gives surjectivity on all translation quotient classes. -/
theorem modeQuotientMap_surjective (f : A.Hom B) (hf : Function.Surjective f) :
    Function.Surjective f.modeQuotientMap := by
  exact Submodule.mapQ_surjective _ _ _ (range_modeDerivation_le_comap f)
    (Finsupp.mapRange_surjective f.toLinearMap (map_zero _) hf)

/-- A representative is killed exactly when its image is a target derivative relation. -/
theorem modeQuotientMap_mk_mem_ker_iff (f : A.Hom B) (x : ℤ →₀ V) :
    (Submodule.Quotient.mk x : ModeQuotient A) ∈ LinearMap.ker f.modeQuotientMap ↔
      Finsupp.mapRange.linearMap f.toLinearMap x ∈ LinearMap.range B.modeDerivation := by
  rw [LinearMap.mem_ker, modeQuotientMap_mk, Submodule.Quotient.mk_eq_zero]

section WeakModuleAction

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Pulling back a full weak module pulls back its entire mode-quotient action. -/
@[simp]
theorem modeQuotientAction_pullback (f : A.Hom B) (P : B.WeakModule M) :
    ModeQuotient.action A (P.pullback f) =
      (ModeQuotient.action B P).comp f.modeQuotientMap := by
  apply ModeQuotient.ext A
  intro a m
  simp only [LinearMap.comp_apply, modeQuotientMap_generator,
    ModeQuotient.action_generator, WeakModule.pullback_field, coe_toLinearMap]

end WeakModuleAction

/-- Injectivity is equivalent to reflection of all target mode-derivative relations. -/
theorem modeQuotientMap_injective_iff (f : A.Hom B) :
    Function.Injective f.modeQuotientMap ↔
      ∀ x : ℤ →₀ V, Finsupp.mapRange.linearMap f.toLinearMap x ∈
        LinearMap.range B.modeDerivation → x ∈ LinearMap.range A.modeDerivation := by
  rw [modeQuotientMap, Submodule.mapQ_injective_iff]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

section WeakModuleActionDescent

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A genuine weak action factors uniquely when all newly killed finite mode relations vanish. -/
theorem modeAction_descent (f : A.Hom B) (hf : Function.Surjective f.modeQuotientMap)
    (P : A.WeakModule M)
    (h : ∀ y : ℤ →₀ V, Finsupp.mapRange.linearMap f.toLinearMap y ∈
      LinearMap.range B.modeDerivation →
      ModeQuotient.action A P (Submodule.Quotient.mk y) = 0) :
    ∃! β : ModeQuotient B →ₗ[R] Module.End R M,
      β.comp f.modeQuotientMap = ModeQuotient.action A P := by
  have hk : LinearMap.ker f.modeQuotientMap ≤ LinearMap.ker (ModeQuotient.action A P) := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ y => exact h y ((modeQuotientMap_mk_mem_ker_iff f y).mp hq)
  let β := (f.modeQuotientMap.liftOfSurjective hf)
    ⟨ModeQuotient.action A P, hk⟩
  refine ⟨β, ?_, ?_⟩
  · apply LinearMap.ext
    intro q
    exact LinearMap.equivOfSurjective_apply hf hk
  · intro γ hγ
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := hf q
    exact (LinearMap.congr_fun hγ x).trans
      (LinearMap.equivOfSurjective_apply hf hk).symm

/-- Reflection of derivative relations gives automatic descent for every full source module. -/
theorem modeAction_descent_of_injective (f : A.Hom B) (hf : Function.Surjective f.modeQuotientMap)
    (hi : Function.Injective f.modeQuotientMap) (P : A.WeakModule M) :
    ∃! β : ModeQuotient B →ₗ[R] Module.End R M,
      β.comp f.modeQuotientMap = ModeQuotient.action A P := by
  apply modeAction_descent f hf P
  intro y hy
  rw [(Submodule.Quotient.mk_eq_zero _).mpr
    ((modeQuotientMap_injective_iff f).mp hi y hy), map_zero]

/-- The factorized action computes every integer mode of an image state on every vector. -/
theorem modeAction_descent_generator (f : A.Hom B) (P : A.WeakModule M)
    (β : ModeQuotient B →ₗ[R] Module.End R M)
    (hβ : β.comp f.modeQuotientMap = ModeQuotient.action A P)
    (a : V) (m : ℤ) (x : M) :
    β (ModeQuotient.generator B (f a) m) x = ((P.field a)[[m]]) x := by
  have h := LinearMap.congr_fun hβ (ModeQuotient.generator A a m)
  simpa only [LinearMap.comp_apply, modeQuotientMap_generator,
    ModeQuotient.action_generator] using LinearMap.congr_fun h x

/-- Restriction of an existing full target module kills precisely the required new relations. -/
theorem pullback_modeAction_kills_relations (f : A.Hom B) (P : B.WeakModule M)
    (y : ℤ →₀ V) (hy : Finsupp.mapRange.linearMap f.toLinearMap y ∈
      LinearMap.range B.modeDerivation) :
    ModeQuotient.action A (P.pullback f) (Submodule.Quotient.mk y) = 0 := by
  rw [modeQuotientAction_pullback, LinearMap.comp_apply, modeQuotientMap_mk,
    (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]

/-- Descent recovers the original target action, including all its full weak-module modes. -/
theorem pullback_modeAction_descent_unique (f : A.Hom B)
    (hf : Function.Surjective f.modeQuotientMap)
    (P : B.WeakModule M) (β : ModeQuotient B →ₗ[R] Module.End R M)
    (hβ : β.comp f.modeQuotientMap = ModeQuotient.action A (P.pullback f)) :
    β = ModeQuotient.action B P := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := hf q
  exact LinearMap.congr_fun (hβ.trans (modeQuotientAction_pullback f P)) x

end WeakModuleActionDescent

end TauCeti.FormalVertexAxioms.Hom
